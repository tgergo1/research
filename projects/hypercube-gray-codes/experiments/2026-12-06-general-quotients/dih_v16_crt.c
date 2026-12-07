/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Independent second exact solver (`dih_v16_crt.c`) for dihedral central half-quotient jobs
 * (`prep_gen.py dih`), using 16-lane 32-bit SIMD (`vector_size(64)`, 4 ARM64 NEON registers)
 * with constant 4-orbit low masks (`K_LO = 4`, 1 vector per outer block) and separated
 * unmasked/masked vertex lists.
 *
 * Compile modes:
 *   - default (no -DMODP): exact modulo 2^32
 *   - -DMODP=268435399u (or any prime P < 2^28): exact modulo P (since max degree <= 15,
 *     15 * (P - 1) < 2^32, so the entire neighbour sum accumulates in uint32_t without
 *     intermediate reductions, followed by a single constant-modulus vector reduction per vertex).
 *
 * Combining mod 2^32 with three primes < 2^28 (268435399, 268435367, 268435361) yields a
 * CRT modulus > 2^115, strictly exceeding 64 * 9^31 < 2^105 on Q_10.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <unistd.h>

typedef uint32_t v16 __attribute__((vector_size(64)));

#define MAXNT 512
#define MAXDEG 16

static int Nt, M, E, nst, nen;
static int d_orb[MAXNT];
static int deg[MAXNT], nbr[MAXNT][MAXDEG];
static int starts[MAXNT], ends_[MAXNT];
static int col[MAXNT], part_v[2][MAXNT], part_sz[2];

static const v16 MASK_LO[4] = {
    {0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u},
    {0u, 0u, ~0u, ~0u, 0u, 0u, ~0u, ~0u, 0u, 0u, ~0u, ~0u, 0u, 0u, ~0u, ~0u},
    {0u, 0u, 0u, 0u, ~0u, ~0u, ~0u, ~0u, 0u, 0u, 0u, 0u, ~0u, ~0u, ~0u, ~0u},
    {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, ~0u, ~0u, ~0u, ~0u, ~0u, ~0u, ~0u, ~0u}
};

static const int POP_LO[16] = {
    0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4
};

static void build_bipartition(void) {
    memset(col, -1, sizeof col);
    int q[MAXNT];
    for (int s = 0; s < Nt; s++) {
        if (col[s] >= 0) continue;
        col[s] = 0;
        int h = 0, t = 0;
        q[t++] = s;
        while (h < t) {
            int u = q[h++];
            for (int k = 0; k < deg[u]; k++) {
                int v = nbr[u][k];
                if (col[v] < 0) { col[v] = col[u] ^ 1; q[t++] = v; }
                else if (col[v] == col[u]) {
                    fprintf(stderr, "FATAL: Q_tilde not bipartite\n");
                    exit(3);
                }
            }
        }
    }
    part_sz[0] = part_sz[1] = 0;
    for (int u = 0; u < Nt; u++) part_v[col[u]][part_sz[col[u]]++] = u;
}

struct ThreadArg {
    uint64_t total_blks;
    uint64_t *next_blk;
    int start_part;
    uint64_t partial;
};

static void *worker(void *argp) {
    struct ThreadArg *arg = (struct ThreadArg *)argp;
    const int L = M - 1;
    const int L1 = L / 2;
    const int L2 = L - L1;
    const int sp = arg->start_part;
    const int ep = (L & 1) ? (sp ^ 1) : sp;

    v16 x[MAXNT], y[MAXNT];
    const v16 one = {1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1};
    const v16 zero = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0};

    int hi_v[2][MAXNT], hi_sz[2];
    int lo_v[2][MAXNT], lo_orb[2][MAXNT], lo_sz[2];
    int act_deg[MAXNT], act_nbr[MAXNT][MAXDEG];
    int act_st[MAXNT], act_nst;
    int act_en[MAXNT], act_nen;
    uint8_t v_alive[MAXNT];

#ifdef MODP
    uint64_t acc = 0;
#else
    uint32_t acc = 0;
#endif

    while (1) {
        uint64_t b0 = __atomic_fetch_add(arg->next_blk, 1024ull, __ATOMIC_RELAXED);
        if (b0 >= arg->total_blks) break;
        uint64_t b1 = b0 + 1024ull;
        if (b1 > arg->total_blks) b1 = arg->total_blks;

        for (uint64_t blk = b0; blk < b1; blk++) {
            uint64_t hi_mask = blk << 4;

            for (int u = 0; u < Nt; u++) {
                int o = d_orb[u];
                v_alive[u] = (o < 4) ? 1 : (uint8_t)((hi_mask >> o) & 1ull);
            }
            act_nst = 0;
            for (int i = 0; i < nst; i++) {
                int u = starts[i];
                if (col[u] == sp && v_alive[u]) act_st[act_nst++] = u;
            }
            if (act_nst == 0) continue;

            act_nen = 0;
            for (int i = 0; i < nen; i++) {
                int u = ends_[i];
                if (col[u] == ep && v_alive[u]) act_en[act_nen++] = u;
            }
            if (act_nen == 0) continue;

            for (int p = 0; p < 2; p++) {
                int hsz = 0, lsz = 0;
                for (int idx = 0; idx < part_sz[p]; idx++) {
                    int v = part_v[p][idx];
                    if (!v_alive[v]) continue;
                    int dv = 0;
                    for (int k = 0; k < deg[v]; k++) {
                        int nb = nbr[v][k];
                        if (v_alive[nb]) act_nbr[v][dv++] = nb;
                    }
                    act_deg[v] = dv;
                    int o = d_orb[v];
                    if (o < 4) {
                        lo_v[p][lsz] = v;
                        lo_orb[p][lsz] = o;
                        lsz++;
                    } else {
                        hi_v[p][hsz++] = v;
                    }
                }
                hi_sz[p] = hsz;
                lo_sz[p] = lsz;
            }
            if (hi_sz[0] + lo_sz[0] == 0 || hi_sz[1] + lo_sz[1] == 0) continue;

            int pop_hi = __builtin_popcountll(hi_mask);

            for (int idx = 0; idx < hi_sz[sp]; idx++) x[hi_v[sp][idx]] = zero;
            for (int idx = 0; idx < lo_sz[sp]; idx++) x[lo_v[sp][idx]] = zero;
            for (int i = 0; i < act_nst; i++) {
                int u = act_st[i];
                int o = d_orb[u];
                x[u] = (o < 4) ? (one & MASK_LO[o]) : one;
            }
            int cur_p = sp;
            for (int step = 0; step < L1; step++) {
                int nxt_p = cur_p ^ 1;
                int hsz = hi_sz[nxt_p];
                const int *hpv = hi_v[nxt_p];
                for (int idx = 0; idx < hsz; idx++) {
                    int v = hpv[idx];
                    v16 s = zero;
                    int dv = act_deg[v];
                    const int *nb = act_nbr[v];
                    for (int k = 0; k < dv; k++) s += x[nb[k]];
#ifdef MODP
                    s %= (uint32_t)MODP;
#endif
                    x[v] = s;
                }
                int lsz = lo_sz[nxt_p];
                const int *lpv = lo_v[nxt_p];
                const int *lorb = lo_orb[nxt_p];
                for (int idx = 0; idx < lsz; idx++) {
                    int v = lpv[idx];
                    v16 s = zero;
                    int dv = act_deg[v];
                    const int *nb = act_nbr[v];
                    for (int k = 0; k < dv; k++) s += x[nb[k]];
#ifdef MODP
                    s %= (uint32_t)MODP;
#endif
                    x[v] = s & MASK_LO[lorb[idx]];
                }
                cur_p = nxt_p;
            }

            for (int idx = 0; idx < hi_sz[ep]; idx++) y[hi_v[ep][idx]] = zero;
            for (int idx = 0; idx < lo_sz[ep]; idx++) y[lo_v[ep][idx]] = zero;
            for (int i = 0; i < act_nen; i++) {
                int u = act_en[i];
                int o = d_orb[u];
                y[u] = (o < 4) ? (one & MASK_LO[o]) : one;
            }
            int cur_q = ep;
            for (int step = 0; step < L2; step++) {
                int nxt_q = cur_q ^ 1;
                int hsz = hi_sz[nxt_q];
                const int *hpv = hi_v[nxt_q];
                for (int idx = 0; idx < hsz; idx++) {
                    int v = hpv[idx];
                    v16 s = zero;
                    int dv = act_deg[v];
                    const int *nb = act_nbr[v];
                    for (int k = 0; k < dv; k++) s += y[nb[k]];
#ifdef MODP
                    s %= (uint32_t)MODP;
#endif
                    y[v] = s;
                }
                int lsz = lo_sz[nxt_q];
                const int *lpv = lo_v[nxt_q];
                const int *lorb = lo_orb[nxt_q];
                for (int idx = 0; idx < lsz; idx++) {
                    int v = lpv[idx];
                    v16 s = zero;
                    int dv = act_deg[v];
                    const int *nb = act_nbr[v];
                    for (int k = 0; k < dv; k++) s += y[nb[k]];
#ifdef MODP
                    s %= (uint32_t)MODP;
#endif
                    y[v] = s & MASK_LO[lorb[idx]];
                }
                cur_q = nxt_q;
            }

#ifdef MODP
            uint64_t dot_lanes[16] = {0};
            for (int pass = 0; pass < 2; pass++) {
                int sz = pass ? lo_sz[cur_p] : hi_sz[cur_p];
                const int *pv = pass ? lo_v[cur_p] : hi_v[cur_p];
                for (int idx = 0; idx < sz; idx++) {
                    int v = pv[idx];
                    uint32_t xv[16], yv[16];
                    memcpy(xv, &x[v], 64);
                    memcpy(yv, &y[v], 64);
                    for (int l = 0; l < 16; l++) {
                        dot_lanes[l] += (uint64_t)xv[l] * (uint64_t)yv[l];
                    }
                }
            }
            for (int l = 0; l < 16; l++) {
                uint64_t sub = hi_mask | (uint64_t)l;
                if (sub == 0 || sub >= (1ull << M)) continue;
                uint64_t dl = dot_lanes[l] % (uint64_t)MODP;
                int rem = M - (pop_hi + POP_LO[l]);
                if (rem & 1) acc = (acc + (uint64_t)MODP - dl) % (uint64_t)MODP;
                else acc = (acc + dl) % (uint64_t)MODP;
            }
#else
            v16 dot_vec = zero;
            for (int idx = 0; idx < hi_sz[cur_p]; idx++) {
                int v = hi_v[cur_p][idx];
                dot_vec += x[v] * y[v];
            }
            for (int idx = 0; idx < lo_sz[cur_p]; idx++) {
                int v = lo_v[cur_p][idx];
                dot_vec += x[v] * y[v];
            }
            uint32_t dl[16];
            memcpy(dl, &dot_vec, 64);
            for (int l = 0; l < 16; l++) {
                uint64_t sub = hi_mask | (uint64_t)l;
                if (sub == 0 || sub >= (1ull << M)) continue;
                int rem = M - (pop_hi + POP_LO[l]);
                if (rem & 1) acc -= dl[l];
                else acc += dl[l];
            }
#endif
        }
    }
    arg->partial = (uint64_t)acc;
    return NULL;
}

int main(int argc, char **argv) {
    int n, rot_ord, njobs;
    if (scanf("%d %d %d", &n, &rot_ord, &njobs) != 3) return 2;
    int nthreads = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (nthreads < 1) nthreads = 4;
    int only_job = (argc > 1) ? atoi(argv[1]) : -1;

    for (int jb = 0; jb < njobs; jb++) {
        char kind[8], label[256], wstr[64];
        if (scanf("%7s %255s %63s %d %d %d %d %d", kind, label, wstr, &Nt, &M, &E, &nst, &nen) != 8)
            return 2;
        if (M < 4) { fprintf(stderr, "M < 4 unsupported\n"); return 3; }
        for (int u = 0; u < Nt; u++) { if (scanf("%d", &d_orb[u]) != 1) return 2; deg[u] = 0; }
        for (int e = 0; e < E; e++) {
            int u, v, mult;
            if (scanf("%d %d %d", &u, &v, &mult) != 3) return 2;
            for (int r = 0; r < mult; r++) nbr[v][deg[v]++] = u;
        }
        for (int i = 0; i < nst; i++) if (scanf("%d", &starts[i]) != 1) return 2;
        for (int i = 0; i < nen; i++) if (scanf("%d", &ends_[i]) != 1) return 2;

        if (only_job >= 0 && jb != only_job) continue;

        build_bipartition();
        uint64_t total_blks = 1ull << (M - 4);
#ifdef MODP
        uint64_t ans = 0;
#else
        uint32_t ans = 0;
#endif
        for (int sp = 0; sp < 2; sp++) {
            uint64_t next_blk = 0;
            int nt = total_blks < (uint64_t)nthreads ? (int)total_blks : nthreads;
            if (nt < 1) nt = 1;
            if (nt > 64) nt = 64; /* capacity of tids[] and args[] */
            pthread_t tids[64];
            struct ThreadArg args[64];
            for (int t = 0; t < nt; t++) {
                args[t].total_blks = total_blks;
                args[t].next_blk = &next_blk;
                args[t].start_part = sp;
                args[t].partial = 0;
                pthread_create(&tids[t], NULL, worker, &args[t]);
            }
            for (int t = 0; t < nt; t++) {
                pthread_join(tids[t], NULL);
#ifdef MODP
                ans = (ans + args[t].partial) % (uint64_t)MODP;
#else
                ans += (uint32_t)args[t].partial;
#endif
            }
        }
        printf("D %s %s %llu\n", label, wstr, (unsigned long long)ans);
        fflush(stdout);
    }
    return 0;
}
