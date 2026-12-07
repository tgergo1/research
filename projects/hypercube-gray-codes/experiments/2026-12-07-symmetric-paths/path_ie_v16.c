/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Independent second exact solver (`path_ie_v16.c`) for simple reflection quotient jobs
 * (`prep_paths.py gen <n>`), using 16-lane 32-bit SIMD (`vector_size(64)`) with constant
 * 4-vertex low masks (`K_LO = 4`) and separated unmasked/masked vertex lists.
 *
 * Compile modes:
 *   - default (no -DMODP): exact modulo 2^32
 *   - -DMODP=268435399u (or any prime P < 2^28): exact modulo P (max degree <= 15 => 15*(P-1) < 2^32,
 *     so neighbor sums fit in uint32_t without intermediate reductions).
 *
 * Combining mod 2^32 with two primes (268435399, 268435367) yields a CRT modulus > 2^87.9,
 * strictly exceeding 32 * 6^31 < 2^85.1 on Q_6.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <unistd.h>

typedef uint32_t v16 __attribute__((vector_size(64)));

#define MAXM 64
#define MAXDEG 16

static int M_g, E_g, nst_g;
static int deg_g[MAXM], nbr_g[MAXM][MAXDEG];
static uint8_t is_st_g[MAXM];

static const v16 MASK_LO[4] = {
    {0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u, 0u, ~0u},
    {0u, 0u, ~0u, ~0u, 0u, 0u, ~0u, ~0u, 0u, 0u, ~0u, ~0u, 0u, 0u, ~0u, ~0u},
    {0u, 0u, 0u, 0u, ~0u, ~0u, ~0u, ~0u, 0u, 0u, 0u, 0u, ~0u, ~0u, ~0u, ~0u},
    {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, ~0u, ~0u, ~0u, ~0u, ~0u, ~0u, ~0u, ~0u}
};

static const int POP_LO[16] = {0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4};

static uint64_t solve_small_scalar(void) {
    int L = M_g - 1;
    uint64_t total_subsets = 1ull << M_g;
#ifdef MODP
    uint64_t ans = 0;
#else
    uint32_t ans = 0;
#endif
    for (uint64_t S = 1; S < total_subsets; S++) {
        uint32_t dp[MAXM] = {0}, ndp[MAXM];
        for (int u = 0; u < M_g; u++) {
            if (((S >> u) & 1ull) && is_st_g[u]) dp[u] = 1;
        }
        for (int step = 0; step < L; step++) {
            for (int v = 0; v < M_g; v++) {
                if (!((S >> v) & 1ull)) { ndp[v] = 0; continue; }
                uint32_t s = 0;
                for (int k = 0; k < deg_g[v]; k++) s += dp[nbr_g[v][k]];
#ifdef MODP
                s %= (uint32_t)MODP;
#endif
                ndp[v] = s;
            }
            memcpy(dp, ndp, (size_t)M_g * sizeof(uint32_t));
        }
        uint64_t wsum = 0;
        for (int v = 0; v < M_g; v++) {
            if ((S >> v) & 1ull) wsum += dp[v];
        }
        int sgn = ((M_g - __builtin_popcountll(S)) & 1) ? -1 : 1;
#ifdef MODP
        uint64_t d = wsum % (uint64_t)MODP;
        if (sgn > 0) { ans += d; if (ans >= (uint64_t)MODP) ans -= (uint64_t)MODP; }
        else ans = (ans >= d) ? (ans - d) : (ans + (uint64_t)MODP - d);
#else
        ans += (uint32_t)sgn * (uint32_t)wsum;
#endif
    }
    return (uint64_t)ans;
}

struct ThreadArg {
    uint64_t total_blks;
    uint64_t *next_blk;
    uint64_t partial;
};

static void *worker(void *argp) {
    struct ThreadArg *arg = (struct ThreadArg *)argp;
    const int M = M_g;
    const int L = M - 1;
    const int L1 = L / 2;
    const int L2 = L - L1;

    v16 x[MAXM], nx[MAXM], y[MAXM], ny[MAXM];
    const v16 one = {1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1};
    const v16 zero = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0};

    int hi_v[MAXM], hi_sz;
    int lo_v[4], lo_sz;
    int act_deg[MAXM], act_nbr[MAXM][MAXDEG];
    uint8_t v_alive[MAXM];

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

            hi_sz = 0;
            lo_sz = 0;
            int has_start = 0;
            for (int v = 0; v < M; v++) {
                v_alive[v] = (v < 4) ? 1 : (uint8_t)((hi_mask >> v) & 1ull);
                if (v_alive[v]) {
                    if (v < 4) lo_v[lo_sz++] = v;
                    else hi_v[hi_sz++] = v;
                    if (is_st_g[v]) has_start = 1;
                }
            }
            if (!has_start || hi_sz + lo_sz == 0) continue;

            for (int idx = 0; idx < hi_sz; idx++) {
                int v = hi_v[idx], dv = 0;
                for (int k = 0; k < deg_g[v]; k++) {
                    if (v_alive[nbr_g[v][k]]) act_nbr[v][dv++] = nbr_g[v][k];
                }
                act_deg[v] = dv;
            }
            for (int idx = 0; idx < lo_sz; idx++) {
                int v = lo_v[idx], dv = 0;
                for (int k = 0; k < deg_g[v]; k++) {
                    if (v_alive[nbr_g[v][k]]) act_nbr[v][dv++] = nbr_g[v][k];
                }
                act_deg[v] = dv;
            }

            for (int idx = 0; idx < hi_sz; idx++) {
                int v = hi_v[idx];
                x[v] = is_st_g[v] ? one : zero;
                y[v] = one;
            }
            for (int idx = 0; idx < lo_sz; idx++) {
                int v = lo_v[idx];
                x[v] = is_st_g[v] ? (one & MASK_LO[v]) : zero;
                y[v] = one & MASK_LO[v];
            }

            for (int step = 0; step < L1; step++) {
                for (int idx = 0; idx < hi_sz; idx++) {
                    int v = hi_v[idx];
                    v16 s = zero;
                    int dv = act_deg[v];
                    const int *nb = act_nbr[v];
                    for (int k = 0; k < dv; k++) s += x[nb[k]];
#ifdef MODP
                    s %= (uint32_t)MODP;
#endif
                    nx[v] = s;
                }
                for (int idx = 0; idx < lo_sz; idx++) {
                    int v = lo_v[idx];
                    v16 s = zero;
                    int dv = act_deg[v];
                    const int *nb = act_nbr[v];
                    for (int k = 0; k < dv; k++) s += x[nb[k]];
#ifdef MODP
                    s %= (uint32_t)MODP;
#endif
                    nx[v] = s & MASK_LO[v];
                }
                for (int idx = 0; idx < hi_sz; idx++) { int v = hi_v[idx]; x[v] = nx[v]; }
                for (int idx = 0; idx < lo_sz; idx++) { int v = lo_v[idx]; x[v] = nx[v]; }
            }

            for (int step = 0; step < L2; step++) {
                for (int idx = 0; idx < hi_sz; idx++) {
                    int v = hi_v[idx];
                    v16 s = zero;
                    int dv = act_deg[v];
                    const int *nb = act_nbr[v];
                    for (int k = 0; k < dv; k++) s += y[nb[k]];
#ifdef MODP
                    s %= (uint32_t)MODP;
#endif
                    ny[v] = s;
                }
                for (int idx = 0; idx < lo_sz; idx++) {
                    int v = lo_v[idx];
                    v16 s = zero;
                    int dv = act_deg[v];
                    const int *nb = act_nbr[v];
                    for (int k = 0; k < dv; k++) s += y[nb[k]];
#ifdef MODP
                    s %= (uint32_t)MODP;
#endif
                    ny[v] = s & MASK_LO[v];
                }
                for (int idx = 0; idx < hi_sz; idx++) { int v = hi_v[idx]; y[v] = ny[v]; }
                for (int idx = 0; idx < lo_sz; idx++) { int v = lo_v[idx]; y[v] = ny[v]; }
            }

            int pop_hi = __builtin_popcountll(hi_mask);
#ifdef MODP
            uint64_t dot_lanes[16] = {0};
            for (int idx = 0; idx < hi_sz; idx++) {
                int v = hi_v[idx];
                uint32_t xv[16], yv[16];
                memcpy(xv, &x[v], 64);
                memcpy(yv, &y[v], 64);
                for (int l = 0; l < 16; l++) dot_lanes[l] += (uint64_t)xv[l] * (uint64_t)yv[l];
            }
            for (int idx = 0; idx < lo_sz; idx++) {
                int v = lo_v[idx];
                uint32_t xv[16], yv[16];
                memcpy(xv, &x[v], 64);
                memcpy(yv, &y[v], 64);
                for (int l = 0; l < 16; l++) dot_lanes[l] += (uint64_t)xv[l] * (uint64_t)yv[l];
            }
            for (int l = 0; l < 16; l++) {
                if (blk == 0 && l == 0) continue;
                int sgn = ((M - (pop_hi + POP_LO[l])) & 1) ? -1 : 1;
                uint64_t d = dot_lanes[l] % (uint64_t)MODP;
                if (sgn > 0) {
                    acc += d;
                    if (acc >= (uint64_t)MODP) acc -= (uint64_t)MODP;
                } else {
                    acc = (acc >= d) ? (acc - d) : (acc + (uint64_t)MODP - d);
                }
            }
#else
            v16 acc_vec = zero;
            for (int idx = 0; idx < hi_sz; idx++) { int v = hi_v[idx]; acc_vec += x[v] * y[v]; }
            for (int idx = 0; idx < lo_sz; idx++) { int v = lo_v[idx]; acc_vec += x[v] * y[v]; }
            uint32_t dv[16];
            memcpy(dv, &acc_vec, 64);
            for (int l = 0; l < 16; l++) {
                if (blk == 0 && l == 0) continue;
                int sgn = ((M - (pop_hi + POP_LO[l])) & 1) ? -1 : 1;
                acc += (uint32_t)sgn * dv[l];
            }
#endif
        }
    }
    arg->partial = (uint64_t)acc;
    return NULL;
}

static uint64_t solve_job(int nthreads) {
    if (M_g < 4) return solve_small_scalar();
    uint64_t total_blks = 1ull << (M_g - 4);
    uint64_t next_blk = 0;

    if (total_blks < (uint64_t)nthreads) nthreads = (int)total_blks;
    if (nthreads < 1) nthreads = 1;

    struct ThreadArg *args = (struct ThreadArg *)calloc((size_t)nthreads, sizeof(struct ThreadArg));
    pthread_t *tids = (pthread_t *)calloc((size_t)nthreads, sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) {
        args[t].total_blks = total_blks;
        args[t].next_blk = &next_blk;
        pthread_create(&tids[t], NULL, worker, &args[t]);
    }
    uint64_t total = 0;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(tids[t], NULL);
#ifdef MODP
        total += args[t].partial;
        if (total >= (uint64_t)MODP) total -= (uint64_t)MODP;
#else
        total = (uint64_t)(uint32_t)(total + args[t].partial);
#endif
    }
    free(args);
    free(tids);
    return total;
}

int main(int argc, char **argv) {
    int nthreads = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (nthreads < 1) nthreads = 1;
    if (argc > 1 && atoi(argv[1]) > 0) nthreads = atoi(argv[1]);

    int n_dim, njobs;
    if (scanf("%d %d", &n_dim, &njobs) != 2) return 1;
    (void)n_dim;

    for (int j = 0; j < njobs; j++) {
        char kind[8], lbl[64];
        uint64_t c_ord;
        if (scanf("%7s %63s %llu %d %d %d", kind, lbl, &c_ord, &M_g, &E_g, &nst_g) != 6) {
            return 2;
        }
        memset(deg_g, 0, sizeof deg_g);
        memset(is_st_g, 0, sizeof is_st_g);
        for (int i = 0; i < nst_g; i++) {
            int u;
            if (scanf("%d", &u) != 1) return 3;
            is_st_g[u] = 1;
        }
        for (int i = 0; i < E_g; i++) {
            int u, v;
            if (scanf("%d %d", &u, &v) != 2) return 4;
            nbr_g[u][deg_g[u]++] = v;
            nbr_g[v][deg_g[v]++] = u;
        }
        uint64_t res = solve_job(nthreads);
        printf("%s %s %llu %llu\n", kind, lbl, (unsigned long long)c_ord, (unsigned long long)res);
        fflush(stdout);
    }
    return 0;
}
