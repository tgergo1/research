/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* 18-thread SIMD inclusion-exclusion counter (`count_cyc_mt.c`) for C and P quotient jobs
 * (format of prep4.py / prep_gen.py), accelerating count4.c via pthreads and bipartite
 * active-layer splitting when the quotient is bipartite.
 *
 * Arithmetic is modulo 2^64 by default, or modulo p = 2^61 - 1 when compiled with -DMODP.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <unistd.h>

typedef uint64_t v8 __attribute__((vector_size(64)));

#ifdef MODP
#define P61 ((1ull << 61) - 1)
static inline v8 vred(v8 a) {
    a = (a & P61) + (a >> 61);
    a -= (v8)(a >= P61) & P61;
    return a;
}
static inline uint64_t mulmod(uint64_t a, uint64_t b) {
    unsigned __int128 t = (unsigned __int128)a * b;
    uint64_t r = (uint64_t)(t & P61) + (uint64_t)(t >> 61);
    r = (r & P61) + (r >> 61);
    return r >= P61 ? r - P61 : r;
}
static uint64_t inv4_modp(void) {
    /* 4 * ((3 * P61 + 1) / 4) == 1 mod P61; P61 = 2^61 - 1 == 3 mod 4 -> (P61 + 1) / 4 = 2^59: 4 * 2^59 = 2^61 == 1 mod P61! */
    return 1ull << 59;
}
#endif

#define MAXM 40
#define MAXE 512

static int M, E, L, nst, nen, st[MAXM], en[MAXM];
static int eu[MAXE], ev[MAXE], ea[MAXE], eb[MAXE];
static int npos[MAXM], nneg[MAXM], posu[MAXM][MAXE], negu[MAXM][MAXE];
static int is_bip, col[MAXM], part_v[2][MAXM], part_sz[2];

static void check_bipartite(void) {
    memset(col, -1, sizeof col);
    is_bip = 1;
    int q[MAXM];
    for (int s = 0; s < M && is_bip; s++) {
        if (col[s] >= 0) continue;
        col[s] = 0;
        int h = 0, t = 0;
        q[t++] = s;
        while (h < t && is_bip) {
            int u = q[h++];
            for (int e = 0; e < E; e++) {
                if (eu[e] == u) {
                    int v = ev[e];
                    if (col[v] < 0) { col[v] = col[u] ^ 1; q[t++] = v; }
                    else if (col[v] == col[u]) { is_bip = 0; break; }
                }
            }
        }
    }
    if (is_bip) {
        part_sz[0] = part_sz[1] = 0;
        for (int v = 0; v < M; v++) part_v[col[v]][part_sz[col[v]]++] = v;
    }
}

static void build_adj(int which) {
    memset(npos, 0, sizeof npos);
    memset(nneg, 0, sizeof nneg);
    for (int e = 0; e < E; e++) {
        int w = which ? eb[e] : ea[e], v = ev[e];
        for (int r = 0; r < w; r++) posu[v][npos[v]++] = eu[e];
        for (int r = 0; r < -w; r++) negu[v][nneg[v]++] = eu[e];
    }
}

struct CThreadArg {
    uint64_t b_begin, b_end;
    uint64_t partial;
};

/* C job: vertex 0 is always in S, so subsets of {1..M-1} are indexed by sub in 0 .. (1<<(M-1))-1.
 * L = M is even, start = end = {0}, symmetric matrix, so walk L/2 steps from vertex 0 and dot with itself! */
static void *worker_c(void *argp) {
    struct CThreadArg *arg = (struct CThreadArg *)argp;
    int half = M / 2;
    v8 x[MAXM], nx[MAXM], mask_v[MAXM];
    uint64_t limit = 1ull << (M - 1);
    uint64_t acc = 0;
    v8 v_one = {1, 1, 1, 1, 1, 1, 1, 1};
    mask_v[0] = ~((v8){0, 0, 0, 0, 0, 0, 0, 0});

    for (uint64_t b = arg->b_begin; b < arg->b_end; b++) {
        uint64_t base = b << 3;
        int sgn_lane[8];
        for (int v = 1; v < M; v++) {
            uint64_t ma[8];
            int bit = v - 1;
            for (int l = 0; l < 8; l++) ma[l] = (((base + l) >> bit) & 1ull) ? ~0ull : 0ull;
            memcpy(&mask_v[v], ma, 64);
        }
        for (int l = 0; l < 8; l++) {
            uint64_t sub = base + l;
            if (sub >= limit) sgn_lane[l] = 0;
            else {
                int rem = (M - 1) - __builtin_popcountll(sub);
                sgn_lane[l] = (rem & 1) ? 2 : 1;
            }
        }

        memset(x, 0, sizeof(v8) * M);
        x[0] = v_one;

        if (is_bip) {
            int cur_p = col[0];
            for (int step = 0; step < half; step++) {
                int nxt_p = cur_p ^ 1;
                int sz = part_sz[nxt_p];
                for (int idx = 0; idx < sz; idx++) {
                    int v = part_v[nxt_p][idx];
                    v8 s = {0, 0, 0, 0, 0, 0, 0, 0};
                    int np = npos[v], nn = nneg[v];
                    for (int k = 0; k < np; k++) {
                        s += x[posu[v][k]];
#ifdef MODP
                        if ((k & 3) == 3) s = vred(s);
#endif
                    }
#ifdef MODP
                    s = vred(s);
                    for (int k = 0; k < nn; k++) {
                        v8 xv = x[negu[v][k]];
                        v8 pvec = {P61, P61, P61, P61, P61, P61, P61, P61};
                        s = vred(s + pvec - xv);
                    }
#else
                    for (int k = 0; k < nn; k++) s -= x[negu[v][k]];
#endif
                    x[v] = s & mask_v[v];
                }
                cur_p = nxt_p;
            }
            uint64_t dots[8] = {0};
            int sz = part_sz[cur_p];
            for (int idx = 0; idx < sz; idx++) {
                int v = part_v[cur_p][idx];
                uint64_t xv[8];
                memcpy(xv, &x[v], 64);
                for (int l = 0; l < 8; l++) {
#ifdef MODP
                    uint64_t pr = mulmod(xv[l], xv[l]);
                    dots[l] += pr;
                    if (dots[l] >= P61) dots[l] -= P61;
#else
                    dots[l] += xv[l] * xv[l];
#endif
                }
            }
            for (int l = 0; l < 8; l++) {
                if (sgn_lane[l] == 1) {
#ifdef MODP
                    acc += dots[l]; if (acc >= P61) acc -= P61;
#else
                    acc += dots[l];
#endif
                } else if (sgn_lane[l] == 2) {
#ifdef MODP
                    acc = acc >= dots[l] ? acc - dots[l] : acc + P61 - dots[l];
#else
                    acc -= dots[l];
#endif
                }
            }
        } else {
            for (int step = 0; step < half; step++) {
                for (int v = 0; v < M; v++) {
                    v8 s = {0, 0, 0, 0, 0, 0, 0, 0};
                    int np = npos[v], nn = nneg[v];
                    for (int k = 0; k < np; k++) {
                        s += x[posu[v][k]];
#ifdef MODP
                        if ((k & 3) == 3) s = vred(s);
#endif
                    }
#ifdef MODP
                    s = vred(s);
                    for (int k = 0; k < nn; k++) {
                        v8 xv = x[negu[v][k]];
                        v8 pvec = {P61, P61, P61, P61, P61, P61, P61, P61};
                        s = vred(s + pvec - xv);
                    }
#else
                    for (int k = 0; k < nn; k++) s -= x[negu[v][k]];
#endif
                    nx[v] = s & mask_v[v];
                }
                memcpy(x, nx, sizeof(v8) * M);
            }
            uint64_t dots[8] = {0};
            for (int v = 0; v < M; v++) {
                uint64_t xv[8];
                memcpy(xv, &x[v], 64);
                for (int l = 0; l < 8; l++) {
#ifdef MODP
                    uint64_t pr = mulmod(xv[l], xv[l]);
                    dots[l] += pr; if (dots[l] >= P61) dots[l] -= P61;
#else
                    dots[l] += xv[l] * xv[l];
#endif
                }
            }
            for (int l = 0; l < 8; l++) {
                if (sgn_lane[l] == 1) {
#ifdef MODP
                    acc += dots[l]; if (acc >= P61) acc -= P61;
#else
                    acc += dots[l];
#endif
                } else if (sgn_lane[l] == 2) {
#ifdef MODP
                    acc = acc >= dots[l] ? acc - dots[l] : acc + P61 - dots[l];
#else
                    acc -= dots[l];
#endif
                }
            }
        }
    }
    arg->partial = acc;
    return NULL;
}

static uint64_t run_c_pass(int which, int nthreads) {
    build_adj(which);
    uint64_t total_batches = ((1ull << (M - 1)) + 7ull) >> 3;
    int nt = total_batches < (uint64_t)nthreads ? (int)total_batches : nthreads;
    if (nt < 1) nt = 1;
    if (nt > 64) nt = 64; /* capacity of tids[] and args[] */
    pthread_t tids[64];
    struct CThreadArg args[64];
    for (int t = 0; t < nt; t++) {
        args[t].b_begin = (total_batches * (uint64_t)t) / (uint64_t)nt;
        args[t].b_end = (total_batches * (uint64_t)(t + 1)) / (uint64_t)nt;
        args[t].partial = 0;
        pthread_create(&tids[t], NULL, worker_c, &args[t]);
    }
    uint64_t ans = 0;
    for (int t = 0; t < nt; t++) {
        pthread_join(tids[t], NULL);
#ifdef MODP
        ans += args[t].partial;
        if (ans >= P61) ans -= P61;
#else
        ans += args[t].partial;
#endif
    }
    return ans;
}

int main(int argc, char **argv) {
    int n, njobs;
    if (scanf("%d %d", &n, &njobs) != 2) return 2;
    int nthreads = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (nthreads < 1) nthreads = 4;
    if (argc > 1) nthreads = atoi(argv[1]);

    for (int jb = 0; jb < njobs; jb++) {
        char kind[8], label[256], weight[64];
        if (scanf("%7s %255s %63s %d %d %d", kind, label, weight, &M, &E, &L) != 6) return 2;
        for (int e = 0; e < E; e++)
            if (scanf("%d %d %d %d", &eu[e], &ev[e], &ea[e], &eb[e]) != 4) return 2;
        int ch;
        while ((ch = getchar()) != '\n' && ch != EOF) {}
        char line[16384];
        nst = nen = 0;
        if (!fgets(line, sizeof line, stdin)) return 2;
        for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) st[nst++] = atoi(p);
        if (!fgets(line, sizeof line, stdin)) return 2;
        for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) en[nen++] = atoi(p);

        check_bipartite();
        uint64_t wa = run_c_pass(0, nthreads);
        uint64_t wb = run_c_pass(1, nthreads);
#ifdef MODP
        uint64_t diff = wa >= wb ? wa - wb : wa + P61 - wb;
        uint64_t F = mulmod(diff, inv4_modp());
#else
        uint64_t diff = wa - wb;
        if (diff & 3ull) { fprintf(stderr, "not div by 4 on %s\n", label); return 3; }
        uint64_t F = diff >> 2;
#endif
        printf("C %s %s %llu\n", label, weight, (unsigned long long)F);
        fflush(stdout);
    }
    return 0;
}
