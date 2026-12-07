/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Multi-threaded SIMD inclusion-exclusion counter for generalized dihedral jobs (`prep_gen.py dih`),
 * based on Lemma Q3': counts walks of length M - 1 in the central half-turn quotient Q_n/<z>
 * (Nt = 2^(n-1) vertices) that visit each of the M = 2^(n-r-1) D-orbits exactly once, from
 * `starts` to `ends`.
 *
 * Uses 8-lane 64-bit SIMD (`vector_size(64)`) and pthreads across all CPU cores, plus
 * meet-in-the-middle walk splitting (L1 + L2 = M - 1).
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
#endif

#define MAXNT 512
#define MAXDEG 16

static int Nt, M, E, nst, nen;
static int d_orb[MAXNT];
static int deg[MAXNT], nbr[MAXNT][MAXDEG];
static int starts[MAXNT], ends_[MAXNT];

struct ThreadArg {
    uint64_t b_begin, b_end;
    uint64_t partial;
};

static void *worker(void *argp) {
    struct ThreadArg *arg = (struct ThreadArg *)argp;
    int L = M - 1;
    int L1 = L / 2;
    int L2 = L - L1;
    v8 x[MAXNT], nx[MAXNT], y[MAXNT], ny[MAXNT], mask_orb[64];
    uint64_t acc = 0;

    for (uint64_t b = arg->b_begin; b < arg->b_end; b++) {
        uint64_t base = b << 3;
        uint64_t sgn_lane[8];
        for (int o = 0; o < M; o++) {
            uint64_t m_arr[8];
            for (int lane = 0; lane < 8; lane++) {
                uint64_t sub = base + (uint64_t)lane;
                m_arr[lane] = ((sub >> o) & 1ull) ? ~0ull : 0ull;
            }
            memcpy(&mask_orb[o], m_arr, 64);
        }
        for (int lane = 0; lane < 8; lane++) {
            uint64_t sub = base + (uint64_t)lane;
            if (sub == 0 || sub >= (1ull << M)) sgn_lane[lane] = 0;
            else {
                int rem = M - __builtin_popcountll(sub);
                sgn_lane[lane] = (rem & 1) ? 2 : 1; /* 1 = +, 2 = - */
            }
        }

        memset(x, 0, sizeof(v8) * Nt);
        for (int i = 0; i < nst; i++) {
            int u = starts[i];
#ifdef MODP
            v8 one = {1, 1, 1, 1, 1, 1, 1, 1};
#else
            v8 one = {1, 1, 1, 1, 1, 1, 1, 1};
#endif
            x[u] = one & mask_orb[d_orb[u]];
        }
        for (int step = 0; step < L1; step++) {
            for (int v = 0; v < Nt; v++) {
                v8 mv = mask_orb[d_orb[v]];
                v8 s = {0, 0, 0, 0, 0, 0, 0, 0};
                int dv = deg[v];
                for (int k = 0; k < dv; k++) {
                    s += x[nbr[v][k]];
#ifdef MODP
                    if ((k & 3) == 3) s = vred(s);
#endif
                }
#ifdef MODP
                s = vred(s);
#endif
                nx[v] = s & mv;
            }
            memcpy(x, nx, sizeof(v8) * Nt);
        }

        memset(y, 0, sizeof(v8) * Nt);
        for (int i = 0; i < nen; i++) {
            int u = ends_[i];
            v8 one = {1, 1, 1, 1, 1, 1, 1, 1};
            y[u] = one & mask_orb[d_orb[u]];
        }
        for (int step = 0; step < L2; step++) {
            for (int v = 0; v < Nt; v++) {
                v8 mv = mask_orb[d_orb[v]];
                v8 s = {0, 0, 0, 0, 0, 0, 0, 0};
                int dv = deg[v];
                for (int k = 0; k < dv; k++) {
                    s += y[nbr[v][k]];
#ifdef MODP
                    if ((k & 3) == 3) s = vred(s);
#endif
                }
#ifdef MODP
                s = vred(s);
#endif
                ny[v] = s & mv;
            }
            memcpy(y, ny, sizeof(v8) * Nt);
        }

        uint64_t dot_lanes[8] = {0};
        for (int v = 0; v < Nt; v++) {
            uint64_t xv[8], yv[8];
            memcpy(xv, &x[v], 64);
            memcpy(yv, &y[v], 64);
            for (int lane = 0; lane < 8; lane++) {
#ifdef MODP
                uint64_t pr = mulmod(xv[lane], yv[lane]);
                dot_lanes[lane] += pr;
                if (dot_lanes[lane] >= P61) dot_lanes[lane] -= P61;
#else
                dot_lanes[lane] += xv[lane] * yv[lane];
#endif
            }
        }
        for (int lane = 0; lane < 8; lane++) {
            if (sgn_lane[lane] == 1) {
#ifdef MODP
                acc += dot_lanes[lane];
                if (acc >= P61) acc -= P61;
#else
                acc += dot_lanes[lane];
#endif
            } else if (sgn_lane[lane] == 2) {
#ifdef MODP
                acc = acc >= dot_lanes[lane] ? acc - dot_lanes[lane] : acc + P61 - dot_lanes[lane];
#else
                acc -= dot_lanes[lane];
#endif
            }
        }
    }
    arg->partial = acc;
    return NULL;
}

int main(int argc, char **argv) {
    int n, rot_ord, njobs;
    if (scanf("%d %d %d", &n, &rot_ord, &njobs) != 3) return 2;
    int nthreads = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (nthreads < 1) nthreads = 4;
    if (argc > 1) nthreads = atoi(argv[1]);

    for (int jb = 0; jb < njobs; jb++) {
        char kind[8], label[256], wstr[64];
        if (scanf("%7s %255s %63s %d %d %d %d %d", kind, label, wstr, &Nt, &M, &E, &nst, &nen) != 8)
            return 2;
        for (int u = 0; u < Nt; u++) {
            if (scanf("%d", &d_orb[u]) != 1) return 2;
            deg[u] = 0;
        }
        for (int e = 0; e < E; e++) {
            int u, v, mult;
            if (scanf("%d %d %d", &u, &v, &mult) != 3) return 2;
            /* Symmetric adjacency: incoming neighbours of v */
            for (int r = 0; r < mult; r++) nbr[v][deg[v]++] = u;
        }
        for (int i = 0; i < nst; i++) if (scanf("%d", &starts[i]) != 1) return 2;
        for (int i = 0; i < nen; i++) if (scanf("%d", &ends_[i]) != 1) return 2;

        uint64_t total_batches = ((1ull << M) + 7ull) >> 3;
        int nt = total_batches < (uint64_t)nthreads ? (int)total_batches : nthreads;
        if (nt < 1) nt = 1;
        if (nt > 64) nt = 64; /* capacity of tids[] and args[] */
        pthread_t tids[64];
        struct ThreadArg args[64];
        for (int t = 0; t < nt; t++) {
            args[t].b_begin = (total_batches * (uint64_t)t) / (uint64_t)nt;
            args[t].b_end = (total_batches * (uint64_t)(t + 1)) / (uint64_t)nt;
            args[t].partial = 0;
            pthread_create(&tids[t], NULL, worker, &args[t]);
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
        printf("D %s %s %llu\n", label, wstr, (unsigned long long)ans);
        fflush(stdout);
    }
    return 0;
}
