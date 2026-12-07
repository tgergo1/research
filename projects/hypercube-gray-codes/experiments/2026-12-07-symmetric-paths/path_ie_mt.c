/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* 18-thread 8-lane 64-bit SIMD inclusion-exclusion solver (`path_ie_mt.c`) for simple
 * reflection quotient jobs (`prep_paths.py gen <n>`).
 *
 * Counts Hamiltonian paths of Q_n / <g> (M = 2^(n-1) vertices) starting in the bridge set
 * A_g = {[x]_g : x ~ g(x)} and ending at any vertex, using meet-in-the-middle walk DP:
 *   W = sum_{emptyset != S <= V} (-1)^(M - |S|) <A_S^{L1} 1_{S cap A_g}, A_S^{L2} 1_S>,
 * where L1 + L2 = M - 1.
 *
 * Compile modes:
 *   - default: exact modulo 2^64 (unsigned 64-bit vector lanes)
 *   - -DMODP:  exact modulo P61 = 2^61 - 1
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <unistd.h>

typedef uint64_t v8 __attribute__((vector_size(64)));
typedef unsigned __int128 u128;

#ifdef MODP
#define P61 ((1ull << 61) - 1)
static inline v8 vred(v8 a) {
    a = (a & P61) + (a >> 61);
    a -= (v8)(a >= P61) & P61;
    return a;
}
#endif

#define MAXM 64
#define MAXDEG 16

static int M_g, E_g, nst_g;
static int deg_g[MAXM], nbr_g[MAXM][MAXDEG];
static uint8_t is_st_g[MAXM];
static int starts_g[MAXM];

static uint64_t solve_small_scalar(void) {
    int L = M_g - 1;
    int L1 = L / 2;
    int L2 = L - L1;
    uint64_t total_subsets = 1ull << M_g;
    uint64_t ans = 0;

    for (uint64_t S = 1; S < total_subsets; S++) {
        uint64_t x[MAXM] = {0}, nx[MAXM], y[MAXM] = {0}, ny[MAXM];
        for (int u = 0; u < M_g; u++) {
            if ((S >> u) & 1ull) {
                if (is_st_g[u]) x[u] = 1;
                y[u] = 1;
            }
        }
        for (int step = 0; step < L1; step++) {
            for (int v = 0; v < M_g; v++) {
                if (!((S >> v) & 1ull)) { nx[v] = 0; continue; }
                uint64_t s = 0;
                for (int k = 0; k < deg_g[v]; k++) s += x[nbr_g[v][k]];
#ifdef MODP
                s %= P61;
#endif
                nx[v] = s;
            }
            memcpy(x, nx, (size_t)M_g * sizeof(uint64_t));
        }
        for (int step = 0; step < L2; step++) {
            for (int v = 0; v < M_g; v++) {
                if (!((S >> v) & 1ull)) { ny[v] = 0; continue; }
                uint64_t s = 0;
                for (int k = 0; k < deg_g[v]; k++) s += y[nbr_g[v][k]];
#ifdef MODP
                s %= P61;
#endif
                ny[v] = s;
            }
            memcpy(y, ny, (size_t)M_g * sizeof(uint64_t));
        }
#ifdef MODP
        u128 dot = 0;
        for (int v = 0; v < M_g; v++) {
            if ((S >> v) & 1ull) dot += (u128)x[v] * (u128)y[v];
        }
        uint64_t d = (uint64_t)(dot % P61);
        int sgn = ((M_g - __builtin_popcountll(S)) & 1) ? -1 : 1;
        if (sgn > 0) {
            ans += d;
            if (ans >= P61) ans -= P61;
        } else {
            ans = (ans >= d) ? (ans - d) : (ans + P61 - d);
        }
#else
        uint64_t dot = 0;
        for (int v = 0; v < M_g; v++) {
            if ((S >> v) & 1ull) dot += x[v] * y[v];
        }
        int sgn = ((M_g - __builtin_popcountll(S)) & 1) ? -1 : 1;
        ans = (sgn > 0) ? (ans + dot) : (ans - dot);
#endif
    }
    return ans;
}

struct ThreadArg {
    uint64_t total_blks;
    uint64_t *next_blk;
    int k_lo;
    uint64_t partial;
};

static void *worker(void *argp) {
    struct ThreadArg *arg = (struct ThreadArg *)argp;
    int M = M_g;
    int L = M - 1;
    int L1 = L / 2;
    int L2 = L - L1;
    int klo = arg->k_lo;
    int n_inner_batches = 1 << (klo - 3);

    v8 x[MAXM], nx[MAXM], y[MAXM], ny[MAXM], mask_lo[8];
    const v8 one = {1, 1, 1, 1, 1, 1, 1, 1};
    const v8 zero = {0, 0, 0, 0, 0, 0, 0, 0};

    int act_v[MAXM], act_sz;
    int act_deg[MAXM], act_nbr[MAXM][MAXDEG];
    uint8_t v_alive[MAXM];
    uint64_t acc = 0;

    while (1) {
        uint64_t b0 = __atomic_fetch_add(arg->next_blk, 256ull, __ATOMIC_RELAXED);
        if (b0 >= arg->total_blks) break;
        uint64_t b1 = b0 + 256ull;
        if (b1 > arg->total_blks) b1 = arg->total_blks;

        for (uint64_t blk = b0; blk < b1; blk++) {
            uint64_t hi_mask = blk << klo;

            act_sz = 0;
            int has_start = 0;
            for (int v = 0; v < M; v++) {
                v_alive[v] = (v < klo) ? 1 : (uint8_t)((hi_mask >> v) & 1ull);
                if (v_alive[v]) {
                    act_v[act_sz++] = v;
                    if (is_st_g[v]) has_start = 1;
                }
            }
            if (!has_start || act_sz == 0) continue;

            for (int idx = 0; idx < act_sz; idx++) {
                int v = act_v[idx];
                int dv = 0;
                for (int k = 0; k < deg_g[v]; k++) {
                    int nb = nbr_g[v][k];
                    if (v_alive[nb]) act_nbr[v][dv++] = nb;
                }
                act_deg[v] = dv;
            }

            int pop_hi = __builtin_popcountll(hi_mask);

            for (int ib = 0; ib < n_inner_batches; ib++) {
                uint64_t lo_base = (uint64_t)(ib << 3);
                int sgn_lane[8];
                for (int o = 0; o < klo; o++) {
                    uint64_t m_arr[8];
                    for (int l = 0; l < 8; l++) {
                        m_arr[l] = (((lo_base + (uint64_t)l) >> o) & 1ull) ? ~0ull : 0ull;
                    }
                    memcpy(&mask_lo[o], m_arr, 64);
                }
                for (int l = 0; l < 8; l++) {
                    uint64_t sub = hi_mask | (lo_base + (uint64_t)l);
                    if (sub == 0) sgn_lane[l] = 0;
                    else {
                        int pop = pop_hi + __builtin_popcountll(lo_base + (uint64_t)l);
                        sgn_lane[l] = ((M - pop) & 1) ? -1 : 1;
                    }
                }

                for (int idx = 0; idx < act_sz; idx++) {
                    int v = act_v[idx];
                    v8 mv = (v < klo) ? (one & mask_lo[v]) : one;
                    x[v] = is_st_g[v] ? mv : zero;
                    y[v] = mv;
                }

                for (int step = 0; step < L1; step++) {
                    for (int idx = 0; idx < act_sz; idx++) {
                        int v = act_v[idx];
                        v8 s = zero;
                        int dv = act_deg[v];
                        const int *nb = act_nbr[v];
                        for (int k = 0; k < dv; k++) {
                            s += x[nb[k]];
#ifdef MODP
                            if ((k & 3) == 3) s = vred(s);
#endif
                        }
#ifdef MODP
                        s = vred(s);
#endif
                        nx[v] = (v < klo) ? (s & mask_lo[v]) : s;
                    }
                    for (int idx = 0; idx < act_sz; idx++) {
                        int v = act_v[idx];
                        x[v] = nx[v];
                    }
                }

                for (int step = 0; step < L2; step++) {
                    for (int idx = 0; idx < act_sz; idx++) {
                        int v = act_v[idx];
                        v8 s = zero;
                        int dv = act_deg[v];
                        const int *nb = act_nbr[v];
                        for (int k = 0; k < dv; k++) {
                            s += y[nb[k]];
#ifdef MODP
                            if ((k & 3) == 3) s = vred(s);
#endif
                        }
#ifdef MODP
                        s = vred(s);
#endif
                        ny[v] = (v < klo) ? (s & mask_lo[v]) : s;
                    }
                    for (int idx = 0; idx < act_sz; idx++) {
                        int v = act_v[idx];
                        y[v] = ny[v];
                    }
                }

#ifdef MODP
                u128 dot_lanes[8] = {0};
                for (int idx = 0; idx < act_sz; idx++) {
                    int v = act_v[idx];
                    uint64_t xv[8], yv[8];
                    memcpy(xv, &x[v], 64);
                    memcpy(yv, &y[v], 64);
                    for (int l = 0; l < 8; l++) dot_lanes[l] += (u128)xv[l] * (u128)yv[l];
                }
                for (int l = 0; l < 8; l++) {
                    if (sgn_lane[l] == 0) continue;
                    uint64_t d = (uint64_t)(dot_lanes[l] % P61);
                    if (sgn_lane[l] > 0) {
                        acc += d;
                        if (acc >= P61) acc -= P61;
                    } else {
                        acc = (acc >= d) ? (acc - d) : (acc + P61 - d);
                    }
                }
#else
                uint64_t dot_lanes[8] = {0};
                for (int idx = 0; idx < act_sz; idx++) {
                    int v = act_v[idx];
                    v8 prod = x[v] * y[v];
                    uint64_t pv[8];
                    memcpy(pv, &prod, 64);
                    for (int l = 0; l < 8; l++) dot_lanes[l] += pv[l];
                }
                for (int l = 0; l < 8; l++) {
                    acc += (uint64_t)sgn_lane[l] * dot_lanes[l];
                }
#endif
            }
        }
    }
    arg->partial = acc;
    return NULL;
}

static uint64_t solve_job(int nthreads) {
    if (M_g < 8) return solve_small_scalar();
    int klo = (M_g == 8) ? 3 : 6;
    uint64_t total_blks = 1ull << (M_g - klo);
    uint64_t next_blk = 0;

    if (total_blks < (uint64_t)nthreads) nthreads = (int)total_blks;
    if (nthreads < 1) nthreads = 1;

    struct ThreadArg *args = (struct ThreadArg *)calloc((size_t)nthreads, sizeof(struct ThreadArg));
    pthread_t *tids = (pthread_t *)calloc((size_t)nthreads, sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) {
        args[t].total_blks = total_blks;
        args[t].next_blk = &next_blk;
        args[t].k_lo = klo;
        pthread_create(&tids[t], NULL, worker, &args[t]);
    }
    uint64_t total = 0;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(tids[t], NULL);
#ifdef MODP
        total += args[t].partial;
        if (total >= P61) total -= P61;
#else
        total += args[t].partial;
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
            starts_g[i] = u;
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
