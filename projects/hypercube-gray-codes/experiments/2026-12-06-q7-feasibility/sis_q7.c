/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Multi-threaded Sequential Importance Sampling (SIS) estimator for a(n), the number of
 * undirected Hamiltonian cycles of the n-cube Q_n (`sis_q7.c`).
 *
 * Unbiasedness guarantee:
 *   1. By edge-pair transitivity of B_n = Aut(Q_n), exactly 2 / (n * (n - 1)) of all undirected
 *      Hamiltonian cycles pass through the 2-edge path (c_0 = 0, c_1 = 1, c_2 = 3). Thus setting
 *      initial weight W_0 = n * (n - 1) / 2 and extending c_2 -> c_3 -> ... -> c_{N-1} with
 *      c_{N-1} ~ 0 counts every cycle with expectation E[W] = a(n).
 *   2. At step t, a candidate neighbour y of c_t is pruned ONLY when a sound necessary condition
 *      for completing to a Hamiltonian cycle fails (e.g., an unvisited non-target vertex already
 *      has 0 remaining available neighbours, or >1 neighbours of c_t have remaining degree 1 so
 *      any choice leaves a degree-0 dead end, or U \ {y} cannot connect y to 0). Pruning zero-
 *      completion branches preserves E[W] = a(n) identically.
 *   3. Among surviving candidates y_1, ..., y_k, candidate y_i is sampled with Warnsdorff
 *      importance probability p_i proportional to (rem_deg(y_i) + 0.5)^(-alpha), and W is
 *      multiplied by 1 / p_i (in log-space to avoid floating-point overflow at ~10^50).
 *
 * Calibrated on n = 4 (1344), n = 5 (906545760), n = 6 (35838213722570883870720), and run on n = 7.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <unistd.h>

#define MAXN 8
#define MAXV (1 << MAXN)

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}

/* xoshiro256** (Blackman & Vigna) with 2^128 jump() for guaranteed disjoint thread streams */
struct Rng256 {
    uint64_t s[4];
};

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next(struct Rng256 *r) {
    const uint64_t result = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return result;
}

static void rng_jump(struct Rng256 *r) {
    static const uint64_t JUMP[] = {
        0x180ec6d33cfd0abaULL, 0xd5a61266f0c9392cULL,
        0xa9582618e03fc9aaULL, 0x39abdc4529b1661cULL
    };
    uint64_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
    for (int i = 0; i < 4; i++) {
        for (int b = 0; b < 64; b++) {
            if (JUMP[i] & (1ULL << b)) {
                s0 ^= r->s[0];
                s1 ^= r->s[1];
                s2 ^= r->s[2];
                s3 ^= r->s[3];
            }
            rng_next(r);
        }
    }
    r->s[0] = s0; r->s[1] = s1; r->s[2] = s2; r->s[3] = s3;
}

static inline double rand_u01(struct Rng256 *st) {
    return (double)(rng_next(st) >> 11) * (1.0 / 9007199254740992.0);
}

struct WorkerArg {
    int n;
    long long trials;
    struct Rng256 rng;
    double alpha;
    long long hits;
    double max_logw;
    double *logws; /* store log(W) of hits for exact log-sum-exp mean and variance */
};

/* Check if target 0 is reachable from y through unvisited vertices (vis bitmask array)
 * AND all unvisited vertices lie in the same connected component of (unvisited U {0}). */
static int check_connected(int n, int N, const uint8_t *vis, int y, int rem_count) {
    uint8_t seen[MAXV];
    memset(seen, 0, N);
    int q[MAXV], h = 0, t = 0;
    q[t++] = y;
    seen[y] = 1;
    int reached = 0;
    while (h < t) {
        int u = q[h++];
        for (int j = 0; j < n; j++) {
            int v = u ^ (1 << j);
            if (!seen[v] && (v == 0 || !vis[v])) {
                seen[v] = 1;
                q[t++] = v;
                reached++;
            }
        }
    }
    /* Unvisited vertices excluding y number (rem_count - 1), plus vertex 0 -> rem_count total */
    return reached == rem_count;
}

static void *sis_worker(void *argp) {
    struct WorkerArg *arg = (struct WorkerArg *)argp;
    int n = arg->n;
    int N = 1 << n;
    struct Rng256 rng = arg->rng;
    double alpha = arg->alpha;
    double log_w0 = log(0.5 * (double)n * (double)(n - 1));

    uint8_t vis[MAXV];
    int rem_deg[MAXV]; /* available neighbours in (unvisited U {0}) */
    long long hits = 0;
    double max_lw = -1e300;
    double *buf = (double *)malloc(sizeof(double) * (size_t)arg->trials);

    for (long long tr = 0; tr < arg->trials; tr++) {
        memset(vis, 0, N);
        for (int v = 0; v < N; v++) rem_deg[v] = n;

        /* Fix c_0 = 0, c_1 = 1, c_2 = 3:
         * Vertex 0 remains open at one end (cannot be visited until step N - 1);
         * Vertex 1 is internal (visited, removed from all neighbours' rem_deg);
         * Vertex 3 is the current head c_2 (visited, removed when we step out of 3). */
        vis[0] = 1;
        vis[1] = 1;
        for (int j = 0; j < n; j++) rem_deg[1 ^ (1 << j)]--;
        /* Also edge (0, 1) is used at 0; vertex 0 needs exactly 1 more incident edge at step N-1 */

        int cur = 3;
        vis[cur] = 1;
        double lw = log_w0;
        int dead = 0;

        for (int step = 2; step < N - 1; step++) {
            /* Leaving `cur`: remove `cur` as an available future neighbour for others */
            for (int j = 0; j < n; j++) rem_deg[cur ^ (1 << j)]--;

            /* Check if 0 lost all unvisited neighbours before the last step */
            if (rem_deg[0] <= 0) { dead = 1; break; }

            int cands[MAXN], nc = 0;
            int forced = -1, nforced = 0;
            int rem_unvis = (N - 1) - step; /* number of unvisited vertices remaining */

            for (int j = 0; j < n; j++) {
                int y = cur ^ (1 << j);
                if (vis[y]) continue;
                /* If y has rem_deg[y] == 0 (now that cur was decremented), y can only go to 0?
                 * Wait: 0 is STILL counted in rem_deg[y] because we never decremented 0's neighbours!
                 * Let's verify: we NEVER decremented neighbours of 0! So rem_deg[u] for unvisited u
                 * is literally #{unvisited neighbours of u} + [u ~ 0] (since cur and all earlier
                 * internal vertices WERE decremented)!
                 * Therefore:
                 *   - If step < N - 2: after visiting y, y MUST still step to an unvisited vertex
                 *     (not 0!), whereas any OTHER unvisited neighbour y' != y not chosen now must
                 *     have rem_deg[y'] >= 2 to later be entered AND exited!
                 *   - Specifically, any unvisited neighbour y' of cur with rem_deg[y'] == 0 is already dead;
                 *     any unvisited neighbour y' of cur with rem_deg[y'] == 1 CANNOT wait for later
                 *     (if we don't visit y' right now, y' has only 1 neighbour left so it can never
                 *      have degree 2 in the cycle!), SO y' IS FORCED RIGHT NOW! */
                if (rem_deg[y] <= 0) { dead = 1; break; }
                if (rem_deg[y] == 1) {
                    forced = y;
                    nforced++;
                }
                cands[nc++] = y;
            }
            if (dead || nc == 0 || nforced > 1) { dead = 1; break; }

            int valid[MAXN], nv = 0;
            if (nforced == 1) {
                /* Check if forced move is valid (on step < N-2, forced vertex cannot ONLY have 0 as neighbour!) */
                if (step < N - 2 && (forced & (forced - 1)) == 0 && rem_deg[forced] == 1) {
                    /* Its sole remaining neighbour is 0, which closes the cycle prematurely! */
                    dead = 1; break;
                }
                if (((step & 3) == 0 || step > N - 20) && !check_connected(n, N, vis, forced, rem_unvis)) {
                    dead = 1; break;
                }
                valid[nv++] = forced;
            } else {
                for (int i = 0; i < nc; i++) {
                    int y = cands[i];
                    if (step < N - 2 && (y & (y - 1)) == 0 && rem_deg[y] == 1) continue;
                    /* Periodic connectivity filter keeps branching unbiased and eliminates split components */
                    if ((step & 7) == 0 || step >= N - 24) {
                        if (!check_connected(n, N, vis, y, rem_unvis)) continue;
                    }
                    valid[nv++] = y;
                }
            }
            if (nv == 0) { dead = 1; break; }

            int chosen;
            if (nv == 1) {
                chosen = valid[0];
            } else {
                double wts[MAXN], wsum = 0.0;
                for (int i = 0; i < nv; i++) {
                    wts[i] = pow((double)rem_deg[valid[i]] + 0.5, -alpha);
                    wsum += wts[i];
                }
                double r = rand_u01(&rng) * wsum;
                int pick = nv - 1;
                double acc = 0.0;
                for (int i = 0; i < nv; i++) {
                    acc += wts[i];
                    if (r <= acc) { pick = i; break; }
                }
                chosen = valid[pick];
                lw -= log(wts[pick] / wsum);
            }
            cur = chosen;
            vis[cur] = 1;
        }

        if (!dead) {
            /* Step N - 1: cur must be adjacent to 0 (i.e. cur is a power of 2, != 1 since vis[1]=1) */
            if (cur != 0 && (cur & (cur - 1)) == 0) {
                buf[hits++] = lw;
                if (lw > max_lw) max_lw = lw;
            }
        }
    }

    arg->hits = hits;
    arg->max_logw = max_lw;
    arg->logws = buf;
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: sis_q7 <n> <total_trials> [alpha=1.2] [seed=20261206]\n");
        return 1;
    }
    int n = atoi(argv[1]);
    long long total_trials = atoll(argv[2]);
    double alpha = argc > 3 ? atof(argv[3]) : 1.2;
    uint64_t base_seed = argc > 4 ? strtoull(argv[4], NULL, 10) : 20261206ull;

    int nthreads = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (nthreads < 1) nthreads = 4;
    if (nthreads > 64) nthreads = 64;

    pthread_t tids[64];
    struct WorkerArg args[64];
    struct Rng256 master_rng;
    uint64_t sm = base_seed;
    for (int i = 0; i < 4; i++) master_rng.s[i] = splitmix64(&sm);
    for (int t = 0; t < nthreads; t++) {
        long long t0 = (total_trials * t) / nthreads;
        long long t1 = (total_trials * (t + 1)) / nthreads;
        args[t].n = n;
        args[t].trials = t1 - t0;
        args[t].rng = master_rng;
        rng_jump(&master_rng);
        args[t].alpha = alpha;
        args[t].hits = 0;
        args[t].max_logw = -1e300;
        args[t].logws = NULL;
        pthread_create(&tids[t], NULL, sis_worker, &args[t]);
    }

    long long total_hits = 0;
    double global_max = -1e300;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(tids[t], NULL);
        total_hits += args[t].hits;
        if (args[t].hits > 0 && args[t].max_logw > global_max) global_max = args[t].max_logw;
    }

    if (total_hits == 0) {
        printf("n=%d trials=%lld hits=0\n", n, total_trials);
        return 0;
    }

    /* Stable log-sum-exp for sample mean and variance over all total_trials (including 0-weight misses!) */
    long double sum_exp = 0.0L, sum_exp2 = 0.0L;
    for (int t = 0; t < nthreads; t++) {
        for (long long i = 0; i < args[t].hits; i++) {
            long double x = expl((long double)(args[t].logws[i] - global_max));
            sum_exp += x;
            sum_exp2 += x * x;
        }
        free(args[t].logws);
    }

    long double Ntr = (long double)total_trials;
    long double mean_scaled = sum_exp / Ntr;
    long double var_scaled = (sum_exp2 / Ntr) - (mean_scaled * mean_scaled);
    if (var_scaled < 0.0L) var_scaled = 0.0L;
    long double se_scaled = sqrtl(var_scaled / Ntr);
    long double rel_se = se_scaled / mean_scaled;
    long double ess = (sum_exp * sum_exp) / sum_exp2;

    long double log_est = (long double)global_max + logl(mean_scaled);
    long double log10_est = log_est / logl(10.0L);
    long double log2_est = log_est / logl(2.0L);
    long double mantissa = powl(10.0L, log10_est - floorl(log10_est));
    int exp10 = (int)floorl(log10_est);

    printf(
        "n=%d trials=%lld hits=%lld (%.2f%%) ESS=%.1Lf\n"
        "  estimate = %.5Lf * 10^%d  (rel_SE = %.3Lf%%)\n"
        "  log10(a(%d)) = %.5Lf +- %.5Lf,  log2(a(%d)) = %.4Lf +- %.4Lf\n",
        n, total_trials, total_hits, 100.0 * (double)total_hits / (double)total_trials, ess,
        mantissa, exp10, 100.0L * rel_se,
        n, log10_est, rel_se / logl(10.0L), n, log2_est, rel_se / logl(2.0L)
    );
    return 0;
}
