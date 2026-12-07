/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Multi-threaded Sequential Importance Sampling (SIS) estimator for all half-turn (`C`) and
 * reflection (`P`) involution quotient jobs produced by `prep_gen.py inv <n>` (`sis_q7_inv.c`).
 *
 * Unbiasedness guarantee:
 *   1. For `C` jobs on M >= 4 vertices, every undirected simple Hamiltonian cycle visits vertex 0
 *      with 2 directed orientations (W_0 = 0.5). Along a completed simple cycle e_0, ..., e_{M-1},
 *      the exact number of odd-holonomy multigraph lifts is (\prod a(e_i) - \prod b(e_i)) / 2,
 *      evaluated in exact 128-bit integer arithmetic. Thus E[W] = F_half(g) identically.
 *   2. For `P` jobs on M >= 4 vertices with endpoint set A, every directed Hamiltonian path from A
 *      to A starts at a unique v_0 in A (sampled uniformly with W_0 = |A|) and ends at v_{M-1} in A,
 *      with bundle weight \prod_{i=0}^{M-2} a(e_i). Thus E[W] = W_P(g) = 2 * F_refl(g) identically
 *      (matching `inv_n<n>.txt` and `burnside.py`, where Fix(g) = F_refl(g) = W_P(g) / 2).
 *   3. All lookahead pruning rules (zero available degree, forced degree-1 non-endpoints, premature
 *      closure, and BFS reachability) prune ONLY zero-completion branches, preserving E[W] exactly.
 *   4. Independent thread streams use Blackman-Vigna `xoshiro256**` with 2^128-step `rng_jump()`.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <unistd.h>

#define MAXM 128

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}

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

struct Job {
    char kind; /* 'C' or 'P' */
    char label[128];
    long long cls;
    int M;
    int deg[MAXM];
    int adj[MAXM][MAXM];
    int ea[MAXM][MAXM];
    int eb[MAXM][MAXM];
    int nA;
    int A[MAXM];
    uint8_t inA[MAXM];
};

struct WorkerArg {
    const struct Job *job;
    long long trials;
    struct Rng256 rng;
    double alpha;
    long long hits;
    double max_logw;
    double *logws;
};

/* For C jobs: check if (unvisited \ {y}) U {0} is connected and reachable from y (vis[y] is 0 on entry). */
static int check_conn_c(const struct Job *jb, const uint8_t *vis, int y, int rem_unvis) {
    int M = jb->M;
    uint8_t seen[MAXM];
    memset(seen, 0, (size_t)M);
    int q[MAXM], h = 0, t = 0;
    q[t++] = y;
    seen[y] = 1;
    int reached = 0;
    while (h < t) {
        int u = q[h++];
        int d = jb->deg[u];
        for (int i = 0; i < d; i++) {
            int v = jb->adj[u][i];
            if (!seen[v] && (v == 0 || !vis[v])) {
                seen[v] = 1;
                q[t++] = v;
                reached++;
            }
        }
    }
    /* (rem_unvis - 1) unvisited vertices other than y, plus vertex 0 -> rem_unvis total */
    return reached == rem_unvis;
}

/* For P jobs (step < M - 2): check if all unvisited vertices are reachable from y inside unvisited,
 * AND at least one unvisited vertex != y belongs to A. */
static int check_conn_p(const struct Job *jb, const uint8_t *vis, int y, int rem_unvis) {
    int M = jb->M;
    uint8_t seen[MAXM];
    memset(seen, 0, (size_t)M);
    int q[MAXM], h = 0, t = 0;
    q[t++] = y;
    seen[y] = 1;
    int reached = 1;
    int has_end = 0;
    while (h < t) {
        int u = q[h++];
        int d = jb->deg[u];
        for (int i = 0; i < d; i++) {
            int v = jb->adj[u][i];
            if (!seen[v] && !vis[v]) {
                seen[v] = 1;
                q[t++] = v;
                reached++;
                if (jb->inA[v]) has_end = 1;
            }
        }
    }
    return (reached == rem_unvis) && has_end;
}

static void *sis_worker(void *argp) {
    struct WorkerArg *arg = (struct WorkerArg *)argp;
    const struct Job *jb = arg->job;
    int M = jb->M;
    struct Rng256 rng = arg->rng;
    double alpha = arg->alpha;

    uint8_t vis[MAXM];
    int unvis_deg[MAXM];
    uint8_t adj0[MAXM];
    for (int u = 0; u < M; u++) adj0[u] = (jb->ea[u][0] > 0) ? 1 : 0;

    long long hits = 0;
    double max_lw = -1e300;
    double *buf = (double *)malloc(sizeof(double) * (size_t)(arg->trials > 0 ? arg->trials : 1));

    if (jb->kind == 'C') {
        double log_w0 = log(0.5);
        for (long long tr = 0; tr < arg->trials; tr++) {
            memset(vis, 0, (size_t)M);
            vis[0] = 1;
            for (int u = 0; u < M; u++) unvis_deg[u] = jb->deg[u] - (int)adj0[u];
            int rem0 = jb->deg[0];

            int cur = 0;
            double lw = log_w0;
            __int128 prod_a = 1, prod_b = 1;
            int dead = 0;

            for (int step = 0; step < M - 1; step++) {
                int rem_unvis = (M - 1) - step;
                if (step == 0 && rem0 < 2) { dead = 1; break; }
                if (step >= 1 && rem0 < 1) { dead = 1; break; }

                int valid[MAXM], nv = 0;
                if (step == M - 2) {
                    int d = jb->deg[cur];
                    for (int i = 0; i < d; i++) {
                        int y = jb->adj[cur][i];
                        if (!vis[y] && adj0[y]) valid[nv++] = y;
                    }
                } else if (step == 0) {
                    int d = jb->deg[0];
                    for (int i = 0; i < d; i++) {
                        int y = jb->adj[0][i];
                        if (!vis[y] && unvis_deg[y] >= 1) valid[nv++] = y;
                    }
                } else {
                    int cands[MAXM], nc = 0;
                    int forced = -1, nforced = 0;
                    int d = jb->deg[cur];
                    for (int i = 0; i < d; i++) {
                        int y = jb->adj[cur][i];
                        if (vis[y]) continue;
                        int avail = unvis_deg[y] + (int)adj0[y];
                        if (avail <= 0) { dead = 1; break; }
                        if (avail == 1) {
                            forced = y;
                            nforced++;
                        }
                        cands[nc++] = y;
                    }
                    if (dead || nc == 0 || nforced > 1) { dead = 1; break; }
                    if (nforced == 1) {
                        if (unvis_deg[forced] < 1) { dead = 1; break; }
                        if (((step & 3) == 0 || step >= M - 24) &&
                            !check_conn_c(jb, vis, forced, rem_unvis)) {
                            dead = 1; break;
                        }
                        valid[nv++] = forced;
                    } else {
                        for (int i = 0; i < nc; i++) {
                            int y = cands[i];
                            if (unvis_deg[y] < 1) continue;
                            if (((step & 7) == 0 || step >= M - 24) &&
                                !check_conn_c(jb, vis, y, rem_unvis)) continue;
                            valid[nv++] = y;
                        }
                    }
                }
                if (nv == 0) { dead = 1; break; }

                int chosen;
                if (nv == 1) {
                    chosen = valid[0];
                } else {
                    double wts[MAXM], wsum = 0.0;
                    for (int i = 0; i < nv; i++) {
                        int y = valid[i];
                        int avail = unvis_deg[y] + (int)adj0[y];
                        wts[i] = pow((double)avail + 0.5, -alpha);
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

                prod_a *= (__int128)jb->ea[cur][chosen];
                prod_b *= (__int128)jb->eb[cur][chosen];
                vis[chosen] = 1;
                if (adj0[chosen]) rem0--;
                int dc = jb->deg[chosen];
                for (int i = 0; i < dc; i++) unvis_deg[jb->adj[chosen][i]]--;
                cur = chosen;
            }

            if (!dead && adj0[cur]) {
                prod_a *= (__int128)jb->ea[cur][0];
                prod_b *= (__int128)jb->eb[cur][0];
                __int128 mult = (prod_a - prod_b) / 2;
                if (mult > 0) {
                    double ltot = lw + log((double)mult);
                    buf[hits++] = ltot;
                    if (ltot > max_lw) max_lw = ltot;
                }
            }
        }
    } else {
        /* P job: directed Hamiltonian paths from A to A (W_P = 2 * Fix_refl) */
        if (jb->nA == 0) {
            arg->hits = 0; arg->max_logw = max_lw; arg->logws = buf;
            return NULL;
        }
        double log_w0 = log((double)jb->nA);
        for (long long tr = 0; tr < arg->trials; tr++) {
            memset(vis, 0, (size_t)M);
            for (int u = 0; u < M; u++) unvis_deg[u] = jb->deg[u];

            int idx0 = (int)(rng_next(&rng) % (uint64_t)jb->nA);
            int cur = jb->A[idx0];
            vis[cur] = 1;
            int dc0 = jb->deg[cur];
            for (int i = 0; i < dc0; i++) unvis_deg[jb->adj[cur][i]]--;

            double lw = log_w0;
            __int128 prod_a = 1;
            int dead = 0;

            for (int step = 0; step < M - 1; step++) {
                int rem_unvis = (M - 1) - step;
                int valid[MAXM], nv = 0;

                if (step == M - 2) {
                    int d = jb->deg[cur];
                    for (int i = 0; i < d; i++) {
                        int y = jb->adj[cur][i];
                        if (!vis[y] && jb->inA[y]) valid[nv++] = y;
                    }
                } else {
                    int cands[MAXM], nc = 0;
                    int forced = -1, nforced = 0;
                    int d = jb->deg[cur];
                    for (int i = 0; i < d; i++) {
                        int y = jb->adj[cur][i];
                        if (vis[y]) continue;
                        if (unvis_deg[y] <= 0) { dead = 1; break; }
                        if (!jb->inA[y] && unvis_deg[y] == 1) {
                            forced = y;
                            nforced++;
                        }
                        cands[nc++] = y;
                    }
                    if (dead || nc == 0 || nforced > 1) { dead = 1; break; }
                    if (nforced == 1) {
                        if (((step & 3) == 0 || step >= M - 24) &&
                            !check_conn_p(jb, vis, forced, rem_unvis)) {
                            dead = 1; break;
                        }
                        valid[nv++] = forced;
                    } else {
                        for (int i = 0; i < nc; i++) {
                            int y = cands[i];
                            if (((step & 7) == 0 || step >= M - 24) &&
                                !check_conn_p(jb, vis, y, rem_unvis)) continue;
                            valid[nv++] = y;
                        }
                    }
                }
                if (nv == 0) { dead = 1; break; }

                int chosen;
                if (nv == 1) {
                    chosen = valid[0];
                } else {
                    double wts[MAXM], wsum = 0.0;
                    for (int i = 0; i < nv; i++) {
                        int y = valid[i];
                        /* Endpoint bonus +1 in Warnsdorff heuristic since vertices in A can finish at degree 1 */
                        double eff = (double)unvis_deg[y] + (jb->inA[y] ? 1.0 : 0.0);
                        wts[i] = pow(eff + 0.5, -alpha);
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

                prod_a *= (__int128)jb->ea[cur][chosen];
                vis[chosen] = 1;
                int dc = jb->deg[chosen];
                for (int i = 0; i < dc; i++) unvis_deg[jb->adj[chosen][i]]--;
                cur = chosen;
            }

            if (!dead && jb->inA[cur] && prod_a > 0) {
                double ltot = lw + log((double)prod_a);
                buf[hits++] = ltot;
                if (ltot > max_lw) max_lw = ltot;
            }
        }
    }

    arg->hits = hits;
    arg->max_logw = max_lw;
    arg->logws = buf;
    return NULL;
}

static void parse_int_line(const char *line, int *arr, int *cnt) {
    *cnt = 0;
    const char *p = line;
    while (*p) {
        while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
        if (!*p) break;
        char *endp;
        long v = strtol(p, &endp, 10);
        if (endp == p) break;
        arr[(*cnt)++] = (int)v;
        p = endp;
    }
}

int main(int argc, char **argv) {
    long long total_trials = (argc > 1) ? atoll(argv[1]) : 200000LL;
    double alpha = (argc > 2) ? atof(argv[2]) : 1.2;
    uint64_t base_seed = (argc > 3) ? strtoull(argv[3], NULL, 10) : 20261206ULL;
    int nthreads = (argc > 4) ? atoi(argv[4]) : (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 64) nthreads = 64;

    int n, nj;
    if (scanf("%d %d", &n, &nj) != 2) return 1;

    uint64_t G = (1ULL << n);
    for (int i = 2; i <= n; i++) G *= (uint64_t)i;

    printf("=== SIS Involution Quotient Estimator: Q_%d (%d active jobs, trials/job=%lld, alpha=%.2f, seed=%llu, threads=%d) ===\n",
           n, nj, total_trials, alpha, (unsigned long long)base_seed, nthreads);

    struct Rng256 master_rng;
    uint64_t sm = base_seed ^ ((uint64_t)n * 0xD1B54A32D192ED03ULL);
    for (int i = 0; i < 4; i++) master_rng.s[i] = splitmix64(&sm);

    double sum_burnside_fix = 0.0;
    double var_burnside_fix = 0.0;

    for (int jb_idx = 0; jb_idx < nj; jb_idx++) {
        struct Job jb;
        memset(&jb, 0, sizeof(jb));
        char kstr[8];
        int E, L;
        if (scanf("%7s %127s %lld %d %d %d", kstr, jb.label, &jb.cls, &jb.M, &E, &L) != 6) return 1;
        jb.kind = kstr[0];
        for (int e = 0; e < E; e++) {
            int u, v, a, b;
            if (scanf("%d %d %d %d", &u, &v, &a, &b) != 4) return 1;
            if (jb.ea[u][v] == 0) {
                jb.adj[u][jb.deg[u]++] = v;
            }
            jb.ea[u][v] = a;
            jb.eb[u][v] = b;
        }
        int ch;
        while ((ch = getchar()) != '\n' && ch != EOF) {}
        char lineA[16384], lineB[16384];
        if (!fgets(lineA, sizeof(lineA), stdin)) return 1;
        if (!fgets(lineB, sizeof(lineB), stdin)) return 1;
        parse_int_line(lineA, jb.A, &jb.nA);
        for (int i = 0; i < jb.nA; i++) jb.inA[jb.A[i]] = 1;

        pthread_t tids[64];
        struct WorkerArg args[64];
        long long rem = total_trials;
        for (int t = 0; t < nthreads; t++) {
            long long share = rem / (nthreads - t);
            rem -= share;
            args[t].job = &jb;
            args[t].trials = share;
            args[t].rng = master_rng;
            rng_jump(&master_rng);
            args[t].alpha = alpha;
            args[t].hits = 0;
            args[t].max_logw = -1e300;
            args[t].logws = NULL;
            pthread_create(&tids[t], NULL, sis_worker, &args[t]);
        }

        long long tot_hits = 0;
        double max_lw = -1e300;
        for (int t = 0; t < nthreads; t++) {
            pthread_join(tids[t], NULL);
            tot_hits += args[t].hits;
            if (args[t].hits > 0 && args[t].max_logw > max_lw) max_lw = args[t].max_logw;
        }

        double est_W = 0.0, se_W = 0.0, ess = 0.0;
        if (tot_hits > 0) {
            long double s1 = 0.0L, s2 = 0.0L;
            for (int t = 0; t < nthreads; t++) {
                for (long long i = 0; i < args[t].hits; i++) {
                    long double x = expl((long double)(args[t].logws[i] - max_lw));
                    s1 += x;
                    s2 += x * x;
                }
            }
            long double T = (long double)total_trials;
            long double mean_scaled = s1 / T;
            long double var_scaled = (s2 / T - mean_scaled * mean_scaled) / T;
            if (var_scaled < 0.0L) var_scaled = 0.0L;
            long double se_scaled = sqrtl(var_scaled);
            ess = (double)((s1 * s1) / s2);
            long double scale = expl((long double)max_lw);
            est_W = (double)(mean_scaled * scale);
            se_W = (double)(se_scaled * scale);
        }

        for (int t = 0; t < nthreads; t++) free(args[t].logws);

        /* Fix(g) = W for C jobs, and W / 2 for P jobs */
        double fix_factor = (jb.kind == 'P') ? 0.5 : 1.0;
        double est_fix = est_W * fix_factor;
        double se_fix = se_W * fix_factor;
        double rel = (est_W > 0.0) ? (100.0 * se_W / est_W) : 0.0;

        printf("  %c %-16s | |Cl|=%4lld | hits=%7lld/%lld (%5.2f%%) ESS=%7.1f | W_hat=%.6e +/- %.3e (%5.2f%%) | Fix_hat=%.6e\n",
               jb.kind, jb.label, jb.cls, tot_hits, total_trials,
               100.0 * (double)tot_hits / (double)total_trials, ess,
               est_W, se_W, rel, est_fix);
        fflush(stdout);

        sum_burnside_fix += (double)jb.cls * est_fix;
        var_burnside_fix += ((double)jb.cls * se_fix) * ((double)jb.cls * se_fix);
    }

    double se_burnside = sqrt(var_burnside_fix);
    printf("\nTotal involution Burnside sum_{ord(g)=2} Fix(g) = %.6e +/- %.3e\n",
           sum_burnside_fix, se_burnside);
    printf("Normalized sum_{ord(g)=2} Fix(g) / |B_%d|       = %.6e +/- %.3e\n",
           n, sum_burnside_fix / (double)G, se_burnside / (double)G);
    return 0;
}
