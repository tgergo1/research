/*
 * Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0
 *
 * count5.c: a third, independent counter for the order-4 jobs (README.md, "Third counter").
 *
 * Input: the output of `prep4.py n --elements`: for each job its kind, label and weight and
 * the vertex permutations of the generators (h for a C job; g, s for a P job). The program
 * does not read the jobs file of count4.c / fdp.cpp: it checks the group elements (affine
 * automorphisms of Q_n, orders, no fixed vertices, commuting, and the signed cycle types of
 * the label), builds the quotient multigraph itself, and counts by dynamic programming over
 * vertex subsets (Held-Karp), one subset size at a time, with 16-bit arithmetic:
 *
 *   C job (H = <h>, order 4): directed Hamiltonian cycles of Q_n/H through vertex 0, once with
 *     edge weights m(i,j) (number of edges from orbit i to orbit j at the representative of
 *     i) and once with chi(i,j) = sum of (-1)^l over these edges, the edge going to h^l of
 *     the representative of j. F = (D_1 - D_chi)/4 is the number of Hamiltonian cycles of
 *     the quotient with odd holonomy (Lemma Q1); printed modulo 2^14.
 *   P job (V = {1, g, s, sg}): Hamiltonian paths of Q_n/V from a vertex [x] with x ~ s(x)
 *     to a vertex [y] with y ~ sg(y), oriented (Lemma Q3); printed modulo 2^16.
 *
 * Output per job: kind label weight residue bits   (residue = F mod 2^bits).
 *
 * Compiled with -DMODP, all arithmetic is modulo the prime p = 65521 instead (still 16-bit
 * storage), and the output is: kind label weight residue p65521   (residue = F mod p). The
 * 2-adic residues carry little information when F is divisible by a high power of 2; the
 * residues modulo p test the counts themselves.
 * Usage: count5 elements.txt [threads [first_job [last_job]]]
 * Memory: about 2 * C(U, U/2) * U/2 * 2 bytes, U = number of free vertices (31 for a C job
 * and 32 for a P job of n = 7: about 19 and 39 GB).
 */
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 7
#define MAXV (1 << MAXN)
#define MAXM 33

static int n, N;
#ifdef MODP
#define P 65521u
#define RED(x) ((uint16_t)((x) % P))
#else
#define RED(x) ((uint16_t)(x))
#endif
static uint64_t binom[65][65];

static void die(const char *msg, int job) {
    fprintf(stderr, "count5: job %d: %s\n", job, msg);
    exit(2);
}

/* ---------- group elements ---------- */

typedef struct { int t[MAXV]; } perm;

static perm compose(const perm *a, const perm *b) { /* a o b */
    perm c;
    for (int x = 0; x < N; x++) c.t[x] = a->t[b->t[x]];
    return c;
}
static int is_id(const perm *a) {
    for (int x = 0; x < N; x++) if (a->t[x] != x) return 0;
    return 1;
}
static int eq(const perm *a, const perm *b) { return memcmp(a->t, b->t, sizeof(int) * N) == 0; }
static int nfix(const perm *a) {
    int k = 0;
    for (int x = 0; x < N; x++) k += a->t[x] == x;
    return k;
}
static int adjacent(int x, int y) {
    int d = x ^ y;
    return d && !(d & (d - 1));
}

/* Check that a is an affine automorphism x -> P(x) xor t and write its signed cycle type as
 * in prep4.py: cycles (length, sign) sorted, sign '-' if the bits of t on the cycle have odd
 * parity; "1+2-" etc. */
static void signed_type(const perm *a, char *out, int job) {
    int t = a->t[0], col[MAXN], used = 0;
    for (int j = 0; j < n; j++) {
        col[j] = a->t[1 << j] ^ t;
        if (!col[j] || (col[j] & (col[j] - 1)) || (used & col[j])) die("not affine", job);
        used |= col[j];
    }
    for (int x = 0; x < N; x++) {
        int y = t;
        for (int j = 0; j < n; j++) if (x >> j & 1) y ^= col[j];
        if (a->t[x] != y) die("not affine", job);
    }
    int p[MAXN], seen[MAXN] = {0}, L[MAXN], S[MAXN], k = 0;
    for (int j = 0; j < n; j++) p[j] = __builtin_ctz(col[j]);
    for (int j = 0; j < n; j++) {
        if (seen[j]) continue;
        int len = 0, sg = 0, i = j;
        while (!seen[i]) { seen[i] = 1; sg ^= t >> p[i] & 1; i = p[i]; len++; }
        L[k] = len; S[k] = sg; k++;
    }
    for (int i = 0; i < k; i++) /* sort by (length, sign) */
        for (int j = i + 1; j < k; j++)
            if (L[j] < L[i] || (L[j] == L[i] && S[j] < S[i])) {
                int a1 = L[i], b1 = S[i];
                L[i] = L[j]; S[i] = S[j]; L[j] = a1; S[j] = b1;
            }
    out[0] = 0;
    for (int i = 0; i < k; i++) sprintf(out + strlen(out), "%d%c", L[i], S[i] ? '-' : '+');
}

/* ---------- subsets in colex order ---------- */

static uint64_t rank_of(uint64_t T) {
    uint64_t r = 0;
    int i = 0;
    while (T) { int b = __builtin_ctzll(T); r += binom[b][i + 1]; i++; T &= T - 1; }
    return r;
}
static uint64_t unrank(uint64_t r, int k, int U) {
    uint64_t T = 0;
    for (int i = k; i >= 1; i--) {
        int b = i - 1;
        while (b + 1 < U && binom[b + 1][i] <= r) b++;
        r -= binom[b][i];
        T |= 1ULL << b;
    }
    return T;
}
static uint64_t next_subset(uint64_t T) { /* Gosper */
    uint64_t c = T & -T, r = T + c;
    return (((r ^ T) >> 2) / c) | r;
}

/* ---------- the dynamic programme ---------- */

static int U;                    /* universe: bits 0..U-1 */
static uint16_t W[MAXM][MAXM];   /* weight of the step from universe element v to w */
static int nb[MAXM][MAXM], nnb[MAXM]; /* in-neighbours v of w (W[v][w] != 0) */
static uint16_t *prev, *cur;
static int layer;                /* computing subsets of size layer from size layer - 1 */
static int nthreads;

typedef struct { uint64_t lo, hi; } range;

static void *work(void *arg) {
    range *rg = arg;
    int k = layer;
    if (rg->lo >= rg->hi) return NULL;
    uint64_t T = unrank(rg->lo, k, U);
    if (rank_of(T) != rg->lo || __builtin_popcountll(T) != k) {
        fprintf(stderr, "count5: ranking error\n");
        exit(2);
    }
    for (uint64_t r = rg->lo; r < rg->hi; r++, T = (r < rg->hi ? next_subset(T) : T)) {
        int el[MAXM];
        uint64_t pre[MAXM + 1], suf[MAXM + 1];
        int m = 0;
        for (uint64_t x = T; x; x &= x - 1) el[m++] = __builtin_ctzll(x);
        pre[0] = 0;
        for (int i = 0; i < m; i++) pre[i + 1] = pre[i] + binom[el[i]][i + 1];
        suf[m] = 0;
        for (int i = m - 1; i >= 0; i--) suf[i] = suf[i + 1] + (i ? binom[el[i]][i] : 0);
        uint16_t *out = cur + r * (uint64_t)k;
        for (int j = 0; j < m; j++) {          /* last vertex w = el[j] */
            int w = el[j];
            uint64_t rr = pre[j] + suf[j + 1]; /* rank of T \ {w} (size k - 1) */
            const uint16_t *in = prev + rr * (uint64_t)(k - 1);
            uint64_t acc = 0;
            for (int q = 0; q < nnb[w]; q++) {
                int v = nb[w][q];
                if (!(T >> v & 1) || v == w) continue;
                int idx = __builtin_popcountll(T & ((1ULL << v) - 1)) - (w < v);
                acc += (uint64_t)W[v][w] * in[idx];
            }
            out[j] = RED(acc);
        }
    }
    return NULL;
}

/* init[b]: value of the one-element subset {b}; returns the full-set row (U values). */
static uint16_t *run_dp(const uint16_t *init, int job) {
    prev = malloc(sizeof(uint16_t) * U);
    if (!prev) die("out of memory", job);
    for (int b = 0; b < U; b++) prev[b] = init[b]; /* subset {b} has rank b */
    for (layer = 2; layer <= U; layer++) {
        uint64_t cnt = binom[U][layer];
        cur = malloc(sizeof(uint16_t) * cnt * layer);
        if (!cur) die("out of memory", job);
        pthread_t th[256];
        range rg[256];
        for (int i = 0; i < nthreads; i++) {
            rg[i].lo = cnt * i / nthreads;
            rg[i].hi = cnt * (i + 1) / nthreads;
            if (pthread_create(&th[i], NULL, work, &rg[i])) die("pthread_create failed", job);
        }
        for (int i = 0; i < nthreads; i++)
            if (pthread_join(th[i], NULL)) die("pthread_join failed", job);
        free(prev);
        prev = cur;
    }
    return prev;
}

static uint16_t wt(int x) { /* an integer weight as a residue */
#ifdef MODP
    return (uint16_t)(((x % (int)P) + (int)P) % (int)P);
#else
    return (uint16_t)x;
#endif
}

static void set_neighbours(void) {
    for (int w = 0; w < U; w++) {
        nnb[w] = 0;
        for (int v = 0; v < U; v++) if (v != w && W[v][w]) nb[w][nnb[w]++] = v;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: count5 elements.txt [threads [first [last]]]\n"); return 1; }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror(argv[1]); return 1; }
    nthreads = argc > 2 ? atoi(argv[2]) : 1;
    if (nthreads < 1 || nthreads > 256) nthreads = 1;
    int first = argc > 3 ? atoi(argv[3]) : 0, last = argc > 4 ? atoi(argv[4]) : 1 << 30;
    for (int i = 0; i <= 64; i++) {
        binom[i][0] = 1;
        for (int j = 1; j <= i; j++) binom[i][j] = binom[i - 1][j - 1] + (j <= i - 1 ? binom[i - 1][j] : 0);
    }
    int njobs;
    if (fscanf(f, "%d %d", &n, &njobs) != 2 || n < 3 || n > MAXN) { fprintf(stderr, "bad header\n"); return 1; }
    N = 1 << n;
    for (int job = 0; job < njobs; job++) {
        char kind[4], label[128], weight[64];
        if (fscanf(f, "%3s %127s %63s", kind, label, weight) != 3) die("bad job header", job);
        int ng = kind[0] == 'C' ? 1 : 2;
        perm gen[2];
        for (int i = 0; i < ng; i++)
            for (int x = 0; x < N; x++)
                if (fscanf(f, "%d", &gen[i].t[x]) != 1 || gen[i].t[x] < 0 || gen[i].t[x] >= N) die("bad element", job);
        if (job < first || job > last) continue;
        for (int i = 0; i < ng; i++) { /* a bijection preserving adjacency */
            int seen[MAXV] = {0};
            for (int x = 0; x < N; x++) {
                if (seen[gen[i].t[x]]++) die("not a bijection", job);
                for (int j = 0; j < n; j++)
                    if (!adjacent(gen[i].t[x], gen[i].t[x ^ (1 << j)])) die("not an automorphism", job);
            }
        }
        /* group elements G[0..order-1], with checks */
        perm G[4];
        int order = 4;
        char lab[256], s1[64], s2[64], s3[64];
        memset(&G[0], 0, sizeof(perm));
        for (int x = 0; x < N; x++) G[0].t[x] = x;
        if (kind[0] == 'C') {
            G[1] = gen[0]; G[2] = compose(&G[1], &G[1]); G[3] = compose(&G[2], &G[1]);
            perm h4 = compose(&G[3], &G[1]);
            if (!is_id(&h4) || is_id(&G[2])) die("h does not have order 4", job);
            for (int i = 1; i < 4; i++) if (nfix(&G[i])) die("a power of h fixes a vertex", job);
            signed_type(&G[1], lab, job);
        } else {
            perm g = gen[0], s = gen[1], gs = compose(&g, &s), sg = compose(&s, &g);
            perm g2 = compose(&g, &g), s2p = compose(&s, &s);
            if (!is_id(&g2) || !is_id(&s2p) || is_id(&g) || is_id(&s) || eq(&g, &s))
                die("g, s are not distinct involutions", job);
            if (!eq(&gs, &sg)) die("g and s do not commute", job);
            if (nfix(&g) || nfix(&s) || nfix(&sg)) die("an involution fixes a vertex", job);
            G[1] = g; G[2] = s; G[3] = sg;
            signed_type(&g, s1, job); signed_type(&s, s2, job); signed_type(&sg, s3, job);
            snprintf(lab, sizeof lab, "%s/%s/%s", s1, s2, s3);
        }
        if (strcmp(lab, label)) die("signed cycle types differ from the label", job);
        /* orbits */
        int orb[MAXV], rep[MAXV], M = 0;
        for (int x = 0; x < N; x++) orb[x] = -1;
        for (int x = 0; x < N; x++) {
            if (orb[x] >= 0) continue;
            for (int i = 0; i < order; i++) {
                if (orb[G[i].t[x]] >= 0) die("orbits overlap", job);
                orb[G[i].t[x]] = M;
            }
            rep[M++] = x;
        }
        if (M * order != N || M > MAXM) die("bad orbit count", job);
        /* weights between orbits */
        int mult[MAXM][MAXM], chi[MAXM][MAXM], As[MAXM], Asg[MAXM];
        memset(mult, 0, sizeof mult);
        memset(chi, 0, sizeof chi);
        for (int i = 0; i < M; i++) {
            int r = rep[i];
            for (int j = 0; j < n; j++) {
                int y = r ^ (1 << j), o = orb[y];
                if (o == i) continue; /* loops do not occur on Hamiltonian cycles */
                int l = -1;
                for (int e = 0; e < order; e++) if (G[e].t[rep[o]] == y) l = e;
                if (l < 0) die("holonomy not found", job);
                mult[i][o]++;
                chi[i][o] += (l % 2) ? -1 : 1; /* G[l] = h^l for C jobs */
            }
            As[i] = adjacent(r, G[2].t[r]);  /* P: x ~ s(x) */
            Asg[i] = adjacent(r, G[3].t[r]); /* P: x ~ sg(x) */
        }
        for (int i = 0; i < M; i++)
            for (int j = 0; j < M; j++)
                if (mult[i][j] != mult[j][i]) die("asymmetric quotient", job);
        uint64_t res;
        int bits;
        if (kind[0] == 'C') {
            /* universe: orbits 1..M-1 as bits 0..M-2; cycles through orbit 0 */
            U = M - 1;
            uint16_t D[2];
            for (int pass = 0; pass < 2; pass++) {
                uint16_t init[MAXM];
                for (int v = 0; v < U; v++)
                    for (int w = 0; w < U; w++)
                        W[v][w] = wt(pass ? chi[v + 1][w + 1] : mult[v + 1][w + 1]);
                for (int b = 0; b < U; b++) init[b] = wt(pass ? chi[0][b + 1] : mult[0][b + 1]);
                set_neighbours();
                uint16_t *full = run_dp(init, job);
                uint64_t acc = 0;
                for (int b = 0; b < U; b++)
                    acc += (uint64_t)full[b] * wt(pass ? chi[b + 1][0] : mult[b + 1][0]);
                D[pass] = RED(acc);
                free(full);
            }
#ifdef MODP
            /* (D_1 - D_chi) / 4 modulo p: multiply by the inverse of 4 */
            res = (uint64_t)(D[0] + P - D[1]) % P * ((3 * P + 1) / 4) % P;
            bits = 0;
#else
            uint16_t diff = (uint16_t)(D[0] - D[1]);
            if (diff & 3) die("D_1 - D_chi not divisible by 4", job);
            res = diff >> 2;
            bits = 14;
#endif
        } else {
            U = M;
            uint16_t init[MAXM];
            for (int v = 0; v < U; v++)
                for (int w = 0; w < U; w++) W[v][w] = (uint16_t)mult[v][w];
            for (int b = 0; b < U; b++) init[b] = (uint16_t)As[b];
            set_neighbours();
            uint16_t *full = run_dp(init, job);
            uint64_t acc = 0;
            for (int b = 0; b < U; b++) if (Asg[b]) acc += full[b];
            res = RED(acc);
            bits = 16;
            free(full);
        }
#ifdef MODP
        (void)bits;
        printf("%s %s %s %" PRIu64 " p%u\n", kind, label, weight, res, P);
#else
        printf("%s %s %s %" PRIu64 " %d\n", kind, label, weight, res, bits);
#endif
        fflush(stdout);
    }
    return 0;
}
