/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Count Hamiltonian cycles (C jobs) and Hamiltonian paths (P jobs) of the quotient
 * multigraphs written by prep4.py, by inclusion-exclusion over vertex subsets S:
 *   C: sum_S (-1)^(M-|S|) e_0^T A_S^M e_0 over S containing vertex 0, for the two edge
 *      weightings a (all 1) and b ((-1)^holonomy); F = (C_a - C_b) / 4 is the number of
 *      Hamiltonian cycles of the quotient with odd holonomy (2 directions, 2 characters);
 *   P: sum_S (-1)^(M-|S|) 1_start^T A_S^L 1_end; F is the number of Hamiltonian paths
 *      from the start set to the end set.
 * A_S^L is evaluated as (A_S^L1 x) . (A_S^L2 y), L1 + L2 = L (for C jobs, L is even, x = y
 * and A_S is symmetric, so one walk suffices). Arithmetic is modulo 2^64 (count4.c), or,
 * when compiled with -DMODP (count4p), modulo the prime p = 2^61 - 1; with both residues the
 * Chinese remainder theorem gives F modulo 2^62 p > 2^122 (see crt4.py).
 * Eight subsets are processed at once in the lanes of a 512-bit vector; blocks of subsets
 * are distributed over OpenMP threads.
 * Usage: count4 < jobs.txt   (prints: kind label weight F) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t v8 __attribute__((vector_size(64)));
#ifdef MODP
#define P61 ((1ull << 61) - 1)
static inline v8 red(v8 a) { a = (a & P61) + (a >> 61); a -= (v8)(a >= P61) & P61; return a; } /* a < 2^64 */
static inline uint64_t mulmod(uint64_t a, uint64_t b) { unsigned __int128 t = (unsigned __int128)a * b; uint64_t r = (uint64_t)(t & P61) + (uint64_t)(t >> 61); r = (r & P61) + (r >> 61); return r >= P61 ? r - P61 : r; }
#endif
#define MAXM 40
#define MAXE 400
static int M, E, L, nst, nen, st[MAXM], en[MAXM];
static int eu[MAXE], ev[MAXE], ea[MAXE], eb[MAXE];
/* incoming adjacency per vertex for one weighting, with multiplicities expanded:
   npos[v] sources added, nneg[v] sources subtracted */
static int npos[MAXM], nneg[MAXM], posu[MAXM][MAXE], negu[MAXM][MAXE];

static void build(int which) {
    memset(npos, 0, sizeof npos); memset(nneg, 0, sizeof nneg);
    for (int e = 0; e < E; e++) {
        int w = which ? eb[e] : ea[e], v = ev[e];
        for (int r = 0; r < w; r++) posu[v][npos[v]++] = eu[e];
        for (int r = 0; r < -w; r++) negu[v][nneg[v]++] = eu[e];
    }
}

/* walk vector: x <- A_S^k x, with lane masks */
static void walk(v8 *x, int k, const v8 *mask, const int *in) {
    v8 y[MAXM];
    for (int s = 0; s < k; s++) {
        for (int v = 0; v < M; v++) {
            v8 acc = {0};
            if (in[v]) {
#ifdef MODP
                /* entries of x are < p; at most 7 terms (n <= 7), so acc < 2^64 */
                if (npos[v] + nneg[v] > 7) { fprintf(stderr, "degree too large\n"); exit(1); }
                for (int j = 0; j < npos[v]; j++) acc += x[posu[v][j]];
                for (int j = 0; j < nneg[v]; j++) acc += P61 - x[negu[v][j]];
                acc = red(acc);
#else
                for (int j = 0; j < npos[v]; j++) acc += x[posu[v][j]];
                for (int j = 0; j < nneg[v]; j++) acc -= x[negu[v][j]];
#endif
                acc &= mask[v];
            }
            y[v] = acc;
        }
        memcpy(x, y, sizeof(v8) * M);
    }
}

/* sum over subsets of sign * (A^L1 x0) . (A^L2 y0), where x0, y0 are 0/1 indicator vectors;
   vertices in fixed[] always belong to S */
static uint64_t run(const int *fixedv, int nfixed, const int *xs, int nx, const int *ys, int ny, int same) {
    int isfixed[MAXM] = {0}, U[MAXM], u = 0;
    for (int i = 0; i < nfixed; i++) isfixed[fixedv[i]] = 1;
    for (int v = 0; v < M; v++) if (!isfixed[v]) U[u++] = v;
    if (u < 3) { fprintf(stderr, "too few free vertices\n"); exit(1); }
    int L1 = L / 2, L2 = L - L1;
    uint64_t nblocks = 1ull << (u - 3), total = 0;
#ifdef MODP
    /* each thread sums its blocks modulo p; the partial sums are added modulo p at the end */
#pragma omp parallel
    {
    uint64_t loc = 0;
#pragma omp for schedule(dynamic, 64)
#else
#pragma omp parallel for schedule(dynamic, 64) reduction(+:total)
#endif
    for (uint64_t b = 0; b < nblocks; b++) {
        v8 mask[MAXM]; int in[MAXM];
        for (int v = 0; v < M; v++) { in[v] = isfixed[v]; for (int l = 0; l < 8; l++) mask[v][l] = isfixed[v] ? ~0ull : 0; }
        for (int i = 3; i < u; i++) if ((b >> (i - 3)) & 1) { int v = U[i]; in[v] = 1; for (int l = 0; l < 8; l++) mask[v][l] = ~0ull; }
        for (int i = 0; i < 3; i++) { int v = U[i]; in[v] = 1; for (int l = 0; l < 8; l++) mask[v][l] = ((l >> i) & 1) ? ~0ull : 0; }
        v8 x[MAXM], y[MAXM];
        for (int v = 0; v < M; v++) { x[v] = (v8){0}; y[v] = (v8){0}; }
        for (int i = 0; i < nx; i++) x[xs[i]] = (v8){1,1,1,1,1,1,1,1} & mask[xs[i]];
        for (int i = 0; i < ny; i++) y[ys[i]] = (v8){1,1,1,1,1,1,1,1} & mask[ys[i]];
        walk(x, L1, mask, in);
        if (same) memcpy(y, x, sizeof(v8) * M); else walk(y, L2, mask, in);
        int hi = __builtin_popcountll(b) + nfixed;
#ifdef MODP
        uint64_t sub = 0;
        for (int l = 0; l < 8; l++) {
            uint64_t d = 0;
            for (int v = 0; v < M; v++) { d += mulmod(x[v][l], y[v][l]); d = d >= P61 ? d - P61 : d; }
            int sz = hi + __builtin_popcount(l);
            if ((M - sz) & 1) d = d ? P61 - d : 0;
            sub += d; sub = sub >= P61 ? sub - P61 : sub;
        }
        loc += sub; loc = loc >= P61 ? loc - P61 : loc;
#else
        v8 dot = {0};
        for (int v = 0; v < M; v++) dot += x[v] * y[v];
        for (int l = 0; l < 8; l++) {
            int sz = hi + __builtin_popcount(l);
            if ((M - sz) & 1) total -= dot[l]; else total += dot[l];
        }
#endif
    }
#ifdef MODP
#pragma omp critical
    { total += loc; total = total >= P61 ? total - P61 : total; }
    }
#endif
    return total;
}

int main(void) {
    int n, njobs;
    if (scanf("%d %d", &n, &njobs) != 2) return 1;
    for (int jb = 0; jb < njobs; jb++) {
        char kind[4], label[128], weight[64];
        if (scanf("%3s %127s %63s %d %d %d", kind, label, weight, &M, &E, &L) != 6) return 1;
        if (M > MAXM || E > MAXE) return 1;
        for (int e = 0; e < E; e++) if (scanf("%d %d %d %d", &eu[e], &ev[e], &ea[e], &eb[e]) != 4) return 1;
        /* start and end lists: read the rest of two lines */
        int c; while ((c = getchar()) != '\n' && c != EOF) {}
        char line[4096];
        nst = nen = 0;
        if (!fgets(line, sizeof line, stdin)) return 1;
        for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) st[nst++] = atoi(p);
        if (!fgets(line, sizeof line, stdin)) return 1;
        for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) en[nen++] = atoi(p);
        if (kind[0] == 'C') {
            int z = 0;
            build(0); uint64_t ca = run(&z, 1, &z, 1, &z, 1, 1);
            build(1); uint64_t cb = run(&z, 1, &z, 1, &z, 1, 1);
#ifdef MODP
            /* (ca - cb) / 4 modulo p: 4^-1 = (p + 1) / 4 since p = 3 mod 4 */
            uint64_t d = ca >= cb ? ca - cb : ca + P61 - cb;
            printf("C %s %s %llu\n", label, weight, (unsigned long long)mulmod(d, (P61 + 1) / 4));
#else
            uint64_t d = ca - cb;
            if (d & 3) { fprintf(stderr, "C job %s: difference not divisible by 4\n", label); return 1; }
            printf("C %s %s %llu\n", label, weight, (unsigned long long)(d >> 2));
#endif
        } else {
            build(0);
            uint64_t p = run(NULL, 0, st, nst, en, nen, 0);
            printf("P %s %s %llu\n", label, weight, (unsigned long long)p);
        }
        fflush(stdout);
    }
    return 0;
}
