/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0
 *
 * Count sequences in Q_n for the dihedral check (README.md). Input (stdin):
 *   N m mode            mode D: dihedral group <h, s> of order 2m; mode R: rotation <h>
 *   h[0..N-1]           vertex table of h
 *   s[0..N-1]           (mode D only) vertex table of s
 * Mode D: number of sequences c_1..c_M (M = N/(2m)) of vertices in distinct orbits of
 *   <h, s>, consecutive ones adjacent, with c_1 ~ s(c_1) and c_M ~ s(h^-1(c_M)).
 * Mode R: number of sequences c_0 = 0, c_1..c_{M-1} (M = N/m) of vertices in distinct
 *   <h>-orbits, consecutive ones adjacent, with c_{M-1} ~ h(0).
 * Output: the number. Exits with status 2 if the group does not act freely. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int adj(int x, int y) { return __builtin_popcount(x ^ y) == 1; }
int main(void) {
    int N, m; char mode;
    if (scanf("%d %d %c", &N, &m, &mode) != 3) return 1;
    int n = 0; while ((1 << n) < N) n++;
    int *h = malloc(N * sizeof *h), *s = malloc(N * sizeof *s), *hi = malloc(N * sizeof *hi);
    for (int i = 0; i < N; i++) if (scanf("%d", &h[i]) != 1) return 1;
    if (mode == 'D') { for (int i = 0; i < N; i++) if (scanf("%d", &s[i]) != 1) return 1; }
    for (int i = 0; i < N; i++) hi[h[i]] = i;
    /* orbits */
    int ord = mode == 'D' ? 2 * m : m, K = N / ord;
    int *orb = malloc(N * sizeof *orb); for (int i = 0; i < N; i++) orb[i] = -1;
    int k = 0;
    for (int x = 0; x < N; x++) {
        if (orb[x] >= 0) continue;
        int cnt = 0, y = x;
        for (int a = 0; a < m; a++) {
            if (orb[y] >= 0) return 2;
            orb[y] = k; cnt++;
            if (mode == 'D') { int z = s[y]; if (orb[z] >= 0) return 2; orb[z] = k; cnt++; }
            y = h[y];
        }
        if (y != x || cnt != ord) return 2;
        k++;
    }
    if (k != K) return 2;
    int M = mode == 'D' ? K : K; /* path length: K vertices in both modes */
    size_t S = (size_t)1 << K;
    uint64_t *dp = calloc(S * (size_t)N, sizeof *dp);
    if (!dp) return 3;
    if (mode == 'D') {
        for (int x = 0; x < N; x++) if (adj(x, s[x])) dp[((size_t)1 << orb[x]) * N + x] = 1;
    } else dp[((size_t)1 << orb[0]) * N + 0] = 1;
    for (size_t mask = 1; mask < S; mask++)
        for (int x = 0; x < N; x++) {
            uint64_t v = dp[mask * N + x];
            if (!v || !((mask >> orb[x]) & 1)) continue;
            for (int j = 0; j < n; j++) {
                int y = x ^ (1 << j);
                if ((mask >> orb[y]) & 1) continue;
                dp[(mask | ((size_t)1 << orb[y])) * N + y] += v;
            }
        }
    unsigned __int128 tot = 0;
    for (int x = 0; x < N; x++) {
        uint64_t v = dp[(S - 1) * N + x];
        if (!v) continue;
        if (mode == 'D' ? adj(x, s[hi[x]]) : adj(x, h[0])) tot += v;
    }
    (void)M;
    printf("%llu\n", (unsigned long long)tot);
    return 0;
}
