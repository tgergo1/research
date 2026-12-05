/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Independent check for n = 5: enumerate every Hamiltonian cycle of Q_5 (each once, as the
 * vertex sequence from 0 with c_1 < c_(N-1)), compute the order of its stabiliser in Aut(Q_5)
 * by testing all 2N dihedral relabellings, and print the number of cycles for each order.
 * Usage: brute5 [c1 c2]  restricts the search to the cycles beginning 0, c1, c2 (for running
 * in parallel); without arguments, all cycles. */
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#define n 5
#define N 32
static int cyc[N], pos[N], usedv[N];
static long long byord[2*N+1];
static int is_aut(int eps, int t) {
    int img[N], e[n], bits = 0;
    img[0] = cyc[(eps * pos[0] + t) & (N - 1)];
    for (int j = 0; j < n; j++) img[1 << j] = cyc[(eps * pos[1 << j] + t) & (N - 1)];
    int phi0 = img[0];
    for (int j = 0; j < n; j++) { int d = img[1 << j] ^ phi0; if (!d || (d & (d - 1)) || (bits & d)) return 0; bits |= d; e[j] = d; }
    int P[N]; P[0] = 0;
    for (int x = 1; x < N; x++) { P[x] = P[x & (x - 1)] ^ e[__builtin_ctz(x)]; if ((phi0 ^ P[x]) != cyc[(eps * pos[x] + t) & (N - 1)]) return 0; }
    return 1;
}
static void dfs(int k) {
    int x = cyc[k - 1];
    if (k == N) {
        int d = x; if (d & (d - 1)) return;          /* last vertex adjacent to 0 */
        if (cyc[1] > cyc[N - 1]) return;              /* each undirected cycle once */
        for (int i = 0; i < N; i++) pos[cyc[i]] = i;
        int s = 0;
        for (int eps = -1; eps <= 1; eps += 2) for (int t = 0; t < N; t++) s += is_aut(eps, t);
        byord[s]++;
        return;
    }
    for (int j = 0; j < n; j++) { int y = x ^ (1 << j); if (!usedv[y]) { usedv[y] = 1; cyc[k] = y; dfs(k + 1); usedv[y] = 0; } }
}
int main(int argc, char **argv) {
    cyc[0] = 0; usedv[0] = 1;
    if (argc == 3) {
        cyc[1] = atoi(argv[1]); cyc[2] = atoi(argv[2]); usedv[cyc[1]] = usedv[cyc[2]] = 1;
        dfs(3);
    } else dfs(1);
    long long tot = 0;
    for (int s = 1; s <= 2 * N; s++) if (byord[s]) { tot += byord[s]; printf("stabiliser order %2d: %lld cycles\n", s, byord[s]); }
    printf("total %lld cycles\n", tot);
    return 0;
}
