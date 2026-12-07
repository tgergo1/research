/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Second, completely independent exact solver for dihedral half-quotient jobs (`prep_gen.py dih`)
 * with M <= 20: bottom-up Held-Karp dynamic programming over subsets mask in 1..(1<<M)-1,
 * using checked 128-bit unsigned integers (non-negative additions only, no inclusion-exclusion).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;

#define MAXNT 512
#define MAXDEG 16

static int Nt, M, E, nst, nen;
static int d_orb[MAXNT];
static int deg_out[MAXNT], nbr_out[MAXNT][MAXDEG];
static int starts[MAXNT], ends_[MAXNT], is_end[MAXNT];

static void print_u128(u128 v) {
    if (v == 0) { putchar('0'); return; }
    char buf[64];
    int p = 0;
    while (v > 0) {
        buf[p++] = (char)('0' + (int)(v % 10));
        v /= 10;
    }
    while (p--) putchar(buf[p]);
}

int main(void) {
    int n, rot_ord, njobs;
    if (scanf("%d %d %d", &n, &rot_ord, &njobs) != 3) return 2;
    for (int jb = 0; jb < njobs; jb++) {
        char kind[8], label[256], wstr[64];
        if (scanf("%7s %255s %63s %d %d %d %d %d", kind, label, wstr, &Nt, &M, &E, &nst, &nen) != 8)
            return 2;
        if (M > 20) { fprintf(stderr, "M=%d > 20 in dih_hk\n", M); return 3; }
        for (int u = 0; u < Nt; u++) {
            if (scanf("%d", &d_orb[u]) != 1) return 2;
            deg_out[u] = 0;
            is_end[u] = 0;
        }
        for (int e = 0; e < E; e++) {
            int u, v, mult;
            if (scanf("%d %d %d", &u, &v, &mult) != 3) return 2;
            for (int r = 0; r < mult; r++) nbr_out[u][deg_out[u]++] = v;
        }
        for (int i = 0; i < nst; i++) if (scanf("%d", &starts[i]) != 1) return 2;
        for (int i = 0; i < nen; i++) {
            if (scanf("%d", &ends_[i]) != 1) return 2;
            is_end[ends_[i]] = 1;
        }

        size_t total_masks = (size_t)1 << M;
        u128 *dp = (u128 *)calloc(total_masks * (size_t)Nt, sizeof(u128));
        if (!dp) { fprintf(stderr, "oom\n"); return 4; }

        for (int i = 0; i < nst; i++) {
            int u = starts[i];
            dp[((size_t)1 << d_orb[u]) * (size_t)Nt + (size_t)u] += 1;
        }

        for (size_t mask = 1; mask < total_masks - 1; mask++) {
            u128 *row = dp + mask * (size_t)Nt;
            for (int u = 0; u < Nt; u++) {
                u128 val = row[u];
                if (!val) continue;
                int du = deg_out[u];
                for (int k = 0; k < du; k++) {
                    int v = nbr_out[u][k];
                    int ov = d_orb[v];
                    if ((mask >> ov) & 1) continue;
                    size_t nmask = mask | ((size_t)1 << ov);
                    dp[nmask * (size_t)Nt + (size_t)v] += val;
                }
            }
        }

        u128 ans = 0;
        u128 *full = dp + (total_masks - 1) * (size_t)Nt;
        for (int u = 0; u < Nt; u++) {
            if (is_end[u]) ans += full[u];
        }
        free(dp);

        printf("D %s %s ", label, wstr);
        print_u128(ans);
        putchar('\n');
        fflush(stdout);
    }
    return 0;
}
