/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Generalized exact enumeration of Hamiltonian cycles of Q_n with top-tier symmetry
 * (C_{2*rot_ord} of order 2*rot_ord, or D_{rot_ord} of order 2*rot_ord), reading jobs from
 * `prep_gen.py sym_top <n> <rot_ord>`.
 *
 * Every constructed cycle is checked explicitly to be a Hamiltonian cycle of Q_n on all
 * N = 2^n vertices, and its exact rotation/reflection stabilizer properties are verified.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 10
#define MAXV (1 << MAXN)

static int n, N, rot_ord, c_ord;
static int ht[MAXV], gt[MAXV], st[MAXV], hst[MAXV];
static int orb[MAXV], osize[MAXV], used[MAXV];
static int path[MAXV], cyc[MAXV], pos[MAXV];
static int seen[MAXV];
static int plen;
static long long cnt_cyc_only, cnt_dih_top, hits_exact, hits_all, nodes;

static inline int adj(int x, int y) {
    int d = x ^ y;
    return d && !(d & (d - 1));
}

static void check_cycle(void) {
    memset(seen, 0, sizeof(int) * N);
    for (int i = 0; i < N; i++) {
        int v = cyc[i];
        if (v < 0 || v >= N || seen[v]) {
            fprintf(stderr, "invalid/repeated vertex\n");
            exit(1);
        }
        seen[v] = 1;
        if (!adj(v, cyc[(i + 1) & (N - 1)])) {
            fprintf(stderr, "non-edge\n");
            exit(1);
        }
        pos[v] = i;
    }
}

/* Is c_i -> c_{(eps*i + t) mod N} induced by an element of B_n? */
static int is_aut(int eps, int t) {
    int img[MAXV];
    int m = N - 1;
    for (int x = 0; x < N; x++) img[x] = cyc[(eps * pos[x] + t) & m];
    int phi0 = img[0], bits = 0, e[MAXN];
    for (int j = 0; j < n; j++) {
        int d = img[1 << j] ^ phi0;
        if (!d || (d & (d - 1)) || (bits & d)) return 0;
        bits |= d;
        e[j] = d;
    }
    int P[MAXV];
    P[0] = 0;
    for (int x = 1; x < N; x++) {
        int lb = __builtin_ctz(x);
        P[x] = P[x & (x - 1)] ^ e[lb];
        if ((phi0 ^ P[x]) != img[x]) return 0;
    }
    return 1;
}

static void orbits_of(int *gens[], int ng) {
    for (int x = 0; x < N; x++) orb[x] = -1;
    int nid = 0, stack[MAXV];
    for (int x = 0; x < N; x++) if (orb[x] < 0) {
        int sp = 0, c = 0;
        stack[sp++] = x;
        orb[x] = nid;
        while (sp) {
            int y = stack[--sp];
            c++;
            for (int k = 0; k < ng; k++) {
                int z = gens[k][y];
                if (orb[z] < 0) {
                    orb[z] = nid;
                    stack[sp++] = z;
                }
            }
        }
        osize[nid++] = c;
    }
    memset(used, 0, sizeof(int) * nid);
}

static int Lc;
static void dfs_c(void) {
    nodes++;
    int x = path[plen - 1];
    if (plen == Lc) {
        if (!adj(x, gt[0])) return;
        for (int i = 0; i < Lc; i++) cyc[i] = path[i];
        for (int i = Lc; i < N; i++) cyc[i] = gt[cyc[i - Lc]];
        check_cycle();
        int refl = 0;
        for (int t = 0; t < N && !refl; t++) refl = is_aut(-1, t);
        if (refl) cnt_dih_top++;
        else cnt_cyc_only++;
        return;
    }
    for (int j = 0; j < n; j++) {
        int y = x ^ (1 << j), o = orb[y];
        if (!used[o]) {
            used[o] = 1;
            path[plen++] = y;
            dfs_c();
            plen--;
            used[o] = 0;
        }
    }
}

static int Q, M;
static void emit_d(void) {
    for (int i = Q; i < N; i++) cyc[i] = ht[cyc[i - Q]];
    check_cycle();
    hits_all++;
    /* Exclude cycles that admit a 2x finer rotation N / (2 * rot_ord) */
    if (!is_aut(1, N / c_ord)) hits_exact++;
}

/* Walk v_1 .. v_M in distinct D-orbits (size 2*rot_ord) with v_1 ~ s(v_1) and v_M ~ h(s(v_M)).
 * By Lemma Q3', for rot_ord >= 4 each cycle with h shifting by +Q and s reflecting has 2 such
 * walks (one from each s-reversed edge in the +Q orientation); we also test both h and h^-1?
 * Wait: summing over ALL involutions s in the C(h)-orbits, each unoriented cycle in an orbit
 * has a unique orientation where some odd generator h^u shifts by +Q; in sym_top, to match
 * symcycles.c for general rot_ord, let us check multiplicity carefully:
 * In symcycles.c (rot_ord = 4): dfs_e starts at EVERY x with adj(x, st[x]) and tests adj(v_M, hst[v_M]).
 * Since h^u for odd u: when rot_ord = 4, {1, 3} = {+1, -1}, so ONE of the two orientations of C
 * has h shifting by +Q (giving 2 walks: c_1..c_M and c_{N/2+1}..c_{N/2+M})! Wait: why did symcycles.c
 * divide hits_exact by 8?! Look: in D_4, ALL 4 reflections {s, sh, sh^2, sh^3} invert h, AND each of
 * those 4 reflections gives 2 walks -> 4 * 2 = 8 triples (s, start, segment) per cycle with
 * stabilizer <h, s>!!
 * For general rot_ord = 2^r (r >= 2): all 2^r reflections in D_{2^r} invert h, and if h^u (with
 * u in {1, 3, ..., 2^(r-1)-1}) is the generator shifting by +-Q, we run dfs_e over all 2^(r-2)
 * odd powers g in {h^1, h^3, ..., h^(2^(r-1)-1)}! Then EVERY D_{2^r} subgroup is hit by all 2^r
 * of its reflections, at a unique g among those 2^(r-2) powers, with 2 walks per reflection ->
 * EXACTLY 2 * 2^r = 2^(r+1) = c_ord triples per cycle!! */
static int g_cur[MAXV], gs_cur[MAXV];
static void dfs_e_gen(void) {
    nodes++;
    int x = path[plen - 1];
    if (plen == M) {
        if (!adj(x, gs_cur[x])) return;
        for (int i = 1; i <= M; i++) cyc[M - i] = st[path[i - 1]];
        for (int i = 0; i < M; i++) cyc[M + i] = path[i];
        for (int i = Q; i < N; i++) cyc[i] = g_cur[cyc[i - Q]];
        check_cycle();
        hits_all++;
        if (!is_aut(1, N / c_ord)) hits_exact++;
        return;
    }
    for (int j = 0; j < n; j++) {
        int y = x ^ (1 << j), o = orb[y];
        if (!used[o] && osize[o] == c_ord) {
            used[o] = 1;
            path[plen++] = y;
            dfs_e_gen();
            plen--;
            used[o] = 0;
        }
    }
}

static void readtab(int *t) {
    for (int i = 0; i < N; i++) {
        if (scanf("%d", &t[i]) != 1) exit(2);
    }
}

int main(void) {
    int njobs;
    if (scanf("%d %d %d", &n, &rot_ord, &njobs) != 3) return 2;
    N = 1 << n;
    c_ord = 2 * rot_ord;
    Lc = N / c_ord;
    Q = N / rot_ord;
    M = Q / 2;

    for (int jb = 0; jb < njobs; jb++) {
        char kind[8], name[128];
        long long nh;
        int nsub;
        if (scanf("%7s %127s %lld %d", kind, name, &nh, &nsub) != 4) return 2;
        readtab(ht);
        cnt_cyc_only = cnt_dih_top = hits_exact = hits_all = nodes = 0;
        if (!strcmp(kind, "C")) {
            int *g1[1] = {ht};
            orbits_of(g1, 1);
            for (int r = 0; r < nsub; r++) {
                readtab(gt);
                plen = 1;
                path[0] = 0;
                used[orb[0]] = 1;
                dfs_c();
                used[orb[0]] = 0;
            }
            printf("C%d %s %lld %lld %lld %lld\n", c_ord, name, nh, cnt_cyc_only, cnt_dih_top, nodes);
        } else {
            /* Precompute odd powers h^1, h^3, ..., h^(rot_ord/2 - 1) */
            int npow = rot_ord / 4;
            if (npow < 1) npow = 1;
            int pows[16][MAXV];
            for (int x = 0; x < N; x++) pows[0][x] = ht[x];
            int h2[MAXV];
            for (int x = 0; x < N; x++) h2[x] = ht[ht[x]];
            for (int p = 1; p < npow; p++) {
                for (int x = 0; x < N; x++) pows[p][x] = h2[pows[p - 1][x]];
            }
            for (int s = 0; s < nsub; s++) {
                long long w, e0 = hits_exact, a0 = hits_all;
                if (scanf("%lld", &w) != 1) return 2;
                readtab(st);
                int *g2[2] = {ht, st};
                orbits_of(g2, 2);
                for (int p = 0; p < npow; p++) {
                    memcpy(g_cur, pows[p], sizeof(int) * N);
                    for (int x = 0; x < N; x++) gs_cur[x] = g_cur[st[x]];
                    for (int x = 0; x < N; x++) {
                        if (osize[orb[x]] == c_ord && adj(x, st[x])) {
                            plen = 1;
                            path[0] = x;
                            used[orb[x]] = 1;
                            dfs_e_gen();
                            used[orb[x]] = 0;
                        }
                    }
                }
                hits_exact = e0 + w * (hits_exact - e0);
                hits_all = a0 + w * (hits_all - a0);
            }
            printf("D%d %s %lld %lld %lld %lld\n", rot_ord, name, nh, hits_exact, hits_all, nodes);
        }
        fflush(stdout);
    }
    return 0;
}
