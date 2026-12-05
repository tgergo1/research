/* Copyright (c) 2026 Gergely Várhelyi-Tóth.
 * Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
 * SPDX-License-Identifier: Apache-2.0 */
/* Hamiltonian cycles of Q_n invariant under a free cyclic group of order 8 acting by
 * rotations (job C8), or under a dihedral group <h, sigma> of order 8 with h of order 4
 * acting by rotations and sigma by a reflection (job D4). Reads the jobs written by prep.py.
 *
 * C8: for g in {h, h^3}, every vertex sequence c_0 = 0, c_1, ..., c_(L-1) (L = N/8) in
 *     distinct <h>-orbits with c_(L-1) adjacent to g(c_0) gives the cycle c_(i+kL) = g^k(c_i);
 *     each cycle with H in its rotation part is produced exactly once. Output: the number of
 *     such cycles with stabiliser of order 8 (no reflection) and 16 (with a reflection).
 * D4: output the number of produced (sigma, start, segment) triples whose cycle has rotation
 *     part exactly H (no rotation by N/8 in its stabiliser), and the number of all triples.
 *     Each cycle with stabiliser exactly <h, sigma> is produced 8 times (see README).
 *
 * Every produced cycle is checked to be a Hamiltonian cycle of Q_n.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, N;
static int ht[128], gt[128], st[128], hst[128];
static int orb[128], osize[128], used[128];
static int path[128], cyc[128], pos[128];
static int plen;
static long long cnt8, cnt16, hits_exact, hits_all, nodes;

static int adj(int x, int y) { int d = x ^ y; return d && !(d & (d - 1)); }

static void check_cycle(void) {
    static int seen[128];
    memset(seen, 0, sizeof seen);
    for (int i = 0; i < N; i++) {
        if (seen[cyc[i]]) { fprintf(stderr, "repeated vertex\n"); exit(1); }
        seen[cyc[i]] = 1;
        if (!adj(cyc[i], cyc[(i + 1) % N])) { fprintf(stderr, "non-edge\n"); exit(1); }
    }
    for (int i = 0; i < N; i++) pos[cyc[i]] = i;
}

/* is the map c_i -> c_(eps*i + t) induced by an automorphism of Q_n? */
static int is_aut(int eps, int t) {
    int img[128] = {0};
    int m = N - 1;
    for (int x = 0; x < N; x++) img[x] = cyc[(eps * pos[x] + t) & m];
    int phi0 = img[0], bits = 0, e[8];
    for (int j = 0; j < n; j++) {
        int d = img[1 << j] ^ phi0;
        if (!d || (d & (d - 1)) || (bits & d)) return 0;
        bits |= d; e[j] = d;
    }
    int P[128];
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
    int nid = 0, stack[128];
    for (int x = 0; x < N; x++) if (orb[x] < 0) {
        int sp = 0, c = 0; stack[sp++] = x; orb[x] = nid;
        while (sp) {
            int y = stack[--sp]; c++;
            for (int k = 0; k < ng; k++) { int z = gens[k][y]; if (orb[z] < 0) { orb[z] = nid; stack[sp++] = z; } }
        }
        osize[nid++] = c;
    }
    memset(used, 0, sizeof used);
}

/* ---- C8 ---- */
static int L8;
static void dfs8(void) {
    nodes++;
    int x = path[plen - 1];
    if (plen == L8) {
        if (!adj(x, gt[0])) return;
        for (int i = 0; i < L8; i++) cyc[i] = path[i];
        for (int i = L8; i < N; i++) cyc[i] = gt[cyc[i - L8]];
        check_cycle();
        int refl = 0;
        for (int t = 0; t < N && !refl; t++) refl = is_aut(-1, t);
        if (refl) cnt16++; else cnt8++;
        return;
    }
    for (int j = 0; j < n; j++) {
        int y = x ^ (1 << j), o = orb[y];
        if (!used[o]) { used[o] = 1; path[plen++] = y; dfs8(); plen--; used[o] = 0; }
    }
}

/* ---- D4 ---- */
static int Q, M;
static void emit_d4(void) {
    /* cyc currently holds a fundamental domain of length Q for h */
    for (int i = Q; i < N; i++) cyc[i] = ht[cyc[i - Q]];
    check_cycle();
    hits_all++;
    if (!is_aut(1, N / 8)) hits_exact++;
}
static void dfs_v(void) {  /* path = c_0..c_(plen-1) */
    nodes++;
    int x = path[plen - 1];
    if (plen == M) {
        for (int j = 0; j < n; j++) {
            int y = x ^ (1 << j);
            if (hst[y] == y && !used[orb[y]]) {
                /* fund = c_-M..c_(M-1); c_-i = sigma(c_i) */
                for (int i = 1; i <= M; i++) cyc[M - i] = st[i == M ? y : path[i]];
                for (int i = 0; i < M; i++) cyc[M + i] = path[i];
                emit_d4();
            }
        }
        return;
    }
    for (int j = 0; j < n; j++) {
        int y = x ^ (1 << j), o = orb[y];
        if (!used[o] && osize[o] == 8) { used[o] = 1; path[plen++] = y; dfs_v(); plen--; used[o] = 0; }
    }
}
static void dfs_e(void) {  /* path = c_1..c_plen */
    nodes++;
    int x = path[plen - 1];
    if (plen == M) {
        if (!adj(x, hst[x])) return;
        /* fund = c_(1-M)..c_M; c_(1-i) = sigma(c_i) */
        for (int i = 1; i <= M; i++) cyc[M - i] = st[path[i - 1]];
        for (int i = 0; i < M; i++) cyc[M + i] = path[i];
        emit_d4();
        return;
    }
    for (int j = 0; j < n; j++) {
        int y = x ^ (1 << j), o = orb[y];
        if (!used[o] && osize[o] == 8) { used[o] = 1; path[plen++] = y; dfs_e(); plen--; used[o] = 0; }
    }
}

static void readtab(int *t) { for (int i = 0; i < N; i++) if (scanf("%d", &t[i]) != 1) exit(2); }

int main(void) {
    int njobs;
    if (scanf("%d %d", &n, &njobs) != 2) return 2;
    N = 1 << n; L8 = N / 8; Q = N / 4; M = Q / 2;
    for (int jb = 0; jb < njobs; jb++) {
        char kind[8], name[64]; long long nh; int nsig;
        if (scanf("%7s %63s %lld %d", kind, name, &nh, &nsig) != 4) return 2;
        readtab(ht);
        cnt8 = cnt16 = hits_exact = hits_all = nodes = 0;
        if (!strcmp(kind, "C8")) {
            int h3[128]; readtab(h3);
            int *g1[1] = {ht};
            orbits_of(g1, 1);
            for (int r = 0; r < 2; r++) {
                memcpy(gt, r ? h3 : ht, sizeof gt);
                plen = 1; path[0] = 0; used[orb[0]] = 1;
                dfs8();
                used[orb[0]] = 0;
            }
            printf("C8 %s %lld %lld %lld %lld\n", name, nh, cnt8, cnt16, nodes);
        } else {
            for (int s = 0; s < nsig; s++) {
                long long w, e0 = hits_exact, a0 = hits_all;
                if (scanf("%lld", &w) != 1) return 2;
                readtab(st);
                for (int x = 0; x < N; x++) hst[x] = ht[st[x]];
                int *g2[2] = {ht, st};
                orbits_of(g2, 2);
                for (int x = 0; x < N; x++) if (st[x] == x) {
                    plen = 1; path[0] = x; used[orb[x]] = 1; dfs_v(); used[orb[x]] = 0;
                }
                for (int x = 0; x < N; x++) if (osize[orb[x]] == 8 && adj(x, st[x])) {
                    plen = 1; path[0] = x; used[orb[x]] = 1; dfs_e(); used[orb[x]] = 0;
                }
                /* weight: the number of conjugates of sigma this representative stands for */
                hits_exact = e0 + w * (hits_exact - e0);
                hits_all = a0 + w * (hits_all - a0);
            }
            printf("D4 %s %lld %lld %lld %lld\n", name, nh, hits_exact, hits_all, nodes);
        }
        fflush(stdout);
    }
    return 0;
}
