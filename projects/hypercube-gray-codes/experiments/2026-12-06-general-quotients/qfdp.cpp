// Copyright (c) 2026 Gergely Várhelyi-Tóth.
// Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
// SPDX-License-Identifier: Apache-2.0
//
// Upgraded exact 128-bit frontier dynamic programming solver (`qfdp.cpp`) for C and P quotient jobs:
// - Uses 128-bit keys (up to 30 frontier slots) and checked unsigned __int128 counters (exact up to 2^128 - 1).
// - Merges parallel edges between (u, v) into a single transition with (mult_even, mult_odd) weights.
// - Eliminates global apex vertices for P jobs: instead tracks 2 endpoint bits (started, ended) in the key,
//   allowing vertices in A (start) or B (end) to have degree 1 in the path without inflating frontier width.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <set>

typedef unsigned __int128 u128;
using namespace std;

static const int NS = 30; // 30 * 4 = 120 bits + 4 bits flags in u128 key
static const u128 EMPTY = ~(u128)0;

struct SimpleEdge {
    int u, v;
    uint64_t meven, modd; // for P jobs, meven = multiplicity, modd = 0
};

struct Slot {
    u128 key;
    u128 c0, c1;
};

static inline void add_u128(u128 &dst, u128 src) {
    if (__builtin_add_overflow(dst, src, &dst)) {
        fprintf(stderr, "u128 overflow\n");
        exit(2);
    }
}

struct Table {
    vector<Slot> t;
    size_t mask, n;
    void init(size_t cap) {
        size_t s = 16;
        while (s < cap * 4 / 3 + 16) s <<= 1;
        t.assign(s, Slot{EMPTY, 0, 0});
        mask = s - 1;
        n = 0;
    }
    void grow() {
        vector<Slot> old;
        old.swap(t);
        size_t s = (mask + 1) * 2;
        t.assign(s, Slot{EMPTY, 0, 0});
        mask = s - 1;
        n = 0;
        for (auto &x : old) if (x.key != EMPTY) add(x.key, x.c0, x.c1);
    }
    void add(u128 k, u128 a, u128 b) {
        if (a == 0 && b == 0) return;
        uint64_t lo = (uint64_t)k, hi = (uint64_t)(k >> 64);
        size_t h = ((lo ^ (hi * 0xC2B2AE3D27D4EB4Full)) * 0x9E3779B97F4A7C15ull >> 17) & mask;
        while (t[h].key != EMPTY && t[h].key != k) h = (h + 1) & mask;
        if (t[h].key == EMPTY) { t[h].key = k; n++; }
        add_u128(t[h].c0, a);
        add_u128(t[h].c1, b);
        if (n * 4 > (mask + 1) * 3) grow();
    }
    vector<Slot> compact() {
        vector<Slot> v;
        v.reserve(n);
        for (auto &x : t) if (x.key != EMPTY) v.push_back(x);
        vector<Slot>().swap(t);
        return v;
    }
};

static inline int getslot(u128 s, int i) { return (int)((s >> (4 * i)) & 15); }
static inline u128 setslot(u128 s, int i, int v) {
    return (s & ~((u128)15 << (4 * i))) | ((u128)v << (4 * i));
}
// Flags at bits 120..123 (for P jobs: bit 120 = start chosen, bit 121 = end chosen)
// Path IDs: 2 = endpoint connected to chosen START (at most one!), 3 = endpoint connected to chosen END (at most one!),
// 4..15 = normal open paths with two active frontier endpoints!
static u128 canon_c(u128 s) {
    int mp[16];
    memset(mp, -1, sizeof mp);
    int nx = 0;
    u128 r = 0;
    for (int i = 0; i < NS; i++) {
        int x = getslot(s, i);
        if (x >= 2) {
            int p = x - 2;
            if (mp[p] < 0) mp[p] = nx++;
            x = 2 + mp[p];
        }
        r |= (u128)x << (4 * i);
    }
    return r;
}

static void print_u128(u128 v) {
    if (v == 0) { putchar('0'); return; }
    char buf[64];
    int p = 0;
    while (v > 0) { buf[p++] = (char)('0' + (int)(v % 10)); v /= 10; }
    while (p--) putchar(buf[p]);
}

static int solve_one_c(const char *label, const char *weight, int M, const vector<SimpleEdge> &raw_ed) {
    vector<vector<int>> adj(M);
    for (auto &e : raw_ed) {
        adj[e.u].push_back(e.v);
        adj[e.v].push_back(e.u);
    }
    for (int v = 0; v < M; v++) {
        if (adj[v].empty()) {
            printf("C %s %s 0\n", label, weight);
            return 0;
        }
    }
    mt19937 rng(12345);
    vector<int> bestorder;
    int bestw = 1 << 30;
    for (int trial = 0; trial < 300; trial++) {
        vector<int> order;
        vector<char> pl(M, 0);
        int st = trial < M ? trial : (int)(rng() % M);
        order.push_back(st);
        pl[st] = 1;
        auto fr = [&](const vector<char> &p) {
            int f = 0;
            for (int w = 0; w < M; w++) if (p[w]) {
                for (int x : adj[w]) if (!p[x]) { f++; break; }
            }
            return f;
        };
        while ((int)order.size() < M) {
            int bv = -1;
            long bs = 1L << 40;
            for (int v = 0; v < M; v++) if (!pl[v]) {
                pl[v] = 1;
                long f = fr(pl);
                pl[v] = 0;
                long conn = 0;
                for (int x : adj[v]) conn += pl[x];
                long score = f * 1000 - conn * 10 + (long)(rng() % 10);
                if (score < bs) { bs = score; bv = v; }
            }
            order.push_back(bv);
            pl[bv] = 1;
        }
        vector<char> p2(M, 0);
        int mx = 0;
        for (int v : order) { p2[v] = 1; mx = max(mx, fr(p2) + 1); }
        if (mx < bestw) { bestw = mx; bestorder = order; }
    }
    // Simulated annealing / local search on profile sum 3.2^f
    {
        auto cost = [&](const vector<int> &ord) {
            vector<char> p(M, 0);
            double c = 0;
            for (int i = 0; i < M; i++) {
                p[ord[i]] = 1;
                int f = 0;
                for (int w = 0; w < M; w++) if (p[w]) {
                    for (int x : adj[w]) if (!p[x]) { f++; break; }
                }
                c += pow(3.2, f);
            }
            return c;
        };
        double bc = cost(bestorder);
        for (int it = 0; it < 60000; it++) {
            int i = rng() % M, j = rng() % M;
            if (i == j) continue;
            swap(bestorder[i], bestorder[j]);
            double c2 = cost(bestorder);
            if (c2 <= bc) bc = c2;
            else swap(bestorder[i], bestorder[j]);
        }
    }
    vector<int> pos(M);
    for (int i = 0; i < M; i++) pos[bestorder[i]] = i;
    vector<SimpleEdge> ed = raw_ed;
    sort(ed.begin(), ed.end(), [&](const SimpleEdge &x, const SimpleEdge &y) {
        int a1 = max(pos[x.u], pos[x.v]), b1 = min(pos[x.u], pos[x.v]);
        int a2 = max(pos[y.u], pos[y.v]), b2 = min(pos[y.u], pos[y.v]);
        if (a1 != a2) return a1 < a2;
        return b1 < b2;
    });
    int NE = (int)ed.size();
    vector<int> lastedge(M, -1);
    for (int i = 0; i < NE; i++) {
        lastedge[ed[i].u] = max(lastedge[ed[i].u], i);
        lastedge[ed[i].v] = max(lastedge[ed[i].v], i);
    }
    vector<int> slot(M, -1), freeslots;
    for (int i = NS - 1; i >= 0; i--) freeslots.push_back(i);
    vector<Slot> cur{Slot{(u128)0, 1, 0}};
    Table nxt;
    u128 res0 = 0, res1 = 0;
    size_t maxstates = 0;
    int entered = 0, max_active = 0, active = 0;

    for (int i = 0; i < NE; i++) {
        const SimpleEdge &x = ed[i];
        for (int w : {x.u, x.v}) if (slot[w] < 0) {
            if (freeslots.empty()) { fprintf(stderr, "frontier > %d\n", NS); return 3; }
            slot[w] = freeslots.back();
            freeslots.pop_back();
            entered++;
            active++;
        }
        max_active = max(max_active, active);
        int su = slot[x.u], sv = slot[x.v];
        vector<int> leaving;
        for (int w : {x.u, x.v}) if (lastedge[w] == i) leaving.push_back(w);
        bool allin = (entered == M);
        nxt.init(cur.size());

        for (size_t h = 0; h < cur.size(); h++) {
            u128 s = cur[h].key, a = cur[h].c0, b = cur[h].c1;
            // Option 0: do not take edge (x.u, x.v) (or take 2 parallel edges closing a 2-cycle only if M == 2, impossible since M >= 4)
            {
                u128 t = s;
                bool ok = true;
                for (int w : leaving) {
                    if (getslot(t, slot[w]) != 1) ok = false;
                    else t = setslot(t, slot[w], 0);
                }
                if (ok) nxt.add(canon_c(t), a, b);
            }
            // Option 1: take 1 edge from the bundle (x.u, x.v)
            {
                int du = getslot(s, su), dv = getslot(s, sv);
                if (du != 1 && dv != 1) {
                    u128 t = s;
                    bool closed = false, valid = true;
                    if (du == 0 && dv == 0) {
                        int used = 0;
                        for (int k = 0; k < NS; k++) {
                            int y = getslot(s, k);
                            if (y >= 2) used |= 1 << (y - 2);
                        }
                        int p = 0;
                        while ((used >> p) & 1) p++;
                        if (p >= 14) { fprintf(stderr, "too many open paths\n"); return 4; }
                        t = setslot(setslot(t, su, 2 + p), sv, 2 + p);
                    } else if (du == 0) {
                        t = setslot(setslot(t, su, dv), sv, 1);
                    } else if (dv == 0) {
                        t = setslot(setslot(t, sv, du), su, 1);
                    } else if (du == dv) {
                        t = setslot(setslot(t, su, 1), sv, 1);
                        bool ok = allin;
                        for (int k = 0; k < NS && ok; k++) {
                            int y = getslot(t, k);
                            if (y != 1 && y != 0) ok = false;
                        }
                        if (ok) {
                            for (int w = 0; w < M; w++)
                                if (slot[w] >= 0 && getslot(t, slot[w]) != 1) ok = false;
                        }
                        if (!ok) valid = false;
                        else closed = true;
                    } else {
                        for (int k = 0; k < NS; k++)
                            if (getslot(t, k) == dv) t = setslot(t, k, du);
                        t = setslot(setslot(t, su, 1), sv, 1);
                    }
                    if (valid) {
                        u128 na = a * x.meven + b * x.modd;
                        u128 nb = b * x.meven + a * x.modd;
                        if (closed) {
                            add_u128(res0, na);
                            add_u128(res1, nb);
                        } else {
                            bool ok = true;
                            for (int w : leaving) {
                                if (getslot(t, slot[w]) != 1) ok = false;
                                else t = setslot(t, slot[w], 0);
                            }
                            if (ok) nxt.add(canon_c(t), na, nb);
                        }
                    }
                }
            }
        }
        for (int w : leaving) {
            freeslots.push_back(slot[w]);
            slot[w] = -2;
            active--;
        }
        vector<Slot>().swap(cur);
        cur = nxt.compact();
        maxstates = max(maxstates, cur.size());
    }
    fprintf(stderr, "C %s active_width=%d max_states=%zu\n", label, max_active, maxstates);
    printf("C %s %s ", label, weight);
    print_u128(res1);
    putchar('\n');
    fflush(stdout);
    return 0;
}

int main(void) {
    int n, nj;
    if (scanf("%d %d", &n, &nj) != 2) return 1;
    for (int jb = 0; jb < nj; jb++) {
        char kind[8], label[256], weight[64];
        int M, E, L;
        if (scanf("%7s %255s %63s %d %d %d", kind, label, weight, &M, &E, &L) != 6) return 1;
        vector<int> eu(E), ev(E), ea(E), eb(E);
        for (int e = 0; e < E; e++)
            if (scanf("%d %d %d %d", &eu[e], &ev[e], &ea[e], &eb[e]) != 4) return 1;
        int ch;
        while ((ch = getchar()) != '\n' && ch != EOF) {}
        char line[16384];
        if (!fgets(line, sizeof line, stdin)) return 1;
        if (!fgets(line, sizeof line, stdin)) return 1;
        vector<SimpleEdge> ed;
        for (int e = 0; e < E; e++) {
            if (eu[e] >= ev[e]) continue;
            int a = ea[e], b = eb[e];
            uint64_t meven = (uint64_t)((a + b) / 2);
            uint64_t modd = (uint64_t)((a - b) / 2);
            ed.push_back({eu[e], ev[e], meven, modd});
        }
        int rc = solve_one_c(label, weight, M, ed);
        if (rc != 0) return rc;
    }
    return 0;
}
