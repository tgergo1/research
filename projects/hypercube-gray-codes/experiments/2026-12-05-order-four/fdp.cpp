// Copyright (c) 2026 Gergely Várhelyi-Tóth.
// Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
// SPDX-License-Identifier: Apache-2.0
//
// Second, independent count of the jobs of prep4.py and prep2.py by frontier dynamic
// programming over the edges of the quotient multigraph (see README.md). Unlike count4.c it
// uses only additions of non-negative numbers, so with the overflow check below the counts
// are exact integers, not residues.
//
// C job: Hamiltonian cycles of the quotient with an odd number of edges of odd holonomy.
// P job: Hamiltonian paths from the start set to the end set, as Hamiltonian cycles through
//        two added vertices s ~ start set, t ~ end set and a forced edge s-t.
//
// Input: one job on stdin, in the format of prep4.py with header "n 1".
// Output: "kind label weight F". Exit codes: 2 overflow, 3 frontier wider than the key
// (rebuild with -DWIDE), 4 too many open paths.
// Build: c++ -O3 -o fdp fdp.cpp   (and c++ -O3 -DWIDE -o fdpw fdp.cpp)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <random>
#include <string>
#include <cmath>
typedef unsigned __int128 u128;
using namespace std;

struct Edge { int u, v, par; bool forced; };

// state: up to 16 frontier slots, 4 bits each: 0 = degree 0, 1 = degree 2,
// 2 + p = endpoint of open path p (p < 14). The frontier slot list is fixed per step.
// Parity of the number of chosen odd edges is kept as two counters.

// Counts are 64-bit; every addition is checked for overflow (the program stops if one
// occurs), so the counts are exact.
#ifdef WIDE
typedef u128 Key; static const int NS = 32;
#else
typedef uint64_t Key; static const int NS = 16;
#endif
static const Key EMPTY = ~(Key)0;
struct Slot { Key key; uint64_t c0, c1; };
struct Table {
    vector<Slot> t; size_t mask, n;
    void init(size_t cap) { size_t s = 1; while (s < cap * 4 / 3 + 16) s <<= 1; t.assign(s, Slot{EMPTY, 0, 0}); t.shrink_to_fit(); mask = s - 1; n = 0; }
    void grow() { // double the capacity, rehashing in place order
        vector<Slot> old; old.swap(t); size_t s = (mask + 1) * 2; t.assign(s, Slot{EMPTY, 0, 0}); mask = s - 1; n = 0;
        for (auto &x : old) if (x.key != EMPTY) add(x.key, x.c0, x.c1);
    }
    void add(Key k, uint64_t a, uint64_t b) {
        size_t h = ((uint64_t)k ^ (uint64_t)(k >> 64 * (sizeof(Key) / 16)) * 0xC2B2AE3D27D4EB4Full) * 0x9E3779B97F4A7C15ull >> 17 & mask;
        while (t[h].key != EMPTY && t[h].key != k) h = (h + 1) & mask;
        if (t[h].key == EMPTY) { t[h].key = k; n++; }
        if (__builtin_add_overflow(t[h].c0, a, &t[h].c0) || __builtin_add_overflow(t[h].c1, b, &t[h].c1)) { fprintf(stderr, "overflow\n"); exit(2); }
        if (n * 4 > (mask + 1) * 3) grow();
    }
    // move the used entries into a compact vector and release the table
    vector<Slot> compact() { vector<Slot> v; v.reserve(n); for (auto &x : t) if (x.key != EMPTY) v.push_back(x); vector<Slot>().swap(t); return v; }
};

static int getslot(Key s, int i) { return (int)(s >> (4 * i)) & 15; }
static Key setslot(Key s, int i, int v) { return (s & ~((Key)15 << (4 * i))) | ((Key)v << (4 * i)); }

// canonical relabelling of path ids in order of first occurrence
static Key canon(Key s, int w) {
    int map[16]; memset(map, -1, sizeof map); int nx = 0; Key r = 0;
    for (int i = 0; i < w; i++) { int x = getslot(s, i); if (x >= 2) { int p = x - 2; if (map[p] < 0) map[p] = nx++; x = 2 + map[p]; } r |= (Key)x << (4 * i); }
    return r;
}

int main(int argc, char **argv) {
    // input: one job as written by prep4.py (header line "n 1", then 4 lines)
    int n, nj; if (scanf("%d %d", &n, &nj) != 2) return 1;
    char kind[4], label[256], weight[64]; int M, E, L;
    if (scanf("%3s %255s %63s %d %d %d", kind, label, weight, &M, &E, &L) != 6) return 1;
    vector<int> eu(E), ev(E), ea(E), eb(E);
    for (int e = 0; e < E; e++) if (scanf("%d %d %d %d", &eu[e], &ev[e], &ea[e], &eb[e]) != 4) return 1;
    int c; while ((c = getchar()) != '\n' && c != EOF) {}
    char line[8192]; vector<int> A, B;
    if (!fgets(line, sizeof line, stdin)) return 1; for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) A.push_back(atoi(p));
    if (!fgets(line, sizeof line, stdin)) return 1; for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) B.push_back(atoi(p));
    bool C = kind[0] == 'C';
    // build undirected edge list with parities
    vector<Edge> ed;
    for (int e = 0; e < E; e++) {
        if (eu[e] >= ev[e]) continue;
        int a = ea[e], b = eb[e];
        if (C) { if ((a + b) % 2) { fprintf(stderr, "bad multiplicity\n"); return 1; } int even = (a + b) / 2, odd = (a - b) / 2;
            for (int r = 0; r < even; r++) ed.push_back({eu[e], ev[e], 0, false});
            for (int r = 0; r < odd; r++) ed.push_back({eu[e], ev[e], 1, false}); }
        else for (int r = 0; r < a; r++) ed.push_back({eu[e], ev[e], 0, false});
    }
    int V = M;
    if (!C) { int s = M, t = M + 1; V = M + 2; ed.push_back({s, t, 0, true}); for (int a : A) ed.push_back({s, a, 0, false}); for (int b : B) ed.push_back({t, b, 0, false}); }
    // adjacency for ordering
    vector<vector<int>> adj(V);
    for (auto &x : ed) { adj[x.u].push_back(x.v); adj[x.v].push_back(x.u); }
    // vertex order: P jobs start with s, t; then greedy minimal frontier, best of several random starts
    mt19937 rng(12345);
    vector<int> bestorder; int bestw = 1 << 30;
    for (int trial = 0; trial < 200; trial++) {
        vector<int> order; vector<char> pl(V, 0);
        if (!C) { order = {M, M + 1}; pl[M] = pl[M + 1] = 1; }
        else { int st = rng() % V; order = {st}; pl[st] = 1; }
        auto fr = [&](vector<char> &p) { int f = 0; for (int w = 0; w < V; w++) if (p[w]) { for (int x : adj[w]) if (!p[x]) { f++; break; } } return f; };
        while ((int)order.size() < V) {
            int bv = -1; long bs = 1L << 40;
            for (int v = 0; v < V; v++) if (!pl[v]) { pl[v] = 1; long f = fr(pl); pl[v] = 0; long conn = 0; for (int x : adj[v]) conn += pl[x];
                long score = f * 1000 - conn * 10 + (rng() % 10); if (score < bs) { bs = score; bv = v; } }
            order.push_back(bv); pl[bv] = 1;
        }
        vector<char> p2(V, 0); int mx = 0; for (int v : order) { p2[v] = 1; mx = max(mx, fr(p2) + 1); }
        if (mx < bestw) { bestw = mx; bestorder = order; }
    }
    // local search: random transpositions that do not increase sum_i 4^(frontier size after i vertices)
    {
        int fixedpre = C ? 0 : 2;
        auto cost = [&](const vector<int> &ord) {
            vector<char> p(V, 0); double c = 0;
            for (int i = 0; i < V; i++) { p[ord[i]] = 1; int f = 0; for (int w = 0; w < V; w++) if (p[w]) { for (int x : adj[w]) if (!p[x]) { f++; break; } } c += pow(4.0, f); }
            return c; };
        double bc = cost(bestorder);
        for (int it = 0; it < 40000; it++) {
            int i = fixedpre + rng() % (V - fixedpre), j = fixedpre + rng() % (V - fixedpre); if (i == j) continue;
            swap(bestorder[i], bestorder[j]); double c2 = cost(bestorder);
            if (c2 <= bc) bc = c2; else swap(bestorder[i], bestorder[j]);
        }
    }
    vector<int> pos(V); for (int i = 0; i < V; i++) pos[bestorder[i]] = i;
    // edges sorted by the later endpoint, then the earlier
    sort(ed.begin(), ed.end(), [&](const Edge &x, const Edge &y) {
        int a1 = max(pos[x.u], pos[x.v]), b1 = min(pos[x.u], pos[x.v]), a2 = max(pos[y.u], pos[y.v]), b2 = min(pos[y.u], pos[y.v]);
        if (x.forced != y.forced) return x.forced; if (a1 != a2) return a1 < a2; return b1 < b2; });
    int NE = ed.size();
    vector<int> lastedge(V, -1), firstedge(V, NE);
    for (int i = 0; i < NE; i++) for (int w : {ed[i].u, ed[i].v}) { lastedge[w] = max(lastedge[w], i); firstedge[w] = min(firstedge[w], i); }
    for (int v = 0; v < V; v++) if (lastedge[v] < 0) { printf("%s %s %s 0\n", kind, label, weight); return 0; }
    // frontier simulation: slots assigned to vertices when they enter (first edge), freed when they leave (after last edge)
    vector<int> slot(V, -1); vector<int> freeslots; for (int i = NS - 1; i >= 0; i--) freeslots.push_back(i);
    vector<Slot> cur{Slot{(Key)0, 1, 0}}; Table nxt;
    uint64_t res0 = 0, res1 = 0; size_t maxstates = 0; int entered = 0;
    for (int i = 0; i < NE; i++) {
        const Edge &x = ed[i];
        for (int w : {x.u, x.v}) if (slot[w] < 0) { if (freeslots.empty()) { fprintf(stderr, "frontier too wide\n"); return 3; } slot[w] = freeslots.back(); freeslots.pop_back(); entered++; }
        int su = slot[x.u], sv = slot[x.v];
        vector<int> leaving; for (int w : {x.u, x.v}) if (lastedge[w] == i) leaving.push_back(w);
        bool allin = entered == V;
        nxt.init(cur.size());
        for (size_t h = 0; h < cur.size(); h++) {
            Key s = cur[h].key; uint64_t a = cur[h].c0, b = cur[h].c1;
            for (int take = 0; take < 2; take++) {
                if (x.forced && !take) continue;
                Key t = s; bool closed = false;
                if (take) {
                    int du = getslot(s, su), dv = getslot(s, sv);
                    if (du == 1 || dv == 1) continue;
                    if (du == 0 && dv == 0) { // new path: find unused id
                        int used = 0; for (int k = 0; k < NS; k++) { int y = getslot(s, k); if (y >= 2) used |= 1 << (y - 2); }
                        int p = 0; while (used >> p & 1) p++; if (p >= 14) { fprintf(stderr, "too many paths\n"); return 4; }
                        t = setslot(setslot(t, su, 2 + p), sv, 2 + p);
                    } else if (du == 0) { t = setslot(setslot(t, su, dv), sv, 1); }
                    else if (dv == 0) { t = setslot(setslot(t, sv, du), su, 1); }
                    else if (du == dv) { // closing a cycle
                        t = setslot(setslot(t, su, 1), sv, 1);
                        bool ok = allin; for (int k = 0; k < NS && ok; k++) { int y = getslot(t, k); if (y != 1 && y != 0) ok = false; }
                        // every vertex currently in the frontier must have degree 2
                        if (ok) for (int w = 0; w < V; w++) if (slot[w] >= 0 && getslot(t, slot[w]) != 1) ok = false;
                        if (!ok) continue; closed = true;
                    } else { // join two different paths
                        for (int k = 0; k < NS; k++) if (getslot(t, k) == dv) t = setslot(t, k, du);
                        t = setslot(setslot(t, su, 1), sv, 1);
                    }
                }
                uint64_t na = a, nb = b; if (take && x.par) { na = b; nb = a; }
                if (closed) { if (__builtin_add_overflow(res0, na, &res0) || __builtin_add_overflow(res1, nb, &res1)) { fprintf(stderr, "overflow\n"); return 2; } continue; }
                bool ok = true;
                for (int w : leaving) { if (getslot(t, slot[w]) != 1) ok = false; else t = setslot(t, slot[w], 0); }
                if (!ok) continue;
                nxt.add(canon(t, NS), na, nb);
            }
        }
        for (int w : leaving) { freeslots.push_back(slot[w]); slot[w] = -2; }
        vector<Slot>().swap(cur); cur = nxt.compact(); maxstates = max(maxstates, cur.size());
    }
    uint64_t F = C ? res1 : res0;
    fprintf(stderr, "%s width %d states %zu\n", label, bestw, maxstates);
    printf("%s %s %s %llu\n", kind, label, weight, (unsigned long long)(uint64_t)F);
    return 0;
}
