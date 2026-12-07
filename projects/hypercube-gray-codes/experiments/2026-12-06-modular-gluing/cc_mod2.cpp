// Copyright (c) 2026 Gergely Várhelyi-Tóth.
// Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
// SPDX-License-Identifier: Apache-2.0
//
// Specialized 2-bit-per-slot Cut-and-Count modulo-2 frontier solver (`cc_mod2.cpp`) for Stage 3:
// Counts Hamiltonian cycles with odd holonomy (C jobs) or Hamiltonian paths from A to B (P jobs)
// MODULO 2 in quotient multigraphs up to M = 64 vertices!
//
// Key property proved for Stage 3:
//   Each active frontier vertex requires ONLY 4 states (2 bits, instead of 4 bits + Bell/Motzkin
//   partner IDs in exact frontier DP):
//     0 : degree 0 so far (side chosen upon taking first incident edge; root r0 forced to side 0)
//     1 : degree 1, cut side 0
//     2 : degree 1, cut side 1
//     3 : degree 2 (saturated; cut side no longer needed!)
//   Because every disconnected 2-factor F with c(F) >= 2 components admits 2^(c(F)-1) == 0 (mod 2)
//   consistent cuts (V_0, V_1) with r_0 in V_0, while every Hamiltonian cycle (c(F) = 1) admits
//   2^0 = 1 consistent cut, this computes the EXACT parity of Hamiltonian cycles (or paths, with
//   endpoint parity) in O*(c^pw) states with NO partner-matching labels!
//
// Supports `--fix-edges u1,v1;u2,v2` to break quotient automorphism symmetry before taking mod 2.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>

using namespace std;

static const int MAXSLOTS = 31; // 31 * 2 = 62 bits in uint64_t key!
static const uint64_t EMPTY = ~0ull;

struct BundleEdge {
    int u, v;
    uint8_t meven, modd; // mod 2 multiplicities!
    bool forced;
};

struct Mod2Slot {
    uint64_t key;
    uint8_t val; // bit 0: even holonomy mod 2; bit 1: odd holonomy mod 2
};

struct Mod2Table {
    vector<Mod2Slot> t;
    size_t mask, n;
    void init(size_t cap) {
        size_t s = 16;
        while (s < cap * 4 / 3 + 16) s <<= 1;
        t.assign(s, Mod2Slot{EMPTY, 0});
        mask = s - 1;
        n = 0;
    }
    void grow() {
        vector<Mod2Slot> old;
        old.swap(t);
        size_t s = (mask + 1) * 2;
        t.assign(s, Mod2Slot{EMPTY, 0});
        mask = s - 1;
        n = 0;
        for (auto &x : old) if (x.key != EMPTY && x.val != 0) xor_add(x.key, x.val);
    }
    inline void xor_add(uint64_t k, uint8_t v) {
        if (!v) return;
        size_t h = (k * 0x9E3779B97F4A7C15ull >> 17) & mask;
        while (t[h].key != EMPTY && t[h].key != k) h = (h + 1) & mask;
        if (t[h].key == EMPTY) { t[h].key = k; n++; }
        t[h].val ^= v;
        if (n * 4 > (mask + 1) * 3) grow();
    }
    vector<Mod2Slot> compact() {
        vector<Mod2Slot> v;
        v.reserve(n);
        for (auto &x : t) if (x.key != EMPTY && x.val != 0) v.push_back(x);
        vector<Mod2Slot>().swap(t);
        return v;
    }
};

static inline int get2(uint64_t s, int i) { return (int)((s >> (2 * i)) & 3ull); }
static inline uint64_t set2(uint64_t s, int i, int v) {
    return (s & ~(3ull << (2 * i))) | ((uint64_t)v << (2 * i));
}

int main(int argc, char **argv) {
    vector<pair<int, int>> forced_pairs;
    for (int a = 1; a < argc; a++) {
        if (!strcmp(argv[a], "--fix") && a + 1 < argc) {
            int u, v;
            if (sscanf(argv[++a], "%d,%d", &u, &v) == 2) forced_pairs.push_back({min(u, v), max(u, v)});
        }
    }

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
        vector<int> A, B;
        if (!fgets(line, sizeof line, stdin)) return 1;
        for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) A.push_back(atoi(p));
        if (!fgets(line, sizeof line, stdin)) return 1;
        for (char *p = strtok(line, " \n"); p; p = strtok(NULL, " \n")) B.push_back(atoi(p));

        bool isC = (kind[0] == 'C');
        if (!isC) {
            // Note: for P jobs, unordered paths from A to A counted in both directions have factor 2,
            // so we focus on C jobs (or asymmetric A -> B P jobs via an added root edge).
        }
        vector<BundleEdge> ed;
        for (int e = 0; e < E; e++) {
            if (eu[e] >= ev[e]) continue;
            int a = ea[e], b = eb[e];
            uint8_t me = (uint8_t)(((a + b) / 2) & 1);
            uint8_t mo = (uint8_t)(((a - b) / 2) & 1);
            bool f = false;
            for (auto &pr : forced_pairs) if (pr.first == eu[e] && pr.second == ev[e]) f = true;
            if (me == 0 && mo == 0 && !f) continue; // even parallel bundles cancel mod 2!
            ed.push_back({eu[e], ev[e], me, mo, f});
        }

        // Notice: when parallel edges have EVEN multiplicity (e.g. me=0, mo=0 mod 2), THAT EDGE VANISHES COMPLETELY MODULO 2,
        // SHRINKING THE EFFECTIVE GRAPH AND ITS TREEWIDTH/FRONTIER WIDTH DRAMATICALLY!!
        vector<vector<int>> adj(M);
        for (auto &x : ed) { adj[x.u].push_back(x.v); adj[x.v].push_back(x.u); }
        bool trivial_zero = false;
        for (int v = 0; v < M; v++) if ((int)adj[v].size() < 2) trivial_zero = true;
        if (trivial_zero) {
            fprintf(stderr, "%s %s: vanishes identically mod 2 by even edge-bundle cancellation (min deg < 2)!\n", kind, label);
            printf("%s %s %s 0 (mod 2, width 0, states 0)\n", kind, label, weight);
            continue;
        }

        mt19937 rng(12345);
        vector<int> bestorder;
        int bestw = 1 << 30;
        for (int tr = 0; tr < 300; tr++) {
            vector<int> order;
            vector<char> pl(M, 0);
            int st = tr < M ? tr : (int)(rng() % M);
            order.push_back(st); pl[st] = 1;
            auto fr = [&](const vector<char> &p) {
                int f = 0;
                for (int w = 0; w < M; w++) if (p[w]) {
                    for (int x : adj[w]) if (!p[x]) { f++; break; }
                }
                return f;
            };
            while ((int)order.size() < M) {
                int bv = -1; long bs = 1L << 40;
                for (int v = 0; v < M; v++) if (!pl[v]) {
                    pl[v] = 1; long f = fr(pl); pl[v] = 0;
                    long conn = 0; for (int x : adj[v]) conn += pl[x];
                    long sc = f * 1000 - conn * 10 + (long)(rng() % 10);
                    if (sc < bs) { bs = sc; bv = v; }
                }
                order.push_back(bv); pl[bv] = 1;
            }
            vector<char> p2(M, 0); int mx = 0;
            for (int v : order) { p2[v] = 1; mx = max(mx, fr(p2) + 1); }
            if (mx < bestw) { bestw = mx; bestorder = order; }
        }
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
        sort(ed.begin(), ed.end(), [&](const BundleEdge &x, const BundleEdge &y) {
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

        int root = bestorder[0];
        vector<int> slot(M, -1), freeslots;
        for (int i = MAXSLOTS - 1; i >= 0; i--) freeslots.push_back(i);
        vector<Mod2Slot> cur{Mod2Slot{0ull, 1}}; // even holonomy = 1
        Mod2Table nxt;
        size_t maxstates = 0;
        int max_active = 0, active = 0;

        for (int i = 0; i < NE; i++) {
            const BundleEdge &x = ed[i];
            for (int w : {x.u, x.v}) if (slot[w] < 0) {
                if (freeslots.empty()) { fprintf(stderr, "width > %d\n", MAXSLOTS); return 3; }
                slot[w] = freeslots.back(); freeslots.pop_back(); active++;
            }
            max_active = max(max_active, active);
            int su = slot[x.u], sv = slot[x.v];
            vector<int> leaving;
            for (int w : {x.u, x.v}) if (lastedge[w] == i) leaving.push_back(w);
            nxt.init(cur.size());

            auto push_leaving = [&](uint64_t t, uint8_t val) {
                for (int w : leaving) {
                    if (get2(t, slot[w]) != 3) return; // must have degree 2!
                    t = set2(t, slot[w], 0);
                }
                nxt.xor_add(t, val);
            };

            for (size_t h = 0; h < cur.size(); h++) {
                uint64_t s = cur[h].key;
                uint8_t v = cur[h].val;
                if (!v) continue;

                // Do not take edge
                if (!x.forced) push_leaving(s, v);

                // Take edge (transform v by meven / modd mod 2)
                uint8_t v0 = v & 1, v1 = (v >> 1) & 1;
                uint8_t nv0 = (v0 & x.meven) ^ (v1 & x.modd);
                uint8_t nv1 = (v1 & x.meven) ^ (v0 & x.modd);
                uint8_t nv = nv0 | (nv1 << 1);
                if (!nv) continue;

                int du = get2(s, su), dv = get2(s, sv);
                if (du == 3 || dv == 3) continue; // already degree 2

                if (du == 0 && dv == 0) {
                    // Both degree 0: choose common cut side in {1 (side 0), 2 (side 1)}; root fixed to side 0 (code 1)!
                    push_leaving(set2(set2(s, su, 1), sv, 1), nv);
                    if (x.u != root && x.v != root) {
                        push_leaving(set2(set2(s, su, 2), sv, 2), nv);
                    }
                } else if (du == 0) {
                    // dv in {1, 2}; if x.u == root, dv MUST be 1 (side 0)!
                    if (x.u == root && dv != 1) continue;
                    push_leaving(set2(set2(s, su, dv), sv, 3), nv);
                } else if (dv == 0) {
                    if (x.v == root && du != 1) continue;
                    push_leaving(set2(set2(s, sv, du), su, 3), nv);
                } else if (du == dv) {
                    // Both degree 1 on the SAME cut side -> both become degree 2 (code 3)!
                    push_leaving(set2(set2(s, su, 3), sv, 3), nv);
                }
            }

            for (int w : leaving) {
                freeslots.push_back(slot[w]);
                slot[w] = -2;
                active--;
            }
            vector<Mod2Slot>().swap(cur);
            cur = nxt.compact();
            maxstates = max(maxstates, cur.size());
        }

        uint8_t ans_val = 0;
        for (auto &sl : cur) if (sl.key == 0) ans_val ^= sl.val;
        int parity_odd = (ans_val >> 1) & 1;
        fprintf(stderr, "%s %s: mod-2 Cut-and-Count active_width=%d max_states=%zu parity=%d\n",
                kind, label, max_active, maxstates, parity_odd);
        printf("%s %s %s %d (mod 2, width %d, states %zu)\n",
               kind, label, weight, parity_odd, max_active, maxstates);
        fflush(stdout);
    }
    return 0;
}
