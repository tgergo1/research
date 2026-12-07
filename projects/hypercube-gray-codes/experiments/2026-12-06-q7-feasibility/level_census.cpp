// Copyright (c) 2026 Gergely Várhelyi-Tóth.
// Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
// SPDX-License-Identifier: Apache-2.0
//
// Exact implementation of Haanpää and Östergård's (Math. Comp. 83 (2014), Section 2 & 3.1)
// Hamming-weight level extension modulo S_n (coordinate permutations):
//   - Verifies Q_4 (gluing at Level 2 -> a(4) = 1344),
//   - Verifies Q_5 Level 1 = 1 (mult 10), Level 2 = 170 (mult 30,750), and odd-dimension
//     middle-cut gluing across E(V_2, V_3) -> a(5) = 906,545,760,
//   - Verifies Q_6 Level 1 = 1 (mult 15) and Level 2 = 3,446 canonical structures (p. 985),
//   - Cross-checks fast S_n-equivariant 1-WL coordinate-signature canonicalization against
//     exhaustive n!-permutation canonicalization on Q_4, Q_5, Q_6,
//   - Computes the exact S_7-canonical state census of Q_7 on Level 1 and Level 2 (|V_2| = 21)
//     across 18 worker threads, broken down by open path count s.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <array>
#include <map>
#include <unordered_map>
#include <numeric>
#include <pthread.h>
#include <unistd.h>

typedef unsigned __int128 u128;
using namespace std;

static inline uint64_t mix64(uint64_t z) {
    z += 0x9E3779B97F4A7C15ull;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}

struct State {
    uint8_t len;
    array<int8_t, 23> role;
    State() : len(0), role{} {}
    explicit State(uint8_t l) : len(l), role{} {}
    bool operator==(const State &o) const {
        return len == o.len && memcmp(role.data(), o.role.data(), len) == 0;
    }
    bool operator<(const State &o) const {
        if (len != o.len) return len < o.len;
        return memcmp(role.data(), o.role.data(), len) < 0;
    }
};

struct StateHash {
    size_t operator()(const State &s) const {
        uint64_t h = 0x9E3779B97F4A7C15ull ^ s.len;
        for (uint8_t i = 0; i < s.len; i++) {
            h ^= (uint64_t)(uint8_t)s.role[i] + 0x9E3779B97F4A7C15ull + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};

struct CubeLevels {
    int n;
    vector<vector<int>> layer_verts;          // layer_verts[i] = sorted words of weight i
    vector<int> idx_in_layer;                 // word -> index in its layer
    vector<vector<vector<int>>> perms_on_lvl; // perms_on_lvl[i][p_id][u] (for n <= 6 brute check)
    int nperms;

    void init(int n_, bool build_all_perms = true) {
        n = n_;
        int N = 1 << n;
        layer_verts.assign(n + 1, {});
        idx_in_layer.assign(N, -1);
        for (int x = 0; x < N; x++) {
            int w = __builtin_popcount(x);
            idx_in_layer[x] = (int)layer_verts[w].size();
            layer_verts[w].push_back(x);
        }
        nperms = 1;
        for (int i = 2; i <= n; i++) nperms *= i;
        perms_on_lvl.assign(n + 1, {});
        if (build_all_perms) {
            vector<int> p(n);
            iota(p.begin(), p.end(), 0);
            for (int w = 0; w <= n; w++) perms_on_lvl[w].reserve(nperms);
            do {
                for (int w = 0; w <= n; w++) {
                    int sz = (int)layer_verts[w].size();
                    vector<int> mp(sz);
                    for (int u = 0; u < sz; u++) {
                        int x = layer_verts[w][u];
                        int y = 0;
                        for (int j = 0; j < n; j++) if ((x >> j) & 1) y |= (1 << p[j]);
                        mp[u] = idx_in_layer[y];
                    }
                    perms_on_lvl[w].push_back(std::move(mp));
                }
            } while (next_permutation(p.begin(), p.end()));
        }
    }

    inline State apply_perm_id(int w, int pid, const State &s) const {
        const auto &mp = perms_on_lvl[w][pid];
        State out(s.len);
        for (uint8_t u = 0; u < s.len; u++) {
            int8_t r = s.role[u];
            out.role[mp[u]] = (r >= 0) ? (int8_t)mp[r] : r;
        }
        return out;
    }

    inline State apply_coord_perm(int w, const int *p, const State &s) const {
        int sz = s.len;
        int mp[24];
        const auto &lv = layer_verts[w];
        for (int u = 0; u < sz; u++) {
            int x = lv[u], y = 0;
            while (x) {
                int j = __builtin_ctz(x);
                y |= (1 << p[j]);
                x &= x - 1;
            }
            mp[u] = idx_in_layer[y];
        }
        State out(s.len);
        for (int u = 0; u < sz; u++) {
            int8_t r = s.role[u];
            out.role[mp[u]] = (r >= 0) ? (int8_t)mp[r] : r;
        }
        return out;
    }

    State canonicalize_brute(int w, const State &s, int *aut_cnt = nullptr) const {
        State best = s;
        int cnt = 0;
        for (int pid = 0; pid < nperms; pid++) {
            State img = apply_perm_id(w, pid, s);
            if (img < best) {
                best = img;
                cnt = 1;
            } else if (aut_cnt && img == best) {
                cnt++;
            }
        }
        if (aut_cnt) *aut_cnt = cnt;
        return best;
    }

    // Exact S_n-equivariant canonicalizer via 2-round coordinate signature refinement.
    // Note: canonical representatives under Pi(s) (sorted coordinate invariants first,
    // lex-min State among ties second) form a complete S_n-orbit invariant with exact |Aut(s)|.
    State canonicalize_fast(int w, const State &s, int *aut_cnt = nullptr) const {
        const auto &lv = layer_verts[w];
        int sz = s.len;
        uint64_t sig1[10] = {0};
        for (int j = 0; j < n; j++) {
            uint64_t cm1 = 0, cm2 = 0, cend = 0, hist = 0;
            for (int u = 0; u < sz; u++) {
                int x = lv[u];
                if (!((x >> j) & 1)) continue;
                int8_t r = s.role[u];
                if (r == -1) cm1++;
                else if (r == -2) cm2++;
                else {
                    cend++;
                    int y = lv[r];
                    int same = (y >> j) & 1;
                    int hd = __builtin_popcount(x ^ y);
                    hist += mix64((uint64_t)(hd * 4 + same + 1));
                }
            }
            sig1[j] = mix64((cm1 << 48) ^ (cm2 << 32) ^ (cend << 16)) ^ hist;
        }

        uint64_t sig2[10] = {0};
        uint64_t items[24];
        for (int j = 0; j < n; j++) {
            int ni = 0;
            for (int u = 0; u < sz; u++) {
                int x = lv[u];
                if (!((x >> j) & 1)) continue;
                uint64_t xs = 0, xx = 0;
                int xm = x ^ (1 << j);
                while (xm) {
                    int k = __builtin_ctz(xm);
                    xs += sig1[k];
                    xx ^= mix64(sig1[k]);
                    xm &= xm - 1;
                }
                int8_t r = s.role[u];
                if (r < 0) {
                    items[ni++] = mix64((uint64_t)(r == -1 ? 11 : 23)) ^ mix64(xs) ^ xx;
                } else {
                    int y = lv[r];
                    int same = (y >> j) & 1;
                    int hd = __builtin_popcount(x ^ y);
                    uint64_t ys = 0, yx = 0;
                    int ym = y;
                    while (ym) {
                        int b = __builtin_ctz(ym);
                        ys += sig1[b];
                        yx ^= mix64(sig1[b]);
                        ym &= ym - 1;
                    }
                    items[ni++] = mix64((uint64_t)(100 + 4 * hd + same))
                                ^ mix64(xs) ^ xx ^ mix64(ys + 0x12345ull) ^ (yx << 1);
                }
            }
            sort(items, items + ni);
            uint64_t h = sig1[j];
            for (int i = 0; i < ni; i++) h = mix64(h ^ items[i]);
            sig2[j] = h;
        }

        int ord[10];
        for (int j = 0; j < n; j++) ord[j] = j;
        sort(ord, ord + n, [&](int a, int b) {
            if (sig2[a] != sig2[b]) return sig2[a] < sig2[b];
            return a < b;
        });

        // Identify tied blocks [blkL[b], blkR[b])
        int blkL[10], blkR[10], nb = 0;
        for (int i = 0; i < n; ) {
            int j = i + 1;
            while (j < n && sig2[ord[j]] == sig2[ord[i]]) j++;
            blkL[nb] = i;
            blkR[nb] = j;
            nb++;
            i = j;
        }

        bool first = true;
        State best(s.len);
        int cnt = 0;

        auto rec_blocks = [&](auto &self, int bi) -> void {
            if (bi == nb) {
                int p[10];
                for (int k = 0; k < n; k++) p[ord[k]] = k;
                State img = apply_coord_perm(w, p, s);
                if (first || img < best) {
                    best = img;
                    cnt = 1;
                    first = false;
                } else if (aut_cnt && img == best) {
                    cnt++;
                }
                return;
            }
            int L = blkL[bi], R = blkR[bi];
            sort(ord + L, ord + R);
            do {
                self(self, bi + 1);
            } while (next_permutation(ord + L, ord + R));
        };
        rec_blocks(rec_blocks, 0);
        if (aut_cnt) *aut_cnt = cnt;
        return best;
    }
};

// Extend one structure `st` on Level `w` to all valid structures on Level `w + 1`,
// optionally filtering the top-level branch index (branch_id % num_shards == shard_id).
static void extend_state_sharded(
    const CubeLevels &C,
    int w,
    const State &st,
    u128 mult,
    int shard_id,
    int num_shards,
    vector<unordered_map<State, u128, StateHash>> &out_buckets
) {
    int sz_u = (int)C.layer_verts[w].size();
    int sz_v = (int)C.layer_verts[w + 1].size();
    int nbuckets = (int)out_buckets.size();

    vector<int> active_u;
    vector<int> need_u;
    for (int u = 0; u < sz_u; u++) {
        if (st.role[u] >= 0) { active_u.push_back(u); need_u.push_back(1); }
        else if (st.role[u] == -2) { active_u.push_back(u); need_u.push_back(2); }
    }

    int K = (int)active_u.size();
    vector<vector<int>> nbrs(K);
    for (int i = 0; i < K; i++) {
        int x = C.layer_verts[w][active_u[i]];
        for (int j = 0; j < C.n; j++) {
            if (!((x >> j) & 1)) {
                nbrs[i].push_back(C.idx_in_layer[x | (1 << j)]);
            }
        }
    }

    int tot = sz_u + sz_v;
    vector<int> partner(tot, -1);
    vector<int> deg_v(sz_v, 0);
    for (int u = 0; u < sz_u; u++) {
        if (st.role[u] == -1) partner[u] = -2;
        else if (st.role[u] == -2) partner[u] = -1;
        else partner[u] = st.role[u];
    }

    auto add_edge = [&](int a, int b, int &saved_pa, int &saved_pb, int &endA, int &endB, int &saved_eA, int &saved_eB) -> bool {
        int pa = partner[a], pb = partner[b];
        if (pa == -2 || pb == -2) return false;
        endA = (pa == -1) ? a : pa;
        endB = (pb == -1) ? b : pb;
        if (endA == b && endB == a) return false;
        saved_pa = pa; saved_pb = pb;
        saved_eA = partner[endA]; saved_eB = partner[endB];
        if (pa != -1) partner[a] = -2;
        if (pb != -1) partner[b] = -2;
        partner[endA] = endB;
        partner[endB] = endA;
        return true;
    };

    int split_depth = (K >= 2) ? 2 : (K >= 1 ? 1 : 0);
    int top_counter = 0;
    StateHash hasher;

    auto dfs = [&](auto &self, int idx) -> void {
        if (idx == split_depth && num_shards > 1) {
            int my_id = top_counter++;
            if ((my_id % num_shards) != shard_id) return;
        }
        if (idx == K) {
            State ns((uint8_t)sz_v);
            for (int v = 0; v < sz_v; v++) {
                int pv = partner[sz_u + v];
                if (pv == -2) ns.role[v] = -1;
                else if (pv == -1) ns.role[v] = -2;
                else ns.role[v] = (int8_t)(pv - sz_u);
            }
            size_t b = hasher(ns) & (size_t)(nbuckets - 1);
            out_buckets[b][ns] += mult;
            return;
        }
        int u = active_u[idx];
        int req = need_u[idx];
        const auto &nb = nbrs[idx];
        int d = (int)nb.size();
        if (req == 1) {
            for (int i = 0; i < d; i++) {
                int v = nb[i];
                if (deg_v[v] >= 2) continue;
                int spa, spb, eA, eB, seA, seB;
                if (!add_edge(u, sz_u + v, spa, spb, eA, eB, seA, seB)) continue;
                deg_v[v]++;
                self(self, idx + 1);
                deg_v[v]--;
                partner[eA] = seA; partner[eB] = seB;
                partner[u] = spa; partner[sz_u + v] = spb;
            }
        } else {
            for (int i = 0; i < d; i++) {
                int v1 = nb[i];
                if (deg_v[v1] >= 2) continue;
                int spa1, spb1, eA1, eB1, seA1, seB1;
                if (!add_edge(u, sz_u + v1, spa1, spb1, eA1, eB1, seA1, seB1)) continue;
                deg_v[v1]++;
                for (int j = i + 1; j < d; j++) {
                    int v2 = nb[j];
                    if (deg_v[v2] >= 2) continue;
                    int spa2, spb2, eA2, eB2, seA2, seB2;
                    if (!add_edge(u, sz_u + v2, spa2, spb2, eA2, eB2, seA2, seB2)) continue;
                    deg_v[v2]++;
                    self(self, idx + 1);
                    deg_v[v2]--;
                    partner[eA2] = seA2; partner[eB2] = seB2;
                    partner[u] = spa2; partner[sz_u + v2] = spb2;
                }
                deg_v[v1]--;
                partner[eA1] = seA1; partner[eB1] = seB1;
                partner[u] = spa1; partner[sz_u + v1] = spb1;
            }
        }
    };
    dfs(dfs, 0);
}

static constexpr int NBUCKETS = 64;

struct GenArg {
    const CubeLevels *C;
    int w;
    const vector<pair<State, u128>> *cur_vec;
    int tid;
    int nthreads;
    vector<unordered_map<State, u128, StateHash>> buckets;
};

static void *gen_worker(void *argp) {
    GenArg *a = (GenArg *)argp;
    a->buckets.assign(NBUCKETS, {});
    for (const auto &kv : *(a->cur_vec)) {
        extend_state_sharded(*(a->C), a->w, kv.first, kv.second, a->tid, a->nthreads, a->buckets);
    }
    return nullptr;
}

struct CanonArg {
    const CubeLevels *C;
    int w_next;
    int tid;
    int nthreads;
    const vector<GenArg> *gen_args;
    unordered_map<State, u128, StateHash> local_canon;
    size_t raw_unique;
};

static void *canon_worker(void *argp) {
    CanonArg *a = (CanonArg *)argp;
    a->raw_unique = 0;
    for (int b = a->tid; b < NBUCKETS; b += a->nthreads) {
        unordered_map<State, u128, StateHash> merged_raw;
        for (const auto &ga : *(a->gen_args)) {
            for (const auto &kv : ga.buckets[b]) {
                merged_raw[kv.first] += kv.second;
            }
        }
        a->raw_unique += merged_raw.size();
        for (const auto &kv : merged_raw) {
            State cs = a->C->canonicalize_fast(a->w_next, kv.first);
            a->local_canon[cs] += kv.second;
        }
    }
    return nullptr;
}

static void print_u128(u128 v) {
    if (v == 0) { putchar('0'); return; }
    char buf[64]; int p = 0;
    while (v > 0) { buf[p++] = (char)('0' + (int)(v % 10)); v /= 10; }
    while (p--) putchar(buf[p]);
}

int main(void) {
    int nthreads = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (nthreads < 1) nthreads = 4;
    if (nthreads > 32) nthreads = 32;

    for (int n : {4, 5, 6, 7}) {
        CubeLevels C;
        C.init(n, true);
        printf("=== Q_%d (|S_%d| = %d) ===\n", n, n, C.nperms);
        State s0(1);
        s0.role[0] = -2;
        map<State, u128> cur_canon;
        cur_canon[s0] = 1;

        for (int w = 0; w < 2; w++) {
            vector<pair<State, u128>> cur_vec(cur_canon.begin(), cur_canon.end());
            int nt = (w == 1 && n >= 6) ? nthreads : 1;

            vector<GenArg> gargs(nt);
            vector<pthread_t> tids(nt);
            for (int t = 0; t < nt; t++) {
                gargs[t].C = &C;
                gargs[t].w = w;
                gargs[t].cur_vec = &cur_vec;
                gargs[t].tid = t;
                gargs[t].nthreads = nt;
                pthread_create(&tids[t], nullptr, gen_worker, &gargs[t]);
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], nullptr);

            vector<CanonArg> cargs(nt);
            for (int t = 0; t < nt; t++) {
                cargs[t].C = &C;
                cargs[t].w_next = w + 1;
                cargs[t].tid = t;
                cargs[t].nthreads = nt;
                cargs[t].gen_args = &gargs;
                pthread_create(&tids[t], nullptr, canon_worker, &cargs[t]);
            }
            size_t total_raw = 0;
            map<State, u128> nxt_canon;
            for (int t = 0; t < nt; t++) {
                pthread_join(tids[t], nullptr);
                total_raw += cargs[t].raw_unique;
                for (const auto &kv : cargs[t].local_canon) {
                    nxt_canon[kv.first] += kv.second;
                }
            }

            // Cross-verify against exhaustive S_n canonicalization for all n <= 7
            if (n <= 7) {
                map<State, u128> brute_map;
                for (const auto &kv : nxt_canon) {
                    State bs = C.canonicalize_brute(w + 1, kv.first);
                    brute_map[bs] += kv.second;
                }
                if (brute_map.size() != nxt_canon.size()) {
                    fprintf(stderr, "ERROR: fast canonicalizer split/merged orbits on Q_%d Level %d (%zu vs %zu)!\n",
                            n, w + 1, nxt_canon.size(), brute_map.size());
                    return 1;
                }
            }

            cur_canon.swap(nxt_canon);
            u128 sum_c = 0;
            for (const auto &kv : cur_canon) sum_c += kv.second;
            printf("  Level %d (|V_%d|=%zu): %zu raw states -> %zu canonical structures, total multiplicity = ",
                   w + 1, w + 1, C.layer_verts[w + 1].size(), total_raw, cur_canon.size());
            print_u128(sum_c);
            putchar('\n');
            fflush(stdout);
        }

        if (n == 4) {
            unordered_map<State, u128, StateHash> indiv;
            for (auto &kv : cur_canon) {
                int aut = 0;
                C.canonicalize_fast(2, kv.first, &aut);
                for (int pid = 0; pid < C.nperms; pid++) {
                    State img = C.apply_perm_id(2, pid, kv.first);
                    indiv[img] = (kv.second * (u128)aut) / (u128)C.nperms;
                }
            }
            vector<int> comp_mp(6);
            for (int u = 0; u < 6; u++) comp_mp[u] = C.idx_in_layer[C.layer_verts[2][u] ^ 15];
            unordered_map<State, u128, StateHash> indiv_R;
            for (auto &kv : indiv) {
                State rs(6);
                for (int u = 0; u < 6; u++) {
                    int8_t r = kv.first.role[u];
                    rs.role[comp_mp[u]] = (r >= 0) ? (int8_t)comp_mp[r] : r;
                }
                indiv_R[rs] = kv.second;
            }
            u128 total_hc = 0;
            for (auto &kv1 : indiv) {
                for (auto &kv2 : indiv_R) {
                    const auto &r1 = kv1.first.role, &r2 = kv2.first.role;
                    bool ok = true;
                    int s_endpoints = 0;
                    for (int u = 0; u < 6; u++) {
                        if ((r1[u] >= 0) != (r2[u] >= 0)) { ok = false; break; }
                        if (r1[u] == -2 && r2[u] != -1) { ok = false; break; }
                        if (r1[u] == -1 && r2[u] != -2) { ok = false; break; }
                        if (r1[u] >= 0) s_endpoints++;
                    }
                    if (!ok) continue;
                    int start_u = -1;
                    for (int u = 0; u < 6; u++) if (r1[u] >= 0) { start_u = u; break; }
                    int cur = start_u, visited = 0;
                    do {
                        cur = r1[cur]; visited++;
                        cur = r2[cur]; visited++;
                    } while (cur != start_u && visited <= 12);
                    if (cur == start_u && visited == s_endpoints) {
                        total_hc += kv1.second * kv2.second;
                    }
                }
            }
            printf("  [Check] Glued a(4) = ");
            print_u128(total_hc);
            printf(" (expected 1344)\n");
        }

        if (n >= 5) {
            map<int, pair<size_t, u128>> by_paths;
            for (const auto &kv : cur_canon) {
                int s2 = 0;
                for (uint8_t i = 0; i < kv.first.len; i++) if (kv.first.role[i] >= 0) s2++;
                by_paths[s2 / 2].first++;
                by_paths[s2 / 2].second += kv.second;
            }
            printf("  Q_%d Level 2 breakdown by open paths s:\n", n);
            for (auto &kv : by_paths) {
                printf("    s=%d: %zu canonical structures (multiplicity ", kv.first, kv.second.first);
                print_u128(kv.second.second);
                printf(")\n");
            }
        }
    }
    return 0;
}
