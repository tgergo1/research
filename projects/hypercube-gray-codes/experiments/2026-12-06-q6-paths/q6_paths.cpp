// Copyright (c) 2026 Gergely Várhelyi-Tóth.
// Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
// SPDX-License-Identifier: Apache-2.0
//
// Exact S_n-canonical Hamming-layer enumeration of directed and undirected Hamiltonian paths
// of Q_n (OEIS A091299(n), A284673(n), and non-cycle Hamiltonian paths A006070(n)) for 2 <= n <= 5,
// together with the exact S_n-canonical Level-1 and Level-2 path-structure census (T_0, T_1,
// T_{V_1,end}) for Q_6 and Q_7.
//
// Mathematical method:
//   By vertex transitivity of B_n on V(Q_n), A091299(n) = 2^n * h_{0 -> *}(Q_n), where
//   h_{0 -> *}(Q_n) counts directed Hamiltonian paths starting at 0 = (0,...,0) and ending at any
//   vertex z != 0. Bipartition parity forces wt(z) to be odd. Fixing 0 preserves the full
//   coordinate-permutation group S_n (|S_n| = n!). Slicing Q_n at the middle Hamming layer
//   V_{w_cut} (w_cut = ceil(n/2)) partitions odd endpoints z across the three boundary tables T_0
//   (pure partial cycles starting at 0), T_1 (partial paths starting at 0 with free terminal -3),
//   and T_{V_1,end} (partial paths with interior endpoint z_* in V_1, mapped to V_{n-1} by bit
//   complementation).
//
//   On Q_6, Haanpää and Östergård (Math. Comp. 83 (2014), Table 1, p. 985) showed that T_0 alone
//   expands from 3,446 canonical states on Level 2 to 424,087,628 canonical states on Level 3,
//   requiring ~10 core-years on an 80-core cluster to glue a(6). Our exact Level-2 census below
//   quantifies the further state-space multiplication induced by the free path endpoint (-3) in
//   T_1 and T_{V_1,end} on Q_6 and Q_7.
//
// Built-in correctness checks:
//   1. Exact Held-Karp verification of per-layer h_{0 -> V_w}(Q_n) for n = 2, 3, 4.
//   2. Reproduces a(2)=1, a(3)=6, a(4)=1344, a(5)=906545760 (OEIS A066037).
//   3. Reproduces A091299(2..5) = 8, 144, 91392, 187499658240, A284673(2..5), and A006070(2..5).
//   4. Verifies exact divisibility: |V_w| | h_{0->V_w}(Q_n), n! | scaled_glue on every gluing
//      contraction, and n(n-1) | h_{0->*}(Q_n).
//   5. Verifies Haanpää-Östergård's exact 3,446 canonical Level-2 T_0 states on Q_6 (p. 985) and
//      exact 83,267 canonical Level-2 T_0 states on Q_7 (matching level_census.cpp).
//   6. Uses exact 256-bit unsigned integer accumulation (u256) so overflow is impossible.

#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <array>
#include <map>
#include <unordered_map>
#include <pthread.h>
#include <unistd.h>
#include <chrono>
#include <atomic>

typedef unsigned __int128 u128;
using namespace std;

struct u256 {
    u128 lo, hi;
    u256(u128 l = 0, u128 h = 0) : lo(l), hi(h) {}
    bool operator==(const u256 &o) const { return lo == o.lo && hi == o.hi; }
    bool operator!=(const u256 &o) const { return lo != o.lo || hi != o.hi; }
    void add256(const u256 &o) {
        u128 nlo = lo + o.lo;
        u128 carry = (nlo < lo) ? 1 : 0;
        lo = nlo;
        hi += o.hi + carry;
    }
    void sub256(const u256 &o) {
        u128 borrow = (lo < o.lo) ? 1 : 0;
        lo -= o.lo;
        hi -= o.hi + borrow;
    }
    static u256 mul128(u128 a, u128 b) {
        uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
        uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
        u128 p00 = (u128)a0 * b0;
        u128 p01 = (u128)a0 * b1;
        u128 p10 = (u128)a1 * b0;
        u128 p11 = (u128)a1 * b1;
        u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
        u128 lo = (p00 & 0xFFFFFFFFFFFFFFFFull) | (mid << 64);
        u128 hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
        return u256(lo, hi);
    }
    u256 mul_u32(uint32_t m) const {
        u256 p0 = mul128(lo, m);
        u256 p1 = mul128(hi, m);
        return u256(p0.lo, p0.hi + p1.lo);
    }
    u256 div_u32(uint32_t d, uint32_t *rem_out = nullptr) const {
        uint64_t limbs[4] = {
            (uint64_t)lo, (uint64_t)(lo >> 64),
            (uint64_t)hi, (uint64_t)(hi >> 64)
        };
        uint64_t q[4] = {0};
        u128 rem = 0;
        for (int i = 3; i >= 0; i--) {
            u128 cur = (rem << 64) | limbs[i];
            q[i] = (uint64_t)(cur / d);
            rem = cur % d;
        }
        if (rem_out) *rem_out = (uint32_t)rem;
        return u256(((u128)q[1] << 64) | q[0], ((u128)q[3] << 64) | q[2]);
    }
    string to_string() const {
        if (hi == 0 && lo == 0) return "0";
        u256 tmp = *this;
        string s;
        while (tmp.hi != 0 || tmp.lo != 0) {
            uint32_t r = 0;
            tmp = tmp.div_u32(10, &r);
            s.push_back((char)('0' + r));
        }
        reverse(s.begin(), s.end());
        return s;
    }
};

static inline uint64_t mix64(uint64_t z) {
    z += 0x9E3779B97F4A7C15ull;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}

static inline uint64_t hash_u128(u128 x) {
    return mix64((uint64_t)x ^ mix64((uint64_t)(x >> 64)));
}

// Independent hash function for intra-shard FlatMap probing (decorrelated from shard-selection bits)
static inline uint64_t hash_u128_inner(u128 x) {
    return mix64(((uint64_t)x + 0x517CC1B727220A95ull) ^ mix64((uint64_t)(x >> 64) + 0x94D049BB133111EBull));
}

// Pack State (len <= 21, role[u] in {-3, -2, -1, 0..20} shifted by +3 -> {0..23}, 5 bits/slot) into u128:
// Bits 0..104: up to 21 slots of 5 bits (slot u at 5*u); bits 115..122: len (bits 123..127 always 0).
static constexpr int LEN_SHIFT = 115;

struct State {
    uint8_t len;
    array<int8_t, 22> role;
    State() : len(0), role{} {}
    explicit State(uint8_t l) : len(l), role{} {}
};

static inline u128 pack_state(const State &s) {
    u128 code = ((u128)s.len) << LEN_SHIFT;
    for (uint8_t u = 0; u < s.len; u++) {
        code |= ((u128)(uint8_t)(s.role[u] + 3)) << (5 * u);
    }
    return code;
}

static inline State unpack_state(u128 code) {
    uint8_t len = (uint8_t)(code >> LEN_SHIFT);
    State s(len);
    for (uint8_t u = 0; u < len; u++) {
        s.role[u] = (int8_t)(((int)((code >> (5 * u)) & 31u)) - 3);
    }
    return s;
}

// Zero-malloc open-addressed flat hash table mapping u128 -> u128 (empty key = ~0)
struct FlatMap {
    static constexpr u128 EMPTY = ~(u128)0;
    vector<u128> keys;
    vector<u128> vals;
    size_t mask = 0;
    size_t used = 0;

    void init_cap(size_t cap_pow2) {
        if (cap_pow2 < 16) cap_pow2 = 16;
        keys.assign(cap_pow2, EMPTY);
        vals.assign(cap_pow2, 0);
        mask = cap_pow2 - 1;
        used = 0;
    }

    void clear_dealloc() {
        vector<u128>().swap(keys);
        vector<u128>().swap(vals);
        mask = 0;
        used = 0;
    }

    void rehash(size_t new_cap) {
        vector<u128> ok = std::move(keys);
        vector<u128> ov = std::move(vals);
        init_cap(new_cap);
        for (size_t i = 0; i < ok.size(); i++) {
            if (ok[i] != EMPTY) add(ok[i], ov[i]);
        }
    }

    inline void add(u128 k, u128 v) {
        if (keys.empty()) init_cap(64);
        else if ((used + 1) * 10 >= keys.size() * 7) rehash(keys.size() * 2);
        size_t idx = (size_t)hash_u128_inner(k) & mask;
        while (true) {
            u128 cur = keys[idx];
            if (cur == k) { vals[idx] += v; return; }
            if (cur == EMPTY) { keys[idx] = k; vals[idx] = v; used++; return; }
            idx = (idx + 1) & mask;
        }
    }
};

using PackedTable = vector<pair<u128, u128>>;

struct CubeLevels {
    int n;
    vector<vector<int>> layer_verts;
    vector<int> idx_in_layer;
    vector<vector<vector<int>>> perms_on_lvl;
    vector<vector<int>> comp_map;
    int nperms;

    void init(int n_) {
        n = n_;
        int N = 1 << n;
        layer_verts.assign(n + 1, {});
        idx_in_layer.assign(N, -1);
        for (int x = 0; x < N; x++) {
            int w = __builtin_popcount(x);
            idx_in_layer[x] = (int)layer_verts[w].size();
            layer_verts[w].push_back(x);
        }
        comp_map.assign(n + 1, {});
        int mask_all = N - 1;
        for (int w = 0; w <= n; w++) {
            int sz = (int)layer_verts[w].size();
            comp_map[w].resize(sz);
            for (int u = 0; u < sz; u++) {
                comp_map[w][u] = idx_in_layer[layer_verts[w][u] ^ mask_all];
            }
        }
        vector<array<int, 8>> plist;
        array<int, 8> p{};
        for (int i = 0; i < n; i++) p[i] = i;
        do { plist.push_back(p); } while (next_permutation(p.begin(), p.begin() + n));
        nperms = (int)plist.size();

        perms_on_lvl.assign(n + 1, vector<vector<int>>(nperms));
        for (int pid = 0; pid < nperms; pid++) {
            for (int w = 0; w <= n; w++) {
                int sz = (int)layer_verts[w].size();
                vector<int> mp(sz);
                for (int u = 0; u < sz; u++) {
                    int x = layer_verts[w][u], y = 0;
                    for (int j = 0; j < n; j++) if ((x >> j) & 1) y |= (1 << plist[pid][j]);
                    mp[u] = idx_in_layer[y];
                }
                perms_on_lvl[w][pid] = std::move(mp);
            }
        }
    }

    inline u128 apply_perm_packed(int w, int pid, u128 code) const {
        const auto &mp = perms_on_lvl[w][pid];
        uint8_t len = (uint8_t)(code >> LEN_SHIFT);
        u128 out = ((u128)len) << LEN_SHIFT;
        for (uint8_t u = 0; u < len; u++) {
            int r = ((int)((code >> (5 * u)) & 31u)) - 3;
            int nr = (r >= 0) ? mp[r] : r;
            out |= ((u128)(uint8_t)(nr + 3)) << (5 * mp[u]);
        }
        return out;
    }

    inline u128 apply_complement_packed(int w_src, u128 code) const {
        const auto &cm = comp_map[w_src];
        uint8_t len = (uint8_t)(code >> LEN_SHIFT);
        u128 out = ((u128)len) << LEN_SHIFT;
        for (uint8_t u = 0; u < len; u++) {
            int r = ((int)((code >> (5 * u)) & 31u)) - 3;
            int nr = (r >= 0) ? cm[r] : r;
            out |= ((u128)(uint8_t)(nr + 3)) << (5 * cm[u]);
        }
        return out;
    }

    inline u128 apply_coord_perm_packed(int w, const int *p, const State &s) const {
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
        u128 out = ((u128)sz) << LEN_SHIFT;
        for (int u = 0; u < sz; u++) {
            int r = s.role[u];
            int nr = (r >= 0) ? mp[r] : r;
            out |= ((u128)(uint8_t)(nr + 3)) << (5 * mp[u]);
        }
        return out;
    }

    u128 canonicalize_packed(int w, u128 raw_code) const {
        State s = unpack_state(raw_code);
        const auto &lv = layer_verts[w];
        int sz = s.len;
        uint64_t sig1[8] = {0};
        for (int j = 0; j < n; j++) {
            uint64_t cm1 = 0, cm2 = 0, cm3 = 0, cend = 0, hist = 0;
            for (int u = 0; u < sz; u++) {
                int x = lv[u];
                if (!((x >> j) & 1)) continue;
                int8_t r = s.role[u];
                if (r == -1) cm1++;
                else if (r == -2) cm2++;
                else if (r == -3) cm3++;
                else {
                    cend++;
                    int y = lv[r];
                    int same = (y >> j) & 1;
                    int hd = __builtin_popcount(x ^ y);
                    hist += mix64((uint64_t)(hd * 4 + same + 1));
                }
            }
            sig1[j] = mix64((cm1 << 48) ^ (cm2 << 32) ^ (cm3 << 24) ^ (cend << 8)) ^ hist;
        }

        uint64_t sig2[8] = {0};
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
                    uint64_t tag = (r == -1) ? 11 : ((r == -2) ? 23 : 37);
                    items[ni++] = mix64(tag) ^ mix64(xs) ^ xx;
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

        int ord[8];
        for (int j = 0; j < n; j++) ord[j] = j;
        sort(ord, ord + n, [&](int a, int b) {
            if (sig2[a] != sig2[b]) return sig2[a] < sig2[b];
            return a < b;
        });

        int blkL[8], blkR[8], nb = 0;
        for (int i = 0; i < n; ) {
            int j = i + 1;
            while (j < n && sig2[ord[j]] == sig2[ord[i]]) j++;
            blkL[nb] = i; blkR[nb] = j; nb++; i = j;
        }

        bool first = true;
        u128 best = 0;
        auto rec_blocks = [&](auto &self, int bi) -> void {
            if (bi == nb) {
                int p[8];
                for (int k = 0; k < n; k++) p[ord[k]] = k;
                u128 img = apply_coord_perm_packed(w, p, s);
                if (first || img < best) { best = img; first = false; }
                return;
            }
            int L = blkL[bi], R = blkR[bi];
            sort(ord + L, ord + R);
            do { self(self, bi + 1); } while (next_permutation(ord + L, ord + R));
        };
        rec_blocks(rec_blocks, 0);
        return best;
    }
};

static void extend_state_to_shards(
    const CubeLevels &C, int w, u128 st_code, u128 mult,
    int shard_id, int num_shards, vector<FlatMap> &out_shards
) {
    State st = unpack_state(st_code);
    int sz_u = (int)C.layer_verts[w].size();
    int sz_v = (int)C.layer_verts[w + 1].size();
    int TERM = sz_u + sz_v;
    int nshards = (int)out_shards.size();

    int active_u[24], need_u[24], K = 0;
    for (int u = 0; u < sz_u; u++) {
        int8_t r = st.role[u];
        if (r >= 0 || r == -3) { active_u[K] = u; need_u[K] = 1; K++; }
        else if (r == -2) { active_u[K] = u; need_u[K] = 2; K++; }
    }

    int nbrs[24][8], ndeg[24];
    for (int i = 0; i < K; i++) {
        int x = C.layer_verts[w][active_u[i]];
        int d = 0;
        for (int j = 0; j < C.n; j++) {
            if (!((x >> j) & 1)) nbrs[i][d++] = C.idx_in_layer[x | (1 << j)];
        }
        ndeg[i] = d;
    }

    int partner[48];
    int deg_v[24] = {0};
    for (int i = 0; i <= TERM; i++) partner[i] = -1;
    partner[TERM] = -2;
    for (int u = 0; u < sz_u; u++) {
        int8_t r = st.role[u];
        if (r == -1) partner[u] = -2;
        else if (r == -2) partner[u] = -1;
        else if (r == -3) { partner[u] = TERM; partner[TERM] = u; }
        else partner[u] = r;
    }

    auto add_edge = [&](int a, int b, int &spa, int &spb, int &eA, int &eB, int &seA, int &seB) -> bool {
        int pa = partner[a], pb = partner[b];
        if (pa == -2 || pb == -2) return false;
        eA = (pa == -1) ? a : pa;
        eB = (pb == -1) ? b : pb;
        if (eA == b && eB == a) return false;
        spa = pa; spb = pb;
        seA = partner[eA]; seB = partner[eB];
        if (pa != -1) partner[a] = -2;
        if (pb != -1) partner[b] = -2;
        partner[eA] = eB;
        partner[eB] = eA;
        return true;
    };

    int split_depth = (K >= 2) ? 2 : (K >= 1 ? 1 : 0);
    int top_counter = 0;

    auto dfs = [&](auto &self, int idx) -> void {
        if (idx == split_depth && num_shards > 1) {
            int my_id = top_counter++;
            if ((my_id % num_shards) != shard_id) return;
        }
        if (idx == K) {
            u128 ns = ((u128)sz_v) << LEN_SHIFT;
            for (int v = 0; v < sz_v; v++) {
                int pv = partner[sz_u + v];
                int r = (pv == -2) ? -1 : ((pv == -1) ? -2 : ((pv == TERM) ? -3 : (pv - sz_u)));
                ns |= ((u128)(uint8_t)(r + 3)) << (5 * v);
            }
            size_t b = (size_t)hash_u128(ns) & (size_t)(nshards - 1);
            out_shards[b].add(ns, mult);
            return;
        }
        int u = active_u[idx];
        int req = need_u[idx];
        const int *nb = nbrs[idx];
        int d = ndeg[idx];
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

static constexpr int NSHARDS = 512;

static PackedTable extend_layer_parallel(const CubeLevels &C, int w, const PackedTable &cur, int nthreads) {
    const size_t BATCH_SIZE = 400;
    size_t nbatches = (cur.size() + BATCH_SIZE - 1) / BATCH_SIZE;
    if (nbatches == 0) nbatches = 1;

    vector<FlatMap> canon_shards(NSHARDS);

    for (size_t bat = 0; bat < nbatches; bat++) {
        size_t iL = bat * BATCH_SIZE;
        size_t iR = min(cur.size(), iL + BATCH_SIZE);
        size_t bsz = iR - iL;
        int nt = (bsz >= 8 || C.n >= 5) ? nthreads : 1;
        atomic<size_t> next_i{0};

        struct GenArg {
            const CubeLevels *C;
            int w;
            const pair<u128, u128> *slice;
            size_t bsz;
            int tid, nt;
            atomic<size_t> *next_i;
            vector<FlatMap> raw_shards;
        };
        auto gen_fn = +[](void *argp) -> void * {
            GenArg *a = (GenArg *)argp;
            a->raw_shards.resize(NSHARDS);
            if (a->bsz >= 32) {
                while (true) {
                    size_t i = a->next_i->fetch_add(1, memory_order_relaxed);
                    if (i >= a->bsz) break;
                    extend_state_to_shards(*(a->C), a->w, a->slice[i].first, a->slice[i].second, 0, 1, a->raw_shards);
                }
            } else {
                for (size_t i = 0; i < a->bsz; i++) {
                    extend_state_to_shards(*(a->C), a->w, a->slice[i].first, a->slice[i].second, a->tid, a->nt, a->raw_shards);
                }
            }
            return nullptr;
        };

        vector<GenArg> gargs(nt);
        vector<pthread_t> tids(nt);
        for (int t = 0; t < nt; t++) {
            gargs[t] = {&C, w, cur.data() + iL, bsz, t, nt, &next_i, {}};
            pthread_create(&tids[t], nullptr, gen_fn, &gargs[t]);
        }
        for (int t = 0; t < nt; t++) pthread_join(tids[t], nullptr);

        atomic<int> next_b{0};
        struct CanArg {
            const CubeLevels *C;
            int w_next, tid, nt;
            atomic<int> *next_b;
            vector<GenArg> *gargs;
            vector<FlatMap> local_canon;
        };
        auto can_fn = +[](void *argp) -> void * {
            CanArg *a = (CanArg *)argp;
            a->local_canon.resize(NSHARDS);
            while (true) {
                int b = a->next_b->fetch_add(1, memory_order_relaxed);
                if (b >= NSHARDS) break;
                FlatMap merged;
                for (auto &ga : *(a->gargs)) {
                    const FlatMap &src = ga.raw_shards[b];
                    for (size_t k = 0; k < src.keys.size(); k++) {
                        if (src.keys[k] != FlatMap::EMPTY) merged.add(src.keys[k], src.vals[k]);
                    }
                    ga.raw_shards[b].clear_dealloc();
                }
                for (size_t k = 0; k < merged.keys.size(); k++) {
                    if (merged.keys[k] != FlatMap::EMPTY) {
                        u128 cs = a->C->canonicalize_packed(a->w_next, merged.keys[k]);
                        size_t cb = (size_t)hash_u128(cs) & (NSHARDS - 1);
                        a->local_canon[cb].add(cs, merged.vals[k]);
                    }
                }
            }
            return nullptr;
        };

        vector<CanArg> cargs(nt);
        for (int t = 0; t < nt; t++) {
            cargs[t] = {&C, w + 1, t, nt, &next_b, &gargs, {}};
            pthread_create(&tids[t], nullptr, can_fn, &cargs[t]);
        }
        for (int t = 0; t < nt; t++) pthread_join(tids[t], nullptr);

        struct MergeArg {
            int tid, nt;
            vector<CanArg> *cargs;
            vector<FlatMap> *canon_shards;
        };
        auto merge_fn = +[](void *argp) -> void * {
            MergeArg *m = (MergeArg *)argp;
            for (int cb = m->tid; cb < NSHARDS; cb += m->nt) {
                FlatMap &dst = (*m->canon_shards)[cb];
                for (auto &ca : *(m->cargs)) {
                    FlatMap &src = ca.local_canon[cb];
                    for (size_t k = 0; k < src.keys.size(); k++) {
                        if (src.keys[k] != FlatMap::EMPTY) dst.add(src.keys[k], src.vals[k]);
                    }
                    src.clear_dealloc();
                }
            }
            return nullptr;
        };
        vector<MergeArg> margs(nt);
        for (int t = 0; t < nt; t++) {
            margs[t] = {t, nt, &cargs, &canon_shards};
            pthread_create(&tids[t], nullptr, merge_fn, &margs[t]);
        }
        for (int t = 0; t < nt; t++) pthread_join(tids[t], nullptr);
    }

    size_t total_sz = 0;
    for (int cb = 0; cb < NSHARDS; cb++) total_sz += canon_shards[cb].used;
    PackedTable out;
    out.reserve(total_sz);
    for (int cb = 0; cb < NSHARDS; cb++) {
        for (size_t k = 0; k < canon_shards[cb].keys.size(); k++) {
            if (canon_shards[cb].keys[k] != FlatMap::EMPTY) {
                out.push_back({canon_shards[cb].keys[k], canon_shards[cb].vals[k]});
            }
        }
        canon_shards[cb].clear_dealloc();
    }
    sort(out.begin(), out.end(), [](const auto &a, const auto &b) { return a.first < b.first; });
    return out;
}

static inline uint64_t deg_profile_packed(u128 code, bool invert_02) {
    uint8_t len = (uint8_t)(code >> LEN_SHIFT);
    uint64_t prof = 0;
    for (uint8_t u = 0; u < len; u++) {
        int r = ((int)((code >> (5 * u)) & 31u)) - 3;
        uint64_t d = (r == -2) ? (invert_02 ? 2ull : 0ull)
                   : (r == -1) ? (invert_02 ? 0ull : 2ull)
                               : 1ull;
        prof |= (d << (2 * u));
    }
    return prof;
}

static inline uint64_t apply_perm_deg(const vector<int> &mp, int sz, uint64_t code) {
    uint64_t out = 0;
    for (int u = 0; u < sz; u++) {
        uint64_t d = (code >> (2 * u)) & 3ull;
        out |= (d << (2 * mp[u]));
    }
    return out;
}

static PackedTable parallel_map_canon(
    const CubeLevels &C, int w_dst, const PackedTable &src, int nthreads, int mode
) {
    int nt = (src.size() >= 64) ? nthreads : 1;
    struct WorkerArg {
        const CubeLevels *C;
        int w_dst, mode, tid, nt;
        const PackedTable *src;
        vector<FlatMap> shards;
    };
    auto fn = +[](void *argp) -> void * {
        WorkerArg *a = (WorkerArg *)argp;
        a->shards.resize(NSHARDS);
        int w_src = a->C->n - a->w_dst;
        for (size_t i = a->tid; i < a->src->size(); i += a->nt) {
            u128 code = (*a->src)[i].first;
            u128 mult = (*a->src)[i].second;
            if (a->mode == 0) {
                u128 comp = a->C->apply_complement_packed(w_src, code);
                u128 cs = a->C->canonicalize_packed(a->w_dst, comp);
                a->shards[(size_t)hash_u128(cs) & (NSHARDS - 1)].add(cs, mult);
            } else if (a->mode == 1) {
                State s = unpack_state(code);
                int sz = s.len, t_pos = -1, k_paired = 0;
                for (int u = 0; u < sz; u++) {
                    if (s.role[u] == -3) t_pos = u;
                    else if (s.role[u] >= 0) k_paired++;
                }
                for (int z = 0; z < sz; z++) {
                    if (s.role[z] >= 0) {
                        int p = s.role[z];
                        State ns = s;
                        ns.role[z] = -1;
                        ns.role[p] = (int8_t)t_pos;
                        ns.role[t_pos] = (int8_t)p;
                        u128 cs = a->C->canonicalize_packed(a->w_dst, pack_state(ns));
                        a->shards[(size_t)hash_u128(cs) & (NSHARDS - 1)].add(cs, mult);
                    } else if (s.role[z] == -3 && k_paired == 0) {
                        State ns = s;
                        ns.role[z] = -1;
                        u128 cs = a->C->canonicalize_packed(a->w_dst, pack_state(ns));
                        a->shards[(size_t)hash_u128(cs) & (NSHARDS - 1)].add(cs, mult);
                    }
                }
            } else {
                State s = unpack_state(code);
                int sz = s.len;
                for (int z = 0; z < sz; z++) {
                    if (s.role[z] >= 0) {
                        int q = s.role[z];
                        State ns = s;
                        ns.role[z] = -1;
                        ns.role[q] = -3;
                        u128 cs = a->C->canonicalize_packed(a->w_dst, pack_state(ns));
                        a->shards[(size_t)hash_u128(cs) & (NSHARDS - 1)].add(cs, mult);
                    }
                }
            }
        }
        return nullptr;
    };

    vector<WorkerArg> wargs(nt);
    vector<pthread_t> tids(nt);
    for (int t = 0; t < nt; t++) {
        wargs[t] = {&C, w_dst, mode, t, nt, &src, {}};
        pthread_create(&tids[t], nullptr, fn, &wargs[t]);
    }
    for (int t = 0; t < nt; t++) pthread_join(tids[t], nullptr);

    vector<FlatMap> merged(NSHARDS);
    struct MergeArg { int tid, nt; vector<WorkerArg> *wargs; vector<FlatMap> *merged; };
    auto mfn = +[](void *argp) -> void * {
        MergeArg *m = (MergeArg *)argp;
        for (int b = m->tid; b < NSHARDS; b += m->nt) {
            for (auto &w : *(m->wargs)) {
                for (size_t k = 0; k < w.shards[b].keys.size(); k++) {
                    if (w.shards[b].keys[k] != FlatMap::EMPTY) {
                        (*m->merged)[b].add(w.shards[b].keys[k], w.shards[b].vals[k]);
                    }
                }
                w.shards[b].clear_dealloc();
            }
        }
        return nullptr;
    };
    vector<MergeArg> margs(nt);
    for (int t = 0; t < nt; t++) {
        margs[t] = {t, nt, &wargs, &merged};
        pthread_create(&tids[t], nullptr, mfn, &margs[t]);
    }
    for (int t = 0; t < nt; t++) pthread_join(tids[t], nullptr);

    size_t tot = 0;
    for (int b = 0; b < NSHARDS; b++) tot += merged[b].used;
    PackedTable out;
    out.reserve(tot);
    for (int b = 0; b < NSHARDS; b++) {
        for (size_t k = 0; k < merged[b].keys.size(); k++) {
            if (merged[b].keys[k] != FlatMap::EMPTY) out.push_back({merged[b].keys[k], merged[b].vals[k]});
        }
        merged[b].clear_dealloc();
    }
    sort(out.begin(), out.end(), [](const auto &a, const auto &b) { return a.first < b.first; });
    return out;
}

static u256 glue_tables_parallel(const CubeLevels &C, int w_cut, const PackedTable &A, const PackedTable &B, int nthreads) {
    if (A.empty() || B.empty()) return u256(0, 0);
    int sz = (int)C.layer_verts[w_cut].size();
    int nt = (A.size() + B.size() >= 64) ? nthreads : 1;

    struct Item { uint64_t ds; u128 aligned; u128 mult; };

    auto build_items = [&](const PackedTable &T, bool invert_02) -> vector<Item> {
        vector<Item> items(T.size());
        struct PArg {
            const CubeLevels *C; int w_cut, sz, tid, nt; bool inv;
            const PackedTable *T; Item *items;
        };
        auto pfn = +[](void *argp) -> void * {
            PArg *p = (PArg *)argp;
            unordered_map<uint64_t, pair<uint64_t, int>> local_cache;
            local_cache.reserve(4096);
            for (size_t i = p->tid; i < p->T->size(); i += p->nt) {
                u128 code = (*p->T)[i].first;
                uint64_t rc = deg_profile_packed(code, p->inv);
                uint64_t best = ~0ull;
                int best_pid = 0;
                auto it = local_cache.find(rc);
                if (it != local_cache.end()) {
                    best = it->second.first; best_pid = it->second.second;
                } else {
                    for (int pid = 0; pid < p->C->nperms; pid++) {
                        uint64_t img = apply_perm_deg(p->C->perms_on_lvl[p->w_cut][pid], p->sz, rc);
                        if (img < best) { best = img; best_pid = pid; }
                    }
                    local_cache[rc] = {best, best_pid};
                }
                u128 al = p->C->apply_perm_packed(p->w_cut, best_pid, code);
                p->items[i] = {best, al, (*p->T)[i].second};
            }
            return nullptr;
        };
        vector<PArg> pargs(nt);
        vector<pthread_t> tids(nt);
        for (int t = 0; t < nt; t++) {
            pargs[t] = {&C, w_cut, sz, t, nt, invert_02, &T, items.data()};
            pthread_create(&tids[t], nullptr, pfn, &pargs[t]);
        }
        for (int t = 0; t < nt; t++) pthread_join(tids[t], nullptr);
        sort(items.begin(), items.end(), [](const Item &x, const Item &y) { return x.ds < y.ds; });
        return items;
    };

    vector<Item> A_items = build_items(A, false);
    vector<Item> B_items = build_items(B, true);

    struct BucketRange { size_t aL, aR, bL, bR; uint64_t ds; };
    vector<BucketRange> ranges;
    size_t ia = 0, ib = 0;
    while (ia < A_items.size() && ib < B_items.size()) {
        if (A_items[ia].ds < B_items[ib].ds) {
            uint64_t d = A_items[ia].ds;
            while (ia < A_items.size() && A_items[ia].ds == d) ia++;
        } else if (B_items[ib].ds < A_items[ia].ds) {
            uint64_t d = B_items[ib].ds;
            while (ib < B_items.size() && B_items[ib].ds == d) ib++;
        } else {
            uint64_t d = A_items[ia].ds;
            size_t a0 = ia, b0 = ib;
            while (ia < A_items.size() && A_items[ia].ds == d) ia++;
            while (ib < B_items.size() && B_items[ib].ds == d) ib++;
            ranges.push_back({a0, ia, b0, ib, d});
        }
    }

    sort(ranges.begin(), ranges.end(), [](const BucketRange &x, const BucketRange &y) {
        return (x.aR - x.aL) * (x.bR - x.bL) > (y.aR - y.aL) * (y.bR - y.bL);
    });

    size_t next_idx = 0;
    pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;

    struct GlueWorkerArg {
        const CubeLevels *C;
        int w_cut, sz;
        const vector<Item> *A_items;
        const vector<Item> *B_items;
        const vector<BucketRange> *ranges;
        size_t *next_idx;
        pthread_mutex_t *mtx;
        u256 sum_scaled;
    };

    auto glue_worker = +[](void *argp) -> void * {
        GlueWorkerArg *g = (GlueWorkerArg *)argp;
        int sz = g->sz;
        FlatMap R_dedup;
        while (true) {
            pthread_mutex_lock(g->mtx);
            size_t r_id = (*g->next_idx)++;
            pthread_mutex_unlock(g->mtx);
            if (r_id >= g->ranges->size()) break;

            const BucketRange &br = (*g->ranges)[r_id];
            uint64_t ds = br.ds;

            int stab[720], nstab = 0;
            for (int pid = 0; pid < g->C->nperms; pid++) {
                if (apply_perm_deg(g->C->perms_on_lvl[g->w_cut][pid], sz, ds) == ds) stab[nstab++] = pid;
            }

            int m1_verts[24], k1 = 0;
            for (int u = 0; u < sz; u++) {
                if (((ds >> (2 * u)) & 3ull) == 1ull) m1_verts[k1++] = u;
            }

            size_t est = (br.bR - br.bL) * 4 + 16;
            size_t cap = 16;
            while (cap < est) cap <<= 1;
            R_dedup.init_cap(cap);
            for (size_t bi = br.bL; bi < br.bR; bi++) {
                u128 bcode = (*g->B_items)[bi].aligned;
                u128 bmult = (*g->B_items)[bi].mult;
                for (int s_i = 0; s_i < nstab; s_i++) {
                    u128 simg = g->C->apply_perm_packed(g->w_cut, stab[s_i], bcode);
                    R_dedup.add(simg, bmult);
                }
            }

            int u_to_loc[24];
            for (int u = 0; u < sz; u++) u_to_loc[u] = -1;
            for (int i = 0; i < k1; i++) u_to_loc[m1_verts[i]] = i;

            struct RDecoded { uint8_t pR[24]; u128 mult; };
            vector<RDecoded> R_list;
            R_list.reserve(R_dedup.used);
            bool is_odd_bucket = (k1 % 2 == 1);
            int total_pts = is_odd_bucket ? (k1 + 1) : k1;

            for (size_t slot = 0; slot < R_dedup.keys.size(); slot++) {
                if (R_dedup.keys[slot] == FlatMap::EMPTY) continue;
                u128 rcode = R_dedup.keys[slot];
                RDecoded rd{};
                rd.mult = R_dedup.vals[slot];
                for (int i = 0; i < k1; i++) {
                    int u = m1_verts[i];
                    int r = ((int)((rcode >> (5 * u)) & 31u)) - 3;
                    if (r == -3) { rd.pR[i] = (uint8_t)k1; rd.pR[k1] = (uint8_t)i; }
                    else rd.pR[i] = (uint8_t)u_to_loc[r];
                }
                R_list.push_back(rd);
            }

            for (size_t ai = br.aL; ai < br.aR; ai++) {
                u128 acode = (*g->A_items)[ai].aligned;
                u128 amult = (*g->A_items)[ai].mult;
                if (total_pts == 0) {
                    for (const auto &rd : R_list) g->sum_scaled.add256(u256::mul128(amult, rd.mult));
                    continue;
                }
                uint8_t pL[24];
                for (int i = 0; i < k1; i++) {
                    int u = m1_verts[i];
                    int r = ((int)((acode >> (5 * u)) & 31u)) - 3;
                    if (r == -3) { pL[i] = (uint8_t)k1; pL[k1] = (uint8_t)i; }
                    else pL[i] = (uint8_t)u_to_loc[r];
                }
                int start_pt = is_odd_bucket ? k1 : 0;
                u128 acc_r = 0;
                u256 acc_big(0, 0);
                for (const auto &rd : R_list) {
                    int cur = start_pt, vis = 0;
                    do {
                        cur = pL[cur]; vis++;
                        cur = rd.pR[cur]; vis++;
                    } while (cur != start_pt && vis <= total_pts);
                    if (cur == start_pt && vis == total_pts) {
                        u128 nxt = acc_r + rd.mult;
                        if (nxt < acc_r) { acc_big.add256(u256::mul128(amult, acc_r)); acc_r = rd.mult; }
                        else acc_r = nxt;
                    }
                }
                if (acc_r > 0) acc_big.add256(u256::mul128(amult, acc_r));
                g->sum_scaled.add256(acc_big);
            }
        }
        return nullptr;
    };

    vector<GlueWorkerArg> gargs(nt);
    vector<pthread_t> tids(nt);
    for (int t = 0; t < nt; t++) {
        gargs[t] = {&C, w_cut, sz, &A_items, &B_items, &ranges, &next_idx, &mtx, u256(0, 0)};
        pthread_create(&tids[t], nullptr, glue_worker, &gargs[t]);
    }
    u256 total_scaled(0, 0);
    for (int t = 0; t < nt; t++) {
        pthread_join(tids[t], nullptr);
        total_scaled.add256(gargs[t].sum_scaled);
    }
    uint32_t rem = 0;
    u256 exact = total_scaled.div_u32((uint32_t)C.nperms, &rem);
    if (rem != 0) {
        fprintf(stderr, "FATAL: total_scaled not divisible by n! (%d), rem=%u!\n", C.nperms, rem);
        exit(1);
    }
    return exact;
}

static u256 sum_multiplicity(const PackedTable &T) {
    u256 s(0, 0);
    for (const auto &kv : T) s.add256(u256(kv.second, 0));
    return s;
}

// Independent Held-Karp exact path counter on Q_n (for n <= 4) to cross-check every h_{0 -> V_w}(Q_n)!
static void held_karp_check(int n, map<int, uint64_t> &hk_by_w) {
    int N = 1 << n;
    vector<vector<uint64_t>> f((size_t)1 << N, vector<uint64_t>(N, 0));
    f[1][0] = 1;
    for (int mask = 1; mask < (1 << N); mask++) {
        if (!(mask & 1)) continue;
        for (int u = 0; u < N; u++) {
            uint64_t ways = f[mask][u];
            if (!ways) continue;
            for (int j = 0; j < n; j++) {
                int v = u ^ (1 << j);
                if (!(mask & (1 << v))) f[mask | (1 << v)][v] += ways;
            }
        }
    }
    int full = (1 << N) - 1;
    for (int z = 1; z < N; z++) {
        hk_by_w[__builtin_popcount(z)] += f[full][z];
    }
}

static void solve_cube_exact(int n, int nthreads) {
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    CubeLevels C;
    C.init(n);
    int w_cut = (n + 1) / 2;
    int r_steps = n - w_cut;

    printf("============================================================\n");
    printf("Q_%d (N = %d, |S_%d| = %d, cut layer V_%d of size %zu)\n",
           n, 1 << n, n, C.nperms, w_cut, C.layer_verts[w_cut].size());
    fflush(stdout);

    map<int, uint64_t> hk_by_w;
    if (n <= 4) held_karp_check(n, hk_by_w);

    PackedTable T0_cur;
    {
        State s0(1); s0.role[0] = -2;
        T0_cur.push_back({pack_state(s0), 1});
    }
    PackedTable T0_at_cut, T0_at_r;
    for (int w = 0; w < max(w_cut, r_steps); w++) {
        T0_cur = extend_layer_parallel(C, w, T0_cur, nthreads);
        printf("  [%.2fs] T0 Level %d: %zu canonical states (mult = %s)\n",
               elapsed(), w + 1, T0_cur.size(), sum_multiplicity(T0_cur).to_string().c_str());
        fflush(stdout);
        if (w + 1 == w_cut) T0_at_cut = T0_cur;
        if (w + 1 == r_steps) T0_at_r = T0_cur;
    }
    PackedTable().swap(T0_cur);

    PackedTable T0_R = parallel_map_canon(C, w_cut, T0_at_r, nthreads, 0);
    PackedTable().swap(T0_at_r);

    u256 a_n = glue_tables_parallel(C, w_cut, T0_at_cut, T0_R, nthreads);
    PackedTable().swap(T0_at_cut);
    printf("  [%.2fs] [Check] Glued cycles a(%d) = %s\n", elapsed(), n, a_n.to_string().c_str());
    fflush(stdout);

    const char *expected_a[6] = { "", "", "1", "6", "1344", "906545760" };
    if (a_n.to_string() != expected_a[n]) {
        fprintf(stderr, "FATAL: a(%d) mismatch: got %s, expected %s!\n",
                n, a_n.to_string().c_str(), expected_a[n]);
        exit(1);
    }

    PackedTable T1_cur;
    {
        State s1((uint8_t)n);
        for (int u = 0; u < n; u++) s1.role[u] = -2;
        s1.role[0] = -3;
        T1_cur.push_back({C.canonicalize_packed(1, pack_state(s1)), (u128)n});
    }
    for (int w = 1; w < w_cut; w++) {
        T1_cur = extend_layer_parallel(C, w, T1_cur, nthreads);
        printf("  [%.2fs] T1 Level %d: %zu canonical states (mult = %s)\n",
               elapsed(), w + 1, T1_cur.size(), sum_multiplicity(T1_cur).to_string().c_str());
        fflush(stdout);
    }
    PackedTable T1_at_cut = std::move(T1_cur);

    u256 h_total(0, 0);

    if (w_cut > 1) {
        u256 h_V1 = a_n.mul_u32(2);
        printf("  [%.2fs] h_{0 -> V_1}(Q_%d) = %s (= 2 * a(%d))\n",
               elapsed(), n, h_V1.to_string().c_str(), n);
        if (n <= 4 && h_V1.to_string() != std::to_string(hk_by_w[1])) {
            fprintf(stderr, "FATAL: HK mismatch at V_1 on Q_%d!\n", n); exit(1);
        }
        h_total.add256(h_V1);
    }

    if (w_cut % 2 == 1) {
        PackedTable T1_w1 = parallel_map_canon(C, w_cut, T1_at_cut, nthreads, 1);
        printf("  [%.2fs] Cut z in V_%d (Way 1 table: %zu states)...\n", elapsed(), w_cut, T1_w1.size());
        fflush(stdout);
        u256 c_way1 = glue_tables_parallel(C, w_cut, T1_w1, T0_R, nthreads);
        PackedTable().swap(T1_w1);

        PackedTable T0R_w2 = parallel_map_canon(C, w_cut, T0_R, nthreads, 2);
        PackedTable().swap(T0_R);
        printf("  [%.2fs] Cut z in V_%d (Way 2 table: %zu states)...\n", elapsed(), w_cut, T0R_w2.size());
        fflush(stdout);
        u256 c_way2 = glue_tables_parallel(C, w_cut, T1_at_cut, T0R_w2, nthreads);
        PackedTable().swap(T0R_w2);

        u256 h_Vcut = c_way1;
        h_Vcut.add256(c_way2);
        uint32_t rem_binom = 0;
        uint32_t binom_w = (uint32_t)C.layer_verts[w_cut].size();
        h_Vcut.div_u32(binom_w, &rem_binom);
        printf("  [%.2fs] h_{0 -> V_%d}(Q_%d) = %s (way1=%s, way2=%s, mod %u = %u)\n",
               elapsed(), w_cut, n, h_Vcut.to_string().c_str(),
               c_way1.to_string().c_str(), c_way2.to_string().c_str(), binom_w, rem_binom);
        fflush(stdout);
        if (rem_binom != 0) {
            fprintf(stderr, "FATAL: h_{0->V_%d} not divisible by |V_%d|=%u!\n", w_cut, w_cut, binom_w);
            exit(1);
        }
        if (n <= 4 && h_Vcut.to_string() != std::to_string(hk_by_w[w_cut])) {
            fprintf(stderr, "FATAL: HK mismatch at V_%d on Q_%d!\n", w_cut, n); exit(1);
        }
        h_total.add256(h_Vcut);
    } else {
        PackedTable().swap(T0_R);
    }

    if ((n % 2 == 0) && (n - 1 > w_cut)) {
        PackedTable TV1_cur;
        {
            FlatMap init_m;
            State s_c1((uint8_t)n);
            for (int u = 0; u < n; u++) s_c1.role[u] = -2;
            s_c1.role[0] = -1; s_c1.role[1] = -3;
            init_m.add(C.canonicalize_packed(1, pack_state(s_c1)), (u128)(n * (n - 1)));

            State s_c2((uint8_t)n);
            for (int u = 0; u < n; u++) s_c2.role[u] = -2;
            s_c2.role[0] = 1; s_c2.role[1] = 0; s_c2.role[2] = -3;
            init_m.add(C.canonicalize_packed(1, pack_state(s_c2)), (u128)((n - 2) * (n * (n - 1) / 2)));

            for (size_t k = 0; k < init_m.keys.size(); k++) {
                if (init_m.keys[k] != FlatMap::EMPTY) TV1_cur.push_back({init_m.keys[k], init_m.vals[k]});
            }
            sort(TV1_cur.begin(), TV1_cur.end());
        }
        for (int w = 1; w < r_steps; w++) {
            TV1_cur = extend_layer_parallel(C, w, TV1_cur, nthreads);
            printf("  [%.2fs] T_V1_end Level %d: %zu canonical states\n", elapsed(), w + 1, TV1_cur.size());
            fflush(stdout);
        }
        PackedTable TV1_R = parallel_map_canon(C, w_cut, TV1_cur, nthreads, 0);
        PackedTable().swap(TV1_cur);

        u256 h_Vn1 = glue_tables_parallel(C, w_cut, T1_at_cut, TV1_R, nthreads);
        PackedTable().swap(TV1_R);
        uint32_t rem_n = 0;
        h_Vn1.div_u32((uint32_t)n, &rem_n);
        printf("  [%.2fs] h_{0 -> V_%d}(Q_%d) = %s (mod %d = %u)\n",
               elapsed(), n - 1, n, h_Vn1.to_string().c_str(), n, rem_n);
        fflush(stdout);
        if (rem_n != 0) {
            fprintf(stderr, "FATAL: h_{0->V_%d} not divisible by %d!\n", n - 1, n); exit(1);
        }
        if (n <= 4 && h_Vn1.to_string() != std::to_string(hk_by_w[n - 1])) {
            fprintf(stderr, "FATAL: HK mismatch at V_%d on Q_%d!\n", n, n); exit(1);
        }
        h_total.add256(h_Vn1);
    }

    if (n % 2 == 1) {
        PackedTable T1_r;
        {
            State s1((uint8_t)n);
            for (int u = 0; u < n; u++) s1.role[u] = -2;
            s1.role[0] = -3;
            T1_r.push_back({C.canonicalize_packed(1, pack_state(s1)), (u128)n});
        }
        for (int w = 1; w < r_steps; w++) T1_r = extend_layer_parallel(C, w, T1_r, nthreads);
        PackedTable T1_R = parallel_map_canon(C, w_cut, T1_r, nthreads, 0);
        PackedTable().swap(T1_r);
        u256 h_Vn = glue_tables_parallel(C, w_cut, T1_at_cut, T1_R, nthreads);
        printf("  [%.2fs] h_{0 -> V_%d}(Q_%d) = %s\n", elapsed(), n, n, h_Vn.to_string().c_str());
        if (n <= 4 && h_Vn.to_string() != std::to_string(hk_by_w[n])) {
            fprintf(stderr, "FATAL: HK mismatch at V_%d on Q_%d!\n", n, n); exit(1);
        }
        h_total.add256(h_Vn);
    }

    PackedTable().swap(T1_at_cut);

    u256 A091299 = h_total.mul_u32(1u << n);
    u256 A284673 = h_total.mul_u32(1u << (n - 1));
    u256 cyc_paths = a_n.mul_u32(1u << (n + 1));
    u256 A006070 = A091299;
    A006070.sub256(cyc_paths);

    printf("  ------------------------------------------------------------\n");
    printf("  h_{0 -> *}(Q_%d)                    = %s\n", n, h_total.to_string().c_str());
    printf("  A091299(%d) [directed paths]        = %s\n", n, A091299.to_string().c_str());
    printf("  A284673(%d) [undirected paths]      = %s\n", n, A284673.to_string().c_str());
    printf("  A006070(%d) [non-cycle dir. paths]  = %s\n", n, A006070.to_string().c_str());
    if (n >= 3) {
        uint32_t rem_pref = 0;
        u256 h013 = h_total.div_u32((uint32_t)(n * (n - 1)), &rem_pref);
        printf("  h_{0->1->3}(Q_%d) [prefix-reduced]  = %s (rem mod %d = %u)\n",
               n, h013.to_string().c_str(), n * (n - 1), rem_pref);
        if (rem_pref != 0) {
            fprintf(stderr, "FATAL: h_{0->*}(Q_%d) not divisible by n(n-1)=%d!\n", n, n * (n - 1));
            exit(1);
        }
    }
    const char *exp_p[6] = {"", "", "8", "144", "91392", "187499658240"};
    const char *exp_nc[6] = {"", "", "0", "48", "48384", "129480729600"};
    if (A091299.to_string() != exp_p[n] || A006070.to_string() != exp_nc[n]) {
        fprintf(stderr, "FATAL: OEIS baseline mismatch on Q_%d!\n", n); exit(1);
    }
    printf("  [Verified] Matches exact OEIS A091299(%d), A284673(%d), and A006070(%d).\n", n, n, n);
    printf("  Total time for Q_%d: %.2f s\n", n, elapsed());
    fflush(stdout);
}

// Exact S_n-canonical Level-1 and Level-2 census of T_0, T_1, and T_{V_1,end} on Q_n (n = 6, 7).
static void census_level2(int n, int nthreads) {
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    CubeLevels C;
    C.init(n);

    printf("============================================================\n");
    printf("Q_%d Level-2 S_%d-Canonical Path-Structure Census (|S_%d| = %d, |V_1| = %zu, |V_2| = %zu)\n",
           n, n, n, C.nperms, C.layer_verts[1].size(), C.layer_verts[2].size());
    fflush(stdout);

    // 1. T0 Level 1 & Level 2
    PackedTable T0;
    {
        State s0(1); s0.role[0] = -2;
        T0.push_back({pack_state(s0), 1});
    }
    T0 = extend_layer_parallel(C, 0, T0, nthreads);
    printf("  [%.2fs] T0       Level 1: %8zu canonical states, total mult = %s\n",
           elapsed(), T0.size(), sum_multiplicity(T0).to_string().c_str());
    T0 = extend_layer_parallel(C, 1, T0, nthreads);
    size_t sz_T0 = T0.size();
    string mult_T0 = sum_multiplicity(T0).to_string();
    printf("  [%.2fs] T0       Level 2: %8zu canonical states, total mult = %s\n",
           elapsed(), sz_T0, mult_T0.c_str());
    if (n == 6 && sz_T0 != 3446ull) {
        fprintf(stderr, "FATAL: Q_6 Level-2 T0 state count %zu != 3446 (Haanpää-Östergård 2014, p. 985)!\n", sz_T0);
        exit(1);
    }
    if (n == 7 && (sz_T0 != 83267ull || mult_T0 != "549262770")) {
        fprintf(stderr, "FATAL: Q_7 Level-2 T0 mismatch (%zu, %s) vs (83267, 549262770)!\n", sz_T0, mult_T0.c_str());
        exit(1);
    }
    PackedTable().swap(T0);

    // 2. T1 Level 1 & Level 2
    PackedTable T1;
    {
        State s1((uint8_t)n);
        for (int u = 0; u < n; u++) s1.role[u] = -2;
        s1.role[0] = -3;
        T1.push_back({C.canonicalize_packed(1, pack_state(s1)), (u128)n});
    }
    printf("  [%.2fs] T1       Level 1: %8zu canonical states, total mult = %s\n",
           elapsed(), T1.size(), sum_multiplicity(T1).to_string().c_str());
    T1 = extend_layer_parallel(C, 1, T1, nthreads);
    size_t sz_T1 = T1.size();
    printf("  [%.2fs] T1       Level 2: %8zu canonical states, total mult = %s  (ratio |T1|/|T0| = %.3fx)\n",
           elapsed(), sz_T1, sum_multiplicity(T1).to_string().c_str(), (double)sz_T1 / (double)sz_T0);
    PackedTable().swap(T1);

    // 3. T_{V_1,end} Level 1 & Level 2
    PackedTable TV1;
    {
        FlatMap init_m;
        State s_c1((uint8_t)n);
        for (int u = 0; u < n; u++) s_c1.role[u] = -2;
        s_c1.role[0] = -1; s_c1.role[1] = -3;
        init_m.add(C.canonicalize_packed(1, pack_state(s_c1)), (u128)(n * (n - 1)));

        State s_c2((uint8_t)n);
        for (int u = 0; u < n; u++) s_c2.role[u] = -2;
        s_c2.role[0] = 1; s_c2.role[1] = 0; s_c2.role[2] = -3;
        init_m.add(C.canonicalize_packed(1, pack_state(s_c2)), (u128)((n - 2) * (n * (n - 1) / 2)));

        for (size_t k = 0; k < init_m.keys.size(); k++) {
            if (init_m.keys[k] != FlatMap::EMPTY) TV1.push_back({init_m.keys[k], init_m.vals[k]});
        }
        sort(TV1.begin(), TV1.end());
    }
    printf("  [%.2fs] T_V1_end Level 1: %8zu canonical states, total mult = %s\n",
           elapsed(), TV1.size(), sum_multiplicity(TV1).to_string().c_str());
    TV1 = extend_layer_parallel(C, 1, TV1, nthreads);
    size_t sz_TV1 = TV1.size();
    printf("  [%.2fs] T_V1_end Level 2: %8zu canonical states, total mult = %s  (ratio |T_V1|/|T0| = %.3fx)\n",
           elapsed(), sz_TV1, sum_multiplicity(TV1).to_string().c_str(), (double)sz_TV1 / (double)sz_T0);
    PackedTable().swap(TV1);

    printf("  [Verified] Exact S_%d-canonical Level-2 path-structure census complete (%.2f s).\n", n, elapsed());
    fflush(stdout);
}

int main() {
    int nthreads = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (nthreads < 1) nthreads = 4;
    if (nthreads > 32) nthreads = 32;
    for (int n = 2; n <= 5; n++) {
        solve_cube_exact(n, nthreads);
    }
    for (int n = 6; n <= 7; n++) {
        census_level2(n, nthreads);
    }
    return 0;
}
