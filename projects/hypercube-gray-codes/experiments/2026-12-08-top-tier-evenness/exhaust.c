/* Exhaustive enumeration of the simple graphs on K vertices that are invariant under a fixed
 * involution tau and whose Laplacian L satisfies L^2 = 0 over F_2, with the number of
 * Hamiltonian paths between every pair of vertices fixed by tau.
 *
 * tau fixes the vertices 0..f-1 and exchanges f+2i and f+2i+1 (K = f + 2m).
 *
 * Method (mode "rows"): the rows of L are completed one vertex orbit at a time. When row j is
 * completed, its unknown entries are subject to the conditions r_i . r_j = 0 for the completed
 * rows i, which are linear in the unknown entries (the diagonal entry is the parity of the
 * degree, also linear), and for a moved vertex a to r_a . r_tau(a) = 0, which reduces to: a has
 * an even number of fixed neighbours. The linear system is solved and its solutions are
 * enumerated. Every leaf is checked again in full (L symmetric, tau-invariant, L^2 = 0).
 * Mode "brute" runs through all tau-invariant graphs instead and tests L^2 = 0 (for checking).
 * Hamiltonian paths are counted by a dynamic program over vertex subsets.
 *
 * usage: exhaust rows|brute K f [parts part]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int K, f, parts = 1, part = 0;
static int tau[16];
static unsigned A[16];      /* adjacency, off-diagonal */
static unsigned R[16];      /* completed rows of L (with diagonal) */
static unsigned fixedmask;
static long long admissible, pairs_checked, nonzero, bad, v2hist[40], shown;
static long long minmod8[8];
static uint32_t *dp;

#define PAR(x) (__builtin_parity((unsigned)(x)))

static void count_from(int u, long long *out) {
    int full = (1 << K) - 1;
    memset(dp, 0, sizeof(uint32_t) * (size_t)(1 << K) * K);
    dp[(size_t)(1u << u) * K + u] = 1;
    for (int S = 1 << u; S <= full; S++) {
        if (!(S >> u & 1)) continue;
        uint32_t *row = dp + (size_t)S * K;
        unsigned in = S;
        while (in) {
            int v = __builtin_ctz(in); in &= in - 1;
            uint32_t c = row[v];
            if (!c) continue;
            unsigned nb = A[v] & ~S;
            while (nb) {
                int w = __builtin_ctz(nb); nb &= nb - 1;
                dp[(size_t)(S | 1u << w) * K + w] += c;
            }
        }
    }
    for (int v = 0; v < K; v++) out[v] = dp[(size_t)full * K + v];
}

static void leaf(void) {
    unsigned L[16];
    for (int i = 0; i < K; i++) {
        L[i] = A[i] | ((unsigned)PAR(A[i]) << i);
        if (A[i] >> i & 1) { fprintf(stderr, "loop\n"); exit(1); }
    }
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++) {
            if ((A[i] >> j & 1) != (A[j] >> i & 1)) { fprintf(stderr, "not symmetric\n"); exit(1); }
            if ((A[i] >> j & 1) != (A[tau[i]] >> tau[j] & 1)) { fprintf(stderr, "not invariant\n"); exit(1); }
            if (PAR(L[i] & L[j])) { fprintf(stderr, "L^2 != 0\n"); exit(1); }
        }
    admissible++;
    long long h[16];
    for (int u = 0; u + 1 < f; u++) {
        count_from(u, h);
        for (int v = u + 1; v < f; v++) {
            pairs_checked++;
            if (h[v]) { nonzero++; v2hist[__builtin_ctzll(h[v])]++; }
            if (h[v] % 4) {
                bad++;
                if (shown < 3) {
                    shown++;
                    printf("COUNT NOT DIVISIBLE BY 4: K %d f %d u %d v %d Ham %lld edges", K, f, u, v, h[v]);
                    for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++)
                        if (A[i] >> j & 1) printf(" %d-%d", i, j);
                    printf("\n");
                }
            }
        }
    }
}

static void setedge(int i, int j) {  /* toggles the orbit of the edge {i,j} */
    A[i] ^= 1u << j; A[j] ^= 1u << i;
    int a = tau[i], b = tau[j];
    if (!((a == i && b == j) || (a == j && b == i))) { A[a] ^= 1u << b; A[b] ^= 1u << a; }
}

static void rec(int j) {
    if (j >= K) { leaf(); return; }
    int vk[16], nv = 0;                /* unknown entries of row j: partners k */
    unsigned w[16];                    /* effect of each unknown on row j of L */
    if (j < f) {
        for (int k = j + 1; k < f; k++) { vk[nv] = k; w[nv++] = (1u << k) | (1u << j); }
        for (int k = f; k < K; k += 2) { vk[nv] = k; w[nv++] = (1u << k) | (1u << (k + 1)); }
    } else {
        for (int k = j + 1; k < K; k++) { vk[nv] = k; w[nv++] = (1u << k) | (1u << j); }
    }
    unsigned c = A[j] | ((unsigned)PAR(A[j]) << j);
    /* equations: PAR(row & (c + sum x_t w_t)) = 0 */
    unsigned eq[40]; int ne = 0;       /* bit t: coefficient of x_t, bit 31: right-hand side */
    for (int i = 0; i < j; i++) {
        unsigned e = 0;
        for (int t = 0; t < nv; t++) if (PAR(R[i] & w[t])) e |= 1u << t;
        if (PAR(R[i] & c)) e |= 1u << 31;
        eq[ne++] = e;
    }
    if (j >= f) {
        unsigned e = 0;
        for (int t = 0; t < nv; t++) if (PAR(fixedmask & w[t])) e |= 1u << t;
        if (PAR(fixedmask & c)) e |= 1u << 31;
        eq[ne++] = e;
    }
    /* elimination */
    int piv[16], np = 0; unsigned red[16];
    for (int e = 0; e < ne; e++) {
        unsigned x = eq[e];
        for (int p = 0; p < np; p++) if (x >> piv[p] & 1) x ^= red[p];
        if (!(x & 0x7fffffffu)) { if (x >> 31) return; continue; }
        int t = __builtin_ctz(x & 0x7fffffffu);
        for (int p = 0; p < np; p++) if (red[p] >> t & 1) red[p] ^= x;
        piv[np] = t; red[np++] = x;
    }
    unsigned pivmask = 0; for (int p = 0; p < np; p++) pivmask |= 1u << piv[p];
    int fr[16], nf = 0; for (int t = 0; t < nv; t++) if (!(pivmask >> t & 1)) fr[nf++] = t;
    unsigned saveA[16]; memcpy(saveA, A, sizeof(saveA));
    for (unsigned s = 0; s < (1u << nf); s++) {
        if (j == 0 && (int)(s % (unsigned)parts) != part) continue;
        unsigned x = 0;
        for (int i = 0; i < nf; i++) if (s >> i & 1) x |= 1u << fr[i];
        for (int p = 0; p < np; p++) {
            unsigned r = red[p];
            int val = (r >> 31) ^ PAR(r & x & ~(1u << piv[p]) & 0x7fffffffu);
            if (val) x |= 1u << piv[p];
        }
        memcpy(A, saveA, sizeof(saveA));
        for (int t = 0; t < nv; t++) if (x >> t & 1) setedge(j, vk[t]);
        R[j] = A[j] | ((unsigned)PAR(A[j]) << j);
        if (j < f) rec(j + 1);
        else {
            R[j + 1] = A[j + 1] | ((unsigned)PAR(A[j + 1]) << (j + 1));
            rec(j + 2);
        }
    }
    memcpy(A, saveA, sizeof(saveA));
}

static void brute(void) {
    int oi[128], oj[128], no = 0;
    for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++) {
        int a = tau[i], b = tau[j]; if (a > b) { int t = a; a = b; b = t; }
        if (a < i || (a == i && b < j)) continue;
        oi[no] = i; oj[no++] = j;
    }
    unsigned long long total = 0;
    for (unsigned long long m = 0; m < (1ull << no); m++) {
        if (m) { int k = __builtin_ctzll(m); setedge(oi[k], oj[k]); }
        total++;
        unsigned L[16]; int ok = 1;
        for (int i = 0; i < K; i++) L[i] = A[i] | ((unsigned)PAR(A[i]) << i);
        for (int i = 0; i < K && ok; i++) for (int j = i + 1; j < K; j++)
            if (PAR(L[i] & L[j])) { ok = 0; break; }
        if (ok) leaf();
    }
    printf("graphs examined %llu (2^%d edge orbits)\n", total, no);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: exhaust rows|brute K f [parts part]\n"); return 1; }
    K = atoi(argv[2]); f = atoi(argv[3]);
    if (argc >= 6) { parts = atoi(argv[4]); part = atoi(argv[5]); }
    if (K > 14 || f < 0 || (K - f) % 2) { fprintf(stderr, "bad parameters\n"); return 1; }
    for (int i = 0; i < K; i++) tau[i] = i;
    for (int i = f; i < K; i += 2) { tau[i] = i + 1; tau[i + 1] = i; }
    fixedmask = (1u << f) - 1;
    dp = malloc(sizeof(uint32_t) * (size_t)(1 << K) * K);
    if (!strcmp(argv[1], "brute")) brute(); else rec(0);
    printf("mode %s K %d fixed %d moved %d part %d/%d: graphs with L^2 = 0: %lld; pairs of fixed "
           "vertices: %lld; nonzero counts: %lld; counts not divisible by 4: %lld\n",
           argv[1], K, f, K - f, part, parts, admissible, pairs_checked, nonzero, bad);
    printf("2-adic valuation of the nonzero counts:");
    for (int i = 0; i < 40; i++) if (v2hist[i]) printf(" %d:%lld", i, v2hist[i]);
    printf("\n");
    return 0;
}
