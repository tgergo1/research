/* Direct evaluation of
 *
 *   Theta = sum over I in W0, |I| = s - 2, of [I a w][I b w][I a v][I b u]   (mod 2)
 *
 * for a binary code of dimension s and length n = 2s (n <= 62, s <= 31), where
 * W0 is the set of coordinates other than a, b, u, v, w and [J] = 1 if the
 * columns J of the generator matrix are a basis. See section 12 of the attempt
 * record. For an independent set I the four brackets depend only on the images
 * of a, b, u, v, w modulo the span of the columns of I: [I x y] = 1 if and only
 * if the images of x and y are nonzero and different.
 *
 * Input (stdin): n s; s generator rows (hexadecimal bit masks); the number of
 * tuples; one line "a b u v w" for each tuple.
 * Output: the number of tuples with Theta = 1 and the number of tuples.
 *
 * Build: cc -O2 -o theta_direct theta_direct.c
 */
#include <stdio.h>
#include <stdint.h>

static int n, s;
static uint32_t col[64];

int main(void)
{
    uint64_t g[32];
    if (scanf("%d %d", &n, &s) != 2 || n > 62 || s > 31) return 1;
    for (int i = 0; i < s; i++) {
        unsigned long long t;
        if (scanf("%llx", &t) != 1) return 1;
        g[i] = t;
    }
    for (int x = 0; x < n; x++) {
        uint32_t c = 0;
        for (int i = 0; i < s; i++)
            if (g[i] >> x & 1) c |= 1u << i;
        col[x] = c;
    }
    int nt;
    if (scanf("%d", &nt) != 1) return 1;
    long ones = 0;
    for (int t = 0; t < nt; t++) {
        int p[5]; /* a, b, u, v, w */
        for (int i = 0; i < 5; i++)
            if (scanf("%d", &p[i]) != 1) return 1;
        int W0[64], m = 0;
        for (int x = 0; x < n; x++) {
            int special = 0;
            for (int i = 0; i < 5; i++)
                if (p[i] == x) special = 1;
            if (!special) W0[m++] = x;
        }
        int k = s - 2, idx[64], theta = 0;
        for (int i = 0; i < k; i++) idx[i] = i;
        for (;;) {
            /* echelon basis of the columns of I; each vector is reduced by the
             * earlier ones, so the leading bits are distinct and one pass of
             * reductions gives the canonical representative of a coset */
            uint32_t bas[32];
            int r = 0, indep = 1;
            for (int i = 0; i < k && indep; i++) {
                uint32_t x = col[W0[idx[i]]];
                for (int j = 0; j < r; j++)
                    if ((x ^ bas[j]) < x) x ^= bas[j];
                if (!x) indep = 0;
                else bas[r++] = x;
            }
            if (indep) {
                uint32_t im[5];
                for (int q = 0; q < 5; q++) {
                    uint32_t x = col[p[q]];
                    for (int j = 0; j < r; j++)
                        if ((x ^ bas[j]) < x) x ^= bas[j];
                    im[q] = x;
                }
#define BR(x, y) (im[x] && im[y] && im[x] != im[y])
                if (BR(0, 4) && BR(1, 4) && BR(0, 3) && BR(1, 2)) theta ^= 1;
            }
            int i = k - 1;
            while (i >= 0 && idx[i] == m - k + i) i--;
            if (i < 0) break;
            idx[i]++;
            for (int j = i + 1; j < k; j++) idx[j] = idx[j - 1] + 1;
        }
        ones += theta;
    }
    printf("%ld %d\n", ones, nt);
    return 0;
}
