/* twist_holes.c: job D step 1 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md (the hole code).
 *
 * L = the Mordell-Weil lattice of the rank-17 fibration of X_1152 (job A, sections.json "lattice.lll_gram"), rank n = 17.
 * For every coset v + 2L of L/2L = F_2^17: q(v) = <v,v>/2 mod 2 and the coset minimum min_u <v + 2u, v + 2u>.
 * Fincke-Pohst enumeration of all vectors of norm <= B; each vector w is in the coset (w mod 2); the coset minimum is the
 * least norm met (cosets not met have minimum > B; q is computed for every coset from its 0/1 representative).
 * Output: counts by (q, coset minimum), then one line per hole (q = 1, minimum >= 10): coset index, minimum, number of
 * minimal pairs +-w, one minimal vector.
 *
 * Usage: twist_holes B < gram.txt      (gram.txt: n, then n*n integers)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

#define NMAX 17

int n;
long G[NMAX][NMAX];
double Q[NMAX][NMAX];   /* Cohen's q_ij: norm = sum_i Q[i][i] (x_i + sum_{j>i} Q[i][j] x_j)^2 */

int main(int argc, char **argv) {
    long B = atol(argv[1]);
    if (scanf("%d", &n) != 1 || n > NMAX) return 1;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (scanf("%ld", &G[i][j]) != 1) return 1;
    /* Cohen, Algorithm 2.7.6 (Cholesky decomposition into q_ij) */
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Q[i][j] = (double)G[i][j];
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) { Q[j][i] = Q[i][j]; Q[i][j] = Q[i][j] / Q[i][i]; }
        for (int k = i + 1; k < n; k++) for (int l = k; l < n; l++) Q[k][l] -= Q[k][i] * Q[i][l];
    }
    size_t NC = (size_t)1 << n;
    unsigned char *cmin = malloc(NC);            /* coset minimum, 255 = not met */
    unsigned int *cnt = calloc(NC, sizeof(unsigned int));
    signed char (*rep)[NMAX] = malloc(NC * NMAX);
    memset(cmin, 255, NC);
    cmin[0] = 0;
    /* Cohen, Algorithm 2.7.5 (Fincke-Pohst), all x != 0 with Q(x) <= B */
    double C = (double)B + 0.5;
    int x[NMAX]; double T[NMAX], U[NMAX], UB[NMAX];
    int i = n - 1;
    T[i] = C; U[i] = 0;
    long nvec = 0;
    int stage = 2;
    for (;;) {
        if (stage == 2) {
            double Z = sqrt(T[i] / Q[i][i]);
            UB[i] = floor(Z - U[i]);
            x[i] = (int)ceil(-Z - U[i]) - 1;
            stage = 3;
        }
        if (stage == 3) {
            x[i]++;
            if (x[i] > UB[i]) { i++; if (i >= n) break; stage = 3; continue; }
            if (i > 0) {
                double s = x[i] + U[i];
                T[i - 1] = T[i] - Q[i][i] * s * s;
                i--;
                double u = 0; for (int j = i + 1; j < n; j++) u += Q[i][j] * x[j];
                U[i] = u;
                stage = 2; continue;
            }
            /* i == 0: a vector */
            int zero = 1; for (int j = 0; j < n; j++) if (x[j]) { zero = 0; break; }
            if (zero) { stage = 3; continue; }
            long nr = 0;
            for (int a = 0; a < n; a++) { long r = 0; for (int b = 0; b < n; b++) r += G[a][b] * x[b]; nr += r * x[a]; }
            if (nr > B) { stage = 3; continue; }
            nvec++;
            size_t c = 0; for (int j = 0; j < n; j++) if (x[j] & 1) c |= (size_t)1 << j;
            if (nr < cmin[c]) { cmin[c] = (unsigned char)nr; cnt[c] = 1; for (int j = 0; j < n; j++) rep[c][j] = (signed char)x[j]; }
            else if (nr == cmin[c]) cnt[c]++;
            stage = 3; continue;
        }
    }
    fprintf(stderr, "vectors of norm <= %ld (both +-): %ld\n", B, nvec);
    /* q of every coset from its 0/1 representative */
    long table[2][256]; memset(table, 0, sizeof table);
    for (size_t c = 0; c < NC; c++) {
        long nr = 0;
        for (int a = 0; a < n; a++) if (c >> a & 1) for (int b = 0; b < n; b++) if (c >> b & 1) nr += G[a][b];
        int q = (int)(((nr / 2) % 2 + 2) % 2);
        table[q][cmin[c]]++;
    }
    printf("counts by (q, coset minimum); minimum 255 = above %ld\n", B);
    for (int q = 0; q < 2; q++) for (int m = 0; m < 256; m++) if (table[q][m]) printf("q=%d min=%d cosets=%ld\n", q, m, table[q][m]);
    for (size_t c = 0; c < NC; c++) {
        long nr = 0;
        for (int a = 0; a < n; a++) if (c >> a & 1) for (int b = 0; b < n; b++) if (c >> b & 1) nr += G[a][b];
        int q = (int)(((nr / 2) % 2 + 2) % 2);
        if (q == 1 && cmin[c] >= 10 && cmin[c] != 255) {
            printf("hole %zu min %d pairs %u vec", c, cmin[c], cnt[c] / 2);
            for (int j = 0; j < n; j++) printf(" %d", rep[c][j]);
            printf("\n");
        }
    }
    return 0;
}
