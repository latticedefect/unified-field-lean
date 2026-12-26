/* twist_search.c: job D step 2 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md.
 *
 * Points of the quadratic twists E^f of the rank-17 fibration of X_1152 with polynomial x: x in F_p[T] of degree <= 4 with
 * Delta(x) = (Lx + B)^2 + 4x(x + D)(x + E) = c f h^2 for a squarefree binary quadratic form f (a root at oo allowed).
 * Test over F_p: chi(Delta(x)(t)) = e chi(f(t)) at every t in P^1(F_p) where Delta(x)(t) != 0 (zeros are wildcards; where
 * Delta(x)(t) != 0 also f(t) != 0), for some f and e = +-1.  The characters of all p^2 + 1 squarefree quadratic forms
 * (up to scalar), times e, are hashed on a window of K points; x is looked up by its characters on the window (wildcards
 * expanded), and the candidates are checked on all p + 1 points.
 *
 * Usage: twist_search p K threads < coeffs.txt     (coeffs.txt: L[0..2] B[0..6] D[0..4] E[0..4] reduced mod p)
 * Output: one line per hit: "x c0 c1 c2 c3 c4 f f0 f1 f2 e s"   (f = f0 + f1 T + f2 T^2; e the sign)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

static int p, K, NT;
static long Lc[3], Bc[7], Dc[5], Ec[5];
static signed char *chi;          /* chi[t*(p) + x], t = 0..p (p = oo) */
static signed char *fpat;         /* fpat[k*(p+1) + t] */
static int (*fco)[3];
static int nf;
static int *win;                  /* window points */
static int *head, *nxt, *ent;     /* hash: head[key] -> entry list; ent = 2*fi + (e<0) */
static int nent;
static long tpow[200][5];
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static long nhits = 0;

static long md(long a) { a %= p; return a < 0 ? a + p : a; }
static long ev(long *c, int deg, long t) { long s = 0; for (int i = deg; i >= 0; i--) s = md(s * t + c[i]); return s; }

static void add_entry(int key, int val) {
    ent[nent] = val; nxt[nent] = head[key]; head[key] = nent; nent++;
}

static void insert_f(int fi, int e, int pos, int key) {
    if (pos == K) { add_entry(key, 2 * fi + (e < 0)); return; }
    int t = win[pos];
    int c = fpat[(long)fi * (p + 1) + t] * e;
    if (c == 0) { insert_f(fi, e, pos + 1, key); insert_f(fi, e, pos + 1, key | (1 << pos)); }
    else insert_f(fi, e, pos + 1, key | ((c < 0) << pos));
}

static int full_check(int fi, int e, const long *x) {
    for (int t = 0; t <= p; t++) {
        long xv = (t < p) ? ev((long *)x, 4, t) : x[4];
        int cx = chi[(long)t * p + xv];
        if (cx == 0) continue;
        int cf = fpat[(long)fi * (p + 1) + t];
        if (cf == 0 || cf * e != cx) return 0;
    }
    return 1;
}

static unsigned char *Bbit, *Zbit;  /* Bbit[i*2p + v] = (chi at window point i of value v mod p is -1), Zbit: is 0 */

static void *work(void *arg) {
    long id = (long)arg;
    long x[5];
    char buf[256];
    unsigned int *key = malloc(p * sizeof(unsigned int)), *zm = malloc(p * sizeof(unsigned int));
    int zpos[64];
    for (long c4 = id; c4 < p; c4 += NT)
    for (long c3 = 0; c3 < p; c3++)
    for (long c2 = 0; c2 < p; c2++)
    for (long c1 = 0; c1 < p; c1++) {
        memset(key, 0, p * sizeof(unsigned int)); memset(zm, 0, p * sizeof(unsigned int));
        for (int i = 0; i < K; i++) {
            int t = win[i];
            long b = (t < p) ? md(c1 * tpow[t][1] + c2 * tpow[t][2] + c3 * tpow[t][3] + c4 * tpow[t][4]) : c4;
            const unsigned char *bb = Bbit + (long)i * 2 * p + b, *zz = Zbit + (long)i * 2 * p + b;
            if (t == p) {          /* x(oo) = c4 does not depend on c0 */
                unsigned int vb = (unsigned int)Bbit[(long)i * 2 * p + c4] << i, vz = (unsigned int)Zbit[(long)i * 2 * p + c4] << i;
                for (long c0 = 0; c0 < p; c0++) { key[c0] |= vb; zm[c0] |= vz; }
            } else {
                for (long c0 = 0; c0 < p; c0++) { key[c0] |= (unsigned int)bb[c0] << i; zm[c0] |= (unsigned int)zz[c0] << i; }
            }
        }
        for (long c0 = 0; c0 < p; c0++) {
            unsigned int z = zm[c0];
            int nz = __builtin_popcount(z);
            if (nz == 0 && head[key[c0]] < 0) continue;
            if (nz > 7) continue;   /* Delta(x) = c f h^2 has at most 7 distinct roots */
            int k = 0; for (int i = 0; i < K; i++) if (z >> i & 1) zpos[k++] = i;
            x[0] = c0; x[1] = c1; x[2] = c2; x[3] = c3; x[4] = c4;
            for (int m = 0; m < (1 << nz); m++) {
                unsigned int k2 = key[c0];
                for (int j = 0; j < nz; j++) if (m >> j & 1) k2 |= 1u << zpos[j];
                for (int q = head[k2]; q >= 0; q = nxt[q]) {
                    int fi = ent[q] >> 1, e = (ent[q] & 1) ? -1 : 1;
                    if (full_check(fi, e, x)) {
                        int n = snprintf(buf, sizeof buf, "x %ld %ld %ld %ld %ld f %d %d %d e %d\n", c0, c1, c2, c3, c4,
                                         fco[fi][0], fco[fi][1], fco[fi][2], e);
                        pthread_mutex_lock(&mtx); fwrite(buf, 1, n, stdout); nhits++; pthread_mutex_unlock(&mtx);
                    }
                }
            }
        }
    }
    free(key); free(zm);
    return NULL;
}

int main(int argc, char **argv) {
    p = atoi(argv[1]); K = atoi(argv[2]); NT = atoi(argv[3]);
    for (int i = 0; i < 3; i++) if (scanf("%ld", &Lc[i]) != 1) return 1;
    for (int i = 0; i < 7; i++) if (scanf("%ld", &Bc[i]) != 1) return 1;
    for (int i = 0; i < 5; i++) if (scanf("%ld", &Dc[i]) != 1) return 1;
    for (int i = 0; i < 5; i++) if (scanf("%ld", &Ec[i]) != 1) return 1;
    for (int t = 0; t < p; t++) { tpow[t][0] = 1; for (int k = 1; k < 5; k++) tpow[t][k] = tpow[t][k - 1] * t % p; }
    signed char *leg = malloc(p);
    memset(leg, -1, p); leg[0] = 0;
    for (long r = 1; r < p; r++) leg[r * r % p] = 1;
    chi = malloc((long)(p + 1) * p);
    for (int t = 0; t <= p; t++) {
        long Lt, Bt, Dt, Et;
        if (t < p) { Lt = ev(Lc, 2, t); Bt = ev(Bc, 6, t); Dt = ev(Dc, 4, t); Et = ev(Ec, 4, t); }
        else { Lt = Lc[2]; Bt = Bc[6]; Dt = Dc[4]; Et = Ec[4]; }
        for (long xx = 0; xx < p; xx++) {
            long a = md(Lt * xx + Bt);
            long v = md(a * a + 4 * md(xx * md(xx + Dt)) % p * md(xx + Et));
            chi[(long)t * p + xx] = leg[v];
        }
    }
    /* squarefree binary quadratic forms f0 + f1 T + f2 T^2 up to scalar: first nonzero of (f2, f1, f0) equal to 1 */
    fco = malloc(sizeof(int[3]) * ((long)p * p + p + 2));
    nf = 0;
    for (long f2 = 0; f2 <= 1; f2++) for (long f1 = 0; f1 < p; f1++) for (long f0 = 0; f0 < p; f0++) {
        if (f2 == 0 && f1 != 1) continue;        /* f2 = 0: normalize f1 = 1 (a root at oo) */
        if (f2 == 0 && f1 == 0) continue;
        long disc = md(f1 * f1 - 4 * f0 * f2);
        if (disc == 0) continue;
        fco[nf][0] = (int)f0; fco[nf][1] = (int)f1; fco[nf][2] = (int)f2; nf++;
    }
    fpat = malloc((long)nf * (p + 1));
    for (int k = 0; k < nf; k++) {
        long c[3] = {fco[k][0], fco[k][1], fco[k][2]};
        for (int t = 0; t < p; t++) fpat[(long)k * (p + 1) + t] = leg[ev(c, 2, t)];
        fpat[(long)k * (p + 1) + p] = leg[c[2]];
    }
    /* window: K points spread over P^1(F_p), including oo */
    win = malloc(K * sizeof(int));
    win[0] = p;
    for (int i = 1; i < K; i++) win[i] = (int)((long)(i - 1) * p / (K - 1)) % p;
    head = malloc(sizeof(int) << K); memset(head, -1, sizeof(int) << K);
    int cap = nf * 2 * 8 + 16;
    nxt = malloc(cap * sizeof(int)); ent = malloc(cap * sizeof(int)); nent = 0;
    for (int k = 0; k < nf; k++) { insert_f(k, 1, 0, 0); insert_f(k, -1, 0, 0); }
    Bbit = malloc((long)K * 2 * p); Zbit = malloc((long)K * 2 * p);
    for (int i = 0; i < K; i++) for (long v = 0; v < 2 * p; v++) {
        int c = chi[(long)win[i] * p + (v % p)];
        Bbit[(long)i * 2 * p + v] = (c < 0); Zbit[(long)i * 2 * p + v] = (c == 0);
    }
    fprintf(stderr, "p = %d: %d squarefree quadratic forms, %d hash entries in 2^%d buckets\n", p, nf, nent, K);
    pthread_t th[64];
    for (long i = 0; i < NT; i++) pthread_create(&th[i], NULL, work, (void *)i);
    for (int i = 0; i < NT; i++) pthread_join(th[i], NULL);
    fprintf(stderr, "hits: %ld\n", nhits);
    return 0;
}
