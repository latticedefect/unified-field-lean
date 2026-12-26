/* sieve_box.c: Elkies' sieve (Mestre's heuristic, arXiv:0709.2908 III) over T = a/b on the rank-17 fibration of X_1152.
 *
 *   y^2 + (L x + B) y = x (x + D)(x + E),  B = pE + qD + pq(L - p - q)      (ICARM #4239's commentary)
 *   a1 = L, a2 = D + E, a3 = B, a4 = D E, a6 = 0; the fiber at T = a/b is the model a_i(a,b) = b^(2i) a_i(a/b).
 *
 * Tables: for every prime 3 <= p <= P and every t in F_p and t = infinity, N_p(t) is the number of points on the reduced
 * cubic, singular point included: p + 1 - a_p with the L-function's a_p at a bad prime too (split +1, nonsplit -1,
 * additive 0), when the model is minimal at p. Counted by N = p + 1 + sum_x chi(4x^3 + b2 x^2 + 2 b4 x + b6), the cubic
 * stepped by finite differences. Where the model is not minimal (p = 5 at t = 8 mod 25, p = 23 at t = 19 mod 23) the
 * table runs on t mod p^3, p^2 with the minimal model's a_p (fix_ap). Checked against PARI ellap: #4239 at every prime to
 * 20000, and 600 fibers (random, on those disks, b divisible by 3^k, 5^k, 7^2, 23^k) at every prime to 1500.
 *
 * Scores, over the primes cut < p <= P (default cut 211). Below 211 every prime is degenerate for this model (I_1 fibers
 * collide mod p; job A, sections.json) and every fiber has rank >= 17, so a_p sits near the Hasse clip for every t: a
 * family-wide offset. Measured: the two known rank-32 fibers (#4239, #6534) score below the family's median at p <= 300,
 * and with cut 211 they are at z = 5.2 and 6.8 over 223 <= p <= 10^4 among 20000 random fibers (max z 3.7):
 *   S1 = sum log(N_p/p) (Mestre),  S2 = sum (1 - (p-1)/N_p) log p (Elkies-Klagsbrun).  S1all = S1 over every 3 <= p <= P.
 *
 * Sieve: for each b, a table perm_j[r] = w_j(r b^-1 mod p) for every prime, indexed by a mod p. The a-range runs in blocks
 * of NB; stage V adds S1 over the primes cut < p <= PV for the whole block with contiguous vector adds of perm_j runs;
 * stage V runs in int16 (weights in steps of 2^-11, so the sum is exact to < 0.003), and is redone in float for the
 * pairs it passes; the pairs over thV go on by gather over the primes up to PG, those over thG to P, and those over thF are printed.
 * Thresholds are mean + z sd of a pilot on random coprime pairs of the box (zV, zG, zF), unless thV, thG, thF are given.
 *
 * Modes:
 *   mode=check a= b=          a_p of the fiber at a/b for p <= P from the tables (to compare with PARI ellap)
 *   mode=pairs                read "a b" lines on stdin, print a b S1 S2 S1all and the partial S1 at PV, PG (threaded)
 *   mode=pilot                pilot statistics of the partial sums over random coprime pairs of the box
 *   mode=box                  the sieve; survivors to out=, progress to log=
 * Options: P= cut= PV= PG= amin= amax= bmin= bmax= threads= (at most 8) zV= zG= zF= thV= thG= thF= npilot= out= log= seed=
 * Build: clang -O3 -mcpu=native -o sieve_box sieve_box.c -lm -lpthread
 */
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static const int64_t cL[3] = {32416, -828066, 466548};
static const int64_t cP[3] = {103008, -1076788, -478380};
static const int64_t cQ[3] = {81622, -180205, 82612};
static const int64_t cD[5] = {-53374213248LL, 239872553168LL, 11566653808LL, -91335649060LL, -26666192028LL};
static const int64_t cE[5] = {-24372268764LL, 76235905664LL, -104259187849LL, 118525002574LL, -47423161625LL};

/* ---------------- options ---------------- */
static long optP = 10000, optcut = 211, optPV = 3000, optPG = 10000, nthreads = 8, npilot = 200000;
static long amin = -1000000, amax = 1000000, bmin = 1, bmax = 1000;
static double zV = 3.0, zG = 3.5, zF = 4.5, thV = NAN, thG = NAN, thF = NAN;
static const char *mode = "box", *outpath = NULL, *logpath = NULL;
static long checka = 0, checkb = 1;
static unsigned long seed = 12345;

/* ---------------- tables ---------------- */
static int nprimes, jcut, kV, kG;    /* primes[0..nprimes); score primes [jcut, nprimes); stage ends kV (p <= PV), kG */
static int *primes, *modj;           /* modj[j] = p, or 125 for p = 5 and 529 for p = 23 (see fix_ap) */
static int16_t **aptab;              /* aptab[j][t], t in 0..modj (t = modj is infinity) */
static float **w1tab, **w2tab;

static uint64_t modp(int64_t c, uint64_t p) { int64_t r = c % (int64_t)p; return (uint64_t)(r < 0 ? r + (int64_t)p : r); }
static uint64_t horner(const int64_t *c, int deg, uint64_t t, uint64_t p) {
  uint64_t s = 0;
  for (int k = deg; k >= 0; k--) s = (s * t + modp(c[k], p)) % p;
  return s;
}

/* Disks where the model a_i(a,b) is not minimal at p (found by scanning t mod p^2 for p < 60 in PARI and by comparing
 * these tables with PARI ellap on random fibers):
 *   p = 23: 23^2 divides every fiber's discriminant; at t = 19 mod 23, v_23(disc) = 12 and the minimal model has good
 *           reduction, a_23 a function of t mod 23^2: fix23[u] at t = 19 + 23u;
 *   p = 5:  at t = 8 mod 25 the model is not minimal at 5, a_5 a function of t mod 125: fix5[u] at t = 8 + 25u.
 * Values from PARI ellap on fam_fiber(t, 1), each checked on 5 or more lifts of the class. */
static const int fix23[23] = {-4, -7, -4, -5, -7, -8, -8, -3, -7, -8, -8, -9, -8, -8, -6, -6, -8, -6, -6, -8, -9, -9, -8};
static const int fix5[5] = {-3, -4, -1, -4, -3};
static int fix_mod(int p) { return p == 23 ? 529 : p == 5 ? 125 : p; }
static int fix_ap(int p, int r, int base) { /* r = t mod fix_mod(p) */
  if (p == 23 && r % 23 == 19) return fix23[r / 23];
  if (p == 5 && r % 25 == 8) return fix5[r / 25];
  return base;
}

static void compute_table(int j) {
  uint64_t p = (uint64_t)primes[j];
  int8_t *chi = malloc(p);
  memset(chi, -1, p);
  chi[0] = 0;
  for (uint64_t x = 1; x < p; x++) chi[(x * x) % p] = 1;
  int16_t *ap = malloc((p + 1) * sizeof(int16_t));
  for (uint64_t t = 0; t <= p; t++) {
    uint64_t l, pp, qq, d, e;
    if (t < p) {
      l = horner(cL, 2, t, p); pp = horner(cP, 2, t, p); qq = horner(cQ, 2, t, p);
      d = horner(cD, 4, t, p); e = horner(cE, 4, t, p);
    } else { /* the fiber at infinity: leading coefficients */
      l = modp(cL[2], p); pp = modp(cP[2], p); qq = modp(cQ[2], p); d = modp(cD[4], p); e = modp(cE[4], p);
    }
    uint64_t lpq = (l + 2 * p - pp - qq) % p;
    uint64_t B = (pp * e % p + qq * d % p + (pp * qq % p) * lpq % p) % p;
    uint64_t a1 = l, a2 = (d + e) % p, a3 = B, a4 = d * e % p;
    uint64_t b2 = (a1 * a1 + 4 * a2) % p, b4 = (a1 * a3 + 2 * a4) % p, b6 = a3 * a3 % p;
    uint64_t g[3]; /* g(x) = 4x^3 + b2 x^2 + 2 b4 x + b6 at x = 0, 1, 2 */
    for (uint64_t x = 0; x < 3; x++) g[x] = ((((4 * x) % p + b2) % p * x % p + 2 * b4) % p * x % p + b6) % p;
    uint64_t G = g[0], D1 = (g[1] + p - g[0]) % p, D2 = (g[2] + 2 * p - 2 * g[1] % p + g[0]) % p, c24 = 24 % p;
    long s = 0;
    for (uint64_t x = 0; x < p; x++) {
      s += chi[G];
      G += D1; if (G >= p) G -= p;
      D1 += D2; if (D1 >= p) D1 -= p;
      D2 += c24; if (D2 >= p) D2 -= p;
    }
    ap[t] = (int16_t)(-s);
  }
  uint64_t m = (uint64_t)modj[j];
  if (m != p) { /* p = 5, 23: the table on t mod p^3, p^2 */
    int16_t *ap2 = malloc((m + 1) * sizeof(int16_t));
    for (uint64_t r = 0; r < m; r++) ap2[r] = (int16_t)fix_ap((int)p, (int)r, ap[r % p]);
    ap2[m] = ap[p];
    free(ap); ap = ap2;
  }
  aptab[j] = ap;
  w1tab[j] = malloc((m + 1) * sizeof(float));
  w2tab[j] = malloc((m + 1) * sizeof(float));
  for (uint64_t t = 0; t <= m; t++) {
    double N = (double)p + 1.0 - ap[t];
    w1tab[j][t] = (float)log(N / (double)p);
    w2tab[j][t] = (float)((1.0 - ((double)p - 1.0) / N) * log((double)p));
  }
  free(chi);
}

static atomic_int next_table;
static void *table_worker(void *arg) {
  (void)arg;
  for (;;) { /* largest primes first, for balance */
    int j = nprimes - 1 - atomic_fetch_add(&next_table, 1);
    if (j < 0) break;
    compute_table(j);
  }
  return NULL;
}

static void build_tables(void) {
  char *sv = calloc(optP + 1, 1);
  primes = malloc(sizeof(int) * (optP + 1));
  nprimes = 0;
  for (long n = 2; n <= optP; n++) {
    if (sv[n]) continue;
    for (long m = n * n; m <= optP; m += n) sv[m] = 1;
    if (n >= 3) primes[nprimes++] = (int)n;
  }
  free(sv);
  modj = malloc(sizeof(int) * (nprimes + 1));
  for (int j = 0; j < nprimes; j++) modj[j] = fix_mod(primes[j]);
  jcut = nprimes; kV = kG = 0;
  for (int j = nprimes - 1; j >= 0; j--) if (primes[j] > optcut) jcut = j;
  for (int j = 0; j < nprimes; j++) { if (primes[j] <= optPV) kV = j + 1; if (primes[j] <= optPG) kG = j + 1; }
  if (kV < jcut) kV = jcut;
  if (kG < kV) kG = kV;
  aptab = calloc(nprimes, sizeof(*aptab)); w1tab = calloc(nprimes, sizeof(*w1tab)); w2tab = calloc(nprimes, sizeof(*w2tab));
  atomic_store(&next_table, 0);
  pthread_t th[8];
  for (int i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, table_worker, NULL);
  for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
}

/* index t of a/b mod m: b^-1 precomputed, or m (infinity) when b is not invertible mod m */
static inline int tindex(long a, long binv, int m) {
  if (binv < 0) return m;
  long r = a % m; if (r < 0) r += m;
  return (int)((r * binv) % m);
}
static long invmod(long b, long p) {
  long r = b % p; if (r < 0) r += p;
  if (r == 0) return -1;
  long t = 0, nt = 1, rr = p, nr = r;
  while (nr) { long q = rr / nr, tmp = t - q * nt; t = nt; nt = tmp; tmp = rr - q * nr; rr = nr; nr = tmp; }
  if (rr != 1) return -1; /* b not invertible mod 125 or 529: t = infinity */
  return t < 0 ? t + p : t;
}
static long gcdl(long x, long y) { if (x < 0) x = -x; if (y < 0) y = -y; while (y) { long t = x % y; x = y; y = t; } return x; }

/* S1, S2 over (cut, P], S1all over [3, P], and the partial S1 over (cut, PV], (cut, PG] */
static void score_pair(long a, long b, double *S1, double *S2, double *S1all, double *sV, double *sG) {
  double s1 = 0, s2 = 0, sall = 0;
  for (int j = 0; j < nprimes; j++) {
    int t = tindex(a, invmod(b, modj[j]), modj[j]);
    sall += w1tab[j][t];
    if (j >= jcut) { s1 += w1tab[j][t]; s2 += w2tab[j][t]; }
    if (j + 1 == kV && sV) *sV = s1;
    if (j + 1 == kG && sG) *sG = s1;
  }
  *S1 = s1; *S2 = s2; *S1all = sall;
}

/* ---------------- pilot ---------------- */
static uint64_t rng_state;
static uint64_t rng(void) { rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17; return rng_state; }
static int cmpd(const void *x, const void *y) { double u = *(const double *)x, v = *(const double *)y; return (u > v) - (u < v); }
static double pm[3], psd[3]; /* pilot mean, sd of the partial S1 at kV, kG and the full S1 */
static void pilot(int print) {
  rng_state = seed * 2654435761ULL + 1;
  double s[3] = {0, 0, 0}, ss[3] = {0, 0, 0};
  long n = 0;
  double *full = malloc(sizeof(double) * npilot);
  while (n < npilot) {
    long a = amin + (long)(rng() % (uint64_t)(amax - amin + 1));
    long b = bmin + (long)(rng() % (uint64_t)(bmax - bmin + 1));
    if (gcdl(a, b) != 1) continue;
    double S1, S2, Sall, xV, xG;
    score_pair(a, b, &S1, &S2, &Sall, &xV, &xG);
    double v[3] = {xV, xG, S1};
    for (int i = 0; i < 3; i++) { s[i] += v[i]; ss[i] += v[i] * v[i]; }
    full[n++] = S1;
  }
  for (int i = 0; i < 3; i++) { pm[i] = s[i] / n; psd[i] = sqrt(ss[i] / n - pm[i] * pm[i]); }
  if (print) {
    printf("pilot n=%ld, score primes %ld < p <= %ld (%d primes)\n", n, optcut, optP, nprimes - jcut);
    printf("  S1(cut,PV=%ld] mean %.4f sd %.4f | S1(cut,PG=%ld] mean %.4f sd %.4f | S1(cut,P] mean %.4f sd %.4f\n", optPV, pm[0],
           psd[0], optPG, pm[1], psd[1], pm[2], psd[2]);
    qsort(full, n, sizeof(double), cmpd);
    double qs[] = {0.5, 0.9, 0.99, 0.999, 0.9999};
    for (int i = 0; i < 5; i++) {
      long k = (long)(qs[i] * (n - 1));
      printf("  quantile %.4f of S1(cut,P]: %.4f (z = %.2f)\n", qs[i], full[k], (full[k] - pm[2]) / psd[2]);
    }
    printf("  max %.4f (z = %.2f)\n", full[n - 1], (full[n - 1] - pm[2]) / psd[2]);
  }
  free(full);
}

/* ---------------- the box sieve ---------------- */
#define NB 16384
#define QD (1.0 / 2048.0) /* stage V runs in int16: w quantized to multiples of 2^-11 (sum error sd < 0.003) */
static atomic_long next_b, done_b, n_V, n_G, n_F;
static pthread_mutex_t out_mu = PTHREAD_MUTEX_INITIALIZER;
static FILE *fout, *flog;
static double best_S1 = -1e30; static long best_a, best_b;
static struct timespec t_start;
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (t.tv_sec - t_start.tv_sec) + 1e-9 * (t.tv_nsec - t_start.tv_nsec); }

static void *box_worker(void *arg) {
  (void)arg;
  int16_t *score = aligned_alloc(64, NB * sizeof(int16_t));
  int16_t **perm = calloc(kV, sizeof(int16_t *));
  int16_t *cst = malloc(sizeof(int16_t) * (kV + 1));
  for (int j = jcut; j < kV; j++) perm[j] = malloc(sizeof(int16_t) * modj[j]);
  const int16_t qthV = (int16_t)floor(thV / QD - 2.0); /* a little under thV: the exact sum is redone in the gather */
  long *binv = malloc(sizeof(long) * nprimes);
  int *surv = malloc(sizeof(int) * NB);
  long lV = 0, lG = 0, lF = 0;
  char line[256];
  for (;;) {
    long b = atomic_fetch_add(&next_b, 1);
    if (b > bmax) break;
    for (int j = 0; j < nprimes; j++) binv[j] = invmod(b, modj[j]);
    /* perm_j[r] = w_j(r b^-1), r = a mod m; or the constant w_j(infinity) when p | b */
    for (int j = jcut; j < kV; j++) {
      int m = modj[j];
      const float *w = w1tab[j];
      if (binv[j] < 0) { cst[j] = (int16_t)lrint(w[m] / QD); continue; }
      int step = (int)binv[j], rr = 0;
      int16_t *pj = perm[j];
      for (int r = 0; r < m; r++) { pj[r] = (int16_t)lrint(w[rr] / QD); rr += step; if (rr >= m) rr -= m; }
    }
    for (long a0 = amin; a0 <= amax; a0 += NB) {
      int n = (int)((amax - a0 + 1) < NB ? (amax - a0 + 1) : NB);
      memset(score, 0, sizeof(int16_t) * n);
      /* stage V: contiguous runs of perm_j */
      for (int j = jcut; j < kV; j++) {
        int m = modj[j];
        if (binv[j] < 0) { int16_t c = cst[j]; for (int k = 0; k < n; k++) score[k] += c; continue; }
        const int16_t *pj = perm[j];
        long pos = a0 % m; if (pos < 0) pos += m;
        int k = 0;
        while (k < n) {
          int len = m - (int)pos; if (len > n - k) len = n - k;
          int16_t *sc = score + k; const int16_t *src = pj + pos;
          for (int i = 0; i < len; i++) sc[i] += src[i];
          k += len; pos = 0;
        }
      }
      int ns = 0;
      for (int k = 0; k < n; k++) if (score[k] >= qthV) surv[ns++] = k;
      /* stages G and F: gather; stage V's sum is redone exactly in float */
      for (int i = 0; i < ns; i++) {
        long a = a0 + surv[i];
        double s = 0;
        for (int j = jcut; j < kV; j++) s += w1tab[j][tindex(a, binv[j], modj[j])];
        if (s < thV) continue;
        lV++;
        int j = kV;
        for (; j < kG; j++) s += w1tab[j][tindex(a, binv[j], modj[j])];
        if (s < thG) continue;
        lG++;
        for (; j < nprimes; j++) s += w1tab[j][tindex(a, binv[j], modj[j])];
        if (s < thF) continue;
        if (gcdl(a, b) != 1) continue;
        double s2 = 0, sall = 0;
        for (int jj = 0; jj < nprimes; jj++) {
          int t = tindex(a, binv[jj], modj[jj]);
          sall += w1tab[jj][t];
          if (jj >= jcut) s2 += w2tab[jj][t];
        }
        lF++;
        int len = snprintf(line, sizeof line, "%ld\t%ld\t%.5f\t%.5f\t%.5f\t%d\t%ld\t%ld\n", a, b, s, s2, sall, nprimes - jcut,
                           optcut, optP);
        pthread_mutex_lock(&out_mu);
        fwrite(line, 1, len, fout);
        if (s > best_S1) { best_S1 = s; best_a = a; best_b = b; }
        pthread_mutex_unlock(&out_mu);
      }
    }
    atomic_fetch_add(&n_V, lV); atomic_fetch_add(&n_G, lG); atomic_fetch_add(&n_F, lF);
    lV = lG = lF = 0;
    long d = atomic_fetch_add(&done_b, 1) + 1;
    if (flog && (d % 500 == 0 || d == bmax - bmin + 1)) {
      double el = now();
      pthread_mutex_lock(&out_mu);
      fflush(fout);
      fprintf(flog, "%.0fs b_done=%ld/%ld pairs=%.3e rate=%.3e pairs/s passV=%ld passG=%ld out=%ld best S1=%.4f at %ld/%ld\n", el, d,
              bmax - bmin + 1, (double)d * (amax - amin + 1), (double)d * (amax - amin + 1) / el, (long)atomic_load(&n_V),
              (long)atomic_load(&n_G), (long)atomic_load(&n_F), best_S1, best_a, best_b);
      fflush(flog);
      pthread_mutex_unlock(&out_mu);
    }
  }
  free(score); free(binv); free(surv); free(cst);
  for (int j = jcut; j < kV; j++) free(perm[j]);
  free(perm);
  return NULL;
}

static void parse(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    char *eq = strchr(argv[i], '=');
    if (!eq) { fprintf(stderr, "bad option %s\n", argv[i]); exit(2); }
    *eq = 0; const char *k = argv[i], *v = eq + 1;
    if (!strcmp(k, "P")) optP = atol(v); else if (!strcmp(k, "cut")) optcut = atol(v);
    else if (!strcmp(k, "PV")) optPV = atol(v); else if (!strcmp(k, "PG")) optPG = atol(v);
    else if (!strcmp(k, "amin")) amin = atol(v); else if (!strcmp(k, "amax")) amax = atol(v);
    else if (!strcmp(k, "bmin")) bmin = atol(v); else if (!strcmp(k, "bmax")) bmax = atol(v);
    else if (!strcmp(k, "threads")) nthreads = atol(v); else if (!strcmp(k, "npilot")) npilot = atol(v);
    else if (!strcmp(k, "zV")) zV = atof(v); else if (!strcmp(k, "zG")) zG = atof(v); else if (!strcmp(k, "zF")) zF = atof(v);
    else if (!strcmp(k, "thV")) thV = atof(v); else if (!strcmp(k, "thG")) thG = atof(v); else if (!strcmp(k, "thF")) thF = atof(v);
    else if (!strcmp(k, "mode")) mode = v; else if (!strcmp(k, "out")) outpath = v; else if (!strcmp(k, "log")) logpath = v;
    else if (!strcmp(k, "a")) checka = atol(v); else if (!strcmp(k, "b")) checkb = atol(v);
    else if (!strcmp(k, "seed")) seed = strtoul(v, NULL, 10);
    else { fprintf(stderr, "unknown option %s\n", k); exit(2); }
  }
  if (nthreads > 8) nthreads = 8;
  if (nthreads < 1) nthreads = 1;
}

/* threaded pairs mode */
#define PCHUNK (1L << 20)
static long *pa, *pb, pn; static double *pres; static atomic_long pnext;
static void *pairs_worker(void *arg) {
  (void)arg;
  for (;;) {
    long i0 = atomic_fetch_add(&pnext, 4096);
    if (i0 >= pn) break;
    long i1 = i0 + 4096 < pn ? i0 + 4096 : pn;
    for (long i = i0; i < i1; i++) {
      double *r = pres + 5 * i;
      score_pair(pa[i], pb[i], &r[0], &r[1], &r[2], &r[3], &r[4]);
    }
  }
  return NULL;
}

int main(int argc, char **argv) {
  parse(argc, argv);
  clock_gettime(CLOCK_MONOTONIC, &t_start);
  build_tables();
  double tt = now();
  if (!strcmp(mode, "check")) {
    for (int j = 0; j < nprimes; j++) printf("%d %d\n", primes[j], aptab[j][tindex(checka, invmod(checkb, modj[j]), modj[j])]);
    return 0;
  }
  if (!strcmp(mode, "pairs")) { /* in chunks, scored by nthreads threads, printed in input order */
    pa = malloc(sizeof(long) * PCHUNK); pb = malloc(sizeof(long) * PCHUNK); pres = malloc(sizeof(double) * 5 * PCHUNK);
    long a, b;
    for (;;) {
      pn = 0;
      while (pn < PCHUNK && scanf("%ld %ld", &a, &b) == 2) { pa[pn] = a; pb[pn] = b; pn++; }
      if (!pn) break;
      atomic_store(&pnext, 0);
      pthread_t th[8];
      for (int i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, pairs_worker, NULL);
      for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
      for (long i = 0; i < pn; i++) {
        double *r = pres + 5 * i;
        printf("%ld\t%ld\t%.5f\t%.5f\t%.5f\t%.5f\t%.5f\n", pa[i], pb[i], r[0], r[1], r[2], r[3], r[4]);
      }
      if (pn < PCHUNK) break;
    }
    return 0;
  }
  pilot(!strcmp(mode, "pilot"));
  if (!strcmp(mode, "pilot")) { printf("tables: %d primes to %ld in %.2fs\n", nprimes, optP, tt); return 0; }
  if (isnan(thV)) thV = pm[0] + zV * psd[0];
  if (isnan(thG)) thG = pm[1] + zG * psd[1];
  if (isnan(thF)) thF = pm[2] + zF * psd[2];
  fout = outpath ? fopen(outpath, "w") : stdout;
  flog = logpath ? fopen(logpath, "a") : stderr;
  fprintf(flog, "sieve_box: a in [%ld,%ld], b in [%ld,%ld]; score primes %ld < p <= %ld (%d), vector stage to %ld (%d primes), "
                "gather check at %ld; threads %ld\n",
          amin, amax, bmin, bmax, optcut, optP, nprimes - jcut, optPV, kV - jcut, optPG, nthreads);
  fprintf(flog, "tables %.2fs; pilot (%ld pairs): S1(cut,PV] %.4f +- %.4f, S1(cut,PG] %.4f +- %.4f, S1(cut,P] %.4f +- %.4f; "
                "thV %.4f (z %.2f) thG %.4f (z %.2f) thF %.4f (z %.2f)\n",
          tt, npilot, pm[0], psd[0], pm[1], psd[1], pm[2], psd[2], thV, (thV - pm[0]) / psd[0], thG, (thG - pm[1]) / psd[1], thF,
          (thF - pm[2]) / psd[2]);
  fflush(flog);
  fprintf(fout, "# a\tb\tS1\tS2\tS1all\tnprimes\tcut\tPmax\n");
  atomic_store(&next_b, bmin);
  pthread_t th[8];
  double t0 = now();
  for (int i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, box_worker, NULL);
  for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);
  double el = now();
  double pairs = (double)(bmax - bmin + 1) * (amax - amin + 1);
  fprintf(flog, "done %.1fs (sieve %.1fs): %.3e pairs, %.3e pairs/s; passV %ld (%.2e), passG %ld (%.2e), out %ld; best S1 %.4f at %ld/%ld\n",
          el, el - t0, pairs, pairs / (el - t0), (long)n_V, n_V / pairs, (long)n_G, n_G / pairs, (long)n_F, best_S1, best_a, best_b);
  if (fout != stdout) fclose(fout);
  return 0;
}
