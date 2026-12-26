"""sieve_z8.py: Mestre-Nagao sieve over u = m/n on the rank-2 Z/8 families (torsion-record search,
intake/raw/plans_2026-12-26/torsion_record/NOTES.md).

Fiber at u = m/n: r = N(m, n)/D(m, n) (forms of degree 4), model y^2 = x(x^2 + A x + B) with A = 2(N^4 + 2N^2D^2 - D^4),
B = (N^2 - D^2)^4 (x scaled by D^4). a_p of the fiber depends on u mod p only (n prime to p), so per prime a table
ap[u], u in F_p, from the Legendre sum, and the fiber's score S = sum_{3 <= p <= P} log(N_p / p), N_p = p + 1 - a_p
(Mestre; high rank pushes N_p up). Stage 1 over the box with primes to P1, stage 2 rescoring the top K with primes to P2.
Usage: python3 sieve_z8.py family M P1 K P2       (|m| <= M, 1 <= n <= M, gcd 1)
"""
import sys, math, time
import numpy as np

FAM = {   # r = num(u)/den(u), integer coefficients, lowest degree first (z8_rank2.sage)
    'cd':  ([605, 0, -210, 0, 5], [121, 0, 278, 0, 1]),
    'ab':  ([-1600, 21760, -111168, 252832, -215969], [1600, -20800, 100900, -216360, 172929]),
    'bcp': ([-49, -672, -3174, -6240, -4345], [49, 336, 838, 1104, 889]),
}
fam, M, P1, K, P2 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
nu, de = FAM[fam]

def primes_upto(n):
    s = np.ones(n+1, bool); s[:2] = False
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = False
    return [int(p) for p in np.nonzero(s)[0] if p >= 3]

def table(p):
    """log(N_p/p) for u in F_p (index u) and for u = infinity (index p)"""
    chi = -np.ones(p, np.int64); chi[0] = 0; chi[(np.arange(1, p)**2) % p] = 1
    u = np.arange(p + 1, dtype=np.int64)
    # homogeneous evaluation at (m, n) = (u, 1) and (1, 0)
    mm = np.where(u < p, u, 1); nn = np.where(u < p, 1, 0)
    def form(c):
        s = np.zeros_like(u)
        for k, ck in enumerate(c):      # sum ck m^k n^(4-k)
            s = (s + (ck % p) * pow_vec(mm, k, p) % p * pow_vec(nn, 4 - k, p)) % p
        return s
    N, D = form(nu), form(de)
    N2, D2 = N*N % p, D*D % p
    A = 2*((N2*N2 + 2*N2*D2 - D2*D2) % p) % p
    s1 = (N2 - D2) % p; s2 = s1*s1 % p; B = s2*s2 % p
    x = np.arange(p, dtype=np.int64); x2 = x*x % p; x3 = x2*x % p
    f = (x3[None, :] + A[:, None]*x2[None, :] % p + B[:, None]*x[None, :] % p) % p
    ap = -chi[f].sum(axis=1)
    Np = p + 1 - ap
    return np.log(np.maximum(Np, 1)/p)

def pow_vec(v, k, p):
    r = np.ones_like(v)
    for _ in range(k): r = r*v % p
    return r

def score(ms, ns, primes, tabs):
    S = np.zeros(len(ms))
    for p in primes:
        t = tabs[p]
        nm = ns % p
        inv = np.zeros(p, np.int64); inv[1:] = [pow(a, -1, p) for a in range(1, p)]
        idx = np.where(nm != 0, (ms % p) * inv[nm] % p, p)
        S += t[idx]
    return S

t0 = time.time()
pr1 = primes_upto(P1)
tabs = {p: table(p) for p in pr1}
# the box, by rows of n
best_m = []; best_n = []; best_s = []
for n in range(1, M + 1):
    m = np.arange(-M, M + 1, dtype=np.int64)
    g = np.gcd(m, n); m = m[(g == 1) & (m != 0)]
    s = score(m, np.full(len(m), n, dtype=np.int64), pr1, tabs)
    k = min(K, len(s))
    top = np.argpartition(-s, k - 1)[:k]
    best_m.append(m[top]); best_n.append(np.full(k, n)); best_s.append(s[top])
bm = np.concatenate(best_m); bn = np.concatenate(best_n); bs = np.concatenate(best_s)
o = np.argsort(-bs)[:K]
bm, bn, bs = bm[o], bn[o], bs[o]
sys.stderr.write("stage 1: %s, box %d, primes to %d, %.0f s\n" % (fam, M, P1, time.time() - t0))
pr2 = primes_upto(P2)
tabs2 = {p: (tabs[p] if p in tabs else table(p)) for p in pr2}
s2 = score(bm, bn, pr2, tabs2)
o = np.argsort(-s2)
# background: random fibers of the box at stage 2
rng = np.random.default_rng(1)
rm = rng.integers(-M, M + 1, 3000); rn = rng.integers(1, M + 1, 3000)
keep = (np.gcd(rm, rn) == 1) & (rm != 0)
bg = score(rm[keep], rn[keep], pr2, tabs2)
sys.stderr.write("stage 2: top %d rescored with primes to %d, %.0f s\n" % (K, P2, time.time() - t0))
print("# %s box %d: background S(P2) mean %.3f sd %.3f max %.3f over %d random fibers" % (fam, M, bg.mean(), bg.std(), bg.max(), keep.sum()))
for i in o[:60]:
    print("%s\t%d/%d\t%.4f\t%.2f" % (fam, bm[i], bn[i], s2[i], (s2[i] - bg.mean())/bg.std()))
