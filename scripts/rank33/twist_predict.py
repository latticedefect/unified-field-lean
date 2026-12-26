"""twist_predict.py: the doubling step of intake/raw/plans_2026-12-25/rank33_search/NOTES.md (job I).

Base change T = f(s) with s^2 = q(T) splits the Mordell-Weil group of the rank-17 fibration of X_1152:
    rank E(Q(s)) = rank E(Q(T)) + rank E^q(Q(T)),
E^q the quadratic twist by q(T). The second term is the rank of the twisted surface (chi = 3 for q of degree 1 or 2 prime
to Delta_E, chi = 2 for q constant). Rosen-Silverman (Nagao's formula; a theorem given Tate's conjecture for the surface):
    rank E^q(Q(T)) = mean over p of -A_p(q),   A_p(q) = (1/p) sum_{t in F_p} chi_p(q(t)) a_p(E_t),
since a_p(E^q_t) = chi_p(q(t)) a_p(E_t). The mean is taken with weight log p over 223 < p <= X (below 223 the model's I_1
fibers collide mod p, see sieve_box.c); for q = 1 it returns the generic rank 17 (the check line).

Tables: a_p(t) = -sum_x chi(4x^3 + b2 x^2 + 2 b4 x + b6) for every t in F_p (the L-function's a_p at bad fibers too).
For q = c2 T^2 + c1 T + c0 with p not dividing c2: chi(q(t)) = chi(c2) chi((t + h)^2 - d), h = c1/(2 c2),
d = (c1^2 - 4 c2 c0)/(4 c2^2), so A_p(q) = chi(c2) G_p[h, d] with G_p[h, d] = (1/p) sum_t a_p(t) chi((t+h)^2 - d), one
FFT correlation per d. Linear q = c1 T + c0: A_p = chi(c1) H_p[c0/c1], H_p[h] = (1/p) sum_t a_p(t) chi(t + h).

Usage: python3 twist_predict.py X C [top]    (integer q with |c_i| <= C; prints the top predicted twist ranks)
"""
import sys, math, itertools
import numpy as np

X = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
C = int(sys.argv[2]) if len(sys.argv) > 2 else 20
TOP = int(sys.argv[3]) if len(sys.argv) > 3 else 40
CUT = 223

# the family, integer coefficients in T (lowest degree first)
def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] += x*y
    return r
def padd(*ps):
    n = max(len(p) for p in ps); r = [0]*n
    for p in ps:
        for i, x in enumerate(p): r[i] += x
    return r
def psc(c, a): return [c*x for x in a]
L = [32416, -828066, 466548]
P = [103008, -1076788, -478380]
Q = [81622, -180205, 82612]
D = [-53374213248, 239872553168, 11566653808, -91335649060, -26666192028]
E = [-24372268764, 76235905664, -104259187849, 118525002574, -47423161625]
B = padd(pmul(P, E), pmul(Q, D), pmul(pmul(P, Q), padd(L, psc(-1, P), psc(-1, Q))))
a1, a2, a3, a4 = L, padd(D, E), B, pmul(D, E)
b2 = padd(pmul(a1, a1), psc(4, a2))
b4 = padd(pmul(a1, a3), psc(2, a4))
b6 = pmul(a3, a3)

def polmod(c, p, t):
    """c(t) mod p for the numpy vector t"""
    s = np.zeros_like(t)
    for k in reversed(c):
        s = (s*t + (k % p)) % p
    return s

def primes_upto(n):
    s = np.ones(n+1, bool); s[:2] = False
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]

def chi_table(p):
    c = -np.ones(p, np.int64); c[0] = 0
    c[(np.arange(1, p)**2) % p] = 1
    return c

PR = [int(p) for p in primes_upto(X) if p > CUT]
W = np.array([math.log(p) for p in PR]); W /= W.sum()

# the candidates: q = c2 T^2 + c1 T + c0, |c_i| <= C, content squarefree, not a constant times a square; both signs
cand = []
rng = range(-C, C+1)
for c2, c1, c0 in itertools.product(rng, rng, rng):
    g = math.gcd(math.gcd(c2, c1), c0)
    if g == 0 or any(g % (k*k) == 0 for k in range(2, int(g**0.5)+1)):
        continue
    if c2 and c1*c1 - 4*c2*c0 == 0:
        continue
    if c2 == 0 and c1 == 0 and abs(c0) > 1 and c0 != -1:
        pass
    cand.append((c2, c1, c0))
cand = np.array(cand, dtype=np.int64)
from fractions import Fraction
extra = []          # (label, (c2, c1, c0) rational)
if len(sys.argv) > 4:
    import json
    TJ = json.load(open(sys.argv[4]))
    for rec in TJ["holes_exact_sample"][:int(sys.argv[5]) if len(sys.argv) > 5 else 300]:
        c = Fraction(rec["c"]); f = [Fraction(x) for x in rec["f"]]
        extra.append(("hole coset %d" % rec["coset"], (c*f[2], c*f[1], c*f[0])))
ex_score = np.zeros(len(extra)); ex_w = np.zeros(len(extra))
N = len(cand)
score = np.zeros(N)
for j, p in enumerate(PR):
    t = np.arange(p, dtype=np.int64)
    B2, B4, B6 = polmod(b2, p, t), polmod(b4, p, t), polmod(b6, p, t)
    chi = chi_table(p)
    x = t
    cub = (4*x**3 % p)[None, :] + (B2[:, None]*(x*x % p)[None, :]) % p + (2*B4[:, None]*x[None, :]) % p + B6[:, None]
    ap = -chi[cub % p].sum(axis=1)                       # a_p(t), t in F_p
    fa = np.conj(np.fft.rfft(ap.astype(float)))
    Hp = np.fft.irfft(fa*np.fft.rfft(chi.astype(float)), n=p)/p            # H[h] = (1/p) sum_t ap(t) chi(t + h)
    K = chi[((t*t)[None, :] - t[:, None]) % p].astype(float)               # K[d, v] = chi(v^2 - d)
    Gp = np.fft.irfft(fa[None, :]*np.fft.rfft(K, axis=1), n=p, axis=1)/p   # G[d, h] = (1/p) sum_t ap(t) chi((t+h)^2 - d)
    Sp = ap.sum()/p
    inv = np.zeros(p, np.int64); inv[1:] = [pow(int(a), -1, p) for a in range(1, p)]
    c2p, c1p, c0p = cand[:, 0] % p, cand[:, 1] % p, cand[:, 2] % p
    a = np.zeros(N)
    m2 = c2p != 0
    i2 = inv[(2*c2p[m2]) % p]
    h = c1p[m2]*i2 % p
    d = (c1p[m2]*c1p[m2] - 4*c2p[m2]*c0p[m2]) % p * i2 % p * i2 % p
    a[m2] = chi[c2p[m2]]*Gp[d, h]
    m1 = (~m2) & (c1p != 0)
    a[m1] = chi[c1p[m1]]*Hp[c0p[m1]*inv[c1p[m1]] % p]
    m0 = (~m2) & (~m1) & (c0p != 0)
    a[m0] = chi[c0p[m0]]*Sp
    score += -W[j]*a
    for k, (lab, (q2, q1, q0)) in enumerate(extra):
        if any(x.denominator % p == 0 for x in (q2, q1, q0)):
            continue
        r2, r1, r0 = [x.numerator*pow(x.denominator, -1, p) % p for x in (q2, q1, q0)]
        if r2:
            i2 = pow(2*r2, -1, p); hh = r1*i2 % p; dd = (r1*r1 - 4*r2*r0) % p*i2 % p*i2 % p
            av = chi[r2]*Gp[dd, hh]
        elif r1:
            av = chi[r1]*Hp[r0*pow(r1, -1, p) % p]
        else:
            av = chi[r0]*Sp if r0 else 0.0
        ex_score[k] += -W[j]*av; ex_w[k] += W[j]
    if j == 0:
        # spot check of G against the direct sum
        qq = cand[N//3]
        direct = sum(ap[tt]*chi[(qq[0]*tt*tt + qq[1]*tt + qq[2]) % p] for tt in range(p))/p
        sys.stderr.write("spot check p=%d q=%s: table %.6f direct %.6f\n" % (p, tuple(qq), a[N//3], direct))
sys.stderr.write("%d primes in (%d, %d], %d twists\n" % (len(PR), CUT, X, N))

def show(q):
    k = np.nonzero((cand == np.array(q)).all(axis=1))[0]
    return score[k[0]] if len(k) else float('nan')
print("check: q = 1 (no twist) predicts %.2f (generic rank 17)" % show((0, 0, 1)))
print("constant twists:", ", ".join("%d: %.2f" % (e, show((0, 0, e))) for e in [-1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 10, -10]))
nc = (cand[:, 0] != 0) | (cand[:, 1] != 0)
v = score[nc]
print("degree 1 and 2 twists: %d, predicted rank mean %.2f sd %.2f" % (nc.sum(), v.mean(), v.std()))
if extra:
    ex = ex_score/np.maximum(ex_w, 1e-9)
    print("job D hole twists (each has a certified twist point, so rank >= 1): %d, predicted mean %.2f sd %.2f, min %.2f max %.2f"
          % (len(extra), ex.mean(), ex.std(), ex.min(), ex.max()))
    for k in np.argsort(-ex)[:5]:
        print("  %6.2f  %s" % (ex[k], extra[k][0]))
order = np.argsort(-score)
k = 0
for i in order:
    if not nc[i]: continue
    print("  %6.2f  q = %d T^2 + %d T + %d" % (score[i], *cand[i]))
    k += 1
    if k >= TOP: break
