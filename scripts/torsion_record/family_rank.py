"""family_rank.py: the generic rank of a one-parameter family over Q(t) from its Frobenius traces (Rosen-Silverman,
Nagao's formula: rank E(Q(t)) = mean over p of -(1/p) sum_{t in F_p} a_p(E_t), weight log p), for the torsion-record
search (intake/raw/plans_2026-12-26/torsion_record/NOTES.md).

Families, model y^2 = x^3 + A x^2 + B x (a 2-torsion point at x = 0):
  z8      the Z/8 family A = 2(r^4 + 2r^2 - 1), B = (r^2 - 1)^4 over Q(r)            (Voznyy's form, ICARM #1903)
  z8v     its base change r = 24t/(t^2 - 6)                                        (Voznyy 2021, rank 6 at t = 51/253)
  cd, ab, bcp   the rank-2 base changes of z8_rank2.sage (two rank-1 quadratic conditions sharing a root)
Usage: python3 family_rank.py family X [cut]
"""
import sys, math
import numpy as np

fam = sys.argv[1]; X = int(sys.argv[2]); CUT = int(sys.argv[3]) if len(sys.argv) > 3 else 50

def primes_upto(n):
    s = np.ones(n+1, bool); s[:2] = False
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = False
    return [int(p) for p in np.nonzero(s)[0]]

RAT = {   # r = num(u)/den(u), integer coefficients, lowest degree first
    'cd':  ([605, 0, -210, 0, 5], [121, 0, 278, 0, 1]),
    'ab':  ([-1600, 21760, -111168, 252832, -215969], [1600, -20800, 100900, -216360, 172929]),
    'bcp': ([-49, -672, -3174, -6240, -4345], [49, 336, 838, 1104, 889]),
}
def AB(fam, t, p):
    """A, B mod p for the vector t of parameters; mask of usable t"""
    ok = np.ones(len(t), bool)
    if fam == 'z8':
        r = t
    elif fam == 'z8v':
        den = (t*t - 6) % p
        ok &= den != 0
        inv = np.array([pow(int(d), -1, p) if d else 0 for d in den], dtype=np.int64)
        r = 24*t % p*inv % p
    elif fam in RAT:
        nu, de = RAT[fam]
        N = np.zeros_like(t); Dn = np.zeros_like(t)
        for c in reversed(nu): N = (N*t + c % p) % p
        for c in reversed(de): Dn = (Dn*t + c % p) % p
        ok &= Dn != 0
        inv = np.array([pow(int(d), -1, p) if d else 0 for d in Dn], dtype=np.int64)
        r = N*inv % p
    else:
        raise SystemExit('unknown family ' + fam)
    r2 = r*r % p
    A = 2*((r2*r2 + 2*r2 - 1) % p) % p
    s = (r2 - 1) % p; s2 = s*s % p
    B = s2*s2 % p
    return A, B, ok

PR = [p for p in primes_upto(X) if p > CUT]
num = 0.0; den = 0.0; tail = []
for p in PR:
    chi = -np.ones(p, np.int64); chi[0] = 0; chi[(np.arange(1, p)**2) % p] = 1
    t = np.arange(p, dtype=np.int64)
    A, B, ok = AB(fam, t, p)
    x = np.arange(p, dtype=np.int64)
    x2 = x*x % p; x3 = x2*x % p
    f = (x3[None, :] + A[:, None]*x2[None, :] % p + B[:, None]*x[None, :] % p) % p
    ap = -chi[f].sum(axis=1)
    Ap = ap[ok].sum()/p
    w = math.log(p)
    num += -Ap*w; den += w
    tail.append(-Ap)
print('%s: predicted generic rank %.3f over %d primes in (%d, %d]; last-quarter mean %.3f'
      % (fam, num/den, len(PR), CUT, X, np.mean(tail[3*len(tail)//4:])))
