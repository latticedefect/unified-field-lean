# Quick test (not a receipt). The record's Lee-Yang stage for Hecke coefficients a_p,
#   stage a N s = prod_{p < N} (1 - a_p p^{-s} + p^{1-2s})^{-1}      (RH.LeeYangHurwitz.stage),
# at the centre s = 1 of an elliptic curve is the inverse of the Birch-Swinnerton-Dyer product prod_{p < N} N_p / p.
# Question: does log prod_{p<=x} N_p/p grow like r * log log x with r the rank? Slopes between successive decades.
from math import log
curves = [("11a1", [0,-1,1,-10,-20], 0), ("37a1", [0,0,1,-1,0], 1), ("389a1", [0,1,1,-2,0], 2), ("5077a1", [0,0,1,-7,6], 3), ("234446a1", [1,-1,0,-79,289], 4)]
X = [10**3, 10**4, 10**5, 10**6]
for lab, ai, r in curves:
    E = EllipticCurve(ai)
    N = E.conductor()
    s = 0.0; out = []; k = 0
    for p in primes(2, X[-1] + 1):
        while k < len(X) and p > X[k]:
            out.append(s); k += 1
        if N % p == 0:
            continue
        s += log((p + 1 - E.ap(p)) / p)
    out.append(s)
    slopes = [(out[i+1] - out[i]) / (log(log(X[i+1])) - log(log(X[i]))) for i in range(len(X) - 1)]
    print(lab, "rank", r, "log prod at", X, [round(v, 3) for v in out], "slope per log log x", [round(v, 2) for v in slopes])
