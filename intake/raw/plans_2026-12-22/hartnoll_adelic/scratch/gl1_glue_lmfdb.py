"""Quick test: Hartnoll-Yang 2502.02661 eq. 117 on their own waves (LMFDB maass_rigor, level 1, weight 0).

RH.Glue.gl1_glue: a GL1 glue of their local characters forces e^{i theta_p} = p^{-i eps}, so cos theta_p = cos(eps log p),
i.e. c_p = 2 cos(eps log p) at every prime (the Eisenstein value). This script measures, for each form,
  dev_eps = max_{p <= 997} |c_p - 2 cos(R log p)|          (R the spectral parameter, their eps)
  dev_any = min over t in [0, 60] of max_{p <= 97} |c_p - 2 cos(t log p)|   (any Eisenstein parameter t)
  max |c_p|, p <= 997 (Ramanujan, which HY assume)
Input: a JSONL export with maass_label, spectral_parameter, symmetry, coefficients (a_1..a_1000).
Usage: python3 -I gl1_glue_lmfdb.py <maass_l1.jsonl>
"""
import json
import math
import sys


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


P = primes(997)
P97 = [p for p in P if p <= 97]
rows = [json.loads(l) for l in open(sys.argv[1])]
print("form           R            odd  dev_eps(p<=997)  dev_any(t in [0,60], p<=97)  best t   max|c_p|")
worst_any = 10.0
for r in rows:
    R = float(r["spectral_parameter"])
    a = [float(x) for x in r["coefficients"]]
    c = {p: a[p - 1] for p in P}
    dev_eps = max(abs(c[p] - 2 * math.cos(R * math.log(p))) for p in P)
    best, bt = 1e9, None
    steps = 60000
    for k in range(steps + 1):
        t = 60.0 * k / steps
        d = 0.0
        for p in P97:
            e = abs(c[p] - 2 * math.cos(t * math.log(p)))
            if e > d:
                d = e
                if d >= best:
                    break
        if d < best:
            best, bt = d, t
    worst_any = min(worst_any, best)
    mx = max(abs(c[p]) for p in P)
    print(f"{r['maass_label']:<12} {R:12.6f}  {'yes' if r['symmetry'] == 1 else 'no ':<4} {dev_eps:14.6f}  {best:26.6f}  {bt:8.4f}  {mx:8.5f}")
print(f"forms: {len(rows)}; smallest dev_any over all forms: {worst_any:.6f}")
