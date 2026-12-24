#!/usr/bin/env python3
"""Quick test, not a receipt: which degrees d does the bookkeeping of hexagon:2612.03876v1 admit, and where do its fives
come from. The constraints are my reading of the paper's own inequalities, with its numbers written as functions of
  d  the degree (dimension of R^d, Y = N^d, r_n = n^(1/d)/N^2),
  k  the short-interval exponent theta = 1 - 1/k (the paper: k = 5, primes in (x, x + x^(4/5)]),
  w  the weight exponent (||mu||_w = int r^(-w) d|mu|, ||z|| = sum |z_n| n^(-w/d); the paper: w = 15),
  a, b  the block: N^a primes just above N^b with coefficient -1 (the paper: 9, 16).
Lemma 2.1, r >= R: the bound is r^(2w - d - d/k) N^(-2d/k) times int v^(d-w) (1+v)^(-(d-1)/2) dv.
  C1  the integral converges:            w > (d + 3)/2
  C0  the bound does not depend on r:    w = d (1 + 1/k)/2          (the paper: 2*15 - 25 - 5 = 0)
Lemma 2.2, third inequality: p^(-theta) p^(w/d) -> 0:
  C2  w/d < theta
Lemma 6.1 (primes in short intervals when zeta has no zero right of 1/2): the second difference h^2/4 must beat the
error x^(1 + s) of the line moved to Re = s, any s > 1/2 (the paper: s = 11/20, x^(31/20) against h^2 = x^(32/20)):
  C3  2 theta > 3/2, that is theta > 3/4
Section 3 and Proposition 5.2: the zeros sit at Re = a/b, inside the region the series controls:
  C4  1/2 < a/b < w/d;   C5  2b > d (pq > Y for p, q in the block);   C6  b < d, a < b theta (the block lies below Y and exists)
Conveniences of the written proof, not needed by the analysis:
  E1  w an integer;   E2  d odd (the sphere's Fourier transform has the polynomial amplitude (1 - u^2)^((d-3)/2))
Run: /usr/bin/python3 fives.py > fives.out"""
from fractions import Fraction as F

print("C3: theta = 1 - 1/k > 3/4 first holds at k =", next(k for k in range(2, 50) if 1 - F(1, k) > F(3, 4)),
      "(k = 4 gives exactly 3/4)")
print()
print("k   theta  w/d    degrees d <= 60 with C0-C2 (some block a/b existing), then with E1, then with E1 and E2")
for k in range(4, 9):
    th = 1 - F(1, k)
    ok, okint, okodd = [], [], []
    for d in range(2, 61):
        w = F(d) * (1 + F(1, k)) / 2
        if not (w > F(d + 3, 2) and w / d < th):
            continue
        ok.append(d)
        if w.denominator == 1:
            okint.append(d)
            if d % 2 == 1:
                okodd.append(d)
    flag = "" if th > F(3, 4) else "   (fails C3)"
    print(f"{k}   {th}    {(1 + F(1, k)) / 2}    d > {3 * k}: {ok[0] if ok else '-'}..60 | {okint} | {okodd}{flag}")
print()
print("the paper's block a, b = 9, 16 at k = 5: C4 1/2 < 9/16 < 3/5:", F(1, 2) < F(9, 16) < F(3, 5),
      "; C5, C6 16 < d < 32; a < b theta:", 9 < 16 * F(4, 5))
k = 5
cands = [d for d in range(17, 32) if (F(d) * F(3, 5)).denominator == 1 and F(d) * F(3, 5) > F(d + 3, 2)]
print("degrees with 16 < d < 32, w = 3d/5 an integer, C1:", cands, "; odd among them:", [d for d in cands if d % 2])
print()
print("the paper's exponents as functions of d at k = 5, at d = 25, 30, 35:")
for d in (25, 30, 35):
    w = F(3 * d, 5)
    print(f"  d = {d}: w = {w}, n^(-w/d) = n^(-3/5), Lemma 2.1 norm N^(-(2w - d)) = N^(-{2 * w - d}), "
          f"(d - 2) w/d = {F(d - 2) * w / d} (the weight of p^(d-1) over p), sum_p p^(-{w}), "
          f"gamma factor Gamma({F(d, 2)} s)")

# ---- second part (2026-12-24): every exponent inequality of the paper, as a function of (d, w), at k = 5 and with
# its block a, b = 9, 16 and its box 11/20 <= sigma <= 23/40. Question: does the construction need 5 | d (the degrees
# whose generic local factor 1 - X^d carries the fifth roots of unity)? Same reading as above; not a receipt.
def check(d, w):
    d, w = F(d), F(w)
    lo, hi, k = F(11, 20), F(23, 40), 5
    e = 2 * w - d - d / k                                   # Lemma 2.1, r >= R: power of r
    sump = F(1, 2 ** int(w)) * (1 + F(2, int(w) - 1)) if w.denominator == 1 else None   # the paper's bound on sum_p p^(-w)
    tests = {
        "L2.1 integral, r<R":      (d - 1 - w) - (d - 1) / 2 < -1,
        "L2.1 integral, r>=R":     (d - w) - (d - 1) / 2 < -1,
        "L2.1 norm -> 0":          2 * w - d > 0 and e <= 0,
        "L2.2 sup_p":              w / d < 1 - F(1, k),
        "S3 ||v|| -> 0":           9 - 16 * w / d < 0,
        "S3 p^(d-1) weight":       (d - 2) * w / d >= 13,
        "L5.1 d*sigma < w":        d * hi < w,
        "L5.1 error 1":            d * (1 - 2 * lo) < 0,
        "L5.1 error 2":            w - d / k - d * lo < 0,
        "P5.2 pq > Y":             2 * 16 > d,
        "P5.2 block below Y":      16 < d,
        "P5.2 k-sum":              d * (1 - hi) > 1,
        "P5.2 main error":         2 * d * (1 - 2 * lo) + 9 - 16 * (1 - lo) < 0,
        "P5.2 tails":              1 - d * lo < 0 and 9 - 16 * lo + (d - 16) / d * (1 - d * lo) < 0,
    }
    bad = [n for n, ok in tests.items() if not ok]
    return bad, e

print()
print("every exponent inequality at k = 5, block 9/16, box [11/20, 23/40]:")
print("  d    w      5|d   w integer  d odd   result")
for d, w in [(25, 15), (27, 16), (29, 17), (31, 18), (23, F(69, 5)), (21, F(63, 5)), (17, F(51, 5)),
             (24, 14), (26, 15), (28, 16), (30, 18), (20, 12), (35, 21), (16, 9), (15, 9)]:
    bad, e = check(d, w)
    print(f"  {d:<4} {str(F(w)):<6} {str(d % 5 == 0):<5} {str(F(w).denominator == 1):<10} {str(d % 2 == 1):<7} "
          + ("all hold" if not bad else "fails: " + "; ".join(bad)))
print()
print("sanity, the paper's printed exponents at d = 25, w = 15: 25 - 50*(11/20) =", 25 - 50 * F(11, 20),
      "; 10 - 25*(11/20) =", 10 - 25 * F(11, 20), "; 43 - 84*(11/20) =", 43 - 84 * F(11, 20))
