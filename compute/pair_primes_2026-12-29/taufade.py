"""The near-prime link in Ramanujan's tau, by p range: does it fade like 1/sqrt(p)?
Usage: python3 -I taufade.py tau.txt   (tau.txt from tau.gp: lines "p cos(theta_p)")

a(p) = 2 cos(theta_p), the same normalisation as the table waves. For neighbouring primes p < q, C11 = mean a(p) a(q) and
sqrt(p) C11 by p range; then, for p < 1000, C11 binned by 5.5 log(q/p) over pairs q - p <= 60 (5.5 = (k - 1)/2 at k = 12, the
size of tau's archimedean shifts, which are real: tau has no imaginary clock rate at the infinite place)."""
import math, sys

P, A = [], []
for line in open(sys.argv[1]):
    s = line.split(None, 1)
    if len(s) == 2:
        P.append(int(s[0]))
        A.append(2 * float(s[1].replace(" ", "")))  # PARI may print exponents as "9.55 E-6"
print(f"tau: {len(P)} primes up to {P[-1]}")
print("neighbouring primes, C11 and sqrt(p) C11 by p range:")
edges = [2, 300, 1000, 3000, 10 ** 4, 3 * 10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6, 5 * 10 ** 6]
for lo, hi in zip(edges, edges[1:]):
    s = n = 0
    sp = 0.0
    for i in range(len(P) - 1):
        if lo <= P[i] < hi:
            s += A[i] * A[i + 1]
            n += 1
            sp += math.sqrt(P[i])
    if n:
        m, se, rp = s / n, 1 / math.sqrt(n), sp / n
        print(f"  [{lo:>8},{hi:>8})  C11 {m:+.5f} +-{se:.5f} (n={n:6d})   sqrt(p) C11 {m * rp:+.3f} +-{se * rp:.3f}")
print("p < 1000, pairs q - p <= 60, by 5.5 log(q/p):")
bins = [0, .25, .5, 1, 1.5, 2, 3, 4, 6, 8, 12, 1e9]
acc = [[0.0, 0] for _ in bins[:-1]]
for i, p in enumerate(P):
    if p >= 1000:
        break
    for j in range(i + 1, len(P)):
        if P[j] - p > 60:
            break
        x = 5.5 * math.log(P[j] / p)
        for b in range(len(bins) - 1):
            if bins[b] <= x < bins[b + 1]:
                acc[b][0] += A[i] * A[j]
                acc[b][1] += 1
                break
for b in range(len(bins) - 1):
    s, n = acc[b]
    if n > 30:
        print(f"  [{bins[b]:5.3g},{bins[b + 1]:5.3g})  C11 {s / n:+.4f} +-{1 / math.sqrt(n):.4f} (n={n})")
