"""Quick test: Hartnoll-Yang 2502.02661 eq. 88 (Kesten-McKay over the level-one waves at fixed p) against the moments that
RH.HeckeAngleLaw proves for the same measure: int chi_k dmu_p = p^{-k/2} (k even), 0 (k odd), chi_k = U_k(x/2), x = c_p
(plancherel_moment_pow; the measure is HY's (88) by plancherel_eq_kestenMcKay). Averages over all LMFDB level-one
weight-0 Maass forms (maass_rigor), cumulatively in R. HY's (88) is a limit law (Sarnak; Conrey-Duke-Farmer), so the
finite averages should drift toward the Lean values.
Usage: python3 -I kesten_mckay_lmfdb.py <maass_l1_ap.csv>
"""
import csv
import sys


def U(k, x):  # Chebyshev U_k(x/2) = chi_k at x = 2 cos th
    a, b = 1.0, x
    if k == 0:
        return a
    for _ in range(k - 1):
        a, b = b, x * b - a
    return b


rows = list(csv.DictReader(open(sys.argv[1])))
print(f"forms: {len(rows)}, R from {float(rows[0]['spectral_parameter']):.3f} to {float(rows[-1]['spectral_parameter']):.3f}")
for p, col in [(2, "a2"), (3, "a3"), (5, "a5"), (7, "a7")]:
    xs = [float(r[col]) for r in rows]
    print(f"p = {p}:  max |c_p| = {max(abs(x) for x in xs):.5f}")
    for N in (100, 500, len(rows)):
        sub = xs[:N]
        line = f"   first {N:>4} forms:"
        for k in (1, 2, 3, 4, 6):
            m = sum(U(k, x) for x in sub) / N
            lean = p ** (-k / 2) if k % 2 == 0 else 0.0
            line += f"  <chi_{k}> = {m:+.4f} (Lean {lean:.4f})"
        print(line)
