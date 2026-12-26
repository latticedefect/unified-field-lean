"""z8_conditions.sage: points on the Z/8 family after base change (torsion-record search, intake/raw/plans_2026-12-26/
torsion_record/NOTES.md).  E_r: y^2 = x(x^2 + A x + B), A = 2(r^4 + 2r^2 - 1), B = (r^2 - 1)^4, rank 0 over Q(r).
A point with x = x0(r) exists over Q(r)(sqrt q) iff F = x0 (x0^2 + A x0 + B) = q h^2; when q has degree <= 2 and the
conic w^2 = q(r) has a rational point, r = r(t) is a base change of degree 2 with that point.  Two conditions q1, q2 whose
roots share one point give a genus-0 biquadratic cover, so a rank-2 family over Q(t); four distinct roots give genus 1.
Candidates x0 = c r^a (r-1)^b (r+1)^e (2r^2-1)^f (r^2+1)^g: the primes of the discriminant 16 B^2 (A^2 - 4B),
A^2 - 4B = 16 r^4 (2r^2 - 1), and r^2 + 1.
Usage: sage z8_conditions.sage C
"""
import sys, itertools
from fractions import Fraction
R.<r> = QQ[]
A = 2*(r^4 + 2*r^2 - 1); B = (r^2 - 1)^4
E = EllipticCurve(R.fraction_field(), [0, A, 0, B, 0])
for r0 in [3, 5/2]:
    Es = EllipticCurve(QQ, [0, A(r0), 0, B(r0), 0]); print("torsion at r =", r0, ":", Es.torsion_subgroup().invariants())
C = int(sys.argv[1]) if len(sys.argv) > 1 else 6
cs = sorted({QQ(u)/v for u in range(-C, C+1) for v in range(1, C+1) if u != 0})
facs = [r, r - 1, r + 1, 2*r^2 - 1, r^2 + 1]
rng = [range(0, 5), range(0, 5), range(0, 5), range(0, 3), range(0, 3)]
hits = {}
n = 0
for ex in itertools.product(*rng):
    m = prod(f^k for f, k in zip(facs, ex))
    for c in cs:
        x0 = c*m
        F = x0*(x0^2 + A*x0 + B)
        sq = F.squarefree_decomposition()
        q = F.leading_coefficient().squarefree_part() if False else None
        odd = prod([f for f, k in sq if k % 2 == 1], R(1))
        n += 1
        if odd.degree() > 2:
            continue
        # the square class of F: odd part times the leading constant's square class
        lc = F.leading_coefficient()/odd.leading_coefficient()
        k0 = QQ(lc.numerator()*lc.denominator()).squarefree_part()
        qq = k0*odd/odd.leading_coefficient()
        if qq.degree() == 0:
            continue           # a point of E itself (torsion, rank 0) or of a constant twist
        key = qq
        hits.setdefault(key, []).append((c, ex))
print("candidates tested:", n, " conditions found (distinct square classes q of degree 1 or 2):", len(hits))
good = []
for q, lst in hits.items():
    # does w^2 = q(r) have a rational point?
    if q.degree() == 1:
        ok = True
    else:
        a2, a1, a0 = q[2], q[1], q[0]
        ok = Conic(QQ, [a2, a1, a0, 0, 0, -1] if False else None) if False else None
        P2.<X,Y,Z> = QQ[]
        ok = Conic(a2*X^2 + a1*X*Z + a0*Z^2 - Y^2).has_rational_point()
    good.append((q, ok, lst[0], len(lst)))
for q, ok, ex, k in sorted(good, key=lambda g: (not g[1], g[0].degree(), str(g[0]))):
    print("  q = %-40s conic rational: %-5s  x0 = %s * r^%d (r-1)^%d (r+1)^%d (2r^2-1)^%d (r^2+1)^%d   (%d ways)" % (q, ok, ex[0], *ex[1], k))
roots = {}
for q, ok, ex, k in good:
    if ok:
        roots[q] = set(rr for rr, mult in q.roots(QQbar))
pairs = []
ql = [q for q in roots]
for i in range(len(ql)):
    for j in range(i+1, len(ql)):
        if roots[ql[i]] & roots[ql[j]] and ql[i] != ql[j]:
            pairs.append((ql[i], ql[j]))
print("pairs sharing a branch point (rank-2 families over Q(t)):", len(pairs))
for a, b in pairs[:40]:
    print("  ", a, " | ", b)
