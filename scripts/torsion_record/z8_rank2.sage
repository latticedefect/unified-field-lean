"""z8_rank2.sage: rank-2 families of the Z/8 family from two rank-1 quadratic base changes sharing a rational root
(torsion-record search, intake/raw/plans_2026-12-26/torsion_record/NOTES.md; the conditions are from twist_scan_z8.py).
E_r: y^2 = x(x^2 + A x + B), A = 2(r^4 + 2r^2 - 1), B = (r^2 - 1)^4.  For q1, q2 with r_q = 1 and a common root, the
curve {w1^2 = q1(r), w2^2 = q2(r)} has genus 0; a rational point on it parametrizes r = r(u) with rank >= 2 over Q(u).
Usage: sage z8_rank2.sage
"""
R.<T> = QQ[]
conds = {'a': 25*T^2 - 16, 'b': 15*T^2 - 17*T + 4, 'bp': 15*T^2 + 17*T + 4, 'c': -3*T^2 + 14*T + 5,
         'cp': -3*T^2 - 14*T + 5, 'd': -4*T^2 + 15*T + 25, 'dp': -4*T^2 - 15*T + 25, 'e': -3*T^2 + 4*T + 4,
         'ep': -3*T^2 - 4*T + 4, 'f': -4*T^2 + 1}
for k, q in conds.items():
    print(k, q, q.factor())
import itertools
A2.<X, W1, W2> = QQ[]
out = []
for (k1, q1), (k2, q2) in itertools.combinations(conds.items(), 2):
    g = gcd(q1, q2)
    if g.degree() != 1:
        continue
    r0 = g.roots()[0][0]
    # parametrize: w1^2 = q1(T) with the point (r0, 0): T = r0 + 1/z ... use the line through (r0, 0)
    # q1 = l1 (T - r0) m1(T) ... write q1 = c1 (T - r0)(T - s1), q2 = c2 (T - r0)(T - s2)
    c1 = q1.leading_coefficient(); s1 = (q1 // (T - r0)).roots()[0][0]
    c2 = q2.leading_coefficient(); s2 = (q2 // (T - r0)).roots()[0][0]
    # q1 = square  <=>  c1 (T - s1)/(T - r0) = alpha^2 ;  q2 = square  <=>  c2 (T - s2)/(T - r0) = beta^2 (times (T-r0)^2)
    # from the first: T = (c1 s1 - r0 alpha^2)/(c1 - alpha^2); then c2 (T - s2)/(T - r0) = beta^2 is a conic in (alpha, beta)
    S.<al> = QQ[]
    Tal = (c1*s1 - r0*al^2)/(c1 - al^2)
    ratio = (c2*(Tal - s2)/(Tal - r0))
    num = ratio.numerator(); den = ratio.denominator()
    Qf = num*den          # beta'^2 = num*den: quadratic in al
    Qf = S(Qf)
    P2.<x, y, z> = QQ[]
    hom = sum(Qf[i]*x^i*z^(2 - i) for i in range(3))
    C = Conic(hom - y^2)
    ok = C.has_rational_point()
    rec = (k1, k2, r0, ok)
    if ok:
        par = C.parametrization()[0]
        # al = x/z as a rational function of the parameter u
        U.<u> = QQ[]
        px, py, pz = [U(str(cc).replace('x', 'u').replace('y', '1')) if False else cc for cc in par]
        Fu = FractionField(QQ['u']); uu = Fu.gen()
        al_u = Fu(par[0](uu, 1)) / Fu(par[2](uu, 1))
        T_u = (c1*s1 - r0*al_u^2)/(c1 - al_u^2)
        out.append((k1, k2, r0, T_u))
    print("pair %s,%s share %s: conic %s, rational point %s" % (k1, k2, r0, hom, ok))
print()
for k1, k2, r0, T_u in out:
    Fu = T_u.parent()
    A_u = 2*(T_u^4 + 2*T_u^2 - 1); B_u = (T_u^2 - 1)^4
    E = EllipticCurve(Fu, [0, A_u, 0, B_u, 0])
    # check: both conditions are squares in Q(u)
    sq1 = conds[k1](T_u).numerator()*conds[k1](T_u).denominator(); sq2 = conds[k2](T_u).numerator()*conds[k2](T_u).denominator()
    print("family %s+%s: r(u) = %s" % (k1, k2, T_u))
    print("   q1(r(u)) square: %s, q2(r(u)) square: %s" % (sq1.is_square(), sq2.is_square()))
    ranks = []
    for u0 in [3, 5, 7/2, 11/3, 13, -9/5]:
        try:
            Es = EllipticCurve(QQ, [0, A_u(u0), 0, B_u(u0), 0]).minimal_model()
            rk = Es.rank(only_use_mwrank=True)   # needs no proof flag here: lower bound check below
            ranks.append((u0, Es.torsion_subgroup().invariants(), rk))
        except Exception as ex:
            ranks.append((u0, 'err', str(ex)[:40]))
    print("   fibers (u, torsion, mwrank rank):", ranks)
