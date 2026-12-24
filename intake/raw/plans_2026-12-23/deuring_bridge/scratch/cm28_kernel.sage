# Quick test: the CM curves of discriminant -7 and -28, their 2-isogenies, and the kernel of sqrt(-7) (a 7-isogeny to the -7 twist).
for (a4, a6) in [(-35, -98), (-595, -5586), (-595, 5586)]:
    E = EllipticCurve(QQ, [a4, a6])
    print("y^2 = x^3 + %s x + %s" % (a4, a6), "j =", E.j_invariant(), "disc", E.discriminant().factor())
E7 = EllipticCurve(QQ, [-35, -98])
E28 = [EllipticCurve(QQ, [-595, s * 5586]) for s in (1, -1) if EllipticCurve(QQ, [-595, s * 5586]).j_invariant() == 16581375]
print("2-torsion of E7:", E7.two_division_polynomial().factor())
for phi in E7.isogenies_prime_degree(2):
    print("E7 2-isogeny codomain j =", phi.codomain().j_invariant(), "kernel poly", phi.kernel_polynomial())
for E in [E7] + E28:
    for phi in E.isogenies_prime_degree(7):
        C = phi.codomain()
        tw = E.quadratic_twist(-7)
        print("j =", E.j_invariant(), "7-isogeny kernel poly", phi.kernel_polynomial(), "codomain ~ twist(-7):", C.is_isomorphic(tw), "codomain short model", C.short_weierstrass_model().ainvs())
