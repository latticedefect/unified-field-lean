# Quick test, not a receipt.  Kasner epoch u <-> Legendre curve y^2 = x(x-1)(x+u), j = 256(u^2+u+1)^3/(u^2(u+1)^2)
# (RH.BilliardBound.kasner_cubic).  Which epochs are CM, where their BKL orbits go, and the curves of a few universes.
# Run: /usr/local/bin/sage bkl_cm_epochs.sage
R.<u> = QQ[]
J = lambda j: 256*(u^2+u+1)^3 - j*u^2*(u+1)^2
step = lambda x: x-1 if x-1 > 1 else 1/(x-1)
print("CM epochs (rational CM j >= 1728; j(-u) >= 1728 for u > 0, equality only at u = 1):")
for D, j in [(-4, 1728), (-8, 8000), (-12, 54000), (-16, 287496), (-28, 16581375)]:
    for f, e in J(j).factor():
        rts = [r for r in f.roots(AA, multiplicities=False) if r >= 1]
        if not rts: continue
        r = rts[0]
        if f.degree() == 1:
            x = QQ(r); seq = [x]
            while x != 1 and len(seq) < 10: x = step(x); seq.append(x)
            print(f"  D = {D}, j = {j}: u = {r} rational; orbit {seq} -> u - 1 = 0, the flat epoch kasner 0: the orbit ends")
        else:
            K.<a> = NumberField(f); cf = continued_fraction(RealField(400)(r))
            q = [cf.quotient(i) for i in range(1, 25)]
            print(f"  D = {D}, j = {j}: u = {f} = {RR(r):.10f}, field Q(sqrt({K.discriminant().squarefree_part()})), "
                  f"fundamental unit {K.units()[0]}, continued fraction digits {q[:12]} ...")
            per = [q[0], q[1]]; Mt = prod(matrix(ZZ, [[c, 1], [1, 0]]) for c in per); ev = max(Mt.charpoly().roots(AA, multiplicities=False))
            print(f"      one period {per}: matrix trace {Mt.trace()}, multiplier {ev.minpoly()} = {RR(ev):.6f}; fundamental unit^2 = {RR(max(abs(e) for e in K.units()[0].galois_conjugates(AA)))^2:.6f}")
print("\nThe golden universe u = phi (one epoch per era, period 1):")
phi = (1+sqrt(5))/2
print("  j(-phi) =", (256*(phi^2+phi+1)^3/(phi^2*(phi+1)^2)).simplify_full())
E = EllipticCurve_from_j(QQ(2048)).minimal_quadratic_twist()[0]
print("  a curve over Q with j = 2048, minimal twist:", E.a_invariants(), "conductor", E.conductor(), "Cremona", E.cremona_label(),
      "rank", E.rank(), "analytic rank", E.analytic_rank(), "torsion", E.torsion_order())
print("  is E_{-phi}: y^2 = x(x-1)(x+phi) over Q(sqrt5) a twist of it:", end=" ")
K.<s5> = QuadraticField(5); ph = (1+s5)/2; Ep = EllipticCurve(K, [0, ph-1, 0, -ph, 0])
print("j = 2048:", Ep.j_invariant() == 2048, "; twist parameter:", Ep.is_quadratic_twist(E.change_ring(K)))
print("\nSchwarzschild u = 1: y^2 = x(x-1)(x+1) = x^3 - x:", (E1 := EllipticCurve([-1, 0])).cremona_label(), "rank", E1.rank(), "CM", E1.has_cm(), E1.cm_discriminant(), "L(E,1) =", E1.lseries().L_ratio(), "* Omega")
print("\nHartnoll-Yang's gauged model at a prime level N: physical space = the class set of the maximal order of B(N, oo);")
print("its transfer matrix is the Brandt matrix; the alpha-states are the weight-2 newforms of level N.")
for N in [37, 389, 5077, 167]:
    B = BrandtModule(N); curves = cremona_curves([N]) if N < 500000 else []
    labs = [(C.cremona_label(), C.analytic_rank()) for C in curves if C.cremona_label().endswith('1')]
    print(f"  N = {N}: classes h = {B.dimension()}, elliptic curves of conductor N (label, analytic rank): {labs}")
B = BrandtModule(37); T2 = B.hecke_matrix(2); print("  N = 37: Brandt T2 eigenvalues", T2.charpoly().factor(), "  a_2 of 37a, 37b:", EllipticCurve('37a1').ap(2), EllipticCurve('37b1').ap(2))
