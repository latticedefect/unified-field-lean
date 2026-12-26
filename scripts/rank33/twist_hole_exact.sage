"""twist_hole_exact.sage: job D step 3 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md, exactly over Q for sample holes.

For a hole v (coset of 2L with q = 1, minimum 10, from twists.json "holes"): P = P_v over Q(T) by the group law; the line
y = lam x + mu through -P whose residual pair R, R' is integral (lam = l/d, x(P) = A/d^2, d^2 | l^2 + a1 d l - A, solved in
the number fields Q[T]/(d_i) and lifted mod d_i^2); s1 = x_R + x_R', s2 = x_R x_R', delta = s1^2 - 4 s2 = c f g^2.
The twist point W = R - R' has x(W) = alpha^2/delta - a1^2/4 - a2 - s1, alpha = lam s1 + 2 mu + a1 s1/2 + a3, and
Delta(x(W)) = c f k^2; on E^{cf}: V^2 = U^3 + b2 cf U^2 + 8 b4 (cf)^2 U + 16 b6 (cf)^3 it is (U, V) = (4 cf x(W), 4 (cf)^2 k).
Checks: f agrees with the mod-p branch quadratic of twist_bisections.sage; W.O = 0 and W meets the identity component at
both roots of f, so its Shioda height on E^{cf} (chi = 3) is 6; whether the conic u^2 = c f(T) has a rational point (then
Q(T)(sqrt(cf)) = Q(s) and the base change is over a rational function field); the Neron-Tate height of W at one T0.

Usage: sage twist_hole_exact.sage sections_json twists_json n_holes
"""
import sys, json, itertools
spath, tpath, nh = sys.argv[1], sys.argv[2], int(sys.argv[3])
J = json.load(open(spath)); TJ = json.load(open(tpath))
R.<T> = QQ[]
K = R.fraction_field()
L = 466548*T^2 - 828066*T + 32416
pp = -478380*T^2 - 1076788*T + 103008
qq = 82612*T^2 - 180205*T + 81622
D = -26666192028*T^4 - 91335649060*T^3 + 11566653808*T^2 + 239872553168*T - 53374213248
Ee = -47423161625*T^4 + 118525002574*T^3 - 104259187849*T^2 + 76235905664*T - 24372268764
B = pp*Ee + qq*D + pp*qq*(L - pp - qq)
a1, a2, a3, a4 = L, D + Ee, B, D*Ee
EK = EllipticCurve(K, [a1, a2, a3, a4, 0])
b2 = a1^2 + 4*a2; b4 = a1*a3 + 2*a4; b6 = a3^2
Dl = lambda x: (L*x + B)^2 + 4*x*(x + D)*(x + Ee)
PB = [EK(K(R([QQ(c) for c in s["x"]])), K(R([QQ(c) for c in s["y"]]))) for s in J["lattice"]["basis_sections"]]
Tl = matrix(ZZ, TJ["lll_transform"])
ph = TJ["hole_branch_mod_p"]["p"]
results = []
for hrec in TJ["holes"][:nh]:
    v = vector(ZZ, hrec["vec_lll"]); w = Tl*v
    P = sum((int(c)*Q for c, Q in zip(w, PB) if c), EK(0))
    xP, yP = P[0], P[1]
    A = R(xP.numerator()); d2 = R(xP.denominator())
    assert d2.is_square(); d = d2.sqrt()
    if d.degree() != 3:
        print("hole", hrec["coset"], ": P meets O at T = oo, skipped"); continue
    d = d/d.leading_coefficient()
    A = R(xP*d^2)
    yneg = -yP - a1*xP - a3
    roots = []
    for g, e in d.factor():
        assert e == 1
        if g.degree() == 1:
            Fg = QQ; ev = lambda h, g=g: h(-g[0]/g[1]); back = lambda z: R(z)
        else:
            Fg = NumberField(g, 'a'); a_ = Fg.gen(); ev = lambda h, a_=a_: h(a_); back = lambda z: R(z.polynomial().list())
        Ab = ev(A)
        assert Ab.is_square()
        r0 = Ab.sqrt()
        gc = d // g
        sols = []
        for sgn in [1, -1]:
            l0 = back(sgn*r0) % g
            q_, r_ = (A - l0^2).quo_rem(g); assert r_ == 0
            l1 = back((ev(q_) - ev(a1*gc*l0))/ev(2*l0)) % g
            sols.append((l0 + g*l1) % g^2)
        roots.append((g^2, sols))
    found = []
    for choice in itertools.product(*[r_[1] for r_ in roots]):
        l = CRT(list(choice), [r_[0] for r_ in roots])
        lam = K(l)/K(d); mu = yneg - lam*xP
        s1 = lam^2 + a1*lam - a2 - xP; s2 = (mu^2 + a3*mu)/xP
        if s1.denominator() == 1 and s2.denominator() == 1 and R(s1).degree() <= 4 and R(s2).degree() <= 8:
            found.append((lam, mu, R(s1), R(s2)))
    assert len(found) == 1
    lam, mu, s1, s2 = found[0]
    delta = s1^2 - 4*s2
    sq = delta.squarefree_decomposition()
    f = R(sq.unit()); g = R(1)
    for h_, e in sq:
        f *= h_^(e % 2); g *= h_^(e // 2)
    assert f.degree() in (1, 2) and 8 - 2*g.degree() == 2
    c = f.leading_coefficient(); f1 = f/c
    # compare with the mod-p branch quadratic (as a form up to scalar)
    Fp = GF(ph); fl = [Fp(a) for a in (f1.list() + [0, 0, 0])[:3]]
    lead = [a for a in fl if a != 0][0]
    agree = tuple(int(a/lead) for a in fl) == tuple(hrec["f_mod_p"])
    alpha = lam*s1 + 2*mu + a1*s1/2 + a3
    xW = alpha^2/K(delta) - a1^2/4 - a2 - K(s1)
    q = Dl(xW)/K(f)
    num, den = R(q.numerator()), R(q.denominator())
    assert den.is_square()
    cq = num.leading_coefficient()
    assert (num/cq).is_square()
    k = (num/cq).sqrt()/den.sqrt()          # Delta(xW) = cq f k^2
    cf = cq*f
    U = 4*cf*xW; V = 4*cf^2*k
    Ef = EllipticCurve(K, [0, K(b2*cf), 0, K(8*b4*cf^2), K(16*b6*cf^3)])
    assert Ef.is_on_curve(U, V)
    Un, Ud = R(U.numerator()), R(U.denominator())
    WO = QQ(Ud.degree())/2 + max(0, Un.degree() - Ud.degree() - 6)/QQ(2)
    noncomp = sum(1 for r in f.roots(QQbar, multiplicities=False) if U.numerator()(r) == 0)
    if f.degree() == 1 and Un.degree() < 6:
        noncomp += 1                          # the root of f at oo
    height = 6 + 2*WO - noncomp
    cls = ZZ(cq.numerator()*cq.denominator()).squarefree_part()
    # conic u^2 = cq f(T) as a ternary form: u^2 - cq (f2 T^2 + f1 T Z + f0 Z^2)
    f0, f1c, f2 = (f.list() + [0, 0, 0])[:3]
    Pz.<u, t, z> = QQ[]
    C = Conic(u^2 - cq*(f2*t^2 + f1c*t*z + f0*z^2))
    hasQ = C.has_rational_point()
    print("hole %d: f = %s, square class %d; agrees with mod-p f: %s; W.O = %s, non-identity components %d, height %s;"
          " conic has a rational point: %s" % (hrec["coset"], f1, cls, agree, WO, noncomp, height, hasQ), flush=True)
    results.append({"coset": hrec["coset"], "f": [str(a) for a in (f.list() + [0, 0, 0])[:3]], "c": str(cq),
                    "square_class": int(cls), "agrees_mod_p": bool(agree), "W_dot_O": str(WO),
                    "height_on_twist": str(height), "conic_has_rational_point": bool(hasQ),
                    "W": {"U": str(U), "V": str(V)}})
TJ["holes_exact_sample"] = results
s_out = json.dumps(TJ, indent=1, default=lambda o: int(o) if o in ZZ else float(o))
open(tpath, "w").write(s_out)
