"""twist_rank.sage: job D step 3 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md (lower bounds for r_f).

For every square class (c, f) in twists.json that carries points (the polynomial-x points of twist_lift.sage, the hole
points of twist_hole_exact.sage), the Shioda height pairing on the twist E^{cf}: V^2 = U^3 + b2 cf U^2 + 8 b4 (cf)^2 U
+ 16 b6 (cf)^3 over Q(T) (chi = 3; fibers: the 24 I1 of E and I0* at the two roots of f, when f is prime to Delta_E):
    h(W) = 6 + 2 W.O - #{roots r of f : W passes through the singular point U = V = 0 at r}   (D4: contribution 1),
    <W1, W2> = (h(W1 + W2) - h(W1) - h(W2))/2   (the group law over Q(T)),
W.O from the denominator and the degree of U (weight 6).  The rank of the Gram is a lower bound for r_f.

Also: every hole bisection C = P_v + O - F has a rational point.  For a section P, C.P = 4 + 2 P.O - <P_v, P> is
congruent to <P_v, P> mod 2, so C carries a 0-cycle of odd degree (Springer: a conic with one has a rational point) unless
v is in the radical of <,> mod 2 on L/2L; the radical is computed and its q checked to be 0 (so it is not a hole).  Hence
Q(C) = Q(T)(sqrt f) = Q(s) for every hole: the base change s^2 = f(T) is over a rational function field.

Usage: sage twist_rank.sage twists_json sections_json
"""
import sys, json
from collections import defaultdict
tpath = sys.argv[1]
TJ = json.load(open(tpath))
SJ = json.load(open(sys.argv[2]))
G2 = matrix(GF(2), matrix(ZZ, SJ["lattice"]["basis_gram"]))
rad = G2.kernel().basis()
GBz = matrix(ZZ, SJ["lattice"]["basis_gram"])
rad_q = [int((vector(ZZ, [int(c) for c in r])*GBz*vector(ZZ, [int(c) for c in r])/2) % 2) for r in rad]
print("radical of <,> mod 2 on L/2L: dimension %d, q = %s" % (len(rad), rad_q), flush=True)
R.<T> = QQ[]
K = R.fraction_field()
L = 466548*T^2 - 828066*T + 32416
pp = -478380*T^2 - 1076788*T + 103008
qq = 82612*T^2 - 180205*T + 81622
D = -26666192028*T^4 - 91335649060*T^3 + 11566653808*T^2 + 239872553168*T - 53374213248
Ee = -47423161625*T^4 + 118525002574*T^3 - 104259187849*T^2 + 76235905664*T - 24372268764
B = pp*Ee + qq*D + pp*qq*(L - pp - qq)
a1, a2, a3, a4 = L, D + Ee, B, D*Ee
b2 = a1^2 + 4*a2; b4 = a1*a3 + 2*a4; b6 = a3^2
DeltaE = R(EllipticCurve(K, [a1, a2, a3, a4, 0]).discriminant())

def sqclass(cf):
    f = R(cf)
    den = lcm([c.denominator() for c in f.list()])
    fz = f*den; cont = gcd([ZZ(c) for c in fz.list()])
    f1 = fz/cont
    if f1.leading_coefficient() < 0:
        f1 = -f1; cont = -cont
    c = QQ(cont)/den
    return (int(ZZ(c.numerator()*c.denominator()).squarefree_part()), tuple(int(a) for a in (f1.list() + [0]*3)[:3]))

pts = defaultdict(list)          # class -> list of (cf, U, V, source)
for rec in TJ.get("polynomial_x_search", {}).get("classes", []):
    for pt in rec["points"]:
        x = R([QQ(c) for c in pt["x"]]); f = R([QQ(c) for c in pt["f"]]); h = R([QQ(c) for c in pt["h"]])
        cf = f                                   # Delta(x) = f h^2: the twist by f itself
        pts[sqclass(cf)].append((cf, 4*cf*x, 4*cf^2*h, "polynomial x"))
for rec in TJ.get("holes_exact_sample", []):
    cf = R([QQ(c) for c in rec["f"]])*QQ(rec["c"])
    pts[sqclass(cf)].append((cf, K(rec["W"]["U"]), K(rec["W"]["V"]), "hole %d" % rec["coset"]))

def height(Ef, W, cf):
    if W == Ef(0):
        return QQ(0)
    U = W[0]; num = R(U.numerator()); den = R(U.denominator())
    WO = QQ(den.degree())/2 + max(0, num.degree() - den.degree() - 6)/QQ(2)
    contr = 0
    for r in cf.roots(QQbar, multiplicities=False):
        if den(r) != 0 and num(r) == 0:
            contr += 1
    if cf.degree() == 1 and den.degree() == 0 and num.degree() < 6:
        contr += 1                                # the root of cf at T = oo
    return 6 + 2*WO - contr

out = []
for cls, lst in pts.items():
    cf0 = lst[0][0]
    Ef = EllipticCurve(K, [0, K(b2*cf0), 0, K(8*b4*cf0^2), K(16*b6*cf0^3)])
    W = []
    for cf, U, V, src in lst:
        u2 = QQ(cf.leading_coefficient()/cf0.leading_coefficient())    # cf = u2 cf0 with u2 a square
        u = u2.sqrt()
        W.append(Ef(K(U)/u2, K(V)/(u2*u)))
    n = len(W)
    hs = [height(Ef, w, cf0) for w in W]
    G = matrix(QQ, n, n)
    for i in range(n):
        G[i, i] = hs[i]
        for j in range(i + 1, n):
            G[i, j] = G[j, i] = (height(Ef, W[i] + W[j], cf0) - hs[i] - hs[j])/2
    rk = G.rank()
    bad = gcd(R(cf0), DeltaE).degree() > 0
    out.append({"class": [cls[0], list(cls[1])], "points": n, "sources": [s for _, _, _, s in lst],
                "heights": [str(h) for h in hs], "gram": [[str(c) for c in r] for r in G.rows()], "rank_lower_bound": int(rk),
                "f_meets_singular_fiber": bool(bad)})
    print("class %s: %d points (%s), heights %s, rank of Gram %d" % (cls, n, ", ".join(s for _, _, _, s in lst), hs, rk),
          flush=True)
out.sort(key=lambda r: -r["rank_lower_bound"])
TJ["twist_ranks"] = {"classes": out, "max_rank_lower_bound": max([r["rank_lower_bound"] for r in out] + [0])}
TJ["conic_rationality"] = {"radical_dim": len(rad), "radical_q": rad_q,
                           "every_hole_conic_rational": bool(all(q == 0 for q in rad_q))}
s_out = json.dumps(TJ, indent=1, default=lambda o: int(o) if o in ZZ else float(o))
open(tpath, "w").write(s_out)
