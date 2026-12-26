"""sections_lattice.sage: job A step 3 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md.

The Mordell-Weil lattice of the integral sections in sections.json["sections_integral"].

Fibers: the discriminant is 2^8 23^2 times an irreducible polynomial of degree 24, prime to c4, and the fiber at infinity is
smooth, so there are 24 fibers of type I1 and nothing else: the trivial lattice is U, there is no torsion and no fiber
contribution, and Shioda's pairing is <P, Q> = chi + P.O + Q.O - P.Q with chi = 2. For integral sections (P.O = 0):
<P, P> = 4, <P, Q> = 2 - P.Q, where
    P.Q = deg gcd(x_P - x_Q, y_P - y_Q) + min(4 - deg(x_P - x_Q), 6 - deg(y_P - y_Q))     (the last term is the point T = oo).
Cross-checks: P.Q + P.(-Q) = 4 for every pair, and P.Q = (P - Q).O by the group law on a sample.
Shioda-Tate: |disc NS| = det(trivial) det(MW lattice) / |tors|^2 = det(MW lattice), to be compared with 1152.

Usage: sage sections_lattice.sage json_path
"""
import sys, json, random, time

path = sys.argv[1]
J = json.load(open(path))

R.<T> = QQ[]
K = R.fraction_field()
L = 466548*T^2 - 828066*T + 32416
p_ = -478380*T^2 - 1076788*T + 103008
q_ = 82612*T^2 - 180205*T + 81622
D = -26666192028*T^4 - 91335649060*T^3 + 11566653808*T^2 + 239872553168*T - 53374213248
E_ = -47423161625*T^4 + 118525002574*T^3 - 104259187849*T^2 + 76235905664*T - 24372268764
B = p_*E_ + q_*D + p_*q_*(L - p_ - q_)
EK = EllipticCurve(K, [L, D + E_, B, D*E_, 0])

# fiber configuration
Disc = R(EK.discriminant()); c4 = R(EK.c4())
fac = Disc.factor()
fibers = []
for f, e in fac:
    fibers.append({"poly_degree": int(f.degree()), "ord_Delta": int(e), "ord_c4": int(c4.valuation(f)),
                   "type": ("I%d" % e) if c4.valuation(f) == 0 else "additive"})
fib_inf = {"ord_Delta_at_infinity": int(24 - Disc.degree())}
print("singular fibers:", fibers, fib_inf, flush=True)
assert all(fb["type"] == "I1" for fb in fibers) and Disc.degree() == 24

secs = [(R([QQ(c) for c in s["x"]]), R([QQ(c) for c in s["y"]])) for s in J["sections_integral"]]
n = len(secs)
print("integral sections (pairs +-P):", n, flush=True)

def deg(f):
    return -Infinity if f == 0 else f.degree()

def inter(P, Q):
    dx = P[0] - Q[0]; dy = P[1] - Q[1]
    g = gcd(dx, dy)
    inf = min(4 - deg(dx), 6 - deg(dy))
    return g.degree() + inf

def neg(P):
    return (P[0], -P[1] - L*P[0] - B)

t0 = time.time()
G = matrix(ZZ, n, n)
for i in range(n):
    G[i, i] = 4
    for j in range(i + 1, n):
        a = inter(secs[i], secs[j]); b = inter(secs[i], neg(secs[j]))
        assert a + b == 4, (i, j, a, b)
        G[i, j] = G[j, i] = 2 - a
print("Gram of all %d done, %.1f s; entries in" % (n, time.time() - t0), sorted(set(G.list())), flush=True)

# group-law cross-check on a sample of pairs: P.Q = (P - Q).O
def dotO(Pt):
    if Pt == EK(0):
        return Infinity
    x = Pt[0]; num = R(x.numerator()); den = R(x.denominator())
    return QQ(den.degree())/2 + max(0, num.degree() - den.degree() - 4)/QQ(2)
random.seed(int(1))
pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
sample = random.sample(pairs, int(min(60, len(pairs))))
ok = 0
for i, j in sample:
    P = EK(secs[i][0], secs[i][1]); Q = EK(secs[j][0], secs[j][1])
    if dotO(P - Q) == 2 - G[i, j]:
        ok += 1
    else:
        print("group-law mismatch at", i, j, dotO(P - Q), 2 - G[i, j])
print("group-law cross-check: %d / %d pairs agree" % (ok, len(sample)), flush=True)

rk = G.rank()
print("rank of the Gram of all integral sections:", rk, flush=True)

# a basis of 17 sections for the lattice they span: greedy, then swaps until every section has integral coordinates
idx = list(G.pivot_rows())
Gs = lambda S: G.matrix_from_rows_and_columns(S, S)
def coords(S):
    GS = Gs(S).change_ring(QQ)
    return GS.solve_right(G.matrix_from_rows_and_columns(S, list(range(n))).change_ring(QQ))
changed = True
while changed:
    changed = False
    C = coords(idx)
    for v in range(n):
        col = C.column(v)
        if all(c in ZZ for c in col):
            continue
        # swap in v for a basis vector whose coefficient has |c| < 1 and is nonzero: the index drops by |c|
        cand = [(abs(col[k]), k) for k in range(rk) if col[k] != 0 and abs(col[k]) < 1]
        if cand:
            c, k = min(cand)
            idx[k] = v; changed = True
            break
C = coords(idx)
integral = all(c in ZZ for c in C.list())
GB = Gs(idx)
det_span_sections = GB.det()
# the lattice spanned by all sections (in case no swap basis exists): HNF of the coordinates
den = lcm([c.denominator() for c in C.list()])
H = (den*C).transpose().change_ring(ZZ).echelon_form()
H = H.matrix_from_rows(range(rk))
U = H.change_ring(QQ)/den
Gspan = U*GB.change_ring(QQ)*U.transpose()
det_span = Gspan.det()
print("basis of %d sections: det %s; all sections integral in it: %s; det of the span of all: %s" %
      (len(idx), det_span_sections, integral, det_span), flush=True)
print("1152 check: det / 1152 =", QQ(det_span)/1152, flush=True)

Gp = pari(Gspan.change_ring(ZZ)) if all(c in ZZ for c in Gspan.list()) else None
info = {}
if Gp is not None:
    Tl = Gp.qflllgram()
    Tl = matrix(ZZ, Tl)
    Gred = Tl.transpose()*Gspan.change_ring(ZZ)*Tl
    mn = pari(Gred).qfminim(4, 0)
    nmin = int(mn[0])
    snf = Gspan.change_ring(ZZ).smith_form()[0].diagonal()
    theta = pari(Gred).qfrep(6, 1)       # counts of vectors of norm 2k (one of each +-v), k = 1..6
    info = {"lll_gram": [[int(c) for c in r] for r in Gred.rows()],
            "min_norm": int(pari(Gred).qfminim(0, 0)[1]) if False else int(min(Gred.diagonal())),
            "vectors_norm_le_4": nmin, "discriminant_group": [int(d) for d in snf if d != 1],
            "theta_pairs_norm_2_to_12": [int(c) for c in theta]}
    print("LLL Gram diagonal:", Gred.diagonal(), flush=True)
    print("qfminim(4): %d vectors of norm <= 4 (PARI counts +-v twice); found integral sections give %d" % (nmin, 2*n))
    print("pairs of vectors by norm 2,4,...,12:", info["theta_pairs_norm_2_to_12"])
    print("discriminant group (Smith form, nontrivial):", info["discriminant_group"], flush=True)
    aut = pari(Gred).qfauto()
    info["automorphism_group_order"] = int(aut[0])
    print("order of the automorphism group of the lattice (PARI qfauto):", int(aut[0]), flush=True)

# saturation without the record's 1152: the MW lattice is even, integral, with every nonzero vector of norm >= 4 (no
# torsion, <P, P> = 4 + 2 P.O).  An overlattice MW of the span would correspond to a nontrivial isotropic subgroup of the
# discriminant group, which (cyclic here) contains the subgroup of order 2 or of order 3; so it suffices that both of those
# overlattices contain vectors of norm 2.
sat = {}
if integral:
    GBq = GB.change_ring(QQ)
    Dm, Um, Vm = GB.smith_form()
    ords = [Dm[i, i] for i in range(rk) if Dm[i, i] != 1]
    print("discriminant group of the span:", ords, flush=True)
    if len(ords) == 1:
        N = ords[0]; kk = [i for i in range(rk) if Dm[i, i] == N][0]
        gdual = Vm.column(kk)/N
        assert all(c in ZZ for c in GB*gdual)
        for ell in prime_divisors(N):
            if N % ell^2:
                continue
            h = (N/ell)*gdual
            Bm = matrix(QQ, list(identity_matrix(QQ, rk).rows()) + [h])
            dn = lcm([c.denominator() for c in Bm.list()])
            Hm = (dn*Bm).change_ring(ZZ).echelon_form().matrix_from_rows(range(rk))/dn
            Gm = (Hm*GBq*Hm.transpose()).change_ring(ZZ)
            n2 = int(pari(Gm).qfminim(2)[0])//2
            sat[str(ell)] = {"overlattice_det": int(Gm.det()), "even": bool(all(Gm[i, i] % 2 == 0 for i in range(rk))),
                             "pairs_of_norm_2": n2}
            print("index-%d overlattice: det %d, %d pairs of norm-2 vectors -> %s" %
                  (ell, Gm.det(), n2, "excluded" if n2 > 0 else "NOT excluded"), flush=True)
        sat["saturated"] = all(v["pairs_of_norm_2"] > 0 for v in sat.values())
info["saturation"] = sat

# every norm-4 vector of the lattice is an integral section (P.O = 0); those the F_p search did not lift are made by the
# group law from the basis and appended to sections_integral (a second run then has the complete list)
added = 0
if integral:
    mv = matrix(ZZ, pari(GB.change_ring(ZZ)).qfminim(4)[2])
    vecs = mv.columns()
    known = set()
    for v in range(n):
        col = tuple(int(c) for c in C.column(v))
        known.add(col); known.add(tuple(-c for c in col))
    missing = [v for v in vecs if tuple(v) not in known and v*GB*v == 4]
    print("norm-4 vectors not among the lifted sections (one of each +-v):", len(missing), flush=True)
    Pb = [EK(secs[i][0], secs[i][1]) for i in idx]
    for v in missing:
        S = sum((int(c)*P for c, P in zip(v, Pb)), EK(0))
        x = S[0]; y = S[1]
        assert x.denominator() == 1 and y.denominator() == 1
        X = R(x.numerator()); Y = R(y.numerator())
        assert X.degree() <= 4 and Y.degree() <= 6 and Y^2 + (L*X + B)*Y == X*(X + D)*(X + E_)
        dens = sorted(set(ZZ(c.denominator()) for c in X.list() + Y.list()))
        print("  made by the group law: coords %s; denominators of its coefficients %s" % (list(v), dens), flush=True)
        J["sections_integral"].append({"x": [str(c) for c in (X.list() + [0]*5)[:5]],
                                       "y": [str(c) for c in (Y.list() + [0]*7)[:7]], "source": "group law"})
        added += 1

J["fibers"] = {"finite": fibers, "infinity": fib_inf, "trivial_lattice": "U", "torsion": "trivial",
               "note": "24 fibers I1 over Qbar (Delta = 2^8 23^2 * irreducible of degree 24); no reducible fibers"}
J["lattice"] = {"n_integral_pairs": n, "rank": int(rk), "basis_indices": [int(i) for i in idx],
                "basis_gram": [[int(c) for c in r] for r in GB.rows()], "det_basis": int(det_span_sections),
                "basis_sections": [J["sections_integral"][i] for i in idx],
                "det_span": str(det_span), "det_over_1152": str(QQ(det_span)/1152),
                "group_law_check": "%d/%d" % (ok, len(sample)), "gram_entries": sorted(int(c) for c in set(G.list())),
                **info}
s_out = json.dumps(J, indent=1, default=lambda o: int(o) if o in ZZ else (str(o) if o in QQ else float(o))); open(path, "w").write(s_out)
