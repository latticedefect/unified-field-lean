"""twist_bisections.sage: job D, steps 1 and 3 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md.

The hole code of the Mordell-Weil lattice L (job A) and the branch quadratic of every hole bisection, mod a large prime.

* Hole code: twist_holes.c (compiled to a temporary binary) enumerates L to norm 12 and returns, for each coset of 2L in L,
  q = <v,v>/2 mod 2 and the coset minimum, and for each hole (q = 1, minimum >= 10) one minimal vector.
* A hole v of norm N = 10 has P_v.O = (N - 4)/2 = 3 and gives the smooth rational bisection C = P_v + O - F (C^2 = -2,
  C.O = 0, C.F = 2); it is irreducible because the coset has no vector of norm <= 6. All vectors of the coset give translates
  of C by sections, so one branch quadratic f per coset.  C's two points R, R' (over Q(T)(sqrt f)) satisfy R + R' = P_v, so
  they are the residual pair of a line y = lam x + mu through -P_v.  With x(P_v) = A/d^2 (deg d = 3 after moving T = oo off
  P_v.O), lam = l/d with deg l <= 5 and d^2 | l^2 + a1 d l - A (Hensel at each factor of d, CRT); then
  s1 = x_R + x_R' = lam^2 + a1 lam - a2 - x_P, s2 = x_R x_R' = (mu^2 + a3 mu)/x_P are polynomials of degree <= 4, <= 8, and
  the discriminant s1^2 - 4 s2 = c f g^2 (binary forms of degree 8 = 2 + 2*3) gives the branch quadratic f.
* R - R' is a point of the quadratic twist E^f over Q(T), of height 6 there; holes with the same f lie in one subgroup of
  L/2L (the glue of E(K) over E(Q(T)) + E^f(Q(T))), so the number of holes sharing an f bounds r_f from below.

Usage: sage twist_bisections.sage sections_json twists_json [nholes]
"""
import sys, json, time, subprocess, os, tempfile
from collections import Counter, defaultdict

spath, tpath = sys.argv[1], sys.argv[2]
nmax = int(sys.argv[3]) if len(sys.argv) > 3 else None
J = json.load(open(spath))
here = os.path.dirname(os.path.abspath(sys.argv[0])) if not sys.argv[0].endswith('.py') else os.path.dirname(os.path.abspath(sys.argv[0]))

GB = matrix(ZZ, J["lattice"]["basis_gram"])
basis = J["lattice"]["basis_sections"]
Tl = matrix(ZZ, pari(GB).qflllgram())         # LLL basis b_k = sum_j Tl[j,k] P_j
Gl = Tl.transpose()*GB*Tl
assert Gl.det() == 1152

# ---- hole code (C enumerator) ----
src = os.path.join(os.path.dirname(os.path.abspath(spath)), "../../../../scripts/rank33/twist_holes.c")
src = os.path.normpath(src)
tmpd = tempfile.mkdtemp()
binp = os.path.join(tmpd, "twist_holes")
subprocess.check_call(["cc", "-O2", "-o", binp, src, "-lm"])
inp = "17\n" + "\n".join(" ".join(str(c) for c in r) for r in Gl.rows()) + "\n"
out = subprocess.run([binp, "12"], input=inp, capture_output=True, text=True, check=True).stdout
code = []
holes = []
for line in out.splitlines():
    if line.startswith("q="):
        a = dict(kv.split("=") for kv in line.split())
        code.append({"q": int(a["q"]), "coset_min": int(a["min"]), "cosets": int(a["cosets"])})
    elif line.startswith("hole"):
        t = line.split()
        holes.append({"coset": int(t[1]), "min": int(t[3]), "pairs": int(t[5]), "vec": [int(c) for c in t[7:]]})
os.remove(binp); os.rmdir(tmpd)
print("hole code:", code, flush=True)
print("holes (q = 1, coset minimum >= 10):", len(holes), Counter(h["min"] for h in holes), flush=True)
if nmax:
    holes = holes[:nmax]

# ---- the model and the basis over F_p(S), S = 1/(T - t0) ----
p = previous_prime(2^31 - 1)          # Singular (used by Sage for curves over F_p(S)) needs p < 2^31
F = GF(p)
RT.<T> = F[]
RS.<S> = F[]
KS = RS.fraction_field()
QT.<t> = QQ[]
L = 466548*t^2 - 828066*t + 32416
pp = -478380*t^2 - 1076788*t + 103008
qq = 82612*t^2 - 180205*t + 81622
D = -26666192028*t^4 - 91335649060*t^3 + 11566653808*t^2 + 239872553168*t - 53374213248
Ee = -47423161625*t^4 + 118525002574*t^3 - 104259187849*t^2 + 76235905664*t - 24372268764
B = pp*Ee + qq*D + pp*qq*(L - pp - qq)
ai = [L, D + Ee, B, D*Ee, QT(0)]
wt = [2, 4, 6, 8, 12]
t0 = F(1234567891011)

def toS(f, w):
    """S^w f(t0 + 1/S) for f in Q[t] of degree <= w (a binary form of degree w moved to the chart S = 1/(T - t0))."""
    fp = RT([F(c) for c in f.list()])
    return RS(sum(fp[k]*(t0*S + 1)^k*S^(w - k) for k in range(fp.degree() + 1))) if fp != 0 else RS(0)

A_S = [toS(a, w) for a, w in zip(ai, wt)]
ES = EllipticCurve(KS, [KS(a) for a in A_S])
assert ES.discriminant().numerator().degree() == 24
def secS(s):
    x = QT([QQ(c) for c in s["x"]]); y = QT([QQ(c) for c in s["y"]])
    return ES(KS(toS(x, 4)), KS(toS(y, 6)))
PB = [secS(s) for s in basis]
Pl = []                                       # LLL basis as points
for k in range(17):
    Pk = ES(0)
    for j in range(17):
        if Tl[j, k]:
            Pk += Tl[j, k]*PB[j]
    Pl.append(Pk)
a1, a2, a3, a4 = A_S[0], A_S[1], A_S[2], A_S[3]

def form_back(fS, w):
    """binary form of degree w in the S chart -> polynomial in T: fS(1/(T - t0)) (T - t0)^w."""
    c = [fS[k] for k in range(w + 1)]
    return RT(sum(c[k]*(T - t0)^(w - k) for k in range(w + 1)))

def normalize_form(f, w):
    c = [f[k] for k in range(w + 1)]
    lead = [x for x in c if x != 0][0]
    return tuple(int(x/lead) for x in c)

def branch(v):
    P = ES(0)
    for k in range(17):
        if v[k]:
            P += int(v[k])*Pl[k]
    xP, yP = P[0], P[1]
    d2 = RS(xP.denominator()); A = RS(xP.numerator())
    if not d2.is_square():
        return None, "denominator of x(P) not a square"
    d = d2.sqrt()
    if d.degree() != 3:
        return None, "P.O not all finite (deg d = %d)" % d.degree()
    yneg = -yP - a1*xP - a3
    fd = d.factor()
    if any(e > 1 for g, e in fd):
        return None, "P tangent to O"
    roots = []
    for g, e in fd:
        if g.degree() == 1:
            Kg = F; ev = lambda h: h(-g[0]); back = lambda z: RS(z)
        else:
            Kg = F.extension(g, 'a'); a_ = Kg.gen(); ev = lambda h, a_=a_: h(a_)
            back = lambda z: RS(z.polynomial().list())
        Ab = ev(A)
        if not Ab.is_square():
            return None, "A not a square mod a factor of d"
        r0 = Ab.sqrt()
        gc = d // g
        sols = []
        for sgn in [1, -1]:
            l0 = back(sgn*r0) % g
            q_, r_ = (A - l0^2).quo_rem(g)
            assert r_ == 0
            l1 = back((ev(q_) - ev(a1*gc*l0))/ev(2*l0)) % g
            sols.append((l0 + g*l1) % g^2)
        roots.append((g^2, sols))
    found = []
    import itertools
    for choice in itertools.product(*[r[1] for r in roots]):
        l = CRT(list(choice), [r[0] for r in roots])
        lam = KS(l)/KS(d)
        mu = yneg - lam*xP
        s1 = lam^2 + a1*lam - a2 - xP
        s2 = (mu^2 + a3*mu)/xP
        if s1.denominator() == 1 and s2.denominator() == 1:
            s1p = RS(s1.numerator()); s2p = RS(s2.numerator())
            if s1p.degree() <= 4 and s2p.degree() <= 8:
                found.append((lam, mu, s1p, s2p))
    if len(found) != 1:
        return None, "%d integral residual pairs" % len(found)
    lam, mu, s1p, s2p = found[0]
    delta = s1p^2 - 4*s2p                      # binary form of degree 8 in S
    sq = delta.squarefree_decomposition()
    fS = RS(sq.unit()); g = RS(1)
    for h, e in sq:
        fS *= h^(e % 2); g *= h^(e // 2)
    # as binary forms of degree 8: delta = c f g^2 with deg(form f) = 8 - 2 deg(form g); missing degree = roots at S = oo
    degf_form = 8 - 2*g.degree()
    if degf_form != 2:
        return None, "branch form of degree %d" % degf_form
    fT = form_back(fS, 2)
    return normalize_form(fT, 2), "ok"

t1 = time.time()
res = []
why = Counter()
for i, h in enumerate(holes):
    f, w = branch(h["vec"])
    why[w] += 1
    res.append(f)
    if i % 2000 == 0:
        print(i, why, "%.0f s" % (time.time() - t1), flush=True)
print("bisections:", why, "%.0f s" % (time.time() - t1), flush=True)
groups = defaultdict(list)
for h, f in zip(holes, res):
    if f is not None:
        groups[f].append(h["coset"])
sizes = Counter(len(v) for v in groups.values())
print("distinct branch quadratics mod p:", len(groups), "; holes per quadratic:", sorted(sizes.items()), flush=True)
T_out = {}
if os.path.exists(tpath):
    T_out = json.load(open(tpath))
T_out["hole_code"] = {"counts": code, "holes": len(holes) if nmax is None else None,
                      "holes_by_min": dict(Counter(str(h["min"]) for h in holes)),
                      "minimal_pairs_per_hole": dict(sorted(Counter(h["pairs"] for h in holes).items()))}
T_out["hole_branch_mod_p"] = {"p": int(p), "t0": int(t0), "status": dict(why), "distinct_f": len(groups),
                              "holes_per_f": {str(k): v for k, v in sorted(sizes.items())},
                              "groups_ge2": [{"f_mod_p": list(f), "cosets": v} for f, v in groups.items() if len(v) >= 2]}
if nmax is None:
    T_out["holes"] = [{"coset": h["coset"], "vec_lll": h["vec"], "f_mod_p": (list(f) if f else None)}
                      for h, f in zip(holes, res)]
    T_out["lll_transform"] = [[int(c) for c in r] for r in Tl.rows()]
s_out = json.dumps(T_out, indent=1, default=lambda o: int(o) if o in ZZ else float(o))
open(tpath, "w").write(s_out)
