"""twist_lift.sage: job D steps 2-3 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md.

Runs twist_search.c (compiled to a temporary binary) at the given primes; each hit is x in F_p[T] (degree <= 4) and a
squarefree quadratic f with Delta(x) = (Lx + B)^2 + 4x(x + D)(x + E) = c f h^2 over F_p.  Each hit is lifted p-adically
(quadratic Newton on the 13 coefficients of Delta(x) - f h^2, unknowns x (5), f (3), h (6) with one coefficient of h
fixed to 1), recovered over Q by rational reconstruction and checked exactly.  The lifted x are grouped by the square class
of f in Q(T)*/Q(T)*^2; each gives the point (U, V) = (4 f x, 4 f^2 h) of the twist E^f: V^2 = U^3 + b2 f U^2 + 8 b4 f^2 U
+ 16 b6 f^3, of Shioda height 6 - #{roots of f where it meets a non-identity component of I0*} = 4.
The f are compared (mod the prime of twist_bisections.sage) with the 41583 branch quadratics of the hole bisections.

Usage: sage twist_lift.sage twists_json p [p2 ...]
"""
import sys, json, time, subprocess, os, tempfile, itertools
from collections import Counter, defaultdict

tpath = sys.argv[1]
primes_in = [int(a) for a in sys.argv[2:]]
TJ = json.load(open(tpath)) if os.path.exists(tpath) else {}

R.<T> = QQ[]
L = 466548*T^2 - 828066*T + 32416
pp = -478380*T^2 - 1076788*T + 103008
qq = 82612*T^2 - 180205*T + 81622
D = -26666192028*T^4 - 91335649060*T^3 + 11566653808*T^2 + 239872553168*T - 53374213248
Ee = -47423161625*T^4 + 118525002574*T^3 - 104259187849*T^2 + 76235905664*T - 24372268764
B = pp*Ee + qq*D + pp*qq*(L - pp - qq)
RZ = PolynomialRing(ZZ, 'T'); Tz = RZ.gen()
LZ, BZ, DZ, EZ = RZ(L), RZ(B), RZ(D), RZ(Ee)

def Delta(x, Lp=L, Bp=B, Dp=D, Ep=Ee):
    return (Lp*x + Bp)^2 + 4*x*(x + Dp)*(x + Ep)
def dDelta(x):
    return 2*LZ*(LZ*x + BZ) + 4*((x + DZ)*(x + EZ) + x*(x + EZ) + x*(x + DZ))
def co(f, n):
    c = f.list(); return [c[i] if i < len(c) else 0 for i in range(n)]

# ---- the search ----
here = os.path.dirname(os.path.abspath(sys.argv[0]))        # scripts/rank33 (sage runs the .sage.py beside it)
tmpd = tempfile.mkdtemp()
binp = os.path.join(tmpd, "twist_search")
subprocess.check_call(["cc", "-O3", "-march=native", "-o", binp, os.path.join(here, "twist_search.c"), "-lpthread"])
hits = {}
for p in primes_in:
    coef = " ".join(str(ZZ(c) % p) for c in co(LZ, 3) + co(BZ, 7) + co(DZ, 5) + co(EZ, 5))
    t0 = time.time()
    out = subprocess.run([binp, str(p), "22", "4"], input=coef, capture_output=True, text=True, check=True)
    lines = sorted(set(out.stdout.splitlines()))
    hits[p] = []
    for ln in lines:
        a = ln.split()
        hits[p].append(([int(c) for c in a[1:6]], [int(c) for c in a[7:10]], int(a[11])))
    print("p = %d: %d hits (x, f) over F_p, %.0f s; %s" % (p, len(hits[p]), time.time() - t0, out.stderr.strip()), flush=True)
os.remove(binp); os.rmdir(tmpd)

# ---- lifting ----
def jac(x, f, h, j):
    cols = [co(Tz^k*dDelta(x), 13) for k in range(5)] + [co(-Tz^k*h^2, 13) for k in range(3)] + \
           [co(-2*f*h*Tz^m, 13) for m in range(6) if m != j]
    return matrix(ZZ, 13, 13, lambda r, c: cols[c][r])

def lift(x0, f0, p, mmax=2048):
    Fp = GF(p); Rp = PolynomialRing(Fp, 'T')
    xp = Rp(x0); fp = Rp(f0)
    g, r = Rp(Delta(xp, Rp(L), Rp(B), Rp(D), Rp(Ee))).quo_rem(fp)
    if r != 0 or g == 0:
        return None, "f does not divide Delta(x) mod p"
    sq = g.squarefree_decomposition()
    if any(e % 2 for _, e in sq):
        return None, "Delta(x)/f not c times a square mod p"
    hp = prod((u^(e // 2) for u, e in sq), Rp(1))
    if hp.degree() > 5:
        return None, "deg h > 5"
    j = hp.degree()
    hp = hp/hp[j]
    fp = Rp(Delta(xp, Rp(L), Rp(B), Rp(D), Rp(Ee)))//hp^2
    if fp.degree() > 2:
        return None, "deg f > 2"
    x = RZ([ZZ(c) for c in xp.list()]); f = RZ([ZZ(c) for c in fp.list()]); h = RZ([ZZ(c) for c in hp.list()])
    J0 = jac(x, f, h, j).change_ring(Fp)
    if J0.rank() < 13:
        return None, "jacobian rank %d mod p" % J0.rank()
    m = 1
    while m < mmax:
        m2 = 2*m; M = p^m2
        res = co(RZ(Delta(x, LZ, BZ, DZ, EZ) - f*h^2), 13)
        Jm = matrix(Zmod(M), jac(x, f, h, j))
        dlt = [ZZ(u) for u in Jm.inverse()*vector(Zmod(M), [-c for c in res])]
        x = RZ([(co(x, 5)[k] + dlt[k]) % M for k in range(5)])
        f = RZ([(co(f, 3)[k] + dlt[5 + k]) % M for k in range(3)])
        hc = co(h, 6); idx = [mm for mm in range(6) if mm != j]
        for n_, mm in enumerate(idx):
            hc[mm] = (hc[mm] + dlt[8 + n_]) % M
        hc[j] = 1
        h = RZ(hc)
        if any(c % M for c in co(RZ(Delta(x, LZ, BZ, DZ, EZ) - f*h^2), 13)):
            return None, "no lift: fails mod p^%d" % m2
        m = m2
        if m >= 64:
            try:
                X = R([Zmod(M)(c).rational_reconstruction() for c in co(x, 5)])
                Fq = R([Zmod(M)(c).rational_reconstruction() for c in co(f, 3)])
                H = R([Zmod(M)(c).rational_reconstruction() for c in co(h, 6)])
            except (ArithmeticError, ValueError):
                continue
            if Delta(X) == Fq*H^2:
                return (X, Fq, H), "lifted at p^%d" % m
    return None, "no rational reconstruction up to p^%d" % m

def sqclass(f):
    """f in Q[T] up to Q*^2: (squarefree integer c, primitive integral f1 with positive top coefficient), f = c u^2 f1."""
    den = lcm([c.denominator() for c in f.list()])
    fz = RZ(f*den); cont = gcd(fz.list())
    f1 = fz // cont
    if f1.leading_coefficient() < 0:
        f1 = -f1; cont = -cont
    c = QQ(cont)/den
    c = ZZ(c.numerator()*c.denominator()).squarefree_part()
    return (int(c), tuple(int(a) for a in co(f1, 3)))

found = {}
stats = {}
for p in primes_in:
    st = Counter()
    for x0, f0, e in hits[p]:
        res, why = lift(x0, f0, p)
        st["lifted" if res else why.split(":")[0]] += 1
        if res:
            X, Fq, H = res
            key = tuple(str(c) for c in co(X, 5))
            if key not in found:
                found[key] = (X, Fq, H)
    stats[str(p)] = dict(st)
    print("p = %d:" % p, dict(st), flush=True)
print("twist points with polynomial x over Q (one of each +-):", len(found), flush=True)

groups = defaultdict(list)
for key, (X, Fq, H) in found.items():
    assert Delta(X) == Fq*H^2 and X.degree() <= 4 and Fq.degree() <= 2 and H.degree() <= 5
    assert Fq.discriminant() != 0 if Fq.degree() == 2 else Fq.degree() == 1
    groups[sqclass(Fq)].append(key)
print("square classes of f:", len(groups), "; points per class:", sorted(Counter(len(v) for v in groups.values()).items()),
      flush=True)

# ---- against the hole bisections (f mod the prime of twist_bisections.sage, up to scalar) ----
match = []
if "hole_branch_mod_p" in TJ and "holes" in TJ:
    ph = TJ["hole_branch_mod_p"]["p"]; Fh = GF(ph)
    hole_f = defaultdict(list)
    for hrec in TJ["holes"]:
        if hrec["f_mod_p"]:
            hole_f[tuple(hrec["f_mod_p"])].append(hrec["coset"])
    for cls, keys in groups.items():
        c, f1 = cls
        v = [Fh(a) for a in f1]
        lead = [a for a in v if a != 0][0]
        nf = tuple(int(a/lead) for a in v)
        if nf in hole_f:
            match.append({"class": [c, list(f1)], "hole_cosets": hole_f[nf]})
    print("square classes whose f is also the branch quadratic of a hole bisection:", len(match), flush=True)

out = []
for cls, keys in sorted(groups.items(), key=lambda kv: -len(kv[1])):
    rec = {"class": [cls[0], list(cls[1])], "points": []}
    for k in keys:
        X, Fq, H = found[k]
        rec["points"].append({"x": [str(c) for c in co(X, 5)], "f": [str(c) for c in co(Fq, 3)],
                              "h": [str(c) for c in co(H, 6)]})
    rec["n_points"] = len(keys)
    out.append(rec)
TJ["polynomial_x_search"] = {"primes": primes_in, "hits": {str(p): len(hits[p]) for p in primes_in}, "lift": stats,
                             "points_over_Q": len(found), "square_classes": len(groups),
                             "points_per_class": {str(k): v for k, v in sorted(Counter(len(v) for v in groups.values()).items())},
                             "classes_shared_with_holes": match, "classes": out}
s_out = json.dumps(TJ, indent=1, default=lambda o: int(o) if o in ZZ else float(o))
open(tpath, "w").write(s_out)
