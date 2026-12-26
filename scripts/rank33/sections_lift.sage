"""sections_lift.sage: job A step 2 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md.

Reads the F_p sections of sections.json["search"][p] (from sections_search.py) and lifts each one p-adically
(quadratic Newton on the 13 coefficient equations of y^2 + (Lx + B)y - x(x + D)(x + E) = 0 in the 12 unknown coefficients
of x (degree <= 4) and y (degree <= 6)), then recovers it over Q by rational reconstruction and checks it exactly in Q[T].
An F_p section that is not the reduction of a section over Q fails the 13th equation at some precision; one whose
Jacobian has rank < 12 mod p is reported and left to the other prime.

Usage: sage sections_lift.sage json_path p [p2 ...]    (writes sections.json["lift"][p] and the union ["sections_integral"];
the F_p lists are then dropped from the record, keeping their counts, so rerun sections_search.py before rerunning this)

Pipeline of job A: sections_search.py at 113, 73, 89, 101, 103 -> sections_lift.sage json 113 73 89 101 103 ->
sections_lattice.sage json (twice: the first run adds, by the group law, the norm-4 sections no prime lifted; the second
finds none missing) -> sections_special.sage json.
"""
import sys, json, time

path = sys.argv[1]
primes_in = [int(a) for a in sys.argv[2:]]

R.<T> = QQ[]
L = 466548*T^2 - 828066*T + 32416
p_ = -478380*T^2 - 1076788*T + 103008
q_ = 82612*T^2 - 180205*T + 81622
D = -26666192028*T^4 - 91335649060*T^3 + 11566653808*T^2 + 239872553168*T - 53374213248
E_ = -47423161625*T^4 + 118525002574*T^3 - 104259187849*T^2 + 76235905664*T - 24372268764
B = p_*E_ + q_*D + p_*q_*(L - p_ - q_)
RZ = PolynomialRing(ZZ, 'T')
LZ, BZ, DZ, EZ = RZ(L), RZ(B), RZ(D), RZ(E_)
S2 = DZ + EZ
DE = DZ*EZ

def Fres(x, y):
    return y^2 + (LZ*x + BZ)*y - x*(x + DZ)*(x + EZ)

def onCurve(x, y):
    return y^2 + (L*x + B)*y - x*(x + D)*(x + E_) == 0

def coeffs(f, n):
    c = f.list()
    return [c[i] if i < len(c) else 0 for i in range(n)]

def jac(x, y):
    gx = LZ*y - (3*x^2 + 2*S2*x + DE)
    gy = 2*y + LZ*x + BZ
    cols = [coeffs(RZ.gen()^i*gx, 13) for i in range(5)] + [coeffs(RZ.gen()^j*gy, 13) for j in range(7)]
    return matrix(ZZ, 13, 12, lambda r, c: cols[c][r])

def lift(x0, y0, p, mmax=1024):
    x = RZ(list(x0)); y = RZ(list(y0))
    J0 = jac(x, y).change_ring(GF(p))
    if J0.rank() < 12:
        return None, "jacobian rank %d mod p" % J0.rank()
    rows = J0.transpose().pivots()          # 12 independent rows of J mod p
    assert len(rows) == 12
    m = 1
    if any(c % p for c in coeffs(Fres(x, y), 13)):
        return None, "not a section mod p"
    while m < mmax:
        m2 = 2*m; M = p^m2
        Fv = coeffs(Fres(x, y), 13)
        J = jac(x, y)
        Js = matrix(Zmod(M), [J.row(r) for r in rows])
        rhs = vector(Zmod(M), [-Fv[r] for r in rows])
        d = Js.solve_right(rhs) if False else Js.inverse()*rhs
        d = [ZZ(u) for u in d]
        x = RZ([ (coeffs(x, 5)[i] + d[i]) % M for i in range(5)])
        y = RZ([ (coeffs(y, 7)[j] + d[5 + j]) % M for j in range(7)])
        if any(c % M for c in coeffs(Fres(x, y), 13)):
            return None, "no lift: fails mod p^%d" % m2
        m = m2
        if m >= 64:
            try:
                xr = [Zmod(M)(c).rational_reconstruction() for c in coeffs(x, 5)]
                yr = [Zmod(M)(c).rational_reconstruction() for c in coeffs(y, 7)]
            except (ArithmeticError, ValueError):
                continue
            X = R(xr); Y = R(yr)
            if onCurve(X, Y):
                return (X, Y), "lifted at p^%d" % m
    return None, "lifted to p^%d, no rational reconstruction (not over Q?)" % m

J = json.load(open(path))
J.setdefault("lift", {})
found = {}          # x as tuple of strings -> (x, y)
for p in primes_in:
    rec = J["search"][str(p)]
    t0 = time.time()
    stat = {}
    lifted = []
    for s in rec["sections_mod_p"]:
        res, why = lift(s["x"], s["y"], p)
        key = why.split(":")[0] if res is None else "lifted"
        stat[key] = int(stat.get(key, 0)) + int(1)
        if res is not None:
            X, Y = res
            lifted.append({"x": [str(c) for c in coeffs(X, 5)], "y": [str(c) for c in coeffs(Y, 7)]})
            kx = tuple(str(c) for c in coeffs(X, 5))
            if kx not in found:
                found[kx] = (X, Y)
    dt = time.time() - t0
    print("p = %d: %d F_p sections; %s; %.1f s" % (p, len(rec["sections_mod_p"]), stat, dt), flush=True)
    J["lift"][str(p)] = {"stats": stat, "count_lifted": len(lifted), "seconds": round(dt, 1)}

# union over the primes, checked exactly once more
secs = []
for kx in sorted(found, key=lambda k: (len(str(k)), k)):
    X, Y = found[kx]
    assert onCurve(X, Y)
    assert X.degree() <= 4 and Y.degree() <= 6
    secs.append({"x": [str(c) for c in coeffs(X, 5)], "y": [str(c) for c in coeffs(Y, 7)]})
print("sections over Q with x of degree <= 4 (one of each +-P), union over primes:", len(secs), flush=True)
# which lifted sections reduce to each prime's list (so the lists can be compared)
for p in primes_in:
    modp = set(tuple(s["x"]) for s in J["search"][str(p)]["sections_mod_p"])
    red = 0; bad = 0
    for s in secs:
        xs = [QQ(c) for c in s["x"]]
        if any(c.denominator() % p == 0 for c in xs):
            bad += 1; continue
        if tuple(int(GF(p)(c)) for c in xs) in modp:
            red += 1
    print("p = %d: %d of the %d reduce to an F_p section found at p (%d have p in a denominator)" % (p, red, len(secs), bad))
    J["lift"][str(p)]["union_reducing_here"] = red
J["sections_integral"] = secs
for p in J["search"]:
    J["search"][p].pop("sections_mod_p", None)
s_out = json.dumps(J, indent=1, default=lambda o: int(o) if o in ZZ else (str(o) if o in QQ else float(o))); open(path, "w").write(s_out)
