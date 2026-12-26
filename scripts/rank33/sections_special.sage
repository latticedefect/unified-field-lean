"""sections_special.sage: job A step 4 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md.

Specializes the 17 basis sections of sections.json["lattice"] at T* = -2868768/362209, maps them to ICARM #4239's model
(fetched read-only from https://elliptic-rank.icarm.cloud/curve/4239.json, kept in memory) with isomorphism_to, and checks
that they are independent (Neron-Tate Gram of nonzero determinant) and lie in the span of #4239's 32 points (solve the
32 x 32 height Gram for their coordinates; integral coordinates are checked exactly in E(Q)).

Usage: sage sections_special.sage json_path
"""
import sys, json, urllib.request

path = sys.argv[1]
J = json.load(open(path))

R.<T> = QQ[]
L = 466548*T^2 - 828066*T + 32416
p_ = -478380*T^2 - 1076788*T + 103008
q_ = 82612*T^2 - 180205*T + 81622
D = -26666192028*T^4 - 91335649060*T^3 + 11566653808*T^2 + 239872553168*T - 53374213248
E_ = -47423161625*T^4 + 118525002574*T^3 - 104259187849*T^2 + 76235905664*T - 24372268764
B = p_*E_ + q_*D + p_*q_*(L - p_ - q_)
Ts = QQ(-2868768)/362209

raw = urllib.request.urlopen("https://elliptic-rank.icarm.cloud/curve/4239.json", timeout=120).read()
C = json.loads(raw)
ainv = [ZZ(a) for a in C["ainvs"]]
bad = [ZZ(b) for b in C["bad_primes"]]
pts32 = [(QQ(P[0]), QQ(P[1])) for P in C["points"]]
assert len(pts32) == 32
pari.addprimes(bad)                       # the discriminant's large prime factors, so PARI's local heights need no factoring
pari.set_real_precision(250)

E4239 = EllipticCurve(QQ, ainv)
assert all(b.is_prime() for b in bad)
assert prod(b^E4239.discriminant().valuation(b) for b in bad) == abs(E4239.discriminant())
ET = EllipticCurve(QQ, [L(Ts), (D + E_)(Ts), B(Ts), (D*E_)(Ts), 0])
assert ET.is_isomorphic(E4239)
phi = ET.isomorphism_to(E4239)
Q32 = [E4239(x, y) for x, y in pts32]

secs = J["sections_integral"]
basis = J["lattice"]["basis_indices"]
spec = []
for i in basis:
    x = R([QQ(c) for c in secs[i]["x"]]); y = R([QQ(c) for c in secs[i]["y"]])
    spec.append(phi(ET(x(Ts), y(Ts))))
assert all(P != E4239(0) for P in spec)

Ep = pari.ellinit([QQ(a) for a in ainv])
def hmat(A, Bs):
    return matrix(RealField(800), [[RealField(800)(pari.ellheight(Ep, [a[0], a[1]], [b[0], b[1]], precision=1000)) for b in Bs] for a in A])

H32 = hmat(Q32, Q32)
reg32 = H32.det()
print("regulator of the 32 points: %s (ICARM: %s)" % (RealField(60)(reg32), C["regulator"][:30]), flush=True)
H17 = hmat(spec, spec)
det17 = H17.det()
print("Neron-Tate Gram of the 17 specialized points: det %s" % RealField(40)(det17), flush=True)
X = H32.solve_right(hmat(Q32, spec))      # coordinates of the 17 in the basis of the 32
maxerr = 0; denoms = []
coeffs_int = []
for k in range(17):
    col = X.column(k)
    rec = [QQ(c).round() for c in col]
    err = max(abs(c - r) for c, r in zip(col, rec))
    maxerr = max(maxerr, err)
    if err > 1e-20:
        # rational with small denominator?
        dd = [RealField(200)(c).nearby_rational(max_denominator=10^4) for c in col]
        denoms.append(lcm([d.denominator() for d in dd]))
        rec = None
    coeffs_int.append(rec)
print("largest distance of a coordinate from an integer: %s" % RealField(30)(maxerr), flush=True)
exact = 0
for k in range(17):
    if coeffs_int[k] is None:
        continue
    S = sum((ZZ(c)*Q for c, Q in zip(coeffs_int[k], Q32)), E4239(0))
    if S == spec[k]:
        exact += 1
print("specialized basis points equal to an integer combination of the 32 (checked exactly in E(Q)): %d / 17" % exact,
      flush=True)
if denoms:
    print("points not in the Z-span; denominators of their coordinates:", denoms)
prim = None
if exact == 17:
    Mc = matrix(ZZ, coeffs_int)
    prim = [int(d) for d in Mc.elementary_divisors() if d != 1]
    print("the 17 in the lattice of the 32: rank %d, nontrivial elementary divisors %s (empty = a direct summand)" %
          (Mc.rank(), prim), flush=True)
hs = [RealField(30)(H17[k, k]) for k in range(17)]
print("Neron-Tate heights of the 17 (Shioda height 4 each; log max(|a|, |b|) of T* = %s):" %
      RealField(20)(log(max(abs(Ts.numerator()), Ts.denominator()))), [RealField(20)(h) for h in hs], flush=True)
J["specialization"] = {"T": str(Ts), "isomorphic_to_4239": True, "regulator_32": str(RealField(60)(reg32)),
                       "det_neron_tate_17": str(RealField(40)(det17)), "independent": bool(det17 > 1e-10),
                       "in_Z_span_exact": int(exact), "elementary_divisors_in_32": prim, "not_in_Z_span_denominators": [int(d) for d in denoms],
                       "coords_in_32": [[int(c) for c in v] if v is not None else None for v in coeffs_int],
                       "neron_tate_heights": [str(h) for h in hs]}
s_out = json.dumps(J, indent=1, default=lambda o: int(o) if o in ZZ else (str(o) if o in QQ else float(o)))
open(path, "w").write(s_out)
