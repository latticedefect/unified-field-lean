"""active_holes.sage: which of the 41,583 holes of the X1152 rank-17 fibration are active at a given fiber T = t.

A hole h (coset of 2L in L, q = 1, coset minimum 10; job D) gives a smooth rational bisection C_h: the residual pair R, R'
of a line through -P_v, with x_R + x_R' = s1, x_R x_R' = s2 polynomials in T. Over a fiber T = t (smooth, not a branch
point) C_h splits into two rational points exactly when delta_h(t) = s1(t)^2 - 4 s2(t) is a nonzero rational square; then
W_h(t) = R - R' is a rational point of E_t, and

    rank E_t(Q) >= 17 + rank < W_h(t) : h active at t >   (modulo the 17 generic sections).

This script filters the holes by the Legendre symbol of delta_h(t) mod a sequence of primes (each prime halves the
inactive holes), for several fibers at once, and prints the survivors. Exact confirmation over Q is separate.

Usage: sage active_holes.sage sections_json nprimes
"""
import sys, json, time, subprocess, os, tempfile, itertools
from collections import Counter

spath = sys.argv[1]
nprimes = int(sys.argv[2]) if len(sys.argv) > 2 else 14
J = json.load(open(spath))
GB = matrix(ZZ, J["lattice"]["basis_gram"])
basis = J["lattice"]["basis_sections"]
Tl = matrix(ZZ, pari(GB).qflllgram())
Gl = Tl.transpose()*GB*Tl
assert Gl.det() == 1152

src = os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "twist_holes.c")
tmpd = tempfile.mkdtemp(); binp = os.path.join(tmpd, "twist_holes")
subprocess.check_call(["cc", "-O2", "-o", binp, src, "-lm"])
inp = "17\n" + "\n".join(" ".join(str(c) for c in r) for r in Gl.rows()) + "\n"
out = subprocess.run([binp, "12"], input=inp, capture_output=True, text=True, check=True).stdout
os.remove(binp); os.rmdir(tmpd)
holes = []
for line in out.splitlines():
    if line.startswith("hole"):
        tk = line.split()
        holes.append({"coset": int(tk[1]), "vec": [int(c) for c in tk[7:]]})
print("holes:", len(holes), flush=True)

# fibers: the leaderboard curves on this fibration (sieve calibration, job B) and two controls
targets = {"#4239 r32": QQ(-2868768)/362209, "#6534 r32": QQ(-248188)/1981293, "#4594 r25": QQ(125)/11,
           "#5160 r24": QQ(870)/737, "#4647 r21": QQ(-17)/6, "control 3/7": QQ(3)/7, "control -5/13": QQ(-5)/13}

QT.<t> = QQ[]
L = 466548*t^2 - 828066*t + 32416
pp = -478380*t^2 - 1076788*t + 103008
qq = 82612*t^2 - 180205*t + 81622
D = -26666192028*t^4 - 91335649060*t^3 + 11566653808*t^2 + 239872553168*t - 53374213248
Ee = -47423161625*t^4 + 118525002574*t^3 - 104259187849*t^2 + 76235905664*t - 24372268764
B = pp*Ee + qq*D + pp*qq*(L - pp - qq)
ai = [L, D + Ee, B, D*Ee, QT(0)]
wt = [2, 4, 6, 8, 12]

def setup(p):
    F = GF(p)
    RT = PolynomialRing(F, 'T'); T = RT.gen()
    RS = PolynomialRing(F, 'S'); S = RS.gen()
    KS = RS.fraction_field()
    t0 = F(1234567891011 % p)
    def toS(f, w):
        fp = RT([F(c) for c in f.list()])
        return RS(sum(fp[k]*(t0*S + 1)^k*S^(w - k) for k in range(fp.degree() + 1))) if fp != 0 else RS(0)
    A_S = [toS(a, w) for a, w in zip(ai, wt)]
    ES = EllipticCurve(KS, [KS(a) for a in A_S])
    if ES.discriminant().numerator().degree() != 24:
        return None
    def secS(s):
        x = QT([QQ(c) for c in s["x"]]); y = QT([QQ(c) for c in s["y"]])
        return ES(KS(toS(x, 4)), KS(toS(y, 6)))
    PB = [secS(s) for s in basis]
    Pl = []
    for k in range(17):
        Pk = ES(0)
        for j in range(17):
            if Tl[j, k]:
                Pk += Tl[j, k]*PB[j]
        Pl.append(Pk)
    a1, a2, a3 = A_S[0], A_S[1], A_S[2]

    def delta(v):
        """the residual-pair discriminant s1^2 - 4 s2 as a polynomial in S (binary form of degree 8), or None."""
        P = ES(0)
        for k in range(17):
            if v[k]:
                P += int(v[k])*Pl[k]
        xP, yP = P[0], P[1]
        d2 = RS(xP.denominator()); A = RS(xP.numerator())
        if not d2.is_square():
            return None
        d = d2.sqrt()
        if d.degree() != 3:
            return None
        yneg = -yP - a1*xP - a3
        fd = d.factor()
        if any(e > 1 for g, e in fd):
            return None
        roots = []
        for g, e in fd:
            if g.degree() == 1:
                Kg = F; ev = lambda h, g=g: h(-g[0]); back = lambda z: RS(z)
            else:
                Kg = F.extension(g, 'a'); a_ = Kg.gen(); ev = lambda h, a_=a_: h(a_)
                back = lambda z: RS(z.polynomial().list())
            Ab = ev(A)
            if not Ab.is_square():
                return None
            r0 = Ab.sqrt(); gc = d // g
            sols = []
            for sgn in [1, -1]:
                l0 = back(sgn*r0) % g
                q_, r_ = (A - l0^2).quo_rem(g)
                l1 = back((ev(q_) - ev(a1*gc*l0))/ev(2*l0)) % g
                sols.append((l0 + g*l1) % g^2)
            roots.append((g^2, sols))
        found = []
        for choice in itertools.product(*[r[1] for r in roots]):
            l = CRT(list(choice), [r[0] for r in roots])
            lam = KS(l)/KS(d); mu = yneg - lam*xP
            s1 = lam^2 + a1*lam - a2 - xP; s2 = (mu^2 + a3*mu)/xP
            if s1.denominator() == 1 and s2.denominator() == 1:
                s1p = RS(s1.numerator()); s2p = RS(s2.numerator())
                if s1p.degree() <= 4 and s2p.degree() <= 8:
                    found.append(s1p^2 - 4*s2p)
        return found[0] if len(found) == 1 else None
    return F, t0, delta

alive = {name: list(range(len(holes))) for name in targets}
used = []
p = previous_prime(2^31 - 1)
t1 = time.time()
while len(used) < nprimes:
    p = previous_prime(p)
    if any(ZZ(tv.denominator()) % p == 0 for tv in targets.values()):
        continue
    st = setup(p)
    if st is None:
        continue
    F, t0, delta = st
    S0 = {name: 1/(F(tv) - t0) for name, tv in targets.items()}
    need = sorted(set(i for v in alive.values() for i in v))
    cache = {}
    for i in need:
        cache[i] = delta(holes[i]["vec"])
    for name in targets:
        keep = []
        for i in alive[name]:
            dl = cache[i]
            if dl is None:
                keep.append(i); continue           # undecided at this prime: keep
            val = dl(S0[name])
            if val != 0 and val.is_square():
                keep.append(i)
        alive[name] = keep
    used.append(int(p))
    print("prime", len(used), p, {n: len(v) for n, v in alive.items()}, "%.0f s" % (time.time() - t1), flush=True)

print("survivors after", len(used), "primes:", flush=True)
for name, v in alive.items():
    print(name, len(v), [holes[i]["coset"] for i in v], flush=True)
print("primes:", used)
