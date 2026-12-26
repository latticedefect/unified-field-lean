"""fake2descent.sage: rational points of a fiber E_t near the half-lattice holes of its 17 generic sections (Elkies,
arXiv:0709.2908 III, "Finding extra rational points").

For a class v of L/2L (L the generic Mordell-Weil lattice, job A), take the point V = v(t) of E_t and the line
y = y(-V) through -V; its residual pair A, B (conjugate) has A + B = V. The function g = (x - x_V)/(y - y(-V)) has
polar divisor (A) + (B), so R -> g(R) is a double cover E_t -> P^1 and h(g(R)) = 2 h^(R - V/2) + O(1): rational u of small
height with Q_v(u) a square (the quartic w^2 = Q_v(u) of the cover) give the points R of E_t(Q) near V/2. The quartic is
reduced (PARI hyperellred) before PARI's ratpoints (hyperellratpoints). Found points are certified independent by the
F_2-rank of their images in E(F_p)/2E(F_p) together with the 17 sections.

Usage: sage fake2descent.sage sections_json a b H nclasses [ncpu]
"""
import sys, json, subprocess, os, tempfile, time
from multiprocessing import Pool
spath = sys.argv[1]; tv = QQ(sys.argv[2])/QQ(sys.argv[3]); Hs = int(sys.argv[4]); ncl = int(sys.argv[5])
ncpu = int(sys.argv[6]) if len(sys.argv) > 6 else 4
J = json.load(open(spath))
GB = matrix(ZZ, J["lattice"]["basis_gram"])
Tl = matrix(ZZ, pari(GB).qflllgram()); Gl = Tl.transpose()*GB*Tl

# the deepest classes of L/2L: twist_holes.c prints the holes (q = 1, minimum 10); the classes of minimum 12 come from
# its coset table when it is asked for them (min12 line), else only the holes are used
src = os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "twist_holes.c")
tmpd = tempfile.mkdtemp(); binp = os.path.join(tmpd, "twist_holes")
subprocess.check_call(["cc", "-O2", "-o", binp, src, "-lm"])
inp = "17\n" + "\n".join(" ".join(str(c) for c in r) for r in Gl.rows()) + "\n"
out = subprocess.run([binp, "12"], input=inp, capture_output=True, text=True, check=True).stdout
os.remove(binp); os.rmdir(tmpd)
classes = []
for line in out.splitlines():
    if line.startswith("hole"):
        tk = line.split(); classes.append([int(c) for c in tk[7:]])
classes = classes[:ncl]
print("classes:", len(classes), flush=True)

R.<T> = QQ[]
L = 466548*T^2 - 828066*T + 32416
pp = -478380*T^2 - 1076788*T + 103008
qq = 82612*T^2 - 180205*T + 81622
D = -26666192028*T^4 - 91335649060*T^3 + 11566653808*T^2 + 239872553168*T - 53374213248
Ee = -47423161625*T^4 + 118525002574*T^3 - 104259187849*T^2 + 76235905664*T - 24372268764
B = pp*Ee + qq*D + pp*qq*(L - pp - qq)
# work on the global minimal model: on the family model the denominators of T enter the quartic (310-digit
# coefficients); on the minimal model its invariants are exactly I = c4, J = 2 c6, a minimal 2-covering
Ef = EllipticCurve(QQ, [a(tv) for a in (L, D + Ee, B, D*Ee)] + [QQ(0)])
Et = Ef.minimal_model(); isoM = Ef.isomorphism_to(Et)
a1, a2, a3, a4, a6 = Et.a_invariants()
sec = [isoM(Ef(R([QQ(c) for c in s["x"]])(tv), R([QQ(c) for c in s["y"]])(tv))) for s in J["lattice"]["basis_sections"]]
Gp = []
for k in range(17):
    Pk = Et(0)
    for j in range(17):
        if Tl[j, k]:
            Pk += Tl[j, k]*sec[j]
    Gp.append(Pk)

def search(v):
    V = Et(0)
    for k in range(17):
        if v[k]:
            V += int(v[k])*Gp[k]
    if V == 0:
        if os.environ.get('F2D_DEBUG'):
            print('V = 0', flush=True)
        return []
    xv, yv = V[0], V[1]
    y0 = -yv - a1*xv - a3                                   # y(-V)
    Ru.<x, u> = QQ[]
    # points with g = u: x - xv = u (y - y0), i.e. y = y0 + (x - xv)/u; clear u^2
    Fxy = (u*y0 + x - xv)^2 + a1*x*u*(u*y0 + x - xv) + a3*u*(u*y0 + x - xv) - u^2*(x^3 + a2*x^2 + a4*x + a6)
    q_, r_ = Fxy.quo_rem(x - xv)
    if r_ != 0:
        if os.environ.get('F2D_DEBUG'):
            print('x - x_V does not divide', flush=True)
        return []
    Pu = PolynomialRing(QQ, 'U'); U = Pu.gen()
    cc = [Pu([q_.monomial_coefficient(x^k*u^j) for j in range(9)]) for k in range(3)]
    c0, c1, c2 = cc
    Qd = c1^2 - 4*c2*c0                                     # w^2 = Qd(u): the quartic of the double cover
    if Qd == 0 or Qd.degree() < 3 or not Qd.is_squarefree():
        if os.environ.get('F2D_DEBUG'):
            print('quartic degenerate: deg', Qd.degree(), flush=True)
        return []
    den = lcm([ZZ(c.denominator()) for c in Qd.list()])
    Qi = (Qd*den^2).change_ring(ZZ)                          # integral, same square class, not minimal at den's primes
    plist = sorted(set(ZZ(pr) for pr in pari(den).factor()[0]) | {2, 3}) if den > 1 else [2, 3]
    found = []
    try:
        # minimal model at den's primes (the quartic is minimal over Q: I = c4, J = 2 c6), then reduction; both maps
        # are Moebius maps on the u-line, original u = (a X + b)/(c X + d) for M = [a, b; c, d]
        rm = pari('my(m1, m2, q, r); q = hyperellminimalmodel(%s, &m1, %s); r = hyperellred(q, &m2); [r, m1[2], m2[2]]'
                  % (str(Qi).replace('U', 'x'), str(plist)))
        Qr = rm[0]; M1 = rm[1]; M2 = rm[2]
        mob = lambda M, X: (QQ(M[0, 0])*X + QQ(M[0, 1]))/(QQ(M[1, 0])*X + QQ(M[1, 1]))
        if os.environ.get('F2D_DEBUG'):
            print('quartic digits: integral', max(len(str(abs(c))) for c in Qi.list()), ' minimal + reduced',
                  max(len(str(abs(ZZ(c)))) for c in Qr[0].Vec()), flush=True)
        for P in Qr.hyperellratpoints(Hs):
            X = QQ(P[0])
            try:
                found.append(mob(M1, mob(M2, X)))
            except ZeroDivisionError:
                pass
    except Exception as e:
        if os.environ.get('F2D_DEBUG'):
            print('search error:', repr(e)[:300], flush=True)
        return []
    pts = []
    for uu in set(found):
        if uu == 0:
            continue
        qa, qb, qc = c2(uu), c1(uu), c0(uu)
        if qa == 0:
            continue
        disc = qb^2 - 4*qa*qc
        if not disc.is_square():
            continue
        for xr in [(-qb + disc.sqrt())/(2*qa), (-qb - disc.sqrt())/(2*qa)]:
            yr = y0 + (xr - xv)/uu
            if Et.is_on_curve(xr, yr):
                pts.append((xr, yr))
    return pts

t1 = time.time()
import multiprocessing as mp
if ncpu <= 1:
    res = [search(v) for v in classes]
else:
    with mp.get_context('fork').Pool(ncpu) as pool:  # fork: Sage scripts cannot be re-imported by spawn
        res = pool.map(search, classes, chunksize=8)
newpts = []
for r in res:
    for (xr, yr) in r:
        newpts.append(Et(xr, yr))
print("classes searched:", len(classes), " points found:", len(newpts), " %.0f s" % (time.time() - t1), flush=True)

# F_2 certificate: rank of < 17 sections, found points >
allp = Gp + newpts
rows = [[] for _ in allp]; nps = 0; p = 1000
dens = prod(ZZ(P[0].denominator())*ZZ(P[1].denominator()) for P in allp if P[2] != 0)
while nps < 300:
    p = next_prime(p)
    if any(ZZ(a.denominator()) % p == 0 for a in Et.a_invariants()) or dens % p == 0 or Et.discriminant() % p == 0:
        continue
    Ep = Et.change_ring(GF(p)); G = Ep.abelian_group(); inv = G.invariants()
    evn = [i for i, n in enumerate(inv) if n % 2 == 0]
    if not evn:
        continue
    for r, P in zip(rows, allp):
        c = G.discrete_log(Ep(P[0], P[1]))
        r.extend([int(c[i]) % 2 for i in evn])
    nps += 1
print("certified: rank E_t(Q) >=", matrix(GF(2), rows).rank(), "from the 17 sections and", len(newpts), "found points",
      flush=True)
