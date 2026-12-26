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
ainv = [a(tv) for a in (L, D + Ee, B, D*Ee)] + [QQ(0)]
Et = EllipticCurve(QQ, ainv)
a1, a2, a3, a4, a6 = ainv
sec = [Et(R([QQ(c) for c in s["x"]])(tv), R([QQ(c) for c in s["y"]])(tv)) for s in J["lattice"]["basis_sections"]]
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
        return []
    xv, yv = V[0], V[1]
    y0 = -yv - a1*xv - a3                                   # y(-V)
    Ru.<x, u> = QQ[]
    # points with g = u: x - xv = u (y - y0), i.e. y = y0 + (x - xv)/u; clear u^2
    Fxy = (u*y0 + x - xv)^2 + a1*x*u*(u*y0 + x - xv) + a3*u*(u*y0 + x - xv) - u^2*(x^3 + a2*x^2 + a4*x + a6)
    q_, r_ = Fxy.quo_rem(x - xv)
    if r_ != 0:
        return []
    Pu = PolynomialRing(QQ, 'U'); U = Pu.gen()
    cc = [Pu(sum(q_.coefficient({x: k, u: j})*U^j for j in range(9))) for k in range(3)]
    c0, c1, c2 = cc
    Qd = c1^2 - 4*c2*c0                                     # w^2 = Qd(u): the quartic of the double cover
    if Qd == 0 or Qd.degree() < 3 or not Qd.is_squarefree():
        return []
    den = lcm([ZZ(c.denominator()) for c in Qd.list()])
    Qi = (Qd*den^2).change_ring(ZZ)                          # same square class
    cont = ZZ(gcd(Qi.list())); sq = 1
    for pr in prime_range(1000):                            # small square factors only (the content can be huge)
        while cont % pr^2 == 0:
            cont //= pr^2; sq *= pr
    Qi = Qi // sq^2
    found = []
    try:
        rm = pari('my(m, r); r = hyperellred(%s, &m); [r, m]' % str(Qi).replace('U', 'x'))
        Qr = rm[0]; M = rm[1][1]
        a_, b_, c_, d_ = QQ(M[0, 0]), QQ(M[0, 1]), QQ(M[1, 0]), QQ(M[1, 1])
        for P in pari(Qr).hyperellratpoints(Hs):
            X = QQ(P[0]); dd = c_*X + d_
            if dd != 0:
                found.append((a_*X + b_)/dd)
    except Exception as e:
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
with Pool(ncpu) as pool:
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
    if Et.discriminant() % p == 0 or any(ZZ(a.denominator()) % p == 0 for a in Et.a_invariants()) or dens % p == 0:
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
