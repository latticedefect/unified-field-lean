"""active_exact.sage: exact check over Q of the holes active_holes.sage keeps at a fiber T = t, and the rank they give.

For each kept hole h: the residual pair (s1, s2, lam, mu) of its bisection exactly over Q[T] (as twist_hole_exact.sage);
delta_h(t) = s1(t)^2 - 4 s2(t); if it is a nonzero rational square, the two points R, R' of C_h over t are rational and
W_h(t) = R - R' is in E_t(Q). Then the Neron-Tate Gram matrix of the 17 specialized generic sections together with all
W_h(t) gives the rank they span; for a leaderboard fiber it is compared with the leaderboard's points.

Usage: sage active_exact.sage sections_json a b coset1,coset2,... [icarm_id]
"""
import sys, json, itertools, subprocess, os, tempfile, urllib.request
spath = sys.argv[1]; tv = QQ(sys.argv[2])/QQ(sys.argv[3])
cosets = [int(c) for c in sys.argv[4].split(",") if c]
icarm = sys.argv[5] if len(sys.argv) > 5 else None
J = json.load(open(spath))
GB = matrix(ZZ, J["lattice"]["basis_gram"])
Tl = matrix(ZZ, pari(GB).qflllgram()); Gl = Tl.transpose()*GB*Tl

src = os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "twist_holes.c")
tmpd = tempfile.mkdtemp(); binp = os.path.join(tmpd, "twist_holes")
subprocess.check_call(["cc", "-O2", "-o", binp, src, "-lm"])
inp = "17\n" + "\n".join(" ".join(str(c) for c in r) for r in Gl.rows()) + "\n"
out = subprocess.run([binp, "12"], input=inp, capture_output=True, text=True, check=True).stdout
os.remove(binp); os.rmdir(tmpd)
vec = {}
for line in out.splitlines():
    if line.startswith("hole"):
        tk = line.split(); vec[int(tk[1])] = vector(ZZ, [int(c) for c in tk[7:]])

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
PB = [EK(K(R([QQ(c) for c in s["x"]])), K(R([QQ(c) for c in s["y"]]))) for s in J["lattice"]["basis_sections"]]
Et = EllipticCurve(QQ, [a(tv) for a in (a1, a2, a3, a4)] + [0])
gen = [Et(P[0](tv), P[1](tv)) for P in PB]

def residual(v):
    w = Tl*v
    P = sum((int(c)*Q for c, Q in zip(w, PB) if c), EK(0))
    xP, yP = P[0], P[1]
    d2 = R(xP.denominator()); d = d2.sqrt(); d = d/d.leading_coefficient()
    A = R(xP*d^2); yneg = -yP - a1*xP - a3
    roots = []
    for g, e in d.factor():
        if g.degree() == 1:
            ev = lambda h, g=g: h(-g[0]/g[1]); back = lambda z: R(z)
        else:
            Fg = NumberField(g, 'a'); a_ = Fg.gen(); ev = lambda h, a_=a_: h(a_); back = lambda z: R(z.polynomial().list())
        r0 = ev(A).sqrt(); gc = d // g; sols = []
        for sgn in [1, -1]:
            l0 = back(sgn*r0) % g
            q_, r_ = (A - l0^2).quo_rem(g)
            l1 = back((ev(q_) - ev(a1*gc*l0))/ev(2*l0)) % g
            sols.append((l0 + g*l1) % g^2)
        roots.append((g^2, sols))
    for choice in itertools.product(*[r_[1] for r_ in roots]):
        l = CRT(list(choice), [r_[0] for r_ in roots])
        lam = K(l)/K(d); mu = yneg - lam*xP
        s1 = lam^2 + a1*lam - a2 - xP; s2 = (mu^2 + a3*mu)/xP
        if s1.denominator() == 1 and s2.denominator() == 1 and R(s1).degree() <= 4 and R(s2).degree() <= 8:
            return lam, mu, R(s1), R(s2)
    return None

W = []; active = []
for c in cosets:
    r = residual(vec[c])
    if r is None:
        print("coset", c, ": no integral residual pair"); continue
    lam, mu, s1, s2 = r
    dl = s1(tv)^2 - 4*s2(tv)
    if dl == 0 or not dl.is_square():
        print("coset", c, ": delta(t) not a rational square"); continue
    sq = dl.sqrt(); lt, mt = lam(tv), mu(tv)
    pts = []
    for xr in [(s1(tv) + sq)/2, (s1(tv) - sq)/2]:
        pts.append(Et(xr, lt*xr + mt))
    Wc = pts[0] - pts[1]
    W.append(Wc); active.append(c)
print("active at t =", tv, ":", len(active), "of", len(cosets), active, flush=True)
prec = 200
allp = gen + W
H = Et.height_pairing_matrix(allp, precision=prec)
Hs = (H + H.transpose())/2
ev = sorted(abs(e) for e in Hs.change_ring(RDF).eigenvalues())
scale = max(ev)
rel = [e/scale for e in ev]
print("height spectrum, eigenvalues relative to the largest (smallest first):", ["%.1e" % r for r in rel], flush=True)
gaps = [(rel[i+1]/max(rel[i], 1e-300), i + 1) for i in range(len(rel) - 1)]
g, i = max(gaps)
print("largest gap: factor %.1e after %d small eigenvalues -> numerical rank %d" % (g, i, len(rel) - i), flush=True)

# exact lower bound: the F_2-rank of the images in E(F_p)/2E(F_p) over good primes (as ICARM's submission check);
# with no rational 2-torsion it bounds rank E_t(Q) from below.
print("rational 2-torsion points:", len(Et.two_division_polynomial().roots()), flush=True)
rows = [[] for _ in allp]; nps = 0; p = 1000
dens = prod(ZZ(P[0].denominator())*ZZ(P[1].denominator()) for P in allp if P[2] != 0)
while nps < 400:
    p = next_prime(p)
    if Et.discriminant() % p == 0 or any(ZZ(a.denominator()) % p == 0 for a in Et.a_invariants()) or dens % p == 0:
        continue
    Ep = Et.change_ring(GF(p))
    G = Ep.abelian_group()
    inv = G.invariants()
    evn = [i for i, n in enumerate(inv) if n % 2 == 0]
    if not evn:
        continue
    imgs = []
    for P in allp:
        c = G.discrete_log(Ep(P[0], P[1])) if P[2] != 0 else [0]*len(inv)
        imgs.append([int(c[i]) % 2 for i in evn])
    for r, im in zip(rows, imgs):
        r.extend(im)
    nps += 1
    if nps % 100 == 0:
        print("primes", nps, "F_2-rank of the images:", matrix(GF(2), rows).rank(), flush=True)
print("certified: rank E_t(Q) >=", matrix(GF(2), rows).rank(), "(F_2-rank over", nps, "primes, ", len(allp), "points)",
      flush=True)
if icarm:
    d = json.load(urllib.request.urlopen("https://elliptic-rank.icarm.cloud/curve/%s.json" % icarm))
    E0 = EllipticCurve(QQ, [ZZ(a) for a in d["ainvs"]])
    iso = E0.isomorphism_to(Et)
    lb = [iso(E0(QQ(x), QQ(y))) for x, y in d["points"]]
    H2 = Et.height_pairing_matrix(lb + allp, precision=prec)
    H2s = (H2 + H2.transpose())/2
    ev2 = sorted(abs(e) for e in H2s.change_ring(RDF).eigenvalues()); sc2 = max(ev2); r2 = [e/sc2 for e in ev2]
    g2, i2 = max((r2[k+1]/max(r2[k], 1e-300), k + 1) for k in range(len(r2) - 1))
    print("leaderboard points:", len(lb), "; numerical rank of leaderboard points + ours:", len(r2) - i2, flush=True)
# upper bound: Bober's zero-sum bound on the analytic rank (conditional on GRH for L(E_t, s)); with BSD (rank = analytic
# rank) it bounds rank E_t(Q).
Em = Et.minimal_model()
for Delta in [1.0, 1.5, 2.0]:
    print("analytic rank upper bound (Delta = %s):" % Delta, Em.analytic_rank_upper_bound(max_Delta=Delta, adaptive=False),
          flush=True)
