# Quick tests of Lisi arXiv:2609.12112 sections 2-4, 6, 11 on the paper's own tables (eq. 2.1).
from itertools import product, combinations
h = QQ(1)/2
def table(rows, n):
    # rows[a][b] = (sign, index) for e_a e_b
    M = {}
    for a in range(n):
        for b in range(n):
            s, c = rows[a][b]; M[(a, b)] = (s, c)
    return M
def parse(txt):
    out = []
    for line in txt.strip().split('\n'):
        r = []
        for tok in line.split():
            s = -1 if tok.startswith('-') else 1
            r.append((s, int(tok.lstrip('-+')[1:])))
        out.append(r)
    return out
O = parse("""
e0 e1 e2 e3 e4 e5 e6 e7
e1 -e0 e4 e7 -e2 e6 -e5 -e3
e2 -e4 -e0 e5 e1 -e3 e7 -e6
e3 -e7 -e5 -e0 e6 e2 -e4 e1
e4 e2 -e1 -e6 -e0 e7 e3 -e5
e5 -e6 e3 -e2 -e7 -e0 e1 e4
e6 e5 -e7 e4 -e3 -e1 -e0 e2
e7 e3 e6 -e1 e5 -e4 -e2 -e0""")
Os = parse("""
e0 e1 e2 e3 e4 e5 e6 e7
e1 -e0 e3 -e2 -e5 e4 -e7 e6
e2 -e3 -e0 e1 -e6 e7 e4 -e5
e3 e2 -e1 -e0 -e7 -e6 e5 e4
e4 e5 e6 e7 e0 e1 e2 e3
e5 -e4 -e7 e6 -e1 e0 e3 -e2
e6 e7 -e4 -e5 -e2 -e3 e0 e1
e7 -e6 e5 -e4 -e3 e2 -e1 e0""")
Hq = parse("""
e0 e1 e2 e3
e1 -e0 e3 -e2
e2 -e3 -e0 e1
e3 e2 -e1 -e0""")
Hs = parse("""
e0 e1 e2 e3
e1 e0 e3 e2
e2 -e3 -e0 e1
e3 -e2 -e1 e0""")
C = parse("e0 e1\ne1 -e0"); Cs = parse("e0 e1\ne1 e0")
def mul(T, x, y):
    n = len(T); z = [0]*n
    for a in range(n):
        if x[a] == 0: continue
        for b in range(n):
            if y[b] == 0: continue
            s, c = T[a][b]; z[c] += s*x[a]*y[b]
    return vector(QQ, z)
def conj(x): return vector(QQ, [x[0]] + [-c for c in x[1:]])
def metric(T): return [T[a][a][0]*(1 if a == 0 else -1) for a in range(len(T))]   # n_aa = e~_a e_a
names = [('C', C), ('H', Hq), ('O', O), ("C'", Cs), ("H'", Hs), ("O'", Os)]
print("== eq (2.1)-(2.3): composition, metric, Clifford relation")
for nm, T in names:
    n = len(T); nn = metric(T)
    # composition: N(xy) = N(x)N(y), N(x) = sum n_aa x_a^2
    N = lambda x: sum(nn[a]*x[a]**2 for a in range(n))
    ok = all(N(mul(T, x, y)) == N(x)*N(y) for x, y in [(vector(QQ, [randint(-3, 3) for _ in range(n)]), vector(QQ, [randint(-3, 3) for _ in range(n)])) for _ in range(40)])
    # (2.2): (Gamma_c)^b_a = M_ca^{b~} = s_b * (coeff of e_b in e_c e_a)
    s = [1] + [-1]*(n-1)
    G = []
    for c in range(n):
        Mc = matrix(QQ, n, n)
        for a in range(n):
            sg, b = T[c][a]; Mc[b, a] = s[b]*sg
        G.append(Mc)
    Gb = [nn[c]*G[c].transpose() for c in range(n)]
    gam = [block_matrix([[zero_matrix(QQ, n), -Gb[c]], [G[c], zero_matrix(QQ, n)]]) for c in range(n)]
    cliff = all(gam[a]*gam[b] + gam[b]*gam[a] == -2*nn[a]*(1 if a == b else 0)*identity_matrix(QQ, 2*n) for a in range(n) for b in range(n))
    # (2.4)/(3.1): T(v,psi,chi) = (chi~, v psi) cyclic
    def Tf(v, p, c): x = conj(c); y = mul(T, v, p); return sum(nn[a]*x[a]*y[a] for a in range(n))   # (x~,y) with (,) the metric pairing
    def Tri(v, p, c):
        # T(v,psi,chi) = (chi~, v psi), (x,y) = sum n_aa x_a y_a
        y = mul(T, v, p); cc = conj(c)
        return sum(nn[a]*cc[a]*y[a] for a in range(n))
    cyc = all(Tri(v, p, c) == Tri(p, c, v) for v, p, c in [tuple(vector(QQ, [randint(-3, 3) for _ in range(n)]) for _ in range(3)) for _ in range(40)])
    alt = all(mul(T, x, mul(T, x, y)) == mul(T, mul(T, x, x), y) for x, y in [(vector(QQ, [randint(-2, 2) for _ in range(n)]), vector(QQ, [randint(-2, 2) for _ in range(n)])) for _ in range(20)])
    print(nm, "metric", nn, " composition:", ok, " Clifford (2.3):", cliff, " cyclic T (2.4/3.1):", cyc, " left-alternative:", alt)
print("== eq (3.4): t^{uw} preserves T (octonions, rational units u, w)")
def Tri(v, p, c): y = mul(O, v, p); cc = conj(c); return sum(cc[a]*y[a] for a in range(8))
u = vector(QQ, [h, h, h, h, 0, 0, 0, 0]); w = vector(QQ, [0, h, 0, -h, h, 0, h, 0])
print("|u|^2, |w|^2:", u*u, w*w)
ok = True
for _ in range(50):
    v, p, c = [vector(QQ, [randint(-3, 3) for _ in range(8)]) for _ in range(3)]
    v2 = mul(O, conj(w), mul(O, u, p)); p2 = mul(O, mul(O, c, u), conj(w)); c2 = mul(O, mul(O, w, mul(O, mul(O, conj(u), v), conj(u))), w)
    ok &= Tri(v2, p2, c2) == Tri(v, p, c)
print("t^{uw}: T(v',psi',chi') = T(v,psi,chi):", ok)
ok = all(Tri(v, p, c) == Tri(p, c, v) for v, p, c in [tuple(vector(QQ, [randint(-3, 3) for _ in range(8)]) for _ in range(3)) for _ in range(30)])
print("canonical t: (v,psi,chi) -> (psi,chi,v) preserves T:", ok)
print("== §4.3: 28x28 so(8) triality t^{cd}_{ab} = (1/2 Gamma^c Gammabar^d)_{ab}")
n = 8; s = [1] + [-1]*7
G = []
for c in range(n):
    Mc = matrix(QQ, n, n)
    for a in range(n):
        sg, b = O[c][a]; Mc[b, a] = s[b]*sg
    G.append(Mc)
pairs = list(combinations(range(8), 2))
T28 = matrix(QQ, 28, 28)
for j, (a, b) in enumerate(pairs):
    for i, (c, d) in enumerate(pairs):
        # t^{cd}_{ab} = (1/2 Gamma^c Gammabar^d)_{ab} antisymmetrised over (c,d)
        A = (h*h*G[c]*G[d].transpose())[a, b]; B = (h*h*G[d]*G[c].transpose())[a, b]
        T28[i, j] = A - B   # coefficient of gamma_cd (c<d) in the image of gamma_ab, using 1/2 sum over ordered pairs
print("T28 orthogonal:", T28*T28.transpose() == 1, " T28^3 == 1:", T28^3 == 1, " T28 != 1:", T28 != 1, " trace:", T28.trace())
print("== §11: Ad_t, t = -1/2(e0+e1+e2+e3), in the paper's octonion table")
t = vector(QQ, [-h, -h, -h, -h, 0, 0, 0, 0])
t3 = mul(O, t, mul(O, t, t)); print("t^3 =", t3)
tinv = conj(t)   # |t| = 1
def Ad(x): return mul(O, mul(O, t, x), tinv)
E = [vector(QQ, [1 if i == j else 0 for i in range(8)]) for j in range(8)]
A = matrix(QQ, [Ad(e) for e in E])   # rows = images of e_0..e_7
print(A)
aut = all(Ad(mul(O, x, y)) == mul(O, Ad(x), Ad(y)) for x, y in [(vector(QQ, [randint(-3, 3) for _ in range(8)]), vector(QQ, [randint(-3, 3) for _ in range(8)])) for _ in range(40)])
print("Ad_t automorphism of the paper's O:", aut, " Ad_t^3 = 1:", A^3 == 1)
print("== display 136: quaternion t = -1/2(e0+e1+e2+e3): t^3 = e0, t e1 t^- = e2, t e2 t^- = e3, t e3 t^- = e1")
tq = vector(QQ, [-h, -h, -h, -h]); tqi = conj(tq)
Eq = [vector(QQ, [1 if i == j else 0 for i in range(4)]) for j in range(4)]
Adq = lambda x: mul(Hq, mul(Hq, tq, x), tqi)
print("t^3 = e0:", mul(Hq, tq, mul(Hq, tq, tq)) == Eq[0], " cycles:", Adq(Eq[1]) == Eq[2], Adq(Eq[2]) == Eq[3], Adq(Eq[3]) == Eq[1])
print("== display 138: Ad'_t on the split octonions O'")
Ad2 = lambda x: mul(Os, mul(Os, t, x), conj(t))
A2 = matrix(QQ, [Ad2(e) for e in E]); print(A2)
aut2 = all(Ad2(mul(Os, x, y)) == mul(Os, Ad2(x), Ad2(y)) for x, y in [(vector(QQ, [randint(-3, 3) for _ in range(8)]), vector(QQ, [randint(-3, 3) for _ in range(8)])) for _ in range(40)])
print("Ad'_t automorphism of O':", aut2, " order 3:", A2^3 == 1)
print("== split quaternions: t' = -1/2(e0' - sqrt3 e2') rotates 120 degrees in the e1'-e3' plane")
K.<s3> = QuadraticField(3)
def mulK(T, x, y):
    n = len(T); z = [K(0)]*n
    for a in range(n):
        for b in range(n):
            sg, c = T[a][b]; z[c] += sg*x[a]*y[b]
    return vector(K, z)
tp = vector(K, [-1/2, 0, s3/2, 0])
# inverse: conjugate / norm, norm with metric (1,-1,1,-1): e2'^2 = -e0 so e2' has norm +1
nm = [1, -1, 1, -1]; Nt = sum(nm[a]*tp[a]^2 for a in range(4))
tpi = vector(K, [tp[0]] + [-c for c in tp[1:]]) / Nt
EK = [vector(K, [1 if i == j else 0 for i in range(4)]) for j in range(4)]
img = [mulK(Hs, mulK(Hs, tp, e), tpi) for e in EK]
print("N(t') =", Nt, " t'^3 =", mulK(Hs, tp, mulK(Hs, tp, tp)), " images of e0..e3:", img)
print("== magic square dimensions, eqs. (5.x), (7.1), (8.1), (9.1)")
tri = {'R': 0, 'C': 2, 'H': 9, 'O': 28}; dimD = {'R': 1, 'C': 2, 'H': 4, 'O': 8}
for a in 'RCHO':
    print(a, [tri[a] + tri[b] + 3*dimD[a]*dimD[b] for b in 'RCHO'])
print("e8 Theta (6.1) compact: so(14)+u(1) =", 91 + 1, " g_{+1} = 14 + 64 =", 14 + 64, " total", 92 + 2*78)
