"""Quick tests of the inequalities before formalising (exact sums / quadrature, no sampling evidence for the gap).
1. Ward4: the fourth-order identity  E[Phi'] = -R(m1 u2, m3 u4) - R(m1 u4, m3 u2)  for D = 3, 4: two free spins, one pinned triangle+.
2. Lieb-Ising with the far factor on A only:  <s_x s_y> <= sum K_bc <s_x s_b> <s_c s_y>_A, random K >= 0.
"""
import numpy as np, itertools
rng = np.random.default_rng(1)

# ---------- 1. Ward identity, by quadrature on S^2 x S^2 (D = 3) and Monte Carlo-free product rule for D = 4 ----------
def sphere_rule(D, n):
    if D == 3:
        z, wz = np.polynomial.legendre.leggauss(n); ph = 2*np.pi*np.arange(2*n)/(2*n)
        P = [(np.sqrt(1-a*a)*np.cos(p), np.sqrt(1-a*a)*np.sin(p), a) for a in z for p in ph]
        W = [w/2/(2*n) for w in wz for p in ph]
    if D == 4:   # Hopf coordinates: s = (sqrt(u) e^{i a}, sqrt(1-u) e^{i b}), u uniform on [0,1]
        z, wz = np.polynomial.legendre.leggauss(n); u = (z+1)/2; ph = 2*np.pi*np.arange(2*n)/(2*n)
        P = [(np.sqrt(v)*np.cos(a), np.sqrt(v)*np.sin(a), np.sqrt(1-v)*np.cos(b), np.sqrt(1-v)*np.sin(b)) for v in u for a in ph for b in ph]
        W = [w/2/(2*n)**2 for w in wz for a in ph for b in ph]
    return np.array(P), np.array(W)

def gens(D):
    def G(i, j):           # e_k x : (G s)_i = -s_j, (G s)_j = s_i
        M = np.zeros((D, D)); M[i, j] = -1; M[j, i] = 1; return M
    return G(1, 2), G(2, 0), G(0, 1)

def ward(D, n):
    a, b, c = gens(D)
    assert np.allclose(a@b-b@a, c) and np.allclose(a@c-c@a, -b)
    P, W = sphere_rule(D, n)
    V = 4; free = [0, 1]                       # sites 2, 3 pinned at random points
    J = rng.random((V, V)); J = J+J.T; np.fill_diagonal(J, 0)
    pins = rng.normal(size=(2, D)); pins /= np.linalg.norm(pins, axis=1)[:, None]
    f = [np.concatenate([rng.normal(size=2)+1j*rng.normal(size=2), [0, 0]]) for _ in range(4)]
    A = len(P); s0 = np.repeat(P, A, axis=0); s1 = np.tile(P, (A, 1)); w = np.repeat(W, A)*np.tile(W, A)
    S = [s0, s1, np.broadcast_to(pins[0], s0.shape), np.broadcast_to(pins[1], s0.shape)]
    def B(h, M):
        r = 0
        for x in range(V):
            for y in range(V):
                if x != y and h[x, y] != 0: r = r+0.5*J[x, y]*h[x, y]*np.einsum('ni,ij,nj->n', S[x], M, S[y])
        return r
    one = np.ones((V, V))
    g = w*np.exp(B(one, np.eye(D))); E = lambda F: np.sum(g*F)/np.sum(g)
    d = lambda k: k[None, :]-k[:, None]        # (df)(x,y) = f y - f x
    m = lambda k: (k[None, :]+k[:, None])/2
    ac = lambda M, N: (M@N+N@M)/2
    u = [d(k) for k in f]; M = [a, b, a, b]
    X = [B(u[i], M[i]) for i in range(4)]
    H = {(i, j): B(u[i]*u[j], ac(M[i], M[j])) for i in range(4) for j in range(i+1, 4)}
    b2 = b@b
    H3 = {(0, 1, 2): ac(a, ac(b, a)), (0, 1, 3): ac(a, b2), (0, 2, 3): ac(a, ac(a, b)), (1, 2, 3): ac(a, b2)}
    H3 = {k: B(u[k[0]]*u[k[1]]*u[k[2]], v) for k, v in H3.items()}
    H4 = B(u[0]*u[1]*u[2]*u[3], ac(a, ac(a, b2)))
    Phi = (X[0]*X[1]+H[0, 1])*(X[2]*X[3]+H[2, 3])+H[0, 2]*X[1]*X[3]+H[0, 3]*X[1]*X[2]+H[1, 2]*X[0]*X[3]+H[1, 3]*X[0]*X[2] \
        + H[0, 2]*H[1, 3]+H[0, 3]*H[1, 2]+H3[0, 1, 2]*X[3]+H3[0, 1, 3]*X[2]+H3[0, 2, 3]*X[1]+H3[1, 2, 3]*X[0]+H4
    R = lambda h, k: -E(B(h, c)*B(k, c)+B(h*k, c@c))
    lhs, rhs = E(Phi), -R(m(f[0])*u[1], m(f[2])*u[3])-R(m(f[0])*u[3], m(f[2])*u[1])
    return lhs, rhs
for D, n in ((3, 14), (4, 6)):
    l, r = ward(D, n); print(f"Ward4 D={D}: lhs {l:.10f} rhs {r:.10f} |diff| {abs(l-r):.2e}")

# ---------- 2. Lieb-Ising ----------
worst = -9; worstmono = -9
for trial in range(400):
    nA, nB = rng.integers(1, 5), rng.integers(1, 5); n = nA+nB
    K = rng.exponential(rng.choice([.1, .5, 2.]), (n, n))*(rng.random((n, n)) < .7); K = np.triu(K, 1); K = K+K.T
    def corr(idx):
        sg = np.array(list(itertools.product([1, -1], repeat=len(idx)))); k = K[np.ix_(idx, idx)]
        w = np.exp(.5*np.einsum('ni,ij,nj->n', sg, k, sg)); return np.einsum('n,ni,nj->ij', w, sg, sg)/w.sum()
    Aidx = list(range(nA)); Bidx = list(range(nA, n)); L = corr(Aidx+Bidx); CA = corr(Aidx)
    for x in Bidx:
        for y in Aidx:
            rhs = sum(K[b, c]*L[x, b]*CA[c, y] for b in Bidx for c in Aidx)
            worst = max(worst, L[x, y]-rhs)
    worstmono = max(worstmono, (CA-L[:nA, :nA]).max())
print("Lieb-Ising max(lhs-rhs)", worst, " monotonicity max(<>_A-<>)", worstmono)
