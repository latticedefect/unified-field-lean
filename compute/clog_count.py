"""How many clogs a block holds when it doubles, side 2 to side 4 (SU(2), Monte Carlo).

r_L(b) = Z(two crossed units) / Z(one unit) on the block of side L at the coupling b.  With clogs scattered like rare
events their mean number n has r = tanh n.  d(log r)/db = -(mean action crossed - mean action one unit), and r = 1 at b = 0.
Printed: log r_2, log r_4, n_2, n_4 and the change of log r at the doubling.
Usage: python3 compute/clog_count.py [sweeps]      (under a minute with the default; 900 sweeps, four minutes, gave)
  b     2.00   2.25   2.50   2.75   3.00   3.50   4.00     change of log r from side 2 to side 4, each +- 0.12 to 0.17
      +1.65  +2.02  +1.52  +0.93  +0.47  -0.22  -0.80     at b = 2.00 the block of side 4 is full of clogs, r_4 = 1 within the error
"""
import sys, math, numpy as np
from multiprocessing import Pool

def mul(a, b):
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]; b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack((a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0), -1)
def dag(a): return a * np.array([1, -1, -1, -1], a.dtype)

def signs(L, planes):
    s = np.ones((L,)*4 + (4, 4), np.float32)
    for m, n in planes:
        idx = [slice(None)]*4; idx[m] = 0; idx[n] = 0
        s[tuple(idx) + (m, n)] = -1; s[tuple(idx) + (n, m)] = -1
    return s

def heat(rng, k):
    """a0 with density sqrt(1-a0^2) exp(k a0), Kennedy and Pendleton; plain rejection where k is small."""
    a0 = np.empty(k.shape, np.float32); todo = np.ones(k.shape, bool)
    while todo.any():
        q = k[todo]; r = rng.random((4, q.size)) + 1e-300; big = q > 1.5
        x = -(np.log(r[0]) + np.cos(2*np.pi*r[1])**2 * np.log(r[2])) / np.maximum(q, 1e-9)
        c = np.where(big, 1 - x, 2*r[0] - 1)
        ok = np.where(big, (r[3]**2 <= 1 - x/2) & (x < 2), r[3] <= np.sqrt(np.maximum(1 - c*c, 0)) * np.exp(np.minimum(q*(c-1), 0)))
        i = np.flatnonzero(todo.ravel())[ok]; a0.ravel()[i] = c[ok]; todo.ravel()[i] = False
    return a0

def run(job):
    L, beta, planes, R, sweeps, seed = job
    rng = np.random.default_rng(seed); s = signs(L, planes)
    U = np.zeros((R,) + (L,)*4 + (4, 4), np.float32); U[..., 0] = 1
    par = np.indices((L,)*4).sum(0) % 2; fwd = lambda f, m: np.roll(f, -1, m+1); bwd = lambda f, m: np.roll(f, 1, m+1); out = []
    for t in range(sweeps):
        for m in range(4):
            for p in (0, 1):
                A = 0
                for n in range(4):
                    if n == m: continue
                    V, W = U[..., m, :], U[..., n, :]
                    up = mul(mul(fwd(W, m), dag(fwd(V, n))), dag(W)) * s[..., m, n][None, ..., None]
                    g = mul(mul(dag(fwd(W, m)), dag(V)), W) * s[..., m, n][None, ..., None]
                    A = A + up + bwd(g, n)
                k = np.sqrt((A**2).sum(-1)); a0 = heat(rng, beta*k)
                v = rng.normal(size=k.shape + (3,)).astype(np.float32); v *= (np.sqrt(np.maximum(1-a0**2, 0)) / np.sqrt((v**2).sum(-1)))[..., None]
                new = mul(np.concatenate((a0[..., None], v), -1), dag(A / k[..., None]))
                sel = np.broadcast_to(par == p, k.shape); X = U[..., m, :].copy(); X[sel] = new[sel]
                U[..., m, :] = X / np.sqrt((X**2).sum(-1))[..., None]
        if t >= sweeps // 4:
            S = 0
            for m in range(4):
                for n in range(m+1, 4):
                    P = mul(mul(U[..., m, :], fwd(U[..., n, :], m)), dag(mul(U[..., n, :], fwd(U[..., m, :], n))))
                    S = S + (1 - s[..., m, n][None] * P[..., 0]).sum((1, 2, 3, 4))
            out.append(S)
    a = np.array(out, np.float64)
    return a.mean(), a.mean(0).std() / math.sqrt(R)

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    grid = [0.75, 1.25, 1.75, 2.0, 2.25, 2.5, 2.75, 3.0, 3.5, 4.0]; one, two = ((0, 1),), ((0, 1), (2, 3))
    jobs = [(L, b, pl, 48 if L == 4 else 256, n if L == 4 else 4*n, 7*i+j+100*L) for L in (2, 4) for i, b in enumerate(grid) for j, pl in enumerate((one, two))]
    with Pool(8) as pool: res = dict(zip([(j[0], j[1], len(j[2])) for j in jobs], pool.map(run, jobs, chunksize=1)))
    D = {L: [(res[L, b, 2][0]-res[L, b, 1][0], math.hypot(res[L, b, 2][1], res[L, b, 1][1])) for b in grid] for L in (2, 4)}
    print(' beta   price seen L=2      L=4        log r_2  log r_4   clogs n_2   n_4      change of log r')
    lr = {2: 0.0, 4: 0.0}; var = {2: 0.0, 4: 0.0}; prev = {2: (0, 0.0, 0.0), 4: (0, 0.0, 0.0)}
    for i, b in enumerate(grid):
        for L in (2, 4):
            b0, d0, e0 = prev[L]; d, e = D[L][i]
            lr[L] -= (b-b0)*(d+d0)/2; var[L] += ((b-b0)/2)**2*(e*e+e0*e0); prev[L] = (b, d, e)
        cnt = ['   many' if lr[L] > -0.1 else '%7.4f' % math.atanh(math.exp(lr[L])) for L in (2, 4)]
        print('%5.2f  %6.3f +- %.3f  %6.3f +- %.3f  %7.3f %8.3f   %s  %s   %+7.3f +- %.2f' % (b, *D[2][i], *D[4][i], lr[2], lr[4], *cnt, lr[4]-lr[2], math.sqrt(var[2]+var[4])))
