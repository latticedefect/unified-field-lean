# Quick test of `Recollapse` and of `attractor` on random initial data. Direction s = -t (away from the singularity) and s = t -> -infinity.
import numpy as np
from scipy.integrate import solve_ivp
rng = np.random.default_rng(1)
def force(b):
    x = np.exp(2*b); return np.array([((x[1]-x[2])**2-x[0]**2)/2, ((x[2]-x[0])**2-x[1]**2)/2, ((x[0]-x[1])**2-x[2]**2)/2])
def V(b):
    x = np.exp(2*b); return (x@x)/2-(x[0]*x[1]+x[1]*x[2]+x[2]*x[0])
f = lambda t, y: np.concatenate([y[3:], force(y[:3])])
ev = lambda t, y: y[3:].sum()
ev.terminal = True
n = fail = 0; smax = 0
while n < 300:
    b = rng.uniform(-3, 1, 3); p, q = rng.uniform(-1, 1, 2)*np.exp(rng.uniform(-3, 1))
    if abs(p+q) < 1e-6: continue
    r = (V(b)/2-p*q)/(p+q)            # dewitt(v) + V = 0
    if p+q+r <= 1e-9: continue
    s = solve_ivp(f, (0, 1e6), np.concatenate([b, [p, q, r]]), events=ev, rtol=1e-10, atol=1e-12, method='LSODA')
    n += 1
    if len(s.t_events[0]) == 0: fail += 1
    else: smax = max(smax, s.t_events[0][0])
print(f"expanding data: {n}; expansion reached 0 in {n-fail}; largest time {smax:.1f}")
b = np.array([0., -1., -2.]); v = np.array([1., 1., (V(b)/2-1)/2])
s = solve_ivp(lambda t, y: -f(t, y), (0, 3000), np.concatenate([b, v]), rtol=1e-11, atol=1e-13, method='LSODA', dense_output=True)
for t in [0, 10, 100, 1000, 3000]:
    y = s.sol(t); m = np.exp(2*y[:3])/y[3:].sum()
    print(f"t = -{t}: n0n1 = {m[0]*m[1]:.3e}, n1n2 = {m[1]*m[2]:.3e}, n2n0 = {m[2]*m[0]:.3e}, constraint {(-2*(y[3]*y[4]+y[4]*y[5]+y[5]*y[3])+V(y[:3]))/y[3:].sum()**2:.1e}")
