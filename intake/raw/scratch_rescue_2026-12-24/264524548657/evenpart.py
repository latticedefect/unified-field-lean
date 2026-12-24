import numpy as np
rng = np.random.default_rng(1)
bad = 0
for trial in range(20000):
    m = rng.integers(2, 12)
    roots = rng.normal(size=m) * rng.choice([1, 5, 0.2])
    c = np.poly(roots)[::-1]  # c[k] coeff of z^k
    ev = c[0::2]  # coeff of z^{2k}
    A = np.array([ev[k] * (-1)**k for k in range(len(ev))])  # R(x) = sum (-1)^k c_{2k} x^k, R(-z^2) = E(z)
    if np.allclose(A, 0): continue
    rr = np.roots(A[::-1]) if len(A) > 1 else []
    mx = max([abs(r.imag)/(1+abs(r)) for r in rr], default=0)
    if mx > 1e-6:
        bad += 1
        if bad < 4: print(m, roots, rr)
print("bad", bad)
