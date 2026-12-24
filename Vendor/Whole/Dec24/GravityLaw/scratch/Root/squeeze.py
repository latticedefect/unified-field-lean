# Quick test: one Hilbert space with unitary e^{i Phi_tau(h)} at every time is possible for the free Gowdy field; one unitary U(tau, sigma)
# that carries Phi_sigma(h) to Phi_tau(h) is not.  Free field phi_tautau = e^{-2 tau} phi_thetatheta, t = e^{-tau}: mode k is
# u_k = sqrt(pi)/2 H0^{(2)}(k t), Wronskian (in tau) constant.  Law of Phi_tau in the vacuum: product of Gaussians of variance |u_k(t)|^2.
# Two such products are equivalent only if sum_k (r_k - 1)^2 < oo, r_k the ratio of the variances (Kakutani / Feldman-Hajek).
from mpmath import mp, hankel2, pi, sqrt, exp, mpf
mp.dps = 20
t0, t1 = exp(-mpf(0)), exp(-mpf(1))
var = lambda k, t: abs(sqrt(pi) / 2 * hankel2(0, k * t)) ** 2
for k in (1, 10, 100, 1000, 10000):
    print(k, "variance ratio tau=1 / tau=0:", mp.nstr(var(k, t1) / var(k, t0), 12), " e =", mp.nstr(exp(1), 12))
s = mpf(0)
for k in range(1, 2001):
    s += (var(k, t1) / var(k, t0) - 1) ** 2
    if k in (10, 100, 1000, 2000):
        print("sum_{k<=%d} (r_k-1)^2 =" % k, mp.nstr(s, 8))
