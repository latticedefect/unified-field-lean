# Quick test: the lattice integral of RH.YangMillsTheta.genusZ, sampled from Haar SU(2), against the sum of genusZ_hasSum.
# genus g, n + 1 plaquettes: faces U_1, U_1^-1 U_2, ..., U_n^-1 W with W = [a_1,b_1]...[a_g,b_g] (+-1). NumPy, seconds.
import numpy as np
rng = np.random.default_rng(7); N = 1_500_000
def haar(): q = rng.normal(size=(N, 4)); return q / np.linalg.norm(q, axis=1, keepdims=True)
def mul(a, b):
    r = np.empty_like(a); r[:, 0] = a[:, 0]*b[:, 0] - (a[:, 1:]*b[:, 1:]).sum(1)
    r[:, 1:] = a[:, :1]*b[:, 1:] + b[:, :1]*a[:, 1:] + np.cross(a[:, 1:], b[:, 1:]); return r
inv = lambda a: a * np.array([1., -1, -1, -1])
M = 256; T = 2*np.pi*np.arange(M)/M
I = lambda b: (np.fft.fft(np.exp(b*np.cos(T)))/M).real
print(" g faces flux beta |  sampled integral      |  theorem      | difference in standard errors")
for g, n, tw, b in [(0, 2, 0, 1.5), (0, 2, 1, 1.5), (1, 2, 0, 2.), (1, 2, 1, 2.), (2, 0, 0, 2.), (2, 1, 0, 3.), (2, 1, 1, 3.), (3, 1, 0, 2.5)]:
    W = np.zeros((N, 4)); W[:, 0] = (-1.)**tw
    for _ in range(g):
        a, c = haar(), haar(); W = mul(mul(mul(a, c), mul(inv(a), inv(c))), W)
    w = np.ones(N); prev = None
    for _ in range(n):
        U = haar(); w *= np.exp(b*(U if prev is None else mul(inv(prev), U))[:, 0]); prev = U
    w *= np.exp(b*(W if prev is None else mul(inv(prev), W))[:, 0])
    J = I(b); k = np.arange(40); Z1 = 2*J[1]/b
    th = ((-1.)**(k*tw) * (k + 1.)**(2 - 2*g) * (J[k + 1]/J[1])**(n + 1)).sum() * Z1**(n + 1)
    e = w.std()/N**.5; print(f" {g}   {n+1}    {tw}   {b:3.1f} | {w.mean():.5f} +- {e:.5f} | {th:.5f}      | {abs(w.mean()-th)/e:.1f}")
