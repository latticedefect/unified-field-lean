# Quick test of the clause SpeedOne on smeared fields. Circle of length L = 1, sharp-time field phi(h) of speed c and mass m:
#   <phi(h) e^{-i tau H} phi(f)> = sum_k conj(h_k) f_k e^{-i w_k tau} / (2 w_k),   w_k = sqrt(m^2 + (2 pi c k)^2).
# Its imaginary part governs the commutator of e^{i phi(h)} and e^{i phi(f)}(tau). It should vanish for c|tau| < distance of the supports
# and not beyond it, and the norm sum |h_k|^2/(2 w_k) should converge with the cut-off K. h, f: smooth bumps of radius 0.05 at 0.5 and 0.8,
# so the supports are 0.2 apart.
import numpy as np
M = 4096
x = np.arange(M) / M
def bump(q, r):
    d = np.cos(2 * np.pi * (x - q)) - np.cos(2 * np.pi * r)
    y = np.zeros(M); p = d > 1e-9; y[p] = np.exp(-(1 - np.cos(2 * np.pi * r)) / d[p]); return y
h, f = np.fft.fft(bump(0.5, 0.05)) / M, np.fft.fft(bump(0.8, 0.05)) / M
k = np.fft.fftfreq(M, 1 / M)
def corr(a, b, c, m, t, K):
    w = np.sqrt(m * m + (2 * np.pi * c * k) ** 2); s = abs(k) <= K
    return (np.conj(a) * b * np.exp(-1j * w * t) / (2 * w))[s].sum()
print("norm^2 of phi(h) vac at cut-off K:", ["%d: %.12e" % (K, corr(h, h, 1.0, 3.0, 0, K).real) for K in (32, 64, 256, 1024)])
print("c, m, tau, Im / norm^2  (supports 0.2 apart)")
n = corr(h, h, 1.0, 3.0, 0, 2000).real
for c in (1.0, 0.5, 2.0):
    for t in (0.05, 0.15, 0.19, 0.25, 0.3):
        print(c, 3.0, t, "%.3e" % (corr(h, f, c, 3.0, t, 2000).imag / n))
