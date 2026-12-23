# Quick test: the zeros of the one-spin integral F_N(z) = int exp(z Re tr U) dU over SU(N) and U(N), and the cumulants of Re tr U.
# F = sum_k det[I_{i-j+k}(z)]_{N x N} for SU(N), the k = 0 term for U(N); I_n(z) is the n-th Fourier coefficient of exp(z cos t).
# Run: /opt/homebrew/bin/python3 su_n_one_site.py   (NumPy only, seconds)
import math
import numpy as np
M, K = 256, 24
T = 2 * np.pi * np.arange(M) / M
def F(N, z, su):
    I = np.fft.fft(np.exp(z * np.cos(T))) / M
    i = np.arange(N)
    return sum(np.linalg.det(I[(i[:, None] - i[None, :] + k) % M]) for k in (range(-K, K + 1) if su else [0]))
def cumulants(N, su):
    m = 32; w = np.exp(2j * np.pi * np.arange(m) / m); v = np.array([F(N, x, su) for x in w])
    c = [((v * w ** (-n)).mean().real) * math.factorial(n) for n in range(5)]
    _, m1, m2, m3, m4 = c
    return m1, m2 - m1**2, m3 - 3*m1*m2 + 2*m1**3, m4 - 4*m1*m3 - 3*m2**2 + 12*m1**2*m2 - 6*m1**4
def zeros(N, su, R=7.5):
    out = []
    for x in np.arange(-4, 4.1, 0.8):
        for y in np.arange(0.6, R, 0.8):
            a, b = complex(x, y), complex(x, y) + 1e-3
            fa, fb = F(N, a, su), F(N, b, su)
            for _ in range(40):
                if fb == fa: break
                a, b, fa = b, b - fb * (b - a) / (fb - fa), fb
                if not abs(b) < 12: break
                fb = F(N, b, su)
                if abs(b - a) < 1e-12: break
            if abs(b) < R and b.imag > 1e-6 and abs(b - a) < 1e-9 and all(abs(b - u) > 1e-5 for u in out): out.append(b)
    return sorted(out, key=abs)
for name, N, su in [("SU(2)", 2, 1), ("SU(3)", 3, 1), ("SU(4)", 4, 1), ("SU(5)", 5, 1), ("U(2)", 2, 0), ("U(3)", 3, 0)]:
    print(f"{name}: cumulants of Re tr U " + " ".join(f"{c + 0.0:+.6f}" for c in cumulants(N, su)))
    print("   zeros, Im > 0: " + ", ".join(f"{(0.0 if abs(w.real) < 1e-8 else w.real):+.5f}{w.imag:+.5f}i" for w in zeros(N, su)[:6]))
