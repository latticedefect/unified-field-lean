# Quick test of the clause SpeedOne on a free field of speed c and mass m on a circle of length L = 1:
# Phi(i tau) = sum_k exp(-i w_k tau) cos(2 pi k x) / (2 L w_k),  w_k = sqrt(m^2 + (2 pi c k)^2).
# Im Phi(i tau) should vanish for c|tau| < dist(x, 0) and not in general beyond it. Fejer weights damp the cut-off.
import numpy as np
K = 200000
k = np.arange(1, K + 1)
def im(c, m, x, t):
    w0, w = m, np.sqrt(m * m + (2 * np.pi * c * k) ** 2)
    f = 1 - k / (K + 1)
    return -(np.sin(w0 * t) / (2 * w0) + (f * np.sin(w * t) * np.cos(2 * np.pi * k * x) / w).sum())
print("c, m, x, tau, Im Phi(i tau); distance = min(x, 1-x)")
for c in (1.0, 0.5, 2.0):
    for x, t in ((0.3, 0.1), (0.3, 0.25), (0.3, 0.35), (0.3, 0.45)):
        print(c, 1.0, x, t, "%.6f" % im(c, 1.0, x, t))
