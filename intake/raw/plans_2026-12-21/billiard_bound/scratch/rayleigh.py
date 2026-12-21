"""Quick test of the energy bound on Hartnoll-Yang's table (0<x<1/2, x^2+y^2>1).
Rayleigh-Ritz: smallest E/N over w(x,y) * x^i * u^j * exp(-a(y-1)), w vanishing on the walls. Every value is an upper
bound for the lowest eigenvalue, so all must be above 4 pi^2 = 39.478."""
import numpy as np
gx, wx = np.polynomial.legendre.leggauss(40)
gt, wt = np.polynomial.legendre.leggauss(80)
x = (gx + 1) / 4; wx = wx / 4
L = 7.0
X, T = np.meshgrid(x, (gt + 1) / 2, indexing='ij')
Y0 = np.sqrt(1 - X**2); Y = Y0 + L * T
W = np.outer(wx, wt / 2) * L
def ritz(nx, ny, a):
    F, FX, FY = [], [], []
    w = X * (0.5 - X) * (X**2 + Y**2 - 1)
    wX = (0.5 - 2 * X) * (X**2 + Y**2 - 1) + X * (0.5 - X) * 2 * X
    wY = X * (0.5 - X) * 2 * Y
    u = (Y - 1) / L
    for i in range(nx):
        for j in range(ny):
            g = X**i * u**j * np.exp(-a * (Y - 1))
            gX = (i * X**(i - 1) if i else 0) * u**j * np.exp(-a * (Y - 1))
            gY = X**i * ((j * u**(j - 1) / L if j else 0) - a * u**j) * np.exp(-a * (Y - 1))
            f = w * g; n = np.sqrt((f**2 / Y**2 * W).sum())
            F.append(f / n); FX.append((wX * g + w * gX) / n); FY.append((wY * g + w * gY) / n)
    F, FX, FY = (np.array(v).reshape(len(v), -1) for v in (F, FX, FY))
    ww = W.ravel(); yy = Y.ravel()
    N = (F * ww / yy**2) @ F.T; Ex = (FX * ww) @ FX.T; E = Ex + (FY * ww) @ FY.T
    d, U = np.linalg.eigh(N); k = d > 1e-11 * d[-1]; S = U[:, k] / np.sqrt(d[k])
    return np.linalg.eigvalsh(S.T @ Ex @ S)[0], np.linalg.eigvalsh(S.T @ E @ S)[0]
print('4 pi^2 =', 4 * np.pi**2)
for nx, ny in [(1, 1), (3, 3), (5, 5), (7, 8)]:
    ex, e = ritz(nx, ny, 5.0)
    print(f'basis {nx}x{ny}: min of the x-energy / norm = {ex:.4f}, min energy / norm = {e:.4f}')
