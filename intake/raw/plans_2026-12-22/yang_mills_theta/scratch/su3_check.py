# Quick test (not a receipt): the SU(3) torus. Irreps (a, b), Casimir C2 = (a^2 + b^2 + ab + 3a + 3b)/3, triality (a + 2b) mod 3.
# (1) C2 + 1 = (m^2 + mn + n^2)/3 with m = a + 1, n = b + 1; (2) E(s) = sum_{m,n>=1} (m^2+mn+n^2)^-s against
# zeta(s) L(s, chi_-3) - zeta(2s); (3) the twisted sectors sum omega^(k (m - n)) N^-s against candidate L-functions.
import math, cmath
def C2(a, b): return (a * a + b * b + a * b + 3 * a + 3 * b) / 3
print('Casimir shift holds on 0..30:', all(abs(C2(a, b) + 1 - ((a + 1) ** 2 + (a + 1) * (b + 1) + (b + 1) ** 2) / 3) < 1e-12 for a in range(31) for b in range(31)))
print('C2 values (fundamental, adjoint):', C2(1, 0), C2(1, 1))
chi = lambda n: 0 if n % 3 == 0 else (1 if n % 3 == 1 else -1)
def zeta(s, M=200000): return sum(k ** -s for k in range(1, M)) + M ** (1 - s) / (s - 1)
def L3(s, M=200000): return sum(chi(k) * k ** -s for k in range(1, M))
def E(s, M=3000, w=None):
    tot = 0
    for m in range(1, M):
        for n in range(1, M - m):
            N = m * m + m * n + n * n
            tot += (w(m, n) if w else 1) * N ** -s
    return tot
for s in (2.0, 3.0):
    print(f's = {s}: E(s) = {E(s):.8f}   zeta L(chi_-3) - zeta(2s) = {zeta(s) * L3(s) - zeta(2 * s):.8f}')
# r(N) in the open cone versus sum_{d|N} chi(d) - [N square]
def cone(N): return sum(1 for m in range(1, N + 1) for n in range(1, N + 1) if m * m + m * n + n * n == N)
ok = all(cone(N) == sum(chi(d) for d in range(1, N + 1) if N % d == 0) - (1 if int(math.isqrt(N)) ** 2 == N else 0) for N in range(1, 400))
print('cone count = sum_{d|N} chi_-3(d) - [N square] for N < 400:', ok)
om = cmath.exp(2j * math.pi / 3)
for s in (2.0, 3.0):
    Et = E(s, 1500, lambda m, n: om ** ((m - n) % 3))
    print(f's = {s}: twisted sector sum = {Et.real:.8f} {Et.imag:+.2e}i ;  zeta(s) L(chi_-3) -> {zeta(s) * L3(s):.6f}, zeta(2s) = {zeta(2 * s):.6f}, 3^-s = {3 ** -s:.6f}')
