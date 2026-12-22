"""Quick test: De Clerck-Hartnoll-Yang 2507.08788 eq. 115 against RH.PrimonAverage.primonAverage_inside.

primonAverage_inside (Lean, real rho): int_0^pi log(1 - 2 sqrt q cos th rho + q rho^2) dmu_q = -((q - 1)/2) log(1 - rho^2),
for q rho^2 < 1. With r = sqrt q rho this is  <log(1 - x r + r^2)> = -((q - 1)/2) log(1 - r^2/q),  x = 2 cos th.
DCHY's (115) needs complex r = e^{-i n arg P} |P|^{-s} and q = |P|^2. This script integrates the left side numerically
(principal logs of the two factors 1 - r e^{+-i th}, each with positive real part for |r| < 1) and compares.
Usage: python3 -I dchy_complex_average.py
"""
import cmath
import math


def mu(q, th):
    x = 2 * math.cos(th)
    dens_x = (1 + q) * math.sqrt(max(4 - x * x, 0.0)) / (2 * math.pi * ((math.sqrt(q) + 1 / math.sqrt(q)) ** 2 - x * x))
    return dens_x * 2 * math.sin(th)


def lhs(q, r, N=20000):
    h = math.pi / N
    tot = 0
    for k in range(N + 1):
        th = k * h
        w = 1 if k in (0, N) else (4 if k % 2 else 2)
        val = cmath.log(1 - r * cmath.exp(1j * th)) + cmath.log(1 - r * cmath.exp(-1j * th))
        tot += w * val * mu(q, th)
    return tot * h / 3


def rhs(q, r):
    return -((q - 1) / 2) * cmath.log(1 - r * r / q)


cases = []
for name, P in [("1+i (|P|^2=2)", complex(1, 1)), ("2+i (|P|^2=5)", complex(2, 1)), ("3 inert (|P|^2=9)", complex(3, 0)),
                ("2+3w Eisenstein (|P|^2=7)", complex(2 - 1.5, 3 * math.sqrt(3) / 2))]:
    q = abs(P) ** 2
    for s in (0.6, 1.0, 2.0):
        for n in (0, 1, 2, 4, 6):
            r = cmath.exp(-1j * n * cmath.phase(P)) * abs(P) ** (-s)
            L, Rr = lhs(q, r), rhs(q, r)
            cases.append(abs(L - Rr))
            print(f"{name:<28} s={s:<4} n={n:<2}  lhs={L.real:+.12f}{L.imag:+.12f}i  rhs={Rr.real:+.12f}{Rr.imag:+.12f}i  |diff|={abs(L - Rr):.2e}")
print(f"cases: {len(cases)}; largest |diff|: {max(cases):.2e}")
