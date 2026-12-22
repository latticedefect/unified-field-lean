"""Quick test (not a receipt). arXiv:2612.30255: the radial potential x^n (A - B x + C x^2) against the Hecke quadratic,
the paper's own minimum (4.24)-(4.26), and the wall flux p3' = 20/3 mod 8."""
import math, random, itertools
from fractions import Fraction as Fr

# 1. window for a positive local minimum, general n: n(n+2)/(n+1)^2 < B^2/4AC < 1, i.e. 0 < sin(theta) < 1/(n+1)
def well(n, A, B, C):
    """local minimum of x^n (A - Bx + Cx^2) on x > 0, as (x, sign of V) or None"""
    d = ((n+1)*B)**2 - 4*n*(n+2)*A*C
    if B <= 0 or d <= 0: return None
    x = ((n+1)*B + math.sqrt(d)) / (2*(n+2)*C)
    return x, A - B*x + C*x*x
bad = 0
random.seed(1)
for _ in range(200000):
    n = random.randint(1, 9); A = random.uniform(.1, 5); C = random.uniform(.1, 5)
    th = random.uniform(0.001, 0.6); B = 2*math.sqrt(A*C)*math.cos(th)
    w = well(n, A, B, C)
    if abs(math.sin(th) - 1/(n+1)) < 1e-6: continue
    bad += ((w is not None and w[1] > 0) != (math.sin(th) < 1/(n+1)))
print("angle window mismatches:", bad)

# 2. the paper's minimum
pi = math.pi; q = (2*pi)**3; k2 = (2*pi)**8/2
X, Y, U, V, F, W, Z = 1.68236e6, 8276.37, 185.307, 122.617, 1243.52, 93.2368, 196.492
n1 = n2 = 2/3; g = 79966
a, lB = 4*F/(X*Y), 8*q/(U*V*F*Z)
h = [i + .5 for i in range(-8, 8)]
def casimir(dw):
    S = 0.0
    for jt in h:
        for js in h:
            b0 = (F*(jt - 5/6*js) + dw*W*js)**2 + (W*js)**2
            for ju in h[8:]:
                for jv in h[8:]:
                    for jz in h[8:]:
                        S += 8*(b0 + (U*ju)**2 + (V*jv)**2 + (Z*jz)**2)**(-5.5)
    return 256*k2*math.gamma(5.5)/(2*pi**5.5)*S
D = casimir(0)
A = (a-lB)**2/4 + 2*q/(3*Z*(X*U)**2)
r1, r2, r3 = q*n1/(X*V*W*Z), q*n2/(Y*U*W*Z), q*g/(X*Y*F*Z)
B = D - (r1**2 + r2**2)/4; C = r3**2/4
print("a/lB", a/lB, " A,B,C", A, B, C)
print("AC/B^2 =", A*C/B**2, " window (1/4, 49/192) =", 0.25, 49/192)
c = B/(2*math.sqrt(A*C)); s = math.sqrt(1-c*c) if c < 1 else float('nan')
print("sin(theta) =", s, " 1/7 =", 1/7, " rho=1 min?", well(6, A, B, C))
k2M = X*Y*U*V*F*W*Z/16  # kappa^2 M4^2
print("Vmin/M4^4 =", (A-B+C)/(k2M/k2), "paper 7.02e-35;  X/Y from (1.7):", math.sqrt(6*W*W*Z/q + U*U/V/V), X/Y)

# (4.15) with the paper's shears (4.25)
dx, dy, dw = 8.83e-8, 9.95e-6, -6.04e-4
E = ((a-lB)**2 + lB**2*(dx*dx+dy*dy+dw*dw) + (r1 - lB*dw*dx)**2 + (r2 + lB*dw*dy)**2 + (r3 - lB*dx*dy)**2)/4 \
    + 2*q/(3*Z*(X*U)**2) - casimir(dw)
print("Vmin/M4^4 with the shears =", E/(k2M/k2), " H4/M4 =", math.sqrt(E/(k2M/k2)/3), "paper 7.02e-35, 4.84e-18")

# 3. primes: Frobenius traces with a de Sitter well at n = 6: a^2 > 48 (4p - a^2)
ps = [p for p in range(2, 400) if all(p % d for d in range(2, int(p**.5)+1))]
print("first (p, a, a^2-4p):", [(p, a, a*a-4*p) for p in ps for a in range(1, int(2*p**.5)+1) if a*a > 48*(4*p-a*a)][:8])

# 4. flux: both cycles
def frac(x): return x - math.floor(x)
sol = [Fr(k, 3) for k in range(-60, 61) if frac((Fr(k,3)-8)/4) == Fr(2,3) and frac((Fr(k,3)-8)/8) == Fr(5,6)]
print("p3' from both cycles:", [str(x) for x in sol])
