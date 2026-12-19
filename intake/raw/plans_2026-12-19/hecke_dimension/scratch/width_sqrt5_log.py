# Quick test (not a receipt) of the final formula to be proved in Lean, width sqrt(5):
#   w = tau/sqrt 5, Q = e^{2 pi i w}, z = e^{2 pi i/5}, phi = golden ratio, S(t) = sum_{n>=1} log(1 - e^{2 pi i n t})
#   A_g(w) = sum_{m>=1} [log(1 - z^g Q^m) + log(1 - z^{-g} Q^m)]
#   B_g(w) = sum_{m>=0} log(1 - Q^{5m+g}) + sum_{m>=1} log(1 - Q^{5m-g})
#   U(tau) = 20 log phi - 6 log 5 + 20 (B_1 - B_2 - A_1 + A_2)(w) + 24 (S(w) - S(5w))
# Claims: U(tau + sqrt 5) = U(tau); U(-1/tau) = -U(tau); U(i) = 0; U(iy) -> 20 log phi - 6 log 5 != 0.
import cmath, math, random
z = cmath.exp(2j*math.pi/5); phi = (1+math.sqrt(5))/2; r5 = math.sqrt(5)
def S(t):
    T = cmath.exp(2j*math.pi*t); s = 0; p = 1
    for n in range(1, 100000):
        p *= T
        if abs(p) < 1e-18: break
        s += cmath.log(1 - p)
    return s
def A(g, w):
    Q = cmath.exp(2j*math.pi*w); s = 0; p = 1
    for m in range(1, 100000):
        p *= Q
        if abs(p) < 1e-18: break
        s += cmath.log(1 - z**g*p) + cmath.log(1 - z**(-g)*p)
    return s
def B(g, w):
    Q = cmath.exp(2j*math.pi*w); s = 0
    for m in range(0, 100000):
        t = Q**(5*m+g)
        if abs(t) < 1e-18: break
        s += cmath.log(1 - t)
    for m in range(1, 100000):
        t = Q**(5*m-g)
        if abs(t) < 1e-18: break
        s += cmath.log(1 - t)
    return s
c0 = 20*math.log(phi) - 6*math.log(5)
def U(tau):
    w = tau/r5
    return c0 + 20*(B(1,w) - B(2,w) - A(1,w) + A(2,w)) + 24*(S(w) - S(5*w))
random.seed(7)
print("c0 = 20 log phi - 6 log 5 =", c0, "   U(i) =", U(1j), "   U(30i) =", U(30j))
for _ in range(5):
    t = complex(random.uniform(-1.5, 1.5), random.uniform(0.35, 1.6))
    print("tau=%.3f%+.3fi  |U(tau+sqrt5)-U(tau)|=%.1e  |U(-1/tau)+U(tau)|=%.1e  U=%.5f%+.5fi" % (t.real, t.imag, abs(U(t+r5)-U(t)), abs(U(-1/t)+U(t)), U(t).real, U(t).imag))
# the exchange constant: Q^{1/5} (eps_1/eps_2)(w) = c (kap_1/kap_2)(F w), eps_g = exp B_g, kap_g = (1 - z^{-g}) exp A_g
w = 0.13+0.41j; F = -1/(5*w)
lhs = cmath.exp(2j*math.pi*w/5)*cmath.exp(B(1,w)-B(2,w))
rhs = ((1-z**-1)/(1-z**-2))*cmath.exp(A(1,F)-A(2,F))
print("c = Q^{1/5} (eps1/eps2)(w) / (kap1/kap2)(Fw) =", lhs/rhs, "  c^2 =", (lhs/rhs)**2, "  z^-1 =", 1/z)
for y in [0.5, 0.2, 0.1, 0.05]:
    m = max(abs(U(complex(x/5.0, y))) for x in range(-11, 12))
    print("y=%.2f  max|U| = %.4f   y*max = %.4f" % (y, m, y*m))
