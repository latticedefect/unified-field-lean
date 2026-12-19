# Quick test (not a receipt). Width sqrt(5), variable w = tau/sqrt(5), Fricke F(w) = -1/(5w), Q = e^{2 pi i w}, z = e^{2 pi i/5}.
#   PP(x, t) = (1 - e^{-2 pi i x}) prod_{m>=1} (1 - T^m e^{2 pi i x})(1 - T^m e^{-2 pi i x}),  T = e^{2 pi i t}
#   (the record's thetaProd at z = x + 1/2 + t/2).   K_g(w) = PP(g/5, w),   E_g(w) = PP(-g w, 5 w)   [no q-powers].
#   R(w) = (E_1/E_2)(w) / (K_1/K_2)(w)  -- a ratio of two PP at the same modulus on each side, so theta's constant cancels.
#   psi(w) = Q^{4} * R(w)^20 * D(w)/D(5w)  with D(t) = prod (1 - e^{2 pi i n t})^24   [= R^20 Delta(w)/Delta(5w) q-powers: 20*(1/5) + 1 - 5 = 0]
# Claims: psi(w+1) = psi(w); psi(Fw) psi(w) = const; |R(Fw) R(w)|?; psi(i inf) = ((1-z^2)/(1-z))^20; compare with psi at the fixed point.
import cmath, math, random
def PP(x, t):
    T = cmath.exp(2j*math.pi*t); e = cmath.exp(2j*math.pi*x); p = 1 - 1/e; m = 1
    while True:
        Tm = T**m
        p *= (1 - Tm*e)*(1 - Tm/e)
        if abs(Tm)*max(abs(e), 1/abs(e)) < 1e-18: break
        m += 1
    return p
def D(t):
    T = cmath.exp(2j*math.pi*t); p = 1; n = 1
    while abs(T**n) > 1e-18:
        p *= (1 - T**n)**24; n += 1
    return p
def K(g, w): return PP(g/5, w)
def E(g, w): return PP(-g*w, 5*w)      # e^{-2 pi i x} = Q^g
def Rr(w): return (E(1, w)/E(2, w))/(K(1, w)/K(2, w))
def lead(w):   # the q-power that makes E_1/E_2 the Rogers-Ramanujan quotient: E_1/E_2 has q-exponent 5(B2(1/5)-B2(2/5))/2 = 1/5
    return cmath.exp(2j*math.pi*w/5)
def psi(w): return (lead(w)*Rr(w))**20 * (cmath.exp(2j*math.pi*w)*D(w))/(cmath.exp(2j*math.pi*5*w)*D(5*w))
random.seed(5)
F = lambda w: -1/(5*w)
z = cmath.exp(2j*math.pi/5); phi = (1+math.sqrt(5))/2
for _ in range(4):
    w = complex(random.uniform(-0.4, 0.4), random.uniform(0.2, 0.6))
    r = lead(w)*Rr(w); rF = lead(F(w))*Rr(F(w))
    print("w=%.3f%+.3fi  psi(w+1)/psi(w)=%.6f%+.6fi  psi(Fw)psi(w)=%.6g%+.6gi  [r(Fw) r(w)] = %.8f%+.8fi" % (w.real, w.imag, (psi(w+1)/psi(w)).real, (psi(w+1)/psi(w)).imag, (psi(F(w))*psi(w)).real, (psi(F(w))*psi(w)).imag, (rF*r).real, (rF*r).imag))
w0 = complex(0, 1/math.sqrt(5))
print("5^12 =", 5**12, "  psi(w0)^2 =", psi(w0)**2, "  psi(w0) =", psi(w0))
print("psi(6i) =", psi(6j), "  ((1-z^2)/(1-z))^20 =", ((1-z*z)/(1-z))**20, "  phi^20 =", phi**20, "  5^6 =", 5**6)
print("|psi(i inf)| / |psi(w0)| = phi^20 / 5^6 =", phi**20/5**6)
