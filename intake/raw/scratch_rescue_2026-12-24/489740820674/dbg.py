import cmath, math
def B2(x): return x*x - x + 1/6
def siegel(a1, a2, tau, M=4000):
    # Kubert-Lang: g_a(tau) = -q^{B2(a1)/2} e^{pi i a2 (a1-1)} prod_{n>=0}(1 - q^{n+a1} e^{2 pi i a2}) prod_{n>=1}(1 - q^{n-a1} e^{-2 pi i a2})
    q = lambda x: cmath.exp(2j*math.pi*tau*x)
    z = cmath.exp(2j*math.pi*a2)
    p = -q(B2(a1)/2)*cmath.exp(1j*math.pi*a2*(a1-1))
    for n in range(0, M):
        t = q(n+a1)
        p *= (1 - t*z)
        if n >= 1: p *= (1 - q(n-a1)/z)
        if abs(t) < 1e-17 and n > 3: break
    return p
N, g = 5, 1
for w in [0.3+0.4j, -0.2+0.3j, 0.1+0.5j]:
    S = -1/w
    # test the basic law g_a(S tau) = eps * g_{aS}(tau) with both conventions for aS
    a = (g/N, 0.0)
    lhs = siegel(a[0], a[1], S)
    r1 = lhs / siegel(0.0, (-g/N) % 1, w)     # aS = (a2, -a1)
    r2 = lhs / siegel(0.0, (g/N) % 1, w)      # aS = (-a2, a1) -> (0, g/N)
    print("w=%s  g_(g/N,0)(-1/w) / g_(0,-g/N)(w) = %.6f%+.6fi   / g_(0,g/N)(w) = %.6f%+.6fi" % (w, r1.real, r1.imag, r2.real, r2.imag))
