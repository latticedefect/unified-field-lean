# Quick test (not a receipt). Candidate non-constant weight-zero form at width 4:
#   U(tau) = 12 log 2 + 5 [L(2 tau) - L(tau/2)] + 2 [L(tau/4) - L(4 tau)],   L(z) = 2 pi i z + 24 sum_n log(1 - e^{2 pi i n z}),
# so exp(U) = 2^12 (Delta(2tau)/Delta(tau/2))^5 (Delta(tau/4)/Delta(4tau))^2, and h = U^2.
# Claims to test: U(tau + 4) = U(tau); U(-1/tau) = -U(tau); U(i) = 0; U not constant; |U| bounded by a power of 1/Im tau.
import cmath, math, random
def S(z, N=4000):
    q = cmath.exp(2j*math.pi*z); s = 0; p = 1
    for n in range(1, N):
        p *= q
        if abs(p) < 1e-18: break
        s += cmath.log(1 - p)
    return s
def U(t):
    # the linear terms 2 pi i tau (5(2 - 1/2) + 2(1/4 - 4)) cancel
    return 12*math.log(2) + 24*(5*(S(2*t) - S(t/2)) + 2*(S(t/4) - S(4*t)))
random.seed(1)
print("U(i) =", U(1j))
print("U(4i) =", U(4j), " 12 log 2 =", 12*math.log(2))
for _ in range(5):
    t = complex(random.uniform(-2, 2), random.uniform(0.3, 2))
    print("tau=%.3f%+.3fi  |U(tau+4)-U(tau)|=%.2e  |U(-1/tau)+U(tau)|=%.2e  U=%s" % (t.real, t.imag, abs(U(t+4)-U(t)), abs(U(-1/t)+U(t)), "%.4f%+.4fi" % (U(t).real, U(t).imag)))
print("width 2 would need U(tau+2)=U(tau):", abs(U(0.3+0.7j+2) - U(0.3+0.7j)))
for y in [1, 0.3, 0.1, 0.03]:
    m = max(abs(U(complex(x/7.0, y))) for x in range(-14, 15))
    print("y=%.2f  max|U| on the strip = %.3f   y*max = %.3f" % (y, m, y*m))
