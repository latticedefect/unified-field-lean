# Quick test (not a receipt). The width-4 construction at a general width lambda = sqrt(N), N = m1*n1 = m2*n2 with
# m_i > n_i >= 1 and m1 != m2:  a_i = sqrt(m_i/n_i),  e1 = a2 - 1/a2,  e2 = -(a1 - 1/a1),
#   U(tau) = 12 (e1 log a1 + e2 log a2) + 24 (e1 (S(a1 tau) - S(tau/a1)) + e2 (S(a2 tau) - S(tau/a2))),
#   S(z) = sum_{n>=1} log(1 - e^{2 pi i n z}).
# Claims: U(tau + lambda) = U(tau), U(-1/tau) = -U(tau), U(i) = 0, constant term c != 0.
import cmath, math, random
def S(z):
    q = cmath.exp(2j*math.pi*z); s = 0; p = 1
    for n in range(1, 200000):
        p *= q
        if abs(p) < 1e-18: break
        s += cmath.log(1 - p)
    return s
def make(m1, n1, m2, n2):
    a1, a2 = math.sqrt(m1/n1), math.sqrt(m2/n2)
    e1, e2 = a2 - 1/a2, -(a1 - 1/a1)
    c = 12*(e1*math.log(a1) + e2*math.log(a2))
    return (lambda t: c + 24*(e1*(S(a1*t) - S(t/a1)) + e2*(S(a2*t) - S(t/a2)))), c, math.sqrt(m1*n1)
random.seed(2)
for (m1, n1, m2, n2) in [(6,1,3,2), (8,1,4,2), (10,1,5,2), (12,1,4,3), (15,1,5,3), (16,1,8,2), (36,1,9,4), (18,2,12,3)]:
    U, c, lam = make(m1, n1, m2, n2)
    worst_p = worst_s = 0
    for _ in range(4):
        t = complex(random.uniform(-2, 2), random.uniform(0.4, 1.5))
        worst_p = max(worst_p, abs(U(t + lam) - U(t))); worst_s = max(worst_s, abs(U(-1/t) + U(t)))
    print("N=%3d (%d*%d = %d*%d) lambda=%.4f  c=%+.4f  |U(i)|=%.1e  period err=%.1e  S err=%.1e" % (m1*n1, m1, n1, m2, n2, lam, c, abs(U(1j)), worst_p, worst_s))
# the prime and prime-square cases have one factorization only; and a width without integrality fails:
U, c, lam = make(6,1,3,2)
print("N=6 at the wrong width 2.5:", abs(U(0.3+0.8j+2.5) - U(0.3+0.8j)))
print("N with d(N) >= 4 up to 40:", [N for N in range(1, 41) if sum(1 for d in range(1, N+1) if N % d == 0) >= 4])
