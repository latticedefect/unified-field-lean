# Quick test (not a receipt): the SU(2) Wilson weights W_k(b) = I_{k+1}(b)/I_1(b), their weak-coupling rate, the lattice
# torus sum at A = 2 b t plaquettes against sum_{n>=1} exp(-(n^2-1) t), and the Mellin transform at s = 1 against zeta(2).
import math
def weights(b, K):   # downward recursion I_{n-1} = I_{n+1} + (2n/b) I_n
    N = K + 60 + int(6 * math.sqrt(b)); v = [0.0] * (N + 2); v[N] = 1e-280
    for n in range(N, 1, -1):
        v[n - 1] = v[n + 1] + 2 * n / b * v[n]
        if v[n - 1] > 1e200: v = [x * 1e-200 for x in v]
    return [v[k + 1] / v[1] for k in range(K)]
print('b(1 - W_1), limit 3/2:', [round(b * (1 - weights(b, 3)[1]), 5) for b in (10, 100, 1000, 10000)])
for t in (0.05, 0.3, 1.0):
    cont = sum(math.exp(-(n * n - 1) * t) for n in range(1, 200))
    print('t', t, 'lattice at b = 20, 200, 2000:', [round(sum(w ** round(2 * b * t) for w in weights(b, 80)), 6) for b in (20, 200, 2000)], 'continuum', round(cont, 6))
h = 4e-3; tot = 0.0
for i in range(-3500, 1000):
    x = math.exp(i * h); tot += h * x * sum(math.exp(-n * n * x) for n in range(1, min(8000, int(7 / math.sqrt(x)) + 2)))
print('Mellin at s = 1 over t > e^-14:', round(tot, 6), '+ tail', round(math.sqrt(math.pi) * math.exp(-7) - math.exp(-14) / 2, 6), '; zeta(2) =', round(math.pi ** 2 / 6, 6))
