# Quick test (not a receipt): the SU(2) torus at the coupling matched to degree q, W_1(b) = 2 sqrt(q)/(q + 1), eta = log(q)/2.
# (1) q -> 1 with A = 6t/eta^2 plaquettes; (2) for a prime p, the N x N torus at q = p^(1/N), against area t = (log p)^2/24.
import math
def W(b, K):
    N = K + 60 + int(6 * math.sqrt(b)); v = [0.0] * (N + 2); v[N] = 1e-280
    for n in range(N, 1, -1):
        v[n - 1] = v[n + 1] + 2 * n / b * v[n]
        if v[n - 1] > 1e200: v = [x * 1e-200 for x in v]
    return [v[k + 1] / v[1] for k in range(K)]
def coupling(eta):
    s = 1 / math.cosh(eta); lo, hi = 1e-3, 1e7
    for _ in range(70):
        m = math.sqrt(lo * hi)
        if W(m, 2)[1] < s: lo = m
        else: hi = m
    return lo
cont = lambda t: sum(math.exp(-(n * n - 1) * t) for n in range(1, 200))
t = 0.3; print('q -> 1 at t = 0.3, continuum', round(cont(t), 6))
for q in (2, 1.2, 1.05, 1.02):
    eta = math.log(q) / 2; b = coupling(eta)
    print('  q', q, 'b eta^2 (limit 3)', round(b * eta ** 2, 5), 'Z', round(sum(w ** (6 * t / eta ** 2) for w in W(b, 60)), 6))
for p in (2, 3, 23, 167):
    t = math.log(p) ** 2 / 24; row = []
    for N in (4, 16, 64):
        b = coupling(math.log(p) / (2 * N)); row.append(round(sum(w ** (N * N) for w in W(b, 60)), 6))
    print('prime', p, 't = (log p)^2/24 =', round(t, 5), 'N = 4, 16, 64:', row, 'continuum', round(cont(t), 6))
