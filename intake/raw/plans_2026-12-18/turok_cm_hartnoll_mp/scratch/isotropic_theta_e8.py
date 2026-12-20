# Quick test: Delta as an E8 harmonic theta series along one isotropic direction u = (1, i, 0, ..., 0).
# Claim: sum over v in E8 with |v|^2 = 2n of (v1 + i v2)^8 equals 120 tau(n).
# E8 in doubled coordinates x = 2v: all x_i of one parity, sum x_i = 0 mod 4; |v|^2 = sum x_i^2 / 4,
# so |v|^2 = 2n is sum x_i^2 = 8n, and (v1 + i v2)^8 = (x1 + i x2)^8 / 256.

def tau_list(N):
    c = [0] * (N + 1)
    c[0] = 1
    for k in range(1, N + 1):
        for _ in range(24):
            for m in range(N, k - 1, -1):
                c[m] -= c[m - k]
    return [0] + c[:N]

def gpow(a, b, k):  # (a + ib)^k as an integer pair
    re, im = 1, 0
    for _ in range(k):
        re, im = re * a - im * b, re * b + im * a
    return re, im

NMAX = 5
tau = tau_list(NMAX)
sums = {n: [0, 0] for n in range(1, NMAX + 1)}
cnt = {n: 0 for n in range(1, NMAX + 1)}

def rec(prefix, s2, parity):
    if len(prefix) == 8:
        if s2 == 0 or s2 % 8 or sum(prefix) % 4:
            return
        n = s2 // 8
        re, im = gpow(prefix[0], prefix[1], 8)
        sums[n][0] += re
        sums[n][1] += im
        cnt[n] += 1
        return
    lim = int((8 * NMAX - s2) ** 0.5)
    for t in range(-lim, lim + 1):
        if t % 2 != parity:
            continue
        if s2 + t * t <= 8 * NMAX:
            rec(prefix + [t], s2 + t * t, parity)

for parity in (0, 1):
    rec([], 0, parity)
for n in range(1, NMAX + 1):
    re, im = sums[n]
    print(n, cnt[n], (re / 256, im / 256), 120 * tau[n])
