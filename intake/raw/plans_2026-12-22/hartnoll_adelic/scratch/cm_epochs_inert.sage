# Quick test, not a receipt. Are the CM epochs' curves supersingular exactly at the primes inert in their CM field?
# Each curve over Q with the epoch's j (EllipticCurve_from_j), a_p at primes 5 <= p < 400 of good reduction.
for D, j in [(-4, 1728), (-3, 0), (-8, 8000), (-12, 54000), (-16, 287496), (-28, 16581375)]:
    E = EllipticCurve_from_j(QQ(j)); d = squarefree_part(D)
    ok = True; inert = 0; split_ss = 0
    for p in prime_range(5, 400):
        if E.discriminant() % p == 0: continue
        ap = E.ap(p); is_inert = kronecker(D, p) == -1
        if is_inert: inert += 1
        if (ap % p == 0) != is_inert: ok = False; split_ss += 1
    print(f"D = {D}, j = {j}: supersingular exactly at the inert primes for 5 <= p < 400: {ok} ({inert} inert primes)")
# the Legendre parameter of each epoch over F_p, when it exists there, and the Deuring polynomial at it
R.<t> = QQ[]
for D, q in [(-8, t^2 + 4*t - 4), (-12, t^2 + 14*t + 1), (-16, t^2 + 32*t - 32), (-28, t^2 + 254*t + 1)]:
    res = []
    for p in prime_range(5, 200):
        if kronecker(D, p) != -1: continue
        F = GF(p); m = (p - 1) // 2
        H = sum(binomial(m, i)^2 * t^i for i in range(m + 1))
        res.append(H.change_ring(F) % q.change_ring(F) == 0)
    print(f"D = {D}: the epoch's quadratic t-polynomial divides Deuring's H_m mod every inert p < 200: {all(res)} ({len(res)} primes)")
# symmetry check: which S3 elements fix lambda = -u for the four epochs (only 1728 and 0 are fixed points)
for name, lam in [("1728", -1), ("8000", -(2 + 2*sqrt(2))), ("54000", -(7 + 4*sqrt(3)))]:
    lam = SR(lam); print(name, [bool((f - lam).simplify_full() == 0) for f in [1/lam, 1 - lam, lam/(lam - 1)]])
