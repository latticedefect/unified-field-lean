"""scripts/ssnetworks.py — the supersingular networks at the step 2, built from nothing but the modular polynomial Φ₂ (cuspview.py, brandtview.py), and at any prime step (`steps`).

At a prime q the places are the supersingular j in 𝔽_{q²}, and the entry from j to j' is the multiplicity of j' as a root of Φ₂(j, Y)
(`RH.PastExtremal.EntryMult.entry_eq_rootMult`, Vendor/Whole/Dec27/PastExtremal/EntryMult.lean). The first supersingular j is found by counting a curve
over 𝔽_q that has q + 1 points; the rest by walking, since the network is connected. Weights: 1, or 2 at j = 1728 and 3 at j = 0. The flip is j ↦ j^q."""


def _field(q):
    d = next(a for a in range(2, q) if pow(a, (q - 1) // 2, q) == q - 1)                # 𝔽_{q²} = 𝔽_q(√d), elements (a, b) = a + b√d
    mul = lambda x, y: ((x[0] * y[0] + d * x[1] * y[1]) % q, (x[0] * y[1] + x[1] * y[0]) % q)
    return d, mul


def network(q):
    """(places, B, weights, flip): B[i][j] counts the steps at 2 from place i to place j."""
    d, mul = _field(q)
    sq = {}
    for a in range(q):
        for b in range(q):
            sq.setdefault(mul((a, b), (a, b)), (a, b))
    add = lambda *t: (sum(x[0] for x in t) % q, sum(x[1] for x in t) % q)
    num = lambda n: (n % q, 0)
    sc = lambda c, x: (c * x[0] % q, c * x[1] % q)
    half = pow(2, -1, q)

    def cubic(j):                                                                      # Φ₂(j, Y) = Y³ + c2 Y² + c1 Y + c0
        j2 = mul(j, j)
        c2 = add(sc(-1, j2), sc(1488, j), num(-162000))
        c1 = add(sc(1488, j2), sc(40773375, j), num(8748000000))
        c0 = add(mul(j2, j), sc(-162000, j2), sc(8748000000, j), num(-157464000000000))
        return c2, c1, c0

    def roots(j, known=None):
        c2, c1, c0 = cubic(j)
        if known is None:                                                              # j in 𝔽_q: the cubic splits over 𝔽_{q²}, so one root is in 𝔽_q
            known = next((y, 0) for y in range(q) if (y * y * y + c2[0] * y * y + c1[0] * y + c0[0]) % q == 0)
        e1 = add(c2, known)
        e0 = add(c1, mul(e1, known))
        assert add(c0, mul(e0, known)) == (0, 0)
        s = sq[add(mul(e1, e1), sc(-4, e0))]
        return [known, sc(half, add(sc(-1, e1), s)), sc(half, add(sc(-1, e1), sc(-1, s)))]

    chi = [0] + [1 if pow(a, (q - 1) // 2, q) == 1 else -1 for a in range(1, q)]
    for j in range(q):                                                                 # a curve with this j and q + 1 points
        if j == 0:
            A, B = 0, 1
        elif j == 1728 % q:
            A, B = 1, 0
        else:
            k = j * pow(1728 - j, -1, q) % q
            A, B = 3 * k % q, 2 * k % q
        if sum(chi[(x * x * x + A * x + B) % q] for x in range(q)) == 0:
            break
    places, steps, i = [(j, 0)], [], 0
    parent = {(j, 0): None}
    while i < len(places):
        r = roots(places[i], parent[places[i]])
        steps.append(r)
        for y in r:
            if y not in parent:
                parent[y] = places[i]
                places.append(y)
        i += 1
    places_sorted = sorted(places, key=lambda x: (x[1] != 0, x))
    ix = {x: k for k, x in enumerate(places_sorted)}
    n = len(places)
    M = [[0] * n for _ in range(n)]
    for x, r in zip(places, steps):
        for y in r:
            M[ix[x]][ix[y]] += 1
    w = [3 if x == (0, 0) else 2 if x == (1728 % q, 0) else 1 for x in places_sorted]
    flip = [ix[(x[0], -x[1] % q)] for x in places_sorted]
    return places_sorted, d, M, w, flip


def charpoly_mod(M, P=(1 << 61) - 1):
    """Characteristic polynomial modulo a large prime, by Faddeev and LeVerrier."""
    n = len(M)
    c, A = [1], [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        A = [[sum(M[i][t] * A[t][j] for t in range(n) if M[i][t]) % P for j in range(n)] for i in range(n)]
        t = -sum(A[i][i] for i in range(n)) * pow(k, -1, P) % P
        c.append(t)
        for i in range(n):
            A[i][i] = (A[i][i] + t) % P
    return c


def checked(q):
    """The network at q with the facts every one of them has, checked: q/12 or so places, three steps out of each, Eichler's mass and balance, the flip."""
    pl, d, M, w, f = network(q)
    r = range(len(pl))
    assert len(pl) == q // 12 + (q % 3 == 2) + (q % 4 == 3) or q < 5, q
    assert all(sum(x) == 3 for x in M) and sum(12 // x for x in w) == q - 1
    assert all(M[i][j] * w[j] == M[j][i] * w[i] for i in r for j in r)
    assert all(f[f[i]] == i and w[f[i]] == w[i] for i in r) and all(M[f[i]][f[j]] == M[i][j] for i in r for j in r)
    return {'q': q, 'j': [[a, b] for a, b in pl], 'd': d, 'B': M, 'w': w, 'fr': f}


PHI3 = {(4, 0): 1, (0, 4): 1, (3, 3): -1, (3, 2): 2232, (2, 3): 2232, (3, 1): -1069956, (1, 3): -1069956, (3, 0): 36864000, (0, 3): 36864000, (2, 2): 2587918086,
        (2, 1): 8900222976000, (1, 2): 8900222976000, (2, 0): 452984832000000, (0, 2): 452984832000000, (1, 1): -770845966336000000, (1, 0): 1855425871872000000000, (0, 1): 1855425871872000000000}


def step3(q, places):
    """The network at the step 3 on the same places: the multiplicities of the roots of Φ₃(j, Y). Every row must come to 4, so no root is elsewhere."""
    d, mul = _field(q)
    out = []
    for j in places:
        pw = [(1, 0)]
        for _ in range(3):
            pw.append(mul(pw[-1], j))
        pw.append(mul(pw[-1], j))
        c = [(0, 0)] * 5                                                              # coefficients in Y, constant term first
        for (a, b), v in PHI3.items():
            c[b] = ((c[b][0] + v * pw[a][0]) % q, (c[b][1] + v * pw[a][1]) % q)
        c, row = c[::-1], []
        for y in places:                                                              # divide out (Y − y) as often as it goes
            m = 0
            while len(c) > 1:
                r, out_c = (0, 0), []
                for x in c:
                    r = mul(r, y)
                    r = ((r[0] + x[0]) % q, (r[1] + x[1]) % q)
                    out_c.append(r)
                if out_c[-1] != (0, 0):
                    break
                c, m = out_c[:-1], m + 1
            row.append(m)
        assert sum(row) == 4, (q, j, row)
        out.append(row)
    return out


def phi_mod(l, q):
    """The modular polynomial Φ_l modulo q (l prime, q > l + 1), as c[a][b], the coefficient of X^a Y^b. From the q-expansion of j: the roots of Φ_l(X, j(τ)) are
    j(lτ) and j((τ + b)/l), their power sums are series in q, Newton's identities give the coefficients, and each of those is a polynomial in j(τ)."""
    M = l * (l + 1)                                                                    # Laurent series are lists, the entry x at the exponent x − M
    N, L = l * (M + 1) + l + 2, 2 * M + 1
    s3 = [0] * (N + 1)
    for d in range(1, N + 1):
        for m in range(d, N + 1, d):
            s3[m] += d ** 3

    def mul(a, b, n):
        r = [0] * n
        for i, x in enumerate(a[:n]):
            if x:
                for k, y in enumerate(b[:n - i]):
                    r[i + k] += x * y
        return [x % q for x in r]
    E4, inv = [1] + [240 * s % q for s in s3[1:]], [1] + [0] * N
    for n in range(1, N + 1):                                                          # 1/∏(1 − q^n)^24
        for _ in range(24):
            for i in range(n, N + 1):
                inv[i] = (inv[i] + inv[i - n]) % q
    j = mul(mul(E4, mul(E4, E4, N + 1), N + 1), inv, N + 1)                            # j[n] at the exponent n − 1
    pw, S = [None, j], [None]                                                          # pw[k][i]: j^k at the exponent i − k
    for k in range(2, l + 2):
        pw.append(mul(pw[-1], j, l * M + k + 1))
    for k in range(1, l + 2):
        s = [0] * L
        for i, x in enumerate(pw[k]):
            e = i - k
            if abs(e * l) <= M:
                s[e * l + M] += x
            if e % l == 0 and abs(e // l) <= M:
                s[e // l + M] += l * x
        S.append([x % q for x in s])
    E = [[int(x == M) for x in range(L)]]
    for k in range(1, l + 2):
        r = [0] * L
        for i in range(1, k + 1):
            for x, a in enumerate(E[k - i]):
                if a:
                    a = a if i % 2 else -a
                    for y in range(max(0, M - x), min(L, L + M - x)):
                        r[x + y - M] += a * S[i][y]
        E.append([x * pow(k, -1, q) % q for x in r])
    jp = [[int(x == M) for x in range(M + 1)]] + [[pw[d][x - M + d] if x - M + d >= 0 else 0 for x in range(M + 1)] for d in range(1, l + 2)]
    out = [[0] * (l + 2) for _ in range(l + 2)]
    for k in range(l + 2):                                                             # e_k as a polynomial in j, by its poles
        s = E[k][:M + 1]
        for d in range(l + 1, -1, -1):
            c = s[M - d]
            out[l + 1 - k][d] = (-c if k % 2 else c) % q
            s = [(x - c * y) % q for x, y in zip(s, jp[d])]
        assert not any(s), (l, q, k)
    assert all(out[a][b] == out[b][a] for a in range(l + 2) for b in range(l + 2)), (l, q)
    return out


def step(l, q, places):
    """The network at the prime step l on the same places: the multiplicities of the roots of Φ_l(j, Y). Every row must come to l + 1, so no root is elsewhere."""
    (d, mul), F, out = _field(q), phi_mod(l, q), []
    for j in places:
        pw = [(1, 0)]
        for _ in range(l + 1):
            pw.append(mul(pw[-1], j))
        c, row = [tuple(sum(F[a][b] * pw[a][i] for a in range(l + 2)) % q for i in (0, 1)) for b in range(l + 1, -1, -1)], []
        for y in places:                                                              # divide out (Y − y) as often as it goes
            m = 0
            while len(c) > 1:
                r, quo = (0, 0), []
                for x in c:
                    r = mul(r, y)
                    r = ((r[0] + x[0]) % q, (r[1] + x[1]) % q)
                    quo.append(r)
                if quo[-1] != (0, 0):
                    break
                c, m = quo[:-1], m + 1
            row.append(m)
        assert sum(row) == l + 1, (l, q, j, row)
        out.append(row)
    return out


def steps(q, primes=(2, 3, 5, 7)):
    """The network at q with a table for each step in `primes`, all on the same places; checked: 2 and 3 are the tables above, any two commute, all are balanced."""
    k = checked(q)
    pl, r = [tuple(x) for x in k['j']], range(len(k['j']))
    k['steps'] = {l: step(l, q, pl) for l in primes}
    mm = lambda A, B: [[sum(A[i][t] * B[t][j] for t in r) for j in r] for i in r]
    assert k['steps'][2] == k['B'] and k['steps'][3] == step3(q, pl), q
    assert all(mm(A, B) == mm(B, A) for A in k['steps'].values() for B in k['steps'].values()), q
    assert all(A[i][j] * k['w'][j] == A[j][i] * k['w'][i] for A in k['steps'].values() for i in r for j in r), q
    return k
