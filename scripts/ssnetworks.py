"""scripts/ssnetworks.py — the supersingular networks at the step 2, built from nothing but the modular polynomial Φ₂ (cuspview.py, brandtview.py).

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
