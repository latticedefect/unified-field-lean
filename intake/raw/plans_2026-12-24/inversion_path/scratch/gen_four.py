#!/usr/bin/env python3
"""Generator for the literals of FourCorners.lean, not a receipt (2026-12-24). With the tree's matrices, exact integers:
  * P, Q with P KA + Q K = 1 for the fivefold turn K = KF and the tree's twist K = KB (every vector of E8 is a vector of
    A plus a vector of the twisted copy);
  * the Gram blocks of the basis (R,R,R,R), (0,A,0,A), (0,0,A,A), (0,0,0,2R) of four(E8, A), R = rootB, A = KA R:
    a quarter of them is [[2E, KE, KE, E], [KE, 2E, E, KE], [KE, E, 2E, KE], [E, KE, KE, 2E]], E the Cartan matrix,
    with inverse [[2P, -PK, -PK, P], [-PK, 2P, P, -PK], [-PK, P, 2P, -PK], [P, -PK, -PK, 2P]], P = E^-1, K = KA.
    Over Z[K], K^2 = 2, this is M (x) M with M = [[K, 1], [1, K]], det M = 1.
Run from the repository root with /usr/bin/python3."""
import re
def parse(path, name):
    text = open(path, encoding="utf-8").read()
    m = re.search(r"def %s : Matrix \(Fin 8\) \(Fin 8\) ℤ :=\s*!!\[(.*?)\]" % name, text, re.S)
    return [[int(x) for x in row.split(",")] for row in m.group(1).replace("\n", " ").split(";")]
KA = parse("Vendor/Whole/Dec14/Turyn/Turyn.lean", "KA")
KB = parse("Vendor/Whole/Dec14/Turyn/Turyn.lean", "KB")
KF = parse("Vendor/Whole/Dec24/InversionPath/Gluings.lean", "KF")
R = parse("Vendor/Whole/Dec12/OpenaiErh/ConstructionE8.lean", "rootB")
Pinv = parse("Vendor/Whole/Dec12/OpenaiErh/ConstructionE8.lean", "e8Inv")
def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A): return [list(r) for r in zip(*A)]
def add(A, B): return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]
def sc(c, A): return [[c * a for a in r] for r in A]
I8 = [[int(i == j) for j in range(8)] for i in range(8)]
Z8 = [[0] * 8 for _ in range(8)]
def cert(K):
    """X (8 x 16) with X [KA; K] = 1, by integer row reduction of [KA; K | 1]."""
    rows = [KA[i] + [int(i == j) for j in range(16)] for i in range(8)] + [K[i] + [int(8 + i == j) for j in range(16)] for i in range(8)]
    done = []
    for col in range(8):
        while True:
            nz = [r for r in rows if r[col]]
            if len(nz) <= 1: break
            nz.sort(key=lambda r: abs(r[col])); p = nz[0]
            for r in nz[1:]:
                q = r[col] // p[col]
                for j in range(24): r[j] -= q * p[j]
        p = next(r for r in rows if r[col])
        assert abs(p[col]) == 1, "not all of E8"
        if p[col] < 0: p[:] = [-x for x in p]
        rows = [r for r in rows if r is not p]; done.append(p)
        for r in done[:-1] + rows:   # clear the column everywhere else
            q = r[col]
            if q and r is not p:
                for j in range(24): r[j] -= q * p[j]
    X = [r[8:] for r in done]
    P = [r[:8] for r in X]; Q = [r[8:] for r in X]
    assert add(mul(P, KA), mul(Q, K)) == I8
    return P, Q
def lean(name, M, doc):
    body = ";\n     ".join(", ".join(str(x) for x in r) for r in M)
    return "/-- %s -/\ndef %s : Matrix (Fin 8) (Fin 8) ℤ :=\n  !![%s]\n" % (doc, name, body)
out = []
for nm, K, d in (("F", KF, "the fivefold turn"), ("B", KB, "the tree's twist")):
    P, Q = cert(K)
    out.append(lean("dec%sP" % nm, P, "With `dec%sQ`: `P · KA + Q · K = 1` for %s." % (nm, d)))
    out.append(lean("dec%sQ" % nm, Q, "See `dec%sP`." % nm))
# Gram blocks
E = [[x // 2 for x in r] for r in mul(R, T(R))]
A = mul(KA, R); R2 = sc(2, R)
TB = [[R, R, R, R], [Z8, A, Z8, A], [Z8, Z8, A, A], [Z8, Z8, Z8, R2]]
KE = mul(KA, E); PK = mul(Pinv, KA)
G = [[sc(2, E), KE, KE, E], [KE, sc(2, E), E, KE], [KE, E, sc(2, E), KE], [E, KE, KE, sc(2, E)]]
Gi = [[sc(2, Pinv), sc(-1, PK), sc(-1, PK), Pinv], [sc(-1, PK), sc(2, Pinv), Pinv, sc(-1, PK)],
      [sc(-1, PK), Pinv, sc(2, Pinv), sc(-1, PK)], [Pinv, sc(-1, PK), sc(-1, PK), sc(2, Pinv)]]
for j in range(4):
    for k in range(4):
        S = Z8
        for i in range(4): S = add(S, mul(TB[j][i], T(TB[k][i])))
        assert S == sc(4, G[j][k]), (j, k)
        S = Z8
        for i in range(4): S = add(S, mul(Gi[j][i], G[i][k]))
        assert S == (I8 if j == k else Z8), (j, k)
assert mul(E, T(KA)) == KE and T(KE) == KE
print("checks passed: P KA + Q K = 1 for both twists; Gram blocks = 4 G4; G4inv G4 = 1; E KA^T = KA E, symmetric")
print()
print("\n".join(out))
