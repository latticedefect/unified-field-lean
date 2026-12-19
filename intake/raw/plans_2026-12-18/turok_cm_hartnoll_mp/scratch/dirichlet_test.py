# Quick test (Ch 4 item (xv)(a)): does an eigenvector of B = brandt167 that vanishes at a cell have to be golden?
# For a cell c, the rows e_c B^k annihilate any eigenvector v with v(c) = 0.  If they span the 13-dimensional
# orthogonal complement of the golden plane span(g1, g2), then v is golden.  Exact integer arithmetic.
from fractions import Fraction
B = [[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],
     [0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],[0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
     [0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],
     [0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
     [0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],[0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]]
n = 15
def rowmul(r, M): return [sum(r[i]*M[i][j] for i in range(n)) for j in range(n)]
def rank(rows):
    M = [[Fraction(x) for x in r] for r in rows]; rk = 0
    for col in range(len(M[0])):
        p = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                f = M[i][col]/M[rk][col]; M[i] = [a - f*b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
def det(M):
    M = [[Fraction(x) for x in r] for r in M]; d = Fraction(1); m = len(M)
    for c in range(m):
        p = next((i for i in range(c, m) if M[i][c] != 0), None)
        if p is None: return Fraction(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for i in range(c+1, m):
            f = M[i][c]/M[c][c]; M[i] = [a - f*b for a, b in zip(M[i], M[c])]
    return d
# coordinates on the complement of the golden plane: the 11 fixed cells, then e4+e6, e7+e8
fixed = [0,1,2,3,5,9,10,11,12,13,14]
def coords(r):  # r in the complement: r4 = r6, r7 = r8
    assert r[4] == r[6] and r[7] == r[8]
    return [r[i] for i in fixed] + [r[4], r[7]]
for c in range(n):
    r = [1 if j == c else 0 for j in range(n)]; K = []
    for k in range(15):
        K.append(r); r = rowmul(r, B)
    rk = rank(K)
    if c in fixed:
        M = [coords(x) for x in K[:13]]
        print(c, "rank", rk, "index of Z[B]e_c in the complement:", abs(det(M)))
    else:
        print(c, "rank", rk)
