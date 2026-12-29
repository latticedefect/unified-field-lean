#!/usr/bin/env python3
"""compute/net_drift.py: the leading-order drift of a finite net of SU(2) links, in exact fractions.

Tom 2026-12-29: "Close the cubes / Add closing cubes to the fractal lattice and measure how much drift they give back".
A net is a set of faces with heat-kernel weights of one stiffness x. One loop of it is held at the turn t, every other link is free. For large x
the partition function has -log Z(t) = (s x - c) t^2 / 2 in the stiffness of a heat kernel: s is what light has, c the drift. c comes from the
determinant of the charged wander about the flat-as-possible background, to second order in t. No floating point.
Checks: four cells on two by two tiles give the 1/4 that RH.CurvatureBite.peak_step_sharp has; one cell gives 0; series and parallel add as they
must. It is not Lean, and that c is the leading order is by hand. The record: dag/plans/2026-12-23_missing_joins.md, "Closing cubes on the fractal fabric".
Run from anywhere with python3; about a second."""
import itertools
from fractions import Fraction as Q


class Net:
    """Faces as lists of vertices; w is the number of equal cells on a face."""
    def __init__(s): s.l = {}; s.p = []; s.w = []
    def link(s, a, b):
        if (a, b) in s.l: return s.l[(a, b)], 1
        if (b, a) in s.l: return s.l[(b, a)], -1
        s.l[(a, b)] = len(s.l); return s.l[(a, b)], 1
    def face(s, vs, w=1): s.p.append([s.link(vs[i], vs[(i + 1) % len(vs)]) for i in range(len(vs))]); s.w.append(w)


def solve(A,B):   # A X = B, rational, A invertible
    n=len(A); M=[list(map(Q,A[i]))+list(map(Q,B[i])) for i in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]; iv=1/M[c][c]; M[c]=[z*iv for z in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return [row[n:] for row in M]


def exact(net,loop):
    held=[net.link(loop[i],loop[(i+1)%len(loop)]) for i in range(len(loop))]; n=len(net.l); hl={i for i,_ in held}; ends={i:ab for ab,i in net.l.items()}
    seen=set(loop); tree=set(); ch=True
    while ch:
        ch=False
        for i in range(n):
            if i in hl: continue
            a,b=ends[i]
            if (a in seen)!=(b in seen): seen|={a,b}; tree.add(i); ch=True
    dyn=[i for i in range(n) if i not in hl and i not in tree]; ix={i:k for k,i in enumerate(dyn)}; m=len(dyn); F=net.p; w=[Q(x) for x in net.w]
    D=[[sum(e for i,e in f if i==l) for l in range(n)] for f in F]
    A0=[Q(0)]*n; A0[held[0][0]]=Q(held[0][1])
    H0=[[sum(w[q]*D[q][i]*D[q][j] for q in range(len(F))) for j in dyn] for i in dyn]
    r=[[-sum(w[q]*D[q][i]*sum(D[q][l]*A0[l] for l in range(n)) for q in range(len(F)))] for i in dyn]
    x=solve(H0,r) if m else []
    a=A0[:]
    for i,k in ix.items(): a[i]=x[k][0]
    h=[sum(D[q][l]*a[l] for l in range(n)) for q in range(len(F))]; s=sum(w[q]*h[q]**2 for q in range(len(F)))
    # H = H0 + t (i J1) + t^2 H2, J1 real antisymmetric, H2 real symmetric
    J=[[Q(0)]*m for _ in range(m)]; H2=[[Q(0)]*m for _ in range(m)]
    for q,f in enumerate(F):
        pre=Q(0); L=[]
        for i,e in f:
            if e>0: ph=pre; pre+=a[i]
            else: pre-=a[i]; ph=pre
            if i in ix: L.append((ix[i],Q(e),ph))
        for u,(k,ek,pk) in enumerate(L):
            for v,(l,el,pl) in enumerate(L):
                g=w[q]*ek*el; d=2*(pk-pl)          # conj(y_k) y_l phase: exp(2i(pk-pl)t)
                o=Q(0) if u==v else (Q(1) if u<v else Q(-1))
                # -2 f (M - M^H)/(2i): entry (k,l) gets  i f o exp(i d t)
                J[k][l]+=g*(d+h[q]*o)
                H2[k][l]+=g*(-d*d/2-h[q]**2/3-h[q]*o*d)
    if m:
        X=solve(H0,J); Y=solve(H0,H2)
        tr2=sum(Y[i][i] for i in range(m)); tr11=-sum(X[i][j]*X[j][i] for i in range(m) for j in range(m))
    else: tr2=tr11=Q(0)
    g2=tr2-tr11/2-sum(w[q]*h[q]**2 for q in range(len(F)))/6
    return s,-2*g2-Q(1,3)


def step(q, i): return tuple(x + (k == i) for k, x in enumerate(q))
def grid(R):
    N = Net()
    for p in itertools.product(*[range(a, b + 1) for a, b in R]):
        for m, n in itertools.combinations(range(len(R)), 2):
            if p[m] < R[m][1] and p[n] < R[n][1]: N.face([p, step(p, m), step(step(p, m), n), step(p, n)])
    return N
def loop(d, k):
    f = lambda x, y: (x, y) + (0,) * (d - 2)
    return [f(i, 0) for i in range(k)] + [f(k, i) for i in range(k)] + [f(k - i, k) for i in range(k)] + [f(0, k - i) for i in range(k)]
def tiles(a):
    N = Net()
    for x, y in itertools.product((0, 1), (0, 1)): N.face([(x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)], a)
    return N, loop(2, 2)
def block(w):
    """two by two by one cubes; w cells on each of the four inner walls"""
    N = Net()
    for p in itertools.product(range(3), range(3), range(2)):
        x, y, z = p
        if x < 2 and y < 2: N.face([p, step(p, 0), step(step(p, 0), 1), step(p, 1)])
        if z == 0 and x < 2 and (w or y != 1): N.face([p, step(p, 0), step(step(p, 0), 2), step(p, 2)], w if y == 1 else 1)
        if z == 0 and y < 2 and (w or x != 1): N.face([p, step(p, 1), step(step(p, 1), 2), step(p, 2)], w if x == 1 else 1)
    return N, loop(3, 2)
def ring(k, m, fill, triangles=False):
    """one cell on a loop of k links, m - 1 free copies of the loop round it in a ring, the ring filled at the corners in fill"""
    N = Net(); N.face([(j, 0) for j in range(k)])
    for i, j in itertools.product(range(m), range(k)):
        a, b, c, d = (j, i), ((j + 1) % k, i), ((j + 1) % k, (i + 1) % m), (j, (i + 1) % m)
        if triangles: N.face([a, b, c]); N.face([a, c, d])
        else: N.face([a, b, c, d])
    for j in fill:
        if triangles:
            for i in range(1, m - 1): N.face([(j, 0), (j, i), (j, i + 1)])
        else: N.face([(j, i) for i in range(m)])
    return N, [(j, 0) for j in range(k)]


def main():
    row = lambda name, net: print('%-66s s = %-6s c = %s' % ((name,) + tuple(map(str, exact(*net)))))
    row('one cell on each of two by two tiles', tiles(1)); row('four cells on each of two by two tiles', tiles(4)); row('one cube on a loop', (grid([(0, 1)] * 3), loop(3, 1)))
    for w in (0, 1, 2):
        s, c = exact(*block(w)); print('%-66s s = %-6s c = %-8s a doubling, three cells a face: %s' % ('two by two tiles under a box, %d cells on the inner walls' % w, s, c, s * 2 / 3 + c))
    for f in ((0, 1, 2, 3), (0, 1, 2), (0, 2), (0,)): row('ring of four round a cell, filled at %d corners' % len(f), ring(4, 4, f))
    row('ring of four, every face cut into triangles', ring(4, 4, range(4), True)); row('triangle, ring of three', ring(3, 3, range(3)))
    for m, name in ((4, 'four'), (5, 'five')): print('ring of %s round loops of 3, 4, 5, 6 links:' % name, ', '.join(str(exact(*ring(k, m, range(k)))[1]) for k in (3, 4, 5, 6)))


if __name__ == '__main__':
    main()
