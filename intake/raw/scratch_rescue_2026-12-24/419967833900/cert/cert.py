from fractions import Fraction as F
B=[[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
[0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],[0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
[0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],[0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
[0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
[0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],[0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],
[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],[0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],
[0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]]
mass=[3,6,6,6,6,6,6,6,6,6,6,2,6,6,6]
n=15
mv=lambda M,v:[sum(M[i][j]*v[j] for j in range(n)) for i in range(n)]
mm=lambda A,C:[[sum(A[i][k]*C[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
print('rowsums',[sum(r) for r in B])
e=lambda i:[1 if j==i else 0 for j in range(n)]
a=[x+y-z-w for x,y,z,w in zip(e(4),e(7),e(6),e(8))]
b=[y-x for x,y in zip(e(7),e(8))]
print('a',a); print('b',b)
print('Ba',mv(B,a)); print('Bb',mv(B,b))
# also -phi eigen: v=(e4-e6)+phi(e7-e8)? check thesis v_{-phi}=(.,1 at 4,-1 at 6, phi at 7, -phi at 8)
H=[[ (3 if i==j else 0)-B[i][j] for j in range(n)] for i in range(n)]
H2=mm(H,H)
# solve L H2 = 83 I - 1 mass^T over Q: rows: L_i H2 = r_i  => H2^T L_i^T = r_i^T ; find any solution
import itertools
def solve(A,bv):
    # solve A x = bv over Q (A square possibly singular), return one solution
    m=len(A); M=[[F(A[i][j]) for j in range(m)]+[F(bv[i])] for i in range(m)]
    piv=[];r=0
    for c in range(m):
        p=next((i for i in range(r,m) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        pv=M[r][c]; M[r]=[x/pv for x in M[r]]
        for i in range(m):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    for i in range(r,m): assert M[i][m]==0, 'inconsistent'
    x=[F(0)]*m
    for i,c in enumerate(piv): x[c]=M[i][m]
    return x
H2T=[[H2[j][i] for j in range(n)] for i in range(n)]
L=[]
for i in range(n):
    rhs=[(83 if j==i else 0)-mass[j] for j in range(n)]
    L.append(solve(H2T,rhs))
from math import lcm
d=1
for row in L:
    for x in row: d=lcm(d,x.denominator)
Li=[[int(x*d) for x in row] for row in L]
chk=mm(Li,H2)
ok=all(chk[i][j]==d*((83 if i==j else 0)-mass[j]) for i in range(n) for j in range(n))
print('d',d,'ok',ok,'maxabs',max(abs(x) for r in Li for x in r))
open('L.txt','w').write(repr(Li))
print('H1',mv(H,[1]*n))
