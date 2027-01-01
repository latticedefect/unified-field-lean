import re,itertools
from fractions import Fraction as F
src=open('/Users/tomblackburn/Developer/unified-field-lean/Definitions/Def_RH_Thesis_Brandt167.lean').read()
i=src.index('def B167'); rows=re.findall(r'!\[((?:-?\d+,\s*)+-?\d+)\]',src[i:])[:15]
B=[[int(x) for x in r.split(',')] for r in rows]
assert all(sum(r)==3 for r in B)
def det(M):
    M=[[F(x) for x in r] for r in M];n=len(M);d=F(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None:return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            if f:
                for k in range(c,n): M[r][k]-=f*M[c][k]
    return d
L=[[3*(a==b)-B[a][b] for b in range(15)] for a in range(15)]
mins=[det([[L[a][b] for b in range(15) if b!=j] for a in range(15) if a!=j]) for j in range(15)]
print('principal minors of 3-B',[int(m) for m in mins],'sum',sum(mins),'/1089',[m/1089 for m in mins])
# E8 A2 triangles
R=[]
for a,b in itertools.combinations(range(8),2):
    for s in (2,-2):
        for t in (2,-2):
            v=[0]*8;v[a]=s;v[b]=t;R.append(tuple(v))
for s in itertools.product((1,-1),repeat=8):
    if s.count(-1)%2==0:R.append(s)
ip=lambda x,y:sum(p*q for p,q in zip(x,y))
x=R[0];N=[y for y in R if ip(x,y)==4]
c=[sum(1 for z in N if ip(y,z)==4) for y in N]
print(len(R),len(N),set(c),240*56*27//6)
y=N[0];z=[z for z in N if ip(y,z)==4][0]
s=[p+q+r for p,q,r in zip(x,y,z)];print('|x+y+z|^2',ip(s,s)/4)
# FCC shells
from collections import Counter
cn=Counter()
for p in itertools.product(range(-7,8),repeat=3):
    if sum(p)%2==0: cn[sum(q*q for q in p)]+=1
t=0;o=[]
for n in range(2,36,2):
    t+=cn[n];o.append((n//2,cn[n],t))
print(o)
# Leech
print(196560==3*240*(1+16+256), 240*7*9*13)
# mult of CP3 laplacian
print([(k+1)**2*(k+2)**2*(2*k+3)//12 for k in range(5)])
import math
phi=(1+5**.5)/2
print('phi^214',phi**214,'alpha_G^-1',1/5.9061e-39/1836.15267**2 if 0 else None)
mP=1.220890e22*1e3;me=510998.95
print('(mP/me)^2',(1.220890e28/510998.95)**2, 'ratio', (1.220890e28/510998.95)**2/phi**214)
C4=-1.91224576492644; C3=1.181241456587200
print('C4/C3',C4/C3,'-phi',-phi,(C4/C3/-phi-1))
