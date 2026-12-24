"""Independent check of Tables.lean and the KerrVacuum closed forms.
Christoffel/Riemann/Ricci/Kretschmann are coded from Defs.lean; metrics from the target text / ErgoMetric.lean.
Exact rational arithmetic: truncated Taylor jets (total degree 2) in (x1,x2). The Lean tables are parsed from the source."""
import re, sys, os
from fractions import Fraction as F
from itertools import product
from math import comb
HERE=os.path.dirname(os.path.abspath(__file__))
SRC=os.path.join(HERE,'../../../KerrVacuum/Tables.lean')
class J:  # c[(i,j)] coefficient of dx^i dy^j, i+j<=2
    def __init__(s,c): s.c={k:F(v) for k,v in c.items() if v!=0 and sum(k)<=2}
    def __add__(s,o): o=lift(o); return J({k:s.c.get(k,0)+o.c.get(k,0) for k in set(s.c)|set(o.c)})
    __radd__=__add__
    def __neg__(s): return J({k:-v for k,v in s.c.items()})
    def __sub__(s,o): return s+(-lift(o))
    def __rsub__(s,o): return lift(o)-s
    def __mul__(s,o):
        o=lift(o); r={}
        for (a,b),v in s.c.items():
            for (c,d),w in o.c.items():
                if a+b+c+d<=2: r[a+c,b+d]=r.get((a+c,b+d),0)+v*w
        return J(r)
    __rmul__=__mul__
    def inv(s):
        a=s.c[0,0]; e=(s-a)*(1/a); return (1-e+e*e)*(1/a)
    def __truediv__(s,o): return s*lift(o).inv()
    def __rtruediv__(s,o): return lift(o)*s.inv()
    def __pow__(s,n):
        r=lift(1)
        for _ in range(n): r=r*s
        return r
    def d(s,k):
        return J({(i-(k==1),j-(k==2)):v*(i if k==1 else j) for (i,j),v in s.c.items() if (i if k==1 else j)}) if k in(1,2) else J({})
    def v(s): return s.c.get((0,0),F(0))
def lift(x): return x if isinstance(x,J) else J({(0,0):x})
R4=range(4)
def inv4(g):
    d=g[0][0]*g[3][3]-g[0][3]*g[0][3]; z=lift(0)
    return [[g[3][3]/d,z,z,-g[0][3]/d],[z,1/g[1][1],z,z],[z,z,1/g[2][2],z],[-g[0][3]/d,z,z,g[0][0]/d]]
def curv(g):
    gi=inv4(g)
    G=[[[F(1,2)*sum((gi[k][l]*(g[j][l].d(i)+g[i][l].d(j)-g[i][j].d(l)) for l in R4),lift(0)) for j in R4] for i in R4] for k in R4]
    Rm={}
    for l,k,i,j in product(R4,repeat=4):
        Rm[l,k,i,j]=G[l][j][k].d(i).v()-G[l][i][k].d(j).v()+sum(G[m][j][k].v()*G[l][i][m].v()-G[m][i][k].v()*G[l][j][m].v() for m in R4)
    Ric=[[sum(Rm[l,k,l,j] for l in R4) for j in R4] for k in R4]
    gv=[[x.v() for x in r] for r in g]; iv=[[x.v() for x in r] for r in gi]
    low={(l,k,i,j):sum(gv[l][m]*Rm[m,k,i,j] for m in R4) for l,k,i,j in product(R4,repeat=4)}
    K=sum(low[l,k,i,j]*sum(iv[k][a]*iv[i][b]*iv[j][c]*Rm[l,a,b,c] for a in R4 if iv[k][a] for b in R4 if iv[i][b] for c in R4 if iv[j][c])
          for l,k,i,j in product(R4,repeat=4) if low[l,k,i,j])
    return G,Rm,Ric,gv,iv,K
def ansatz(a,r0,c0,h0,h1,h2):
    r=J({(0,0):r0,(1,0):1}); c=J({(0,0):c0,(0,1):1}); h=J({(0,0):h0,(1,0):h1,(2,0):F(h2)/2})
    S=r*r+a*a*c*c;A=r*r+a*a;v=1-c*c;D=A-h;z=lift(0);o=-1*a*h*v/S
    return [[-1+h/S,z,z,o],[z,S/D,z,z],[z,z,S/v,z],[o,z,z,v*(A+a*a*h*v/S)]]
# --- parse Lean tables
txt=open(SRC).read()
env={}
def expr(e):
    e=' '.join(e.split()).replace('^','**')
    e=re.sub(r'(ent\d+) a r c S D v h (h1|0) (h2|0)',r'\1(a,r,c,S,D,v,h,\2,\3)',e)
    e=re.sub(r'(?<![\w*])(\d+)(?![\w])',r'F(\1)',re.sub(r'\*\*\s*(\d+)',r'**_\1_',e))
    e=re.sub(r'\*\*_(\d+)_',r'**\1',e); return e
for m in re.finditer(r'def (ent\d+) \(a r c S D v h h1 h2 : ℝ\) : ℝ :=\n(.*?)\n\n',txt,re.S):
    env[m[1]]=eval('lambda a,r,c,S,D,v,h,h1,h2: '+expr(m[2]),{'F':F},None)
env['F']=F
def mats(name):
    b=txt[txt.index('def '+name+' '):]; b=b[b.index(':=')+2:]; b=b.split('\n\n')[0]
    return [[[expr(x) for x in row.split(',')] for row in M.split(';')] for M in re.findall(r'!!\[(.*?)\](?:,|\]|\s*$)',b,re.S)]
def ev(M,L): return [[F(eval(x,dict(env,**L))) for x in row] for row in M]
def sp(name): return mats(name)
T={n:sp(n) for n in['gT','giT','gTr','gTc','Gm','RicT','R01','R02','R03','R12','R13','R23']}
assert [len(T[n]) for n in T]==[1,1,1,1,4,1,1,1,1,1,1,1],[len(T[n]) for n in T]
pts=[(F(1,2),F(3),F(1,3),F(5,7),F(2,9),F(-3,5)),(F(-4,3),F(-2,5),F(-3,4),F(7,2),F(-1,6),F(8,3)),(F(2),F(1,7),F(5,8),F(-9,4),F(11,5),F(1,2)),(F(0),F(5,2),F(1,5),F(3),F(1),F(4))]
for a,r,c,h,h1,h2 in pts:
    g=ansatz(a,r,c,h,h1,h2); G,Rm,Ric,gv,iv,K=curv(g)
    S=r*r+a*a*c*c;D=r*r+a*a-h;v=1-c*c;L=dict(a=a,r=r,c=c,S=S,D=D,v=v,h=h,h1=h1,h2=h2)
    assert ev(T['gT'][0],L)==gv and ev(T['giT'][0],L)==iv
    assert ev(T['gTr'][0],L)==[[x.d(1).v() for x in q] for q in g] and ev(T['gTc'][0],L)==[[x.d(2).v() for x in q] for q in g]
    assert [ev(M,L) for M in T['Gm']]==[[[x.v() for x in q] for q in P] for P in G]
    assert ev(T['RicT'][0],L)==Ric
    for n in['R01','R02','R03','R12','R13','R23']:
        i,j=int(n[1]),int(n[2]); assert ev(T[n][0],L)==[[Rm[l,k,i,j] for k in R4] for l in R4],n
    det=(gv[0][0]*gv[3][3]-gv[0][3]**2)*gv[1][1]*gv[2][2]; assert det==-S*S
    assert sum(iv[i][j]*Ric[i][j] for i in R4 for j in R4)==h2/S and Ric[2][2]==(r*h1-h)/(S*v)
    print('PASS ansatz: metric, inverse, partials, Christoffel, Riemann, Ricci, det, R, R_cc at',[str(x) for x in(a,r,c,h,h1,h2)],'nonzero Ricci entries',sum(x!=0 for q in Ric for x in q))
Z=lambda M,a,r,c:48*M*M*(r**6-15*r**4*a**2*c**2+15*r**2*a**4*c**4-a**6*c**6)/(r*r+a*a*c*c)**6
for M,a,r,c in[(F(1),F(1,2),F(3),F(1,3)),(F(2),F(3,2),F(1),F(-3,5)),(F(1),F(1),F(5,2),F(1,2)),(F(-1),F(2),F(-3),F(4,5)),(F(1),F(0),F(3),F(1,4))]:
    G,Rm,Ric,gv,iv,K=curv(ansatz(a,r,c,2*M*r,2*M,0))
    assert all(x==0 for q in Ric for x in q) and K==Z(M,a,r,c),(K,Z(M,a,r,c))
    # Boyer-Lindquist, from the coefficients of RH.QueensKerr.kerr; (sin,cos) rational at the point, jets to order 2
    for s0,c0 in[(F(3,5),F(4,5)),(F(-5,13),F(12,13))]:
        s=J({(0,0):s0,(0,1):c0,(0,2):-s0/2}); co=J({(0,0):c0,(0,1):-s0,(0,2):-c0/2}); q=J({(0,0):r,(1,0):1}); z=lift(0)
        S=q*q+a*a*co*co; D=q*q-2*M*q+a*a; o=-2*M*q*a*s*s/S
        G,Rm,Ric,gv,iv,K=curv([[-1*(1-2*M*q/S),z,z,o],[z,S/D,z,z],[z,z,S,z],[o,z,z,s*s*(q*q+a*a+2*M*q*a*a*s*s/S)]])
        assert all(x==0 for t in Ric for x in t) and K==Z(M,a,r,c0)
    print('PASS Kerr M,a,r,c =',M,a,r,c,': Ricci=0 in both charts, Kretschmann = closed form')
