# Shortest normal form of a polynomial in r,a,c,h,h1,h2 modulo S=r^2+a^2c^2, A=r^2+a^2, D=A-h.
import itertools
ORD=[]
for perm in [('c','a','h','A','r','S','D'),('c','h','a','A','r','S','D'),('c','a','r','h','D','A','S'),('c','r','a','D','A','S','h'),('c','a','A','D','r','S','h'),
             ('S','A','D','c','a','r','h'),('D','A','S','c','a','r','h'),('D','c','a','A','r','S','h'),('D','c','A','a','r','S','h'),('D','c','A','r','a','S','h'),('D','A','c','r','a','S','h'),('D','A','r','a','c','S','h'),('D','S','A','r','a','c','h'),('D','S','r','A','a','c','h'),('D','r','A','a','c','S','h'),('D','r','c','a','A','S','h'),('D','r','a','c','A','S','h'),('D','r','S','a','c','A','h'),('D','c','r','a','A','S','h')]:
    Q0=PolynomialRing(QQ,names=('h2','h1')+perm,order='lex'); g0=Q0.gens_dict()
    I=Q0.ideal([g0['S']-g0['r']^2-g0['a']^2*g0['c']^2, g0['A']-g0['r']^2-g0['a']^2, g0['D']-g0['A']+g0['h']])
    ORD.append((Q0,g0,I))
CACHE={}
def compact(p):
    p=P(p)
    if p in CACHE: return CACHE[p]
    best=None
    for Q0,g0,I in ORD:
        q=I.reduce(p(*[g0[n] for n in ('r','a','c','h','h1','h2')]))
        fa=q.factor(); sc=sum(len(f.monomials())+sum(m.degree() for m in f.monomials())/20 for f,e in fa)
        if best is None or sc<best[0]: best=(sc,fa)
    CACHE[p]=best[1]; return best[1]
