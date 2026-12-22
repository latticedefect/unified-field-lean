"""Quick test (not a receipt): inside E8 = delta^perp/delta, the eight fluxes kept by the glides, the corner swap, the glides'
parities and the gauge walls. Directions: 3 of space, then X Y U V F W Z."""
from fractions import Fraction as Fr
from itertools import product
N=['s','s2','s3','X','Y','U','V','F','W','Z']; ix={n:i for i,n in enumerate(N)}
ip=lambda a,b: Fr(sum(s*t for s,t in zip(a,b)))-Fr(sum(a)*sum(b))/9
def flux(S): return tuple(0 if n in S else 1 for n in N)
def rt(p,q): return tuple((n==p)-(n==q) for n in N)
add=lambda *v: tuple(map(sum,zip(*v))); sm=lambda c,v: tuple(c*x for x in v)
delta=(2,2,2,1,1,1,1,2,2,1)
i,j,k=rt('X','U'),rt('Y','V'),rt('F','W')
# flux with signs: + if the first member of the pair is a zero of the wall (a leg of the flux)
fl={e:flux([('X','U')[e[0]<0],('Y','V')[e[1]<0],('F','W')[e[2]<0],'Z']) for e in product((1,-1),repeat=3)}
one=add(fl[1,1,1],fl[-1,-1,-1]); print('1 =',one,'norm',ip(one,one),'delta',ip(one,delta))
print('i,j,k gram',[[int(ip(a,b)) for b in (one,i,j,k)] for a in (one,i,j,k)])
ok=all(sm(2,fl[e])==add(one,sm(-e[0],i),sm(-e[1],j),sm(-e[2],k)) for e in fl); print('2 flux = 1 - e1 i - e2 j - e3 k:',ok)
print('fluxes orthogonal to delta:',all(ip(f,delta)==0 for f in fl.values()))
# all roots of delta^perp / delta : search E8 = complement of delta, dual
simple=[(1,0,0,0,0,0,0,-1,0,0),(0,-1,1,0,0,0,0,0,0,0),(0,0,0,0,0,0,0,1,-1,0),(0,1,0,0,0,1,0,0,1,0),(0,0,0,1,0,-1,0,0,0,0),(0,0,0,-1,0,0,0,0,0,1),(0,0,0,0,0,0,1,0,0,-1),(0,0,0,0,1,0,-1,0,0,0)]
roots=set(simple)
while True:
    new=set()
    for r in roots:
        for s in simple:
            t=add(r,sm(-ip(r,s),s)); t=tuple(int(x) for x in t)
            if t not in roots: new.add(t)
    if not new: break
    roots|=new
print('roots',len(roots))
par={'A':lambda w:(w[3]+w[5]+w[7]+w[8])%2,'B':lambda w:(w[4]+w[6]+w[7]+w[8])%2,'P':lambda w:(sum(w)//3+w[9])%2}
par['AB']=lambda w:(par['A'](w)+par['B'](w))%2
par['OAB']=lambda w:(w[3]+w[4]+w[5]+w[6]+w[9]+sum(w)//3)%2
print('delta parity',{n:f(delta) for n,f in par.items()})
def inv(ns,R=roots): return {r for r in R if all(par[n](r)==0 for n in ns)}
def comps(R):
    R=set(R); out=[]
    while R:
        st=[next(iter(R))]; c=set(st)
        while st:
            a=st.pop()
            for b in list(R):
                if b not in c and ip(a,b)!=0: c.add(b); st.append(b)
        out.append(c); R-=c
    return out
def rank(vs):
    m=[list(map(Fr,v)) for v in vs]; r=0
    for c in range(10):
        p=next((q for q in range(r,len(m)) if m[q][c]!=0),None)
        if p is None: continue
        m[r],m[p]=m[p],m[r]
        for q in range(len(m)):
            if q!=r and m[q][c]!=0:
                f=m[q][c]/m[r][c]; m[q]=[x-f*y for x,y in zip(m[q],m[r])]
        r+=1
    return r
for ns in (['A'],['B'],['AB'],['P'],['OAB'],['A','B'],['A','P'],['A','B','P']):
    R=inv(ns); print(ns,len(R),sorted([(len(c),rank(c)) for c in comps(R)]))
D=[one,i,j,k]
modd=lambda w: tuple(ip(w,d) for d in D)
F4={r for r in roots if all(ip(r,s)==0 for s in roots if all(ip(s,d)==0 for d in D))}
comp={r for r in roots if all(ip(r,d)==0 for d in D)}
print('in the flux D4',len(F4),' orthogonal to it',len(comp),'rank',rank(comp))
print('second D4 roots:',sorted(r for r in comp if sum(r)>0 or (sum(r)==0 and r>tuple(-x for x in r))))
g={'wall XU':(1,1,1,0,1,0,1,1,1,Fr(1,2)),'wall XY':(1,1,1,0,0,1,1,1,1,Fr(1,2))}
for n,w in g.items(): print(n,'norm',ip(w,w),'delta',ip(w,delta),'flux D4 pairings',[str(ip(w,d)) for d in D],'fluxes',[str(ip(w,f)) for f in fl.values()],'integral on second D4',all(ip(w,r).denominator==1 for r in comp),'on roots',sorted({str(ip(w,r)) for r in roots}))
swap=lambda w:(w[0],w[1],w[2],w[5],w[6],w[3],w[4],w[8],w[7],w[9])
al=lambda w:(w[0],w[1],w[2],w[3],w[8],w[5],w[7],w[4],w[6],w[9]) # Y->F->V->W->Y
print('swap: 1,i,j,k ->',swap(one)==one,swap(i)==sm(-1,i),swap(j)==sm(-1,j),swap(k)==sm(-1,k))
print('al: 1->1',al(one)==one,'i->i',al(i)==i,'j->k',al(j)==k,'k->-j',al(k)==sm(-1,j))
print('swap on delta',swap(delta)==delta,'on second D4 trivially',all(swap(r)==r for r in comp),'delta',swap(delta))
