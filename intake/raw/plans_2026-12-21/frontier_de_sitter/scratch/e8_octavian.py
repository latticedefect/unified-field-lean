"""Quick test (not a receipt): an orthogonal frame of eight walls that carries the E8 of the walls onto the record's 240 octavians,
with the fluxes on the Hurwitz line."""
import re, sys
from itertools import combinations, permutations
exec(open('e8_swap.py').read().split("par={'A'")[0].replace('print(','(lambda *a,**k:None)('))
src=open('../../../../../Definitions/Def_RH_Lattice_Octavians.lean').read()
tup=lambda t:[tuple(map(int,m.split(','))) for m in re.findall(r'⟨([^⟩]*)⟩',t) if m.count(',')==7 and re.fullmatch(r'[-\d, ]+',m)]
a=src.index('def Omega'); Om=set(tup(src[a:src.index('\nend',a)])); a=src.index('def simpleRoots'); SR=tup(src[a:src.index('\nend',a)])
print('Omega',len(Om),'simple',SR)
R,I,J,K=one,sm(-1,i),sm(-1,j),sm(-1,k)
second=[r for r in roots if all(ip(r,d)==0 for d in (one,i,j,k))]
pos=[r for r in second if r>tuple(-x for x in r)]
frames=[c for c in combinations(pos,4) if all(ip(a,b)==0 for a,b in combinations(c,2))]
print('second D4 frames',len(frames))
good=[]
for fr in frames:
    for p in permutations(fr):
        f=(R,I)+p+(K,J)
        im={tuple(int(ip(r,x)) for x in f) for r in roots}
        if im==Om: good.append(p)
print('good',len(good)); good.sort(key=lambda p:sum(abs(x) for r in p for x in r)); p=good[0]
for r in p: print(r,'level',sum(r)//3)
f=(R,I)+p+(K,J); o=lambda w:tuple(int(ip(w,x)) for x in f); inv_={o(r):r for r in roots}
print('preimages of simpleRoots'); [print(list(inv_[s])) for s in SR]
curv=(1,1,1,0,0,1,1,2,1,1); print('curv',o(curv),'sflux',o(fl[-1,-1,1]),'delta',o(delta))
print('counts A',sum((u[1]+u[6])%2==0 for u in Om),'B',sum((u[7]+u[6])%2==0 for u in Om),'P',sum((u[1]+u[7])%2==0 for u in Om),'AB',sum((u[1]+u[6])%2==0 and (u[7]+u[6])%2==0 for u in Om))
for n,w in {'XU':(1,1,1,0,1,0,1,1,1,Fr(1,2)),'XY':(1,1,1,0,0,1,1,1,1,Fr(1,2))}.items(): print(n,[str(ip(w,x)) for x in f])
