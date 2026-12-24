# Data for IcosianHecke.lean: the ten neighbours 1 + u at 3, and for p = 31, 41, 61 the splitting, the classes and the counts.
import json
load('icosian_t3.sage')   # recomputes units, reps, splitting, act
def dbl(z):
    c=vector(K(z)); return [int(2*c[0]),int(2*c[1])]
us=[]
for a in reps:
    u=-a-1; assert u in units and u.reduced_trace()==1; us.append([dbl(z) for z in u.coefficient_tuple()])
out={'u':us,'levels':{}}
for p in [31,41,61]:
    F,r,(ja,jb),rho=splitting(p); pts=list(F)+['oo']; RU=[rho(u) for u in units]
    idx=lambda x: p if x=='oo' else int(x)
    seen={}; orbs=[]
    for x in pts:
        if x in seen: continue
        orb={act(m,x,F) for m in RU}; orbs.append(sorted(orb,key=lambda y: idx(y)))
        for y in orb: seen[y]=len(orbs)-1
    cls=[seen[F(k)] if k<p else seen['oo'] for k in range(p+1)]
    rep=[idx(o[0]) for o in orbs]
    al=[-a for a in reps]
    T=[[sum(1 for m in [rho(x) for x in al] if seen[act(m,(F(rp) if rp<p else 'oo'),F)]==j) for j in range(len(orbs))] for rp in rep]
    out['levels'][str(p)]={'r':int(r),'J':[int(ja),int(jb)],'cls':[int(c) for c in cls],'rep':[int(c) for c in rep],'size':[len(o) for o in orbs],'T':[[int(v) for v in row] for row in T]}
    print(p,'r',r,'J',(ja,jb),'sizes',[len(o) for o in orbs],'T',T)
json.dump(out,open('icosian_t3_data.json','w'))
print('u (doubled coordinates):',us)
