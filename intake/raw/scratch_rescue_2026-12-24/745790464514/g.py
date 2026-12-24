import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
print(len(R),len(G))
def fold(m):
    p=m.split('.')
    if p[:2]==['Vendor','Whole']: return '.'.join(p[2:4])
    if p[0]=='Vendor': return 'V.'+p[1]
    return p[0]
F=collections.defaultdict(set); 
for n,x in G.items(): F[fold(x['module'])].add(n)
f_of={n:fold(x['module']) for n,x in G.items()}
# cross-folder edges
E=collections.defaultdict(collections.Counter)
for n,x in G.items():
    for d in x['deps']:
        if d in f_of and f_of[d]!=f_of[n]: E[f_of[n]][f_of[d]]+=1
indeg=collections.Counter()
for a in E:
    for b in E[a]: indeg[b]+=1
print('folders',len(F))
iso=[(len(F[f]),f) for f in F if not E.get(f) and not indeg.get(f)]
print('ISOLATED folders',len(iso), sum(a for a,_ in iso))
for a,f in sorted(iso,reverse=True)[:70]: print(a,f)
# union-find comps
p={f:f for f in F}
def r(x):
    while p[x]!=x: x=p[x]
    return x
for a in E:
    for b in E[a]: p[r(a)]=r(b)
C=collections.defaultdict(list)
for f in F: C[r(f)].append(f)
print('COMPONENTS',[(len(c),sum(len(F[f]) for f in c)) for c in sorted(C.values(),key=len,reverse=True)][:15])
for c in sorted(C.values(),key=len,reverse=True)[1:12]: print(c)
