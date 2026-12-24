import json,re,collections as C,sys
sys.setrecursionlimit(10**6)
G=[json.loads(l) for l in open('dag/graph.jsonl')]
N={g['name']:g for g in G}
print('rows',len(G),'unique',len(N),'keys',C.Counter(tuple(sorted(g)) for g in G).most_common(3))
E=[(a,d) for a in N for d in N[a]['deps']]
print('edges',len(E),'dangling',sum(d not in N for _,d in E),'self',sum(a==d for a,d in E))
out={a:[d for d in N[a]['deps'] if d in N and d!=a] for a in N}
inn=C.defaultdict(list)
for a in out:
  for d in out[a]: inn[d].append(a)
iso=[a for a in N if not out[a] and not inn[a]]
print('isolated',len(iso),'leaves(no deps)',sum(not out[a] for a in N),'sinks(unused)',sum(not inn[a] for a in N))
# components
seen={};comps=[]
for a in N:
  if a in seen: continue
  st=[a];seen[a]=1;c=[]
  while st:
    x=st.pop();c.append(x)
    for y in out[x]+inn[x]:
      if y not in seen: seen[y]=1;st.append(y)
  comps.append(c)
comps.sort(key=len,reverse=True)
print('components',len(comps),'top sizes',[len(c) for c in comps[:15]],'size hist',C.Counter(min(len(c),10) for c in comps))
for c in comps[1:12]:
  print(len(c),C.Counter('.'.join(N[x]['module'].split('.')[:4]) for x in c).most_common(3))
def top(m):
  p=m.split('.'); return '.'.join(p[:3]) if p[0]=='Vendor' and p[1]=='Whole' else '.'.join(p[:2]) if p[0]=='Vendor' else p[0]
cm=C.Counter(top(g['module']) for g in G);print('modules',cm.most_common(60))
im=C.Counter(top(N[a]['module']) for a in iso);print('iso by',im.most_common(25))
# cycles
idx={};state={}
def topo():
  ind={a:len(out[a]) for a in N};q=[a for a in N if ind[a]==0];n=0;dep={a:0 for a in N}
  while q:
    x=q.pop();n+=1
    for y in inn[x]:
      dep[y]=max(dep[y],dep[x]+1);ind[y]-=1
      if ind[y]==0:q.append(y)
  return n,dep
n,dep=topo();print('acyclic',n==len(N),n,'max depth',max(dep.values()))
print('most used',[(len(inn[a]),a) for a in sorted(N,key=lambda a:-len(inn[a]))[:25]])
def clo(r):
  s={r};st=[r]
  while st:
    for y in out[st.pop()]:
      if y not in s:s.add(y);st.append(y)
  return s
for r in ['RH.riemann_hypothesis','RH.generalized_riemann_hypothesis','RH.Stitch.TransferStep.widen_core_ge_three']:
  if r in N:
    s=clo(r);print(r,N[r]['module'],'closure',len(s),'deps',N[r]['deps'][:12]);print('   ',C.Counter(top(N[x]['module']) for x in s).most_common(10))
  else: print(r,'NOT IN GRAPH')
