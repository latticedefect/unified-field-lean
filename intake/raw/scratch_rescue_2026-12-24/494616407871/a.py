import json,re,sys,collections as C
sys.path.insert(0,'scripts');sys.dont_write_bytecode=True
import viewer as V
G={}
for l in open('dag/graph.jsonl'):
  g=json.loads(l);G[g['name']]=g
ar={n:V.area_of(g['namespace']) for n,g in G.items()}
cnt=C.Counter(ar.values());print(cnt)
oth=C.Counter('.'.join(G[n]['namespace'].split('.')[:2]) for n in G if ar[n]==V.OTHER);print('Other prefixes',oth.most_common(25))
out={a:[d for d in G[a]['deps'] if d in G] for a in G};inn=C.defaultdict(list)
for a in out:
  for d in out[a]:inn[d].append(a)
E=[(a,d) for a in out for d in out[a]]
print('cross-area edges',sum(ar[a]!=ar[d] for a,d in E),'of',len(E))
fam=lambda n:'.'.join(n.split('.')[:2])
print('cross-namespace edges',sum(fam(a)!=fam(d) for a,d in E))
# physics vs number theory by namespace vocabulary
phys=re.compile(r'(Yang|^YM|\.YM|Wilson|Kerr|Hawking|Horizon|DeSitter|Vacuum|Billiard|Hartnoll|Turok|Lisi|Gauge|Photon|Migdal|StatementsV3|Superradian|Colour|Flux|Wall|Berry|DoubleCopy|MassGap|Friedmann|Spin|Primon|LeeYang|Helicity|CFT|Thermal|Tensor[P]|Framework|Substrate|Bootstrap|Hagedorn|LightCone|ReferenceWell|FluxQuantum|Universe)')
P={n for n in G if phys.search(G[n]['namespace'])}
print('physics-named statements',len(P),C.Counter(fam(n) for n in P).most_common(45))
isoP=[n for n in P if not out[n] and not inn[n]];print('isolated physics',len(isoP))
x=[(a,d) for a,d in E if (a in P)!=(d in P)]
print('edges physics<->other',len(x),'phys uses other',sum(a in P for a,d in x),'other uses phys',sum(d in P for a,d in x))
# main component
seen={}
def comp(r):
  s={r};st=[r]
  while st:
    z=st.pop()
    for y in out[z]+inn[z]:
      if y not in s:s.add(y);st.append(y)
  return s
main=comp('RH.riemann_hypothesis');print('main comp',len(main),'physics in main',len(P&main))
print('physics namespaces outside main',C.Counter(fam(n) for n in P-main).most_common(20))
print('physics namespaces inside main',C.Counter(fam(n) for n in P&main).most_common(30))
def down(r):
  s={r};st=[r]
  while st:
    for y in out[st.pop()]:
      if y not in s:s.add(y);st.append(y)
  return s
def upc(r):
  s={r};st=[r]
  while st:
    for y in inn[st.pop()]:
      if y not in s:s.add(y);st.append(y)
  return s
for r in ['RH.riemann_hypothesis','RH.OpenAIERH.riemannHypothesis','RH.generalized_riemann_hypothesis','RH.Stitch.TransferStep.widen_core_ge_three']:
  u=upc(r)-{r};print('downstream of',r,len(u),'physics',len(u&P),C.Counter(fam(n) for n in u).most_common(12))
print('is there RH.ProofStitch',[ (n,len(inn[n])) for n in G if n.startswith('RH.ProofStitch')][:40])
for k in ['weakBSD','WeakBSD','Wightman','combined_acceptance','BsdRank']:
  print(k,[n for n in G if k.lower() in n.lower()][:8])
# areas matrix
m=C.Counter((ar[a][:26],ar[d][:26]) for a,d in E if ar[a]!=ar[d]);print(m.most_common(25))
# joins: statements whose deps span physics and nonphysics
j=[n for n in G if any(d in P for d in out[n]) and any(d not in P for d in out[n])]
print('statements applying both a physics and a non-physics node',len(j),C.Counter(fam(n) for n in j).most_common(25))
