import json,re,collections as C
s=open('dag/viewer/index.html',encoding='utf-8').read()
i=s.index('{"areas":');d,_=json.JSONDecoder().raw_decode(s[i:].replace('<\\/','</'))
print(d['counts'],'nodes',len(d['nodes']))
V={x['n']:x for x in d['nodes']}
G={json.loads(l)['name']:json.loads(l) for l in open('dag/graph.jsonl')}
miss=[n for n in G if n not in V];print('graph nodes missing from viewer',len(miss));print(C.Counter('.'.join(G[n]['module'].split('.')[:4]) for n in miss).most_common(25))
print('viewer nodes with route info absent',sum(not x['h'] and not x['c'] for x in d['nodes']),'viewer nodes not in graph',sum(n not in G for n in V))
print('viewer open:',[x['n'] for x in d['nodes'] if x['o']])
R={}
for f in ['dag/routes.jsonl','dag/intake_graph.jsonl']:
  for l in open(f):
    r=json.loads(l);R.setdefault(r['name'],r)
cov=[n for n in G if n in R];print('graph nodes with a recorded statement',len(cov))
out={a:G[a]['deps'] for a in G};inn=C.defaultdict(list)
for a in out:
  for x in out[a]:inn[x].append(a)
def up(r):
  s={r};st=[r]
  while st:
    for y in inn[st.pop()]:
      if y not in s:s.add(y);st.append(y)
  return s-{r}
for r in ['RH.Thesis.CC.Skel.sonin_trace_identity','RH.Thesis.CC.Skel.eps_form_bound','RH.NaturalHodgeWiring.windowRealisation_tower','RH.Golden.goldenRH','HeckeMatch.geomFibreCount','HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet']:
  print('open',r,r in G,'dependents',len(up(r)),sorted(up(r))[:6], 'routes open flag',R.get(r,{}).get('open'))
H=lambda p:[n for n in R if any(re.search(p,h.split(':',1)[-1]) for h in R[n]['hyps'])]
rh=H(r'^\s*RiemannHypothesis\)$');print('statements with hypothesis exactly RiemannHypothesis',len(rh),rh[:10])
ec=H(r'EveryCharacter\)$|GoldenRH\)$|EveryChar');print('GRH-form hypothesis',len(ec),ec[:12])
print('ProofStitch.grhRoot deps',out.get('RH.ProofStitch.grhRoot'),inn.get('RH.ProofStitch.grhRoot'))
def show(n):
  r=R.get(n);print('\n*',n,'|',G[n]['module'] if n in G else '');print('  ',(' '.join(r['hyps'])[:420]+'  ⊢ '+r['concl'][:420].replace('\n',' ')) if r else 'NO RECORDED STATEMENT')
for pre in ['RH.YMDictionary','RH.HeckeGauge','RH.MigdalJoin','RH.DeSitterWell','RH.BilliardBound']:
  c=sorted([n for n in G if n.startswith(pre+'.')],key=lambda n:-len({'.'.join(x.split('.')[:2]) for x in out[n]}))[:3]
  for n in c: show(n);print('   deps',out[n][:8])
