import json,collections as C
G={}
for l in open('dag/graph.jsonl'):
  g=json.loads(l);G[g['name']]=g
R={}
for l in open('dag/routes.jsonl'):
  g=json.loads(l);R[g['name']]=g
print('routes',len(R),'in graph',sum(n in G for n in R),'routes not in graph',sum(n not in G for n in R),'graph no routes',sum(n not in R for n in G))
miss=[n for n in R if n not in G];print(C.Counter(R[n]['module'].split('.')[0]+':'+'.'.join(n.split('.')[:3]) for n in miss).most_common(20))
print('open',[(n,n in G) for n in R if R[n]['open']])
print('doors',sum(r['door'] for r in R.values()),'equiv',sum(r['equiv'] for r in R.values()),'live',sum(r['live'] for r in R.values()))
D=[n for n in R if R[n]['door']]
nd=[n for n in D if not R[n]['hyps']];print('doors with no hyps',nd)
print('keys',list(R[D[0]].keys()))
# exact duplicate statements
def dups(rows):
  c=C.defaultdict(list)
  for r in rows:c[(tuple(r['hyps']),r['concl'])].append(r['name'])
  d=[v for v in c.values() if len(v)>1]
  return len(d),sum(len(v)-1 for v in d),sorted(d,key=len,reverse=True)[:6]
print('dup routes',dups(R.values()))
I=[json.loads(l) for l in open('dag/intake_graph.jsonl')]
print('intake',len(I),'in graph too',sum(i['name'] in G for i in I),'open',sum(i['open'] for i in I),'doors',sum(i['door'] for i in I),C.Counter(tuple(i['axioms']) for i in I).most_common(8))
print('intake module roots',C.Counter(i['module'].split('.')[0]=='Vendor' for i in I))
# feeding a door
out={a:[d for d in G[a]['deps'] if d in G] for a in G}
def up(doors):
  s=set(d for d in doors if d in G);st=list(s)
  while st:
    for y in out[st.pop()]:
      if y not in s:s.add(y);st.append(y)
  return s
u=up(D);print('nodes reached from any known door',len(u))
inn=C.defaultdict(list)
for a in out:
  for d in out[a]:inn[d].append(a)
for r in ['RH.riemann_hypothesis','RH.generalized_riemann_hypothesis','RH.OpenAIERH.riemannHypothesis','RH.AlpoClose.riemannHypothesis_of_everyCharacter','RH.zeta_ne_zero_of_half_lt_re']:
  print(r,r in G, 'used by',len(inn[r]),inn[r][:12],'deps',G.get(r,{}).get('deps'))
