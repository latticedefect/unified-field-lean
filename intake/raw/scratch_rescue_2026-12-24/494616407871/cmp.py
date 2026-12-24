import json,sys
L=lambda f:{(j:=json.loads(l))['name']:j for l in open(f)}
G=L('dag/graph.jsonl');T=L(sys.argv[1])
P={n for n in T if T[n]['module'].split('.')[0] in('Lib','New','Statements','OAI')}
print('rows',len(T),'ports',len(P),'dangling',sum(d not in T for t in T.values() for d in t['deps']))
bad=[n for n in T if n not in P and (n not in G or set(T[n]['deps'])-P!=set(G[n]['deps']) or T[n]['twins']!=G[n]['twins'] or T[n]['defs']!=G[n]['defs'])]
print('tree nodes whose old fields changed',len(bad),bad[:8])
u={}
for n,t in T.items():
  for d in t['deps']:
    if d in P:u.setdefault(d,[]).append(n)
for p in sorted(P,key=lambda p:-len(u.get(p,[])))[:int(sys.argv[2])]:print(' ',p,'|',T[p]['module'],'| used by',len(u.get(p,[])),u.get(p,[])[:3],'| deps',len(T[p]['deps']),T[p]['deps'][:3])
for r in ['RH.generalized_riemann_hypothesis','RH.Golden.goldenRH','RH.ProofStitch.grhRoot','RH.OpenAIERH.riemannHypothesis']:
  if r in T:print(r,T[r]['deps'])
