import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
deps={n:set(x['deps']) for n,x in G.items()}
def parse(h):
    m=re.match(r'^[\(\{\[]([^:]*?) : (.*)[\)\}\]]$',h,re.S); return m.group(2).strip() if m else None
roots={'RiemannHypothesis':['RH.riemann_hypothesis'],'RH.AlpoClose.EveryCharacter':['RH.generalized_riemann_hypothesis'],
 'RH.PhaseIndependence.Shtuka.GRHRoot':['RH.ProofStitch.grhRoot','RH.ProofStitch.grhRoot_through_openai_door']}
again=re.compile(r'^(RiemannHypothesis|RH\.Thesis\.RiemannHypothesis|riemannZeta s ≠ 0|_root_\.RiemannHypothesis|RH\.AlpoClose\.EveryCharacter|RH\.PhaseIndependence\.Shtuka\.GRHRoot|DirichletLNonvanishingRightOfHalf)$')
out=[]
for x in R:
    ts=[parse(h) for h in x['hyps']]
    hit=[t for t in ts if t in roots]
    if not hit: continue
    if any(x['name'] in roots[t] for t in hit): continue
    applied=any(x['name'] in d and any(p in d for t in hit for p in roots[t]) for d in deps.values())
    if applied: continue
    if again.match(x['concl'].strip()): continue
    out.append((x['module'],x['name'],hit))
mods=collections.Counter(m for m,_,_ in out)
print(len(out),'statements in',len(mods),'modules')
for m,n,h in sorted(out): print(m,'|',n,'|',','.join(sorted(set(h))))
