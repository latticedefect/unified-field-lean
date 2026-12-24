import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
def parse(h):
    m=re.match(r'^[\(\{\[]([^:]*?) : (.*)[\)\}\]]$',h,re.S); return m.group(2).strip() if m else None
# proofs with no hypotheses and closed conclusion
prf=collections.defaultdict(list)
for x in R:
    if not x['hyps']: prf[x['concl'].strip()].append(x['name'])
# rfl aliases known from the record
alias={'RH.AlpoClose.EveryCharacter':['RH.generalized_riemann_hypothesis'],'RiemannHypothesis':['RH.riemann_hypothesis'],'_root_.RiemannHypothesis':['RH.riemann_hypothesis']}
for k,v in alias.items(): prf[k]+=v
pairs=[]
for x in R:
    for h in x['hyps']:
        t=parse(h)
        if t and t in prf and not x['name'] in prf[t]:
            pairs.append((x['name'],t,prf[t]))
deps={n:set(x['deps']) for n,x in G.items()}
applied=collections.defaultdict(bool)
for n,d in deps.items():
    for T,t,P in pairs:
        if T in d and any(p in d for p in P): applied[(T,t)]=True
un=[(T,t,P) for T,t,P in pairs if not applied[(T,t)]]
print('theorem/hypothesis pairs where the hypothesis is a proved theorem:',len(pairs),'; never applied together:',len(un))
byh=collections.defaultdict(list)
for T,t,P in un: byh[t].append(T)
for t,Ts in sorted(byh.items(),key=lambda z:-len(z[1])):
    print(f"{len(Ts):3d}  {t[:80]}  <= {prf[t][0]}  e.g. {Ts[:2]}")
print('-----')
R2={x['name']:x for x in R}
for t in ['RiemannHypothesis','RH.AlpoClose.EveryCharacter','Alpoge.ExtendedRiemannHypothesis.Statement','OAI.NumberTheory.ExtendedRiemannHypothesis.GainLowerBound','RH.PhaseIndependence.Shtuka.GRHRoot','RH.OpenAIERH.CriticalLine']:
    Ts=byh.get(t,[])
    same=[T for T in Ts if re.search(r'^(RiemannHypothesis|RH\.Thesis\.RiemannHypothesis|riemannZeta s ≠ 0|_root_\.RiemannHypothesis)$',R2[T]['concl'].strip())]
    print(t,len(Ts),'conclude RH again:',len(same),'other:',len(Ts)-len(same))
    if t=='RiemannHypothesis':
        for T in Ts:
            if T not in same: print('    ',T,'::',R2[T]['concl'][:110].replace('\n',' '))
