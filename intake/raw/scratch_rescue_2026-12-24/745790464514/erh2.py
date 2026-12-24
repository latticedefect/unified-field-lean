import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
deps={n:set(x['deps']) for n,x in G.items()}
def parse(h):
    m=re.match(r'^[\(\{\[]([^:]*?) : (.*)[\)\}\]]$',h,re.S); return m.group(2).strip() if m else None
erh={'Alpoge.ExtendedRiemannHypothesis.Statement':'RH.DedekindLine.alpoge_erh','RH.OpenAIERH.CriticalLine':'RH.OpenAIERH.dedekindZeta_criticalLine',
'OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine':'RH.OpenAIERH.dedekindZeta_criticalLine','RH.ERHBridge.ExtendedRiemannHypothesis.Statement':'RH.DedekindLine.erh_bridge_copy',
'RH.ERHBridge.CM.CMDedekindZetaZerosOnLine':'RH.DedekindLine.cm_form','RH.ERHBridge.CM.TotallyRealDedekindZetaZerosOnLine':'RH.DedekindLine.totallyReal_form',
'OAI.NumberTheory.ExtendedRiemannHypothesis.GainLowerBound':'RH.OpenAIERH.Under.gainLowerBound'}
other={'RiemannHypothesis','RH.AlpoClose.EveryCharacter','RH.PhaseIndependence.Shtuka.GRHRoot'}
proofs=set(erh.values())|{'RH.riemann_hypothesis','RH.generalized_riemann_hypothesis','RH.ProofStitch.grhRoot','RH.ProofStitch.criticalLine_openai','RH.OpenAIERH.Under.criticalLine_of_nodes','RH.ProofStitch.grhRoot_through_openai_door'}
again=re.compile(r'^(RiemannHypothesis|RH\.Thesis\.RiemannHypothesis|riemannZeta s ≠ 0|_root_\.RiemannHypothesis|RH\.AlpoClose\.EveryCharacter|RH\.PhaseIndependence\.Shtuka\.GRHRoot|DirichletLNonvanishingRightOfHalf|RH\.OpenAIERH\.\w*CriticalLine|OAI\.NumberTheory\.ExtendedRiemannHypothesis\.(CriticalLine|GainLowerBound)|Alpoge\.ExtendedRiemannHypothesis\.Statement|RH\.ERHBridge\.ExtendedRiemannHypothesis\.Statement|RH\.ERHBridge\.CM\.\w+)$')
for x in R:
    ts=[parse(h) for h in x['hyps']]
    hit=[t for t in ts if t in erh]
    if not hit or x['name'] in proofs: continue
    applied=[n for n,d in deps.items() if x['name'] in d and (d & proofs)]
    c=x['concl'].strip().replace('\n',' ')
    tag='AGAIN' if again.match(c) else ('APPLIED' if applied else 'KEEP')
    rest=[t[:50] for t in ts if t in other]
    print(tag,'|',x['module'],'|',x['name'],'|',','.join(sorted(set(hit))).replace('OAI.NumberTheory.ExtendedRiemannHypothesis.','OAI.'),'| also',rest,'| ⊢',c[:110], '| applied by' if applied else '', applied[:2])
