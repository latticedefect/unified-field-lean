import json,collections
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
I={x['name']:x for x in map(json.loads,open('dag/intake_graph.jsonl'))}
users=collections.defaultdict(set)
for D in (G,I):
  for n,x in D.items():
    for d in x['deps']+x.get('intake_deps',[]): users[d].add(n)
for root in ['RH.riemann_hypothesis','RH.generalized_riemann_hypothesis','New.grh','RH.OpenAIERH.riemannHypothesis','RH.OpenAIERH.dedekindZeta_criticalLine','RH.DedekindLine.alpoge_erh','RH.ProofStitch.criticalLine_openai','RH.AbcRow.conjecture','RH.ProofStitch.grhRoot','New.zeta_zeros_on_line','OAI.NumberTheory.Beal.beal','RH.BilliardBound.heckeOfDirichlet']:
    u=users.get(root,set())
    print(root,'in G' if root in G else '','in I' if root in I else '',len(u),sorted(u)[:12])
