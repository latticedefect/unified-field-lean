import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
users=collections.defaultdict(set)
for n,x in G.items():
    for d in x['deps']: users[d].add(n)
pat=re.compile(r':\s*(_root_\.)?(RiemannHypothesis|RH\.AlpoClose\.EveryCharacter|DirichletLNonvanishingRightOfHalf|RH\.Thesis\.RiemannHypothesis|RH\.PhaseIndependence\.Shtuka\.GRHRoot|RH\.OpenAIERH\.CriticalLine|OAI\.NumberTheory\.ExtendedRiemannHypothesis\.CriticalLine|Alpoge\.ExtendedRiemannHypothesis\.Statement|RH\.GRHWire\.\w+|.*GRH\w*|OAI\.NumberTheory\.ABC\.Conjecture)\b')
out=[]
for x in R:
    hit=[h for h in x['hyps'] if pat.search(h)]
    if not hit: continue
    other=[h for h in x['hyps'] if h not in hit and not re.match(r'^[\{\[\(]\w[\w ]* : (ℕ|ℝ|ℂ|ℤ|Type\*?|Type u\w*|Sort \w+)[\)\}\]]$',h) and not h.startswith('[')]
    out.append((len(users.get(x['name'],())),x['name'],x['module'],[h[:60] for h in hit],[h[:70] for h in other],x['concl'][:230].replace('\n',' ')))
print(len(out))
seen=collections.Counter()
for u,n,m,hit,oth,c in sorted(out,key=lambda r:(r[0],r[2])):
    if u: continue
    print(f"{n}\n   hyp {hit} | other {len(oth)} {oth[:2]}\n   ⊢ {c}")
