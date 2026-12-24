import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
RN={x['name']:x for x in R}
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
deps={n:set(x['deps']) for n,x in G.items()}
def parse(h):
    m=re.match(r'^[\(\{\[]([^:]*?) : (.*)[\)\}\]]$',h,re.S); return m.group(2).strip() if m else None
pat=re.compile(r'CriticalLine|ExtendedRiemannHypothesis\.Statement|GainLowerBound|ZerosOnLine|ExtendedRiemannHypothesis K')
# closed hypothesis types of ERH/Gain kind, and theorems with no hypotheses proving them
types=collections.Counter()
for x in R:
    for h in x['hyps']:
        t=parse(h)
        if t and pat.search(t) and len(t)<140: types[t]+=1
prf=collections.defaultdict(list)
for x in R:
    if not x['hyps']: prf[x['concl'].strip()].append((x['name'],x['module']))
for t,n in types.most_common(): print(n,t,'| proved by:',prf.get(t,'NONE')[:3])
