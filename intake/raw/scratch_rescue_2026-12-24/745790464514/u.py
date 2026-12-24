import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
I=[json.loads(l) for l in open('dag/intake_graph.jsonl')]
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
users=collections.defaultdict(set)
for n,x in G.items():
    for d in x['deps']: users[d].add(n)
pat=re.compile(r'RiemannHypothesis|EveryCharacter|GRH|grh|DirichletLNonvanishing|CriticalLine|ExtendedRiemann|ABC\.Conjecture|Beal|WeakBSD')
rows=[]
for x in R:
    hs=x['hyps']
    hit=[h for h in hs if pat.search(h.split(':',1)[-1]) and not h.startswith('[')]
    if not hit: continue
    # only those whose other hyps are just variables/instances (no other Prop hyps)? keep all
    nusers=len(users.get(x['name'],()))
    rows.append((nusers,x['name'],x['module'],[h[:90] for h in hit],len(hs),x['concl'][:160]))
print(len(rows),'theorems take RH/GRH/ERH/abc/Beal-type hypothesis')
z=[r for r in rows if r[0]==0]
print(len(z),'of them used by nothing')
mods=collections.Counter(r[2].split('.')[2] if r[2].startswith('Vendor.Whole') else r[2].split('.')[1] if r[2].startswith('Vendor') else r[2].split('.')[0] for r in z)
print(mods.most_common(40))
for r in z[:400]:
    if r[4]==len(r[3]): print('ONLYHYP',r[1],'::',r[5])
