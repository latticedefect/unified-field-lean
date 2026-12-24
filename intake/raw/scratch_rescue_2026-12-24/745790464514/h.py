import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
G={x['name']:x for x in map(json.loads,open('dag/graph.jsonl'))}
defs=collections.Counter(d for x in G.values() for d in x['defs'])
alld=set(defs)
def head(t):
    m=re.match(r'\(?([A-Za-z_][\w.\'✝]*)',t.strip()); return m.group(1) if m else ''
hyp=collections.defaultdict(list); con=collections.defaultdict(list)
for x in R:
    con[head(x['concl'])].append(x)
    for h in x['hyps']:
        m=re.match(r'^[\(\{\[]([^:]*?) : (.*)[\)\}\]]$',h,re.S)
        if not m: continue
        t=m.group(2).strip(); hd=head(t)
        if hd.startswith('RH.') or '.' in hd:
            hyp[hd].append((x['name'],t))
# heads which occur as hypotheses, are they concluded somewhere?
rows=[]
for hd,u in hyp.items():
    names={a for a,_ in u}
    if hd not in con: rows.append((len(names),hd,None))
    else: rows.append((len(names),hd,len(con[hd])))
json.dump([(a,b,c) for a,b,c in rows],open('/private/tmp/claude-501/s/745790464514/scratchpad/hyp.json','w'))
never=[r for r in rows if r[2] is None]
print('distinct hyp heads',len(rows),'never concluded',len(never))
# exact match of a closed hypothesis type to a no-hypothesis conclusion
hf=[x for x in R if not [h for h in x['hyps']]]
cc=collections.defaultdict(list)
for x in hf: cc[x['concl'].strip()].append(x['name'])
ex=collections.defaultdict(set)
for hd,u in hyp.items():
    for n,t in u:
        if t in cc: ex[t].add(n)
print('\nHYPOTHESES ALREADY PROVED WITHOUT HYPOTHESIS (type string equal)',len(ex))
for t,s in sorted(ex.items(),key=lambda z:-len(z[1])): print(len(s),t[:140],'<=',cc[t][:3],'|| used by e.g.',sorted(s)[:3])
