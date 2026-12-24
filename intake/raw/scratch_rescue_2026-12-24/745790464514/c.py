import json,collections,re
R=[json.loads(l) for l in open('dag/routes.jsonl')]
def parse(h):
    m=re.match(r'^[\(\{\[]([^:]*?) : (.*)[\)\}\]]$',h,re.S)
    return m.group(2).strip() if m else h
closed=re.compile(r"^[A-Za-z_][\w.']*( (\d+|\(\d+\)))*$")
def isclosed(t): return bool(closed.match(t)) and '.' in t and not t.startswith('Real') and t not in('ℕ','ℝ')
have={}
rules=[]
for x in R:
    hs=[parse(h) for h in x['hyps']]
    rules.append((x['name'],x['concl'].strip(),hs))
known={}
for n,c,hs in rules:
    if not hs: known.setdefault(c,(n,[]))
ch=True
while ch:
    ch=False
    for n,c,hs in rules:
        if hs and all(h in known for h in hs):
            if c not in known: known[c]=(n,hs); ch=True
            m=re.match(r'^([^↔]+?) ↔ ([^↔]+)$',c)
        m=re.match(r'^([^↔∀∃]+?) ↔ ([^↔∀∃]+)$',c)
        if m and all(h in known for h in hs):
            a,b=m.group(1).strip(),m.group(2).strip()
            for p,q in((a,b),(b,a)):
                if p in known and q not in known: known[q]=(n,hs+[p]); ch=True
print('RH known',known.get('RiemannHypothesis'))
use=collections.defaultdict(set)
for n,c,hs in rules:
    for h in hs:
        if isclosed(h): use[h].add(n)
d=[(len(s),h) for h,s in use.items() if h in known]
o=[(len(s),h) for h,s in use.items() if h not in known]
print('closed hyps derivable',len(d),'carrying theorems',len(set().union(*[use[h] for _,h in d])))
uncond=[n for n,c,hs in rules if hs and all(h in known for h in hs)]
print('theorems with ALL hyps derivable',len(uncond))
novel=[(n,c) for n,c,hs in rules if hs and all(h in known for h in hs) and known.get(c,(None,None))[0]==n and c not in ('RiemannHypothesis',)]
print('conclusions reachable only that way',len(novel))
for n,c in novel[:80]: print('  *',n,'::',c[:200])
print('\nDERIVABLE HYPS'); 
for k,h in sorted(d,reverse=True)[:60]: print(k,h[:110],'<=',known[h][0],known[h][1][:2])
print('\nOPEN CLOSED HYPS',len(o))
for k,h in sorted(o,reverse=True)[:110]: print(k,h[:130])
