import re,json,collections
src=open('Vendor/Dec13/TieOut.lean').read()
lines=src.split('\n')
out=[]
i=0
while i<len(lines):
    l=lines[i]
    if l.startswith('theorem RH.TieOut'):
        j=i; buf=[]
        while True:
            buf.append(lines[j])
            if ':=' in lines[j]: break
            j+=1
        stmt=' '.join(x.strip() for x in buf)
        stmt=stmt[:stmt.index(':=')]
        m=re.match(r'theorem (\S+) (.*)',stmt)
        name=m.group(1); rest=m.group(2)
        # binder
        bm=re.match(r'\((\w+) : ([^)]*)\)\s*:\s*(.*)',rest)
        out.append(dict(line=i+1,name=name,binder=bm.group(2) if bm else None,concl=(bm.group(3) if bm else rest).strip()))
        i=j
    i+=1
json.dump(out,open('/private/tmp/claude-501/s/264524548657/scratchpad/tie.json','w'),indent=0,ensure_ascii=False)
print(len(out))
print(collections.Counter(o['binder'] for o in out))
c=collections.Counter(o['concl'] for o in out)
print(len(c),'distinct conclusions')
for k,v in c.most_common(12): print(v,k[:150])
for o in out:
    if o['concl'] in ('RiemannHypothesis','RH.AlpoClose.EveryCharacter') or o['concl'].startswith('RiemannHypothesis') : print('ROOT',o['line'],o['name'],o['concl'][:80])
