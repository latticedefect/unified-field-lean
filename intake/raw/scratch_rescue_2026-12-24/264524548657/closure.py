import os,re,sys
root='/Users/tomblackburn/Developer/rh-lean'
def path(m):
    p=os.path.join(root,*m.split('.'))+'.lean'
    return p if os.path.exists(p) else None
seen=set();stack=[sys.argv[1]];target=sys.argv[2]
parent={}
while stack:
    m=stack.pop()
    if m in seen: continue
    seen.add(m)
    p=path(m)
    if not p: continue
    for line in open(p,encoding='utf-8'):
        mm=re.match(r'^import\s+(\S+)',line)
        if mm:
            d=mm.group(1)
            if d not in seen:
                parent.setdefault(d,m); stack.append(d)
print(target in seen, len(seen))
if target in seen:
    x=target
    while x in parent: print(x); x=parent[x]
