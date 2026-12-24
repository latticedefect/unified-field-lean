import re,os,sys
root=sys.argv[1]; start=sys.argv[2:]
seen=set(); st=list(start); ext=set()
while st:
    m=st.pop()
    if m in seen: continue
    p=os.path.join(root,m.replace('.','/')+'.lean')
    if not os.path.exists(p): ext.add(m.split('.')[0]); continue
    seen.add(m)
    for l in open(p,errors='ignore'):
        mm=re.match(r'^\s*(?:public\s+)?import\s+(\S+)',l)
        if mm: st.append(mm.group(1))
print(len(seen),'local modules; external roots',sorted(ext))
