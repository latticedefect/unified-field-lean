import re, json
L=open('/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Nov05/EFBridge.lean').read().split('\n')
N=len(L)
# comment-state per line: True if the line starts inside a block comment
incom=[False]*N
depth=0
for i,l in enumerate(L):
    incom[i]= depth>0
    j=0
    while j<len(l):
        if depth==0 and l.startswith('--',j): break
        if l.startswith('/-',j): depth+=1; j+=2; continue
        if depth>0 and l.startswith('-/',j): depth-=1; j+=2; continue
        j+=1
declre=re.compile(r'^(private )?(noncomputable )?(protected )?(theorem|lemma|def|instance|abbrev|structure)\b')
structre=re.compile(r'^(section|end\b|namespace |open |variable |/-!|attribute )')
items=[]  # (kind,start,end) 0-based inclusive
heads=[i for i in range(N) if not incom[i] and declre.match(L[i])]
def prefix_start(h):
    p=h
    while p>0:
        q=p-1
        l=L[q]
        if re.match(r'^set_option .* in\s*$',l) or l.startswith('@['):
            p=q; continue
        if l.rstrip().endswith('-/') and not incom[q] and L[q].lstrip().startswith('/--'):
            p=q; continue
        if l.rstrip().endswith('-/') and incom[q]:
            # find start of this comment
            r=q
            while r>0 and incom[r]: r-=1
            if L[r].lstrip().startswith('/--'):
                p=r; continue
        break
    return p
decls=[]
for h in heads:
    p=prefix_start(h)
    decls.append((p,h))
# end of each decl: before next prefix or next structural line (not in comment)
struct=[i for i in range(N) if not incom[i] and structre.match(L[i])]
out=[]
for k,(p,h) in enumerate(decls):
    nxt=decls[k+1][0] if k+1<len(decls) else N
    e=nxt
    for s in struct:
        if s>h and s<e: e=s; break
    # also stop at module-doc /-! starting lines
    m=re.match(r'^(private )?(noncomputable )?(protected )?(theorem|lemma|def|instance|abbrev|structure)\s+(\S+)',L[h])
    name=m.group(5) if m else '?'
    if name.startswith(':') or name.startswith('('): name='_inst%d'%(h+1)
    out.append(dict(p=p+1,h=h+1,e=e,name=name.replace('_root_.','')))
json.dump(dict(decls=out,struct=[s+1 for s in struct]),open('chunks.json','w'),indent=0)
print(len(out))
for d in out:
    if 418<=d['h']<=470 or 6097<=d['h']<=6140: print(d)
