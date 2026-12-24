import re, json, sys
SRC='/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Nov05/EFBridge.lean'
L=open(SRC).read().split('\n')
N=len(L)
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
declre=re.compile(r'^(@\[[^\]]*\]\s*)?(private )?(noncomputable )?(protected )?(theorem|lemma|def|instance|abbrev|structure)\b')
structre=re.compile(r'^(section|noncomputable section|end\b|namespace |open |variable )')
heads=[i for i in range(N) if not incom[i] and declre.match(L[i])]
def prefix_start(h):
    p=h
    while p>0:
        q=p-1; l=L[q]
        if re.match(r'^set_option .* in\s*$',l) or (l.startswith('@[') and not declre.match(l)):
            p=q; continue
        if l.rstrip().endswith('-/'):
            r=q
            while r>0 and incom[r]: r-=1
            if L[r].lstrip().startswith('/--'):
                p=r; continue
        break
    return p
struct=set(i for i in range(N) if not incom[i] and structre.match(L[i]))
decls=[]
for k,h in enumerate(heads):
    p=prefix_start(h)
    decls.append([p,h])
for k in range(len(decls)):
    p,h=decls[k]
    nxt=decls[k+1][0] if k+1<len(decls) else N
    e=nxt
    for s in range(h+1,nxt):
        if s in struct: e=s; break
        if not incom[s] and L[s].startswith('/-!'): e=s; break
    m=re.match(r'^(@\[[^\]]*\]\s*)?(private )?(noncomputable )?(protected )?(theorem|lemma|def|instance|abbrev|structure)\s+(\S+)',L[h])
    name=m.group(6) if m else '?'
    if name.startswith(':') or name.startswith('(') or name.startswith('['): name='_inst%d'%(h+1)
    decls[k]=dict(p=p,h=h,e=e,name=name.replace('_root_.',''))
# classification (transitive, ignoring comments)
def strip_comments(b):
    b=re.sub(r'/-.*?-/','',b,flags=re.S); return re.sub(r'--.*','',b)
base=re.compile(r'\b(xi|XiZeros|xiDivisor|riemannZeta|completedRiemannZeta|completedRiemannZeta₀)\b')
D=[d for d in decls if 417<=d['h']<=9701]
names=set(d['name'] for d in D)
body={d['name']:strip_comments('\n'.join(L[d['p']:d['e']])) for d in D}
dep={n:(set(re.findall(r"[A-Za-z_][A-Za-z_0-9₀-₉'ℝℂ]*",b))&names)-{n} for n,b in body.items()}
X=set(n for n,b in body.items() if base.search(b))
ch=True
while ch:
    ch=False
    for n in names:
        if n not in X and dep[n]&X: X.add(n); ch=True
json.dump(dict(decls=D,X=sorted(X)),open('decls.json','w'))
print(len(D),len(X))
