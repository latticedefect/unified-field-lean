import re,sys,json
L=open('/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Nov05/EFBridge.lean').read().split('\n')
decl=re.compile(r'^(private )?(noncomputable )?(theorem|lemma|def|instance|abbrev)\b')
starts=[i for i,l in enumerate(L) if decl.match(l)]
starts=[s for s in starts if 418<=s+1<=9702]
D=[]
for k,s in enumerate(starts):
    e=starts[k+1] if k+1<len(starts) else 9702
    hdr=L[s]
    m=re.match(r'^(private )?(noncomputable )?(theorem|lemma|def|instance|abbrev)\s+(\S+)',hdr)
    name=m.group(4) if m and not m.group(4).startswith(':') else '_inst%d'%(s+1)
    name=name.replace('_root_.','')
    b='\n'.join(L[s:e]); b=re.sub(r'/-.*?-/','',b,flags=re.S); b=re.sub(r'--.*','',b)
    D.append((s+1,e,name,b))
names={d[2].split('.')[-1] for d in D}
base=re.compile(r'\b(xi|XiZeros|xiDivisor|riemannZeta|completedRiemannZeta|completedRiemannZeta₀)\b')
dep={}
for (s,e,n,b) in D:
    ids=set(re.findall(r'[A-Za-z_][A-Za-z_0-9₀-₉\'ℝ]*',b))
    dep[n]=(ids & names)-{n.split('.')[-1]}
X=set(n for (s,e,n,b) in D if base.search(b))
changed=True
while changed:
    changed=False
    for (s,e,n,b) in D:
        if n in X: continue
        if any(d in X for d in dep[n]):
            X.add(n); changed=True
for (s,e,n,b) in D:
    print(s, 'X' if n in X else '.', n)
