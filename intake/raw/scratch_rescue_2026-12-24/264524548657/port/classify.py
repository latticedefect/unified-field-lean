import re,sys
L=open('/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Nov05/EFBridge.lean').read().split('\n')
decl=re.compile(r'^(private )?(noncomputable )?(theorem|lemma|def|instance|abbrev)\b')
starts=[i for i,l in enumerate(L) if decl.match(l)]
toks=re.compile(r'\b(xi|XiZeros|xiDivisor|xiFactor|xiProduct|xiQuotient|logDerivDiff|riemannZeta|completedRiemannZeta|completedRiemannZeta₀|xi_\w+|primeComb|poleMoment|driver)\b')
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for k,s in enumerate(starts):
    if not (lo<=s+1<=hi): continue
    e=starts[k+1] if k+1<len(starts) else len(L)
    body='\n'.join(L[s:e])
    name=re.sub(r'^(private )?(noncomputable )?(theorem|lemma|def|instance|abbrev)\s+','',L[s]).split()[0] if L[s].split()[-1]!='' else ''
    t=sorted(set(m.group(1) for m in toks.finditer(body)))
    print(s+1, name[:60], t)
