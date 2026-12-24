import re,sys
P=re.compile(r'thermodynam|temperature|entropy|free energy|partition function|chemical potential|pressure|Gibbs|Boltzmann|KMS|Hawking|Bekenstein|Unruh|Perelman|arrow of time',re.I)
for f in sys.argv[1:]:
    L=open(f,encoding='utf-8').read().split('\n')
    heads=[]
    infence=False
    for i,l in enumerate(L,1):
        if l.startswith('```'): infence=not infence
        m=re.match(r'^(#+)\s',l)
        if m and not infence: heads.append((i,len(m.group(1)),l[:90]))
    def extent(idx):
        i,lv,t=heads[idx]
        for j in range(idx+1,len(heads)):
            if heads[j][1]<=lv: return heads[j][0]-1
        return len(L)
    secs={}
    for n,l in enumerate(L,1):
        if P.search(l):
            idx=max([k for k,h in enumerate(heads) if h[0]<=n],default=None)
            if idx is None: key=(0,0,'(preamble)'); e=heads[0][0]-1 if heads else len(L)
            else: key=heads[idx]; e=extent(idx)
            secs.setdefault((key,e),[]).append(n)
    print('==',f)
    tot=0
    for (h,e),hits in sorted(secs.items()):
        print(f"{h[0]}-{e} (L{h[1]}, {e-h[0]+1} lines) {h[2]} | hits {len(hits)}: {hits[:12]}")
        tot+=e-h[0]+1
    print('total lines',tot)
