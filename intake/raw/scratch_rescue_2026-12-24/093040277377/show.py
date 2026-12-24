import json, re, sys, os, collections, subprocess
g = [json.loads(l) for l in open('dag/graph.jsonl')]
mods = collections.defaultdict(set)
for r in g:
    n = r['name']; ns = n.rsplit('.',1)[0] if '.' in n else ''
    mods[ns].add(r['module'])
def path(m): return m.replace('.','/')+'.lean'
N = int(sys.argv[1]); names = sys.argv[2:]
for full in names:
    ns, short = full.rsplit('.',1)
    cands = set()
    k = ns
    while k and not cands:
        for key in mods:
            if key == k or key.startswith(k+'.'): cands |= mods[key]
        k = k.rsplit('.',1)[0] if '.' in k else ''
    pat = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:def|structure|abbrev|theorem|lemma|class|inductive|instance)\s+(?:[\w.]*\.)?'+re.escape(short)+r'\b')
    found = False
    for m in sorted(cands):
        p = path(m)
        if not os.path.exists(p): continue
        L = open(p, encoding='utf-8', errors='replace').read().split('\n')
        for i,l in enumerate(L):
            if pat.match(l):
                # include docstring above
                j = i
                while j>0 and not L[j-1].strip().startswith('/--') and i-j < 14 and L[j-1].strip() and not re.match(r'^\s*(theorem|lemma|def|end|namespace)', L[j-1]): j -= 1
                if j>0 and L[j-1].strip().startswith('/--'): j -= 1
                print(f'=== {full}   {p}:{i+1}')
                print('\n'.join(x[:230] for x in L[j:i+N]))
                found = True; break
        if found: break
    if not found: print(f'=== {full}: declaration not found in', len(cands), 'candidate modules')
