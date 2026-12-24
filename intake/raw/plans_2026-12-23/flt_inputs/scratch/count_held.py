import os,re,json,collections
sc='intake/raw/plans_2026-11-19/flt_ramanujan/scratch/'
need={'thm':set(),'def':set()}
for l in open(sc+'crawl.log',errors='ignore'):
    m=re.match(r'^got (thm|def) (\S+)',l)
    if m: need[m[1]].add(m[2])
for l in open(sc+'crawl3.log',errors='ignore'):
    m=re.match(r'^got ([A-Z]\S+) Proved',l)
    if m: need['thm'].add(m[1])
norm=lambda s:re.sub(r'\W','_',s)
files=collections.defaultdict(list); 
for root,ds,fs in os.walk('.'):
    if '/.git' in root or '/.lake' in root or 'work_unit' in root: ds[:]=[]; continue
    for f in fs:
        m=re.match(r'^(S|Sol|Def)_(.+)\.lean$',f)
        if m: files[('def' if m[1]=='Def' else 'thm',norm(m[2]))].append(os.path.join(root,f)[2:])
out={}
for k in ('thm','def'):
    held={};mis=[]
    for n in need[k]:
        ps=[p for p in files.get((k,norm(n)),[]) if not re.search(r'\bsorry\b',open(p,errors='ignore').read())]
        ps.sort(key=lambda p:(not p.startswith('Vendor/'),not p.startswith('Solutions/'),p))
        if ps: held[n]=ps[0]
        else: mis.append(n)
    out[k]=(held,sorted(mis))
    print(k,'needed',len(need[k]),'held',len(held),f'({100*len(held)//max(1,len(need[k]))}%)','missing',len(mis))
    print('   held in',collections.Counter(re.match(r'(Vendor/FLT|Vendor/P2M|Vendor/\w+|Solutions|Definitions|intake/raw/[^/]+|[^/]+)',p)[1] for p in held.values()).most_common(6))
    print('   missing by family',collections.Counter(re.split(r'[._]',n)[0] for n in mis).most_common(14))
json.dump({k:{'held':v[0],'missing':v[1]} for k,v in out.items()},open('intake/raw/plans_2026-12-23/flt_inputs/scratch/held_and_missing.json','w'),indent=0)
