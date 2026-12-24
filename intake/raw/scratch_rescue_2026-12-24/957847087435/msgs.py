import json,re,glob,os,sys
P=re.compile(r'chemical|\bcharges?\b|heat flow|ricci|heat\b|potentials?\b|fugacity|occupation|thermo',re.I)
me='9837fbb8-eb50-4826-bbb8-06066755bfc8'; seen=set(); out=[]
for f in glob.glob('*/*.jsonl'):
    if me in f or os.path.getmtime(f)<1795132800: continue   # since 2026-11-20
    for l in open(f,errors='ignore'):
        if '"user"' not in l[:400] and '"type":"user"' not in l: continue
        try: d=json.loads(l)
        except Exception: continue
        if d.get('type')!='user' or d.get('isMeta') or d.get('isSidechain'): continue
        c=d.get('message',{}).get('content'); t=c if isinstance(c,str) else ' '.join(x.get('text','') for x in c if isinstance(x,dict) and x.get('type')=='text') if isinstance(c,list) else ''
        t=re.sub(r'<system-reminder>.*?</system-reminder>','',t,flags=re.S).strip()
        if not t or len(t)>1500 or t.startswith('<') or not P.search(t): continue
        ts=d.get('timestamp','')[:16]
        if ts<'2026-11-20' or t in seen: continue
        seen.add(t); out.append((ts,f.split('/')[0][-22:],f.split('/')[1][:8],re.sub(r'\s+',' ',t)[:330]))
for o in sorted(out): print(*o,sep=' | ')
print(len(out))
