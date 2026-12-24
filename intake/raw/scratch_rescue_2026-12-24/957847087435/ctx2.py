import json,re,glob,os
H=os.path.expanduser('~/.claude/projects/')
for pat,keys in [('*ym-gap/5b115883*.jsonl',['clip off the photon']),('*turff-ai/34764ebc*.jsonl',['eschler sloan','compression ricci flow'])]:
    for f in glob.glob(H+pat):
        rows=[]
        for l in open(f,errors='ignore'):
            try: d=json.loads(l)
            except Exception: continue
            if d.get('type') not in('user','assistant') or d.get('isMeta'): continue
            c=d.get('message',{}).get('content'); t=c if isinstance(c,str) else ' '.join(x.get('text','') for x in c if isinstance(x,dict) and x.get('type')=='text') if isinstance(c,list) else ''
            t=re.sub(r'<system-reminder>.*?</system-reminder>','',t,flags=re.S).strip()
            if t and not t.startswith('<'): rows.append((d.get('timestamp','')[:16],d['type'][0].upper(),re.sub(r'\s+',' ',t)))
        print('#####',os.path.basename(f),len(rows),rows[0][0],rows[-1][0])
        print('--- Toms messages'); [print(r[0],r[2][:200]) for r in rows if r[1]=='U' and len(r[2])<500]
        done=set()
        for key in keys:
            for k,r in enumerate(rows):
                if key in r[2] and r[1]=='U' and k not in done:
                    print('\n=== CONTEXT',key)
                    for j in range(max(0,k-1),min(len(rows),k+4)): done.add(j); print(rows[j][0],rows[j][1],rows[j][2][:1900]); print()
        n=[r for r in rows if r[1]=='A' and re.search('chemical potential',r[2],re.I)]
        print('--- chemical potential in answers:',len(n)); [print(r[0],r[2][max(0,r[2].lower().find('chemical potential')-350):][:800]) for r in n[:4]]
