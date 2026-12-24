import json,re,glob
f=glob.glob('./*rh-lean/a5477d0c*.jsonl')[0]
rows=[]
for l in open(f,errors='ignore'):
    try: d=json.loads(l)
    except Exception: continue
    if d.get('type') not in('user','assistant') or d.get('isSidechain') or d.get('isMeta'): continue
    c=d.get('message',{}).get('content'); t=c if isinstance(c,str) else ' '.join(x.get('text','') for x in c if isinstance(x,dict) and x.get('type')=='text') if isinstance(c,list) else ''
    t=re.sub(r'<system-reminder>.*?</system-reminder>','',t,flags=re.S).strip()
    if t and not t.startswith('<'): rows.append((d.get('timestamp','')[:16],d['type'][0].upper(),re.sub(r'\s+',' ',t)))
print(f,len(rows),rows[0][0],rows[-1][0])
print('--- every message of Toms'); 
for r in rows:
    if r[1]=='U' and len(r[2])<700: print(r[0],r[2][:230])
i=[k for k,r in enumerate(rows) if 'charge solutions' in r[2] and r[1]=='U']
for k in i:
    print('\n=== CONTEXT')
    for r in rows[max(0,k-7):k+7]: print(r[0],r[1],r[2][:2600]); print()
