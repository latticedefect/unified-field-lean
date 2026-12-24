import json,re
P=re.compile(r'ricci|flow(?!er)|heatkernel|heat_|semigroup|curvature|ollivier|perelman|entropy|relent|kldiv|klfun|gibbs|equilib|variational|argmin|isminon|minimi|dirichletform|dissipation|banachwiden|photonflow|contract',re.I)
for f in ['dag/graph.jsonl','dag/intake_graph.jsonl','dag/routes.jsonl']:
    rows=[json.loads(l) for l in open(f) if l.strip()]
    print('=====',f,len(rows),'keys',list(rows[0].keys())[:20])
    seen={}
    for r in rows:
        n=str(r.get('name') or r.get('id') or r.get('door') or '')
        if P.search(n):
            k='.'.join(n.split('.')[:-1]); seen.setdefault(k,[]).append((n.split('.')[-1], r.get('module') or r.get('file') or r.get('source') or ''))
    for k in sorted(seen):
        print(f'{k} [{len(seen[k])}] {seen[k][0][1]}: '+', '.join(a for a,_ in seen[k][:9]))
