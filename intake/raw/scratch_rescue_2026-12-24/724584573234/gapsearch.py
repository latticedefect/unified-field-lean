import json,re,collections
pats={'mass gap / spectral gap':r'mass_?gap|massGap|spectral_?gap|spectralGap|gap_floor|gapFloor|touch_gap|KernelGap|LatticeGap|GapSurvival|uniform_gap|gap_pos|decayRate|decay_rate|correlation|area_law|string_?tension|confin',
'rotation / elliptic / twist / Satake angle':r'rotation|Rotation|elliptic|Elliptic|twist|satake|Satake|real_angle|realAngle|cusp_real|heckeAngle|boost|Boost|finite order|orderOf',
'triangle / Fuchsian / hyperbolic Laplacian':r'triangle|Fuchsian|laplac|Laplac|lambda_?one|selberg|Selberg|eigenvalue_quarter|quarter',}
rows=[json.loads(l) for l in open('dag/graph.jsonl',encoding='utf-8') if l.strip()]
for k,p in pats.items():
    rx=re.compile(p); ns=collections.Counter()
    for r in rows:
        n=r.get('name','')
        if rx.search(n):
            key='.'.join(n.split('.')[:2]) if n.startswith(('RH','Yang','YM','OAI')) else n.split('.')[0]; ns[key]+=1
    print(f'-- {k}: {sum(ns.values())}'); print('   ',', '.join(f'{a}({c})' for a,c in ns.most_common(45)))
both=collections.Counter()
for r in rows:
    n=r.get('name','')
    if re.search(pats['mass gap / spectral gap'],n) and re.search(pats['rotation / elliptic / twist / Satake angle'],n): both[n]+=1
print('-- names with both a gap and a rotation:',list(both)[:30])
