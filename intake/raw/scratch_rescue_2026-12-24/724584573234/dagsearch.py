import json,re,collections
pats={'icosian/icosahedral/600-cell/2I/A5':r'icos|ikos|sixhundred|600|binaryIco|dodeca|\bA5\b|alternatingGroup \(Fin 5\)|quintic|pentagon',
'golden field quaternion / Q(sqrt5)':r'QuaternionAlgebra|ℍ\[|quaternion|nrd|Brandt.*(sqrt5|golden|K5)|golden.*(quat|order|hecke|shtuka)|K5|sqrtd|Hilbert modular',
'triangle groups':r'triangle|TriType|hecke ?group|Klein|Bring|Bolza|Takeuchi|\(2, ?[345], ?[0-9]+\)|FoldOrbits|elliptic element',
'Cerednik-Drinfeld / swap of places':r'cd(Balance|Data|Global|Gamma|Shtuka|SSGenus|ClassOne|Covolume)|erednik|Drinfeld|exchange|swap.*(place|prime)|Bruhat|\btree\b|Mumford|p-adic uniform',
'Belyi / dessin / trinomial / branch':r'belyi|dessin|trinomial|branch|ramif.*(three|0, 1)|critical value|discriminant.*(256|3125|46656)|6 \^ 6|5 \^ 5',
'Klein invariants / j':r'1728|invariant.*(icos|degree 12)|jInvariant|klein'}
for fn in ('dag/graph.jsonl','dag/intake_graph.jsonl'):
    rows=[json.loads(l) for l in open(fn,encoding='utf-8') if l.strip()]
    print('=====',fn,len(rows),'rows; keys',list(rows[0])[:12])
    for k,p in pats.items():
        rx=re.compile(p,re.I); ns=collections.Counter(); ex={}
        for r in rows:
            s=r.get('name','')+' '+str(r.get('statement') or r.get('type') or '')+' '+str(r.get('doc') or '')+' '+str(r.get('source') or r.get('module') or '')
            if rx.search(s):
                n=r.get('name',''); key='.'.join(n.split('.')[:2]) if n.startswith('RH') or n.startswith('Yang') else n.split('.')[0]; ns[key]+=1; ex.setdefault(key,n)
        print(f'-- {k}: {sum(ns.values())}'); print('   ',', '.join(f'{a}({c})' for a,c in ns.most_common(34)))
