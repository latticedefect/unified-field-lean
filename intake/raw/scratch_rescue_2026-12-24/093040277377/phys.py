import json, re, collections
PHYS = re.compile(r'Kerr|Ergo|Horizon|Hawking|Schwarzschild|YangMills|(^|\.)YM|Wilson|Hartnoll|Turok|ChargedGas|ChemicalPotential|Entropy|Thermo|Temperature|BerryPhase|BerryKeating|LeeYang|Photon|Gauge|BKL|Mixmaster|Bounce|Epoch|MyersPerry|Rotor|TransferOperator|OneBox|LightCone|Spin|Colour|Casimir|Throat|Hole|DeSitter|Friedmann|Ricci|Billiard|Heat|Born|Universe|Vacuum|Scattering|Superradiance|Quark|Lepton|Higgs|Weinberg|HilbertPolya|Primon|Mayer|Gas|Glue|Shtuka|Coin|Flux|Queens|Fabric|Wave|Lattice(Gauge|YM)|Seth|Planck|Mass')
rows = [json.loads(l) for l in open('dag/routes.jsonl')]
g = {json.loads(l)['name']: json.loads(l) for l in open('dag/graph.jsonl')}
def ns(n): return n.rsplit('.',1)[0] if '.' in n else ''
phys = [r for r in rows if PHYS.search(ns(r['name']))]
print('statements with a physics-named namespace:', len(phys), 'of', len(rows))
print('  with no hypotheses:', sum(1 for r in phys if not r['hyps']), '  with hypotheses:', sum(1 for r in phys if r['hyps']))
top = collections.Counter('.'.join(ns(r['name']).split('.')[:2]) for r in phys)
print('--- largest physics-named namespaces ---')
for k,v in top.most_common(70): print(f'{v:5d} {k}')
defs = collections.Counter()
for r in phys:
    for d in g.get(r['name'],{}).get('defs',[]):
        if PHYS.search(d): defs[d]+=1
print('--- physics-named definitions most used by them (', len(defs), 'distinct ) ---')
for k,v in defs.most_common(90): print(f'{v:5d} {k}')
json.dump([r['name'] for r in phys], open('/private/tmp/claude-501/s/093040277377/scratchpad/phys_names.json','w'))
