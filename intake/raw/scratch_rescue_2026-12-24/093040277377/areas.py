import ast, json, re, sys, collections
src = open('scripts/viewer.py').read()
tree = ast.parse(src)
env = {}
for node in tree.body:
    if isinstance(node, ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0], ast.Name):
        n = node.targets[0].id
        if n in ('AREAS','AREA_OF_PREFIX','AREA_OF_EXACT','OTHER'):
            env[n] = ast.literal_eval(node.value)
AREAS, P, E = env['AREAS'], env['AREA_OF_PREFIX'], env.get('AREA_OF_EXACT', {})
def area_of(ns):
    if ns in E: return AREAS[E[ns]]
    p = ns.split('.')
    for k in range(len(p),0,-1):
        a = P.get('.'.join(p[:k]))
        if a is not None: return AREAS[a]
    return 'Other'
PHYS = re.compile(r'Kerr|Ergo|Horizon|Hawking|Schwarzschild|YangMills|\bYM|YMGap|YMCentre|YMPositivity|YMReview|Wilson|Hartnoll|Gas\b|ChargedGas|Chemical|Entropy|Thermo|Temperature|Hamilton|Berry|LeeYang|Photon|Gauge|BKL|Mixmaster|Bounce|Epoch|Turok|MyersPerry|Rotor|Transfer(Operator|Matrix)|OneBox|Planck|Boltzmann|Lorentz|LightCone|Spin|Quark|Lepton|Colour|Color|Higgs|Weinberg|Electroweak|Mass(Gap)?\b|Casimir|Throat|BlackHole|Hole\b|Wightman|Osterwalder|Reflection|Quantum|Qubit|Fermion|Boson|Particle|Cosmo|Universe|deSitter|Einstein|Ricci|Riemann(Tensor|Curv)|Geodesic|Billiard|Coin|Heat|Wave\b|Born|Hilbert(Polya)?|Scatter', re.I)
rows = [json.loads(l) for l in open('dag/routes.jsonl')]
cnt = collections.Counter(); phys_by_area = collections.Counter(); physns = collections.Counter()
for r in rows:
    ns = r['name'].rsplit('.',1)[0] if '.' in r['name'] else '[anonymous]'
    a = area_of(ns); cnt[a]+=1
    if PHYS.search(r['name']) or PHYS.search(r['module']):
        phys_by_area[a]+=1
        physns['.'.join(r['module'].split('.')[:4])]+=1
tot=len(rows)
print('statements:', tot, ' areas in the table:', len(AREAS), ' prefixes mapped:', len(P))
for a in AREAS+['Other']:
    print(f'{cnt[a]:6d}  {phys_by_area[a]:5d} physics-named   {a}')
print('physics-named total:', sum(phys_by_area.values()))
print('open:', sum(r['open'] for r in rows), ' door:', sum(r['door'] for r in rows), ' equiv:', sum(r['equiv'] for r in rows), ' live:', sum(r['live'] for r in rows), ' with hyps:', sum(1 for r in rows if r['hyps']))
print('--- prefixes in the area table that look like physics, and the area they get ---')
for k,v in sorted(P.items()):
    if PHYS.search(k): print(f'  {k:45s} -> {AREAS[v]}')
