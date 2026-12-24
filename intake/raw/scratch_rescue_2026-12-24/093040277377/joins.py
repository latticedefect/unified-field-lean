import json, re, collections
g = {}
for l in open('dag/graph.jsonl'):
    d = json.loads(l); g[d['name']] = d
R = {json.loads(l)['name']: json.loads(l) for l in open('dag/routes.jsonl')}
MEAS = re.compile(r'sunHaar|latticeHaar|torusHaar|torusZ|wilsonAction|TransferOperator\.transfer|sliceHaar|squareLattice|QueensKerr\.kerr\b|BilliardBound\.(table|Walls|coeffLine|HeckeWave)|isingZ|Scattering\.hypLap')
ARITH = re.compile(r'riemannZeta|LSeries|LFunction|DirichletCharacter|Hecke|Brandt|ZMod|Nat\.Prime|\.Prime\b|ModularForm|EllipticCurve|WeierstrassCurve|completedRiemannZeta|RiemannHypothesis')
# transitive closure of defs+deps for "uses a physics measure-defined object"
memo = {}
def uses(n, depth=0):
    if n in memo: return memo[n]
    memo[n] = False
    d = g.get(n)
    if not d: 
        memo[n] = bool(MEAS.search(n)); return memo[n]
    r = bool(MEAS.search(n)) or any(MEAS.search(x) for x in d['defs'])
    if not r and depth < 60:
        r = any(uses(x, depth+1) for x in d['deps'])
    memo[n] = r; return r
import sys; sys.setrecursionlimit(100000)
phys = [n for n in g if uses(n)]
both = [n for n in phys if ARITH.search(R[n]['concl']) or any(ARITH.search(h) for h in R[n]['hyps'])]
print('statements whose definitions or proofs reach a physics object defined by a measure, metric, wave or spin sum:', len(phys))
print('  of those, with an arithmetic object in the statement:', len(both))
c = collections.Counter('.'.join(n.split('.')[:2]) for n in both)
for k,v in c.most_common(25): print(f'   {v:4d} {k}')
print('  of those, with no binders at all:', sum(1 for n in both if not R[n]['hyps']))
for root in ('RH.riemann_hypothesis','RH.generalized_riemann_hypothesis','New.grh'):
    print(root, 'direct users in graph:', sum(1 for d in g.values() if root in d['deps']))
