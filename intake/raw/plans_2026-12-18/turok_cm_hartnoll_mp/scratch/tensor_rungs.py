# Quick test: the tensor shapes at rank 8k. An eigenform's parameter is a sum of blocks pi (x) [d]
# (atom tensor photon ladder) whose weights fill {+-(4k-1),...,+-1, 0, 0} exactly.
# Atoms used: the trivial 1 (orthogonal, d odd) and the level-1 cusp forms Delta_w of weight w+1
# (symplectic, d even, weights +-w/2). [2m+1] (+) [1] carries the two zeros; the positive weights
# m+1..4k-1 are cut into runs of even length d centred at w/2.
from functools import lru_cache
def dimS(k):  # dim S_k(SL2(Z)), k even >= 4
    if k%2: return 0
    if k==2: return 0
    q,r=divmod(k,12)
    return q-1 if r==2 else q
forms={w:dimS(w+1) for w in range(1,64,2) if dimS(w+1)>0}
def count(top):
    # runs covering {lo..top} by consecutive blocks [a..b], b-a+1 even, centre (a+b)/2 = w/2 -> w = a+b
    @lru_cache(None)
    def f(lo):
        if lo>top: return 1, ((),)
        tot=0; shapes=[]
        for b in range(lo+1,top+1,2):   # even length
            w=lo+b
            if w in forms:
                c,sh=f(b+1)
                tot+=forms[w]*c
                shapes+= [((w,b-lo+1),)+s for s in sh]
        return tot, tuple(shapes)
    res=[]; total=0
    for m in range(0,top+1):
        c,sh=f(m+1)
        total+=c
        res+=[(2*m+1,s) for s in sh]
    return total,res
for k in [1,2,3,4]:
    top=4*k-1
    total,res=count(top)
    print(f'rank {8*k}: {total} tensor shapes from 1 and Delta_w')
    if k<=3:
        for d,s in res: print('   ',f'[{d}]+[1]', ' + '.join(f'Delta{w}[{L}]' for w,L in s))
