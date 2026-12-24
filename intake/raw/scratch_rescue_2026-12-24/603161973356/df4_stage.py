import subprocess, sys, os
def git(*a, inp=None, env=None):
    return subprocess.run(['git',*a], input=inp, capture_output=True, check=True, env=env).stdout
def rep1(s, a, b):
    assert s.count(a)==1, (s.count(a), a[:70]); return s.replace(a,b)
def e_state(s):
    s=rep1(s,"`Vendor.Whole.Dec23.DeuringBridge.{DeuringEnd, DeuringFrobenius}`, `RH.OggShtuka`, 46 theorems, standard axioms)",
             "`Vendor.Whole.Dec23.DeuringBridge.{DeuringEnd, DeuringFrobenius}`, `RH.OggShtuka`, 52 theorems, standard axioms)")
    s=rep1(s,"the relations of `(−1, −p)` (`schwarzschild_quaternion_of_flt`); the reading against Hartnoll is",
             "the relations of `(−1, −p)` (`schwarzschild_quaternion_of_flt`); on `y² = x³ + 1` at `p ≡ 2 mod 3`, `p ≥ 5` (Tom: \"Build the "
             "flux corner as (−3, −p)\") the third turn `ρ` and `π` have `ρ³ = 1`, `ρ² + ρ + 1 = 0`, `πρ = ρ²π`, `π² = −p`, so `I = 2ρ + 1` "
             "has `I² = −3`, `πI = −Iπ`, the relations of `(−3, −p)` (`flux_quaternion_of_flt`); the reading against Hartnoll is")
    s=rep1(s,"(`deuringFrobenius_of_flt`); the flux corner as `(−3, −p)`, the other CM epochs and Pizer's algebra at every prime are open. ",
             "(`deuringFrobenius_of_flt`), and the flux corner at `p ≡ 2 mod 3` is `(−3, −p)` (`flux_quaternion_of_flt`): the record's two "
             "algebra families are the endomorphism algebras of BKL's two special epochs; the other CM epochs and Pizer's algebra at every "
             "prime are open. ")
    return s
BROW=("UNFILED(joins BKL's flux corner (y^2 = x^3 + 1, j = 0) to the record's algebra (-3, -p) (Tom: \"Build the flux corner as (-3, -p)\"): "
 "the curve is elliptic away from 2, 3 and fixed by Frobenius (fluxE_isElliptic, fluxE_map_frobenius); the third turn rho : (x, y) -> (zeta x, y) "
 "is a change of variables (exists_flux_rho); a definite algebra has no zero divisors (eq_zero_or_eq_zero_of_mul); at p = 2 mod 3, p >= 5, "
 "supersingular over kappa, rho^3 = 1, rho^2 + rho + 1 = 0, pi rho = rho^2 pi, pi^2 = -p, I = 2 rho + 1 has I^2 = -3 and pi I = -I pi "
 "(flux_quaternion, flux_quaternion_of_flt). Open: supersingular over the closure)\t6\t0\tVendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean\n")
def e_backlog(s):
    if not s.endswith("\n"): s+="\n"
    return s+BROW
SHARED={'dag/STATE.md':e_state,'dag/backlog.tsv':e_backlog}
NEW=['Vendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean','intake/raw/plans_2026-12-23/deuring_bridge/NOTES.md',
     'intake/raw/plans_2026-12-23/deuring_bridge/Axioms.lean','intake/raw/plans_2026-12-23/deuring_bridge/axioms.out',
     'intake/raw/plans_2026-12-22/hartnoll_adelic/BKL_ARITHMETIC.md']
mode=sys.argv[1]
if mode=='work':
    for p,f in SHARED.items():
        w=open(p).read(); nw=f(w); open(p,'w').write(nw); print('work ok', p)
elif mode=='commit':
    msg=sys.argv[2]; idx=sys.argv[3]
    old=git('rev-parse','HEAD').decode().strip()
    env=dict(os.environ, GIT_INDEX_FILE=idx)
    if os.path.exists(idx): os.remove(idx)
    git('read-tree', old, env=env)
    blobs={}
    for p,f in SHARED.items():
        h=git('show', f'{old}:{p}').decode(); nh=f(h)
        b=git('hash-object','-w','--stdin', inp=nh.encode()).decode().strip(); blobs[p]=b
        git('update-index','--cacheinfo',f'100644,{b},{p}', env=env)
    for p in NEW:
        b=git('hash-object','-w',p).decode().strip(); blobs[p]=b
        git('update-index','--add','--cacheinfo',f'100644,{b},{p}', env=env)
    names=sorted(git('diff','--cached','--name-only',old, env=env).decode().split())
    assert names==sorted(list(SHARED)+NEW), names
    tree=git('write-tree', env=env).decode().strip()
    new=git('commit-tree',tree,'-p',old,'-F',msg).decode().strip()
    git('update-ref','refs/heads/main',new,old)
    print('committed',new,'on',old)
    for p in NEW:
        git('update-index','--add','--cacheinfo',f'100644,{blobs[p]},{p}')
    for p,f in SHARED.items():
        cur=git('ls-files','-s','--',p).decode().split()
        ci=git('cat-file','-p',cur[1]).decode()
        nb=blobs[p] if ci==git('show',f'{old}:{p}').decode() else git('hash-object','-w','--stdin',inp=f(ci).encode()).decode().strip()
        git('update-index','--cacheinfo',f'100644,{nb},{p}')
        print('index', p, 'clean' if nb==blobs[p] else 'their-staged')
