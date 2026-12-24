import subprocess, sys, os
def git(*a, inp=None, env=None):
    return subprocess.run(['git',*a], input=inp, capture_output=True, check=True, env=env).stdout
def rep1(s, a, b):
    assert s.count(a)==1, (s.count(a), a[:70]); return s.replace(a,b)
def e_state(s):
    s=rep1(s,"`Vendor.Whole.Dec23.DeuringBridge.{DeuringEnd, DeuringFrobenius}`, `RH.OggShtuka`, 38 theorems, standard axioms)",
             "`Vendor.Whole.Dec23.DeuringBridge.{DeuringEnd, DeuringFrobenius}`, `RH.OggShtuka`, 46 theorems, standard axioms)")
    s=rep1(s,"squares to `−2` (`sqrtNeg_two`). Open in item 9:",
             "squares to `−2` (`sqrtNeg_two`). **Frobenius as a quarter turn and the Schwarzschild epoch** (Tom: \"speculate and extend "
             "hartnolds ideas\"): `μ ∘ Frob` squares to `−p` for every rational `μ : X^{(p)} ≅ X` at `p ≥ 5` (`frob_iso_sq`), and on "
             "`y² = x³ − x` at `p ≡ 3 mod 4`, `p ≥ 7`, supersingular over `κ`, the quarter turn `ι` and Frobenius `π` satisfy `ι² = −1`, "
             "`π² = −p`, `πι = −ιπ`, the relations of `(−1, −p)` (`schwarzschild_quaternion_of_flt`); the reading against Hartnoll is "
             "`hartnoll_adelic/BKL_ARITHMETIC.md` §5. Open in item 9:")
    s=rep1(s,"The other four CM epochs need Deuring's criterion (`dag/plans/2026-12-23_priorities.md` item 7). ",
             "The other four CM epochs need Deuring's criterion (`dag/plans/2026-12-23_priorities.md` item 7). "
             "**After Deuring** (`BKL_ARITHMETIC.md` §5): the Schwarzschild epoch at an inert prime is the quaternion algebra `(−1, −p)` "
             "(`RH.OggShtuka.schwarzschild_quaternion_of_flt`, hypothesis supersingular over the closure), Frobenius is a quarter turn on "
             "every supersingular curve (`frob_iso_sq`), and time reversal at the prime fixes exactly the states with `√−p` "
             "(`deuringFrobenius_of_flt`); the flux corner as `(−3, −p)`, the other CM epochs and Pizer's algebra at every prime are open. ")
    return s
BROW=("UNFILED(joins RH.OggShtuka.frob_iso_char (the forward trace argument for any rational mu : X^(p) = X) to BKL's Schwarzschild epoch and "
 "the record's algebra (-1, -p) (Tom: \"speculate and extend hartnolds ideas\"): mu o Frob squares to -p at p >= 5 (frob_iso_sq); y^2 = x^3 - x "
 "is elliptic in odd characteristic and fixed by Frobenius (schCurve_isElliptic, schCurve_map_frobenius); the quarter turn iota : (x, y) -> "
 "(-x, iy) is a change of variables (exists_sch_iota); at p = 3 mod 4, p >= 7, supersingular over kappa, iota^2 = -1, pi^2 = -p, pi iota = "
 "-iota pi (schwarzschild_quaternion, schwarzschild_quaternion_of_flt). Open: supersingular over the closure, the flux corner (-3, -p))"
 "\t8\t0\tVendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean\n")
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
