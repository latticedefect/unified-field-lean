import subprocess, sys, os
def git(*a, inp=None, env=None):
    return subprocess.run(['git',*a], input=inp, capture_output=True, check=True, env=env).stdout
def rep1(s, a, b):
    assert s.count(a)==1, (s.count(a), a[:70]); return s.replace(a,b)
def e_state(s):
    s=rep1(s,"`Vendor.Whole.Dec23.DeuringBridge.{DeuringEnd, DeuringFrobenius}`, `RH.OggShtuka`, 33 theorems, standard axioms)",
             "`Vendor.Whole.Dec23.DeuringBridge.{DeuringEnd, DeuringFrobenius}`, `RH.OggShtuka`, 38 theorems, standard axioms)")
    s=rep1(s,"and the matching's classes give one place. Open in item 9: `DeuringFrobenius` at `p = 2` (forward), at primes `p ≡ 1 mod 12` without an algebra in the record, and over fields not algebraic over `𝔽_p`;",
             "and the matching's classes give one place. At `2` (`deuringFrobenius_two`, Tom: \"Build p = 2\"): the Hurwitz order has one class "
             "(`RH.CdBalance.classNumberOne_two`), so every supersingular curve is a change of variables of `DeuringEvery`'s curve with endomorphism ring "
             "the Hurwitz order, and `i + j`, carried back along it, squares to `−2` (`sqrtNeg_two`). Open in item 9: `DeuringFrobenius` at primes "
             "`p ≡ 1 mod 12` without an algebra in the record, and over fields not algebraic over `𝔽_p`;")
    s=rep1(s,"`DeuringFrobenius` holds over fields algebraic over `𝔽_p` at every odd prime with a definite algebra ramified exactly at it, and its converse at every such prime (`RH.OggShtuka.deuringFrobenius_of_flt`, `j_frob_of_sqrtNeg`). Open: `Ogg`, `OggCurves`, `DeuringFrobenius` at `p = 2` and where the record has no such algebra,",
             "`DeuringFrobenius` holds over fields algebraic over `𝔽_p` at `2` and at every odd prime with a definite algebra ramified exactly at it (`RH.OggShtuka.deuringFrobenius_of_flt`, `deuringFrobenius_two`). Open: `Ogg`, `OggCurves`, `DeuringFrobenius` where the record has no such algebra,")
    return s
BROW=("UNFILED(joins RH.CdBalance.classNumberOne_two, isMaximalOrder_hurwitzOrder and RH.CdData.isDefiniteRamifiedExactlyAt_two to "
 "RH.OggShtuka.DeuringFrobenius at 2 (Tom: \"Build p = 2\"): conjugation along a rational isomorphism keeps the endomorphism ring "
 "(conjEnd, conj_mem_rationalEndSubring); i + j is Hurwitz with (i + j)^2 = -2 (iAddJ_mem_sq); one class gives one supersingular place, "
 "so every supersingular curve over a field algebraic over F_2 has End containing sqrt(-2) (sqrtNeg_two), and the criterion at 2 "
 "(deuringFrobenius_two))\t5\t0\tVendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean\n")
def e_backlog(s):
    if not s.endswith("\n"): s+="\n"
    return s+BROW
def e_prio(s):
    return rep1(s, """(`RH.OggShtuka.deuringFrobenius_of_flt`). Still open here: `DeuringFrobenius` at `p = 2` and at primes `p ≡ 1 mod 12`
     without an algebra in the record,""", """(`RH.OggShtuka.deuringFrobenius_of_flt`), and at `2` by the Hurwitz order's one class
     (`RH.OggShtuka.deuringFrobenius_two`). Still open here: `DeuringFrobenius` at primes `p ≡ 1 mod 12` without an
     algebra in the record,""")
SHARED={'dag/STATE.md':e_state,'dag/backlog.tsv':e_backlog,'dag/plans/2026-12-23_priorities.md':e_prio}
NEW=['Vendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean','intake/raw/plans_2026-12-23/deuring_bridge/NOTES.md',
     'intake/raw/plans_2026-12-23/deuring_bridge/Axioms.lean','intake/raw/plans_2026-12-23/deuring_bridge/axioms.out']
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
