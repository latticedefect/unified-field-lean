import subprocess, sys, os
def git(*a, inp=None, env=None):
    return subprocess.run(['git',*a], input=inp, capture_output=True, check=True, env=env).stdout
def rep1(s, a, b):
    assert s.count(a)==1, (s.count(a), a[:70]); return s.replace(a,b)
def e_state(s):
    s=rep1(s,"(Lean in the tree: `Vendor.Whole.Dec23.DeuringBridge.DeuringEnd`, `RH.OggShtuka`, 9 theorems, standard axioms)",
      "(Lean in the tree: `Vendor.Whole.Dec23.DeuringBridge.{DeuringEnd, DeuringFrobenius}`, `RH.OggShtuka`, 33 theorems, standard axioms)")
    s=rep1(s,"Open in item 9: `DeuringFrobenius`, Deuring's reduction criterion for CM curves (the CM epochs), Eichler–Shimura and Jacquet–Langlands at level `N`. Notes: `NOTES.md` |",
      "**Deuring's Frobenius criterion** (`DeuringFrobenius`, Tom: \"Build it\"): over `κ` algebraic over `𝔽_p`, a supersingular `X` has "
      "`j^p = j` iff `End(X)` contains `√−p`, at every odd `p` with a definite algebra ramified exactly at `p` (`deuringFrobenius_of_flt`; so at every "
      "`p ≡ 3 mod 4` and every odd `p ≡ 2 mod 3`, `deuringFrobenius_three_mod_four`, `deuringFrobenius_two_mod_three`), the converse at every such `p` "
      "(`j_frob_of_sqrtNeg`), from the Fermat tree's `[p] = ε ∘ Frob²`, the kernel ideal of Frobenius `{p ∣ nrd}` and its no-`p`-torsion trace lemma: "
      "forward, `μ ∘ Frob` with `μ : X^{(p)} ≅ X` has norm `p` and trace `0` (`t² < 4p`, `p ∣ t`), at `p = 3` `(2φ − t)² = −3`; converse, `φ² = −p` "
      "makes `φ = β ∘ Frob` with `β` invertible (`τ = Frob ∘ β` factors through Frobenius on `X^{(p)}`), and the matching's classes give one place. "
      "Open in item 9: `DeuringFrobenius` at `p = 2` (forward), at primes `p ≡ 1 mod 12` without an algebra in the record, and over fields not "
      "algebraic over `𝔽_p`; Deuring's reduction criterion for CM curves (the CM epochs), Eichler–Shimura and Jacquet–Langlands at level `N`. "
      "Notes: `NOTES.md` |")
    s=rep1(s,"Open: `Ogg`, `OggCurves`, `DeuringFrobenius`, places to curves at level 1",
      "`DeuringFrobenius` holds over fields algebraic over `𝔽_p` at every odd prime with a definite algebra ramified exactly at it, and its "
      "converse at every such prime (`RH.OggShtuka.deuringFrobenius_of_flt`, `j_frob_of_sqrtNeg`). "
      "Open: `Ogg`, `OggCurves`, `DeuringFrobenius` at `p = 2` and where the record has no such algebra, places to curves at level 1")
    return s
BROW=("UNFILED(joins the Fermat tree's Frobenius theorems (exists_ratPointHom_frobenius_comp_ratPointHom_frobenius_eq_comp_nsmul_of_forall_nsmul_eq_zero, "
 "image_kernelIdealSet_ratPointHom_frobenius_eq_setOf_padicValRat_nrd, exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd) "
 "and RH.OggShtuka.deuringEnd_of_flt to RH.OggShtuka.DeuringFrobenius (Tom: \"Build it\"): rational isomorphisms from equal j (exists_rational_iso_of_j_eq), "
 "Frobenius onto, injective, rational and supersingular on the twist (frob_surjective, frob_injective, frob_mem_rationalHomSet, frob_supersingular); "
 "j^p = j gives sqrt(-p) in End(X) at odd p with a definite algebra ramified exactly at p (sqrtNeg_of_j_frob); sqrt(-p) gives j^p = j at every such p "
 "(frob_factor_of_sq, j_frob_of_sqrtNeg); the criterion (deuringFrobenius_of_flt) and at p = 3 mod 4 and odd p = 2 mod 3 "
 "(deuringFrobenius_three_mod_four, deuringFrobenius_two_mod_three). Open: forward at p = 2, algebras at p = 1 mod 12, fields not algebraic over F_p)"
 "\t24\t0\tVendor/Whole/Dec23/DeuringBridge/DeuringFrobenius.lean\n")
def e_backlog(s):
    if not s.endswith("\n"): s+="\n"
    return s+BROW
IMP="import Vendor.Whole.Dec23.DeuringBridge.DeuringFrobenius\n"
def e_vendor(s):
    if IMP in s: return s
    lines=s.splitlines(keepends=True)
    for k,l in enumerate(lines):
        if l.startswith("import Vendor.Whole.Dec23.") and l > IMP:
            lines.insert(k, IMP); return "".join(lines)
    raise SystemExit("no anchor")
def e_prio(s):
    return rep1(s, """     (`RH.OggShtuka.deuringEnd_of_flt`), with a maximal order in every `ℍ[ℚ, a, b]`. Still open here: `DeuringFrobenius`,
     Deuring's reduction criterion for CM curves, Eichler–Shimura and Jacquet–Langlands at level `N`.
""", """     (`RH.OggShtuka.deuringEnd_of_flt`), with a maximal order in every `ℍ[ℚ, a, b]`; and Deuring's Frobenius criterion at
     every odd prime with a definite algebra ramified exactly at it, the converse at every such prime
     (`RH.OggShtuka.deuringFrobenius_of_flt`). Still open here: `DeuringFrobenius` at `p = 2` and at primes `p ≡ 1 mod 12`
     without an algebra in the record, Deuring's reduction criterion for CM curves, Eichler–Shimura and Jacquet–Langlands
     at level `N`.
""")
SHARED={'dag/STATE.md':e_state,'dag/backlog.tsv':e_backlog,'Vendor.lean':e_vendor,'dag/plans/2026-12-23_priorities.md':e_prio}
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
