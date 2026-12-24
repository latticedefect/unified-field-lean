import subprocess, sys
def git(*a, inp=None, env=None):
    return subprocess.run(['git',*a], input=inp, capture_output=True, check=True, env=env).stdout
def rep1(s, a, b):
    assert s.count(a)==1, (s.count(a), a[:70]); return s.replace(a,b)
ROW=("| `plans_2026-12-23/deuring_bridge/` (Lean in the tree: `Vendor.Whole.Dec23.DeuringBridge.DeuringEnd`, `RH.OggShtuka`, "
 "9 theorems, standard axioms) | Deuring both ways from the Fermat tree's statements (Tom: \"Start item 9, the Deuring bridge\"): "
 "every `ℍ[ℚ, a, b]` with `a, b ≠ 0` has a maximal order (`exists_isMaximalOrder`: `Λ₀ = ℤ⟨1, ui, wj, uwk⟩` is an order, an order "
 "containing it lies in `(2AB)⁻²Λ₀` by integral traces, and finitely many lattices lie between, `RH.CdData.finite_overlattices`); "
 "`DeuringEnd`, every supersingular curve's endomorphism ring a maximal order, follows from `DeuringEvery`, the Čerednik–Drinfeld "
 "level-one matching and `ModularCurve_ssPlaces_finite` (`deuringEnd_of_flt`: the moduli place of `X` is `Φ₁(x)` by "
 "`RH.CdData.exists_ssPlace_of_moduliPlace_one`, and `End(X) ≅ xΛx⁻¹`, maximal by the Fermat tree's `IsMaximalOrder.conjByFiniteIdele`), "
 "so `OggRings` needs only `OggCurves`, `DeuringFrobenius` and those statements (`oggRings_of_flt`; capstone `deuring_both_ways`). "
 "Open in item 9: `DeuringFrobenius`, Deuring's reduction criterion for CM curves (the CM epochs), Eichler–Shimura and "
 "Jacquet–Langlands at level `N`. Notes: `NOTES.md` |\n")
def e_state(s):
    s=rep1(s, "Open: `Ogg`, `OggCurves`, `DeuringFrobenius`, `DeuringEnd`, places to curves at level 1",
      "`DeuringEnd` follows from the Fermat tree's statements (`RH.OggShtuka.deuringEnd_of_flt`, `plans_2026-12-23/deuring_bridge/`), "
      "so `OggRings` needs `OggCurves`, `DeuringFrobenius` and those statements (`oggRings_of_flt`). "
      "Open: `Ogg`, `OggCurves`, `DeuringFrobenius`, places to curves at level 1")
    s=rep1(s, "the tree has Deuring's correspondence only as inputs, `DeuringEvery`, `DeuringEnd`, the Eichler–Deuring mass",
      "the tree has Deuring's correspondence as the Fermat tree's statement `DeuringEvery`, with `DeuringEnd` derived from it "
      "(`RH.OggShtuka.deuringEnd_of_flt`), the Eichler–Deuring mass")
    i=s.index("| `plans_2026-12-14/ogg_shtuka/`"); j=s.index("\n", i)+1
    return s[:j]+ROW+s[j:]
BROW=("UNFILED(joins RHIntake.FLTInputs (DeuringEvery, the Cerednik-Drinfeld level-one matching, ModularCurve_ssPlaces_finite) "
 "to RH.OggShtuka.DeuringEnd and OggRings (Tom: \"Start item 9, the Deuring bridge\"): every H(Q, a, b) with a, b != 0 has a "
 "maximal order (exists_isMaximalOrder, from the order Z<1, ui, wj, uwk> (isOrder_baseOrder), integral traces bounding the "
 "orders above it (smul_mem_baseOrder) and RH.CdData.finite_overlattices); a supersingular curve's j is in ssJSet "
 "(mem_ssJSet_of_supersingular); DeuringEnd from the three statements (deuringEnd_of_flt, by RH.CdData.finite_classSet_of_isOrder, "
 "exists_ssPlace_of_moduliPlace_one and IsMaximalOrder.conjByFiniteIdele); OggRings from OggCurves, DeuringFrobenius and the "
 "statements (oggRings_of_flt); capstone deuring_both_ways)\t9\t0\tVendor/Whole/Dec23/DeuringBridge/DeuringEnd.lean\n")
def e_backlog(s):
    if not s.endswith("\n"): s+="\n"
    return s+BROW
IMP="import Vendor.Whole.Dec23.DeuringBridge.DeuringEnd\n"
def e_vendor(s):
    if IMP in s: return s
    lines=s.splitlines(keepends=True)
    for k,l in enumerate(lines):
        if l.startswith("import Vendor.Whole.Dec23.") and l > IMP:
            lines.insert(k, IMP); return "".join(lines)
    raise SystemExit("no anchor")
def e_missing(s):
    return rep1(s, """- Not checked: whether `RH.OggShtuka.DeuringEnd` (every supersingular curve's endomorphism ring is a maximal order) follows
  from the two Deuring inputs. The class-set bijection reaches every supersingular `W` from `X₀` by a kernel-ideal isogeny,
  which suggests that it does.
""", """- `RH.OggShtuka.DeuringEnd` (every supersingular curve's endomorphism ring is a maximal order) follows from the two Deuring
  inputs and `ModularCurve_ssPlaces_finite` (`RH.OggShtuka.deuringEnd_of_flt`, `plans_2026-12-23/deuring_bridge/`), with a
  maximal order built in every `ℍ[ℚ, a, b]` (`exists_isMaximalOrder`).
""")
def e_prio(s):
    a="""     Tom's "Statements only" of 2026-11-19 (`2026-12-23_missing_joins.md` §1).
10. """
    return rep1(s, a, """     Tom's "Statements only" of 2026-11-19 (`2026-12-23_missing_joins.md` §1).
   - Started 2026-12-23 (`plans_2026-12-23/deuring_bridge/`): `DeuringEnd` from the Fermat tree's statements
     (`RH.OggShtuka.deuringEnd_of_flt`), with a maximal order in every `ℍ[ℚ, a, b]`. Still open here: `DeuringFrobenius`,
     Deuring's reduction criterion for CM curves, Eichler–Shimura and Jacquet–Langlands at level `N`.
10. """)
SHARED={'dag/STATE.md':e_state,'dag/backlog.tsv':e_backlog,'Vendor.lean':e_vendor,
        'dag/plans/2026-12-23_missing_joins.md':e_missing,'dag/plans/2026-12-23_priorities.md':e_prio}
NEW=['Vendor/Whole/Dec23/DeuringBridge/DeuringEnd.lean','intake/raw/plans_2026-12-23/deuring_bridge/NOTES.md',
     'intake/raw/plans_2026-12-23/deuring_bridge/Axioms.lean','intake/raw/plans_2026-12-23/deuring_bridge/axioms.out']
mode=sys.argv[1]
if mode=='work':
    for p,f in SHARED.items():
        if p not in sys.argv[2:]: continue
        w=open(p).read(); nw=f(w)   # compute first, then write
        open(p,'w').write(nw); print('work ok', p)
elif mode=='commit':
    import os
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
    # shared index: my new files -> committed blobs; shared files -> (their index entry) + my edits
    for p in NEW:
        git('update-index','--add','--cacheinfo',f'100644,{blobs[p]},{p}')
    for p,f in SHARED.items():
        cur=git('ls-files','-s','--',p).decode().split()
        cb=cur[1]
        ci=git('cat-file','-p',cb).decode()
        if ci==git('show',f'{old}:{p}').decode():
            nb=blobs[p]
        else:
            nb=git('hash-object','-w','--stdin',inp=f(ci).encode()).decode().strip()
        git('update-index','--cacheinfo',f'100644,{nb},{p}')
        print('index', p, 'their-staged' if nb!=blobs[p] else 'clean')
