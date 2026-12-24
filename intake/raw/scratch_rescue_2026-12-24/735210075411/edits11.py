import bisect
def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
def ins(s,lines,prev):
    L=[l for l in s.split('\n') if l not in lines]; i=[k for k,l in enumerate(L) if l==prev or l.startswith(prev+'\t')]; assert len(i)==1,(prev,i); L[i[0]+1:i[0]+1]=lines; return '\n'.join(L)
BUILT=[r for r in open('/private/tmp/claude-501/s/735210075411/scratchpad/built_new.txt').read().split()]
FLTLINES=['import Vendor.FLT.'+r[:-5].replace('/','.') for r in BUILT]
def vend(s):
    L=[l for l in s.split('\n') if l not in FLTLINES]
    idx=[k for k,l in enumerate(L) if l.startswith('import Vendor.FLT.')]
    lo,hi=idx[0],idx[-1]+1; assert idx==list(range(lo,hi))
    block=L[lo:hi]; assert block==sorted(block)
    L[lo:hi]=sorted(block+FLTLINES)
    return ins('\n'.join(L),['import Vendor.Whole.Dec23.FltInputs.FromFlt'],'import Vendor.Whole.Dec23.FltInputs.FrobeniusPlace')
D='Vendor/Whole/Dec23/FltInputs/'
def after_end(s,lines,key):
    L=[l for l in s.split('\n') if l not in lines]; i=[k for k,l in enumerate(L) if l.endswith(key)]; assert len(i)==1,(key,i); L[i[0]+1:i[0]+1]=lines; return '\n'.join(L)
OLD_HEAD='| `plans_2026-12-23/flt_inputs/` (Lean in the tree: `Vendor.Whole.Dec23.FltInputs.{ResidueFields, FrobeniusPlace, CorrespondenceSingle, DegeneracyIntegral, PrincipalRoof}`, `RH.FltInputs`, 11 theorems, standard axioms, on `Vendor/FLT`, `Vendor/P2M` and `Ports/GrhCompact`) | seven of the Fermat tree\'s inputs to the quaternion–modular bridge proved here (Tom: "deploy two agents to do both we should need all of flt we should have most of it alread if you search"),'
NEW_HEAD='| `plans_2026-12-23/flt_inputs/` (Lean in the tree: `Vendor.Whole.Dec23.FltInputs.{ResidueFields, FrobeniusPlace, CorrespondenceSingle, DegeneracyIntegral, PrincipalRoof, FromFlt}`, `RH.FltInputs`, 15 theorems, standard axioms, on `Vendor/FLT`, `Vendor/P2M` and `Ports/GrhCompact`; 191 modules of the Fermat tree\'s own proofs built into `Vendor/FLT`) | eleven of the Fermat tree\'s inputs to the quaternion–modular bridge proved here (Tom: "deploy two agents to do both we should need all of flt we should have most of it alread if you search", "Fetch them", "Build them"),'
OLD_MID='both degeneracy maps integral; principal divisors on the degeneracy curve. With Kronecker\'s congruence, 8 of the 24 inputs are theorems; `RH.FLTRamanujan.ssHeckeMatrixC_apply_vendored` now has all its FLT inputs proved. Open, 16, each with what it needs (`MISSING.md`): Deuring and the Čerednik–Drinfeld matching, `ssPlaces_finite` (supersingular ⇒ `j ∈ 𝔽_{q²}`) and `ssPlaces_nonempty`, the widths, Hecke commutation on `J₀`, Galois–Hecke commutation, Eichler–Shimura (reduced to `SpecialFibreData`), the toric part, Weil for `X_H` mod `ℓ`, the reductions mod `ℓ`, the `Γ₀(M)` function field. Of the 3,997 theorems in the Fermat proof closure, 1,693 have proof files on disk (`scratch/held_and_missing.json`) |'
NEW_MID='both degeneracy maps integral; principal divisors on the degeneracy curve; and, from the Fermat tree\'s own proofs, fetched and built into `Vendor/FLT` (`FromFlt.lean`): the supersingular places are finite and nonempty, their widths are at least 1, and Galois commutes with the Hecke algebra on `J₀(N)` given `HeckeOperatorsCommuteBar N`. With Kronecker\'s congruence, 12 of the 24 inputs are theorems; `RH.FLTRamanujan.ssHeckeMatrixC_apply_vendored` has all its FLT inputs proved. Open, 12, each with what it needs (`MISSING.md`): Deuring and the Čerednik–Drinfeld matching, the width balance (two), Hecke commutation on `J₀` (`HeckeOperatorsCommuteBar`), Eichler–Shimura (reduced to `SpecialFibreData`), the toric part, Weil for `X_H` mod `ℓ`, the reductions mod `ℓ` (three), the `Γ₀(M)` function field. Their proofs are fetched and laid out in `Vendor/FLT` (7,104 files, with the repairs in `flt_ports.json`), built input by input, smallest closure first; the files were scanned by machine, not read end to end, and a theorem from them is used only once `#print axioms` shows it on the standard axioms |'
EDITS={
'Vendor.lean':vend,
'scripts/intake_modules.tsv':lambda s:ins(s,[f'Vendor.Whole.Dec23.FltInputs.FromFlt\t{D}FromFlt.lean\t\t.\t\t\t'],'Vendor.Whole.Dec23.FltInputs.FrobeniusPlace'),
'dag/backlog.tsv':lambda s:after_end(s,['UNFILED(closes RHIntake.FLTInputs.ModularCurve_ssPlaces_finite, ModularCurve_ssPlaces_nonempty, ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces and ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar from the Fermat tree\'s own theorems, fetched and built into Vendor/FLT (Tom: "Build them"))\t4\t0\t'+D+'FromFlt.lean'],'\t'+D+'PrincipalRoof.lean'),
'dag/STATE.md':lambda s:rep(s,[(OLD_HEAD,NEW_HEAD),(OLD_MID,NEW_MID)]),
}
