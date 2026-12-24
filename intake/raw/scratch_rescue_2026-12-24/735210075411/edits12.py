def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
BUILT=open('/private/tmp/claude-501/s/735210075411/scratchpad/built_new12.txt').read().split()
FLTLINES=['import Vendor.FLT.'+r[:-5].replace('/','.') for r in BUILT]
def vend(s):
    L=[l for l in s.split('\n') if l not in FLTLINES]
    idx=[k for k,l in enumerate(L) if l.startswith('import Vendor.FLT.')]
    lo,hi=idx[0],idx[-1]+1; assert idx==list(range(lo,hi))
    block=L[lo:hi]; assert block==sorted(block)
    L[lo:hi]=sorted(block+FLTLINES)
    return '\n'.join(L)
D='Vendor/Whole/Dec23/FltInputs/'
OLD_B='UNFILED(closes RHIntake.FLTInputs.ModularCurve_ssPlaces_finite, ModularCurve_ssPlaces_nonempty, ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces and ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar from the Fermat tree\'s own theorems, fetched and built into Vendor/FLT (Tom: "Build them"))\t4\t0\t'+D+'FromFlt.lean'
NEW_B='UNFILED(closes RHIntake.FLTInputs.ModularCurve_ssPlaces_finite, ModularCurve_ssPlaces_nonempty, ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces, ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar, ModularCurve_heckeOperatorsCommuteBar and ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull from the Fermat tree\'s own theorems, fetched and built into Vendor/FLT (Tom: "Build them"))\t6\t0\t'+D+'FromFlt.lean'
EDITS={
'Vendor.lean':vend,
'dag/backlog.tsv':lambda s:rep(s,[(OLD_B,NEW_B)]),
'dag/STATE.md':lambda s:rep(s,[
 ('`RH.FltInputs`, 15 theorems, standard axioms, on `Vendor/FLT`, `Vendor/P2M` and `Ports/GrhCompact`; 191 modules of the Fermat tree\'s own proofs built into `Vendor/FLT`) | eleven of the Fermat tree\'s inputs',
  '`RH.FltInputs`, 17 theorems, standard axioms, on `Vendor/FLT`, `Vendor/P2M` and `Ports/GrhCompact`; 421 modules of the Fermat tree\'s own proofs built into `Vendor/FLT`) | thirteen of the Fermat tree\'s inputs'),
 ('their widths are at least 1, and Galois commutes with the Hecke algebra on `J₀(N)` given `HeckeOperatorsCommuteBar N`. With Kronecker\'s congruence, 12 of the 24 inputs are theorems;',
  'their widths are at least 1, the Hecke operators on `J₀(N)` commute (`HeckeOperatorsCommuteBar N`), so Galois commutes with the Hecke algebra on `J₀(N)`, and the `q`-expansion function field of `Γ₀(M)` is `modularFunctionFieldFull M`. With Kronecker\'s congruence, 14 of the 24 inputs are theorems;'),
 ('Open, 12, each with what it needs (`MISSING.md`): Deuring and the Čerednik–Drinfeld matching, the width balance (two), Hecke commutation on `J₀` (`HeckeOperatorsCommuteBar`), Eichler–Shimura (reduced to `SpecialFibreData`), the toric part, Weil for `X_H` mod `ℓ`, the reductions mod `ℓ` (three), the `Γ₀(M)` function field.',
  'Open, 10, each with what it needs (`MISSING.md`): Deuring and the Čerednik–Drinfeld matching, the width balance (two), Eichler–Shimura (reduced to `SpecialFibreData`), the toric part, Weil for `X_H` mod `ℓ`, the reductions mod `ℓ` (three).')]),
}
