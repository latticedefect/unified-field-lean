def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
def ins(s,lines,prev):
    L=[l for l in s.split('\n') if l not in lines]; i=[k for k,l in enumerate(L) if l==prev or l.startswith(prev+'\t')]; assert len(i)==1,(prev,i); L[i[0]+1:i[0]+1]=lines; return '\n'.join(L)
def after(s,start,new):
    L=s.split('\n'); i=[k for k,l in enumerate(L) if start(l)]; assert len(i)==1,i; L[i[0]+1:i[0]+1]=new; return '\n'.join(L)
M=['CorrespondenceSingle','DegeneracyIntegral','FrobeniusPlace','PrincipalRoof','ResidueFields']
D='Vendor/Whole/Dec23/FltInputs/'; P='Vendor.Whole.Dec23.FltInputs.'
ROW='| `plans_2026-12-23/flt_inputs/` (Lean in the tree: `Vendor.Whole.Dec23.FltInputs.{ResidueFields, FrobeniusPlace, CorrespondenceSingle, DegeneracyIntegral, PrincipalRoof}`, `RH.FltInputs`, 11 theorems, standard axioms, on `Vendor/FLT`, `Vendor/P2M` and `Ports/GrhCompact`) | seven of the Fermat tree\'s inputs to the quaternion–modular bridge proved here (Tom: "deploy two agents to do both we should need all of flt we should have most of it alread if you search"), each a theorem with exactly the type of its `RHIntake.FLTInputs` proposition and no hypothesis: the residue field of a valuation ring of an algebraically closed field is algebraically closed, and algebraic over `ZMod p` when the field is algebraic over `ℚ`; a place over every prime with a Frobenius (grh-compact); the correspondence of a point divisor; both degeneracy maps integral; principal divisors on the degeneracy curve. With Kronecker\'s congruence, 8 of the 24 inputs are theorems; `RH.FLTRamanujan.ssHeckeMatrixC_apply_vendored` now has all its FLT inputs proved. Open, 16, each with what it needs (`MISSING.md`): Deuring and the Čerednik–Drinfeld matching, `ssPlaces_finite` (supersingular ⇒ `j ∈ 𝔽_{q²}`) and `ssPlaces_nonempty`, the widths, Hecke commutation on `J₀`, Galois–Hecke commutation, Eichler–Shimura (reduced to `SpecialFibreData`), the toric part, Weil for `X_H` mod `ℓ`, the reductions mod `ℓ`, the `Γ₀(M)` function field. Of the 3,997 theorems in the Fermat proof closure, 1,693 have proof files on disk (`scratch/held_and_missing.json`) |'
EDITS={
'Vendor.lean':lambda s:ins(s,['import '+P+m for m in M],'import Vendor.Whole.Dec23.ErhFill.ErhFill'),
'scripts/intake_modules.tsv':lambda s:ins(s,[f'{P}{m}\t{D}{m}.lean\t\t.\t\t\t' for m in M],'Vendor.Whole.Dec23.ErhFill.ErhFill'),
'scripts/viewer.py':lambda s:rep(s,[("    'RH.KroneckerFill': 5,\n","    'RH.KroneckerFill': 5,\n    'RH.FltInputs': 5,\n")]),
'dag/backlog.tsv':lambda s:after(s,lambda l:l.startswith('UNFILED(joins the Fermat tree\'s cyclicity of p-torsion'),[
 'UNFILED(closes RHIntake.FLTInputs.ValuationSubring_isAlgClosed_residueField_of_isAlgClosed and ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat (Tom: "we should have most of it alread if you search"): residue fields of valuation rings, from Mathlib)\t2\t0\t'+D+'ResidueFields.lean',
 'UNFILED(closes RHIntake.FLTInputs.ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure: a place over every prime with a Frobenius, from Ports/GrhCompact)\t2\t0\t'+D+'FrobeniusPlace.lean',
 'UNFILED(closes RHIntake.FLTInputs.AlgebraicCurve_Divisor_correspondence_single from Vendor/FLT\'s pullback and pushforward of a point)\t1\t0\t'+D+'CorrespondenceSingle.lean',
 'UNFILED(closes RHIntake.FLTInputs.ModularCurve_heckeAlphaCIntegral_unconditional and ModularCurve_heckeBetaCIntegral_unconditional: both degeneracy maps integral, from Vendor/FLT\'s modular polynomial)\t4\t0\t'+D+'DegeneracyIntegral.lean',
 'UNFILED(closes RHIntake.FLTInputs.ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof from Vendor/FLT\'s separability of j(q^m) and Vendor/P2M\'s principal divisors)\t2\t0\t'+D+'PrincipalRoof.lean']),
'dag/STATE.md':lambda s:after(s,lambda l:l.startswith('| `plans_2026-12-23/kronecker_fill/`'),[ROW]),
'dag/plans/2026-12-23_missing_joins.md':lambda s:rep(s,[("- Each is a hypothesis of 24 to 27 theorems.","- Eight of them are now theorems: Kronecker's congruence (section 2) and seven in `RH.FltInputs` (`plans_2026-12-23/flt_inputs/`,\n  which lists what each of the other 16 needs).\n- Each is a hypothesis of 24 to 27 theorems.")]),
'intake/raw/plans_2026-12-23/flt_inputs/NOTES.md':lambda s:rep(s,[("The modules are not yet in `Vendor.lean` (`sh scripts/mk_roots.sh`).","The modules are in `Vendor.lean`.")]),
}
