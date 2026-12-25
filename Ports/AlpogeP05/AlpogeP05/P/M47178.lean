module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M47178.lean`, readable `P/Framework/FlatPrimeFunctionals/UltrafilterLimits/ValueEqZero.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M17294  -- PORT: their `P.M17294`
import AlpogeP05.P.M81603  -- PORT: their `P.M81603`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961.v174784.w260951
universe u

variable {N : Type} [w855532 N] [DecidableEq N] {I : Finset N} {x : w142571 N}

private theorem w482438 (I : Finset N) (Y : v973332 N) : 0 ≤ w536605 I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem w392374 (I : Finset N) (x : w142571 N) : 0 ≤ w142571.w401833 I x x :=
  intervalIntegral.integral_nonneg (w482438 _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem w443841 (h : x.w892331 I) : w142571.w882850 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem w211986 {K : Type} [Field K] {M : w322504.{u} K} {Q : w142571 N → Prop} {F : w142571 N → M.F}
    (h : w159699 Q F) (hx : Q x) (hI : x.w892331 I) : (F x).v463997 = 0 := by
  set p := √(w142571.w401833 I x x)
  have sq : p ^ 2 = w142571.w401833 I x x := Real.sq_sqrt (w392374 I x)
  have law : (F x).v008408 = (gaussianReal 0 1).map fun z => p * z := w560912.w556583 _ fun a => by
    have corner := h I x x hx hx (w443841 hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have w098123 : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, w585380, w098123, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, w322504.w230914, corner]
    rfl
  rw [w560912.v463997, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end w357961.v174784.w260951

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
