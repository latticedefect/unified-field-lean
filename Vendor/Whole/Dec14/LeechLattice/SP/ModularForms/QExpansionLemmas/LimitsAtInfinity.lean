-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/QExpansionLemmas/LimitsAtInfinity.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.CStarAlgebra.Classes  -- PORT: was `public import Mathlib.Analysis.CStarAlgebra.Classes`
import Mathlib.Data.Real.StarOrdered  -- PORT: was `public import Mathlib.Data.Real.StarOrdered`
import Mathlib.NumberTheory.ModularForms.Cusps  -- PORT: was `public import Mathlib.NumberTheory.ModularForms.Cusps`
import Mathlib.NumberTheory.ModularForms.QExpansion  -- PORT: was `public import Mathlib.NumberTheory.ModularForms.QExpansion`
import Mathlib.Order.CompletePartialOrder  -- PORT: was `public import Mathlib.Order.CompletePartialOrder`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Limits at infinity

For modular forms, the value at the cusp `∞` is a genuine limit as `im τ → ∞`.

## Main statements
* `modularForm_tendsto_atImInfty`
* `qExpansion_mul_coeff`

Port note: at this Mathlib pin the cusp function is `UpperHalfPlane.cuspFunction h f` for
`f : ℍ → ℂ` (previously `SlashInvariantFormClass.cuspFunction`); the statements below are
unchanged apart from that rename.
-/
open scoped Interval Real NNReal ENNReal Topology BigOperators Nat MatrixGroups CongruenceSubgroup _root_.ENNReal  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open UpperHalfPlane TopologicalSpace Set MeasureTheory intervalIntegral Metric Filter Function Complex MatrixGroups SlashInvariantFormClass ModularFormClass _root_.UpperHalfPlane _root_.Set _root_.Filter _root_.Function _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open _root_.ModularForm  -- PORT: was `open ModularForm hiding E₄ E₆`; the hidden names are not imported by this file, and Mathlib's `ModularForm` is `_root_.ModularForm` inside `SPPort`
variable {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup SL(2, ℤ)} (n : ℕ) (f : F)

/-- The cusp function at `0` is a (punctured) limit along the inverse `q`-parameter. -/
theorem modform_tendto_ndhs_zero {k : ℤ} (n : ℕ) [ModularFormClass F Γ(n) k]  -- PORT: dropped `public`
    [inst : NeZero n] :
    Tendsto (fun x ↦ (⇑f ∘ ↑ofComplex) (Periodic.invQParam (↑n) x)) (𝓝[≠] 0)
    (𝓝 (UpperHalfPlane.cuspFunction (n : ℝ) (⇑f) 0)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcont : ContinuousAt (Function.Periodic.cuspFunction (n : ℝ) (⇑f ∘ (↑ofComplex : ℂ → ℍ)))
      0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero (f := f) hn_pos
        (by simp [CongruenceSubgroup.strictPeriods_Gamma])).continuousAt
  exact Function.Periodic.tendsto_nhds_zero (h := (n : ℝ)) (f := ⇑f ∘ (↑ofComplex : ℂ → ℍ)) hcont


/-- A modular form converges to its `valueAtInfty` as `im τ → ∞` (for `Γ(n)`). -/
theorem modularForm_tendsto_atImInfty {k : ℤ} (n : ℕ) (f : ModularForm Γ(n) k)  -- PORT: dropped `public`
    [NeZero n] :
    Tendsto (fun τ : ℍ => f τ) atImInfty (𝓝 (UpperHalfPlane.valueAtInfty (f : ℍ → ℂ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmem : (n : ℝ) ∈ (Γ(n) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [CongruenceSubgroup.strictPeriods_Gamma]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have han := ModularFormClass.analyticAt_cuspFunction_zero (f := f) hn_pos hmem
  have ht :
      Tendsto (fun τ : ℍ => UpperHalfPlane.cuspFunction (n : ℝ) (⇑f) (Periodic.qParam (n : ℝ) τ))
        atImInfty (𝓝 (UpperHalfPlane.cuspFunction (n : ℝ) (⇑f) 0)) :=
    han.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty hn_pos)
  have hzero : UpperHalfPlane.cuspFunction (n : ℝ) (⇑f) 0
      = UpperHalfPlane.valueAtInfty (f : ℍ → ℂ) :=
    UpperHalfPlane.cuspFunction_apply_zero hn_pos han
      (SlashInvariantFormClass.periodic_comp_ofComplex f hmem)
  rw [hzero] at ht
  refine ht.congr fun τ ↦ ?_
  exact SlashInvariantFormClass.eq_cuspFunction (f := f) (h := (n : ℝ)) τ hmem hn_ne

/-- The `qExpansion` of a product is the product of the `qExpansion`s (coeffwise). -/
lemma qExpansion_mul_coeff (a b : ℤ) (f : ModularForm Γ(n) a) (g : ModularForm Γ(n) b)  -- PORT: dropped `public`
    [hn : NeZero n] : qExpansion n (f.mul g) = qExpansion n f * qExpansion n g :=
  ModularForm.qExpansion_mul (Γ := Γ(n)) (h := (n : ℝ)) (Nat.cast_pos.mpr (NeZero.pos n))
    (by simp [CongruenceSubgroup.strictPeriods_Gamma]) f g

end SPPort  -- PORT: see the namespace line
