-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/Delta/Basic.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Nov02.SpherePackingMathinc.SpherePacking.ModularForms.SlashActionAuxil  -- PORT: was `public import SpherePacking.ModularForms.SlashActionAuxil`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.Eta  -- PORT: was `public import SpherePacking.ModularForms.Eta`
import Mathlib.NumberTheory.ModularForms.QExpansion

import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.Cusps  -- PORT: was `public import SpherePacking.ForMathlib.Cusps`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Discriminant Product Formula

This file proves results such as `DiscriminantProductFormula`, `Delta_eq_eta_pow`,
`Discriminant_T_invariant`, `Discriminant_S_invariant`, `I_in_atImInfty`.
-/

open scoped BigOperators Real Nat

open UpperHalfPlane Complex MatrixGroups Function Set Filter _root_.UpperHalfPlane _root_.Complex _root_.Function _root_.Set _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open _root_.ModularForm hiding E₄ E₆  -- PORT: was `open ModularForm hiding E₄ E₆`; Mathlib's `ModularForm` is `_root_.ModularForm` inside `SPPort`

noncomputable section Definitions

/-- The discriminant modular form `Δ` as an explicit infinite product. -/
def Δ (z : UpperHalfPlane) := cexp (2 * π * Complex.I * z) * ∏' (n : ℕ),  -- PORT: dropped `@[expose]`, dropped `public`
    (1 - cexp (2 * π * Complex.I * (n + 1) * z)) ^ 24

/-- Reindex `Δ` from a product over `ℕ` to a product over `ℕ+`. -/
lemma DiscriminantProductFormula (z : ℍ) :  -- PORT: dropped `public`
    Δ z = cexp (2 * π * Complex.I * z) * ∏' (n : ℕ+),
    (1 - cexp (2 * π * Complex.I * (n) * z)) ^ 24 := by
  simpa [Δ, Nat.cast_add, Nat.cast_one, add_mul] using
    (tprod_pnat_eq_tprod_succ (f := fun n : ℕ =>
      (1 - cexp (2 * π * Complex.I * (n : ℂ) * z)) ^ 24)).symm

/-- The discriminant form is the 24th power of the Dedekind eta function. -/
lemma Delta_eq_eta_pow (z : ℍ) : Δ z = (ηMI z) ^ 24 := by  -- PORT: dropped `public`
  rw [ηMI, Δ, mul_pow]
  congr
  · rw [← Complex.exp_nat_mul]
    congr 1
    simp [field]
  rw [tprod_pow]
  apply MultipliableEtaProductExpansion


/-- The discriminant `Δ z` is nonzero on the upper half-plane. -/
lemma Δ_ne_zero (z : UpperHalfPlane) : Δ z ≠ 0 := by  -- PORT: dropped `public`
  simpa [Delta_eq_eta_pow] using! pow_ne_zero 24 (eta_nonzero_on_UpperHalfPlane z)

/-- Invariance of `Δ` under the translation `T : z ↦ z + 1`. -/
lemma Discriminant_T_invariant : (Δ ∣[(12 : ℤ)] ModularGroup.T) = Δ := by  -- PORT: dropped `public`
  ext z
  rw [ modular_slash_T_apply, Δ, Δ]
  simp only [coe_vadd, ofReal_one]
  refine congrArg₂ (· * ·) ?_ ?_  -- PORT: was `congr 1`, whose closing `rfl` attempts unfold the two products without end here
  · simpa using exp_periodo z 1
  · refine tprod_congr fun b => ?_
    simpa [Nat.cast_add, Nat.cast_one] using
      congrArg (fun t => (1 - t) ^ (24 : ℕ)) (exp_periodo z (b + 1))


/-- Invariance of `Δ` under the inversion `S : z ↦ -1/z`. -/
lemma Discriminant_S_invariant : (Δ ∣[(12 : ℤ)] ModularGroup.S) = Δ := by  -- PORT: dropped `public`
  ext z
  rw [modular_slash_S_apply, Delta_eq_eta_pow, Delta_eq_eta_pow]
  have he : ηMI ((-z : ℂ)⁻¹) = (csqrt Complex.I)⁻¹ * (csqrt (z : ℂ) * ηMI (z : ℂ)) := by
    simpa [Function.comp, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, div_eq_mul_inv] using!
      (eta_equality z.2)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [he]
  simp [mul_pow, inv_pow, csqrt_I, csqrt_pow_24 (z := (z : ℂ)) hz, zpow_neg]
  field_simp [hz]

/-- Δ as a SlashInvariantForm of weight 12 -/
def Discriminant_SIF : SlashInvariantForm (CongruenceSubgroup.Gamma 1) 12 where  -- PORT: dropped `@[expose]`, dropped `public`
  toFun := Δ
  slash_action_eq' :=
    slashaction_generators_GL2R Δ 12 Discriminant_S_invariant Discriminant_T_invariant

/-- Δ is 1-periodic: Δ(z + 1) = Δ(z) -/
lemma Δ_periodic (z : ℍ) : Δ ((1 : ℝ) +ᵥ z) = Δ z :=  -- PORT: dropped `public`
  by simpa using! SlashInvariantForm.vAdd_width_periodic 1 12 1 Discriminant_SIF z

/-- Δ transforms under S as: Δ(-1/z) = z¹² · Δ(z) -/
lemma Δ_S_transform (z : ℍ) : Δ (ModularGroup.S • z) = z ^ (12 : ℕ) * Δ z := by  -- PORT: dropped `public`
  have h := congrFun Discriminant_S_invariant z
  rw [SL_slash_apply] at h
  simp only [ModularGroup.denom_S, zpow_neg] at h
  field_simp [ne_zero z] at h
  rw [h, mul_comm]


lemma I_in_atImInfty (A : ℝ) : { z : ℍ | A ≤ z.im} ∈ atImInfty := by
  rw [atImInfty_mem]
  exact ⟨A, fun _ hz ↦ hz⟩


/-- Scalar multiplication of `ℍ` by a positive natural number. -/
instance natPosSMul : SMul ℕ+ ℍ where  -- PORT: dropped `public`
  smul x z := UpperHalfPlane.mk (x * z) <| by
    have hx : 0 < (x : ℝ) := by exact_mod_cast x.pos
    simpa [mul_im] using mul_pos hx z.2

/-- Coercion formula for the `ℕ+`-scalar action on `ℍ`. -/
theorem natPosSMul_apply (c : ℕ+) (z : ℍ) :  -- PORT: dropped `public`
    ((c • z : ℍ) : ℂ) = (c : ℂ) * (z : ℂ) := rfl

/-- A set `S ⊆ ℍ` is stable under scaling by positive naturals. -/
def pnat_smul_stable (S : Set ℍ) :=  -- PORT: dropped `@[expose]`, dropped `public`
    ∀ n : ℕ+, ∀ (s : ℍ), s ∈ S → n • s ∈ S

/-- Inside `atImInfty`, shrink to a subset stable under positive-integer scaling. -/
lemma atImInfy_pnat_mono (S : Set ℍ) (hS : S ∈ atImInfty) (B : ℝ) :  -- PORT: dropped `public`
    ∃ A : ℝ,
      pnat_smul_stable (S ∩ {z : ℍ | max A B ≤ z.im}) ∧
        S ∩ {z : ℍ | max A B ≤ z.im} ∈ atImInfty := by
  have hS2 := hS
  rw [atImInfty_mem] at hS
  obtain ⟨A, hA⟩ := hS
  use A
  constructor
  · intro n s hs
    rcases hs with ⟨hsS, hsIm⟩
    have hsIm' : A ≤ s.im ∧ B ≤ s.im := by
      simpa [max_le_iff] using hsIm
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (PNat.one_le n)
    have hmul : s.im ≤ (n : ℝ) * s.im := (le_mul_iff_one_le_left s.2).2 hn
    have K : max A B ≤ (n • s).im := by
      rw [UpperHalfPlane.im, natPosSMul_apply]
      simp only [mul_im, natCast_re, coe_im, natCast_im, coe_re, zero_mul, add_zero]
      exact (max_le_iff.2 ⟨le_trans hsIm'.1 hmul, le_trans hsIm'.2 hmul⟩)
    exact ⟨hA _ (le_trans (le_max_left A B) K), K⟩
  · exact Filter.inter_mem hS2 (I_in_atImInfty (A := max A B))

end Definitions

end SPPort  -- PORT: see the namespace line
