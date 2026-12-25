import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerCount
import Vendor.Whole.Dec15.CdData.LocalDivision

/-!
# From a square root of `−p` in the left order to a stable right ideal

For a class `[x]` of `B^× \ B̂^× / Λ̂^×` whose left order `x Λ̂ x⁻¹ ∩ B` contains `γ` with `γ² = −p`:

* `mul_mem_ofFiniteIdele_of_mem_conj`: `γ (B ∩ xΛ̂) ⊆ B ∩ xΛ̂`.
* `Root.skolem`: some `β ∈ B^×` has `ω β = β γ` (Skolem–Noether, explicitly `β = γ + ω`, or `β = 1` when `γ = −ω`);
  then `β (B ∩ xΛ̂) = B ∩ (βx)Λ̂` is stable under `ω`, in the same class.
* `Root.mem_omegaClasses_of_containsSqrtNeg`: so the class lies in `OmegaClasses`, the classes of right ideals stable
  under `ω`; `Root.omegaClasses_eq_stableClasses` when `p ≡ 1 mod 4` (`Θ = ω`), and
  `Root.omegaClasses_subset` (stable under `Θ`, or `Type1Classes`) when `p ≡ 3 mod 4`.

On the proof path: through Deuring's matching each `𝔽_p`-rational supersingular `j` gives such a class, so the count of
`DeuringEichlerCount.lean` bounds them.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.OggTheorem

variable {a b : ℚ}

/-- An element of the left order `x Λ̂ x⁻¹ ∩ B` preserves `B ∩ xΛ̂`. -/
theorem mul_mem_ofFiniteIdele_of_mem_conj {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) {γ : ℍ[ℚ, a, b]} (hγ : γ ∈ Submodule.conjByFiniteIdele Λ x)
    {z : ℍ[ℚ, a, b]} (hz : z ∈ Submodule.ofFiniteIdele Λ x) : γ * z ∈ Submodule.ofFiniteIdele Λ x := by
  rw [Submodule.mem_conjByFiniteIdele_iff, AddSubgroup.mem_map] at hγ
  obtain ⟨t, ht, hγt⟩ := hγ
  rw [mem_ofFiniteIdele_iff_forall Λ hΛ.fg hΛ.spanTop] at hz ⊢
  intro w
  have ht' : Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w t ∈ Submodule.localBox Λ w :=
    finiteAdeleEvalAt_mem_localBox w Λ ht
  have hγw : γ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) =
      ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w t *
        (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) := by
    have := congrArg (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w) hγt
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight,
      map_mul, finiteAdeleEvalAt_tmul_one] at this
    rw [coe_unitAt, coe_inv_unitAt]
    exact this.symm
  have hz' := hz w
  rw [← coe_inv_unitAt] at hz' ⊢
  have : (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      ((γ * z) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) = Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w t *
      ((((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
        (z ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ))) := by
    rw [show (γ * z) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) = (γ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
      (z ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one], hγw]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact RH.FLTLaws.localBox_mul_mem (fun _ hx _ hy => hΛ.mul_mem hx hy) ht' hz'

/-- A definite quaternion algebra has no zero divisors: a nonzero element is a unit. -/
noncomputable def unitOfNe (hab : a < 0 ∧ b < 0) {β : ℍ[ℚ, a, b]} (hβ : β ≠ 0) : (ℍ[ℚ, a, b])ˣ :=
  ((RH.CdData.isUnit_iff_nrd_ne_zero β).2 (fun h =>
    hβ ((nrd_eq_zero_iff hab.1 hab.2 β).1 h))).unit

@[simp] theorem coe_unitOfNe (hab : a < 0 ∧ b < 0) {β : ℍ[ℚ, a, b]} (hβ : β ≠ 0) :
    ((unitOfNe hab hβ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = β := rfl

variable {p : ℕ}

namespace Root

variable (R : Root a b p)

/-- **Skolem–Noether, explicitly.** If `γ² = −p` then `ω β = β γ` for a unit `β`: `β = γ + ω`, or `β = 1` when
`γ = −ω`. -/
theorem skolem (hab : a < 0 ∧ b < 0) {γ : ℍ[ℚ, a, b]} (hγ : γ * γ = -(p : ℍ[ℚ, a, b])) :
    ∃ β : (ℍ[ℚ, a, b])ˣ, R.root * (β : ℍ[ℚ, a, b]) = (β : ℍ[ℚ, a, b]) * γ ∨
      (γ = -R.root ∧ (β : ℍ[ℚ, a, b]) = 1) := by
  by_cases h : γ + R.root = 0
  · exact ⟨1, Or.inr ⟨eq_neg_of_add_eq_zero_left h, rfl⟩⟩
  · refine ⟨unitOfNe hab h, Or.inl ?_⟩
    rw [coe_unitOfNe, mul_add, add_mul, R.sq, hγ, add_comm]

end Root

section Classes

variable {p : ℕ} [hpf : Fact p.Prime] [hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3)]

namespace Root

variable (R : Root a b p) (Λ : Submodule ℤ ℍ[ℚ, a, b])

/-- The classes containing a right ideal stable under `ω`. -/
def OmegaClasses : Set (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
  {c | ∃ x, ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x = c ∧
    ∀ z ∈ Submodule.ofFiniteIdele Λ x, R.root * z ∈ Submodule.ofFiniteIdele Λ x}

/-- The classes containing a right ideal stable under `ω` but none stable under `Θ` (the order `ℤ[√−p]` at `2`). -/
def Type1Classes : Set (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
  {c | ∃ x, ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x = c ∧
    (∀ z ∈ Submodule.ofFiniteIdele Λ x, R.root * z ∈ Submodule.ofFiniteIdele Λ x) ∧
    ¬ R.IsStable (Submodule.ofFiniteIdele Λ x)}

variable {Λ}

/-- **A square root of `−p` in the left order gives an `ω`-stable right ideal in the class.** -/
theorem mem_omegaClasses_of_containsSqrtNeg (hab : a < 0 ∧ b < 0) (hΛ : IsOrder Λ)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (h : ∃ γ ∈ Submodule.conjByFiniteIdele Λ x, γ * γ = -(p : ℍ[ℚ, a, b])) :
    ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x ∈ R.OmegaClasses Λ := by
  obtain ⟨γ, hγ, hγγ⟩ := h
  obtain ⟨β, hβ⟩ := R.skolem hab hγγ
  refine ⟨Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * x, ClassSet.mk_diagonal_mul β x, ?_⟩
  rw [Submodule.ofFiniteIdele_diagonal_mul]
  intro z hz
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
  rcases hβ with hβ | ⟨hγω, hβ1⟩
  · have hmem := Submodule.smul_mem_pointwise_smul (γ * u) β (Submodule.ofFiniteIdele Λ x)
      (mul_mem_ofFiniteIdele_of_mem_conj hΛ x hγ hu)
    convert hmem using 1
    all_goals first
      | rfl
      | rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc, hβ, mul_assoc]
  · have hm : -γ ∈ Submodule.conjByFiniteIdele Λ x := neg_mem hγ
    rw [hγω, neg_neg] at hm
    have hmem := Submodule.smul_mem_pointwise_smul (R.root * u) β (Submodule.ofFiniteIdele Λ x)
      (mul_mem_ofFiniteIdele_of_mem_conj hΛ x hm hu)
    convert hmem using 1
    all_goals first
      | rfl
      | rw [Units.smul_def, Units.smul_def, hβ1, one_smul, one_smul]

/-- When `p ≡ 1 mod 4`, `Θ = ω`: the `ω`-stable classes are the stable classes. -/
theorem omegaClasses_subset_stable (h1 : p % 4 ≠ 3) : R.OmegaClasses Λ ⊆ R.StableClasses Λ := by
  rintro c ⟨x, hx, hω⟩
  refine ⟨x, hx, (R.isStable_iff_theta _).2 ?_⟩
  have : R.theta = R.root := by simp [theta, h1]
  rw [this]
  exact hω

/-- When `p ≡ 3 mod 4`, an `ω`-stable class is stable or of type 1. -/
theorem omegaClasses_subset : R.OmegaClasses Λ ⊆ R.StableClasses Λ ∪ R.Type1Classes Λ := by
  rintro c ⟨x, hx, hω⟩
  by_cases hs : R.IsStable (Submodule.ofFiniteIdele Λ x)
  · exact Or.inl ⟨x, hx, hs⟩
  · exact Or.inr ⟨x, hx, hω, hs⟩

end Root

end Classes

end RH.OggTheorem
