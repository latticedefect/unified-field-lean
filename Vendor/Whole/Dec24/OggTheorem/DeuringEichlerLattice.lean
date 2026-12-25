import Vendor.FLT.P2M.Sol.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one
import Vendor.FLT.Theorems.Thm_Submodule_finiteAdeleBox_ofFiniteIdele
import Vendor.FLT.Theorems.Thm_Submodule_exists_forall_finiteAdeleEvalAt_eq
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_diagonal_mul
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsMaximalOrder_exists_eq_ofFiniteIdele_of_forall_mul_mem
import Definitions.Def_RH_CosetConditions

/-!
# The right ideals `B ∩ x Λ̂` and their local boxes

For an order `Λ` of `B = ℍ[ℚ, a, b]` and a finite idele `x`, `Submodule.ofFiniteIdele Λ x` is the lattice `B ∩ x Λ̂`.
Write `x_w` for the component of `x` at the place `w`.

* `mem_localBox_ofFiniteIdele`: its local box at `w` is `x_w Λ_w`.
* `mem_ofFiniteIdele_iff_localBox`: `z` lies in it exactly when `z ⊗ 1` lies in every local box.
* `conj_mem_localBox_of_mul_mem`: if `γ (B ∩ xΛ̂) ⊆ B ∩ xΛ̂` then `x_w⁻¹ γ x_w ∈ Λ_w` at every place.
* `localBox_smul_le`, `le_localBox_smul`, `localBox_sup_le`: the local boxes of `β • I` and `I ⊔ J`.
* `exists_place_of_lt`: if `B ∩ yΛ̂ ⊊ B ∩ xΛ̂` some place has `y_w⁻¹ x_w ∉ Λ_w`.

On the proof path: the Deuring–Eichler count compares two `𝒪_K`-stable right ideals place by place.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.OggTheorem

variable {a b : ℚ}

section Box

variable (Λ : Submodule ℤ ℍ[ℚ, a, b]) (w : HeightOneSpectrum (𝓞 ℚ))

/-- `1 ⊗ c` is central. -/
theorem one_tmul_comm (c : w.adicCompletion ℚ) (y : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) :
    y * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) * y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul z d => rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      mul_comm]
  | add y y' hy hy' => rw [add_mul, mul_add, hy, hy']

/-- The local box is closed under right multiplication by `1 ⊗ c`, `c` integral. -/
theorem mul_one_tmul_mem_localBox {y : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ} (hy : y ∈ Submodule.localBox Λ w)
    {c : w.adicCompletion ℚ} (hc : c ∈ w.adicCompletionIntegers ℚ) :
    y * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) ∈ Submodule.localBox Λ w := by
  rw [one_tmul_comm]
  exact one_tmul_mul_mem_localBox Λ w hy hc

/-- The local box of `Λ` is closed under left multiplication by `β ⊗ 1` when `β Λ ⊆ Λ`. -/
theorem tmul_one_mul_mem_localBox {β : ℍ[ℚ, a, b]} (hβ : ∀ y ∈ Λ, β * y ∈ Λ)
    {z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ} (hz : z ∈ Submodule.localBox Λ w) :
    (β ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * z ∈ Submodule.localBox Λ w := by
  induction hz using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z', hz', c, hc, rfl⟩ := hy
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact tmul_mem_localBox Λ w (hβ z' hz') hc
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => exact (mul_neg _ x).symm ▸ neg_mem hx

/-- `(β ⊗ 1) · localBox I ⊆ localBox (β • I)`. -/
theorem tmul_one_mul_mem_localBox_smul (I : Submodule ℤ ℍ[ℚ, a, b]) (β : ℍ[ℚ, a, b])
    {z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ} (hz : z ∈ Submodule.localBox I w) :
    (β ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * z ∈ Submodule.localBox (β • I) w := by
  induction hz using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z', hz', c, hc, rfl⟩ := hy
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact tmul_mem_localBox _ w (Submodule.smul_mem_pointwise_smul z' β I hz') hc
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => exact (mul_neg _ x).symm ▸ neg_mem hx

/-- `localBox (β • I) ⊆ (β ⊗ 1) · localBox I`. -/
theorem exists_of_mem_localBox_smul (I : Submodule ℤ ℍ[ℚ, a, b]) (β : ℍ[ℚ, a, b])
    {z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ} (hz : z ∈ Submodule.localBox (β • I) w) :
    ∃ y ∈ Submodule.localBox I w, z = (β ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * y := by
  induction hz using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z', hz', c, hc, rfl⟩ := hy
    obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz'
    exact ⟨u ⊗ₜ[ℚ] c, tmul_mem_localBox I w hu hc, by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl⟩
  | zero => exact ⟨0, zero_mem _, by rw [mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨u', hu', rfl⟩ := hy
    exact ⟨u + u', add_mem hu hu', by rw [mul_add]⟩
  | neg x _ hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨-u, neg_mem hu, (mul_neg _ u).symm⟩

/-- `localBox (I ⊔ J) ⊆ localBox I + localBox J`. -/
theorem exists_of_mem_localBox_sup (I J : Submodule ℤ ℍ[ℚ, a, b])
    {z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ} (hz : z ∈ Submodule.localBox (I ⊔ J) w) :
    ∃ y ∈ Submodule.localBox I w, ∃ y' ∈ Submodule.localBox J w, z = y + y' := by
  induction hz using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z', hz', c, hc, rfl⟩ := hy
    obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hz'
    exact ⟨u ⊗ₜ[ℚ] c, tmul_mem_localBox I w hu hc, u' ⊗ₜ[ℚ] c, tmul_mem_localBox J w hu' hc,
      TensorProduct.add_tmul _ _ _⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by rw [add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, u', hu', rfl⟩ := hx
    obtain ⟨v, hv, v', hv', rfl⟩ := hy
    exact ⟨u + v, add_mem hu hv, u' + v', add_mem hu' hv', by abel⟩
  | neg x _ hx =>
    obtain ⟨u, hu, u', hu', rfl⟩ := hx
    exact ⟨-u, neg_mem hu, -u', neg_mem hu', by rw [neg_add]⟩

theorem localBox_mono' {I J : Submodule ℤ ℍ[ℚ, a, b]} (h : I ≤ J) :
    Submodule.localBox I w ≤ Submodule.localBox J w := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨z, hz, c, hc, rfl⟩
  exact ⟨z, h hz, c, hc, rfl⟩

/-- Evaluating an element of the adelic box at `w` lands in the local box. -/
theorem finiteAdeleEvalAt_mem_localBox (I : Submodule ℤ ℍ[ℚ, a, b])
    {y : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ} (hy : y ∈ Submodule.finiteAdeleBox I) :
    Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w y ∈ Submodule.localBox I w := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z, hz, c, hc, rfl⟩ := hy
    rw [Submodule.finiteAdeleEvalAt_tmul]
    exact tmul_mem_localBox I w hz (hc w)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

end Box

section Lattice

variable {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ)

include hΛ

/-- **The local box of `B ∩ xΛ̂` is `x_w Λ_w`.** -/
theorem mem_localBox_ofFiniteIdele (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (w : HeightOneSpectrum (𝓞 ℚ)) (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) :
    z ∈ Submodule.localBox (Submodule.ofFiniteIdele Λ x) w ↔
      (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * z ∈ Submodule.localBox Λ w := by
  have hmul : ∀ x y : ℍ[ℚ, a, b], x ∈ Λ → y ∈ Λ → x * y ∈ Λ := fun _ _ hx hy => hΛ.mul_mem hx hy
  constructor
  · intro hz
    induction hz using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨z', hz', c, hc, rfl⟩ := hy
      have h1 := (mem_ofFiniteIdele_iff_forall Λ hΛ.fg hΛ.spanTop x z').1 hz' w
      rw [← coe_inv_unitAt] at h1
      have : z' ⊗ₜ[ℚ] c = (z' ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [this, ← mul_assoc]
      exact mul_one_tmul_mem_localBox Λ w h1 hc
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => exact (mul_neg _ x).symm ▸ neg_mem hx
  · intro hz
    set y := (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * z with hy
    classical
    obtain ⟨t, ht⟩ := Submodule.exists_forall_finiteAdeleEvalAt_eq Λ hΛ.fg hΛ.spanTop
      (fun w' => if w' = w then (if h : w' = w then h ▸ y else 0) else 0) (by
        refine Filter.Eventually.mono (Filter.eventually_cofinite_ne w) fun w' hw' => ?_
        simp only [hw', if_false]
        exact zero_mem _)
    have htw : Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w t = y := by rw [ht]; simp
    have htbox : t ∈ Submodule.finiteAdeleBox Λ := by
      rw [mem_finiteAdeleBox_iff Λ hΛ.fg hΛ.spanTop]
      intro w'
      rw [ht]
      by_cases hw' : w' = w
      · subst hw'; simpa using hz
      · simp only [hw', if_false]; exact zero_mem _
    have hxt : (x : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) * t ∈
        Submodule.finiteAdeleBox (Submodule.ofFiniteIdele Λ x) := by
      rw [Submodule.finiteAdeleBox_ofFiniteIdele Λ hΛ.fg hΛ.spanTop]
      exact ⟨t, htbox, rfl⟩
    have := finiteAdeleEvalAt_mem_localBox w _ hxt
    rwa [map_mul, htw, hy, ← coe_unitAt, ← mul_assoc, Units.mul_inv, one_mul] at this

/-- `x_w ∈ localBox (B ∩ xΛ̂)`. -/
theorem unitAt_mem_localBox_ofFiniteIdele (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (w : HeightOneSpectrum (𝓞 ℚ)) :
    ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
      Submodule.localBox (Submodule.ofFiniteIdele Λ x) w := by
  rw [mem_localBox_ofFiniteIdele hΛ, Units.inv_mul, Algebra.TensorProduct.one_def]
  exact tmul_mem_localBox Λ w hΛ.one_mem (one_mem _)

/-- **Membership is local.** `z ∈ B ∩ xΛ̂` exactly when `z ⊗ 1` lies in every local box. -/
theorem mem_ofFiniteIdele_iff_localBox (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (z : ℍ[ℚ, a, b]) :
    z ∈ Submodule.ofFiniteIdele Λ x ↔ ∀ w : HeightOneSpectrum (𝓞 ℚ),
      z ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) ∈ Submodule.localBox (Submodule.ofFiniteIdele Λ x) w := by
  rw [mem_ofFiniteIdele_iff_forall Λ hΛ.fg hΛ.spanTop]
  refine forall_congr' fun w => ?_
  rw [mem_localBox_ofFiniteIdele hΛ, coe_inv_unitAt]

/-- **Inclusion is local.** -/
theorem le_ofFiniteIdele_of_localBox {J : Submodule ℤ ℍ[ℚ, a, b]} (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (h : ∀ w : HeightOneSpectrum (𝓞 ℚ), Submodule.localBox J w ≤ Submodule.localBox (Submodule.ofFiniteIdele Λ x) w) :
    J ≤ Submodule.ofFiniteIdele Λ x := by
  intro z hz
  rw [mem_ofFiniteIdele_iff_localBox hΛ]
  exact fun w => h w (tmul_mem_localBox J w hz (one_mem _))

/-- **A stable right ideal is stable locally.** If `γ (B ∩ xΛ̂) ⊆ B ∩ xΛ̂` then `x_w⁻¹ (γ ⊗ 1) x_w ∈ Λ_w`. -/
theorem conj_mem_localBox_of_mul_mem (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) {γ : ℍ[ℚ, a, b]}
    (hγ : ∀ z ∈ Submodule.ofFiniteIdele Λ x, γ * z ∈ Submodule.ofFiniteIdele Λ x) (w : HeightOneSpectrum (𝓞 ℚ)) :
    (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * (γ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
      ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈ Submodule.localBox Λ w := by
  rw [mul_assoc, ← mem_localBox_ofFiniteIdele hΛ]
  exact tmul_one_mul_mem_localBox _ w hγ (unitAt_mem_localBox_ofFiniteIdele hΛ x w)

/-- If `B ∩ yΛ̂ ⊆ B ∩ xΛ̂` then `x_w⁻¹ y_w ∈ Λ_w` at every place. -/
theorem inv_mul_mem_localBox_of_le (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (h : Submodule.ofFiniteIdele Λ y ≤ Submodule.ofFiniteIdele Λ x) (w : HeightOneSpectrum (𝓞 ℚ)) :
    (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈ Submodule.localBox Λ w := by
  rw [← mem_localBox_ofFiniteIdele hΛ]
  exact localBox_mono' w h (unitAt_mem_localBox_ofFiniteIdele hΛ y w)

/-- **A strict inclusion is strict at some place**: if `B ∩ yΛ̂ ⊊ B ∩ xΛ̂` then `y_w⁻¹ x_w ∉ Λ_w` for some `w`. -/
theorem exists_place_of_lt (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hne : Submodule.ofFiniteIdele Λ y ≠ Submodule.ofFiniteIdele Λ x)
    (hle : Submodule.ofFiniteIdele Λ y ≤ Submodule.ofFiniteIdele Λ x) :
    ∃ w : HeightOneSpectrum (𝓞 ℚ), (((unitAt w y)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∉ Submodule.localBox Λ w := by
  by_contra hcon
  push Not at hcon
  apply hne
  refine le_antisymm hle (le_ofFiniteIdele_of_localBox hΛ y fun w z hz => ?_)
  rw [mem_localBox_ofFiniteIdele hΛ] at hz ⊢
  have : (((unitAt w y)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * z =
      ((((unitAt w y)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
        ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) *
      ((((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * z) := by
    rw [mul_assoc, ← mul_assoc ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ), Units.mul_inv, one_mul]
  rw [this]
  exact RH.FLTLaws.localBox_mul_mem (fun _ hx _ hy => hΛ.mul_mem hx hy) (hcon w) hz

end Lattice

end RH.OggTheorem
