import Vendor.Whole.Jan01.EichlerTrace.PartD3f
import Vendor.Whole.Jan01.EichlerTrace.PartD1

/-!
# Part D3g: local transitivity at a split place

At a finite place `w ∤ p`, with FLT's splitting `φ : B_w ≅ M₂(ℚ_w)`, `Λ_w ↦ M₂(ℤ_w)`
(`IsEichlerOrder.exists_ringEquiv_mem_localBox_iff_of_notMem`): if `x_w⁻¹ ω x_w` and `y_w⁻¹ ω y_w` lie in `Λ_w` and
`ℤ_w[x_w⁻¹ ω x_w]`, `ℤ_w[y_w⁻¹ ω y_w]` are optimal in `Λ_w`, then `y_w = z x_w u` with `z` commuting with `ω` and
`u ∈ Λ_w^×` (`local_trans_split`). Part D1 gives the test vectors (`hasUnitColPair_of_not_scalar`,
`not_scalar_of_optimal`, with the uniformiser `ℓ` of `RH.OggTheorem.div_mem_of_valuation_lt_one`) and the tree's
`RH.OggTheorem.exists_eq_smul_add_smul_mul_mul` the element `α + βH` of `ℚ_w[ω]`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

/-- **Local transitivity at a split place.** -/
theorem local_trans_split {p : ℕ} (hdef : IsDefiniteRamifiedExactlyAt a b p) (Λ : Submodule ℤ ℍ[ℚ, a, b])
    (hΛ : IsMaximalOrder Λ) (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (p : 𝓞 ℚ) ∉ w.asIdeal) (ω : ℍ[ℚ, a, b])
    (xw yw : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ)
    (hx : ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈ Submodule.localBox Λ w)
    (hy : ((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈ Submodule.localBox Λ w)
    (hox : ∀ s t : w.adicCompletion ℚ, (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] t) *
        (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
          (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) ∈ Submodule.localBox Λ w →
      s ∈ w.adicCompletionIntegers ℚ ∧ t ∈ w.adicCompletionIntegers ℚ)
    (hoy : ∀ s t : w.adicCompletion ℚ, (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] t) *
        (((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
          (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) ∈ Submodule.localBox Λ w →
      s ∈ w.adicCompletionIntegers ℚ ∧ t ∈ w.adicCompletionIntegers ℚ) :
    ∃ z : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ,
      (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) =
        (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * z ∧
      ∃ u ∈ Submodule.localBoxUnits Λ w, yw = z * xw * u := by
  classical
  set F := w.adicCompletion ℚ
  set O := w.adicCompletionIntegers ℚ
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have h1w : ((1 : ℕ) : 𝓞 ℚ) ∉ w.asIdeal := by rw [Nat.cast_one]; exact w.asIdeal.ne_top_iff_one.1 w.isPrime.ne_top
  have hE : IsEichlerOrder Λ 1 := ⟨Λ, Λ, hΛ, hΛ, inf_idem _ |>.symm, AddSubgroup.relIndex_self _⟩
  obtain ⟨φ, hφ1, hφΛ⟩ := IsEichlerOrder.exists_ringEquiv_mem_localBox_iff_of_notMem hdef hE w hw h1w
  set X := φ (xw : ℍ[ℚ, a, b] ⊗[ℚ] F)
  set Xi := φ ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F)
  set Y := φ (yw : ℍ[ℚ, a, b] ⊗[ℚ] F)
  set Yi := φ ((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F)
  set H := φ (ω ⊗ₜ[ℚ] (1 : F))
  have hX : Xi * X = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hX' : X * Xi = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hY : Yi * Y = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hY' : Y * Yi = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hMeq : Xi * H * X = φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) * (ω ⊗ₜ[ℚ] (1 : F)) *
      (xw : ℍ[ℚ, a, b] ⊗[ℚ] F)) := by rw [map_mul, map_mul]
  have hM'eq : Yi * H * Y = φ (((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) * (ω ⊗ₜ[ℚ] (1 : F)) *
      (yw : ℍ[ℚ, a, b] ⊗[ℚ] F)) := by rw [map_mul, map_mul]
  have hM : ∀ i j, (Xi * H * X) i j ∈ O := by rw [hMeq]; exact (hφΛ _).1 hx
  have hM' : ∀ i j, (Yi * H * Y) i j ∈ O := by rw [hM'eq]; exact (hφΛ _).1 hy
  have hlin : ∀ (s t : F) (y : ℍ[ℚ, a, b] ⊗[ℚ] F),
      φ ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] t) * y) =
        s • (1 : Matrix (Fin 2) (Fin 2) F) + t • φ y := by
    intro s t y
    rw [map_add, map_mul, hφ1, hφ1, smul_mul_assoc, one_mul]
  have hoptM : ∀ s t : F, (∀ i j, (s • (1 : Matrix (Fin 2) (Fin 2) F) + t • (Xi * H * X)) i j ∈ O) →
      s ∈ O ∧ t ∈ O := by
    intro s t h
    apply hox
    rw [hφΛ, hlin, ← hMeq]
    exact h
  have hoptM' : ∀ s t : F, (∀ i j, (s • (1 : Matrix (Fin 2) (Fin 2) F) + t • (Yi * H * Y)) i j ∈ O) →
      s ∈ O ∧ t ∈ O := by
    intro s t h
    apply hoy
    rw [hφΛ, hlin, ← hM'eq]
    exact h
  -- the uniformiser `ℓ`
  have hℓprime : (RH.OggTheorem.resChar w).Prime := (Rat.HeightOneSpectrum.primesEquiv w).2
  have hℓ0 : ((RH.OggTheorem.resChar w : ℕ) : F) ≠ 0 := by rw [Nat.cast_ne_zero]; exact hℓprime.ne_zero
  have hℓv : O.valuation ((RH.OggTheorem.resChar w : ℕ) : F) < 1 := by
    have := (RH.OggTheorem.valuation_intCast_lt_one_iff w (RH.OggTheorem.resChar w : ℤ)).2 dvd_rfl
    simpa using this
  have hπgen : ∀ x ∈ O, O.valuation x < 1 → ∃ y ∈ O, x = ((RH.OggTheorem.resChar w : ℕ) : F) * y := by
    intro x _ hlt
    refine ⟨x / ((RH.OggTheorem.resChar w : ℕ) : F), RH.OggTheorem.div_mem_of_valuation_lt_one w hlt, ?_⟩
    field_simp
  obtain ⟨wv, hwv, -, hδ⟩ := RH.OggTheorem.hasUnitColPair_of_not_scalar O _ hM
    (RH.OggTheorem.not_scalar_of_optimal O _ hM _ hℓv hℓ0 hπgen hoptM)
  obtain ⟨wv', hwv', -, hδ'⟩ := RH.OggTheorem.hasUnitColPair_of_not_scalar O _ hM'
    (RH.OggTheorem.not_scalar_of_optimal O _ hM' _ hℓv hℓ0 hπgen hoptM')
  obtain ⟨α, β, U, Ui, hU, hUi, hUUi, hUiU, hYeq⟩ :=
    RH.OggTheorem.exists_eq_smul_add_smul_mul_mul O H X Xi Y Yi hX hX' hY hY' wv wv' hwv hwv' hM hM' hδ hδ'
  -- the unit `u = φ⁻¹ U`
  let uw : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ :=
    { val := φ.symm U
      inv := φ.symm Ui
      val_inv := by rw [← map_mul, hUUi, map_one]
      inv_val := by rw [← map_mul, hUiU, map_one] }
  have huw : uw ∈ Submodule.localBoxUnits Λ w :=
    ⟨(hφΛ _).2 (by simpa [uw] using hU), (hφΛ _).2 (by simpa [uw] using hUi)⟩
  refine ⟨yw * uw⁻¹ * xw⁻¹, ?_, uw, huw, by group⟩
  apply φ.injective
  have hz : φ (((yw * uw⁻¹ * xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ)) : ℍ[ℚ, a, b] ⊗[ℚ] F) =
      α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H := by
    simp only [Units.val_mul, map_mul]
    have e1 : φ ((uw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) = Ui := by simp [uw]
    rw [e1]
    change Y * Ui * Xi = _
    rw [hYeq]
    calc (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H) * X * U * Ui * Xi
        = (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H) * (X * (U * Ui) * Xi) := by simp only [mul_assoc]
      _ = _ := by rw [hUUi, mul_one, hX', mul_one]
  rw [map_mul, map_mul, hz]
  change (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H) * H = H * (α • (1 : Matrix (Fin 2) (Fin 2) F) + β • H)
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one]

end RH.EichlerTrace.D3
