import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerLattice
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerIdeal
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerLocal
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerAdic
import Vendor.Whole.Dec15.CdData.LocalDivision
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsEichlerOrder_exists_ringEquiv_mem_localBox_iff_of_notMem
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsMaximalOrder_mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit

/-!
# The key step at a split place

Let `B = ℍ[ℚ, a, b]` be definite and ramified exactly at `p`, `Λ` a maximal order, `Θ ∈ B` the image of the generator `θ`
of `𝒪_K`, `K = ℚ(√−p)` (`Root.theta`), and `w` a finite place with residue characteristic `ℓ ≠ p`.

* `Root.theta_tmul_ne`: `Θ ⊗ 1` is not in `1 ⊗ ℚ_w`, so its image in `M₂(ℚ_w)` is not scalar and has the trace `t` and
  determinant `n` of `θ`.
* `Root.key_split_place`: for finite ideles `x, y` with `x_w⁻¹ Θ x_w, y_w⁻¹ Θ y_w ∈ Λ_w`, `x_w⁻¹ y_w ∈ Λ_w` and
  `y_w⁻¹ x_w ∉ Λ_w`, there are integers `c, d` with `ℓ ∣ c² + tcd + nd²` such that `y_w Λ_w ⊆ (c + dΘ) x_w Λ_w + ℓ x_w Λ_w`
  and `x_w` is not in the right-hand side.

On the proof path: the Deuring–Eichler count (`DeuringEichler.lean`) peels off one prime ideal `(c + dθ, ℓ)` of `𝒪_K` at
a time from an inclusion of `𝒪_K`-stable right ideals.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Matrix
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.OggTheorem

variable {a b : ℚ} {p : ℕ}

namespace Root

variable (R : Root a b p)

section Theta

variable [Fact p.Prime] [Fact (p % 4 = 1 ∨ p % 4 = 3)]

/-- **`Θ` is not rational.** -/
theorem theta_not_rat : ¬ (R.theta.imI = 0 ∧ R.theta.imJ = 0 ∧ R.theta.imK = 0) := by
  rintro ⟨h1, h2, h3⟩
  have hsq := R.theta_mul_self Fact.out
  have hre := congrArg QuaternionAlgebra.re hsq
  simp only [QuaternionAlgebra.re_mul, h1, h2, h3, mul_zero, add_zero, sub_zero, QuaternionAlgebra.re_add,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one, smul_eq_mul, mul_one] at hre
  exact qfield_fact p (Fact.out : p.Prime).pos Fact.out R.theta.re (by rw [pow_two]; linarith)

/-- **`Θ ⊗ 1` is not central**: it is not `1 ⊗ c`. -/
theorem theta_tmul_ne (K : Type*) [Field K] [Algebra ℚ K] (c : K) :
    R.theta ⊗ₜ[ℚ] (1 : K) ≠ (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c := by
  intro h
  have := congrArg (RH.CdData.toLocal K a b) h
  rw [RH.CdData.toLocal_tmul, RH.CdData.toLocal_tmul] at this
  have hi := congrArg QuaternionAlgebra.imI this
  have hj := congrArg QuaternionAlgebra.imJ this
  have hk := congrArg QuaternionAlgebra.imK this
  simp only [mul_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, map_zero,
    zero_mul] at hi hj hk
  apply R.theta_not_rat
  exact ⟨(algebraMap ℚ K).injective (by rw [hi, map_zero]), (algebraMap ℚ K).injective (by rw [hj, map_zero]),
    (algebraMap ℚ K).injective (by rw [hk, map_zero])⟩

/-- `(q • z) ⊗ 1 = (1 ⊗ q) (z ⊗ 1)` for `q ∈ ℚ`. -/
theorem smul_tmul_one (K : Type*) [Field K] [Algebra ℚ K] (q : ℚ) (z : ℍ[ℚ, a, b]) :
    (q • z) ⊗ₜ[ℚ] (1 : K) = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ K q)) * (z ⊗ₜ[ℚ] (1 : K)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]

/-- `Θ² = tΘ − n` in `B ⊗ K`. -/
theorem theta_tmul_sq (K : Type*) [Field K] [Algebra ℚ K] :
    (R.theta ⊗ₜ[ℚ] (1 : K)) * (R.theta ⊗ₜ[ℚ] (1 : K)) =
      ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ K (qt p))) * (R.theta ⊗ₜ[ℚ] (1 : K)) -
        (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ K (qn p)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, R.theta_mul_self Fact.out, TensorProduct.add_tmul,
    smul_tmul_one, smul_tmul_one, ← Algebra.TensorProduct.one_def, mul_one, map_neg,
    show ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (-(algebraMap ℚ K (qn p : ℚ)))) = -((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ K (qn p : ℚ)))
      from TensorProduct.tmul_neg _ _]
  push_cast
  abel

end Theta

section Split

variable [hpf : Fact p.Prime] [Fact (p % 4 = 1 ∨ p % 4 = 3)]
variable {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hdef : IsDefiniteRamifiedExactlyAt a b p) (hΛ : IsMaximalOrder Λ)

/-- A maximal order is an Eichler order of level `1`. -/
theorem isEichlerOrder_one (hΛ : IsMaximalOrder Λ) : IsEichlerOrder Λ 1 :=
  ⟨Λ, Λ, hΛ, hΛ, inf_idem _ |>.symm, AddSubgroup.relIndex_self _⟩

/-- The image of `c + dΘ` in `B ⊗ ℚ_w`. -/
theorem add_mul_theta_tmul (K : Type*) [Field K] [Algebra ℚ K] (c d : ℤ) :
    (((c : ℍ[ℚ, a, b]) + d * R.theta) ⊗ₜ[ℚ] (1 : K)) =
      (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (c : K) + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (d : K)) * (R.theta ⊗ₜ[ℚ] (1 : K)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.add_tmul]
  congr 1
  · rw [show (c : ℍ[ℚ, a, b]) = (c : ℚ) • (1 : ℍ[ℚ, a, b]) by rw [Int.cast_smul_eq_zsmul, zsmul_one],
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    simp
  · rw [show (d : ℍ[ℚ, a, b]) * R.theta = (d : ℚ) • R.theta by rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul],
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    simp

include hdef hΛ in
/-- **The key step at a split place.** -/
theorem key_split_place (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (p : 𝓞 ℚ) ∉ w.asIdeal)
    (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hax : (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      (R.theta ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
        ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
      Submodule.localBox Λ w)
    (hay : (((unitAt w y)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      (R.theta ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
        ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
      Submodule.localBox Λ w)
    (hle : (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
      Submodule.localBox Λ w)
    (hne : (((unitAt w y)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∉
      Submodule.localBox Λ w) :
    ∃ c d : ℤ, (resChar w : ℤ) ∣ c ^ 2 + (qt p : ℤ) * c * d + (qn p : ℤ) * d ^ 2 ∧
      (∀ l ∈ Submodule.localBox Λ w, ∃ l₁ ∈ Submodule.localBox Λ w, ∃ l₂ ∈ Submodule.localBox Λ w,
        ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l =
          (((c : ℍ[ℚ, a, b]) + d * R.theta) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
            ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₁ +
          (resChar w : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
            (((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₂)) ∧
      ¬ ∃ l₁ ∈ Submodule.localBox Λ w, ∃ l₂ ∈ Submodule.localBox Λ w,
        ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
          (((c : ℍ[ℚ, a, b]) + d * R.theta) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
            ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₁ +
          (resChar w : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
            (((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₂) := by
  classical
  set F := w.adicCompletion ℚ
  set O := w.adicCompletionIntegers ℚ
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have h1w : ((1 : ℕ) : 𝓞 ℚ) ∉ w.asIdeal := by rw [Nat.cast_one]; exact w.asIdeal.ne_top_iff_one.1 w.isPrime.ne_top
  obtain ⟨φ, hφ1, hφΛ⟩ := IsEichlerOrder.exists_ringEquiv_mem_localBox_iff_of_notMem hdef (isEichlerOrder_one hΛ) w hw h1w
  set xw : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ := unitAt w x
  set yw : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ := unitAt w y
  set X := φ (xw : ℍ[ℚ, a, b] ⊗[ℚ] F)
  set Xi := φ ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F)
  set Y := φ (yw : ℍ[ℚ, a, b] ⊗[ℚ] F)
  set Yi := φ ((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F)
  set H := φ (R.theta ⊗ₜ[ℚ] (1 : F))
  have hX : Xi * X = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hX' : X * Xi = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hY : Yi * Y = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hY' : Y * Yi = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hφc : ∀ q : ℚ, φ ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ F q)) = (algebraMap ℚ F q) • (1 : Matrix (Fin 2) (Fin 2) F) :=
    fun q => hφ1 _
  have hH2 : H * H = ((qt p : ℕ) : F) • H - ((qn p : ℕ) : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [← map_mul, R.theta_tmul_sq F, map_sub, map_mul, hφc, hφc, smul_mul_assoc, one_mul]
    simp [H]
  have hHns : ∀ c : F, H ≠ c • 1 := by
    intro c hc
    apply R.theta_tmul_ne F c
    apply φ.injective
    rw [hφ1]; exact hc
  -- the conjugates of `Θ`
  have hconj : ∀ (Z Zi : Matrix (Fin 2) (Fin 2) F), Zi * Z = 1 → Z * Zi = 1 →
      (Zi * H * Z) * (Zi * H * Z) = ((qt p : ℕ) : F) • (Zi * H * Z) - ((qn p : ℕ) : F) • 1 ∧
      ∀ c : F, Zi * H * Z ≠ c • 1 := by
    intro Z Zi hZ hZ'
    refine ⟨?_, ?_⟩
    · calc (Zi * H * Z) * (Zi * H * Z) = Zi * (H * H) * Z := by
            simp only [mul_assoc]; rw [← mul_assoc Z Zi, hZ', one_mul]
        _ = _ := by rw [hH2, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
              mul_one, hZ]
    · intro c hc
      apply hHns c
      calc H = Z * (Zi * H * Z) * Zi := by simp only [← mul_assoc]; rw [hZ', one_mul, mul_assoc, hZ', mul_one]
        _ = c • 1 := by rw [hc, mul_smul_comm, mul_one, smul_mul_assoc, hZ']
  obtain ⟨hMsq, hMns⟩ := hconj X Xi hX hX'
  obtain ⟨hM'sq, hM'ns⟩ := hconj Y Yi hY hY'
  obtain ⟨htr, hdet⟩ := trace_det_of_sq _ _ _ hMsq hMns
  obtain ⟨htr', hdet'⟩ := trace_det_of_sq _ _ _ hM'sq hM'ns
  have hMeq : Xi * H * X = φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) * (R.theta ⊗ₜ[ℚ] (1 : F)) *
      (xw : ℍ[ℚ, a, b] ⊗[ℚ] F)) := by rw [map_mul, map_mul]
  have hM'eq : Yi * H * Y = φ (((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) * (R.theta ⊗ₜ[ℚ] (1 : F)) *
      (yw : ℍ[ℚ, a, b] ⊗[ℚ] F)) := by rw [map_mul, map_mul]
  have hM : IsIntMat O (Xi * H * X) := by rw [hMeq]; exact (hφΛ _).1 hax
  have hM' : IsIntMat O (Yi * H * Y) := by rw [hM'eq]; exact (hφΛ _).1 hay
  have hle' : IsIntMat O (Xi * Y) := by rw [← map_mul]; exact (hφΛ _).1 hle
  have hne' : ¬ IsIntMat O (Yi * X) := by rw [← map_mul]; exact fun h => hne ((hφΛ _).2 h)
  -- the residue characteristic
  have hℓprime : (resChar w).Prime := (Rat.HeightOneSpectrum.primesEquiv w).2
  have hℓp : ¬ resChar w ∣ p := fun hd => hw ((natCast_mem_asIdeal_iff w p).2 hd)
  -- the test vectors
  have hunit : ∀ (Z Zi : Matrix (Fin 2) (Fin 2) F), Zi * Z = 1 → Z * Zi = 1 → IsIntMat O (Zi * H * Z) →
      (Zi * H * Z) 0 0 + (Zi * H * Z) 1 1 = ((qt p : ℕ) : F) → (Zi * H * Z).det = ((qn p : ℕ) : F) →
      HasUnitColPair O (Zi * H * Z) := by
    intro Z Zi _ _ hZM htrZ hdetZ
    by_cases h2 : resChar w = 2 ∧ p % 4 ≠ 3
    · -- the place `2` with `p ≡ 1 mod 4`
      have hp1 : p % 4 = 1 := (Fact.out : p % 4 = 1 ∨ p % 4 = 3).resolve_right h2.2
      have hqt : ((qt p : ℕ) : F) = 0 := by simp [qt, h2.2]
      have hqn : ((qn p : ℕ) : F) = (p : F) := by simp [qn, h2.2]
      have hv2 : O.valuation (2 : F) < 1 := by
        have := (valuation_intCast_lt_one_iff w 2).2 (by rw [h2.1]; norm_num)
        simpa using this
      have hres2 : ∀ z ∈ O, O.valuation z < 1 ∨ O.valuation (z - 1) < 1 :=
        fun z hz => valuation_lt_one_or_sub_one_lt_one w h2.1 hz
      have hdiv2 : ∀ z ∈ O, O.valuation z < 1 → z / 2 ∈ O := by
        intro z hz hlt
        have := div_mem_of_valuation_lt_one w hlt
        rwa [h2.1, Nat.cast_ofNat] at this
      have hpv : O.valuation (p : F) = 1 := by
        rw [valuation_natCast_eq_one_iff, h2.1]
        intro hd
        have := hpf.out.eq_one_or_self_of_dvd 2 hd
        omega
      have hp2 : O.valuation (((p : F) + 1) / 2) = 1 := by
        have h4 : 2 * ((p + 1) / 2) = p + 1 := Nat.mul_div_cancel' (by omega)
        have : ((p : F) + 1) / 2 = (((p + 1) / 2 : ℕ) : F) := by
          rw [div_eq_iff two_ne_zero]
          have h5 : ((2 * ((p + 1) / 2) : ℕ) : F) = ((p + 1 : ℕ) : F) := by rw [h4]
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h5
          linear_combination -h5
        rw [this, valuation_natCast_eq_one_iff, h2.1]
        omega
      exact hasUnitColPair_two_of_one_mod_four O two_ne_zero hv2 hres2 hdiv2 (p : F) hpv hp2 _ hZM
        (by rw [htrZ, hqt]) (by rw [Matrix.det_fin_two] at hdetZ; rw [hdetZ, hqn])
    · -- the discriminant is a unit
      refine hasUnitColPair_of_disc O ((qt p : ℕ) : F) ((qn p : ℕ) : F) ?_ _ hZM htrZ
        (by rw [Matrix.det_fin_two] at hdetZ; exact hdetZ)
      by_cases h3 : p % 4 = 3
      · have hqt : ((qt p : ℕ) : F) = 1 := by simp [qt, h3]
        have h4 : 4 * ((p + 1) / 4) = p + 1 := Nat.mul_div_cancel' (by omega)
        have hqn : 4 * ((qn p : ℕ) : F) = (p : F) + 1 := by
          have h5 : ((4 * ((p + 1) / 4) : ℕ) : F) = ((p + 1 : ℕ) : F) := by rw [h4]
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h5
          simp only [qn, h3, if_true]
          exact h5
        have hd : ((qt p : ℕ) : F) ^ 2 - 4 * ((qn p : ℕ) : F) = -(p : F) := by
          rw [hqt, hqn]; ring
        rw [hd, Valuation.map_neg, valuation_natCast_eq_one_iff]
        exact hℓp
      · have hqt : ((qt p : ℕ) : F) = 0 := by simp [qt, h3]
        have hqn : ((qn p : ℕ) : F) = (p : F) := by simp [qn, h3]
        have hd : ((qt p : ℕ) : F) ^ 2 - 4 * ((qn p : ℕ) : F) = -((4 * p : ℕ) : F) := by
          rw [hqt, hqn, Nat.cast_mul, Nat.cast_ofNat]; ring
        rw [hd, Valuation.map_neg, valuation_natCast_eq_one_iff]
        have hℓ2 : resChar w ≠ 2 := fun h => h2 ⟨h, h3⟩
        have hcop : Nat.Coprime (resChar w) 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hℓprime Nat.prime_two).2 hℓ2)
        exact fun hdv => hℓp (hcop.dvd_of_dvd_mul_left hdv)
  have hw1 := hunit X Xi hX hX' hM htr hdet
  have hw2 := hunit Y Yi hY hY' hM' htr' hdet'
  have hℓ0 : ((resChar w : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact hℓprime.ne_zero
  have hℓv : O.valuation ((resChar w : ℕ) : F) < 1 := by
    have := (valuation_intCast_lt_one_iff w (resChar w : ℤ)).2 dvd_rfl
    simpa using this
  have hdivℓ : ∀ z ∈ O, O.valuation z < 1 → z / ((resChar w : ℕ) : F) ∈ O :=
    fun z _ hlt => div_mem_of_valuation_lt_one w hlt
  have hresℓ : ∀ z ∈ O, ∃ m : ℤ, O.valuation (z - m) < 1 := fun z hz => exists_int_valuation_sub_lt_one w hz
  obtain ⟨c, d, hN, h1, h2⟩ := key_split O ((resChar w : ℕ) : F) hℓ0 hℓv hdivℓ hresℓ H X Xi Y Yi hX hX' hY hY'
    (qt p : ℤ) (qn p : ℤ) (by rw [htr]; push_cast; rfl) (by rw [hdet]; push_cast; rfl) hM hM' hw1 hw2 hle' hne'
  have hφK : φ ((((c : ℍ[ℚ, a, b]) + d * R.theta) ⊗ₜ[ℚ] (1 : F))) = (c : F) • (1 : Matrix (Fin 2) (Fin 2) F) + (d : F) • H := by
    rw [R.add_mul_theta_tmul F, map_add, map_mul, hφ1, hφ1, smul_mul_assoc, one_mul]
  have hφℓ : φ ((resChar w : ℍ[ℚ, a, b] ⊗[ℚ] F)) = ((resChar w : ℕ) : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [map_natCast, Nat.cast_smul_eq_nsmul, nsmul_one]
  refine ⟨c, d, ?_, ?_, ?_⟩
  · have := (valuation_intCast_lt_one_iff w _).1 hN
    exact_mod_cast this
  · intro l hl
    obtain ⟨A₁, A₂, hA₁, hA₂, hYA⟩ := h1 (φ l) ((hφΛ l).1 hl)
    refine ⟨φ.symm A₁, (hφΛ _).2 (by rwa [RingEquiv.apply_symm_apply]), φ.symm A₂,
      (hφΛ _).2 (by rwa [RingEquiv.apply_symm_apply]), φ.injective ?_⟩
    rw [map_mul, hYA, map_add, map_mul, map_mul, map_mul, map_mul, hφK, hφℓ, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply, smul_mul_assoc, one_mul]
  · rintro ⟨l₁, hl₁, l₂, hl₂, heq⟩
    apply h2
    refine ⟨φ l₁, φ l₂, (hφΛ _).1 hl₁, (hφΛ _).1 hl₂, ?_⟩
    have := congrArg φ heq
    rw [map_add, map_mul, map_mul, map_mul, map_mul, hφK, hφℓ, smul_mul_assoc, one_mul] at this
    exact this

end Split

section Ramified

open Rat.HeightOneSpectrum Tr

variable [hpf : Fact p.Prime]

omit [Fact p.Prime] in
/-- `ω² = −p` gives `nrd ω = p`. -/
theorem nrd_of_sq (hp : 0 < p) (ω' : ℍ[ℚ, a, b]) (hsq : ω' * ω' = -(p : ℍ[ℚ, a, b])) :
    QuaternionAlgebra.nrd ω' = p := by
  obtain ⟨r, x, y, z⟩ := ω'
  have h0 := congrArg QuaternionAlgebra.re hsq
  have h1 := congrArg QuaternionAlgebra.imI hsq
  have h2 := congrArg QuaternionAlgebra.imJ hsq
  have h3 := congrArg QuaternionAlgebra.imK hsq
  simp only [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
    QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, QuaternionAlgebra.re_natCast,
    QuaternionAlgebra.imI_natCast, QuaternionAlgebra.imJ_natCast, QuaternionAlgebra.imK_natCast] at h0 h1 h2 h3
  rw [QuaternionAlgebra.nrd_mk]
  by_cases hr : r = 0
  · subst hr
    nlinarith
  · have hx : x = 0 := by
      have : 2 * r * x = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : r = 0) hr
      · exact h
    have hy : y = 0 := by
      have : 2 * r * y = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : r = 0) hr
      · exact h
    have hz : z = 0 := by
      have : 2 * r * z = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : r = 0) hr
      · exact h
    subst hx hy hz
    have : r * r = -(p : ℚ) := by linarith
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
    nlinarith [mul_self_nonneg r]

/-- `nrd ω = p`. -/
theorem nrd_root : QuaternionAlgebra.nrd R.root = p := nrd_of_sq hpf.out.pos R.root R.sq

/-- **The key step at the ramified place.** If `x_p⁻¹ y_p ∈ Λ_p` but `y_p⁻¹ x_p ∉ Λ_p`, then
`y_p Λ_p ⊆ ω x_p Λ_p`, and `x_p ∉ ω x_p Λ_p + p x_p Λ_p`: `Λ_p` is the valuation ring of the norm, and `nrd ω = p`. -/
theorem key_ram_place {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (hΛ : IsMaximalOrder Λ) (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (p : 𝓞 ℚ) ∈ w.asIdeal)
    (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hle : (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
      Submodule.localBox Λ w)
    (hne : (((unitAt w y)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∉
      Submodule.localBox Λ w) :
    (∀ l ∈ Submodule.localBox Λ w, ∃ l₁ ∈ Submodule.localBox Λ w,
        ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l =
          (R.root ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
            ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₁) ∧
      ¬ ∃ l₁ ∈ Submodule.localBox Λ w, ∃ l₂ ∈ Submodule.localBox Λ w,
        ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
          (R.root ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
            ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₁ +
          (p : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
            (((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₂) := by
  classical
  set K := w.adicCompletion ℚ
  have hpv : (primesEquiv (R := 𝓞 ℚ) w : ℕ) = p := by
    have := (natCast_mem_asIdeal_iff w p).1 hw
    exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator w) hpf.out).1 this
  have hdiv : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] K, z ≠ 0 → IsUnit z := (hdef.2.2 w).mpr hw
  obtain ⟨φ, -, hφ⟩ := QuaternionAlgebra.exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv
    (R := ℚ) (S := K) (c₁ := a) (c₂ := (0 : ℚ)) (c₃ := b) (d₁ := algebraMap ℚ K a) (d₂ := (0 : K))
    (d₃ := algebraMap ℚ K b) rfl (map_zero _) rfl
    (AlgEquiv.refl : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b] ≃ₐ[K] ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b])
  have hφ' : ∀ (z : ℍ[ℚ, a, b]) (r : K),
      φ (z ⊗ₜ[ℚ] r) = r • (⟨algebraMap ℚ K z.re, algebraMap ℚ K z.imI, algebraMap ℚ K z.imJ, algebraMap ℚ K z.imK⟩ :
        ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) := by
    intro z r; rw [hφ]; rfl
  have hΛv : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] K, z ∈ Submodule.localBox Λ w ↔ N w φ z ≤ 1 := by
    intro z
    rw [QuaternionAlgebra.IsMaximalOrder.mem_localBox_iff_nrd_mem_adicCompletionIntegers_of_forall_isUnit hΛ w hdiv
        φ hφ' z, ← eK_mem_iff, ← nrd_Θ]
    rfl
  set xw : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ := unitAt w x
  set yw : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ := unitAt w y
  have hP1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpf.out.one_lt
  have hpvR : ((primesEquiv (R := 𝓞 ℚ) w : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast hpv
  have hNω : N w φ (R.root ⊗ₜ[ℚ] (1 : K)) = (p : ℝ)⁻¹ := by
    rw [N_tmul_one w φ hφ', R.nrd_root, ← hpvR]
    have : (((p : ℚ)) : ℚ_[(primesEquiv (R := 𝓞 ℚ) w : ℕ)]) =
        ((primesEquiv (R := 𝓞 ℚ) w : ℕ) : ℚ_[(primesEquiv (R := 𝓞 ℚ) w : ℕ)]) := by
      rw [Rat.cast_natCast]; exact_mod_cast hpv.symm
    rw [this, Padic.norm_p]
  have hNconj : ∀ (u : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) (z : ℍ[ℚ, a, b] ⊗[ℚ] K),
      N w φ (((u⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * z * (u : ℍ[ℚ, a, b] ⊗[ℚ] K)) = N w φ z := by
    intro u z
    have h := N_val_mul_N_inv w φ u
    rw [N_mul, N_mul]
    calc N w φ (((u⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K)) * N w φ z * N w φ (u : ℍ[ℚ, a, b] ⊗[ℚ] K) =
          N w φ z * (N w φ (u : ℍ[ℚ, a, b] ⊗[ℚ] K) * N w φ (((u⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K))) := by
          ring
      _ = N w φ z := by rw [h, mul_one]
  -- `N(x⁻¹ y) < 1`, hence `≤ p⁻¹`
  have hN1 : N w φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K)) ≤ 1 :=
    (hΛv _).1 hle
  have hN2 : 1 < N w φ (((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] K)) :=
    lt_of_not_ge fun h => hne ((hΛv _).2 h)
  have hprod : N w φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K)) *
      N w φ (((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] K)) = 1 := by
    rw [← N_mul]
    have : ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K) *
        (((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] K)) = 1 := by
      rw [mul_assoc, ← mul_assoc (yw : ℍ[ℚ, a, b] ⊗[ℚ] K), Units.mul_inv, one_mul, Units.inv_mul]
    rw [this, N_one]
  have hN3 : N w φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K)) < 1 := by
    by_contra h
    push Not at h
    have : 1 * 1 < N w φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K)) *
        N w φ (((yw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] K)) :=
      mul_lt_mul' h hN2 zero_le_one (lt_of_lt_of_le zero_lt_one h)
    rw [hprod] at this
    norm_num at this
  have hN4 : N w φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K)) ≤ (p : ℝ)⁻¹ := by
    set u : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ := xw⁻¹ * yw
    have hu : ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K) =
        (u : ℍ[ℚ, a, b] ⊗[ℚ] K) := by rw [Units.val_mul]
    rw [hu] at hN3 ⊢
    have hne0 := N_unit_ne_zero w φ u
    unfold N at hN3 hne0 ⊢
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (nrd (Θ w φ (u : ℍ[ℚ, a, b] ⊗[ℚ] K))) (-1 : ℤ)).2
      (by simpa using hN3)
    rw [_root_.zpow_neg_one, hpvR] at this
    exact this
  -- the inverse of `ω` in `B`
  set ωi : ℍ[ℚ, a, b] := -((p : ℚ)⁻¹) • R.root with hωi
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpf.out.ne_zero
  have hωωi : (R.root ⊗ₜ[ℚ] (1 : K)) * (ωi ⊗ₜ[ℚ] (1 : K)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hωi, mul_smul_comm, R.sq, Algebra.TensorProduct.one_def]
    congr 1
    rw [smul_neg, neg_smul, neg_neg, Root.natCast_eq_smul_one, smul_smul, inv_mul_cancel₀ hp0, one_smul]
  have hNωi : N w φ (ωi ⊗ₜ[ℚ] (1 : K)) = (p : ℝ) := by
    have h := congrArg (N w φ) hωωi
    rw [N_mul, N_one, hNω] at h
    have hP0 : (p : ℝ) ≠ 0 := by positivity
    field_simp at h
    linarith
  refine ⟨?_, ?_⟩
  · intro l hl
    refine ⟨((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (ωi ⊗ₜ[ℚ] (1 : K)) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K) * l,
      (hΛv _).2 ?_, ?_⟩
    · have heq : ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (ωi ⊗ₜ[ℚ] (1 : K)) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K) * l =
          (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (ωi ⊗ₜ[ℚ] (1 : K)) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] K)) *
            ((((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K)) * l) := by
        simp only [mul_assoc]; rw [Units.mul_inv_cancel_left]
      rw [heq, N_mul, hNconj, N_mul, hNωi]
      have hl1 := (hΛv l).1 hl
      have hn0 := N_nonneg w φ l
      have hn1 := N_nonneg w φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K))
      calc (p : ℝ) * (N w φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (yw : ℍ[ℚ, a, b] ⊗[ℚ] K)) *
            N w φ l) ≤ (p : ℝ) * ((p : ℝ)⁻¹ * 1) := by gcongr
        _ = 1 := by field_simp
    · simp only [← mul_assoc]
      rw [mul_assoc (R.root ⊗ₜ[ℚ] (1 : K)), Units.mul_inv, mul_one, hωωi, one_mul]
  · rintro ⟨l₁, hl₁, l₂, hl₂, heq⟩
    set m := ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * (R.root ⊗ₜ[ℚ] (1 : K)) *
      (xw : ℍ[ℚ, a, b] ⊗[ℚ] K) with hm
    have hNm : N w φ m = (p : ℝ)⁻¹ := by rw [hm, hNconj, hNω]
    have hmΛ : m ∈ Submodule.localBox Λ w := (hΛv m).2 (by rw [hNm]; exact inv_le_one_of_one_le₀ hP1.le)
    have hωω : (R.root ⊗ₜ[ℚ] (1 : K)) * ((-R.root) ⊗ₜ[ℚ] (1 : K)) = (p : ℍ[ℚ, a, b] ⊗[ℚ] K) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_neg, R.sq, neg_neg]
      exact (map_natCast (Algebra.TensorProduct.includeLeftRingHom (R := ℚ) (A := ℍ[ℚ, a, b]) (B := K)) p)
    set m' := ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * ((-R.root) ⊗ₜ[ℚ] (1 : K)) *
      (xw : ℍ[ℚ, a, b] ⊗[ℚ] K) with hm'
    have hmm : m * m' = (p : ℍ[ℚ, a, b] ⊗[ℚ] K) := by
      calc m * m' = ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) *
            ((R.root ⊗ₜ[ℚ] (1 : K)) * ((-R.root) ⊗ₜ[ℚ] (1 : K))) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] K) := by
            rw [hm, hm']; simp only [mul_assoc, Units.mul_inv_cancel_left]
        _ = (p : ℍ[ℚ, a, b] ⊗[ℚ] K) := by
            rw [hωω, (Nat.cast_commute p _).eq.symm, mul_assoc, Units.inv_mul, mul_one]
    have hNm' : N w φ m' = (p : ℝ)⁻¹ := by
      rw [hm', hNconj, N_tmul_one w φ hφ', QuaternionAlgebra.nrd_neg, ← N_tmul_one w φ hφ', hNω]
    have hm'Λ : m' ∈ Submodule.localBox Λ w := (hΛv m').2 (by rw [hNm']; exact inv_le_one_of_one_le₀ hP1.le)
    have h1 : (1 : ℍ[ℚ, a, b] ⊗[ℚ] K) = m * (l₁ + m' * l₂) := by
      have := congrArg (fun z => ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] K)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] K) * z) heq
      simp only [Units.inv_mul] at this
      rw [this, mul_add, mul_add, ← mul_assoc m m', hmm, hm]
      congr 1
      · simp only [mul_assoc]
      · rw [← mul_assoc, (Nat.cast_commute p _).eq.symm, mul_assoc, Units.inv_mul_cancel_left]
    have hsub : l₁ + m' * l₂ ∈ Submodule.localBox Λ w :=
      add_mem hl₁ (RH.FLTLaws.localBox_mul_mem (fun _ hx _ hy => hΛ.isOrder.mul_mem hx hy) hm'Λ hl₂)
    have h2 := congrArg (N w φ) h1
    rw [N_one, N_mul, hNm] at h2
    have h3 := (hΛv _).1 hsub
    have : (1 : ℝ) ≤ (p : ℝ)⁻¹ := by
      rw [h2]
      calc (p : ℝ)⁻¹ * N w φ (l₁ + m' * l₂) ≤ (p : ℝ)⁻¹ * 1 := by gcongr
        _ = (p : ℝ)⁻¹ := mul_one _
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP1
    linarith

end Ramified

end Root

end RH.OggTheorem
