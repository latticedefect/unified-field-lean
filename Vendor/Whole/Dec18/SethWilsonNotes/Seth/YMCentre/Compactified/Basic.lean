import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.Cycle

/-!
# Single-Plaquette `EAV` Slice & Weyl Telescoping (`YMCentre/Compactified/Basic.lean`)

**Status:** `[UNREFEREED — solo-driver mode]`
(`T5-F1-LEAN` Part B, `coordination/notes/LATTICE_POLYAKOV_T4.md` §4.B, `< 250` lines).

1. `villain_even`, `villain_periodic_int`, `villain_periodic`, and `eavWeight_cartan`
   (`Proposition E`: `eavWeight b (cartan θ) = villain b θ` for all `b, θ : ℝ` on `SUN 2`).
2. `charCoeff_eq_sub` (`Theorem B`: `charCoeff f n = sliceCoeff f (n - 1) - sliceCoeff f (n + 1)`
   for `1 ≤ n` and `Continuous f`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory intervalIntegral
open scoped Real

/-- Normalized real trace `½ Re Tr U` on `SU(2)`. -/
def halfReTr (U : SUN 2) : ℝ := (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re / 2

/-- Conjugacy class angle `φ(U) = arccos(½ Re Tr U) ∈ [0, π]` on `SU(2)`. -/
def classAngle (U : SUN 2) : ℝ := Real.arccos (halfReTr U)

/-- `2π`-periodized Villain Gaussian weight on `ℝ / 2πℤ`. -/
def villain (b θ : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-(b / 2) * (θ + 2 * π * (k : ℝ)) ^ 2)

/-- Eigen-Angle Villain (`EAV`) single-plaquette weight on `SU(2)` (`Prop E`). -/
def eavWeight (b : ℝ) (U : SUN 2) : ℝ := villain b (classAngle U)

/-- `U(1)` Cartan slice Fourier coefficient `(1 / π) ∫_0^π f(φ) cos(ν φ) dφ`. -/
def sliceCoeff (f : ℝ → ℝ) (ν : ℕ) : ℝ :=
  (1 / π) * ∫ φ in (0 : ℝ)..π, f φ * Real.cos ((ν : ℝ) * φ)

/-- `SU(2)` Weyl character coefficient `(2 / π) ∫_0^π f(φ) sin(n φ) sin φ dφ` (`n = 2j + 1`). -/
def charCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (2 / π) * ∫ φ in (0 : ℝ)..π, f φ * Real.sin ((n : ℝ) * φ) * Real.sin φ

lemma exp_ofReal_mul_I_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Diagonal Cartan matrix `diag(e^{iθ}, e^{-iθ})` lies in `SU(2)`. -/
lemma cartan_mem (θ : ℝ) :
    Matrix.diagonal ![Complex.exp ((θ : ℂ) * Complex.I), Complex.exp (-(θ : ℂ) * Complex.I)] ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
    · rw [← Complex.exp_conj, ← Complex.exp_add]; simp
    · rw [← Complex.exp_conj, ← Complex.exp_add]; simp
  · simp only [Matrix.det_fin_two, Matrix.diagonal_apply, Fin.isValue, one_ne_zero, zero_ne_one,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, ← Complex.exp_add]
    have hzero : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]

/-- Cartan subgroup embedding `θ ↦ diag(e^{iθ}, e^{-iθ}) ∈ SUN 2`. -/
def cartan (θ : ℝ) : SUN 2 := ⟨_, cartan_mem θ⟩

theorem villain_even (b θ : ℝ) : villain b (-θ) = villain b θ := by
  unfold villain; rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_; congr 1
  rw [Equiv.neg_apply, Int.cast_neg]; ring

theorem villain_periodic_int (b θ : ℝ) (m : ℤ) :
    villain b (θ + 2 * π * (m : ℝ)) = villain b θ := by
  unfold villain; rw [← (Equiv.subRight m).tsum_eq]
  refine tsum_congr fun k => ?_; congr 1
  have hk : ((Equiv.subRight m k : ℤ) : ℝ) = (k : ℝ) - (m : ℝ) := by simp [Equiv.subRight]
  rw [hk]; ring

theorem villain_periodic (b θ : ℝ) : villain b (θ + 2 * π) = villain b θ := by
  simpa using villain_periodic_int b θ 1

/-- `Proposition E`: `eavWeight` restricts identically to `villain b θ` on the Cartan slice. -/
theorem eavWeight_cartan (b θ : ℝ) : eavWeight b (cartan θ) = villain b θ := by
  have htr : halfReTr (cartan θ) = Real.cos θ := by
    unfold halfReTr cartan
    have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Matrix.trace_fin_two]
    simp only [Matrix.diagonal_apply_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      hneg, exp_ofReal_mul_I_eq]
    simp [Real.cos_neg, Real.sin_neg]
    exact Complex.cos_ofReal_re θ
  unfold eavWeight classAngle; rw [htr]
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let m : ℤ := ⌊θ / (2 * π)⌋
  let ψ : ℝ := θ - 2 * π * (m : ℝ)
  have hθ_eq : θ = ψ + 2 * π * (m : ℝ) := by dsimp [ψ]; ring
  have hψ_nonneg : 0 ≤ ψ := by
    have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * π))); dsimp [ψ]; linarith
  have hψ_lt : ψ < 2 * π := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * π))); dsimp [ψ]; linarith
  have hcos_θ : Real.cos θ = Real.cos ψ := by
    have hrew : θ = ψ + (m : ℝ) * (2 * π) := by linarith [hθ_eq]
    rw [hrew, Real.cos_add_int_mul_two_pi]
  rw [hcos_θ]
  by_cases hψ_pi : ψ ≤ π
  · rw [Real.arccos_cos hψ_nonneg hψ_pi, hθ_eq, villain_periodic_int]
  · have hψ_gt : π < ψ := lt_of_not_ge hψ_pi
    let φ : ℝ := 2 * π - ψ
    have hcos_ψ : Real.cos ψ = Real.cos φ := by
      have hrew : ψ = -φ + ((1 : ℤ) : ℝ) * (2 * π) := by dsimp [φ]; push_cast; ring
      rw [hrew, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [hcos_ψ, Real.arccos_cos (by dsimp [φ]; linarith) (by dsimp [φ]; linarith)]
    have hφ_vil : villain b φ = villain b ψ := by
      have hrew : φ = -ψ + 2 * π := by dsimp [φ]; ring
      rw [hrew, villain_periodic, villain_even]
    rw [hφ_vil, hθ_eq, villain_periodic_int]

/-- `Theorem B`: Weyl character-to-slice telescoping `ĉ_n = s_{n-1} - s_{n+1}` (`n = 2j + 1 ≥ 1`). -/
theorem charCoeff_eq_sub (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) (hn : 1 ≤ n) :
    charCoeff f n = sliceCoeff f (n - 1) - sliceCoeff f (n + 1) := by
  unfold charCoeff sliceCoeff
  have hint1 : IntervalIntegrable (fun φ => f φ * Real.cos (((n - 1 : ℕ) : ℝ) * φ)) volume 0 π :=
    (hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun φ => f φ * Real.cos (((n + 1 : ℕ) : ℝ) * φ)) volume 0 π :=
    (hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
  have hcongr : (∫ φ in (0 : ℝ)..π,
      (f φ * Real.cos (((n - 1 : ℕ) : ℝ) * φ) - f φ * Real.cos (((n + 1 : ℕ) : ℝ) * φ))) =
      ∫ φ in (0 : ℝ)..π, (2 : ℝ) * (f φ * Real.sin ((n : ℝ) * φ) * Real.sin φ) := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
    have h1 : ((n : ℝ) - 1) * φ = (n : ℝ) * φ - φ := by ring
    have h2 : ((n : ℝ) + 1) * φ = (n : ℝ) * φ + φ := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

end YMCentre.Compactified
