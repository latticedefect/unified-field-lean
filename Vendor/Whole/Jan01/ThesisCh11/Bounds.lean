import Mathlib
import Vendor.Whole.Dec30.MeasurementFrobenius.GoldenBell
import Vendor.Whole.Jan01.ThesisCh11.Bell

/-!
# Thesis chapter 11 (September text), §11.2.2b, §11.5.4, §11.9: the Bell bound at every `ℓ`, the Born projector rule, the joins

Work list `dag/plans/2027-01-01_thesis_ch11_lean_todo.md`, items 31, 125, 126, 233–236.

* **Tsirelson in every matrix algebra** (`tsirelson_matrix`, from Mathlib's `tsirelson_inequality` with the Loewner order on
  `Matrix n n ℂ`): `A₀B₀ + A₀B₁ + A₁B₀ − A₁B₁ ≤ 2√2` for every CHSH tuple, so `⟨ψ|S|ψ⟩ ≤ 2√2|ψ|²` (`chsh_expectation_le`).
* **The `ℓ = 3` Bell bound, settled** (`open:bell-ell-3-experiment`). The Ramanujan value `2√ℓ` equals Tsirelson's `2√2` only at
  `ℓ = 2` (`ramanujan_eq_tsirelson_iff`); for `ℓ > 2` no two-party Boolean correlation in any finite-dimensional quantum system
  reaches it (`ell_not_chsh`). So `2√3` is not a CHSH bound of any quantum scenario; the coincidence "Bell = Deligne" is a
  statement about `ℓ = 2` alone, where the golden qubit attains it (`RH.MeasurementFrobenius.chsh_golden`, `Bell.chsh_golden`).
* **The Born projector rule for a linear measure** (§11.2.2b, receipt 185). Every `ℂ`-linear `μ` on `Matrix n n ℂ` is
  `μ(X) = tr(ρX)` with `ρᵢⱼ = μ(E_ji)` (`trace_form`); on rank-one projectors `μ(|v⟩⟨v|) = ⟨v|ρ|v⟩` (`born_quadratic`), so a measure
  non-negative on them has `ρ ⪰ 0` in the sense of its quadratic form, `μ(I) = tr ρ`; and for a pure preparation `ρ = |ψ⟩⟨ψ|`,
  `μ(|m⟩⟨m|) = |⟨m|ψ⟩|²` (`born_pure`). This is Gleason's conclusion once the measure is linear; Gleason's theorem is what makes an
  additive, noncontextual measure linear in dimension `≥ 3` (Gleason 1957, cited, not ported).
* **Joins.** This chapter's `Bell` is the tree's `MeasurementFrobenius.GoldenBell` of 2026-12-30: the same matrices
  (`golden_same`: `√5Z_g = gM`, `√5X_g = gN`, `J = gJ`) and `5 gH = H_sync` (`sync_same`).
-/

set_option autoImplicit false

namespace RH.ThesisCh11.Bounds

open Matrix
open scoped MatrixOrder ComplexOrder

section Tsirelson

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Tsirelson's bound in `Matrix n n ℂ`.** -/
theorem tsirelson_matrix (A₀ A₁ B₀ B₁ : Matrix n n ℂ) (T : IsCHSHTuple A₀ A₁ B₀ B₁) :
    A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ ≤ (2 * √2 : ℝ) • (1 : Matrix n n ℂ) := by
  have h := tsirelson_inequality A₀ A₁ B₀ B₁ T
  have e : (√2 : ℝ) ^ 3 = 2 * √2 := by
    rw [pow_succ, sq, Real.mul_self_sqrt (by norm_num)]
  rwa [e] at h

/-- **Every state's CHSH value is at most `2√2`**: `Re⟨ψ|S|ψ⟩ ≤ 2√2 Re⟨ψ|ψ⟩`. -/
theorem chsh_expectation_le (A₀ A₁ B₀ B₁ : Matrix n n ℂ) (T : IsCHSHTuple A₀ A₁ B₀ B₁) (ψ : n → ℂ) :
    (star ψ ⬝ᵥ ((A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) *ᵥ ψ)).re ≤ 2 * √2 * (star ψ ⬝ᵥ ψ).re := by
  have hps := Matrix.le_iff.mp (tsirelson_matrix A₀ A₁ B₀ B₁ T)
  have h0 := hps.dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul] at h0
  have := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at this
  linarith

/-- **`2√ℓ` is a Bell value only at `ℓ = 2`.** -/
theorem ramanujan_eq_tsirelson_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 2 * √ℓ = 2 * √2 ↔ ℓ = 2 := by
  constructor
  · intro h
    have h' : √ℓ = √2 := by linarith
    have := congrArg (· ^ 2) h'
    simpa [Real.sq_sqrt hℓ] using this
  · rintro rfl; rfl

/-- **The `ℓ = 3` bound is out of reach**: for `ℓ > 2`, every CHSH tuple in every `Matrix n n ℂ` and every unit state has CHSH
value strictly below `2√ℓ`; in particular below `2√3`. -/
theorem ell_not_chsh {ℓ : ℝ} (hℓ : 2 < ℓ) (A₀ A₁ B₀ B₁ : Matrix n n ℂ) (T : IsCHSHTuple A₀ A₁ B₀ B₁) (ψ : n → ℂ)
    (hψ : (star ψ ⬝ᵥ ψ).re = 1) :
    (star ψ ⬝ᵥ ((A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) *ᵥ ψ)).re < 2 * √ℓ := by
  have h1 := chsh_expectation_le A₀ A₁ B₀ B₁ T ψ
  rw [hψ, mul_one] at h1
  have : √2 < √ℓ := Real.sqrt_lt_sqrt (by norm_num) hℓ
  linarith

end Tsirelson

/-! ## The Born projector rule for a linear measure -/

section Born

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The density matrix of a linear functional: `ρᵢⱼ = μ(E_ji)`. -/
def density (μ : Matrix n n ℂ →ₗ[ℂ] ℂ) : Matrix n n ℂ := Matrix.of fun i j => μ (Matrix.single j i 1)

/-- **Every linear measure is a trace**: `μ(X) = tr(ρX)`. -/
theorem trace_form (μ : Matrix n n ℂ →ₗ[ℂ] ℂ) (X : Matrix n n ℂ) : μ X = (density μ * X).trace := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Matrix.trace, Matrix.mul_apply, density, Matrix.of_apply, Matrix.diag_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : ∀ (a b : n) (c : ℂ), Matrix.single a b c = c • Matrix.single a b (1 : ℂ) := by
    intro a b c; rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_eq_mul, mul_comm]

/-- **On a rank-one projector** `μ(|v⟩⟨v|) = ⟨v|ρ|v⟩`; so `μ ≥ 0` on them makes `ρ`'s form non-negative, and `μ(I) = tr ρ`. -/
theorem born_quadratic (μ : Matrix n n ℂ →ₗ[ℂ] ℂ) (v : n → ℂ) :
    μ (vecMulVec v (star v)) = star v ⬝ᵥ (density μ *ᵥ v) ∧ μ 1 = (density μ).trace := by
  refine ⟨?_, by rw [trace_form, Matrix.mul_one]⟩
  rw [trace_form]
  simp only [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, Matrix.diag_apply, dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The Born rule for a pure preparation**: `tr(|ψ⟩⟨ψ| · |m⟩⟨m|) = |⟨m|ψ⟩|²`. -/
theorem born_pure (ψ m : n → ℂ) :
    (vecMulVec ψ (star ψ) * vecMulVec m (star m)).trace = (Complex.normSq (star m ⬝ᵥ ψ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, Matrix.diag_apply, dotProduct, Pi.star_apply,
    star_sum, star_mul', star_star, Complex.star_def, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  first
    | (refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring)
    | (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring)

end Born

/-! ## Joins with the tree's golden Bell pair -/

/-- **The same golden Pauli pair**: this chapter's `√5Z_g`, `√5X_g`, `J` are the tree's `gM`, `gN`, `gJ` (2026-12-30). -/
theorem golden_same : RH.ThesisCh11.Bell.Zi.map (Int.cast : ℤ → ℚ) = RH.MeasurementFrobenius.gM ∧
    RH.ThesisCh11.Bell.Xi.map (Int.cast : ℤ → ℚ) = RH.MeasurementFrobenius.gN ∧
    RH.ThesisCh11.Bell.Jm.map (Int.cast : ℤ → ℚ) = RH.MeasurementFrobenius.gJ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [RH.ThesisCh11.Bell.Zi, RH.ThesisCh11.Bell.Xi, RH.ThesisCh11.Bell.Jm, RH.MeasurementFrobenius.gM,
      RH.MeasurementFrobenius.gN, RH.MeasurementFrobenius.gJ]

/-- **The same matching energy**: `H_sync` here (`5` times, integer) is `5 gH`, the tree's `2 − Z⊗Z − X⊗X`. -/
theorem sync_same : RH.ThesisCh11.Bell.Hsync.map (Int.cast : ℤ → ℚ) = (5 : ℚ) • RH.MeasurementFrobenius.gH := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.smul_apply, RH.MeasurementFrobenius.gH_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [RH.ThesisCh11.Bell.Hsync, RH.ThesisCh11.Bell.KZ, RH.ThesisCh11.Bell.KX, RH.ThesisCh11.Bell.ZZ,
      RH.ThesisCh11.Bell.XX, RH.ThesisCh11.Bell.Zi, RH.ThesisCh11.Bell.Xi, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] <;>
    norm_num [Prod.ext_iff]

end RH.ThesisCh11.Bounds
