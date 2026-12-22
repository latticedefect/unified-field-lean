import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.Tactic

/-!
# Concrete `SU(2)` Haar measure, part 1: elements, explicit form, first moments

TASK-011 Stage 1 (seam `O-IR`, strong coupling) on the official target objects
`StatementsV3.SUN 2` and `StatementsV3.sunHaar 2` (`Statements.lean:108`, `:165`). Nothing is
redefined. Every integral identity uses only the left and right invariance of `sunHaar 2`
(`instIsHaarMeasureSunHaar`, `instIsMulRightInvariantSunHaar`, `Statements.lean:175`, `:185`)
and the algebra of `2 × 2` special unitary matrices. No Weyl integration formula is used.

* `negOne`, `jSU2`, `dSU2`: the elements `-1`, `J = [[0, 1], [-1, 0]]`, `D = diag(i, -i)`.
* `entry_one_one`, `entry_zero_one`, `normSq_col`, `exists_explicit_form`: every `U ∈ SU(2)` is
  `[[a, -b̄], [b, ā]]` with `|a|² + |b|² = 1`; hence `trace_eq`: `tr U = 2 Re a` is real, and
  `abs_re_trace_le_two`.
* `integral_eq_zero_of_left_mul`, `integral_eq_zero_of_right_mul`: if translating by `g`
  multiplies `f` by a constant `c ≠ 1`, then `∫ f d(sunHaar N) = 0`.
* `integral_entry`, `integral_trace`, `integral_re_trace`: all first moments vanish
  (translation by the centre element `-1`).

Indices are `0`-based: `U 0 0` is `U₁₁` and `U 1 1` is `U₂₂`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMIRBasin.ConcreteHaar

open StatementsV3 MeasureTheory ComplexConjugate

/-! ## 1. Three elements of `SU(2)` -/

theorem neg_one_mem :
    (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨by simp, ?_⟩
  simp [Matrix.det_neg]

theorem j_mem :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [Matrix.det_fin_two_of]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem d_mem :
    (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [Matrix.det_fin_two_of]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- The centre element `-1 ∈ SU(2)`. -/
def negOne : SUN 2 := ⟨-1, neg_one_mem⟩

/-- `J = [[0, 1], [-1, 0]] ∈ SU(2)`; right multiplication swaps the columns up to sign. -/
def jSU2 : SUN 2 := ⟨!![0, 1; -1, 0], j_mem⟩

/-- `D = diag(i, -i) ∈ SU(2)`; it multiplies row (or column) `k` by `i` or `-i`. -/
def dSU2 : SUN 2 := ⟨!![Complex.I, 0; 0, -Complex.I], d_mem⟩

@[simp] theorem coe_negOne : ((negOne : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl

@[simp] theorem coe_jSU2 :
    ((jSU2 : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := rfl

@[simp] theorem coe_dSU2 :
    ((dSU2 : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 0; 0, -Complex.I] := rfl

/-! ## 2. Explicit form `U = [[a, -b̄], [b, ā]]`, `|a|² + |b|² = 1` -/

theorem det_eq_one (U : SUN 2) : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2

theorem adjugate_eq_star_of {A : Matrix (Fin 2) (Fin 2) ℂ} (hu : star A * A = 1)
    (hd : A.det = 1) : Matrix.adjugate A = star A :=
  calc Matrix.adjugate A = (star A * A) * Matrix.adjugate A := by rw [hu, one_mul]
    _ = star A * (A * Matrix.adjugate A) := mul_assoc _ _ _
    _ = star A := by rw [Matrix.mul_adjugate, hd, one_smul, mul_one]

/-- For `U ∈ SU(2)`, the adjugate (`= U⁻¹` since `det U = 1`) equals `U* = U⁻¹`. -/
theorem adjugate_eq_star (U : SUN 2) :
    Matrix.adjugate (U : Matrix (Fin 2) (Fin 2) ℂ) = star (U : Matrix (Fin 2) (Fin 2) ℂ) :=
  adjugate_eq_star_of
    (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1)
    (det_eq_one U)

/-- `U₂₂ = conj U₁₁`. -/
theorem entry_one_one (U : SUN 2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
  have h := congrFun (congrFun (adjugate_eq_star U) 0) 0
  rw [Matrix.adjugate_fin_two, Matrix.star_apply] at h
  simpa using h

/-- `U₁₂ = -conj U₂₁`. -/
theorem entry_zero_one (U : SUN 2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have h := congrFun (congrFun (adjugate_eq_star U) 0) 1
  rw [Matrix.adjugate_fin_two, Matrix.star_apply] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, RCLike.star_def] at h
  linear_combination -h

/-- `|U₁₁|² + |U₂₁|² = 1` (this is `det U = 1` in the explicit form). -/
theorem normSq_col (U : SUN 2) :
    Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
  have hdet := det_eq_one U
  rw [Matrix.det_fin_two, entry_one_one, entry_zero_one] at hdet
  have h : (Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) : ℂ) +
      (Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) : ℂ) = 1 := by
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    linear_combination hdet
  exact_mod_cast h

/-- Every `U ∈ SU(2)` is `[[a, -b̄], [b, ā]]` with `|a|² + |b|² = 1`. -/
theorem exists_explicit_form (U : SUN 2) :
    ∃ a b : ℂ, (U : Matrix (Fin 2) (Fin 2) ℂ) = !![a, -conj b; b, conj a] ∧
      Complex.normSq a + Complex.normSq b = 1 := by
  refine ⟨(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0, ?_,
    normSq_col U⟩
  conv_lhs => rw [Matrix.eta_fin_two (U : Matrix (Fin 2) (Fin 2) ℂ)]
  rw [entry_zero_one, entry_one_one]

/-- `tr U = U₁₁ + conj U₁₁ = 2 Re U₁₁`, a real number. -/
theorem trace_eq (U : SUN 2) :
    Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ) =
      ((2 * ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two, entry_one_one, Complex.add_conj]

theorem im_trace (U : SUN 2) : (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).im = 0 := by
  rw [trace_eq, Complex.ofReal_im]

theorem re_trace (U : SUN 2) :
    (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re =
      2 * ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by
  rw [trace_eq, Complex.ofReal_re]

theorem trace_eq_ofReal_re (U : SUN 2) :
    Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re : ℂ) := by
  conv_lhs => rw [trace_eq]
  rw [re_trace]

theorem abs_re_trace_le_two (U : SUN 2) :
    |(Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re| ≤ 2 := by
  simpa using abs_re_trace_le U

/-! ## 3. Invariance kills eigen-functions of a translation with eigenvalue `c ≠ 1` -/

theorem integral_eq_zero_of_left_mul {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] {f : SUN N → 𝕜}
    (g : SUN N) (c : 𝕜) (hc : c ≠ 1) (h : ∀ U, f (g * U) = c * f U) :
    ∫ U, f U ∂(sunHaar N) = 0 := by
  have h1 := integral_mul_left_eq_self (μ := sunHaar N) f g
  simp_rw [h, integral_const_mul] at h1
  have h2 : (c - 1) * ∫ U, f U ∂(sunHaar N) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hc)

theorem integral_eq_zero_of_right_mul {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] {f : SUN N → 𝕜}
    (g : SUN N) (c : 𝕜) (hc : c ≠ 1) (h : ∀ U, f (U * g) = c * f U) :
    ∫ U, f U ∂(sunHaar N) = 0 := by
  have h1 := integral_mul_right_eq_self (μ := sunHaar N) f g
  simp_rw [h, integral_const_mul] at h1
  have h2 : (c - 1) * ∫ U, f U ∂(sunHaar N) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hc)

/-! ## 4. First moments vanish -/

theorem coe_negOne_mul (U : SUN 2) :
    ((negOne * U : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -(U : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [coe_mul_SUN, coe_negOne, neg_one_mul]

/-- `∫ U_ij d(sunHaar 2) = 0`. -/
theorem integral_entry (i j : Fin 2) :
    ∫ U, (U : Matrix (Fin 2) (Fin 2) ℂ) i j ∂(sunHaar 2) = 0 :=
  integral_eq_zero_of_left_mul negOne (-1) (by norm_num) fun U => by
    rw [coe_negOne_mul, Matrix.neg_apply, neg_one_mul]

/-- `∫ tr U d(sunHaar 2) = 0`. -/
theorem integral_trace :
    ∫ U, Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ) ∂(sunHaar 2) = 0 :=
  integral_eq_zero_of_left_mul negOne (-1) (by norm_num) fun U => by
    rw [coe_negOne_mul, Matrix.trace_neg, neg_one_mul]

/-- `∫ Re tr U d(sunHaar 2) = 0`. -/
theorem integral_re_trace :
    ∫ U, (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re ∂(sunHaar 2) = 0 :=
  integral_eq_zero_of_left_mul (𝕜 := ℝ) negOne (-1) (by norm_num) fun U => by
    rw [coe_negOne_mul, Matrix.trace_neg, Complex.neg_re, neg_one_mul]

end YMIRBasin.ConcreteHaar
