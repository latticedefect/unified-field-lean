import Mathlib
import Vendor.Nov01.BrandtGolden
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 11 (September text), §11.1–11.2: the flip operator, the Born rule and the probability spine

Source: `thesis_final/11_qm_brandt_arithmetic/chapter.md` at `df9e46f0c`. Work list `dag/plans/2027-01-01_thesis_ch11_lean_todo.md`,
items 3–5, 8, 14, 16, 20–27, 30, 33, 35, 37, 38, 40, 41, 48, 50, 56, 122, 188.

* **Born conservation** (Tom's `born_conservation`, `Framework/QuantumMechanics/BornRule.lean`, ported with his proof): for unitary
  `U`, `∑ⱼ |U_{ji}|² = 1`. **The square is the round trip**: the reversed amplitude is `conj U_{fi}`, and
  `(U†)_{if}U_{fi} = |U_{fi}|²` (`round_trip`).
* **The exponent is forced**: a radial weight `r^α` with `2(1/√2)^α = 1` has `α = 2` (`born_exponent`).
* **The Markov face**: `P = B/3` is stochastic, from Ward's row sum and Eichler's non-negativity (`stochastic`); the raw `P` is not
  symmetric (`not_symmetric`), the mass weights make it so (`detailed_balance`, `wᵢBᵢⱼ = wⱼBⱼᵢ`); and a symmetric `P` has every even
  power a Gram matrix, positive semidefinite (`gram_posSemidef`).
* **The magic angle** `tan²θ = q`: `sec²θ = q + 1`, `cot²θ = 1/q`, `cos²θ = 1/(q + 1)`, with `1/4` at `q = 3` and `1/12` at
  `q = 11` (`magic_angle`).
* **The round trip on the golden plane**: `tr A^k = (−1)^k L_k` (`golden_odd_traces`), the Lucas recurrence behind the generating
  function (`lucas_gf_rec`), `1 − 3u² + u⁴ = P_a(u)P_a(−u)` (`round_trip_factor`), the golden Ihara quartic
  `1 + u + 3u² + 2u³ + 4u⁴` (`golden_ihara_quartic`), `P_a(u) = 1` only at `u = 0, 1` (`golden_factor_eq_one_iff`).
* **The series**: `λ(s) = q^s + q^{1−s}` is `q + 1` at `s = 0, 1` and exceeds it for real `s > 1` (`lambda_trivial`,
  `lambda_gt_of_one_lt`); on the line the Hamiltonian is a lattice dispersion (`line_dispersion`); the weight per flip has modulus
  one exactly on `Re s = ½` (`weight_norm_one_iff`).
* **Krein and occupation signs**: an eigenvector's Krein norm is `λ|v|²` (`krein_norm`), the golden pair is split `+`/`−`
  (`golden_krein_norms`), and the occupation `N = (λt − 4t²)/(1 − λt + 2t²)` has the sign of `λ − 4t` (`occupation_sign`).
* **The probe is the self-loops** (§11.6.8d): `∑_k (3 − λ_k)ψ_k(v)² = 3 − S_vv` for any orthonormal eigenbasis (`probe_is_self_loops`).
* `[x, B₂] ≠ 0` (`position_not_commute`); `M² = [[1,1],[1,2]]`, `tr 3`, discriminant `5` (`fib_square`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open Matrix Real

namespace RH.Thesis.Framework.QuantumMechanics

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Unitary evolution conserves the Born probabilities** (Tom's theorem and proof, Ch 11 §11.2.3). -/
theorem born_conservation (U : Matrix d d ℂ) (hU : Uᴴ * U = 1) (i : d) :
    ∑ j, Complex.normSq (U j i) = 1 := by
  have hii := congrFun (congrFun hU i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  simp only [Matrix.conjTranspose_apply] at hii
  have step : ∀ j, star (U j i) * U j i = ((Complex.normSq (U j i) : ℝ) : ℂ) := by
    intro j; rw [mul_comm]; exact Complex.mul_conj (U j i)
  rw [Finset.sum_congr rfl (fun j _ => step j), ← Complex.ofReal_sum] at hii
  exact_mod_cast hii

end RH.Thesis.Framework.QuantumMechanics

namespace RH.ThesisCh11

local notation "Bm" => RH.Connect.BrandtGolden.brandt167

/-- **The square is the round trip**: the reversed amplitude `(U†)_{if}` is `conj U_{fi}`, and the closed path weighs
`(U†)_{if}U_{fi} = |U_{fi}|² ≥ 0`. -/
theorem round_trip {d : Type*} (U : Matrix d d ℂ) (i f : d) :
    Uᴴ i f = star (U f i) ∧ Uᴴ i f * U f i = (Complex.normSq (U f i) : ℂ) ∧ 0 ≤ Complex.normSq (U f i) := by
  refine ⟨rfl, ?_, Complex.normSq_nonneg _⟩
  rw [Matrix.conjTranspose_apply, mul_comm]
  exact Complex.mul_conj (U f i)

/-- **The Born exponent is forced**: if `2 (1/√2)^α = 1` then `α = 2`. -/
theorem born_exponent (α : ℝ) (h : 2 * (1 / √2) ^ α = 1) : α = 2 := by
  have h2 : (1 / √2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
  rw [h2, ← Real.rpow_mul (by norm_num)] at h
  have h3 : (2 : ℝ) ^ (1 + -(1 / 2) * α) = (2 : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_zero, h]
  have e := le_antisymm ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h3.le)
    ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h3.ge)
  linarith

/-! ## The Markov face -/

/-- **`P = B/3` is stochastic**: every entry of `B₂(167)` is `≥ 0` (Eichler) and every row sums to `3` (Ward). -/
theorem stochastic : (∀ i j, 0 ≤ Bm i j) ∧ (∀ i, ∑ j, Bm i j = 3) ∧
    ∀ i, ∑ j, ((Bm i j : ℚ) / 3) = 1 := by
  have hrow : ∀ i, ∑ j, Bm i j = 3 := by decide +kernel
  have habs : Bm = (Matrix.map Bm Int.natAbs).map (Nat.cast : ℕ → ℤ) := by decide +kernel
  refine ⟨fun i j => ?_, hrow, fun i => ?_⟩
  · rw [habs]; simp
  rw [← Finset.sum_div]
  have := congrArg (fun z : ℤ => (z : ℚ)) (hrow i)
  push_cast at this
  rw [this]; norm_num

/-- **The raw `P` is not symmetric** (`B₀₁ = 2`, `B₁₀ = 1`): reflection positivity needs the mass pairing. -/
theorem not_symmetric : Bmᵀ ≠ Bm := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Matrix.transpose_apply] at this
  revert this; decide

/-- **Detailed balance in the mass weights** `w = (3, 6, …, 6, 2, 6, 6, 6)`: `wᵢBᵢⱼ = wⱼBⱼᵢ`, so `D^{−1/2}BD^{1/2}` is symmetric. -/
theorem detailed_balance : ∀ i j, RH.Connect.BrandtGolden.mass167 i * Bm i j = RH.Connect.BrandtGolden.mass167 j * Bm j i := by
  decide +kernel

/-- **The weights add to `83`**: `π = w/83`, generic cells `6/83`. -/
theorem stationary_total : ∑ i, RH.Connect.BrandtGolden.mass167 i = 83 := by decide

/-- **Even powers of a symmetric transition matrix are Gram matrices**, hence positive semidefinite (OS-3). -/
theorem gram_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) (hP : Pᵀ = P) (k : ℕ) :
    (P ^ (2 * k)).PosSemidef := by
  have h : P ^ (2 * k) = (P ^ k)ᴴ * P ^ k := by
    rw [Matrix.conjTranspose_pow, Matrix.conjTranspose_eq_transpose_of_trivial, hP, ← pow_add, two_mul]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-! ## The magic angle -/

/-- **One angle, Born and Ward**: at `θ = arctan √q`, `1/cos²θ = q + 1`, `cos²θ = 1/(q + 1)`, `cot²θ = 1/q`. At `q = 2` the Born
probability `1/2`; at `q = 3, 11` the time fractions `1/4, 1/12`. -/
theorem magic_angle {q : ℝ} (hq : 0 < q) :
    1 / cos (arctan √q) ^ 2 = q + 1 ∧ cos (arctan √q) ^ 2 = 1 / (q + 1) ∧
      (cos (arctan √q) / sin (arctan √q)) ^ 2 = 1 / q := by
  have hs : √q ^ 2 = q := Real.sq_sqrt hq.le
  have h1 : (0 : ℝ) < 1 + √q ^ 2 := by positivity
  have hc : cos (arctan √q) ^ 2 = 1 / (q + 1) := by
    rw [Real.cos_arctan, div_pow, Real.sq_sqrt h1.le, hs]; ring
  refine ⟨by rw [hc]; field_simp, hc, ?_⟩
  rw [Real.cos_arctan, Real.sin_arctan, div_div_div_cancel_right₀ (Real.sqrt_pos.mpr h1).ne', div_pow, one_pow, hs]

theorem magic_values : (1 : ℝ) / (2 + 1) = 1 / 3 ∧ (1 : ℝ) / (3 + 1) = 1 / 4 ∧ (1 : ℝ) / (11 + 1) = 1 / 12 ∧
    (1 : ℝ) / 2 = 1 / 2 := by norm_num

/-! ## The round trip on the golden plane -/

/-- The Lucas numbers over `ℤ`. -/
def luc : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | (n + 2) => luc (n + 1) + luc n

/-- The golden block. -/
def Ag : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, -1]

/-- **`tr A^k = (−1)^k L_k`** on the golden plane: the odd powers carry `−L_k`, the even ones `L_{2n}`. -/
theorem golden_odd_traces : ∀ k : ℕ, (Ag ^ k).trace = (-1) ^ k * luc k ∧
    (Ag ^ (k + 1)).trace = (-1) ^ (k + 1) * luc (k + 1)
  | 0 => ⟨by decide, by decide⟩
  | (k + 1) => by
    obtain ⟨h0, h1⟩ := golden_odd_traces k
    refine ⟨h1, ?_⟩
    have hA : Ag ^ (k + 2) = Ag ^ k - Ag ^ (k + 1) := by
      rw [pow_succ, pow_succ, mul_assoc, show Ag * Ag = 1 - Ag by decide, mul_sub, mul_one, ← pow_succ]
    rw [show k + 1 + 1 = k + 2 from rfl, hA, trace_sub, h0, h1, luc]
    ring

theorem lucas_values : luc 2 = 3 ∧ luc 4 = 7 ∧ luc 6 = 18 ∧ luc 8 = 47 ∧ luc 10 = 123 ∧ luc 12 = 322 ∧ luc 14 = 843 ∧
    luc 16 = 2207 ∧ luc 18 = 5778 ∧ luc 20 = 15127 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **The generating function's recurrence**: `L_{m+4} = 3L_{m+2} − L_m`, i.e. `(1 − 3u² + u⁴)∑L_{2n}u^{2n} = 2 − 3u²`
(with `L₀ = 2`, `L₂ = 3`). -/
theorem lucas_gf_rec (m : ℕ) : luc (m + 4) = 3 * luc (m + 2) - luc m := by
  simp only [luc]; ring

/-- **The round-trip determinant**: `1 − 3u² + u⁴ = P_a(u)P_a(−u)` with `P_a(u) = 1 + u − u²`. -/
theorem round_trip_factor {K : Type*} [CommRing K] (u : K) :
    1 - 3 * u ^ 2 + u ^ 4 = (1 + u - u ^ 2) * (1 + (-u) - (-u) ^ 2) := by ring

/-- **The golden Ihara quartic**: `(1 + φu + 2u²)(1 − u/φ + 2u²) = 1 + u + 3u² + 2u³ + 4u⁴`, a different quartic. -/
theorem golden_ihara_quartic (u : ℝ) :
    (1 + goldenRatio * u + 2 * u ^ 2) * (1 - u / goldenRatio + 2 * u ^ 2) = 1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4 := by
  have h1 : goldenRatio - 1 / goldenRatio = 1 := by
    rw [one_div, inv_goldenRatio, goldenConj, goldenRatio]; ring
  have h2 : goldenRatio * (1 / goldenRatio) = 1 := by field_simp [goldenRatio_ne_zero]
  have e : (1 + goldenRatio * u + 2 * u ^ 2) * (1 - u / goldenRatio + 2 * u ^ 2) =
      1 + (goldenRatio - 1 / goldenRatio) * u + (4 - goldenRatio * (1 / goldenRatio)) * u ^ 2 +
        2 * (goldenRatio - 1 / goldenRatio) * u ^ 3 + 4 * u ^ 4 := by ring
  rw [e, h1, h2]; ring

/-- **`P_a(u) = 1` exactly at `u = 0` and `u = 1`** (the electron anchor). -/
theorem golden_factor_eq_one_iff (u : ℝ) : 1 + u - u ^ 2 = 1 ↔ u = 0 ∨ u = 1 := by
  constructor
  · intro h
    have : u * (1 - u) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- **`M = [[0,1],[1,1]]`**: `M² = [[1,1],[1,2]]`, `tr M² = 3`, `tr(M²)² − 4 det M² = 5`. -/
theorem fib_square : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = !![1, 1; 1, 2] ∧
    (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 ∧
    (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 4 * (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 5 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Matrix.det_fin_two]; decide

/-! ## The series -/

/-- **The trivial representation**: `q^0 + q^{1−0} = q^1 + q^0 = q + 1`. -/
theorem lambda_trivial {q : ℝ} (hq : 0 < q) : q ^ (0 : ℝ) + q ^ (1 - 0 : ℝ) = q + 1 ∧ q ^ (1 : ℝ) + q ^ (1 - 1 : ℝ) = q + 1 := by
  constructor <;> simp [Real.rpow_one, Real.rpow_zero] <;> ring

/-- **Beyond the endpoint**: for `q > 1` and real `s > 1`, `q^s + q^{1−s} > q + 1`; no eigenvalue of a `(q + 1)`-regular
operator lies there. -/
theorem lambda_gt_of_one_lt {q s : ℝ} (hq : 1 < q) (hs : 1 < s) : q + 1 < q ^ s + q ^ (1 - s) := by
  have hq0 : 0 < q := by linarith
  set a := q ^ s with ha
  have ha_gt : q < a := by
    have := Real.rpow_lt_rpow_of_exponent_lt hq hs
    simpa [Real.rpow_one] using this
  have ha0 : 0 < a := by linarith
  have h1s : q ^ (1 - s) = q / a := by rw [Real.rpow_sub hq0, Real.rpow_one]
  rw [h1s]
  have key : 0 < (a - q) * (a - 1) := mul_pos (by linarith) (by linarith)
  have e : a + q / a = (a * a + q) / a := by field_simp
  rw [e, lt_div_iff₀ ha0]
  nlinarith

/-- **On the line the Hamiltonian is a lattice dispersion**: `(q + 1) − 2√q cos x = (√q − 1)² + 2√q(1 − cos x)`. -/
theorem line_dispersion {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    (q + 1) - 2 * √q * cos x = (√q - 1) ^ 2 + 2 * √q * (1 - cos x) := by
  have := Real.sq_sqrt hq
  nlinarith [this]

/-- **The flip is free on the line**: `2^{1/2 − σ} = 1` iff `σ = ½`. -/
theorem weight_norm_one_iff (σ : ℝ) : (2 : ℝ) ^ (1 / 2 - σ) = 1 ↔ σ = 1 / 2 := by
  constructor
  · intro h
    have : (2 : ℝ) ^ (1 / 2 - σ) = (2 : ℝ) ^ (0 : ℝ) := by rw [h, Real.rpow_zero]
    have e := le_antisymm ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp this.le)
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp this.ge)
    linarith
  · rintro rfl; simp

/-! ## Krein and occupation signs -/

/-- **The Krein norm of an eigenvector is `λ|v|²`**: `[v, v] = vᵀSv = λ (v ⬝ v)`. -/
theorem krein_norm {n : Type*} [Fintype n] (S : Matrix n n ℝ) (v : n → ℝ) (lam : ℝ) (h : S *ᵥ v = lam • v) :
    v ⬝ᵥ (S *ᵥ v) = lam * (v ⬝ᵥ v) := by
  rw [h, dotProduct_smul, smul_eq_mul]

/-- **The golden pair straddles the Krein boundary**: `1/φ > 0` (physical), `−φ < 0` (ghost). -/
theorem golden_krein_norms : 0 < RH.ThesisCh4.gp ∧ RH.ThesisCh4.gm < 0 := ⟨RH.ThesisCh4.gp_pos, RH.ThesisCh4.gm_neg⟩

/-- **The Krein sign is the occupation sign**: for `t > 0` and a positive denominator, `N = (λt − 4t²)/(1 − λt + 2t²) > 0` iff
`λ > 4t`, and `< 0` iff `λ < 4t`. -/
theorem occupation_sign {lam t : ℝ} (ht : 0 < t) (hd : 0 < 1 - lam * t + 2 * t ^ 2) :
    (0 < (lam * t - 4 * t ^ 2) / (1 - lam * t + 2 * t ^ 2) ↔ 4 * t < lam) ∧
      ((lam * t - 4 * t ^ 2) / (1 - lam * t + 2 * t ^ 2) < 0 ↔ lam < 4 * t) := by
  have e : lam * t - 4 * t ^ 2 = t * (lam - 4 * t) := by ring
  constructor
  · rw [div_pos_iff_of_pos_right hd, e]
    constructor
    · intro h; have := (pos_iff_pos_of_mul_pos h).mp ht; linarith
    · intro h; exact mul_pos ht (by linarith)
  · rw [div_neg_iff, e]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · exact absurd hd (not_lt.mpr h2.le)
      · by_contra hc; push Not at hc; nlinarith
    · intro h; right; exact ⟨mul_neg_of_pos_of_neg ht (by linarith), hd⟩

/-- **The probe is the self-loops** (§11.6.8d, receipts 125–125b): for `S = U diag(λ) Uᵀ` with `UUᵀ = I`,
`∑_k (3 − λ_k) U_{vk}² = 3 − S_vv`, the Eisenstein term (`λ = 3`) contributing zero. -/
theorem probe_is_self_loops {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ) (lam : n → ℝ)
    (hU : U * Uᵀ = 1) (v : n) :
    ∑ k, (3 - lam k) * U v k ^ 2 = 3 - (U * Matrix.diagonal lam * Uᵀ) v v := by
  have h1 : ∑ k, U v k ^ 2 = 1 := by
    have := congrFun (congrFun hU v) v
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using this
  have h2 : (U * Matrix.diagonal lam * Uᵀ) v v = ∑ k, lam k * U v k ^ 2 := by
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply, sq]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h2]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  ring

/-- **Position and flip rate do not commute**: `[diag(0, 1, …, 14), B₂(167)] ≠ 0`. -/
theorem position_not_commute : Matrix.diagonal (fun i : Fin 15 => (i : ℤ)) * Bm ≠ Bm * Matrix.diagonal (fun i : Fin 15 => (i : ℤ)) := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
  revert this; decide

end RH.ThesisCh11
