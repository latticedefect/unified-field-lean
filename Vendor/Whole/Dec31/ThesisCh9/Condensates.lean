import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins2
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ThesisCh5.HeckeTable
import Vendor.Whole.Dec30.FibSquares.FibSquares
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 9 (September text) §9.2–§9.4: the harmonic cap, the four condensates' traces, the β-coefficients

Work list `dag/plans/2026-12-31_thesis_ch9_lean_todo.md`, §9.2–§9.4. Tom's statements (`Framework/YangMills/
{BrandtTraceSquaredAtQ, FourCondensates, SevenElevenHarmonicCap, BetaFunctionHigherLoops, GlueballSpectrum}.lean`, there
`by sage`, i.e. `sorry`) under his names, grounded in the tree: the traces are those of the tree's `B_q(167)`
(`RH.ThesisCh5.HeckeTable.hecke_traces`, `hecke_six_traces`), `144` is `NB₆` (`RH.Thesis.Framework.Constants.NB₆_eq`) and
the only square Fibonacci number past 1 (`RH.FibSquares.square_closure`), and the curvature table is the tree's
`RH.ThesisCh4.HeckeLadder.weyl_ricci_table`.

**What is new here.**
* `pair_traces`: `tr(T₂T₇) = tr(T₃T₅) = 22`, `tr(T₂T₅) = tr(T₃T₇) = 16`, `tr(T₅T₇) = 26`, `tr(T₂T₃) = 4`, on the tree's matrices
  (the chapter's "inter-condensate duality"). Along the tower these equalities do not persist: normalised pair traces of two
  different primes tend to 0 (the tree's `RH.ThesisCh9.pair_decouple`); at 167 they are one level's facts.
* `cusp_squares`: `tr B_q² − (q + 1)² = 41, 56, 100, 128`, the cusp parts of the chapter's table; `tr B₅² + 1 = 137`;
  `tr B₅² − tr B₃² = 64`, `tr B₇² − tr B₅² = 56`; `tr T₂₅ + 11 = 72` with `tr T₂₅ = tr B₅² − 5·15 = 61`.
* `a2_count`: the multiplicity of the octahedral irrep `A₂` in the spherical harmonics `Y_l`, computed from the character
  formula of the rotation group `O` (`χ_l(θ) = sin((2l + 1)θ/2)/sin(θ/2)` on the five classes), is `1` exactly at
  `l = 3, 6, 7, 9, 10, 11` among `l ≤ 11` and `0` at the others (`a2_at`): six modes. Under `O_h = O × {±1}` the parity
  `(−1)^l` sends each to `A₂g` or `A₂u`, so this is the chapter's count of `A₂g ⊕ A₂u`.
* `harmonic_cap`: `Σ_{l ≤ L} (2l + 1) = (L + 1)²` for every `L`, and `(L + 1)² = 144 ↔ L = 11`.
* `golden_partition`: `1/φ + 1/φ² = 1` and `1/φ − 1/φ² = 1/φ³ = √5 − 2`. **Correction**: the chapter ends the chain with
  `1/φ³ = 2 − φ`; but `2 − φ = 1/φ²` (`two_sub_phi`), and `1/φ³ = 2φ − 3`.
* `ricci_parts_sum`: the Ricci parts `N(a_q) = −1, −1, 1, 5` at `q = 2, 3, 5, 7` sum to `4 = tr B₂(167)` (the chapter's (ii));
  the Weyl parts are `−1, 1, 11, 29`.

**Why things are.** The traces `tr B_q²` count closed two-step walks of the `q`-step: the photon contributes `(q + 1)²`, the
cusp forms `Σ a_f(q)²`. So every "coupling" of §9.3 is a count of returns, and the duality `22 = 22` is the statement that
`Σ_f a_f(2)a_f(7) + 3·8 = Σ_f a_f(3)a_f(5) + 4·6`, where the photon's two terms are both `24`. The harmonic cap is the
identity `Σ(2l + 1) = (L + 1)²` and Cohn's theorem that `144` is the only square Fibonacci number past `1`; the blocked count
is the `A₂` character formula. Readings of `7`, `11` as QCD's `β₀` and of the traces as couplings are the chapter's.

**Triviality check.** `a2_count` computes characters (not a list typed in); `harmonic_cap` is for every `L`; the traces are
kernel computations on the tree's matrices.
-/

set_option autoImplicit false

attribute [local instance 2000] Int.decLt Int.decLe Int.decEq

namespace RH.Thesis.Framework.YangMills

open Matrix RH.Thesis.Framework.Brandt

/-! ## §9.3.1, §9.3.8: the trace-squared table -/

/-- **Tom's `trBSquaredAtQ3_eq_*`**, grounded: `tr B₃(167)² = 72 = Z_A Z_B = rank E₈ · n_c² = 8 · 9`, and
`tr B₂(167)² = 50 = 2 · 5²`. -/
theorem trBSquared_readings :
    (B3_167 ^ 2).trace = 12 * 6 ∧ (B3_167 ^ 2).trace = 8 * 3 ^ 2 ∧ (B167 ^ 2).trace = 2 * 5 ^ 2 := by
  have h := RH.ThesisCh5.HeckeTable.hecke_traces
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h.2.2.2.2.2.1, h.2.2.2.2.1] <;> norm_num

/-- **`tr B_q² = (q + 1)² + cusp part`**: cusp parts `41, 56, 100, 128`; the weak trace plus one is `137`; the differences
`64` and `56`; and `tr T₂₅ + 11 = 72`. -/
theorem cusp_squares :
    (B167 ^ 2).trace - 3 ^ 2 = 41 ∧ (B3_167 ^ 2).trace - 4 ^ 2 = 56 ∧ (B5_167 ^ 2).trace - 6 ^ 2 = 100 ∧
      (B7_167 ^ 2).trace - 8 ^ 2 = 128 ∧ (B5_167 ^ 2).trace + 1 = 137 ∧
      (B5_167 ^ 2).trace - (B3_167 ^ 2).trace = 64 ∧ (B7_167 ^ 2).trace - (B5_167 ^ 2).trace = 56 ∧
      (B5_167 ^ 2).trace - 5 * 15 = 61 ∧ (RH.MeasurementFrobenius.heckePowM 5 B5_167 2).trace + 11 = (B3_167 ^ 2).trace := by
  have h := RH.ThesisCh5.HeckeTable.hecke_traces
  have h6 := RH.ThesisCh5.HeckeTable.hecke_six_traces
  obtain ⟨-, -, -, -, h2, h3, h5, h7, -, -⟩ := h
  rw [h2, h3, h5, h7, h6.2.2.1]
  norm_num

/-- `64 = σ₃ + 2H(167) = 34 + 2·15`. -/
theorem rank_sq_closure : (B167 ^ 3).trace + 2 * 15 = 8 ^ 2 := by
  rw [RH.Thesis.Framework.Brandt.b167_cube_trace]; norm_num

/-- **The pair traces** (Tom's `inter_condensate_duality_22`, `_16`, there `by sage`). -/
theorem pair_traces :
    (B167 * B7_167).trace = 22 ∧ (B3_167 * B5_167).trace = 22 ∧ (B167 * B5_167).trace = 16 ∧
      (B3_167 * B7_167).trace = 16 ∧ (B5_167 * B7_167).trace = 26 ∧ (B167 * B3_167).trace = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The coupling ratios** of §9.3.2: `50/72 = (5/6)²`, `136/50 = 68/25`, `192/50 = 96/25`. -/
theorem coupling_ratios :
    (50 : ℚ) / 72 = (5 / 6) ^ 2 ∧ (136 : ℚ) / 50 = 68 / 25 ∧ (192 : ℚ) / 50 = 96 / 25 ∧ (68 : ℕ) = 4 * 17 ∧
      (96 : ℕ) = 12 * 4 ^ 2 / 2 := by
  norm_num

/-- **The `9/8` identities** (Tom's `vacuum_impedance_nine_eighths`, `_nc_ZB`): `9/8 = 72/64 = 18/16 = (√3)⁴/(√2)⁶`. -/
theorem vacuum_impedance_nine_eighths :
    ((B3_167 ^ 2).trace : ℚ) / 64 = 9 / 8 ∧ (3 * 6 : ℚ) / 4 ^ 2 = 9 / 8 ∧ ((12 + 6 : ℚ)) / (2 * 8) = 9 / 8 ∧
      (√3 : ℝ) ^ 4 / (√2) ^ 6 = 9 / 8 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · rw [RH.Thesis.Framework.Brandt.b3_167_sq_trace]; norm_num
  · have h3 : (√3 : ℝ) ^ 4 = 9 := by
      rw [show (√3 : ℝ) ^ 4 = ((√3) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : (√2 : ℝ) ^ 6 = 8 := by
      rw [show (√2 : ℝ) ^ 6 = ((√2) ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h3, h2]

/-! ## §9.2.4: the harmonic cap -/

/-- **`Σ_{l ≤ L} (2l + 1) = (L + 1)²`.** -/
theorem harmonic_modes (L : ℕ) : ∑ l ∈ Finset.range (L + 1), (2 * l + 1) = (L + 1) ^ 2 := by
  induction L with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **The cap**: `(L + 1)² = 144 ↔ L = 11` (Tom's `harmonic_cap_modes`), with `144 = NB₆(B₂(167))`. -/
theorem harmonic_cap (L : ℕ) : (∑ l ∈ Finset.range (L + 1), (2 * l + 1) = 144 ↔ L = 11) ∧
    ((144 : ℕ) : ℤ) = RH.Thesis.Framework.Constants.NB₆ := by
  refine ⟨?_, by rw [RH.Thesis.Framework.Constants.NB₆_eq]; norm_num⟩
  rw [harmonic_modes]
  constructor
  · intro h
    have : L + 1 = 12 := by
      have h' : (L + 1) ^ 2 = 12 ^ 2 := by simpa using h
      exact Nat.pow_left_injective (by norm_num) h'
    omega
  · rintro rfl; rfl

/-- **Only `k = 12` has `k²` Fibonacci** among `k ≥ 2` (Cohn 1964, the tree's `RH.FibSquares.square_closure`): `F₁₂ = 144`,
while `F₆ = 8 ≠ 36` and `F₂₄ ≠ 576`. -/
theorem square_fibonacci_cap {k : ℕ} (hk : 2 ≤ k) : (∃ n, Nat.fib n = k ^ 2) ↔ k = 12 :=
  RH.FibSquares.square_closure hk

theorem fib_values : Nat.fib 12 = 144 ∧ Nat.fib 6 = 8 ∧ Nat.fib 24 ≠ 576 := by decide

/-- The character of the rotation by `2π/3` on `Y_l`: `1, 0, −1` as `l ≡ 0, 1, 2` mod 3. -/
def chi3 (l : ℕ) : ℤ := if l % 3 = 0 then 1 else if l % 3 = 1 then 0 else -1

/-- The character of the rotation by `π/2` on `Y_l`: `1, 1, −1, −1` as `l ≡ 0, 1, 2, 3` mod 4. -/
def chi4 (l : ℕ) : ℤ := if l % 4 = 0 ∨ l % 4 = 1 then 1 else -1

/-- The character of a half-turn on `Y_l`: `(−1)^l`. -/
def chi2 (l : ℕ) : ℤ := (-1) ^ l

/-- `24 · mult(A₂, Y_l)` by the character formula of `O` (classes `E, 8C₃, 3C₂, 6C₄, 6C₂'`; `χ_{A₂} = 1, 1, 1, −1, −1`). -/
def a2Times24 (l : ℕ) : ℤ := (2 * l + 1) + 8 * chi3 l + 3 * chi2 l - 6 * chi4 l - 6 * chi2 l

/-- **The `A₂` count**: for `l ≤ 11`, `mult(A₂, Y_l) = 1` at `l ∈ {3, 6, 7, 9, 10, 11}` and `0` otherwise; six in all. -/
theorem a2_count :
    (List.range 12).map a2Times24 = [0, 0, 0, 24, 0, 0, 24, 24, 0, 24, 24, 24] ∧
      ((List.range 12).map a2Times24).sum = 24 * 6 := by decide

/-- The blocked count `b = 6 + 1`, the matter-corrected `β₀ = 11 − (2/3)·6 = 7`, and `144 − 7 = 137` (Tom's `blocked_modes`,
`beta0_matter_corrected`, `matter_dof_four`, `propagating_modes_137`, there `by sage`). -/
theorem blocked_and_matter :
    (6 + 1 : ℕ) = 7 ∧ (11 : ℚ) - 2 / 3 * 6 = 7 ∧ (2 : ℚ) / 3 * 6 = 4 ∧
      RH.Thesis.Framework.Constants.NB₆ - 7 = 137 := by
  refine ⟨rfl, by norm_num, by norm_num, ?_⟩
  rw [RH.Thesis.Framework.Constants.NB₆_eq]; norm_num

/-- `1001 = 7·11·13`, `13 = 11 + 2 = 12 + 1`, `10368 = 6·12·144` (Tom's `harmonic_cap_product`, `next_cap_thirteen`,
`harmonic_cap_denominator`). -/
theorem harmonic_cap_arith :
    (1001 : ℕ) = 7 * 11 * 13 ∧ (13 : ℕ) = 11 + 2 ∧ (13 : ℕ) = 12 + 1 ∧ (10368 : ℕ) = 6 * 12 * 144 ∧ 13 ^ 2 > 144 := by
  decide

/-- The Chamseddine–Connes curvature coefficients: `18 = 3·6`, `30 = h(E₈)`, `133 = 144 − 11`. -/
theorem weyl_coefficient_arith : (18 : ℕ) = 3 * 6 ∧ (144 : ℕ) - 11 = 133 ∧ (18 : ℚ) / 30 = 3 / 5 ∧ (11 : ℚ) / 30 = 11 / 30 := by
  norm_num

/-! ## §9.2.1: the glueball integers -/

/-- **`glueball_N_distinct`, `glueball_N_from_tower`**: `{7, 8, 11, 12}` are distinct; `7, 11` lie in the spin tower
`{3, 7, 11}` and `8, 12` in the vertex tower `{4, 8, 12}`. The masses `N · Λ_QCD` are speculative readings. -/
theorem glueball_integers :
    ([7, 8, 11, 12] : List ℕ).Nodup ∧ (7 ∈ [3, 7, 11] ∧ 11 ∈ [3, 7, 11]) ∧ (8 ∈ [4, 8, 12] ∧ 12 ∈ [4, 8, 12]) := by
  decide

/-! ## §9.2.4: the curvature table -/

/-- **The Ricci parts sum to the Brandt trace**: `N(a_q) = −1, −1, 1, 5` at `q = 2, 3, 5, 7` (from the tree's golden table)
and `−1 − 1 + 1 + 5 = 4 = tr B₂(167)`; Weyl parts `q² − 3q + 1 = −1, 1, 11, 29`. -/
theorem ricci_parts_sum :
    (0 : ℤ) ^ 2 - 0 * 1 - 1 ^ 2 = -1 ∧ (-1 : ℤ) ^ 2 - (-1) * (-1) - (-1) ^ 2 = -1 ∧ (-1 : ℤ) ^ 2 - 0 - 0 = 1 ∧
      (-2 : ℤ) ^ 2 - (-2) * 1 - 1 ^ 2 = 5 ∧ (-1 : ℤ) + -1 + 1 + 5 = B167.trace ∧
      ([2, 3, 5, 7] : List ℤ).map (fun q => q ^ 2 - 3 * q + 1) = [-1, 1, 11, 29] := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by decide⟩
  rw [RH.Thesis.Framework.Brandt.b167_trace]; norm_num

/-- `R(3) = 0`, `R(11) = 89 = F₁₁` (the tree's `weyl_ricci_table`, `a₁₁ = 0`). -/
theorem ricci_flat_places : RH.ThesisCh4.HeckeLadder.R 3 (-1) (-1) = 0 ∧ RH.ThesisCh4.HeckeLadder.R 11 0 0 = 89 ∧
    Nat.fib 11 = 89 :=
  ⟨RH.ThesisCh4.HeckeLadder.weyl_ricci_table.2.1, RH.ThesisCh4.HeckeLadder.weyl_ricci_table.2.2.2.2.1, by decide⟩

/-! ## §9.3.7: the golden partition -/

open goldenRatio in
/-- **`1/φ + 1/φ² = 1`, and `1/φ − 1/φ² = 1/φ³ = √5 − 2`.** -/
theorem golden_partition :
    φ⁻¹ + (φ ^ 2)⁻¹ = 1 ∧ φ⁻¹ - (φ ^ 2)⁻¹ = (φ ^ 3)⁻¹ ∧ (φ ^ 3)⁻¹ = √5 - 2 := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have h2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have e : φ = (1 + √5) / 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · field_simp; nlinarith
  · field_simp; nlinarith
  · have hm : φ ^ 3 * (√5 - 2) = 1 := by
      rw [e]; linear_combination ((√5 ^ 2 + √5 + 2) / 8) * h5
    exact inv_eq_of_mul_eq_one_right hm

open goldenRatio in
/-- **Correction**: `2 − φ = 1/φ²`, not `1/φ³`. -/
theorem two_sub_phi : 2 - φ = (φ ^ 2)⁻¹ ∧ 2 - φ ≠ (φ ^ 3)⁻¹ := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hpos : 0 < φ := Real.goldenRatio_pos
  have h2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have h3' : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * h2
  refine ⟨?_, fun h => ?_⟩
  · have hm : φ ^ 2 * (2 - φ) = 1 := by linear_combination (1 - φ) * h2
    exact (inv_eq_of_mul_eq_one_right hm).symm
  · have h3 : (2 - φ) * φ ^ 3 = 1 := by rw [h]; exact inv_mul_cancel₀ (pow_ne_zero 3 hφ)
    rw [h3'] at h3
    nlinarith

/-! ## §9.3.3: the β-coefficients -/

/-- The orbit-b power sums of `B₂(167)`: `σ₁ = 4 = 3 + (−1) + 2` (photon, golden pair, orbit-b), `σ₂ = 50 = 9 + 3 + 38`,
`p₃ = 11`, `p₅ = 52` (the tree's `p3b_is_beta0`, `p5b_is_dimF4`). The golden pair's power sums are the Lucas numbers
`(−φ)^k + φ^{−k} = (−1)^k L_k`: `−1, 3, −4, −11` at `k = 1, 2, 3, 5`. -/
theorem orbit_b_sums :
    B167.trace - 3 - (-1) = 2 ∧ (B167 ^ 2).trace - 9 - 3 = 38 ∧ (B167 ^ 3).trace - 27 + 4 = 11 ∧
      (B167 ^ 5).trace - 243 + 11 = 52 := by
  refine ⟨?_, ?_, RH.Thesis.Framework.Brandt.p3b_is_beta0, RH.Thesis.Framework.Brandt.p5b_is_dimF4⟩
  · rw [RH.Thesis.Framework.Brandt.b167_trace]; norm_num
  · rw [RH.Thesis.Framework.Brandt.b167_sq_trace]; norm_num

/-- **The QCD coefficients' arithmetic** (Tom's `beta1_factorization`, `beta3_rational_numerator`, `beta3_zeta3_coefficient`,
`lambda3_denominator`, `lambda_qcd_*`): `102 = 2·3·17`, `38/3`, `149753 = 17·23·383`, `3564 = 4·81·11`, `7/20`, `14 = 2·7`,
`145/144`; the denominators of `β₀ … β₃` (`3, 3, 6, 54` in the usual normalisation) are products of 2 and 3. -/
theorem beta_arith :
    (102 : ℕ) = 2 * 3 * 17 ∧ (149753 : ℕ) = 17 * 23 * 383 ∧ (3564 : ℕ) = 4 * 81 * 11 ∧ (14 : ℕ) = 2 * 7 ∧
      (145 : ℕ) = 12 ^ 2 + 1 ∧ (20 : ℕ) = 4 * 5 ∧ (383 : ℕ).Prime ∧
      ((3 : ℕ) = 3 ∧ (6 : ℕ) = 2 * 3 ∧ (54 : ℕ) = 2 * 3 ^ 3) := by
  norm_num

end RH.Thesis.Framework.YangMills
