import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.Cascade
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 11 (September text): the tables, the angles and the arithmetic

Source: `thesis_final/11_qm_brandt_arithmetic/chapter.md` at `df9e46f0c`. Work list `dag/plans/2027-01-01_thesis_ch11_lean_todo.md`,
items 62, 115–120, 123, 128, 131, 146–149, 171–177, 193, 194, 202, 218, 219, 222.

* **§11.5.2i, the prime on the `A₂` hexagon.** The norm-`n` vectors of `x² − xy + y²` lie in the box `3x² ≤ 4n` (`a2_box`); there are
  `0, 6, 0, 12, 12` at `n = 2, 3, 5, 7, 13` and none at `107, 167`, twelve at `349` (`a2_shells`), as `6(1 + χ₃(p))` says. Frobenius
  acts on the winding by `k ↦ pk mod 6`: `p ≡ 5` reverses, `p ≡ 1` keeps (`frobenius_winding`); the levels' residues
  (`level_residues`); `107` three ways and `428 = 429 − 1` (`depth_three_routes`).
* **The tower entropy** `N₋ = (H − tr W)/2 = 2, 6, 5, 11` at 167, 197, 263, 349, total `24` (`tower_entropy`, from the tree's
  `fricke_fixed`).
* **§11.6.8b, the Schwarzschild profile is the definition**: with `r/r_s := Δ(13)/Δ(q)`, `1 − Δ(q)/Δ(13) = 1 − r_s/r` for every
  positive `Δ` (`profile_is_definition`); it tests nothing about Schwarzschild.
* **§11.5.3 and §11.6.3, the walk budget**: `n_s² + n_i² = q²` gives `n_s n_i ≤ q²/2`, equality iff `n_s = n_i`; `2/q² = ½` at 2,
  `2/9` at 3 (`walk_budget`); `n_i = √(9 − n_s²) = 3√(1 − (n_s/3)²)` (`time_dilation`).
* **§11.6.2, §11.6.4, the angles**: `2cos(2π/3) = −1`, `2cos(2π/5) = 1/φ`, `2cos(2π/8) = √2`, `2cos(π/3) = 1` (`crystallographic`);
  the deficits `φ² − 2 = 1/φ > 0`, `φ² − 3 = −1/φ² < 0`, `φ² − 5 = φ − 4`, `φ² − 7 = φ − 6` (`deficits`); `cos²(arctan φ) = (3 − φ)/5`
  (`wick_cos_sq`).
* **The rest**: Pillar 3's squares and `144 − 7 = 137` (`pillar_three`; the α reading is speculative), the Gram block `G₁₆₇`
  (`gram_167`), the BTZ phases (`btz_phases`), `K = 1/5808` (`lipschitz_5808`; the mixing-time match is speculative), the Hawking
  rewrite (`hawking_rewrite`), `J = ħ` at the Planck mass (`planck_extremal`), the weak field `(1 + 2ϕ)(1 − 2ϕ) = 1 − 4ϕ²`
  (`weak_field_product`), the Stelle and BCJ integers (`stelle_integers`), the Galois-orbit sums (`orbit_dims`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh11.Tables

open Real

/-! ## The `A₂` shells -/

/-- **The box**: `x² − xy + y² = n` forces `3x² ≤ 4n` and `3y² ≤ 4n`. -/
theorem a2_box {x y n : ℤ} (h : x ^ 2 - x * y + y ^ 2 = n) : 3 * x ^ 2 ≤ 4 * n ∧ 3 * y ^ 2 ≤ 4 * n := by
  constructor <;> nlinarith [sq_nonneg (x - 2 * y), sq_nonneg (2 * x - y)]

/-- The number of `(x, y)` with `|x|, |y| ≤ b` and `x² − xy + y² = n`. -/
def shell (n : ℤ) (b : ℕ) : ℕ :=
  ((Finset.range (2 * b + 1) ×ˢ Finset.range (2 * b + 1)).filter fun p : ℕ × ℕ =>
    ((p.1 : ℤ) - b) ^ 2 - ((p.1 : ℤ) - b) * ((p.2 : ℤ) - b) + ((p.2 : ℤ) - b) ^ 2 = n).card

/-- **The shells** (boxes from `a2_box`): `0, 6, 0, 12, 12` at `n = 2, 3, 5, 7, 13`, `0` at `107` and `167`, `12` at `349`. -/
theorem a2_shells : shell 2 2 = 0 ∧ shell 3 2 = 6 ∧ shell 5 3 = 0 ∧ shell 7 4 = 12 ∧ shell 13 5 = 12 ∧ shell 107 12 = 0 ∧
    shell 167 15 = 0 ∧ shell 349 22 = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Frobenius on the winding**: multiplication by `5` on `ℤ/6` is `k ↦ −k`, by `1` the identity; and `2 − ζ^k − ζ^{−k}` is even
in `k`, so the chiral pair keeps its energy. -/
theorem frobenius_winding : (∀ k : ZMod 6, (5 : ZMod 6) * k = -k) ∧ (∀ k : ZMod 6, (1 : ZMod 6) * k = k) ∧
    ∀ p : ℕ, p % 6 = 5 → (p : ZMod 6) = 5 := by
  refine ⟨by decide, by decide, fun p hp => ?_⟩
  rw [← ZMod.natCast_mod, hp]; rfl

/-- **The levels' residues**: `167, 197, 263 ≡ 5 (6)` and `≡ ±2 (5)` (inert in `ℚ(√5)`); `349 ≡ 1 (6)` and `≡ −1 (5)` (split);
`107 ≡ 2 (3)`, `≡ 5 (6)`; the force primes `2, 3, 5, 7 ≡ 2, 0, 2, 1 (3)`. -/
theorem level_residues :
    (167 % 6, 197 % 6, 263 % 6, 349 % 6) = (5, 5, 5, 1) ∧ (167 % 5, 197 % 5, 263 % 5, 349 % 5) = (2, 2, 3, 4) ∧
      (107 % 3, 107 % 6) = (2, 5) ∧ (2 % 3, 3 % 3, 5 % 3, 7 % 3) = (2, 0, 2, 1) := by decide

/-- **The depth three ways and the closure**: `Z_A n_c² − 1 = N_{B6} − (Z_B² + 1) = 2F₁₀ − F₄ = 107`; `4·107 = 428 = 429 − 1`,
`lcm(3, 143) = 429`; `H(107) = 10 = T₄`. -/
theorem depth_three_routes : 12 * 3 ^ 2 - 1 = 107 ∧ 144 - (6 ^ 2 + 1) = 107 ∧ 2 * Nat.fib 10 - Nat.fib 4 = 107 ∧
    4 * 107 = 428 ∧ 428 = 429 - 1 ∧ Nat.lcm 3 143 = 429 ∧ 4 * 5 / 2 = 10 := by decide

open RH.FillM8 RH.ThesisCh4 RH.ThesisCh4.Cascade in
/-- **The tower entropy**: `N₋ = (H − tr W)/2` with `tr W = 11, 5, 13, 7` (the tree's `fricke_fixed`) and `H = 15, 17, 23, 29` gives
`N₋ = 2, 6, 5, 11`, total `24`. -/
theorem tower_entropy :
    2 * 2 + fixCount c167 = 15 ∧ 2 * 6 + fixCount c197 = 17 ∧ 2 * 5 + fixCount c263 = 23 ∧ 2 * 11 + fixCount c349 = 29 ∧
      2 + 6 + 5 + 11 = 24 := by
  have h := fricke_fixed
  simp only [Prod.mk.injEq] at h
  omega

/-! ## The Schwarzschild profile -/

/-- **The profile is the definition rewritten**: for `Δq, Δ13 > 0`, with `r/r_s := Δ13/Δq`, `1 − Δq/Δ13 = 1 − 1/(r/r_s)`. -/
theorem profile_is_definition {Δq Δ13 : ℝ} (hq : 0 < Δq) (h13 : 0 < Δ13) :
    1 - Δq / Δ13 = 1 - 1 / (Δ13 / Δq) := by
  rw [one_div_div]

/-- `Δ(13) = (√13 − 1)² = 14 − 2√13` and `Δ(2) = 3 − 2√2`. -/
theorem gap_values : (√13 - 1) ^ 2 = 14 - 2 * √13 ∧ (√2 - 1) ^ 2 = 3 - 2 * √2 := by
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [h13, h2]

/-! ## The walk budget -/

/-- **The ½**: `a² + b² = q²` gives `ab ≤ q²/2`, equal iff `a = b`; `2/q² = 1/2` at `q = 2` and `2/9` at `q = 3`. -/
theorem walk_budget {a b q : ℝ} (h : a ^ 2 + b ^ 2 = q ^ 2) :
    a * b ≤ q ^ 2 / 2 ∧ (a * b = q ^ 2 / 2 ↔ a = b) ∧ (2 : ℝ) / 2 ^ 2 = 1 / 2 ∧ (2 : ℝ) / 3 ^ 2 = 2 / 9 := by
  refine ⟨by nlinarith [sq_nonneg (a - b)], ⟨fun e => ?_, fun e => by subst e; nlinarith⟩, by norm_num, by norm_num⟩
  have : (a - b) ^ 2 = 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-- **Route A**: `n_s² + n_i² = 9`, `n_i ≥ 0` give `n_i = 3√(1 − (n_s/3)²)`, the time dilation with `v/c = n_s/3`. -/
theorem time_dilation {ns ni : ℝ} (h : ns ^ 2 + ni ^ 2 = 9) (hi : 0 ≤ ni) : ni = 3 * √(1 - (ns / 3) ^ 2) := by
  have e : 1 - (ns / 3) ^ 2 = (ni / 3) ^ 2 := by field_simp; linarith
  rw [e, Real.sqrt_sq (by positivity)]; ring

/-! ## The angles -/

/-- **The crystallographic values**: `2cos(2π/3) = −1`, `2cos(2π/5) = 1/φ`, `2cos(2π/8) = √2`, `2cos(π/3) = 1`. -/
theorem crystallographic : 2 * cos (2 * π / 3) = -1 ∧ 2 * cos (2 * π / 5) = goldenRatio⁻¹ ∧ 2 * cos (2 * π / 8) = √2 ∧
    2 * cos (π / 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five, inv_goldenRatio, goldenConj]
    nlinarith [h5]
  · rw [show 2 * π / 8 = π / 4 by ring, Real.cos_pi_div_four]; ring
  · rw [Real.cos_pi_div_three]; norm_num

/-- **The deficits** `φ² − q`: `φ² − 2 = 1/φ > 0` (EM, expanding), `φ² − 3 = −1/φ² < 0` (YM), `φ² − 5 = φ − 4`, `φ² − 7 = φ − 6`;
the sign changes between `q = 2` and `q = 3`. -/
theorem deficits : goldenRatio ^ 2 - 2 = goldenRatio⁻¹ ∧ goldenRatio ^ 2 - 3 = -(goldenRatio⁻¹) ^ 2 ∧
    goldenRatio ^ 2 - 5 = goldenRatio - 4 ∧ goldenRatio ^ 2 - 7 = goldenRatio - 6 ∧ 0 < goldenRatio ^ 2 - 2 ∧
    goldenRatio ^ 2 - 3 < 0 := by
  have hs := goldenRatio_sq
  have hi : goldenRatio⁻¹ = goldenRatio - 1 := by
    rw [inv_goldenRatio, goldenConj, goldenRatio]; ring
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  refine ⟨by rw [hs, hi]; ring, by rw [hi, hs]; nlinarith [hs], by rw [hs]; ring, by rw [hs]; ring, by rw [hs]; linarith,
    by rw [hs]; linarith⟩

/-- **The Wick angle**: `cos²(arctan φ) = (3 − φ)/5`. -/
theorem wick_cos_sq : cos (arctan goldenRatio) ^ 2 = (3 - goldenRatio) / 5 := by
  have hs := goldenRatio_sq
  have h1 : (0 : ℝ) < 1 + goldenRatio ^ 2 := by positivity
  rw [Real.cos_arctan, div_pow, Real.sq_sqrt h1.le, one_pow, hs]
  have : (2 + goldenRatio) ≠ 0 := by have := goldenRatio_pos; linarith
  rw [show 1 + (goldenRatio + 1) = 2 + goldenRatio by ring, div_eq_div_iff this (by norm_num)]
  linear_combination hs

/-! ## The rest -/

/-- **Pillar 3's squares** at `S = 3, 7, 11`: `(S + 1)² = 16, 64, 144`, `(2S + 1)² = 49, 225, 529`; `1/(S + 1) = 1/4, 1/12` at
`S = 3, 11`, with `S + 1 = d/2`; `(S₂₄ + 1)² − (2S₈ + 1) = 137` (the α reading of this is speculative). -/
theorem pillar_three :
    ((3 + 1) ^ 2, (7 + 1) ^ 2, (11 + 1) ^ 2) = (16, 64, 144) ∧ ((2 * 3 + 1) ^ 2, (2 * 7 + 1) ^ 2, (2 * 11 + 1) ^ 2) = (49, 225, 529) ∧
      (3 + 1 = 8 / 2 ∧ 11 + 1 = 24 / 2) ∧ (11 + 1) ^ 2 - (2 * 3 + 1) = 137 ∧ (144 : ℕ) - 7 = 137 := by decide

/-- **The Gram block** `G₁₆₇ = [[84, 167], [167, 334]]`: `det = 167`, `tr = 418 = 2·11·19`, and
`G = 209I + 167σ_x − 125σ_z` with no `iσ_y` part. -/
theorem gram_167 : (!![84, 167; 167, 334] : Matrix (Fin 2) (Fin 2) ℤ).det = 167 ∧
    (!![84, 167; 167, 334] : Matrix (Fin 2) (Fin 2) ℤ).trace = 418 ∧ 418 = 2 * 11 * 19 ∧
    (!![84, 167; 167, 334] : Matrix (Fin 2) (Fin 2) ℤ) = 209 • 1 + 167 • !![0, 1; 1, 0] - 125 • !![1, 0; 0, -1] := by
  refine ⟨by rw [Matrix.det_fin_two]; decide, by decide, by decide, by decide⟩

/-- **The BTZ phases** `e^{iπΔ/2} = −1, −i, 1` at `Δ = 2, 3, 4`. -/
theorem btz_phases : Complex.exp (π * Complex.I * 2 / 2) = -1 ∧ Complex.exp (π * Complex.I * 3 / 2) = -Complex.I ∧
    Complex.exp (π * Complex.I * 4 / 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (π : ℂ) * Complex.I * 2 / 2 = π * Complex.I by ring, Complex.exp_pi_mul_I]
  · rw [show (π : ℂ) * Complex.I * 3 / 2 = π * Complex.I + π / 2 * Complex.I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  · rw [show (π : ℂ) * Complex.I * 4 / 2 = 2 * π * Complex.I by ring, Complex.exp_two_pi_mul_I]

/-- **The Banach constant** `K = 3/(Z_Aβ₀)² = 3/132² = 1/5808` (the match of `log 5808` to the Banach step count is speculative). -/
theorem lipschitz_5808 : (3 : ℚ) / (12 * 11) ^ 2 = 1 / 5808 := by norm_num

/-- **The Hawking rewrite**: `ħc³/(8πGM) = (ħc/a)/(4π) · (a/r_s)` with `r_s = 2GM/c²`. -/
theorem hawking_rewrite {ħ c G M a : ℝ} (hc : c ≠ 0) (hG : G ≠ 0) (hM : M ≠ 0) (ha : a ≠ 0) :
    ħ * c ^ 3 / (8 * π * G * M) = ħ * c / a / (4 * π) * (a / (2 * G * M / c ^ 2)) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **`J = ħ` at the extremal Planck mass**: `GM²/c = ħ` when `M² = ħc/G`; then `c_L = 12J/ħ = 12`. -/
theorem planck_extremal {ħ c G M : ℝ} (hc : c ≠ 0) (hG : G ≠ 0) (hħ : ħ ≠ 0) (hM : M ^ 2 = ħ * c / G) :
    G * M ^ 2 / c = ħ ∧ 12 * (G * M ^ 2 / c) / ħ = 12 := by
  have e : G * M ^ 2 / c = ħ := by rw [hM]; field_simp
  exact ⟨e, by rw [e]; field_simp⟩

/-- **The weak field**: `(−g₀₀)g_rr = (1 + 2ϕ)(1 − 2ϕ) = 1 − 4ϕ²`. -/
theorem weak_field_product (ϕ : ℝ) : (1 + 2 * ϕ) * (1 - 2 * ϕ) = 1 - 4 * ϕ ^ 2 := by ring

/-- **The Stelle and BCJ integers**: `a₄ = 38 = 27 + 11`, Weyl `18 = 3·6`; kinematic squares `5² = 25`, `6² = 36 = 3·12`;
`σ₁S = 20`, `n_cZ_B = 18`, `18² = 324`; `|det B₂(167)| = 27 = 3³`. -/
theorem stelle_integers : (38 : ℕ) = 27 + 11 ∧ (18 : ℕ) = 3 * 6 ∧ (5 : ℕ) ^ 2 = 25 ∧ (6 : ℕ) ^ 2 = 36 ∧ (36 : ℕ) = 3 * 12 ∧
    (4 : ℕ) * 5 = 20 ∧ (18 : ℕ) ^ 2 = 324 ∧ (27 : ℕ) = 3 ^ 3 := by decide

/-- **The Galois-orbit dimensions sum to the genus** `H − 1`: `2 + 12 = 14`, `1 + 5 + 10 = 16`, `5 + 17 = 22`, `11 + 17 = 28`;
no part is `4`. -/
theorem orbit_dims : 2 + 12 = 15 - 1 ∧ 1 + 5 + 10 = 17 - 1 ∧ 5 + 17 = 23 - 1 ∧ 11 + 17 = 29 - 1 ∧
    4 ∉ ([2, 12, 1, 5, 10, 5, 17, 11, 17] : List ℕ) := by decide

end RH.ThesisCh11.Tables
