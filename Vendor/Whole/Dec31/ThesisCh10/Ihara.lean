import Mathlib
import Vendor.Whole.Dec31.ThesisCh10.Colour
import Vendor.Whole.Dec14.GapSurvival.GapSurvival
import Vendor.Whole.Dec30.OpenEnd.Resonances167
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 10 §10.1.4, §10.1.4b, §10.4.3: Bass–Hashimoto, the Ramanujan circle, the two walk counts

Thesis chapter 10 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2027-01-01_thesis_ch10_lean_todo.md`,
items 21, 25, 37–43, 47, 48, 142–144.

**The chapter's corrected identity (§10.1.4, §10.9).** `Γ_eff = log ζ_Ihara` as first displayed is withdrawn by the
chapter itself; what holds is the change of variable `z = t⁻¹ + qt`: `det(I − tB + qt²I) = t^H det(zI − B)`
(`bass_change`, every square matrix over every field), so `log det(zI − B) = log det(I − tB + 2t²I) − H log t`
(`log_bass`). With `t = 2^{−s}`, `z = 2^s + 2^{1−s}` (`fugacity`); the photon `z = 3` is `s = 1`.

**The Ramanujan circle.** For real `λ` with `|λ| ≤ 2√q` both roots of `1 − λt + qt² = 0` have `|t|² = 1/q`
(`ramanujan_circle`): if the roots are not real they are conjugate with product `1/q`; if they are real the
discriminant is zero and the double root is `λ/2q`. At 167 every eigenvalue but the photon's is in that range (the tree's
`RH.OpenEnd.Resonances.cusp_ramanujan`, Deligne through the tree's certificate), so 28 of the pencil's 30 roots lie on
`|t| = 1/√2` (`ramanujan_circle_167`); the photon's factor is `(1 − t)(1 − 2t)` (`eisenstein_roots`). `z = t⁻¹ + 2t` maps
that circle onto `[−2√2, 2√2]` (`circle_to_segment`): the chapter's "the Ramanujan circle is the critical line".

**The two non-backtracking counts (§10.4.3).** The chapter's `N_{B_k} = Tr p_k(B)` (`p_k = Bp_{k−1} − 2p_{k−2}`,
Chebyshev U) and Ihara's `N_k = Tr s_k(B) + (E − V)(1 + (−1)^k)` (`s_k = α^k + β^k`, Chebyshev T) are different sequences:
`s_k = p_k − 2p_{k−2}` (`s_eq_p`), and on `B₂(167)` they agree at `k = 1` only, for `1 ≤ k ≤ 9`; `N_{B_6} = 144` while
`N_6 = 83`, `N_7 = 144` (`two_counts`). The walk counts are the coefficients of the inverse of Bass's matrix
`1 − tB + qt²` (`bass_resolvent`, as a finite identity).
-/

namespace RH.ThesisCh10.Ihara

open Matrix Complex
open RH.Thesis.Framework.Brandt (B167)
open RH.ThesisCh10.Colour (pk)

/-! ## 1. Bass–Hashimoto and the fugacity -/

/-- **The Bass–Hashimoto change of variable** (item 37): `det(I − tB + qt²I) = t^n det((t⁻¹ + qt)I − B)`. -/
theorem bass_change {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n K) (q t : K)
    (ht : t ≠ 0) :
    (1 - t • B + (q * t ^ 2) • (1 : Matrix n n K)).det = t ^ Fintype.card n * ((t⁻¹ + q * t) • (1 : Matrix n n K) - B).det := by
  have h : (1 - t • B + (q * t ^ 2) • (1 : Matrix n n K)) = t • ((t⁻¹ + q * t) • (1 : Matrix n n K) - B) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  rw [h, det_smul]

/-- **The sign of §10.1.4** (item 38): `log det(zI − B) = log det(I − tB + 2t²I) − H log t` at `z = t⁻¹ + 2t`, `t > 0`. -/
theorem log_bass {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) {t : ℝ} (ht : 0 < t)
    (hd : ((t⁻¹ + 2 * t) • (1 : Matrix n n ℝ) - B).det ≠ 0) :
    Real.log ((t⁻¹ + 2 * t) • (1 : Matrix n n ℝ) - B).det =
      Real.log (1 - t • B + (2 * t ^ 2) • (1 : Matrix n n ℝ)).det - Fintype.card n * Real.log t := by
  rw [bass_change B 2 t ht.ne', Real.log_mul (pow_ne_zero _ ht.ne') hd, Real.log_pow]
  ring

/-- **The fugacity** (item 39): `t = 2^{−s}` gives `t⁻¹ + 2t = 2^s + 2^{1−s}`. -/
theorem fugacity (s : ℝ) : ((2 : ℝ) ^ (-s))⁻¹ + 2 * (2 : ℝ) ^ (-s) = (2 : ℝ) ^ s + (2 : ℝ) ^ (1 - s) := by
  rw [Real.rpow_neg (by norm_num), inv_inv, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_neg (by norm_num)]

/-- The photon: `s = 1` is `z = 3`. -/
theorem fugacity_photon : (2 : ℝ) ^ (1 : ℝ) + (2 : ℝ) ^ (1 - 1 : ℝ) = 3 := by norm_num

/-! ## 2. The Ramanujan circle -/

/-- **The Ramanujan circle** (item 40): for real `λ`, `|λ| ≤ 2√q`, every complex root of `1 − λt + qt² = 0` has
`|t|² = 1/q`. -/
theorem ramanujan_circle {l q : ℝ} (hq : 0 < q) (hl : |l| ≤ 2 * Real.sqrt q) {t : ℂ}
    (ht : 1 - l * t + q * t ^ 2 = 0) : Complex.normSq t = 1 / q := by
  have hre := congrArg Complex.re ht
  have him := congrArg Complex.im ht
  simp [pow_two] at hre him
  set a := t.re; set b := t.im
  have hl2 : l ^ 2 ≤ 4 * q := by
    have h0 : 0 ≤ 2 * Real.sqrt q := by positivity
    have := pow_le_pow_left₀ (abs_nonneg l) hl 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hq.le] at this; linarith
  have key : 2 * q * a = l := by
    by_cases hb : b = 0
    · rw [hb] at hre
      have hsq : (2 * q * a - l) ^ 2 ≤ 0 := by nlinarith
      have h0 : (2 * q * a - l) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      linarith
    · have : b * (2 * q * a - l) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hb
      · linarith
  rw [Complex.normSq_apply, eq_div_iff hq.ne']
  linear_combination -hre + a * key

/-- The photon's factor (item 41): `1 − 3t + 2t² = (1 − t)(1 − 2t)`, roots `1` and `1/2`. -/
theorem eisenstein_roots (t : ℂ) : 1 - 3 * t + 2 * t ^ 2 = (1 - t) * (1 - 2 * t) := by ring

open RH.GapSurvival (spec167) in
/-- **At 167** (item 41): every root of `1 − λᵢt + 2t² = 0` at an eigenvalue other than the photon's has `|t|² = 1/2`. -/
theorem ramanujan_circle_167 (i : Fin 15) (h3 : spec167 i ≠ 3) {t : ℂ} (ht : 1 - spec167 i * t + 2 * t ^ 2 = 0) :
    Complex.normSq t = 1 / 2 :=
  ramanujan_circle (by norm_num) (RH.OpenEnd.Resonances.cusp_ramanujan i h3) ht

/-- **The circle goes to the segment** (item 42): `t = (cos θ + i sin θ)/√q` gives `t⁻¹ + qt = 2√q cos θ`. -/
theorem circle_to_segment {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    let t : ℂ := (Real.cos θ + Real.sin θ * I) / (Real.sqrt q : ℂ)
    t⁻¹ + q * t = (2 * Real.sqrt q * Real.cos θ : ℝ) := by
  intro t
  have hs : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hsq : (Real.sqrt q : ℂ) ^ 2 = q := by exact_mod_cast Real.sq_sqrt hq.le
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hinv : t⁻¹ = (Real.sqrt q : ℂ) * (Real.cos θ - Real.sin θ * I) := by
    apply inv_eq_of_mul_eq_one_right
    simp only [t]
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hs]
    linear_combination (Real.sqrt q : ℂ) * hcs - (Real.sqrt q : ℂ) * (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  rw [hinv]
  simp only [t]
  push_cast
  rw [← hsq]
  field_simp
  ring

/-- Item 43: `E − V = (Σ B_ij)/2 − 15 = 15/2`. -/
theorem ihara_exponent : ((∑ i, ∑ j, B167 i j : ℤ) : ℚ) / 2 - 15 = 15 / 2 := by
  have : (∑ i, ∑ j, B167 i j : ℤ) = 45 := by decide
  rw [this]; norm_num

/-! ## 3. The walk vector and the two counts -/

/-- **The walk vector** (items 21, 48): `Tr p_k(B) = 15, 4, 20, 18, 38, 60, 144, 264` for `k = 0…7`. -/
theorem nb_vector :
    (pk 0).trace = 15 ∧ (pk 1).trace = 4 ∧ (pk 2).trace = 20 ∧ (pk 3).trace = 18 ∧ (pk 4).trace = 38 ∧
      (pk 5).trace = 60 ∧ (pk 6).trace = 144 ∧ (pk 7).trace = 264 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Item 25: `20 = 4·5`, `18 = 3·6`, `144 = 12²`, `137 = 144 − 7`. -/
theorem dictionary_arith : (20 : ℕ) = 4 * 5 ∧ (18 : ℕ) = 3 * 6 ∧ (144 : ℕ) = 12 ^ 2 ∧ (137 : ℕ) = 144 - 7 := by decide

/-- The Chebyshev-U recursion in any commutative ring: `p₀ = 1`, `p₁ = x`, `p_{k+2} = xp_{k+1} − qp_k`. -/
def pR {R : Type*} [CommRing R] (x q : R) : ℕ → R
  | 0 => 1
  | 1 => x
  | k + 2 => x * pR x q (k + 1) - q * pR x q k

/-- **`p₆(x) = x⁶ − 10x⁴ + 24x² − 8`** at `q = 2` (item 47). -/
theorem p6_poly {R : Type*} [CommRing R] (x : R) : pR x 2 6 = x ^ 6 - 10 * x ^ 4 + 24 * x ^ 2 - 8 := by
  simp only [pR]; ring

/-- **`N_{B_6} = σ₆ − 10σ₄ + 24σ₂ − 8·15 = 1844 − 2780 + 1200 − 120 = 144`** (item 47). -/
theorem nb6_chebyshev :
    (pk 6).trace = (B167 ^ 6).trace - 10 * (B167 ^ 4).trace + 24 * (B167 ^ 2).trace - 8 * 15 ∧
      (B167 ^ 6).trace = 1844 ∧ (B167 ^ 4).trace = 278 ∧ (B167 ^ 2).trace = 50 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The Chebyshev-T recursion on `B₂(167)`: `s₀ = 2`, `s₁ = B`, `s_{k+2} = Bs_{k+1} − 2s_k` (`s_k = Σ α^k + β^k`). -/
def sk : ℕ → Matrix (Fin 15) (Fin 15) ℤ
  | 0 => 2
  | 1 => B167
  | k + 2 => B167 * sk (k + 1) - 2 • sk k

/-- Ihara's count `N_k = Tr s_k + (E − V)(1 + (−1)^k)`, `E − V = 15/2`. -/
def nI (k : ℕ) : ℤ := (sk k).trace + if k % 2 = 0 then 15 else 0

/-- **The two counts are different sequences** (item 142): `N_k = 4, 5, 10, 13, 24, 83, 144, 173, 622`,
`N_{B_k} = 4, 20, 18, 38, 60, 144, 264, 446, 1150` for `k = 1…9`; they agree only at `k = 1`. -/
theorem two_counts :
    (List.range 9).map (fun k => nI (k + 1)) = [4, 5, 10, 13, 24, 83, 144, 173, 622] ∧
      (List.range 9).map (fun k => (pk (k + 1)).trace) = [4, 20, 18, 38, 60, 144, 264, 446, 1150] ∧
      ∀ k ∈ Finset.Icc 1 9, nI k = (pk k).trace → k = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **`s_k = p_k − 2p_{k−2}`** (item 143). -/
theorem s_eq_p (k : ℕ) : sk (k + 2) = pk (k + 2) - 2 • pk k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => decide +kernel
    | 1, _ => decide +kernel
    | k + 2, ih =>
      show sk (k + 4) = pk (k + 4) - 2 • pk (k + 2)
      have es : sk (k + 4) = B167 * sk (k + 3) - 2 • sk (k + 2) := rfl
      have h3 : sk (k + 3) = pk (k + 3) - 2 • pk (k + 1) := ih (k + 1) (by omega)
      have h2 : sk (k + 2) = pk (k + 2) - 2 • pk k := ih k (by omega)
      have e4 : pk (k + 4) = B167 * pk (k + 3) - 2 • pk (k + 2) := rfl
      have hP : pk (k + 2) = B167 * pk (k + 1) - 2 • pk k := rfl
      rw [es, h3, h2, e4, hP]
      simp only [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul]
      abel

/-- **The walk counts are the coefficients of the inverse of Bass's matrix** (item 144), as a finite identity in any
commutative ring: `(1 − tx + qt²) Σ_{k ≤ K} p_k t^k = 1 − p_{K+1}t^{K+1} + q p_K t^{K+2}`. -/
theorem bass_resolvent {R : Type*} [CommRing R] (x q t : R) (K : ℕ) :
    (1 - t * x + q * t ^ 2) * ∑ k ∈ Finset.range (K + 1), pR x q k * t ^ k =
      1 - pR x q (K + 1) * t ^ (K + 1) + q * pR x q K * t ^ (K + 2) := by
  induction K with
  | zero => simp [pR]; ring
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [pR]
    ring

end RH.ThesisCh10.Ihara
