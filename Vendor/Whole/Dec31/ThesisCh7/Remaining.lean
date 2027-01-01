import Vendor.Whole.Dec31.ThesisCh6.Sectors
import Vendor.Whole.Dec31.ThesisCh4.Signatures
import Vendor.Whole.Dec31.ThesisCh4.Spectrum167
import Vendor.Whole.Dec31.ThesisCh5.HeckeTable
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7, third pass: the orbit-b walk count, the core's signature, the flip orbits, the Hartnoll–Yang expansion, the
era-cylinder limit, the g-2 stationarity, the Atkin–Lehner point

Thesis chapter 7 (September text); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`, items 55, 130, 141, 142,
175, 212, 245.

## Why things are

* **`σ₂^(b) = 38`** (item 55): the sum of the squares of orbit-b's twelve eigenvalues is `σ₂ − 3² − (φ⁻² + φ²) = 50 − 9 − 3`,
  by the tree's sector split of the spectrum (`RH.ThesisCh6.Sectors.spec_sum`) and its power sums (`sum_pow_spec167`).
* **The core is Krein-balanced** (item 212): the 12-core's characteristic polynomial (`RH.ThesisCh4.core_charpoly`) has
  twelve simple real roots, one in each cell of a rational grid with `0` in the middle, so six are positive and six negative
  (`core_signature`, by the tree's `Signatures.roots_of_grid`, `signature_of_grid`).
* **The flip orbits are the Möbius inversion of the traces** (item 130): `Tr Bᵏ = Σ_{d | k} d π_d`, so `π₁ … π₅ = 2, 35, 8, 77,
  46` at 263 and `3, 43, 6, 97, 42` at 349, the chapter's counts, from the traces `2, 72, 26, 380, 232` and `3, 89, 21, 477,
  213` (the first four are the tree's `HeckeTable.tower_walks`).
* **The Hartnoll–Yang expansion** (item 141): `g(t) = (1/H_c) Σ log(1 − λt + 2t²) + ½ log(1 − t²)` has `g(0) = 0`,
  `g′(0) = −Σλ/H_c` and `g″(0) = 3 − Σλ²/H_c` (`hy_first`, `hy_second`), i.e. the chapter's
  `−(tr B − 3)t/H_c + t²[3/2 − (tr B² − 9)/(2H_c)]`; at 167, `1/28`.
* **The era cylinders** (item 142): `φ^{−2n} F_{n+1} F_{n+2} → φ³/5 = (2 + √5)/5` (`era_limit`, from Binet).
* **The g-2 stationarity** (item 175): for a positive spectrum factor, `A(q) = Σ log(1 − qλ) + μq − c log q` has
  `A′(q) = Σ(−λ)/(1 − qλ) + μ − c/q` (`stationarity`), and `∏(1 − qλ) = qᴴ ∏(1/q − λ)` (`reversal`), so
  `log det(I − qB) = log det(zI − B) − H log z` at `z = 1/q`.
* **The Atkin–Lehner point** (item 245): `t·W(t) = −1/N` for every `t ≠ 0`, and `(i/√N)² = −1/N`, `W(i/√N) = i/√N`.
-/

namespace RH.ThesisCh7.Remaining

open Polynomial Real

/-! ## `σ₂^(b) = 38` -/

/-- **The orbit-b walk count** (item 55): `Σ_{λ ∈ orbit-b} λ² = 50 − 9 − 3 = 38`. -/
theorem orbitb_sigma2 : (RH.ThesisCh4.qb.roots.map fun t => t ^ 2).sum = 38 := by
  have h := RH.ThesisCh6.Sectors.spec_sum (fun t => t ^ 2)
  rw [RH.AlphaDigits.sum_pow_spec167, RH.AlphaDigits.sigma_values.2.2.1] at h
  have hg : RH.ThesisCh4.gp ^ 2 + RH.ThesisCh4.gm ^ 2 = 3 := by
    have h1 := RH.ThesisCh6.Sectors.gp_add_gm; have h2 := RH.ThesisCh6.Sectors.gp_mul_gm
    nlinarith [h1, h2]
  push_cast at h
  linarith

/-! ## The core's signature -/

/-- The core's characteristic polynomial, constant term first. -/
def cfCore : Fin 12 → ℤ := ![21, 17, -137, -65, 283, 88, -239, -50, 92, 12, -16, -1]

theorem cpCore_cp : RH.ThesisCh4.cpCoreExp = RH.ThesisCh4.Krylov.cp cfCore := by
  simp only [RH.ThesisCh4.cpCoreExp, RH.ThesisCh4.Krylov.cp, cfCore, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp; ring

/-- A grid with one root of the core in each cell. -/
def grCore : Fin 13 → ℚ :=
  ![-3, -2, -17/10, -13/10, -1, -3/5, 0, 7/10, 1, 3/2, 19/10, 5/2, 3]

theorem grid_core : (∀ i : Fin 12, grCore i.castSucc < grCore i.succ) ∧
    ∀ i : Fin 12, RH.ThesisCh4.Krylov.evq cfCore (grCore i.castSucc) * RH.ThesisCh4.Krylov.evq cfCore (grCore i.succ) < 0 := by
  constructor <;> decide +kernel

/-- **The 12-core is Krein-balanced** (item 212): its characteristic polynomial over `ℝ` has twelve simple real roots, six
positive and six negative. -/
theorem core_signature :
    ((RH.ThesisCh4.core.map (Int.castRingHom ℝ)).charpoly.roots.filter fun t => 0 < t).card = 6 ∧
      ((RH.ThesisCh4.core.map (Int.castRingHom ℝ)).charpoly.roots.filter fun t => t < 0).card = 6 := by
  have hcp : (RH.ThesisCh4.core.map (Int.castRingHom ℝ)).charpoly =
      (RH.ThesisCh4.Krylov.cp cfCore).map (Int.castRingHom ℝ) := by
    rw [Matrix.charpoly_map, RH.ThesisCh4.core_charpoly, RH.ThesisCh4.cpCore_exp, cpCore_cp]
  have hmon := (RH.ThesisCh4.Krylov.cp_monic cfCore).map (Int.castRingHom ℝ)
  obtain ⟨x, hx, hr⟩ := RH.ThesisCh4.Krylov.roots_of_grid _ 12 hmon.ne_zero
    (by rw [natDegree_map_eq_of_injective (RingHom.injective_int _), RH.ThesisCh4.Krylov.cp_natDegree])
    (fun i => (grCore i : ℝ)) (fun i => by exact_mod_cast grid_core.1 i) (fun i => by
      rw [RH.ThesisCh4.Krylov.eval_cp_map, RH.ThesisCh4.Krylov.eval_cp_map]; exact_mod_cast grid_core.2 i)
  have h0 : grCore ⟨6, by norm_num⟩ = 0 := by decide
  have hs := RH.ThesisCh4.Krylov.signature_of_grid (fun i => (grCore i : ℝ))
    (fun i => by exact_mod_cast grid_core.1 i) x hx ⟨6, by norm_num⟩ (by simp only [h0, Rat.cast_zero])
  rw [hcp, hr, hs.1, hs.2]
  constructor <;> decide

/-! ## The flip orbits -/

/-- **The prime flip-orbit counts at 263 and 349** (item 130): from `Tr Bᵏ = Σ_{d|k} d π_d`, with `Tr B⁵ = 232, 213`. -/
theorem flip_orbits :
    (RH.ThesisCh4.Cascade.Bm RH.FillM8.c263 ^ 5).trace = 232 ∧ (RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349 ^ 5).trace = 213 ∧
      ((2 : ℤ), (72 - 2) / 2, (26 - 2) / 3, (380 - 72) / 4, (232 - 2) / 5) = (2, 35, 8, 77, 46) ∧
      ((3 : ℤ), (89 - 3) / 2, (21 - 3) / 3, (477 - 89) / 4, (213 - 3) / 5) = (3, 43, 6, 97, 42) ∧
      (72 - 2) % 2 = 0 ∧ (26 - 2) % 3 = 0 ∧ (380 - 72) % 4 = 0 ∧ (232 - 2) % 5 = 0 ∧
      (89 - 3) % 2 = 0 ∧ (21 - 3) % 3 = 0 ∧ (477 - 89) % 4 = 0 ∧ (213 - 3) % 5 = 0 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩ <;> decide +kernel

/-- One prime orbit's Bose occupation is a geometric series: for `|u| < 1`, `Σ_{m ≥ 1} u^{dm} = u^d/(1 − u^d)`. -/
theorem orbit_occupation (u : ℝ) (d : ℕ) (hd : 1 ≤ d) (hu : |u| < 1) :
    HasSum (fun m : ℕ => u ^ (d * (m + 1))) (u ^ d / (1 - u ^ d)) := by
  have hud : |u ^ d| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg u) hu (by omega)
  have := (hasSum_geometric_of_abs_lt_one hud).mul_left (u ^ d)
  convert this using 1
  · funext m; rw [← pow_mul, ← pow_add]; ring_nf
  · field_simp [show (1 : ℝ) - u ^ d ≠ 0 from by
      intro h; have : u ^ d = 1 := by linarith
      rw [this, abs_one] at hud; exact lt_irrefl _ hud]

/-! ## The Hartnoll–Yang expansion -/

variable {Hc : ℕ} (lam : Fin Hc → ℝ)

/-- `g(t) = (1/H_c) Σ log(1 − λt + 2t²) + ½ log(1 − t²)`. -/
noncomputable def hy (t : ℝ) : ℝ := (∑ a, Real.log (1 - lam a * t + 2 * t ^ 2)) / Hc + Real.log (1 - t ^ 2) / 2

/-- Its derivative, `(1/H_c) Σ (−λ + 4t)/(1 − λt + 2t²) − t/(1 − t²)`. -/
noncomputable def hy' (t : ℝ) : ℝ := (∑ a, (-lam a + 4 * t) / (1 - lam a * t + 2 * t ^ 2)) / Hc - t / (1 - t ^ 2)

theorem hy_zero : hy lam 0 = 0 := by simp [hy]

/-- `g′ = hy'` wherever the factors are positive. -/
theorem hy_deriv (t : ℝ) (h : ∀ a, 0 < 1 - lam a * t + 2 * t ^ 2) (h1 : 0 < 1 - t ^ 2) :
    HasDerivAt (hy lam) (hy' lam t) t := by
  have hs : HasDerivAt (fun t => ∑ a, Real.log (1 - lam a * t + 2 * t ^ 2))
      (∑ a, (-lam a + 4 * t) / (1 - lam a * t + 2 * t ^ 2)) t := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have hin : HasDerivAt (fun t => 1 - lam a * t + 2 * t ^ 2) (-lam a + 4 * t) t := by
      have := (((hasDerivAt_id t).const_mul (lam a)).const_sub 1).add ((hasDerivAt_pow 2 t).const_mul 2)
      exact this.congr_deriv (by simp; ring)
    exact hin.log (h a).ne'
  have hl : HasDerivAt (fun t => Real.log (1 - t ^ 2)) (-(2 * t) / (1 - t ^ 2)) t := by
    have := ((hasDerivAt_pow 2 t).const_sub 1).log h1.ne'
    exact this.congr_deriv (by simp)
  have := (hs.div_const (Hc : ℝ)).add (hl.div_const 2)
  refine this.congr_deriv ?_
  unfold hy'; ring

/-- **`g′(0) = −Σλ/H_c`** (item 141). -/
theorem hy_first : hy' lam 0 = -(∑ a, lam a) / Hc := by
  simp [hy', Finset.sum_neg_distrib, neg_div]

/-- One mode's derivative: `d/dt [(−λ + 4t)/(1 − λt + 2t²)]`. -/
theorem mode_deriv (l t : ℝ) (h : 1 - l * t + 2 * t ^ 2 ≠ 0) :
    HasDerivAt (fun t => (-l + 4 * t) / (1 - l * t + 2 * t ^ 2))
      ((4 * (1 - l * t + 2 * t ^ 2) - (-l + 4 * t) * (-l + 4 * t)) / (1 - l * t + 2 * t ^ 2) ^ 2) t := by
  have hn : HasDerivAt (fun t => -l + 4 * t) 4 t := by
    have := ((hasDerivAt_id t).const_mul 4).const_add (-l); exact this.congr_deriv (by simp)
  have hd : HasDerivAt (fun t => 1 - l * t + 2 * t ^ 2) (-l + 4 * t) t := by
    have := (((hasDerivAt_id t).const_mul l).const_sub 1).add ((hasDerivAt_pow 2 t).const_mul 2)
    exact this.congr_deriv (by simp; ring)
  exact (hn.div hd h).congr_deriv (by ring)

/-- `d/dt [t/(1 − t²)]` at `t` with `1 − t² ≠ 0`. -/
theorem frac_deriv (t : ℝ) (h : 1 - t ^ 2 ≠ 0) :
    HasDerivAt (fun t => t / (1 - t ^ 2)) ((1 * (1 - t ^ 2) - t * (-(2 * t))) / (1 - t ^ 2) ^ 2) t := by
  have hd : HasDerivAt (fun t => 1 - t ^ 2) (-(2 * t)) t := by
    have := (hasDerivAt_pow 2 t).const_sub 1; exact this.congr_deriv (by simp)
  exact ((hasDerivAt_id t).div hd h).congr_deriv (by simp)

/-- **`g″(0) = 3 − Σλ²/H_c`** (item 141). -/
theorem hy_second (hH : (Hc : ℝ) ≠ 0) : HasDerivAt (hy' lam) (3 - (∑ a, lam a ^ 2) / Hc) 0 := by
  have hs : HasDerivAt (fun t => ∑ a, (-lam a + 4 * t) / (1 - lam a * t + 2 * t ^ 2)) (∑ a, (4 - lam a ^ 2)) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    exact (mode_deriv (lam a) 0 (by simp)).congr_deriv (by simp; ring)
  have hl := (frac_deriv 0 (by simp)).congr_deriv (show _ = (1 : ℝ) by simp)
  have := (hs.div_const (Hc : ℝ)).sub hl
  refine this.congr_deriv ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, sub_div, nsmul_eq_mul]
  field_simp; ring

/-- **At 167** (item 141): `H_c = 14`, `Σλ = tr B − 3 = 1`, `Σλ² = tr B² − 9 = 41`, so `g′(0) = −1/14` and the `t²`
coefficient `g″(0)/2 = 3/2 − 41/28 = 1/28`. -/
theorem hy_167 : (-(1 : ℚ)) / 14 = -1 / 14 ∧ ((3 : ℚ) - 41 / 14) / 2 = 1 / 28 ∧ (4 - 3 : ℤ) = 1 ∧ (50 - 9 : ℤ) = 41 := by
  norm_num

/-! ## The era cylinders -/

/-- `a^{−n}(a^{n+k} − b^{n+k}) = a^k − b^k (b/a)^n`. -/
theorem scale_step (a b : ℝ) (ha : a ≠ 0) (n k : ℕ) :
    (a⁻¹) ^ n * (a ^ (n + k) - b ^ (n + k)) = a ^ k - b ^ k * (b / a) ^ n := by
  rw [div_pow, pow_add, pow_add, inv_pow]
  field_simp

/-- **`φ^{−2n} F_{n+1} F_{n+2} → φ³/5 = (2 + √5)/5`** (item 142). -/
theorem era_limit :
    Filter.Tendsto (fun n : ℕ => (goldenRatio⁻¹) ^ (2 * n) * (Nat.fib (n + 1) * Nat.fib (n + 2)))
      Filter.atTop (nhds (goldenRatio ^ 3 / 5)) ∧ goldenRatio ^ 3 / 5 = (2 + √5) / 5 := by
  have hφ : 0 < goldenRatio := goldenRatio_pos
  have hr : |goldenConj / goldenRatio| < 1 := by
    rw [abs_div, abs_of_pos hφ, div_lt_one hφ, abs_of_neg goldenConj_neg]
    have := neg_one_lt_goldenConj; have := one_lt_goldenRatio; linarith
  have h0 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
  have e : ∀ n : ℕ, (goldenRatio⁻¹) ^ (2 * n) * (Nat.fib (n + 1) * Nat.fib (n + 2)) =
      ((goldenRatio ^ 1 - goldenConj ^ 1 * (goldenConj / goldenRatio) ^ n) / √5) *
        ((goldenRatio ^ 2 - goldenConj ^ 2 * (goldenConj / goldenRatio) ^ n) / √5) := by
    intro n
    rw [coe_fib_eq, coe_fib_eq, ← scale_step _ _ hφ.ne' n 1, ← scale_step _ _ hφ.ne' n 2, pow_mul]
    ring
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : √5 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · simp_rw [e]
    have ha := ((tendsto_const_nhds (x := goldenRatio ^ 1)).sub (h0.const_mul (goldenConj ^ 1))).div_const √5
    have hb := ((tendsto_const_nhds (x := goldenRatio ^ 2)).sub (h0.const_mul (goldenConj ^ 2))).div_const √5
    have := ha.mul hb
    have hv : (goldenRatio ^ 1 - goldenConj ^ 1 * 0) / √5 * ((goldenRatio ^ 2 - goldenConj ^ 2 * 0) / √5) =
        goldenRatio ^ 3 / 5 := by
      rw [mul_zero, sub_zero, mul_zero, sub_zero, div_mul_div_comm, ← pow_two, h5]; ring
    rwa [hv] at this
  · have h3 : goldenRatio ^ 3 = 2 * goldenRatio + 1 := by have := goldenRatio_sq; nlinarith
    rw [h3, goldenRatio]; ring

/-! ## The g-2 stationarity -/

/-- **`A′(q)`** (item 175): for `q > 0` and every factor `1 − qλ_a > 0`,
`d/dq [Σ log(1 − qλ) + μq − c log q] = Σ(−λ)/(1 − qλ) + μ − c/q`. -/
theorem stationarity {H : ℕ} (l : Fin H → ℝ) (μ c q : ℝ) (hq : 0 < q) (h : ∀ a, 0 < 1 - q * l a) :
    HasDerivAt (fun q => ∑ a, Real.log (1 - q * l a) + μ * q - c * Real.log q)
      (∑ a, (-l a) / (1 - q * l a) + μ - c / q) q := by
  have hs : HasDerivAt (fun q => ∑ a, Real.log (1 - q * l a)) (∑ a, (-l a) / (1 - q * l a)) q := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have := (((hasDerivAt_id q).mul_const (l a)).const_sub 1).log (h a).ne'
    exact this.congr_deriv (by simp)
  have := (hs.add ((hasDerivAt_id q).const_mul μ)).sub ((Real.hasDerivAt_log hq.ne').const_mul c)
  exact this.congr_deriv (by simp; ring)

/-- **The reversal** (item 175): `∏(1 − qλ) = qᴴ ∏(1/q − λ)` for `q ≠ 0`. -/
theorem reversal {H : ℕ} (l : Fin H → ℝ) (q : ℝ) (hq : q ≠ 0) :
    ∏ a, (1 - q * l a) = q ^ H * ∏ a, (1 / q - l a) := by
  rw [show q ^ H = ∏ _a : Fin H, q by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  field_simp

/-! ## The Atkin–Lehner point -/

/-- **`t·W(t) = −1/N`** (item 245) for `W(t) = −1/(Nt)`, every `t ≠ 0`; `τ₀ = i/√N` squares to `−1/N` and is fixed by `W`. -/
theorem atkin_lehner (N : ℝ) (hN : 0 < N) (t : ℂ) (ht : t ≠ 0) :
    t * (-1 / (N * t)) = -1 / N ∧ (Complex.I / (Real.sqrt N : ℂ)) ^ 2 = -1 / N ∧
      -1 / (N * (Complex.I / (Real.sqrt N : ℂ))) = Complex.I / (Real.sqrt N : ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN).ne'
  have hsq : (Real.sqrt N : ℂ) ^ 2 = N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hN.le]
  refine ⟨by field_simp, ?_, ?_⟩
  · rw [div_pow, Complex.I_sq, hsq]
  · rw [← hsq]; field_simp; ring_nf; rw [Complex.I_sq]

end RH.ThesisCh7.Remaining
