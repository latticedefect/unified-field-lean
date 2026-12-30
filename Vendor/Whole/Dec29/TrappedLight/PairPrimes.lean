import Vendor.Whole.Dec29.TrappedLight.TiePrimes
import Vendor.Whole.Nov21.PrimeDimensions.PrimeDimensions
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two primes, two turns of the sky: a wave's are as unlinked as two Haar links, a clock's are locked

Tom, 2026-12-29: "Pairs of primes", "Test whether a wave's latitudes at two primes are as unlinked as two Haar links"; "yeah penrore stuff and clocks".

At each prime a wave turns Penrose's sky by twice its latitude (`TiePrimes.lean`, `sky_turns_haar`): an `SU(2)` link `U_p` with `tr U_p = 2 cos θ_p`. Are the turns at two primes as independent as two links drawn by Haar's measure, or locked as on a clock?

**What the tree had**, used here by name. Haar's class density `RH.HeckeAngleLaw.haar`; the wave's mean over primes `RH.PrimeLayer.angleMean`, `SatoTateLaw`, `angle_summable`, `primeSum_tendsto_atTop`; that the threads `log p`, `log q` never line up (`RH.PrimeDimensions.line_never_closes`); the beam and its clock (`TiePrimes.beam_clock`).

**1. The yardsticks** (`yardsticks`). For two turns drawn apart by Haar's measure the mean of `cos(θ − θ′)` is `(8/3π)² = 0.7205…` and of `(tr U · tr U′)⁴` is `2 · 2 = 4`; for one turn taken twice they are `1` and `14`.

**2. Over all pairs it is no test.** **`pairMean_eq`**, **`pairs_unlinked`**: over all pairs of primes the mean of `g(θ_p) h(θ_q)` is the product of the two one-prime means, so whatever has Haar's law at one prime is unlinked over all pairs. **`diagonal_share`**: the pairs of a prime with itself weigh nothing. A test has to choose its pairs by a rule.

**3. The clock locks.** **`beam_neighbours`**: a beam's latitudes at `p ≤ q` differ in cosine by at most `|γ|(q − p)/p`: neighbouring primes are locked. **`beam_offset`**: at `p` and `2p + 1` they differ by the fixed turn `γ log 2`, up to `|γ|/(2p)`. **`beams_unlinked`**: but averaged over the beams `γ ∈ [0, T]` every character of the two latitudes but the trivial one goes to `0`, because `m log p + n log q ≠ 0` (**`logs_free`**): over many clocks two primes are unlinked, as Kronecker has it.

**In numbers, outside Lean** (`compute/pair_primes_2026-12-29/`). Ramanujan's `τ`, the tree's own (the views of `E₈`'s shells, `tauQ_hecke`), whose angles follow Haar's law (Deligne; Barnet-Lamb, Geraghty, Harris, Taylor), at 348,513 primes below `5·10⁶`:

| pairs | `cos(θ − θ′)` | `(tr tr′)⁴` | `C₁₁` |
|---|---|---|---|
| neighbouring primes | 0.7205 | 3.97 | −0.0010 ± 0.0017 |
| `p`, `p + 2` | 0.7177 | 3.97 | −0.0073 ± 0.0056 |
| `p`, `2p + 1` | 0.7225 | 4.10 | +0.0130 ± 0.0077 |
| a beam, neighbours | 1.0000 | 64.2 | +1.91 |
| unlinked / locked | 0.7205 / 1 | 4 / 14 | 0 / 1 |

Every rule tried for `τ` is unlinked within the noise; a clock detector finds no rate (best `0.021`, noise `0.044`). A beam is locked on every rule. The five rigorous table waves of the tree's LMFDB file, with primes below `100` only, give `cos(θ − θ′) = 0.758` over 120 neighbouring pairs: not locked, and too few to say more.

**What it teaches.** On every rule tried a wave's two turns of the sky are as unlinked as two Haar links, and a clock's are locked. The clock's latitudes are tied by `log p`; the wave's by nothing that a rule between two primes can see. What makes this so is the independence of the logarithms of the primes (`logs_free`): it unlinks the primes for the family of all clocks, and for a wave there is no clock to undo it.

**Triviality check.** `pairs_unlinked` is a product of two sums, and says so: that is its point. The yardsticks are Wallis integrals. `beam_neighbours` is that `cos` and `log` are Lipschitz. `beams_unlinked` is Weyl's criterion on two coordinates from `line_never_closes`.

**What is not here.** Any theorem about a wave's latitudes on pairs chosen by a rule: that is open for every Hecke eigenform (it is of the kind of the shifted sums `Σ λ(p) λ(p + h)`). The numbers are for `τ`, a holomorphic form, and for five table waves at small primes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TrappedLight

open Real Set Filter Topology MeasureTheory
open RH.HeckeAngleLaw (haar)
open RH.PrimeLayer (angleMean satakeAngle SatoTateLaw)

/-! ## 1. The yardsticks: two Haar turns of the sky, unlinked and locked -/

theorem wallis (n : ℕ) : ∫ x in (0 : ℝ)..π, cos x ^ (n + 2) = (n + 1) / (n + 2) * ∫ x in (0 : ℝ)..π, cos x ^ n := by
  rw [integral_cos_pow]; simp

theorem cos_pow_haar (n : ℕ) : ∫ θ in (0 : ℝ)..π, cos θ ^ n * haar θ = 2 / π * ((∫ θ in (0 : ℝ)..π, cos θ ^ n) - ∫ θ in (0 : ℝ)..π, cos θ ^ (n + 2)) := by
  have e : ∀ θ : ℝ, cos θ ^ n * haar θ = 2 / π * (cos θ ^ n - cos θ ^ (n + 2)) := fun θ => by
    unfold haar; rw [sin_sq]; ring
  have h1 : IntervalIntegrable (fun x : ℝ => cos x ^ n) volume 0 π := (continuous_cos.pow n).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => cos x ^ (n + 2)) volume 0 π := (continuous_cos.pow (n + 2)).intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2]

theorem W2 : (∫ x in (0 : ℝ)..π, cos x ^ 2) = π / 2 := by rw [integral_cos_sq]; simp
theorem W4 : (∫ x in (0 : ℝ)..π, cos x ^ 4) = 3 * π / 8 := by
  have := wallis 2; norm_num at this; rw [this]; (try rw [W2]); ring
theorem W6 : (∫ x in (0 : ℝ)..π, cos x ^ 6) = 5 * π / 16 := by
  have := wallis 4; norm_num at this; rw [this]; (try rw [W4]); ring
theorem W8 : (∫ x in (0 : ℝ)..π, cos x ^ 8) = 35 * π / 128 := by
  have := wallis 6; norm_num at this; rw [this]; (try rw [W6]); ring
theorem W10 : (∫ x in (0 : ℝ)..π, cos x ^ 10) = 63 * π / 256 := by
  have := wallis 8; norm_num at this; rw [this]; (try rw [W8]); ring
theorem W3 : (∫ x in (0 : ℝ)..π, cos x ^ 3) = 0 := by
  show (∫ x in (0 : ℝ)..π, cos x ^ (1 + 2)) = 0
  rw [integral_cos_pow]; simp [integral_cos]

theorem trace_four : (∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 4 * haar θ) = 2 := by
  have e : ∀ θ, (2 * cos θ) ^ 4 * haar θ = 2 ^ 4 * (cos θ ^ 4 * haar θ) := fun θ => by ring
  simp only [e]; rw [intervalIntegral.integral_const_mul, cos_pow_haar, W4, W6]; have := pi_pos.ne'; field_simp; ring

theorem trace_eight : (∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 8 * haar θ) = 14 := by
  have e : ∀ θ, (2 * cos θ) ^ 8 * haar θ = 2 ^ 8 * (cos θ ^ 8 * haar θ) := fun θ => by ring
  simp only [e]; rw [intervalIntegral.integral_const_mul, cos_pow_haar, W8, W10]; have := pi_pos.ne'; field_simp; ring

theorem cos_haar : (∫ θ in (0 : ℝ)..π, cos θ * haar θ) = 0 := by
  have := cos_pow_haar 1; simp only [pow_one] at this
  rw [this, show (1 : ℕ) + 2 = 3 by rfl, W3]; simp [integral_cos]

theorem sin_haar : (∫ θ in (0 : ℝ)..π, sin θ * haar θ) = 8 / (3 * π) := by
  have e2 : ∀ θ, sin θ * haar θ = 2 / π * sin θ ^ 3 := fun θ => by unfold haar; ring
  simp only [e2]; rw [intervalIntegral.integral_const_mul, integral_sin_pow_three]; simp; have := pi_pos.ne'; field_simp; ring

theorem unlinked_angle : 0.7205 < (8 / (3 * π)) ^ 2 ∧ (8 / (3 * π)) ^ 2 < 0.7206 := by
  have h1 : π ^ 2 < 9.86961 := by nlinarith [pi_lt_d6, pi_pos]
  have h2 : 9.8696 < π ^ 2 := by nlinarith [pi_gt_d6, pi_pos]
  have hp : 0 < π ^ 2 := by positivity
  rw [div_pow, mul_pow]
  norm_num
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- **The yardsticks.** For a turn of the sky drawn by Haar's measure `2 cos θ` is its trace. Its fourth moment is `2` and its eighth `14`; the mean of `cos θ` is `0` and of `sin θ` is `8/3π`. So for two turns drawn apart `(tr U · tr U′)⁴` has the mean `2 · 2 = 4` and `cos(θ − θ′)` the mean `(8/3π)² = 0.7205…`; for one turn taken twice they are `14` and `1`. -/
theorem yardsticks :
    (∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 4 * haar θ) = 2 ∧ (∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 8 * haar θ) = 14 ∧
      (∫ θ in (0 : ℝ)..π, cos θ * haar θ) = 0 ∧ (∫ θ in (0 : ℝ)..π, sin θ * haar θ) = 8 / (3 * π) ∧
      0.7205 < (8 / (3 * π)) ^ 2 ∧ (8 / (3 * π)) ^ 2 < 0.7206 :=
  ⟨trace_four, trace_eight, cos_haar, sin_haar, unlinked_angle⟩

/-! ## 2. All pairs of primes: unlinked for nothing -/

/-- The mean of `g(θ_p) h(θ_q)` over all pairs of primes, weighted by `p^{−σ} q^{−σ}`. -/
def pairMean (lam : ℕ → ℂ) (g h : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (∑' z : Nat.Primes × Nat.Primes, g (satakeAngle lam z.1) * ((z.1 : ℕ) : ℝ) ^ (-σ) * (h (satakeAngle lam z.2) * ((z.2 : ℕ) : ℝ) ^ (-σ))) /
    ∑' z : Nat.Primes × Nat.Primes, ((z.1 : ℕ) : ℝ) ^ (-σ) * ((z.2 : ℕ) : ℝ) ^ (-σ)

theorem pairMean_eq (lam : ℕ → ℂ) {g h : ℝ → ℝ} {B C : ℝ} (hg : ∀ θ ∈ Icc (0 : ℝ) π, |g θ| ≤ B) (hh : ∀ θ ∈ Icc (0 : ℝ) π, |h θ| ≤ C) {σ : ℝ} (hσ : 1 < σ) :
    pairMean lam g h σ = angleMean lam g σ * angleMean lam h σ := by
  have sg : Summable fun p : Nat.Primes => g (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ) := RH.PrimeLayer.angle_summable hg hσ
  have sh : Summable fun p : Nat.Primes => h (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ) := RH.PrimeLayer.angle_summable hh hσ
  have s1 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := by
    have := RH.PrimeLayer.angle_summable (lam := lam) (g := fun _ => (1 : ℝ)) (B := 1) (fun _ _ => by norm_num) hσ
    simpa using this
  have n1 : (∑' p : Nat.Primes, g (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ)) * (∑' p : Nat.Primes, h (satakeAngle lam p) * ((p : ℕ) : ℝ) ^ (-σ)) =
      ∑' z : Nat.Primes × Nat.Primes, g (satakeAngle lam z.1) * ((z.1 : ℕ) : ℝ) ^ (-σ) * (h (satakeAngle lam z.2) * ((z.2 : ℕ) : ℝ) ^ (-σ)) :=
    tsum_mul_tsum_of_summable_norm sg.norm sh.norm
  have n2 : (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) * (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) =
      ∑' z : Nat.Primes × Nat.Primes, ((z.1 : ℕ) : ℝ) ^ (-σ) * ((z.2 : ℕ) : ℝ) ^ (-σ) :=
    tsum_mul_tsum_of_summable_norm s1.norm s1.norm
  unfold pairMean angleMean
  rw [← n1, ← n2, div_mul_div_comm]

/-- **Over all pairs of primes a wave's latitudes are unlinked, for nothing**: if its latitudes follow Haar's law at one prime (`SatoTateLaw`), their mean over pairs is the product of two Haar means. Any sequence with the one-prime law passes, so this is no test. -/
theorem pairs_unlinked {lam : ℕ → ℂ} (hST : SatoTateLaw lam) {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Tendsto (pairMean lam g h) (𝓝[>] 1) (𝓝 ((∫ θ in (0 : ℝ)..π, g θ * haar θ) * ∫ θ in (0 : ℝ)..π, h θ * haar θ)) := by
  obtain ⟨B, hB⟩ := RH.PrimeLayer.bdd_on_angles hg
  obtain ⟨C, hC⟩ := RH.PrimeLayer.bdd_on_angles hh
  refine ((hST g hg).mul (hST h hh)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (pairMean_eq lam hB hC hσ).symm

/-- **The pairs of one prime with itself weigh nothing**: their share of all pairs goes to `0` as `σ → 1⁺`. -/
theorem diagonal_share : Tendsto (fun σ : ℝ => (∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) / (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) ^ 2) (𝓝[>] 1) (𝓝 0) := by
  have hs2 : Summable fun p : Nat.Primes => ((((p : ℕ) : ℝ)) ^ (2 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.2 one_lt_two).subtype {p | p.Prime}
  set K := ∑' p : Nat.Primes, ((((p : ℕ) : ℝ)) ^ (2 : ℝ))⁻¹
  have hD : ∀ σ : ℝ, 1 < σ → 0 ≤ ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ∧ ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ K := fun σ hσ => by
    have hle : ∀ p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ ((((p : ℕ) : ℝ)) ^ (2 : ℝ))⁻¹ := fun p => by
      have h1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
      rw [← rpow_natCast, ← rpow_mul (by positivity), ← rpow_neg (by positivity)]
      exact rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
    exact ⟨tsum_nonneg fun p => sq_nonneg _, (hs2.of_nonneg_of_le (fun p => sq_nonneg _) hle).tsum_le_tsum hle hs2⟩
  have hS := RH.PrimeLayer.primeSum_tendsto_atTop
  have hK : Tendsto (fun σ : ℝ => K / (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) ^ 2) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hS)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ using div_nonneg (hD σ hσ).1 (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ using div_le_div_of_nonneg_right (hD σ hσ).2 (sq_nonneg _)

/-! ## 3. The clock locks; many clocks do not -/

/-- **A beam locks neighbouring primes**: its latitudes at `p ≤ q` differ by at most `|γ|(q − p)/p` in cosine. -/
theorem beam_neighbours (γ : ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : |cos (γ * log q) - cos (γ * log p)| ≤ |γ| * ((q - p) / p) := by
  refine (abs_cos_sub_cos_le _ _).trans ?_
  have hq : 0 < q := hp.trans_le hpq
  have h1 : log q - log p ≤ (q - p) / p := by
    rw [← log_div hq.ne' hp.ne']
    have := log_le_sub_one_of_pos (div_pos hq hp)
    have e : q / p - 1 = (q - p) / p := by field_simp
    linarith
  have h2 : 0 ≤ log q - log p := sub_nonneg.2 (log_le_log hp hpq)
  rw [← mul_sub, abs_mul, abs_of_nonneg h2]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg γ)

/-- **A beam locks `p` to `2p + 1` by a fixed turn**: the latitudes differ by `γ log 2`, up to `|γ|/(2p)`. -/
theorem beam_offset (γ : ℝ) {p : ℝ} (hp : 0 < p) : |(γ * log (2 * p + 1) - γ * log p) - γ * log 2| ≤ |γ| / (2 * p) := by
  have e : γ * log (2 * p + 1) - γ * log p - γ * log 2 = γ * log ((2 * p + 1) / (2 * p)) := by
    rw [log_div (by positivity) (by positivity), log_mul two_ne_zero hp.ne']; ring
  rw [e, abs_mul]
  have h1 : 0 ≤ log ((2 * p + 1) / (2 * p)) := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have h2 : log ((2 * p + 1) / (2 * p)) ≤ 1 / (2 * p) := by
    have := log_le_sub_one_of_pos (show 0 < (2 * p + 1) / (2 * p) by positivity)
    have e2 : (2 * p + 1) / (2 * p) - 1 = 1 / (2 * p) := by field_simp; ring
    linarith
  rw [abs_of_nonneg h1]
  calc |γ| * log ((2 * p + 1) / (2 * p)) ≤ |γ| * (1 / (2 * p)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg γ)
    _ = |γ| / (2 * p) := by ring

/-- No two primes are on one clock but the trivial one: `m log p + n log q ≠ 0` for distinct primes unless `m = n = 0`. From the tree's `line_never_closes`. -/
theorem logs_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {m n : ℤ} (h : (m, n) ≠ (0, 0)) : (m : ℝ) * log p + n * log q ≠ 0 := by
  intro hc
  have hlq : 0 < log (q : ℝ) := log_pos (by exact_mod_cast hq.one_lt)
  rcases eq_or_ne m 0 with rfl | hm
  · have h2 : (n : ℝ) * log q = 0 := by rw [Int.cast_zero, zero_mul, zero_add] at hc; exact hc
    have hn : (n : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right hlq.ne'
    have hn' : n = 0 := by exact_mod_cast hn
    exact h (by rw [hn'])
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hmp : (m : ℝ) * log p = -(n * log q) := by linarith
    have e1 : 2 * π * m / log q * log p = 2 * π * ((-n : ℤ) : ℝ) := by
      calc 2 * π * m / log q * log p = 2 * π * ((m : ℝ) * log p) / log q := by ring
        _ = 2 * π * (-(n * log q)) / log q := by rw [hmp]
        _ = 2 * π * ((-n : ℤ) : ℝ) := by push_cast; field_simp
    have e2 : 2 * π * m / log q * log q = 2 * π * m := by field_simp
    have ht := RH.PrimeDimensions.line_never_closes hp hq hpq e1 e2
    have : 2 * π * m / log q ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero pi_pos.ne') hm') hlq.ne'
    exact this ht

/-- **Over many clocks two primes are unlinked** (Kronecker): averaged over the beams `γ ∈ [0, T]`, every character `e^{i(m θ_p + n θ_q)}` of the two latitudes `θ = γ log p`, `γ log q` other than the trivial one tends to `0`. -/
theorem beams_unlinked {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {m n : ℤ} (h : (m, n) ≠ (0, 0)) :
    Tendsto (fun T : ℝ => (1 / T : ℂ) * ∫ γ in (0 : ℝ)..T, Complex.exp ((((m : ℝ) * log p + n * log q : ℝ) : ℂ) * Complex.I * γ)) atTop (𝓝 0) := by
  set c : ℝ := (m : ℝ) * log p + n * log q
  have hc : c ≠ 0 := logs_free hp hq hpq h
  have hc' : (c : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hc) Complex.I_ne_zero
  have h2 : ‖(c : ℂ) * Complex.I‖ = |c| := by rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hE : ∀ T : ℝ, ‖Complex.exp ((c : ℂ) * Complex.I * T) - Complex.exp ((c : ℂ) * Complex.I * (0 : ℝ))‖ ≤ 2 := fun T => by
    refine (norm_sub_le _ _).trans ?_
    rw [show (c : ℂ) * Complex.I * T = ((c * T : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp; norm_num
  have key : ∀ T : ℝ, ‖(1 / T : ℂ) * ∫ γ in (0 : ℝ)..T, Complex.exp ((c : ℂ) * Complex.I * γ)‖ ≤ 2 / |c| * (1 / |T|) := fun T => by
    rw [integral_exp_mul_complex hc', norm_mul, norm_div, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, h2]
    have hcpos := abs_pos.2 hc
    calc 1 / |T| * (‖Complex.exp ((c : ℂ) * Complex.I * T) - Complex.exp ((c : ℂ) * Complex.I * (0 : ℝ))‖ / |c|) ≤ 1 / |T| * (2 / |c|) := by
          gcongr; exact hE T
      _ = 2 / |c| * (1 / |T|) := by ring
  have hlim : Tendsto (fun T : ℝ => 2 / |c| * (1 / |T|)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop).const_mul (2 / |c|)
    simpa [one_div] using this
  exact squeeze_zero_norm key hlim

end RH.TrappedLight

end
