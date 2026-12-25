import Vendor.Whole.Dec24.PrimeLayer.SeamSign
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The matching lower bound at the seam: the deep layers are `±½ log` of the distance to it, up to a constant

Tom, 2026-12-24: "now prove the matching lower bound at the seam". `SeamSign` proved one side: the wave's second layer
`Σ_p (c_p² − 2) p^{−σ}` is at most `log(σ − 1)` plus a constant as `σ → 1⁺`. Here the other side, so that it is `log(σ − 1)` up to a
constant, and what follows.

**The other side.** `SeamSign` bounded each Rankin–Selberg Euler factor from below by `exp(c² x − 2x²)`. From above it is at most
`exp(c² x + 26x²)` (`rankin_factor_le_exp`). The coefficients of the wave are real (the tree's `HeckeRec.im_eq_zero`), so the series
`Σ_n |b(n)|² n^{−σ}` is the Euler product itself (`rankin_hasProd_real`), and
* `log_rankin_le`: `log Σ_n |b(n)|² n^{−σ} ≤ Σ_p c_p² p^{−σ} + 26 Σ_p p^{−2}`.
* `sum_le_log_zeta`: `Σ_p p^{−σ} ≤ log ζ(σ)`.
* `wave_second_layer_two_sided`: both sides at once, for every `σ > 1`.

**The second layer.**
* **`wave_second_layer_bounded`**: `Σ_p (c_p² − 2) p^{−σ} = log(σ − 1) + O(1)` as `σ → 1⁺`.
* `wave_second_layer_ratio`: so their ratio tends to `1`. `prime_first_layer_bounded`, `prime_first_layer_ratio`: the vacuum's first layer is
  `Σ_p p^{−σ} = −log(σ − 1) + O(1)`.
* **`mean_cos_two_theta`**: `Σ_p (c_p² − 2) p^{−σ} / Σ_p p^{−σ} → −1`. With `c_p = 2 cos θ_p`, `c_p² − 2 = 2 cos 2θ_p`: weighted by `p^{−σ}` as
  `σ → 1⁺`, the mean of `cos 2θ_p` over the primes is `−½`, the value the Sato–Tate measure gives it.
* `mean_coeff_sq`: the mean of `c_p² = λ_p²/p` is `1`.

**The deep layers.**
* `waveDeep_re_ge`, **`waveDeep_bounded`**: `Re waveDeep u = ½ log(2u − 1) + O(1)` as `u → ½⁺`. `waveDeep_ratio`.
* **`norm_exp_waveDeep_sqrt`**: the factor of the wave's deep layers vanishes at the seam like a square root:
  `c √(2u − 1) ≤ |exp(waveDeep u)| ≤ C √(2u − 1)`.
* `deepR_sub_le`, **`vacuum_deep_bounded`**: the vacuum's deep layers are `Σ_p deepR p σ = −½ log(2σ − 1) + O(1)`: their factor blows up
  like the inverse square root.
* **`seam_cancel`**: the two cancel: `Re waveDeep u + Σ_p deepR p u` stays bounded at the seam.

`seam_asymp` puts these together.

Hypothesis: the light cone at every prime (Ramanujan for that wave). The mean is in the weighted sense above (the Dirichlet density), not
the natural density of primes up to `x`; and it is the one moment `cos 2θ`, not the Sato–Tate law.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology Finset
open RH.BilliardBound (HeckeWave HeckeRec gx)

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. The Rankin–Selberg factor from above -/

theorem inv_one_sub_le_exp_four {t : ℝ} (ht : t ≤ 3 / 4) : (1 - t)⁻¹ ≤ Real.exp (t + 4 * t ^ 2) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 3 - 4 * t)]

/-- **The factor is at most `exp(c² x + 26x²)`.** -/
theorem rankin_factor_le_exp {c2 x : ℝ} (hc0 : 0 ≤ c2) (hc4 : c2 ≤ 4) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    rankinFactor c2 x ≤ Real.exp (c2 * x + 26 * x ^ 2) := by
  have hq := rankin_den_pos hc4 hx0 hx1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (c2 - 2) * x - x ^ 2 := ⟨_, rfl⟩
  have ht34 : t ≤ 3 / 4 := by
    rw [ht]
    nlinarith [mul_nonneg (sub_nonneg.2 hc4) hx0.le, mul_nonneg (sub_nonneg.2 hx1) (by linarith : (0 : ℝ) ≤ 3 / 2 - x)]
  have htl : -(5 / 2 * x) ≤ t := by
    rw [ht]
    nlinarith [mul_nonneg hc0 hx0.le, mul_nonneg hx0.le (sub_nonneg.2 hx1)]
  have htu : t ≤ 5 / 2 * x := by
    rw [ht]
    nlinarith [mul_nonneg (sub_nonneg.2 hc4) hx0.le, sq_nonneg x]
  have ht2 : t ^ 2 ≤ 25 / 4 * x ^ 2 := by
    calc t ^ 2 ≤ (5 / 2 * x) ^ 2 := sq_le_sq' htl htu
      _ = 25 / 4 * x ^ 2 := by ring
  have e1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have e2 : (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := inv_one_sub_le_exp hx1
  have e3 : (1 - (c2 - 2) * x + x ^ 2)⁻¹ ≤ Real.exp ((c2 - 2) * x + 24 * x ^ 2) := by
    have h1 := inv_one_sub_le_exp_four ht34
    rw [show 1 - t = 1 - (c2 - 2) * x + x ^ 2 by rw [ht]; ring] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    linarith
  have hsplit : Real.exp (c2 * x + 26 * x ^ 2) =
      Real.exp x * (Real.exp (x + 2 * x ^ 2) * Real.exp ((c2 - 2) * x + 24 * x ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [rankinFactor, mul_inv, hsplit]
  exact mul_le_mul e1 (mul_le_mul e2 e3 (inv_nonneg.2 hq.le) (Real.exp_pos _).le)
    (mul_nonneg (inv_nonneg.2 (by linarith)) (inv_nonneg.2 hq.le)) (Real.exp_pos _).le

/-! ## 2. The two series as real products -/

/-- `ζ(σ)` as a product of real factors. -/
theorem zeta_hasProd_real {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹) ‖riemannZeta σ‖ := by
  have hZ := (riemannZeta_eulerProduct_hasProd (s := (σ : ℂ)) (by simpa using hσ)).norm
  have hfun : (fun p : Nat.Primes => ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖) =
      fun p : Nat.Primes => (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ := by
    funext p
    have hx := rpow_prime_le_half p hσ.le
    rw [cpow_prime_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  rw [hfun] at hZ
  exact hZ

/-- **`Σ_p p^{−σ} ≤ log ζ(σ)`.** -/
theorem sum_le_log_zeta {σ : ℝ} (hσ : 1 < σ) :
    ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) ≤ Real.log ‖riemannZeta σ‖ := by
  have hs1 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := (first_layer_iff σ).2 hσ
  have hE := hs1.hasSum.rexp
  have hle := hasProd_le_real (fun p : Nat.Primes => (Real.exp_pos _).le)
    (fun p : Nat.Primes => exp_le_inv_one_sub (lt_of_le_of_lt (rpow_prime_le_half p hσ.le) (by norm_num))) hE
    (zeta_hasProd_real hσ)
  have hpos : 0 < ‖riemannZeta σ‖ := norm_pos_iff.2 (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ))
  exact (Real.le_log_iff_exp_le hpos).2 hle

/-- **The Rankin–Selberg series is its Euler product, in real numbers**: the coefficients are real (the tree's `HeckeRec.im_eq_zero`). -/
theorem rankin_hasProd_real {b : ℕ → ℂ} (hHR : HeckeRec b) (hb0 : b 0 = 0) {c : Nat.Primes → ℝ}
    (hbc : ∀ p : Nat.Primes, b p = (c p : ℂ)) (hc : ∀ p, c p ^ 2 ≤ 4) {σ : ℝ} (hσ : 1 < σ)
    (hsum : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    HasProd (fun p : Nat.Primes => rankinFactor (c p ^ 2) (((p : ℕ) : ℝ) ^ (-σ)))
      (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) := by
  have hreal : ∀ n : ℕ, (b n).im = 0 := hHR.im_eq_zero hb0 fun p hp => by
    have e : b p = (c ⟨p, hp⟩ : ℂ) := hbc ⟨p, hp⟩
    rw [e]
    exact Complex.ofReal_im _
  have hx0 : ∀ p : Nat.Primes, 0 < ((p : ℕ) : ℝ) ^ (-σ) := fun p => rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  have hf1 : ∀ p : Nat.Primes, 1 ≤ rankinFactor (c p ^ 2) (((p : ℕ) : ℝ) ^ (-σ)) := fun p =>
    one_le_rankin_factor (sq_nonneg _) (hc p) (hx0 p) (rpow_prime_le_half p hσ.le)
  have hW := hHR.sq_hasProd_of_summable hb0 (w := (σ : ℂ)) (by simpa using hσ) (by simpa using hsum)
  have hFf : (fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) *
      ((1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) *
        (1 - (b p ^ 2 - 2) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) + (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2))⁻¹) =
      fun p : Nat.Primes => ((rankinFactor (c p ^ 2) (((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    funext p
    rw [cpow_prime_real, hbc p, rankinFactor]
    push_cast
    rfl
  rw [hFf] at hW
  have hWn := hW.norm
  have hfn : (fun p : Nat.Primes => ‖((rankinFactor (c p ^ 2) (((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)‖) =
      fun p : Nat.Primes => rankinFactor (c p ^ 2) (((p : ℕ) : ℝ) ^ (-σ)) := by
    funext p
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hf1 p))]
  rw [hfn] at hWn
  have hcast : ∀ n : ℕ, b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ)) = ((‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := fun n => by
    have hb : b n = ((b n).re : ℂ) := Complex.ext rfl (by simp [hreal n])
    have hn : ‖b n‖ ^ 2 = (b n).re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hreal n]
      ring
    rw [hn, Complex.ofReal_mul, Complex.ofReal_pow, ← hb, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  have hL : ‖∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ))‖ = ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
    rw [tsum_congr hcast, ← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]
  rw [hL] at hWn
  exact hWn

/-! ## 3. The other side -/

/-- **`log Σ_n |b(n)|² n^{−σ} ≤ Σ_p c_p² p^{−σ} + 26 Σ_p p^{−2}`.** -/
theorem log_rankin_le {b : ℕ → ℂ} (hHR : HeckeRec b) (hb0 : b 0 = 0) {c : Nat.Primes → ℝ}
    (hbc : ∀ p : Nat.Primes, b p = (c p : ℂ)) (hc : ∀ p, c p ^ 2 ≤ 4) {σ : ℝ} (hσ : 1 < σ)
    (hsum : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    Real.log (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) ≤
      (∑' p : Nat.Primes, c p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)) + 26 * primeSq := by
  have hx0 : ∀ p : Nat.Primes, 0 < ((p : ℕ) : ℝ) ^ (-σ) := fun p => rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  have hx1 : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := fun p => rpow_prime_le_half p hσ.le
  have hP := rankin_hasProd_real hHR hb0 hbc hc hσ hsum
  have hs1 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := (first_layer_iff σ).2 hσ
  have hsc : Summable fun p : Nat.Primes => c p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) (hx0 p).le)
      (fun p => mul_le_mul_of_nonneg_right (hc p) (hx0 p).le) (hs1.mul_left 4)
  have hs2 : Summable fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 :=
    Summable.of_nonneg_of_le (fun p => sq_nonneg _) (fun p => sq_rpow_prime_le p hσ.le) summable_primeSq
  have hE := ((hsc.add (hs2.mul_left 26)).hasSum).rexp
  have hle := hasProd_le_real
    (fun p : Nat.Primes => zero_le_one.trans (one_le_rankin_factor (sq_nonneg _) (hc p) (hx0 p) (hx1 p)))
    (fun p : Nat.Primes => rankin_factor_le_exp (sq_nonneg _) (hc p) (hx0 p) (hx1 p)) hP hE
  have hA1 := (rankin_first_layer_le hHR hb0 hbc hc hσ hsum).1
  have h1 : Real.log (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) ≤
      ∑' p : Nat.Primes, (c p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) + 26 * (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) :=
    (Real.log_le_iff_le_exp (by linarith)).2 hle
  rw [hsc.tsum_add (hs2.mul_left 26), tsum_mul_left] at h1
  have h2 : ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ primeSq :=
    hs2.tsum_le_tsum (fun p => sq_rpow_prime_le p hσ.le) summable_primeSq
  linarith

/-- **Both sides at once**, for every `σ > 1`: the second layer less `log(σ − 1)` is
`log((σ − 1) Σ_n |b(n)|² n^{−σ}) − 2 log((σ − 1) ζ(σ))` to within `−26 Σ p^{−2}` and `+6 Σ p^{−2}`. -/
theorem wave_second_layer_two_sided {b : ℕ → ℂ} (hHR : HeckeRec b) (hb0 : b 0 = 0) {c : Nat.Primes → ℝ}
    (hbc : ∀ p : Nat.Primes, b p = (c p : ℂ)) (hc : ∀ p, c p ^ 2 ≤ 4) {σ : ℝ} (hσ : 1 < σ)
    (hsum : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    Real.log ((σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) - 2 * Real.log ((σ - 1) * ‖riemannZeta σ‖) - 26 * primeSq ≤
        (∑' p : Nat.Primes, (c p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) - Real.log (σ - 1) ∧
      (∑' p : Nat.Primes, (c p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) - Real.log (σ - 1) ≤
        Real.log ((σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) - 2 * Real.log ((σ - 1) * ‖riemannZeta σ‖) +
          6 * primeSq := by
  have hx0 : ∀ p : Nat.Primes, 0 < ((p : ℕ) : ℝ) ^ (-σ) := fun p => rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  have hs1 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := (first_layer_iff σ).2 hσ
  have hsc : Summable fun p : Nat.Primes => c p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) (hx0 p).le)
      (fun p => mul_le_mul_of_nonneg_right (hc p) (hx0 p).le) (hs1.mul_left 4)
  have hT : ∑' p : Nat.Primes, (c p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ) =
      (∑' p : Nat.Primes, c p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)) - 2 * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
    rw [← tsum_mul_left, ← hsc.tsum_sub (hs1.mul_left 2)]
    exact tsum_congr fun p => by ring
  obtain ⟨hA1, hRS⟩ := rankin_first_layer_le hHR hb0 hbc hc hσ hsum
  have hRS' := log_rankin_le hHR hb0 hbc hc hσ hsum
  have hZ := log_zeta_le hσ
  have hZ' := sum_le_log_zeta hσ
  have hA0 : (0 : ℝ) < ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by linarith
  have hζ0 : 0 < ‖riemannZeta σ‖ := norm_pos_iff.2 (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ))
  have hd : (0 : ℝ) < σ - 1 := by linarith
  rw [hT, Real.log_mul hd.ne' hA0.ne', Real.log_mul hd.ne' hζ0.ne']
  constructor <;> linarith

/-! ## 4. Limits -/

/-- If `F − G` is bounded and `G → −∞`, then `F/G → 1`. -/
theorem tendsto_div_of_sub_bounded {ι : Type*} {l : Filter ι} {F G : ι → ℝ} {C : ℝ} (hG : Tendsto G l atBot)
    (hb : ∀ᶠ x in l, |F x - G x| ≤ C) : Tendsto (fun x => F x / G x) l (𝓝 1) := by
  have hG0 : ∀ᶠ x in l, G x < 0 := hG.eventually (eventually_lt_atBot 0)
  have h0 : Tendsto (fun x => C / (-G x)) l (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp hG)
  have h1 : Tendsto (fun x => (F x - G x) / G x) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hG0, hb] with x hx hbx
    rw [Real.norm_eq_abs, abs_div, abs_of_neg hx]
    exact div_le_div_of_nonneg_right hbx (by linarith)
  have h2 := h1.const_add 1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hG0] with x hx
  rw [sub_div, div_self hx.ne]
  ring

theorem tendsto_log_sub_one : Tendsto (fun σ : ℝ => Real.log (σ - 1)) (𝓝[>] 1) atBot := by
  have hmap0 : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ' : (1 : ℝ) < σ := hσ
      show (0 : ℝ) < σ - 1
      linarith
  exact Real.tendsto_log_nhdsGT_zero.comp hmap0

theorem tendsto_two_mul_half : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] (1 / 2)) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_const_mul (2 : ℝ)).tendsto' (1 / 2) 1 (by norm_num)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (1 : ℝ) / 2 < u := hu
    show (1 : ℝ) < 2 * u
    linarith

theorem primeSq_nonneg : 0 ≤ primeSq := tsum_nonneg fun _ => rpow_nonneg (Nat.cast_nonneg _) _

theorem primeCube_nonneg : 0 ≤ primeCube := tsum_nonneg fun _ => rpow_nonneg (Nat.cast_nonneg _) _

/-! ## 5. The second layer -/

/-- **The wave's second layer is `log(σ − 1)` up to a constant**, as `σ → 1⁺`. -/
theorem wave_second_layer_bounded (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    ∃ C : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      |(∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) - Real.log (σ - 1)| ≤ C := by
  obtain ⟨C₁, b, -, hHR, hb0, -, hbp, hrs, hRpos, hpole⟩ := h.rankin_pole
  have hbc : ∀ p : Nat.Primes, b p = (coneCoeff lam p : ℂ) := fun p => by
    have hlr : lam (p : ℕ) = ((lam (p : ℕ)).re : ℂ) := Complex.ext rfl (by simp [h.lam_real p.2])
    rw [hbp p p.2, coneCoeff, Complex.ofReal_div, ← hlr]
  have hc4 := coneCoeff_sq_le hcone
  have hG1 := (Real.continuousAt_log hRpos.ne').tendsto.comp hpole
  have hG2 := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sub_mul_norm_zeta
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun σ : ℝ =>
      Real.log ((σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) - 2 * Real.log ((σ - 1) * ‖riemannZeta σ‖))
      (𝓝[>] 1) (𝓝 L) := ⟨_, hG1.sub (hG2.const_mul 2)⟩
  have hev := hL.eventually (Metric.ball_mem_nhds L one_pos)
  have hP := primeSq_nonneg
  refine ⟨|L| + 1 + 26 * primeSq, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with σ hd hσ
  have hσ' : (1 : ℝ) < σ := hσ
  rw [Real.dist_eq] at hd
  have hd' := abs_lt.1 hd
  obtain ⟨hlo, hhi⟩ := wave_second_layer_two_sided hHR hb0 hbc hc4 hσ' (hrs σ hσ')
  have hL1 := neg_abs_le L
  have hL2 := le_abs_self L
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- So their ratio tends to `1`. -/
theorem wave_second_layer_ratio (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (fun σ : ℝ => (∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) / Real.log (σ - 1))
      (𝓝[>] 1) (𝓝 1) := by
  obtain ⟨C, hC⟩ := wave_second_layer_bounded h hcone
  exact tendsto_div_of_sub_bounded tendsto_log_sub_one hC

/-- **The vacuum's first layer is `−log(σ − 1)` up to a constant**, as `σ → 1⁺`. -/
theorem prime_first_layer_bounded :
    ∃ C : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), |(∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) + Real.log (σ - 1)| ≤ C := by
  have hG2 := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sub_mul_norm_zeta
  rw [Real.log_one] at hG2
  have hev := hG2.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  have hP := primeSq_nonneg
  refine ⟨1 + 2 * primeSq, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with σ hd hσ
  have hσ' : (1 : ℝ) < σ := hσ
  rw [Real.dist_eq, sub_zero, Function.comp_apply] at hd
  have hd' := abs_lt.1 hd
  have hζ0 : 0 < ‖riemannZeta σ‖ := norm_pos_iff.2 (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ'))
  have hdp : (0 : ℝ) < σ - 1 := by linarith
  rw [Real.log_mul hdp.ne' hζ0.ne'] at hd'
  have hlo := log_zeta_le hσ'
  have hhi := sum_le_log_zeta hσ'
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem prime_first_layer_ratio :
    Tendsto (fun σ : ℝ => (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) / Real.log (σ - 1)) (𝓝[>] 1) (𝓝 (-1)) := by
  obtain ⟨C, hC⟩ := prime_first_layer_bounded
  have h1 := tendsto_div_of_sub_bounded (F := fun σ : ℝ => -∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) tendsto_log_sub_one
    (C := C) (by
      filter_upwards [hC] with σ hσ
      rwa [show -(∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) - Real.log (σ - 1) =
        -((∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) + Real.log (σ - 1)) by ring, abs_neg])
  refine h1.neg.congr fun σ => ?_
  ring

/-- **The mean of `cos 2θ_p` over the primes is `−½`**, weighted by `p^{−σ}` as `σ → 1⁺`:
`Σ_p (c_p² − 2) p^{−σ} / Σ_p p^{−σ} → −1`, and `c_p² − 2 = 2 cos 2θ_p`. -/
theorem mean_cos_two_theta (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (fun σ : ℝ => (∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) /
      ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) (𝓝 (-1)) := by
  have h3 := (wave_second_layer_ratio h hcone).div prime_first_layer_ratio (by norm_num : (-1 : ℝ) ≠ 0)
  rw [show (1 : ℝ) / -1 = -1 by norm_num] at h3
  refine h3.congr' ?_
  have hlog : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), Real.log (σ - 1) < 0 := tendsto_log_sub_one.eventually (eventually_lt_atBot 0)
  filter_upwards [hlog] with σ hσ
  exact div_div_div_cancel_right₀ hσ.ne _ _

/-- **The mean of `c_p² = λ_p²/p` over the primes is `1`**, in the same sense. -/
theorem mean_coeff_sq (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (fun σ : ℝ => (∑' p : Nat.Primes, coneCoeff lam p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)) /
      ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) (𝓝 1) := by
  have h1 := (mean_cos_two_theta h hcone).add_const 2
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (1 : ℝ) < σ := hσ
  have hx0 : ∀ p : Nat.Primes, 0 < ((p : ℕ) : ℝ) ^ (-σ) := fun p => rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  have hs1 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := (first_layer_iff σ).2 hσ'
  have hsc : Summable fun p : Nat.Primes => coneCoeff lam p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) (hx0 p).le)
      (fun p => mul_le_mul_of_nonneg_right (coneCoeff_sq_le hcone p) (hx0 p).le) (hs1.mul_left 4)
  have hT : ∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ) =
      (∑' p : Nat.Primes, coneCoeff lam p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)) - 2 * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
    rw [← tsum_mul_left, ← hsc.tsum_sub (hs1.mul_left 2)]
    exact tsum_congr fun p => by ring
  have hpos : 0 < ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) :=
    hs1.tsum_pos (fun p => (hx0 p).le) ⟨2, Nat.prime_two⟩ (hx0 _)
  rw [hT, sub_div, mul_div_assoc, div_self hpos.ne']
  ring

/-! ## 6. The deep layers -/

/-- The wave's deep layers are at least half its second layer at twice the time, less a constant. -/
theorem waveDeep_re_ge (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) {u : ℝ} (hu : 1 / 2 < u) :
    1 / 2 * (∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-(2 * u))) - 4 * primeCube ≤
      (waveDeep α β u).re := by
  have hbd := norm_waveDeep_sub_le h hR hu
  have hle := (abs_le.1 ((Complex.abs_re_le_norm _).trans hbd)).1
  rw [Complex.sub_re, Complex.ofReal_re] at hle
  linarith

/-- **The wave's deep layers are `½ log(2u − 1)` up to a constant**, as `u → ½⁺`. -/
theorem waveDeep_bounded (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (1 / 2 : ℝ), |(waveDeep α β u).re - 1 / 2 * Real.log (2 * u - 1)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := wave_second_layer_bounded h hcone
  have hev := tendsto_two_mul_half.eventually hC₀
  have hK := primeCube_nonneg
  refine ⟨C₀ / 2 + 4 * primeCube, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with u h1 hu
  have hu' : (1 : ℝ) / 2 < u := hu
  have hle := waveDeep_re_le h hR hu'
  have hge := waveDeep_re_ge h hR hu'
  have h1' := abs_le.1 h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem waveDeep_ratio (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    Tendsto (fun u : ℝ => (waveDeep α β u).re / (1 / 2 * Real.log (2 * u - 1))) (𝓝[>] (1 / 2)) (𝓝 1) := by
  obtain ⟨C, hC⟩ := waveDeep_bounded h hcone hR
  exact tendsto_div_of_sub_bounded
    ((tendsto_log_sub_one.comp tendsto_two_mul_half).const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2)) hC

/-- **The factor of the wave's deep layers vanishes at the seam like a square root.** -/
theorem norm_exp_waveDeep_sqrt (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in 𝓝[>] (1 / 2 : ℝ),
      c * √(2 * u - 1) ≤ ‖Complex.exp (waveDeep α β u)‖ ∧ ‖Complex.exp (waveDeep α β u)‖ ≤ C * √(2 * u - 1) := by
  obtain ⟨C₁, hC₁⟩ := waveDeep_bounded h hcone hR
  refine ⟨Real.exp (-C₁), Real.exp C₁, Real.exp_pos _, ?_⟩
  filter_upwards [hC₁, self_mem_nhdsWithin] with u h1 hu
  have hu' : (1 : ℝ) / 2 < u := hu
  have hy : (0 : ℝ) < 2 * u - 1 := by linarith
  have hs : Real.exp (1 / 2 * Real.log (2 * u - 1)) = √(2 * u - 1) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, mul_comm]
  have h1' := abs_le.1 h1
  have e : ‖Complex.exp (waveDeep α β u)‖ =
      Real.exp ((waveDeep α β u).re - 1 / 2 * Real.log (2 * u - 1)) * √(2 * u - 1) := by
    rw [Complex.norm_exp, ← hs, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  have hsq : 0 ≤ √(2 * u - 1) := Real.sqrt_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1'.1) hsq, mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1'.2) hsq⟩

/-- A prime's deep layers for `ζ` are its second layer up to `4x³`. -/
theorem deepR_sub_le (p : Nat.Primes) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    deepR p σ ≤ (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 / 2 + 4 * (((p : ℕ) : ℝ) ^ (-σ)) ^ 3 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((p : ℕ) : ℝ) ^ (-σ) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  have hx1 : x < 3 / 4 := by rw [hx]; exact rpow_prime_lt hσ
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_pos hx0]; linarith) 2
  have hsum : ∑ i ∈ Finset.range 2, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum, abs_of_pos hx0, show (2 + 1 : ℕ) = 3 from rfl] at h
  have h4 : x ^ 3 / (1 - x) ≤ 4 * x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg hx0.le 3) (by linarith : (0 : ℝ) ≤ 3 - 4 * x)]
  have h5 := (abs_le.1 (h.trans h4)).1
  unfold deepR
  rw [← hx]
  linarith

/-- **The vacuum's deep layers are `−½ log(2σ − 1)` up to a constant**, as `σ → ½⁺`. -/
theorem vacuum_deep_bounded :
    ∃ C : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] (1 / 2 : ℝ), |(∑' p : Nat.Primes, deepR p σ) + 1 / 2 * Real.log (2 * σ - 1)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := prime_first_layer_bounded
  have hev := tendsto_two_mul_half.eventually hC₁
  have hK := primeCube_nonneg
  refine ⟨C₁ / 2 + 4 * primeCube, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with σ h1 hσ
  have hσ' : (1 : ℝ) / 2 < σ := hσ
  have hσ0 : 0 < σ := by linarith
  have hsum := (deep_real_iff hσ0).2 hσ'
  have hs2 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 * σ)) := (first_layer_iff (2 * σ)).2 (by linarith)
  have hsq : ∀ p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * σ)) := fun p => by
    rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg _)]; ring_nf
  have hcube : ∀ p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ)) ^ 3 ≤ ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun p => by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) (by push_cast; linarith)
  have hlo := (hs2.mul_left (1 / 2)).tsum_le_tsum
    (fun p : Nat.Primes => by have := (deepR_bounds p hσ0).1; rw [hsq p] at this; linarith) hsum
  rw [tsum_mul_left] at hlo
  have hhi := hsum.tsum_le_tsum
    (fun p : Nat.Primes => by
      have h2 := deepR_sub_le p hσ'.le
      rw [hsq p] at h2
      have h3 := hcube p
      show deepR p σ ≤ 1 / 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ)) + 4 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
      linarith)
    ((hs2.mul_left (1 / 2)).add (summable_primeCube.mul_left 4))
  rw [(hs2.mul_left (1 / 2)).tsum_add (summable_primeCube.mul_left 4), tsum_mul_left, tsum_mul_left] at hhi
  have hpc : primeCube = ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := rfl
  have h1' := abs_le.1 h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **At the seam the wave's deep layers and the vacuum's cancel**, up to a bounded amount. -/
theorem seam_cancel (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (1 / 2 : ℝ), |(waveDeep α β u).re + ∑' p : Nat.Primes, deepR p u| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := waveDeep_bounded h hcone hR
  obtain ⟨C₂, hC₂⟩ := vacuum_deep_bounded
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with u h1 h2
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## 7. All of it -/

/-- **The seam, both sides.** For a wave inside the light cone: the second layer is `log(σ − 1)` up to a constant as `σ → 1⁺`; the mean of
`c_p² − 2 = 2 cos 2θ_p` over the primes, weighted by `p^{−σ}`, is `−1`; the deep layers are `½ log(2u − 1)` up to a constant as `u → ½⁺`, so
their factor is between two multiples of `√(2u − 1)`; the vacuum's deep layers are `−½ log(2σ − 1)` up to a constant; and the two cancel up
to a bounded amount. -/
theorem seam_asymp (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {α β : Nat.Primes → ℂ}
    (hR : ConeRoots lam α β) :
    (∃ C : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        |(∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) - Real.log (σ - 1)| ≤ C) ∧
      Tendsto (fun σ : ℝ => (∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) /
        ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) (𝓝 (-1)) ∧
      (∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (1 / 2 : ℝ), |(waveDeep α β u).re - 1 / 2 * Real.log (2 * u - 1)| ≤ C) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in 𝓝[>] (1 / 2 : ℝ),
        c * √(2 * u - 1) ≤ ‖Complex.exp (waveDeep α β u)‖ ∧ ‖Complex.exp (waveDeep α β u)‖ ≤ C * √(2 * u - 1)) ∧
      (∃ C : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] (1 / 2 : ℝ), |(∑' p : Nat.Primes, deepR p σ) + 1 / 2 * Real.log (2 * σ - 1)| ≤ C) ∧
      ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (1 / 2 : ℝ), |(waveDeep α β u).re + ∑' p : Nat.Primes, deepR p u| ≤ C :=
  ⟨wave_second_layer_bounded h hcone, mean_cos_two_theta h hcone, waveDeep_bounded h hcone hR,
    norm_exp_waveDeep_sqrt h hcone hR, vacuum_deep_bounded, seam_cancel h hcone hR⟩

end RH.PrimeLayer
