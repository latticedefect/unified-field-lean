import Vendor.Whole.Dec24.PrimeLayer.WaveSeam

/-!
# At the seam: the vacuum's deep layers go to `+∞`, a wave's go to `−∞`

Tom, 2026-12-24: "now do the wave's mirror and its seam". `WaveSeam` places the wave's seam at `Re w = 1` (its `L` at `½`) and shows the deep
layers are analytic right of it. Here: what the deep layers do as they reach it.

The second layer of a prime is `(α_p² + β_p²) p^{−2u}/2`. For the vacuum (`ζ`) it is `p^{−2u}/2`, positive. For a wave inside the light cone
`α_p² + β_p² = c_p² − 2` with `c_p = λ_p/√p` (`coneCoeff`, `roots_sq`): it is `2 cos 2θ_p` at the Satake angle, of either sign.

**The vacuum.** `vacuum_deep_tendsto_atTop`: the deep layers of `ζ`, `Σ_p deepR p σ`, tend to `+∞` as `σ → ½⁺` (from `Σ 1/p = ∞`).

**The wave.** The tree has the Rankin–Selberg series of the wave, `Σ_n |b(n)|² n^{−σ}`, with its Euler product
(`HeckeRec.sq_hasProd_of_summable`) and its pole at `σ = 1`, simple, with positive residue (`HeckeWave.rankin_pole`).
* `rankin_first_layer_le`: `Σ_p c_p² p^{−σ} ≤ log Σ_n |b(n)|² n^{−σ} + 2 Σ_p p^{−2}`: each Euler factor is at least `exp(c_p² x − 2x²)`
  (`exp_le_rankin_factor`).
* `log_zeta_le`: `log ζ(σ) ≤ Σ_p p^{−σ} + 2 Σ_p p^{−2}`. `tendsto_sub_mul_norm_zeta`: `(σ − 1) ζ(σ) → 1` (Mathlib's residue).
* **`wave_second_layer_tendsto`**: so `Σ_p (c_p² − 2) p^{−σ} → −∞` as `σ → 1⁺`. The pole of the Rankin–Selberg series is simple and the pole of
  `ζ²` is double: `Σ c_p² p^{−σ}` grows like one `log 1/(σ − 1)` and `2 Σ p^{−σ}` like two.
* `norm_wave_term_sub`: a prime's deep layers differ from its second layer by at most `4 p^{−3u}`. `norm_waveDeep_sub_le`,
  `waveDeep_re_le`: so the wave's deep layers are half its second layer at twice the time, up to `4 Σ_p p^{−3/2}`.
* **`waveDeep_tendsto_atBot`**: the wave's deep layers, `Re waveDeep u`, tend to `−∞` as `u → ½⁺`.
* `norm_exp_waveDeep_tendsto`: so their factor `|exp(waveDeep u)|` tends to `0` at the seam.

`seam_sign` puts the two together.

What is used: the light cone at every prime (Ramanujan for that wave), a hypothesis. What is proved is one side: the sums are bounded above by
`−log 1/(σ − 1)` plus a constant. That the second layer is asymptotic to it (the Sato–Tate mean `−½` of `cos 2θ`) is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology Finset
open RH.BilliardBound (HeckeWave HeckeRec gx)

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. Real inequalities -/

theorem exp_le_inv_one_sub {y : ℝ} (hy : y < 1) : Real.exp y ≤ (1 - y)⁻¹ := by
  have h := Real.add_one_le_exp (-y)
  rw [Real.exp_neg] at h
  exact (le_inv_comm₀ (Real.exp_pos y) (by linarith)).2 (by linarith)

/-- The Rankin–Selberg factor of a prime with coefficient `c² = c2` at `x = p^{−σ}`: `(1 + x)/((1 − x)(1 − (c² − 2)x + x²))`. -/
def rankinFactor (c2 x : ℝ) : ℝ := (1 + x) * ((1 - x) * (1 - (c2 - 2) * x + x ^ 2))⁻¹

theorem rankin_den_pos {c2 x : ℝ} (hc4 : c2 ≤ 4) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) : 0 < 1 - (c2 - 2) * x + x ^ 2 := by
  have h1 : (1 - x) ^ 2 ≤ 1 - (c2 - 2) * x + x ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hc4) hx0.le]
  have h2 : 0 < 1 - x := by linarith
  exact lt_of_lt_of_le (by positivity) h1

/-- **The factor is at least `exp(c² x − 2x²)`.** -/
theorem exp_le_rankin_factor {c2 x : ℝ} (hc4 : c2 ≤ 4) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    Real.exp (c2 * x - 2 * x ^ 2) ≤ rankinFactor c2 x := by
  have hq := rankin_den_pos hc4 hx0 hx1
  have e1 : Real.exp (x - x ^ 2) ≤ 1 + x := by
    have hy : x - x ^ 2 < 1 := by nlinarith [sq_nonneg x]
    refine (exp_le_inv_one_sub hy).trans ?_
    rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg x])]
    nlinarith [pow_nonneg hx0.le 3]
  have e2 : Real.exp x ≤ (1 - x)⁻¹ := exp_le_inv_one_sub (by linarith)
  have e3 : Real.exp ((c2 - 2) * x - x ^ 2) ≤ (1 - (c2 - 2) * x + x ^ 2)⁻¹ := by
    have := exp_le_inv_one_sub (y := (c2 - 2) * x - x ^ 2) (by linarith)
    rwa [show 1 - ((c2 - 2) * x - x ^ 2) = 1 - (c2 - 2) * x + x ^ 2 by ring] at this
  have hsplit : Real.exp (c2 * x - 2 * x ^ 2) =
      Real.exp (x - x ^ 2) * (Real.exp x * Real.exp ((c2 - 2) * x - x ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hsplit, rankinFactor, mul_inv]
  exact mul_le_mul e1 (mul_le_mul e2 e3 (Real.exp_pos _).le (inv_nonneg.2 (by linarith))) (by positivity) (by linarith)

/-- The factor is at least `1`. -/
theorem one_le_rankin_factor {c2 x : ℝ} (hc0 : 0 ≤ c2) (hc4 : c2 ≤ 4) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    1 ≤ rankinFactor c2 x := by
  have hx : 0 < 1 - x := by linarith
  have hq := rankin_den_pos hc4 hx0 hx1
  rw [rankinFactor, ← div_eq_mul_inv, one_le_div (mul_pos hx hq)]
  nlinarith [mul_nonneg (mul_nonneg hc0 hx0.le) hx.le, sq_nonneg x, pow_nonneg hx0.le 3]

theorem inv_one_sub_le_exp {x : ℝ} (hx1 : x ≤ 1 / 2) : (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]

/-- A product of real factors, each at least `1`: every finite product is at most the infinite one. (Mathlib's `prod_le_hasProd` asks for an
ordered monoid, which `ℝ` under multiplication is not.) -/
theorem prod_le_of_hasProd_real {ι : Type*} {f : ι → ℝ} {a : ℝ} (hf : ∀ i, 1 ≤ f i) (h : HasProd f a) (S : Finset ι) :
    ∏ i ∈ S, f i ≤ a := by
  refine ge_of_tendsto h <| .filter_mono (SummationFilter.unconditional ι).le_atTop <|
    eventually_atTop.2 ⟨S, fun T hT => ?_⟩
  rw [← Finset.prod_sdiff hT]
  have h1 : (1 : ℝ) ≤ ∏ i ∈ T \ S, f i := by
    calc (1 : ℝ) = ∏ _i ∈ T \ S, (1 : ℝ) := by rw [Finset.prod_const_one]
      _ ≤ ∏ i ∈ T \ S, f i := Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => hf i
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => zero_le_one.trans (hf i)) h1

/-- Two products of nonnegative real factors, compared factor by factor. -/
theorem hasProd_le_real {ι : Type*} {f g : ι → ℝ} {a b : ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) (hf : HasProd f a)
    (hg : HasProd g b) : a ≤ b :=
  le_of_tendsto_of_tendsto' hf hg fun _ => Finset.prod_le_prod (fun i _ => h0 i) fun i _ => h i

/-! ## 2. Primes -/

theorem cpow_prime_real (p : Nat.Primes) (σ : ℝ) : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.ofReal_natCast]

theorem rpow_prime_le_half (p : Nat.Primes) {σ : ℝ} (hσ : 1 ≤ σ) : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
  have h1 : ((p : ℕ) : ℝ) ^ (-σ) ≤ ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [rpow_neg_one] at h1
  have h2 : (((p : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp
  linarith

theorem sq_rpow_prime_le (p : Nat.Primes) {σ : ℝ} (hσ : 1 ≤ σ) :
    (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
  rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) (by linarith)

/-- `Σ_p p^{−2}`. -/
def primeSq : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ))

theorem summable_primeSq : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := (first_layer_iff 2).2 (by norm_num)

/-- `Σ_p p^{−3/2}`. -/
def primeCube : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))

theorem summable_primeCube : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
  (first_layer_iff (3 / 2)).2 (by norm_num)

/-! ## 3. The vacuum's deep layers go to `+∞` at the seam -/

/-- **The deep layers of `ζ` tend to `+∞` as `σ → ½⁺`.** -/
theorem vacuum_deep_tendsto_atTop : Tendsto (fun σ : ℝ => ∑' p : Nat.Primes, deepR p σ) (𝓝[>] (1 / 2)) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hex : ∃ S : Finset Nat.Primes, M + 1 < ∑ p ∈ S, 1 / ((p : ℕ) : ℝ) / 2 := by
    by_contra hno
    push Not at hno
    apply Nat.Primes.not_summable_one_div
    refine summable_of_sum_le (c := 2 * (M + 1)) (fun p => by positivity) fun S => ?_
    have := hno S
    rw [← Finset.sum_div] at this
    linarith
  obtain ⟨S, hS⟩ := hex
  have hcont : Continuous fun σ : ℝ => ∑ p ∈ S, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 / 2 := by
    refine continuous_finsetSum S fun p _ => ?_
    have hp : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    exact (((Real.continuous_const_rpow hp).comp continuous_neg).pow 2).div_const 2
  have hval : ∑ p ∈ S, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 / 2 = ∑ p ∈ S, 1 / ((p : ℕ) : ℝ) / 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg _), show -(1 / 2 : ℝ) * 2 = -1 by norm_num, rpow_neg_one, one_div]
  have hev : ∀ᶠ σ in 𝓝 (1 / 2 : ℝ), M + 1 < ∑ p ∈ S, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 / 2 :=
    hcont.continuousAt.eventually (lt_mem_nhds (by
      show M + 1 < ∑ p ∈ S, (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 / 2
      rw [hval]
      exact hS))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with σ h1 hσ
  have hσ' : (1 : ℝ) / 2 < σ := hσ
  have hσ0 : 0 < σ := by linarith
  have hsum := (deep_real_iff hσ0).2 hσ'
  have h2 : ∑ p ∈ S, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 / 2 ≤ ∑ p ∈ S, deepR p σ :=
    Finset.sum_le_sum fun p _ => (deepR_bounds p hσ0).1
  have h3 : ∑ p ∈ S, deepR p σ ≤ ∑' p : Nat.Primes, deepR p σ :=
    hsum.sum_le_tsum S fun p _ => le_trans (by positivity) (deepR_bounds p hσ0).1
  linarith

/-! ## 4. The Rankin–Selberg series bounds the wave's first-layer squares -/

/-- **`Σ_p c_p² p^{−σ} ≤ log Σ_n |b(n)|² n^{−σ} + 2 Σ_p p^{−2}`**, for coefficients `b(p) = c_p` real with `c_p² ≤ 4`; and the series is at least
`1`. From the tree's Euler product of the Rankin–Selberg series. -/
theorem rankin_first_layer_le {b : ℕ → ℂ} (hHR : HeckeRec b) (hb0 : b 0 = 0) {c : Nat.Primes → ℝ}
    (hbc : ∀ p : Nat.Primes, b p = (c p : ℂ)) (hc : ∀ p, c p ^ 2 ≤ 4) {σ : ℝ} (hσ : 1 < σ)
    (hsum : Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :
    1 ≤ ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) ∧
      ∑' p : Nat.Primes, c p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) ≤
        Real.log (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) + 2 * primeSq := by
  have hx0 : ∀ p : Nat.Primes, 0 < ((p : ℕ) : ℝ) ^ (-σ) := fun p => rpow_pos_of_pos (by exact_mod_cast p.2.pos) _
  have hx1 : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := fun p => rpow_prime_le_half p hσ.le
  have hf1 : ∀ p : Nat.Primes, 1 ≤ rankinFactor (c p ^ 2) (((p : ℕ) : ℝ) ^ (-σ)) := fun p =>
    one_le_rankin_factor (sq_nonneg _) (hc p) (hx0 p) (hx1 p)
  -- the complex Euler product, with real factors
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
  -- the norm of the series is at most the series of the norms
  have hterm : ∀ n : ℕ, ‖b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ))‖ = ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hb0]
    · rw [norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos hn]
      simp
  have hLA : ‖∑' n : ℕ, b n ^ 2 * (n : ℂ) ^ (-(σ : ℂ))‖ ≤ ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr hterm))
    simpa only [hterm] using hsum
  have hprod : ∀ S : Finset Nat.Primes,
      ∏ p ∈ S, rankinFactor (c p ^ 2) (((p : ℕ) : ℝ) ^ (-σ)) ≤ ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := fun S =>
    (prod_le_of_hasProd_real hf1 hWn S).trans hLA
  have hA1 : 1 ≤ ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by simpa using hprod ∅
  refine ⟨hA1, ?_⟩
  have hS : ∀ S : Finset Nat.Primes, ∑ p ∈ S, c p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) ≤
      Real.log (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) + 2 * primeSq := fun S => by
    have h1 : ∑ p ∈ S, (c p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) - 2 * (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) ≤
        Real.log (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) := by
      rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sum]
      exact (Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le)
        (fun p _ => exp_le_rankin_factor (hc p) (hx0 p) (hx1 p))).trans (hprod S)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : ∑ p ∈ S, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ primeSq :=
      (Finset.sum_le_sum fun p _ => sq_rpow_prime_le p hσ.le).trans
        (summable_primeSq.sum_le_tsum S fun p _ => rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  exact Real.tsum_le_of_sum_le (fun p => mul_nonneg (sq_nonneg _) (hx0 p).le) hS

/-! ## 5. `ζ` near its pole -/

/-- **`log ζ(σ) ≤ Σ_p p^{−σ} + 2 Σ_p p^{−2}`**, for real `σ > 1`. -/
theorem log_zeta_le {σ : ℝ} (hσ : 1 < σ) :
    Real.log ‖riemannZeta σ‖ ≤ (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) + 2 * primeSq := by
  have hZ := (riemannZeta_eulerProduct_hasProd (s := (σ : ℂ)) (by simpa using hσ)).norm
  have hfun : (fun p : Nat.Primes => ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖) =
      fun p : Nat.Primes => (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ := by
    funext p
    have hx := rpow_prime_le_half p hσ.le
    rw [cpow_prime_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  rw [hfun] at hZ
  have hs1 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := (first_layer_iff σ).2 hσ
  have hs2 : Summable fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 :=
    Summable.of_nonneg_of_le (fun p => sq_nonneg _) (fun p => sq_rpow_prime_le p hσ.le) summable_primeSq
  have hE := ((hs1.add (hs2.mul_left 2)).hasSum).rexp
  have hle := hasProd_le_real
    (fun p : Nat.Primes => inv_nonneg.2 (by have := rpow_prime_le_half p hσ.le; linarith))
    (fun p : Nat.Primes => inv_one_sub_le_exp (rpow_prime_le_half p hσ.le)) hZ hE
  have hpos : 0 < ‖riemannZeta σ‖ := norm_pos_iff.2 (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ))
  have h1 : Real.log ‖riemannZeta σ‖ ≤
      ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ) + 2 * (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) := by
    rw [Real.log_le_iff_le_exp hpos]
    exact hle
  rw [hs1.tsum_add (hs2.mul_left 2), tsum_mul_left] at h1
  have h2 : ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ primeSq :=
    hs2.tsum_le_tsum (fun p => sq_rpow_prime_le p hσ.le) summable_primeSq
  linarith

/-- `(σ − 1) ζ(σ) → 1` as `σ → 1⁺` (Mathlib's `riemannZeta_residue_one`). -/
theorem tendsto_sub_mul_norm_zeta : Tendsto (fun σ : ℝ => (σ - 1) * ‖riemannZeta σ‖) (𝓝[>] 1) (𝓝 1) := by
  have hmap : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro h
      have h' : (σ : ℂ) = 1 := h
      have h1 : σ = 1 := by exact_mod_cast h'
      exact (ne_of_gt (show (1 : ℝ) < σ from hσ)) h1
  have h := (riemannZeta_residue_one.comp hmap).norm
  rw [norm_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (1 : ℝ) < σ := hσ
  simp only [Function.comp_apply, norm_mul]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-! ## 6. The wave's second layer goes to `−∞` at the seam -/

/-- The coefficient of a prime for the wave: `c_p = λ_p/√p`, which is `2 cos θ_p` inside the light cone. -/
def coneCoeff (lam : ℕ → ℂ) (p : Nat.Primes) : ℝ := (lam (p : ℕ)).re / √((p : ℕ) : ℝ)

theorem coneCoeff_sq_le (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) (p : Nat.Primes) : coneCoeff lam p ^ 2 ≤ 4 := by
  have h := abs_le.1 (coeff_le_two (by exact_mod_cast p.2.pos : (0 : ℝ) < ((p : ℕ) : ℝ)) (hcone p p.2))
  exact (sq_le_sq' h.1 h.2).trans_eq (by norm_num)

/-- **The wave's second layer, `Σ_p (c_p² − 2) p^{−σ}`, tends to `−∞` as `σ → 1⁺`**: the Rankin–Selberg pole is simple and the pole of `ζ²` is
double. -/
theorem wave_second_layer_tendsto (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (fun σ : ℝ => ∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) atBot := by
  obtain ⟨C₁, b, -, hHR, hb0, -, hbp, hrs, hRpos, hpole⟩ := h.rankin_pole
  have hbc : ∀ p : Nat.Primes, b p = (coneCoeff lam p : ℂ) := fun p => by
    have hlr : lam (p : ℕ) = ((lam (p : ℕ)).re : ℂ) := Complex.ext rfl (by simp [h.lam_real p.2])
    rw [hbp p p.2, coneCoeff, Complex.ofReal_div, ← hlr]
  have hc4 := coneCoeff_sq_le hcone
  -- the comparison function
  have hG1 := (Real.continuousAt_log hRpos.ne').tendsto.comp hpole
  have hG2 := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sub_mul_norm_zeta
  have hmap0 : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ' : (1 : ℝ) < σ := hσ
      show (0 : ℝ) < σ - 1
      linarith
  have hG3 := Real.tendsto_log_nhdsGT_zero.comp hmap0
  have hG := ((hG1.sub (hG2.const_mul 2)).add_const (6 * primeSq)).add_atBot hG3
  refine tendsto_atBot_mono' _ ?_ hG
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (1 : ℝ) < σ := hσ
  have hs1 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := (first_layer_iff σ).2 hσ'
  have hsc : Summable fun p : Nat.Primes => coneCoeff lam p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))
      (fun p => mul_le_mul_of_nonneg_right (hc4 p) (rpow_nonneg (Nat.cast_nonneg _) _)) (hs1.mul_left 4)
  have hT : ∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ) =
      (∑' p : Nat.Primes, coneCoeff lam p ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)) - 2 * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
    rw [← tsum_mul_left, ← hsc.tsum_sub (hs1.mul_left 2)]
    exact tsum_congr fun p => by ring
  obtain ⟨hA1, hRS⟩ := rankin_first_layer_le hHR hb0 hbc hc4 hσ' (hrs σ hσ')
  have hZ := log_zeta_le hσ'
  have hA0 : (0 : ℝ) < ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by linarith
  have hζ0 : 0 < ‖riemannZeta σ‖ := norm_pos_iff.2 (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ'))
  have hd : (0 : ℝ) < σ - 1 := by linarith
  have e1 : Real.log ((σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) =
      Real.log (σ - 1) + Real.log (∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) := Real.log_mul hd.ne' hA0.ne'
  have e2 : Real.log ((σ - 1) * ‖riemannZeta σ‖) = Real.log (σ - 1) + Real.log ‖riemannZeta σ‖ :=
    Real.log_mul hd.ne' hζ0.ne'
  simp only [Function.comp_apply]
  rw [hT, e1, e2]
  linarith

/-! ## 7. The wave's deep layers go to `−∞` at the seam -/

/-- `α_p² + β_p² = c_p² − 2`: the second layer of a prime's lag is `2 cos 2θ_p`. -/
theorem roots_sq (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) (p : Nat.Primes) :
    α p ^ 2 + β p ^ 2 = ((coneCoeff lam p ^ 2 - 2 : ℝ) : ℂ) := by
  obtain ⟨hs, hm, -, -⟩ := hR
  have hlr : lam (p : ℕ) = ((lam (p : ℕ)).re : ℂ) := Complex.ext rfl (by simp [h.lam_real p.2])
  have hc : α p + β p = (coneCoeff lam p : ℂ) := by rw [hs p, coneCoeff, Complex.ofReal_div, ← hlr]
  push_cast
  rw [← hc]
  linear_combination -2 * hm p

/-- `log(1 + w) = w − w²/2` up to `2|w|³`, for `|w| ≤ ¾` (Mathlib's `Complex.norm_log_sub_logTaylor_le`). -/
theorem norm_log_cubic {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) : ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ 2 * ‖w‖ ^ 3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (z := w) (by linarith)
  have hT : Complex.logTaylor (2 + 1) w = w - w ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [hT, show (2 + 1 : ℕ) = 3 from rfl] at h
  have hd : (1 - ‖w‖)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h3 : 0 ≤ ‖w‖ ^ 3 := by positivity
  refine h.trans ?_
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hd h3]

/-- **A prime's deep layers are its second layer up to `4|X|³`.** -/
theorem norm_wave_term_sub {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) {X : ℂ} (hX : ‖X‖ ≤ 3 / 4) :
    ‖(rootLag α β X - (α + β) * X) - (α ^ 2 + β ^ 2) * X ^ 2 / 2‖ ≤ 4 * ‖X‖ ^ 3 := by
  have ha := norm_log_cubic (w := -(α * X)) (by rw [norm_neg, norm_mul, hα, one_mul]; exact hX)
  have hb := norm_log_cubic (w := -(β * X)) (by rw [norm_neg, norm_mul, hβ, one_mul]; exact hX)
  rw [norm_neg, norm_mul, hα, one_mul] at ha
  rw [norm_neg, norm_mul, hβ, one_mul] at hb
  have e : (rootLag α β X - (α + β) * X) - (α ^ 2 + β ^ 2) * X ^ 2 / 2 =
      -(Complex.log (1 + -(α * X)) - (-(α * X) - (-(α * X)) ^ 2 / 2)) -
        (Complex.log (1 + -(β * X)) - (-(β * X) - (-(β * X)) ^ 2 / 2)) := by
    unfold rootLag
    ring_nf
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith

/-- **The wave's deep layers are half its second layer at twice the time, up to `4 Σ_p p^{−3/2}`.** -/
theorem norm_waveDeep_sub_le (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) {u : ℝ} (hu : 1 / 2 < u) :
    ‖waveDeep α β u -
        ((1 / 2 * (∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-(2 * u))) : ℝ) : ℂ)‖ ≤ 4 * primeCube := by
  have hα := hR.2.2.1
  have hβ := hR.2.2.2
  have hc4 : ∀ p : Nat.Primes, |coneCoeff lam p ^ 2 - 2| ≤ 2 := fun p => by
    have h1 : ‖((coneCoeff lam p ^ 2 - 2 : ℝ) : ℂ)‖ ≤ 2 := by
      rw [← roots_sq h hR p]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, norm_pow, hα p, hβ p]
      norm_num
    rwa [Complex.norm_real, Real.norm_eq_abs] at h1
  -- the second layer, real
  set m : Nat.Primes → ℝ := fun p => (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-(2 * u)) / 2 with hm
  have hs2 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 * u)) := (first_layer_iff (2 * u)).2 (by linarith)
  have hms : Summable m := by
    refine Summable.of_norm_bounded hs2 fun p => ?_
    have hx : 0 ≤ ((p : ℕ) : ℝ) ^ (-(2 * u)) := rpow_nonneg (Nat.cast_nonneg _) _
    rw [hm, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hx, abs_two]
    have := mul_le_mul_of_nonneg_right (hc4 p) hx
    linarith
  -- each prime
  have hX : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-(u : ℂ))‖ = ((p : ℕ) : ℝ) ^ (-u) := fun p => by
    rw [norm_cpow_prime, Complex.ofReal_re]
  have hterm : ∀ p : Nat.Primes,
      ‖(rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-(u : ℂ))) - (α p + β p) * ((p : ℕ) : ℂ) ^ (-(u : ℂ))) - ((m p : ℝ) : ℂ)‖ ≤
        4 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun p => by
    have hx34 : ‖((p : ℕ) : ℂ) ^ (-(u : ℂ))‖ ≤ 3 / 4 := by rw [hX]; exact (rpow_prime_lt hu.le).le
    have h1 := norm_wave_term_sub (hα p) (hβ p) hx34
    have e : (α p ^ 2 + β p ^ 2) * (((p : ℕ) : ℂ) ^ (-(u : ℂ))) ^ 2 / 2 = ((m p : ℝ) : ℂ) := by
      rw [roots_sq h hR p, cpow_prime_real, hm]
      have h2 : (((p : ℕ) : ℝ) ^ (-u)) ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * u)) := by
        rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg _)]; ring_nf
      simp only [← h2]
      push_cast
      ring
    rw [e, hX] at h1
    have h3 : (((p : ℕ) : ℝ) ^ (-u)) ^ 3 ≤ ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) (by push_cast; linarith)
    linarith
  have hts := wave_deep_summable hα hβ (s := (u : ℂ)) (by simpa using hu)
  have hmc : Summable fun p : Nat.Primes => ((m p : ℝ) : ℂ) := Complex.summable_ofReal.2 hms
  have hdiff : waveDeep α β u - ((∑' p : Nat.Primes, m p : ℝ) : ℂ) =
      ∑' p : Nat.Primes, ((rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-(u : ℂ))) - (α p + β p) * ((p : ℕ) : ℂ) ^ (-(u : ℂ))) -
        ((m p : ℝ) : ℂ)) := by
    rw [waveDeep, Complex.ofReal_tsum, ← hts.tsum_sub hmc]
  have hbd : ‖waveDeep α β u - ((∑' p : Nat.Primes, m p : ℝ) : ℂ)‖ ≤ 4 * primeCube := by
    rw [hdiff, primeCube, ← tsum_mul_left]
    have hsn : Summable fun p : Nat.Primes =>
        ‖(rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-(u : ℂ))) - (α p + β p) * ((p : ℕ) : ℂ) ^ (-(u : ℂ))) - ((m p : ℝ) : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun p => norm_nonneg _) hterm (summable_primeCube.mul_left 4)
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm (summable_primeCube.mul_left 4))
  have hmsum : ∑' p : Nat.Primes, m p = 1 / 2 * ∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-(2 * u)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun p => by rw [hm]; ring
  rw [← hmsum]
  exact hbd

/-- **The wave's deep layers are at most half its second layer at twice the time, plus a constant.** -/
theorem waveDeep_re_le (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) {u : ℝ} (hu : 1 / 2 < u) :
    (waveDeep α β u).re ≤
      1 / 2 * (∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-(2 * u))) + 4 * primeCube := by
  have hbd := norm_waveDeep_sub_le h hR hu
  have hle := (Complex.re_le_norm _).trans hbd
  rw [Complex.sub_re, Complex.ofReal_re] at hle
  linarith

/-- **The wave's deep layers tend to `−∞` as `u → ½⁺`.** -/
theorem waveDeep_tendsto_atBot (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    Tendsto (fun u : ℝ => (waveDeep α β u).re) (𝓝[>] (1 / 2)) atBot := by
  have hmap : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] (1 / 2)) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const_mul (2 : ℝ)).tendsto' (1 / 2) 1 (by norm_num)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : (1 : ℝ) / 2 < u := hu
      show (1 : ℝ) < 2 * u
      linarith
  have hT := (wave_second_layer_tendsto h hcone).comp hmap
  have hG := tendsto_atBot_add_const_right _ (4 * primeCube) (hT.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_atBot_mono' _ ?_ hG
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact waveDeep_re_le h hR hu

/-- **So their factor tends to `0` at the seam**: `|exp(waveDeep u)| → 0` as `u → ½⁺`. -/
theorem norm_exp_waveDeep_tendsto (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    Tendsto (fun u : ℝ => ‖Complex.exp (waveDeep α β u)‖) (𝓝[>] (1 / 2)) (𝓝 0) := by
  have := Real.tendsto_exp_atBot.comp (waveDeep_tendsto_atBot h hcone hR)
  refine this.congr fun u => ?_
  rw [Function.comp_apply, Complex.norm_exp]

/-! ## 8. All of it -/

/-- **The sign at the seam.** As the seam is reached from the right, the deep layers of the vacuum tend to `+∞`; and for a wave inside the
light cone the second layer `Σ_p (c_p² − 2) p^{−σ}` tends to `−∞` as `σ → 1⁺`, the deep layers tend to `−∞` as `u → ½⁺`, and their factor
`|exp(waveDeep u)|` tends to `0`. -/
theorem seam_sign (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {α β : Nat.Primes → ℂ}
    (hR : ConeRoots lam α β) :
    Tendsto (fun σ : ℝ => ∑' p : Nat.Primes, deepR p σ) (𝓝[>] (1 / 2)) atTop ∧
      Tendsto (fun σ : ℝ => ∑' p : Nat.Primes, (coneCoeff lam p ^ 2 - 2) * ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) atBot ∧
      Tendsto (fun u : ℝ => (waveDeep α β u).re) (𝓝[>] (1 / 2)) atBot ∧
      Tendsto (fun u : ℝ => ‖Complex.exp (waveDeep α β u)‖) (𝓝[>] (1 / 2)) (𝓝 0) :=
  ⟨vacuum_deep_tendsto_atTop, wave_second_layer_tendsto h hcone, waveDeep_tendsto_atBot h hcone hR,
    norm_exp_waveDeep_tendsto h hcone hR⟩

end RH.PrimeLayer
