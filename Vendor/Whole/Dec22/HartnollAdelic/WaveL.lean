import Vendor.Whole.Dec22.HartnollAdelic.Whittaker
import Vendor.Whole.Dec22.HartnollAdelic.BesselUnique
import Vendor.Whole.Dec22.HartnollAdelic.HeckeCoeff
import Theorems.Thm_RH_Bessel_ArchBessel_exists_besselKernel_ne_zero

/-!
# The Fourier coefficients of Hartnoll–Yang's wave are numbers, and they satisfy Hecke's recursion

`prof ν c y = √y · besselKernel ν (cy)` (`= 2√y K_ν(cy)`) is the Bessel profile.

* `whitSol_prof`: it solves the Whittaker equation `y² f'' + (¼ − ν² − c² y²) f = 0` (`whittaker_ode_bessel`).
* `prof_bounded`: for `c ≥ 1` it and its derivative are bounded on `y > 1` (`norm_besselKernel_le`).
* `coeff_eq_prof`: a solution with `|f|² + |f'|²` integrable on `y > 1` is `C · prof` on `y > 0` (`wron_eq_zero`,
  `whitSol_unique`).
* `prof_scale_up`, `prof_scale_down`: `prof ν (c/p)(py) = √p prof ν c y` and `prof ν (cp)(y/p) = prof ν c y/√p`.
* `scalar_hecke`: if every coefficient function is `a_n(y) = C_n prof ν (2π|n|) y` and the coefficient functions satisfy
  the Hecke relation of `coeffLine_hecke`, then `λ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})`.

On the proof path: this is the Hecke recursion of the wave's Fourier coefficients. With `b(n) = C_n/C_1` it reads
`b(p) b(n) = b(pn) + b(n/p)`, `b(p) = λ_p/√p`, the Euler product of the wave's `L`-function.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Set Filter MeasureTheory RH.Bessel.ArchBessel

/-! ## 1. The Bessel profile -/

/-- The Bessel profile `√y · besselKernel ν (cy)`. -/
noncomputable def prof (ν : ℂ) (c : ℝ) (y : ℝ) : ℂ := (√y : ℂ) * besselKernel ν (c * y)

/-- Its derivative, as `whittaker_ode_bessel` writes it. -/
noncomputable def prof' (ν : ℂ) (c : ℝ) (y : ℝ) : ℂ :=
  (1 / (2 * √y) : ℝ) * besselKernel ν (c * y) + (√y : ℂ) * (c * deriv (fun x : ℝ => besselKernel ν x) (c * y))

/-- **The profile solves the Whittaker equation** with `L = ¼ − ν²`. -/
theorem whitSol_prof (ν : ℂ) {c : ℝ} (hc : 0 < c) : WhitSol (1 / 4 - ν ^ 2) c (prof ν c) (prof' ν c) := by
  intro t ht
  obtain ⟨h1, W'', h2, h3⟩ := whittaker_ode_bessel ν hc ht
  refine ⟨h1, W'', h2, ?_⟩
  simp only [prof]
  linear_combination h3

theorem sqrt_mul_exp_le {y : ℝ} (hy : 1 ≤ y) : √y * Real.exp (1 - y) ≤ Real.exp 1 := by
  have h1 : √y ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    have h2 : √y ≤ y := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  calc √y * Real.exp (1 - y) ≤ Real.exp y * Real.exp (1 - y) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp 1 := by rw [← Real.exp_add]; ring_nf

/-- **The profile and its derivative are bounded beyond `y = 1`** when `c ≥ 1`. -/
theorem prof_bounded (ν : ℂ) {c : ℝ} (hc : 1 ≤ c) :
    ∃ M : ℝ, ∀ y : ℝ, 1 < y → ‖prof ν c y‖ ≤ M ∧ ‖prof' ν c y‖ ≤ M := by
  set B := besselConst ν.re
  set D := besselConst (ν.re + 1) + ‖ν‖ * besselConst ν.re
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg (besselKernel ν 1)).trans (norm_besselKernel_le ν le_rfl)
    simpa using this
  have hD0 : 0 ≤ D := by
    have := (norm_nonneg _).trans (norm_besselKernel_deriv_le ν (x := 1) le_rfl)
    simpa using this
  refine ⟨Real.exp 1 * B + c * Real.exp 1 * D, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := hy.le
  have hcy : 1 ≤ c * y := by nlinarith
  have hsy : 0 ≤ √y := Real.sqrt_nonneg _
  have hs1 : 1 ≤ √y := by rw [Real.one_le_sqrt]; exact hy1
  have hexp : Real.exp (1 - c * y) ≤ Real.exp (1 - y) := Real.exp_le_exp.2 (by nlinarith)
  have hK := norm_besselKernel_le ν hcy
  have hK' := norm_besselKernel_deriv_le ν hcy
  have hsK : √y * ‖besselKernel ν (c * y)‖ ≤ Real.exp 1 * B := by
    calc √y * ‖besselKernel ν (c * y)‖ ≤ √y * (Real.exp (1 - y) * B) := by
          gcongr
          exact hK.trans (mul_le_mul_of_nonneg_right hexp hB0)
      _ = (√y * Real.exp (1 - y)) * B := by ring
      _ ≤ Real.exp 1 * B := mul_le_mul_of_nonneg_right (sqrt_mul_exp_le hy1) hB0
  constructor
  · have : ‖prof ν c y‖ = √y * ‖besselKernel ν (c * y)‖ := by
      rw [prof, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsy]
    rw [this]
    have : 0 ≤ c * Real.exp 1 * D := by positivity
    linarith
  · rw [prof']
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖((1 / (2 * √y) : ℝ) : ℂ) * besselKernel ν (c * y)‖ ≤ Real.exp 1 * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 1 / (2 * √y) * ‖besselKernel ν (c * y)‖ ≤ √y * ‖besselKernel ν (c * y)‖ := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            nlinarith
        _ ≤ _ := hsK
    have e2 : ‖(√y : ℂ) * ((c : ℂ) * deriv (fun x : ℝ => besselKernel ν x) (c * y))‖ ≤ c * Real.exp 1 * D := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hsy, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c)]
      calc √y * (c * ‖deriv (fun x : ℝ => besselKernel ν x) (c * y)‖)
          ≤ √y * (c * (Real.exp (1 - y) * D)) := by
            gcongr
            exact hK'.trans (mul_le_mul_of_nonneg_right hexp hD0)
        _ = c * (√y * Real.exp (1 - y)) * D := by ring
        _ ≤ c * Real.exp 1 * D := by
            gcongr
            exact sqrt_mul_exp_le hy1
    linarith

/-- The profile is nonzero somewhere. -/
theorem prof_ne_zero (ν : ℂ) {c : ℝ} (hc : 0 < c) : ∃ y₀ : ℝ, 0 < y₀ ∧ prof ν c y₀ ≠ 0 := by
  obtain ⟨x, hx, hK⟩ := exists_besselKernel_ne_zero ν
  refine ⟨x / c, div_pos hx hc, ?_⟩
  rw [prof, mul_div_cancel₀ x hc.ne']
  refine mul_ne_zero ?_ hK
  exact_mod_cast (Real.sqrt_pos.2 (div_pos hx hc)).ne'

/-! ## 2. A square-integrable solution is a multiple of the profile -/

/-- **A square-integrable solution is a multiple of the profile.** -/
theorem coeff_eq_prof (ν : ℂ) {c : ℝ} (hc : 1 ≤ c) {f f' : ℝ → ℂ} (hf : WhitSol (1 / 4 - ν ^ 2) c f f')
    (hint : IntegrableOn (fun y => ‖f y‖ ^ 2 + ‖f' y‖ ^ 2) (Ioi 1)) :
    ∃ C : ℂ, ∀ y : ℝ, 0 < y → f y = C * prof ν c y := by
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
  have hg := whitSol_prof ν hc0
  obtain ⟨M, hM⟩ := prof_bounded ν hc
  obtain ⟨y₀, hy₀, hne⟩ := prof_ne_zero ν hc0
  have hw := wron_eq_zero hf hg one_pos (fun y hy => hM y hy) hint hy₀
  exact ⟨f y₀ / prof ν c y₀, fun y hy => whitSol_unique hf hg hy₀ hne hw hy⟩

/-! ## 3. Scaling and the scalar recursion -/

theorem prof_scale_up (ν : ℂ) (c : ℝ) {p : ℝ} (hp : 0 < p) {y : ℝ} (hy : 0 < y) :
    prof ν (c / p) (p * y) = (√p : ℂ) * prof ν c y := by
  simp only [prof]
  rw [Real.sqrt_mul hp.le, show c / p * (p * y) = c * y by field_simp]
  push_cast
  ring

theorem prof_scale_down (ν : ℂ) (c : ℝ) {p : ℝ} (hp : 0 < p) {y : ℝ} (hy : 0 < y) :
    prof ν (c * p) (y / p) = prof ν c y / (√p : ℂ) := by
  simp only [prof]
  have hs : (√p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  rw [Real.sqrt_div' y hp.le, show c * p * (y / p) = c * y by field_simp]
  push_cast
  field_simp

/-- The frequency of the `n`-th coefficient, `2π|n|`. -/
noncomputable def freq (n : ℤ) : ℝ := 2 * Real.pi * |(n : ℝ)|

theorem freq_pos {n : ℤ} (hn : n ≠ 0) : 0 < freq n := by
  unfold freq
  have : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  positivity

theorem freq_div {p : ℕ} (hp : 0 < p) {n : ℤ} (hd : (p : ℤ) ∣ n) : freq (n / p) = freq n / p := by
  obtain ⟨m, rfl⟩ := hd
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Int.mul_ediv_cancel_left m (by exact_mod_cast hp.ne')]
  unfold freq
  push_cast
  rw [abs_mul, Nat.abs_cast]
  field_simp

theorem freq_mul (p : ℕ) (n : ℤ) : freq (n * p) = freq n * p := by
  unfold freq
  push_cast
  rw [abs_mul, Nat.abs_cast]
  ring

/-- **The Hecke recursion of the coefficients**: if `a_n(y) = C_n prof ν (2π|n|) y` for every `n ≠ 0` and the coefficient
functions satisfy the Hecke relation at `p`, then `λ C_n = √p (C_{np} + [p ∣ n] C_{n/p})`. -/
theorem scalar_hecke {ν lam : ℂ} {p : ℕ} (hp : 0 < p) {a : ℤ → ℝ → ℂ} {C : ℤ → ℂ}
    (hcoef : ∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → a n y = C n * prof ν (freq n) y)
    (hH : ∀ (n : ℤ) (y : ℝ), 0 < y →
      lam * a n y = (if (p : ℤ) ∣ n then a (n / p) (p * y) else 0) + (p : ℂ) * a (n * p) (y / p))
    {n : ℤ} (hn : n ≠ 0) :
    lam * C n = (√(p : ℝ) : ℂ) * (C (n * p) + if (p : ℤ) ∣ n then C (n / p) else 0) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hsp : (√(p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
  have hpp : ((√(p : ℝ) : ℝ) : ℂ) * (√(p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
    push_cast
    rfl
  obtain ⟨y₀, hy₀, hne⟩ := prof_ne_zero ν (freq_pos hn)
  have hnp : n * p ≠ 0 := mul_ne_zero hn (by exact_mod_cast hp.ne')
  have h := hH n y₀ hy₀
  rw [hcoef n hn y₀ hy₀, hcoef (n * p) hnp (y₀ / p) (div_pos hy₀ hp0), freq_mul,
    prof_scale_down ν _ hp0 hy₀] at h
  split_ifs at h ⊢ with hd
  · have hnd : n / p ≠ 0 := by
      intro h0
      obtain ⟨m, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left m (by exact_mod_cast hp.ne')] at h0
      exact hn (by rw [h0, mul_zero])
    rw [hcoef (n / p) hnd (p * y₀) (mul_pos hp0 hy₀), freq_div hp hd, prof_scale_up ν _ hp0 hy₀] at h
    rw [← hpp] at h
    field_simp at h
    linear_combination h
  · have h2 : (lam * C n - (√(p : ℝ) : ℂ) * (C (n * p) + 0)) * prof ν (freq n) y₀ = 0 := by
      rw [← hpp] at h
      field_simp at h
      linear_combination h
    have := (mul_eq_zero.1 h2).resolve_right hne
    linear_combination this

end RH.BilliardBound
