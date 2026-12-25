import Vendor.Whole.Dec25.RootIILimit.HeatMode
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The wave function of a mode, and the probability that it has flipped

The mode of `SpeedFree.lean` is the oscillator `½(P² + W(t)² x²)`, `W(t) = ω e^{−t}`. `SpeedFree.lean` said that the passage from the oscillator to the equation of the mode is not formalised; here is that passage
for its lowest state.

* `psi`: the Gaussian `(2πr)^{−1/4} exp (−iφ − (1 − 2iD) x²/4r)`, `r = |u|²`, `D = Re(ū u')`, `φ' = 1/4r`.
* **`psi_schrodinger`**: it solves `i ∂_t ψ = −½ ∂_x² ψ + ½ W(t)² x² ψ`. `psi_start`: at the time `0` it is the lowest state `ground ω`. `psi_norm`: `∫ |ψ|² = 1`.
* **`psi_energy`**: `∫ (½ |∂_x ψ|² + ½ W² x² |ψ|²) = en`: the energy of `SpeedFree.lean` is the mean energy of the wave function; so `heat = W |β|²` is its heat.
* **`psi_ladder`**: `ᾱ (A ψ) = β̄ (A† ψ)` for the lowering and raising operators `A`, `A†` of the oscillator of the time `t`: Bogoliubov's transformation, on the state.
* **`psi_survival`**: `|⟨ground W(t), ψ(t)⟩|² = 1/|α|`: the probability of having left the lowest state is `1 − 1/|α|`. **`survival_prod`**: for a finite set of modes the probability is the product.
* **`pair_law`**: two modes of the same frequency (`k` and `−k`) form a pair; a normalised array `c n m` of amplitudes with the two relations `α a_k = β a†_{−k}`, `α a_{−k} = β a†_k` has
  `|c n m|² = geo B n` for `n = m` and `0` otherwise, `B = |β|²`. So the number of quanta in `k` has the law `geo B`, its mean is `|β|²` and its entropy `entr |β|²`
  (`geo_mean`, `geo_entropy`). `geo_zero`: nothing in the pair with probability `(1/|α|)²`.

What is not here: that the solution of the Schrödinger equation is the only one; the passage from a function of two variables to its array of amplitudes in the levels of the two modes (that the
relation of `psi_ladder` becomes that of `pair_law`). **The entropy**: the state of one real oscillator is pure and has only even levels; `entr |β|²` is the entropy of the count in one mode of a pair, not
of the levels of one real oscillator.

Used by name: `HeatMode.lean`, `SpeedFree.lean`. New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Set Filter Topology MeasureTheory RH.GravityLaw.RootIILimit.Free

open scoped ComplexConjugate

/-! ## 1. The wave function -/

/-- The variance of the field in the mode. -/
def var (a b : ℝ → ℝ) (t : ℝ) : ℝ := a t ^ 2 + b t ^ 2

/-- `Re (ū u')`. -/
def drift (a b p q : ℝ → ℝ) (t : ℝ) : ℝ := a t * p t + b t * q t

/-- The phase. -/
def phase (a b : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, 1 / (4 * var a b s)

/-- The coefficient of `−x²/2` in the exponent. -/
def width (a b p q : ℝ → ℝ) (t : ℝ) : ℂ := (1 - 2 * Complex.I * drift a b p q t) / (2 * var a b t)

/-- **The wave function of the mode.** -/
def psi (a b p q : ℝ → ℝ) (t x : ℝ) : ℂ :=
  (((2 * Real.pi * var a b t) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * Complex.exp (-(Complex.I * phase a b t) - width a b p q t / 2 * x ^ 2)

/-- The lowest state of the oscillator of frequency `W`. -/
def ground (W x : ℝ) : ℝ := (W / Real.pi) ^ (1 / 4 : ℝ) * Real.exp (-(W / 2 * x ^ 2))

section wave

variable {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q)
include hω H

theorem var_pos (t : ℝ) : 0 < var a b t := by
  have w := wronskian hω H t
  by_contra h
  have h1 : a t ^ 2 + b t ^ 2 ≤ 0 := not_lt.1 h
  have ha : a t = 0 := by nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
  have hb : b t = 0 := by nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
  rw [ha, hb] at w; norm_num at w

theorem hasDerivAt_var (t : ℝ) : HasDerivAt (var a b) (2 * drift a b p q t) t :=
  (((H.da t).pow 2).add ((H.db t).pow 2)).congr_deriv (by simp [drift]; ring)

theorem hasDerivAt_drift (t : ℝ) : HasDerivAt (drift a b p q) (p t ^ 2 + q t ^ 2 - freq ω t ^ 2 * var a b t) t :=
  (((H.da t).mul (H.dp t)).add ((H.db t).mul (H.dq t))).congr_deriv (by simp [var]; ring)

theorem hasDerivAt_phase (t : ℝ) : HasDerivAt (phase a b) (1 / (4 * var a b t)) t := by
  have hc : Continuous fun s => 1 / (4 * var a b s) :=
    continuous_const.div (continuous_const.mul (continuous_iff_continuousAt.2 fun s => (hasDerivAt_var hω H s).continuousAt)) fun s => by have := var_pos hω H s; positivity
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- `r |u'|² = D² + ¼`. -/
theorem uncertainty (t : ℝ) : var a b t * (p t ^ 2 + q t ^ 2) = drift a b p q t ^ 2 + 1 / 4 := by
  have w := wronskian hω H t
  have : (1 : ℝ) / 4 = (a t * q t - b t * p t) ^ 2 := by rw [w]; norm_num
  rw [this, var, drift]; ring

omit hω H in
theorem hasDerivAt_psi_x (a b p q : ℝ → ℝ) (t x : ℝ) : HasDerivAt (psi a b p q t) (-(width a b p q t * x) * psi a b p q t x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(Complex.I * phase a b t) - width a b p q t / 2 * (x : ℂ) ^ 2) (-(width a b p q t * x)) x := by
    refine ((((hasDerivAt_id x).ofReal_comp).pow 2).const_mul (width a b p q t / 2)).const_sub (-(Complex.I * phase a b t)) |>.congr_deriv ?_
    simp; ring
  exact (h1.cexp.const_mul _).congr_deriv (by rw [psi]; ring)

omit hω H in
theorem deriv_deriv_psi (a b p q : ℝ → ℝ) (t x : ℝ) :
    deriv (deriv (psi a b p q t)) x = (width a b p q t ^ 2 * x ^ 2 - width a b p q t) * psi a b p q t x := by
  have h1 : deriv (psi a b p q t) = fun x : ℝ => -(width a b p q t * x) * psi a b p q t x := funext fun x => (hasDerivAt_psi_x a b p q t x).deriv
  have h2 : HasDerivAt (fun x : ℝ => -(width a b p q t * x)) (-width a b p q t) x := by
    simpa using (((hasDerivAt_id x).ofReal_comp).const_mul (width a b p q t)).fun_neg
  rw [h1]
  exact ((h2.mul (hasDerivAt_psi_x a b p q t x)).congr_deriv (by ring)).deriv

/-- **The wave function solves the Schrödinger equation of the oscillator with the frequency `ω e^{−t}`.** -/
theorem psi_schrodinger (t x : ℝ) : ∃ ψ' : ℂ, HasDerivAt (fun s => psi a b p q s x) ψ' t ∧
    Complex.I * ψ' = -(1 / 2) * deriv (deriv (psi a b p q t)) x + (freq ω t : ℂ) ^ 2 / 2 * x ^ 2 * psi a b p q t x := by
  have hr := var_pos hω H t
  have hr' : (var a b t : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have dr := hasDerivAt_var hω H t
  have hpos : 0 < 2 * Real.pi * var a b t := by have := Real.pi_pos; positivity
  have d1 : HasDerivAt (fun s => (2 * Real.pi * var a b s) ^ (-(1 / 4) : ℝ)) (-(drift a b p q t / (2 * var a b t)) * (2 * Real.pi * var a b t) ^ (-(1 / 4) : ℝ)) t := by
    refine ((dr.const_mul (2 * Real.pi)).rpow_const (p := -(1 / 4)) (Or.inl hpos.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hpos.ne']
    have := Real.pi_pos.ne'
    field_simp; ring
  have d2 : HasDerivAt (width a b p q) ((-2 * Complex.I * ((p t ^ 2 + q t ^ 2 - freq ω t ^ 2 * var a b t : ℝ) : ℂ)) / (2 * var a b t) -
      (1 - 2 * Complex.I * drift a b p q t) * (2 * ((2 * drift a b p q t : ℝ) : ℂ)) / (2 * var a b t) ^ 2) t := by
    have k1 := ((hasDerivAt_drift hω H t).ofReal_comp.const_mul (2 * Complex.I)).const_sub 1
    have k2 := dr.ofReal_comp.const_mul (2 : ℂ)
    refine (k1.div k2 (by simpa using hr')).congr_deriv ?_
    field_simp
  have d3 := (((hasDerivAt_phase hω H t).ofReal_comp.const_mul Complex.I).neg.sub ((d2.div_const 2).mul_const ((x : ℂ) ^ 2))).cexp
  refine ⟨_, d1.ofReal_comp.mul d3, ?_⟩
  rw [deriv_deriv_psi]
  have u : (var a b t : ℂ) * ((p t : ℂ) ^ 2 + (q t : ℂ) ^ 2) = (drift a b p q t : ℂ) ^ 2 + 1 / 4 := by
    have := congrArg Complex.ofReal (uncertainty hω H t)
    push_cast at this
    exact this
  have hy : (var a b t : ℂ) * (var a b t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hr'
  unfold psi
  simp only [Pi.sub_apply, Pi.neg_apply]
  rw [width]
  push_cast
  generalize Complex.exp _ = e
  generalize (((2 * Real.pi * var a b t) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) = c
  simp only [div_eq_mul_inv, mul_inv, mul_pow, ← inv_pow]
  generalize (var a b t : ℂ)⁻¹ = y at hy ⊢
  generalize (var a b t : ℂ) = r at hy u ⊢
  generalize (drift a b p q t : ℂ) = D at u ⊢
  linear_combination c * e * ((x : ℂ) ^ 2 * (-(y ^ 2 / 2) * u + (((p t : ℂ) ^ 2 + (q t : ℂ) ^ 2) * y / 2 + (freq ω t : ℂ) ^ 2 / 2) * hy) +
    (-y * (2 * D ^ 2 * x ^ 2 * y - 2 * ((p t : ℂ) ^ 2 + (q t : ℂ) ^ 2) * x ^ 2 + 2 * (freq ω t : ℂ) ^ 2 * r * x ^ 2 + 1) / 4) * Complex.I_sq)

/-- At the time `0` it is the lowest state. -/
theorem psi_start (x : ℝ) : psi a b p q 0 x = ground ω x := by
  have h : a 0 ^ 2 = 1 / (2 * ω) := by rw [H.a0, div_pow, Real.sq_sqrt (by positivity), one_pow]
  have hv : var a b 0 = 1 / (2 * ω) := by rw [var, H.b0, h]; ring
  have hd : drift a b p q 0 = 0 := by rw [drift, H.p0, H.b0]; ring
  have hw : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have e1 : width a b p q 0 = ω := by rw [width, hv, hd]; push_cast; field_simp; ring
  have e2 : (2 * Real.pi * var a b 0) ^ (-(1 / 4) : ℝ) = (ω / Real.pi) ^ (1 / 4 : ℝ) := by
    rw [hv, Real.rpow_neg (by have := Real.pi_pos; positivity), ← Real.inv_rpow (by have := Real.pi_pos; positivity)]
    congr 1; field_simp
  rw [psi, ground, e1, e2, phase, intervalIntegral.integral_same]
  push_cast
  congr 2; ring

theorem norm_psi_sq (t x : ℝ) : ‖psi a b p q t x‖ ^ 2 = (2 * Real.pi * var a b t) ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / (2 * var a b t)) * x ^ 2) := by
  have hr := var_pos hω H t
  have hpos : 0 < 2 * Real.pi * var a b t := by have := Real.pi_pos; positivity
  have e : (-(Complex.I * phase a b t) - width a b p q t / 2 * (x : ℂ) ^ 2).re = -(1 / (4 * var a b t)) * x ^ 2 := by
    have : width a b p q t / 2 * (x : ℂ) ^ 2 = ((x ^ 2 / (4 * var a b t) : ℝ) : ℂ) - Complex.I * ((x ^ 2 * drift a b p q t / (2 * var a b t) : ℝ) : ℂ) := by
      rw [width]; push_cast; ring
    rw [this]; simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [psi, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp, e, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.exp_nat_mul]
  congr 2
  · norm_num
  · push_cast; field_simp; ring

/-- `∫ |ψ|² = 1`. -/
theorem psi_norm (t : ℝ) : ∫ x, ‖psi a b p q t x‖ ^ 2 = 1 := by
  have hr := var_pos hω H t
  have hpos : 0 < 2 * Real.pi * var a b t := by have := Real.pi_pos; positivity
  simp only [norm_psi_sq hω H]
  rw [integral_const_mul, integral_gaussian, Real.sqrt_eq_rpow, show Real.pi / (1 / (2 * var a b t)) = 2 * Real.pi * var a b t by field_simp, ← Real.rpow_add hpos]
  norm_num

/-- **Bogoliubov's transformation on the state**: with `A f = √(W/2) (x f + f'/W)`, `A† f = √(W/2) (x f − f'/W)` the operators of the oscillator of the time `t`, `ᾱ A ψ = β̄ A† ψ`. -/
theorem psi_ladder (t x : ℝ) :
    conj (al ω a b p q t) * ((√(freq ω t / 2) : ℝ) * (x * psi a b p q t x + deriv (psi a b p q t) x / freq ω t)) =
      conj (be ω a b p q t) * ((√(freq ω t / 2) : ℝ) * (x * psi a b p q t x - deriv (psi a b p q t) x / freq ω t)) := by
  have hr : (var a b t : ℂ) ≠ 0 := by exact_mod_cast (var_pos hω H t).ne'
  have hW : (freq ω t : ℂ) ≠ 0 := by exact_mod_cast (freq_pos hω t).ne'
  have w : (a t : ℂ) * q t - b t * p t = -1 / 2 := by exact_mod_cast wronskian hω H t
  -- `ū width = −i ū'`
  have k : ((a t : ℂ) - b t * Complex.I) * width a b p q t = -Complex.I * ((p t : ℂ) - q t * Complex.I) := by
    rw [width, mul_div_assoc', div_eq_iff (by simpa using hr), drift, var]
    push_cast
    linear_combination (-2 * Complex.I ^ 2 * ((a t : ℂ) - b t * Complex.I)) * w + (((a t : ℂ) - b t * Complex.I) - 2 * Complex.I * ((a t : ℂ) - b t * Complex.I) * b t * q t +
      2 * Complex.I * (b t : ℂ) ^ 2 * ((p t : ℂ) - q t * Complex.I)) * Complex.I_sq
  rw [(hasDerivAt_psi_x a b p q t x).deriv, al, be]
  simp only [map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I]
  set s := ((√(freq ω t / 2) : ℝ) : ℂ)
  push_cast
  linear_combination (-2 * s ^ 2 * x * psi a b p q t x * (freq ω t : ℂ)⁻¹) * k

/-- **The probability that a mode is still in the lowest state is `1/|α|`.** -/
theorem psi_survival (t : ℝ) : ‖∫ x, (ground (freq ω t) x : ℂ) * psi a b p q t x‖ ^ 2 = 1 / ‖al ω a b p q t‖ := by
  have hr := var_pos hω H t
  have hW := freq_pos hω t
  have hpi := Real.pi_pos
  have hpos : 0 < 2 * Real.pi * var a b t := by positivity
  set β : ℂ := (freq ω t + width a b p q t) / 2 with hβ
  have hwre : width a b p q t = ((1 / (2 * var a b t) : ℝ) : ℂ) - Complex.I * ((drift a b p q t / var a b t : ℝ) : ℂ) := by
    have : (var a b t : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [width]; push_cast; field_simp
  have hre : β.re = (freq ω t + 1 / (2 * var a b t)) / 2 := by
    rw [hβ, hwre, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]; simp
  have him : β.im = -(drift a b p q t / var a b t) / 2 := by
    rw [hβ, hwre, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]; simp
  have hβ0 : 0 < β.re := by rw [hre]; positivity
  have e1 : ∀ x : ℝ, (ground (freq ω t) x : ℂ) * psi a b p q t x =
      (((freq ω t / Real.pi) ^ (1 / 4 : ℝ) * (2 * Real.pi * var a b t) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * Complex.exp (-(Complex.I * phase a b t)) * Complex.exp (-β * x ^ 2) := fun x => by
    rw [ground, psi]
    push_cast
    rw [show -(Complex.I * phase a b t) - width a b p q t / 2 * (x : ℂ) ^ 2 = -(Complex.I * phase a b t) + -(width a b p q t / 2 * (x : ℂ) ^ 2) by ring, Complex.exp_add]
    have : Complex.exp (-β * x ^ 2) = Complex.exp (-(freq ω t / 2 * (x : ℂ) ^ 2)) * Complex.exp (-(width a b p q t / 2 * (x : ℂ) ^ 2)) := by
      rw [← Complex.exp_add]; congr 1; rw [hβ]; ring
    rw [this]; ring
  have nph : ‖Complex.exp (-(Complex.I * phase a b t))‖ = 1 := by rw [Complex.norm_exp]; simp
  have nb : ‖β‖ ^ 2 = freq ω t / (2 * var a b t) * ‖al ω a b p q t‖ ^ 2 := by
    have h1 := bogoliubov hω H t
    have h2 := occ_eq hω H t
    have h3 := uncertainty hω H t
    have h4 : ‖al ω a b p q t‖ ^ 2 = en ω a b p q t / freq ω t + 1 / 2 := by linarith
    rw [h4, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, en, show a t ^ 2 + b t ^ 2 = var a b t from rfl]
    field_simp
    linear_combination (-4) * h3
  have hA : 0 < ‖al ω a b p q t‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have h1 := bogoliubov hω H t
    rw [← h] at h1
    have := occ_nonneg ω a b p q t
    norm_num at h1; linarith
  simp only [e1]
  rw [integral_const_mul, integral_gaussian_complex hβ0, norm_mul, norm_mul, nph, mul_one, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : ‖((Real.pi : ℂ) / β) ^ (1 / 2 : ℂ)‖ ^ 2 = Real.pi / ‖β‖ := by
    have hne : (Real.pi : ℂ) / β ≠ 0 := div_ne_zero (by exact_mod_cast hpi.ne') fun h => by rw [h] at hβ0; simp at hβ0
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), norm_div, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]
    norm_num
  rw [hn]
  -- both sides are positive with equal squares
  have hbn : 0 < ‖β‖ := norm_pos_iff.2 fun h => by rw [h] at hβ0; simp at hβ0
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have q1 : ((freq ω t / Real.pi) ^ (1 / 4 : ℝ)) ^ 4 = freq ω t / Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have q2 : ((2 * Real.pi * var a b t) ^ (-(1 / 4) : ℝ)) ^ 4 = (2 * Real.pi * var a b t)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg_one]; norm_num
  calc _ = ((freq ω t / Real.pi) ^ (1 / 4 : ℝ)) ^ 4 * ((2 * Real.pi * var a b t) ^ (-(1 / 4) : ℝ)) ^ 4 * Real.pi ^ 2 / ‖β‖ ^ 2 := by ring
    _ = _ := by rw [q1, q2, nb]; field_simp

/-- The second moment of the Gaussian. -/
theorem psi_second (t : ℝ) : Integrable (fun x : ℝ => x ^ 2 * ‖psi a b p q t x‖ ^ 2) ∧ ∫ x, x ^ 2 * ‖psi a b p q t x‖ ^ 2 = var a b t := by
  have hr := var_pos hω H t
  have hb : 0 < 1 / (2 * var a b t) := by positivity
  set B := 1 / (2 * var a b t) with hB
  -- `(x e^{−Bx²})' = (1 − 2Bx²) e^{−Bx²}`
  have i0 := integrable_exp_neg_mul_sq hb
  have i2 : Integrable fun x : ℝ => x ^ 2 * Real.exp (-B * x ^ 2) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (show (-1 : ℝ) < 2 by norm_num)
  have i1 : Integrable fun x : ℝ => x * Real.exp (-B * x ^ 2) := integrable_mul_exp_neg_mul_sq hb
  have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * Real.exp (-B * x ^ 2)) (Real.exp (-B * x ^ 2) - 2 * B * (x ^ 2 * Real.exp (-B * x ^ 2))) x := fun x => by
    refine ((hasDerivAt_id x).mul (((hasDerivAt_id x).pow 2).const_mul (-B)).exp).congr_deriv ?_
    simp; ring
  have z := integral_eq_zero_of_hasDerivAt_of_integrable d (i0.sub (i2.const_mul (2 * B))) i1
  rw [integral_sub i0 (i2.const_mul _), integral_const_mul] at z
  have e : ∀ x : ℝ, x ^ 2 * ‖psi a b p q t x‖ ^ 2 = (2 * Real.pi * var a b t) ^ (-(1 / 2) : ℝ) * (x ^ 2 * Real.exp (-B * x ^ 2)) := fun x => by
    rw [norm_psi_sq hω H]; ring
  have n := psi_norm hω H t
  simp only [norm_psi_sq hω H] at n
  rw [integral_const_mul] at n
  simp only [e]
  refine ⟨i2.const_mul _, ?_⟩
  rw [integral_const_mul]
  have z' : ∫ x : ℝ, x ^ 2 * Real.exp (-B * x ^ 2) = var a b t * ∫ x : ℝ, Real.exp (-B * x ^ 2) := by
    have h : ∫ x : ℝ, x ^ 2 * Real.exp (-B * x ^ 2) = var a b t * (2 * B * ∫ x : ℝ, x ^ 2 * Real.exp (-B * x ^ 2)) := by rw [hB]; field_simp
    rw [h, ← sub_eq_zero.1 z]
  rw [z']; linear_combination var a b t * n

/-- **The energy of the mode is the mean energy of its wave function.** -/
theorem psi_energy (t : ℝ) : ∫ x, (‖deriv (psi a b p q t) x‖ ^ 2 / 2 + freq ω t ^ 2 * x ^ 2 * ‖psi a b p q t x‖ ^ 2 / 2) = en ω a b p q t := by
  have hr := var_pos hω H t
  obtain ⟨-, h2⟩ := psi_second hω H t
  have nw : ‖width a b p q t‖ ^ 2 * var a b t = p t ^ 2 + q t ^ 2 := by
    have hwre : width a b p q t = ((1 / (2 * var a b t) : ℝ) : ℂ) - Complex.I * ((drift a b p q t / var a b t : ℝ) : ℂ) := by
      have : (var a b t : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [width]; push_cast; field_simp
    have h3 := uncertainty hω H t
    have e : ‖width a b p q t‖ ^ 2 = (1 / (2 * var a b t)) ^ 2 + (drift a b p q t / var a b t) ^ 2 := by
      rw [hwre, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [e]; field_simp; linear_combination (-4) * h3
  have e : ∀ x : ℝ, ‖deriv (psi a b p q t) x‖ ^ 2 / 2 + freq ω t ^ 2 * x ^ 2 * ‖psi a b p q t x‖ ^ 2 / 2 =
      (‖width a b p q t‖ ^ 2 + freq ω t ^ 2) / 2 * (x ^ 2 * ‖psi a b p q t x‖ ^ 2) := fun x => by
    rw [(hasDerivAt_psi_x a b p q t x).deriv, norm_mul, norm_neg, norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp only [e]
  rw [integral_const_mul, h2, en, show a t ^ 2 + b t ^ 2 = var a b t from rfl, ← nw]; ring

end wave

/-- **For a finite set of modes the probability that nothing has flipped is the product of `1/|α_k|`**: the overlap of the product of the lowest states of the time `t` with the product of the evolved
states. -/
theorem survival_prod {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ k, 0 < ω k) {a b p q : ι → ℝ → ℝ} (H : ∀ k, Mode (ω k) (a k) (b k) (p k) (q k)) (t : ℝ) :
    ‖∫ x : ι → ℝ, (∏ k, (ground (freq (ω k) t) (x k) : ℂ)) * ∏ k, psi (a k) (b k) (p k) (q k) t (x k)‖ ^ 2 = ∏ k, 1 / ‖al (ω k) (a k) (b k) (p k) (q k) t‖ := by
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun k x => (ground (freq (ω k) t) x : ℂ) * psi (a k) (b k) (p k) (q k) t x), norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun k _ => psi_survival (hω k) (H k) t

/-! ## 2. The pair -/

/-- **The number of quanta in one mode of a pair has the law `geo |β|²`, and the two modes have the same number.** `c n m` is the amplitude of `n` quanta in `k` and `m` in `−k`. -/
theorem pair_law {α β : ℂ} (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) {c : ℕ → ℕ → ℂ} (hc : HasSum (fun x : ℕ × ℕ => ‖c x.1 x.2‖ ^ 2) 1)
    (h1 : ∀ n m : ℕ, α * (√((n : ℝ) + 1) * c (n + 1) m) = β * (√(m : ℝ) * c n (m - 1))) (h2 : ∀ n m : ℕ, α * (√((m : ℝ) + 1) * c n (m + 1)) = β * (√(n : ℝ) * c (n - 1) m)) (n m : ℕ) :
    ‖c n m‖ ^ 2 = if n = m then geo (‖β‖ ^ 2) n else 0 := by
  have hα : α ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h; nlinarith [sq_nonneg ‖β‖]
  have hs : ∀ n : ℕ, ((√((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := fun n => by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have off : ∀ n m, n ≠ m → c n m = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.symm
      have := h2 0 m
      simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hα)).resolve_left (hs m)
    | succ n ih =>
      intro m hm
      have := h1 n m
      have h0 : ((√(m : ℝ) : ℝ) : ℂ) * c n (m - 1) = 0 := by
        rcases m with _ | m
        · simp
        · rw [Nat.add_sub_cancel, ih m (by omega), mul_zero]
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hα)).resolve_left (hs n)
  have dia : ∀ n, ‖c n n‖ ^ 2 = (‖β‖ ^ 2 / (1 + ‖β‖ ^ 2)) ^ n * ‖c 0 0‖ ^ 2 := by
    have hA : ‖α‖ ^ 2 = 1 + ‖β‖ ^ 2 := by linarith
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h1 n (n + 1)
      push_cast at this
      rw [mul_left_comm, mul_left_comm β] at this
      have := congrArg (fun z => ‖z‖ ^ 2) (mul_left_cancel₀ (hs n) this)
      simp only [norm_mul, mul_pow] at this
      rw [hA, ih] at this
      refine mul_left_cancel₀ (show 1 + ‖β‖ ^ 2 ≠ 0 by positivity) (this.trans ?_)
      rw [pow_succ (‖β‖ ^ 2 / (1 + ‖β‖ ^ 2)) n]
      generalize (‖β‖ ^ 2 / (1 + ‖β‖ ^ 2)) ^ n = r
      field_simp
  have hsum : HasSum (fun n => ‖c n n‖ ^ 2) 1 := by
    have hinj : Function.Injective fun n : ℕ => (n, n) := fun x y h => (Prod.ext_iff.1 h).1
    refine (hinj.hasSum_iff (f := fun x : ℕ × ℕ => ‖c x.1 x.2‖ ^ 2) fun x hx => ?_).2 hc
    rw [off x.1 x.2 fun h => hx ⟨x.1, Prod.ext rfl h⟩]; simp
  have hB : 0 ≤ ‖β‖ ^ 2 := sq_nonneg _
  have c00 : ‖c 0 0‖ ^ 2 = 1 / (1 + ‖β‖ ^ 2) := by
    have k := (geo_sum hB).mul_left ((1 + ‖β‖ ^ 2) * ‖c 0 0‖ ^ 2)
    have := k.unique (hsum.congr_fun fun n => by rw [dia n, geo]; generalize (‖β‖ ^ 2 / (1 + ‖β‖ ^ 2)) ^ n = r; field_simp)
    rw [mul_one] at this
    rw [eq_div_iff (by positivity)]; linarith
  split_ifs with hnm
  · rw [← hnm, dia, c00, geo]; ring
  · rw [off n m hnm]; simp

/-- Nothing in the pair: the probability is that of two real modes. -/
theorem geo_zero {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q) (t : ℝ) : geo (occ ω a b p q t) 0 = (1 / ‖al ω a b p q t‖) ^ 2 := by
  have := bogoliubov hω H t
  rw [geo, pow_zero, div_pow, one_pow]
  congr 1; linarith

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.psi_schrodinger
#print axioms RH.GravityLaw.RootIILimit.Heat.psi_start
#print axioms RH.GravityLaw.RootIILimit.Heat.psi_norm
#print axioms RH.GravityLaw.RootIILimit.Heat.psi_energy
#print axioms RH.GravityLaw.RootIILimit.Heat.psi_ladder
#print axioms RH.GravityLaw.RootIILimit.Heat.psi_survival
#print axioms RH.GravityLaw.RootIILimit.Heat.survival_prod
#print axioms RH.GravityLaw.RootIILimit.Heat.pair_law
