import Vendor.Whole.Dec25.RootIILimit.SpeedFree
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The flip of a mode is Bogoliubov's occupation number, and its heat is temperature times entropy

The mode of `SpeedFree.lean`: `u = a + ib`, `u'' = −W(t)² u`, `W(t) = ω e^{−t}`, in its lowest state at the time `0`. **Statements about ordinary differential equations** and about explicit
functions of their solutions; `HeatWave.lean` has the wave function, `HeatLattice.lean` the lattice.

* `al`, `be`: Bogoliubov's coefficients of the mode at the time `t`. **`bogoliubov`**: `|α|² − |β|² = 1`. `occ = |β|²`: the number of quanta. **`heat_eq_occ`**: the heat (the energy above
  the lowest one) is `W · occ`.
* **`occ_le`**: `occ ≤ e^t/(2W²)` for all `t ≥ 0`, with no condition on the frequency. **`heat_lower`**: once `1 + 3t e^{2t} ≤ ω(e^t − 1)`, the heat is at least `3(1 − e^{−t})²/(256 W)`. The
  proof is one exact equation, `Z' = (−1 + 2iW) Z + E` for `Z = (kinetic − potential) + iW Re(ū u')`, and one integration by parts written as a derivative.
* `entr B = (1 + B) log(1 + B) − B log B`. `geo_sum`, `geo_mean`, **`geo_entropy`**: it is the entropy of the law `(B/(1+B))^n/(1+B)` of the numbers of quanta with mean `B`.
  `entr_le`: `entr B ≤ 6 B^{3/4}`.
* `temp W B = W / log((1 + B)/B)`: the temperature by detailed balance (`detailed_balance`).
* **`mode_first_law`**: at every time, also where `B = 0`, `dQ/dt = T dS/dt + B dW/dt`, this is the first law `−2(⟨V⟩ − ⟨V⟩_lowest)` of `FlipLaw.lean` for the mode, and
  `T dS/dt` is the kinetic energy less the potential energy.

**Triviality.** `T` is defined as the conjugate of `entr`, so `dQ = T dS + B dW` with `Q = W B` would hold for any differentiable `B > 0`. What is about the mode: that `occ` is `|β|²`, that the
heat is `W · occ`, the value `T dS/dt = K − V`, and the two bounds. `entr` is the entropy of the number of quanta in one of two paired modes (`k` and `−k`), not of the pure state of one real oscillator.

Used by name: `Free.Mode`, `freq`, `en`, `en_zero`, `wronskian`, `hasDerivAt_en`, `hasDerivAt_freq`, `mode_above` (`SpeedFree.lean`). New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Set Filter Topology RH.GravityLaw.RootIILimit.Free

/-! ## 1. Bogoliubov's coefficients -/

/-- `α`: the part of the mode that is still in the lowest state of the time `t`. -/
def al (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : ℂ :=
  (√(freq ω t / 2) : ℝ) * (((a t : ℂ) + b t * Complex.I) + Complex.I * ((p t : ℂ) + q t * Complex.I) * ((freq ω t)⁻¹ : ℝ))

/-- `β`: the part that has flipped. -/
def be (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : ℂ :=
  (√(freq ω t / 2) : ℝ) * (((a t : ℂ) + b t * Complex.I) - Complex.I * ((p t : ℂ) + q t * Complex.I) * ((freq ω t)⁻¹ : ℝ))

/-- The number of quanta of the mode, `|β|²`. -/
def occ (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : ℝ := ‖be ω a b p q t‖ ^ 2

/-- The heat of the mode: its energy above the lowest one. -/
def heat (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : ℝ := en ω a b p q t - freq ω t / 2

theorem freq_pos {ω : ℝ} (hω : 0 < ω) (t : ℝ) : 0 < freq ω t := mul_pos hω (Real.exp_pos _)

theorem norm_sq_al {ω : ℝ} (hω : 0 < ω) (a b p q : ℝ → ℝ) (t : ℝ) :
    ‖al ω a b p q t‖ ^ 2 = freq ω t / 2 * ((a t - q t / freq ω t) ^ 2 + (b t + p t / freq ω t) ^ 2) := by
  have hW := freq_pos hω t
  rw [al, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [-mul_eq_mul_left_iff]
  ring

theorem occ_def {ω : ℝ} (hω : 0 < ω) (a b p q : ℝ → ℝ) (t : ℝ) :
    occ ω a b p q t = freq ω t / 2 * ((a t + q t / freq ω t) ^ 2 + (b t - p t / freq ω t) ^ 2) := by
  have hW := freq_pos hω t
  rw [occ, be, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [-mul_eq_mul_left_iff]
  ring

theorem occ_nonneg (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : 0 ≤ occ ω a b p q t := sq_nonneg _

section mode

variable {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q)
include hω H

/-- **Bogoliubov's normalisation**: `|α|² − |β|² = 1` at every time. -/
theorem bogoliubov (t : ℝ) : ‖al ω a b p q t‖ ^ 2 - occ ω a b p q t = 1 := by
  have hW := (freq_pos hω t).ne'
  have w := wronskian hω H t
  rw [norm_sq_al hω, occ_def hω]
  field_simp
  linear_combination (-4) * freq ω t * w

/-- **The heat of the mode is its frequency times its number of quanta.** -/
theorem heat_eq_occ (t : ℝ) : heat ω a b p q t = freq ω t * occ ω a b p q t := by
  have hW := (freq_pos hω t).ne'
  have w := wronskian hω H t
  rw [occ_def hω, heat, en]
  field_simp
  linear_combination (-2) * freq ω t * w

theorem occ_eq (t : ℝ) : occ ω a b p q t = en ω a b p q t / freq ω t - 1 / 2 := by
  have hW := (freq_pos hω t).ne'
  have := heat_eq_occ hω H t
  rw [heat] at this
  field_simp
  linarith

/-- Nothing has flipped at the start. -/
theorem occ_zero : occ ω a b p q 0 = 0 := by
  rw [occ_eq hω H, en_zero hω H]
  simp [freq]
  field_simp
  norm_num

theorem en_le {t : ℝ} (ht : 0 ≤ t) : en ω a b p q t ≤ ω / 2 := by
  have h1 : Antitone (en ω a b p q) := antitone_of_hasDerivAt_nonpos (fun s => hasDerivAt_en hω H s) fun s => by
    have : 0 ≤ freq ω s ^ 2 * (a s ^ 2 + b s ^ 2) := by positivity
    simp only [Pi.zero_apply]
    linarith
  have h2 := h1 ht
  rwa [en_zero hω H] at h2

/-- **The number of flipped quanta of a mode is at most `e^t/(2W²)`**, for every frequency and every `t ≥ 0`. -/
theorem occ_le {t : ℝ} (ht : 0 ≤ t) : occ ω a b p q t ≤ Real.exp t / (2 * freq ω t ^ 2) := by
  have hW := freq_pos hω t
  have he : 1 ≤ Real.exp t := Real.one_le_exp ht
  rcases le_total 1 (freq ω t) with h | h
  · have h1 := (mode_above hω H ht h).2
    have h2 : freq ω t * occ ω a b p q t ≤ 1 / (3 * freq ω t) := by rw [← heat_eq_occ hω H]; exact h1
    rw [le_div_iff₀ (by positivity)] at h2 ⊢
    nlinarith
  · have h1 := en_le hω H ht
    have h2 : ω = freq ω t * Real.exp t := by rw [freq, mul_assoc, ← Real.exp_add]; simp
    rw [occ_eq hω H]
    have h3 : en ω a b p q t / freq ω t ≤ Real.exp t / 2 := by
      rw [div_le_iff₀ hW]; linarith
    have h4 : Real.exp t / 2 ≤ Real.exp t / (2 * freq ω t ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : freq ω t ^ 2 ≤ 1 := pow_le_one₀ hW.le h
      linarith
    linarith

/-! ## 2. The heat from below -/

/-- **The heat of a fast mode is at least a multiple of `1/W`**, once the time is not too short for it. -/
theorem heat_lower {t : ℝ} (ht : 0 ≤ t) (h1 : 1 ≤ freq ω t) (h2 : 1 + 3 * t * Real.exp (2 * t) ≤ ω * (Real.exp t - 1)) :
    3 * (1 - Real.exp (-t)) ^ 2 / (256 * freq ω t) ≤ heat ω a b p q t := by
  -- the exact equation
  set Z : ℝ → ℂ := fun s => (((p s ^ 2 + q s ^ 2 - freq ω s ^ 2 * (a s ^ 2 + b s ^ 2)) / 2 : ℝ) : ℂ) + Complex.I * ((freq ω s * (a s * p s + b s * q s) : ℝ) : ℂ) with hZ
  have dZ : ∀ s, HasDerivAt Z ((-1 + 2 * Complex.I * (freq ω s : ℝ)) * Z s + (en ω a b p q s : ℝ)) s := fun s => by
    have k1 := ((((H.dp s).pow 2).add ((H.dq s).pow 2)).sub (((hasDerivAt_freq ω s).pow 2).mul (((H.da s).pow 2).add ((H.db s).pow 2)))).div_const 2
    have k2 := (hasDerivAt_freq ω s).mul (((H.da s).mul (H.dp s)).add ((H.db s).mul (H.dq s)))
    refine (k1.ofReal_comp.add (k2.ofReal_comp.const_mul Complex.I)).congr_deriv ?_
    apply Complex.ext <;> simp [hZ, en, pow_two] <;> ring
  set F : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) - Complex.I * ((2 * ω * (1 - Real.exp (-s)) : ℝ) : ℂ)) * (Z s - Complex.I / 4 - ((Real.exp s / (8 * ω) : ℝ) : ℂ)) with hF
  have hexp : ∀ s, freq ω s * Real.exp s = ω := fun s => by rw [freq, mul_assoc, ← Real.exp_add]; simp
  have dF : ∀ s : ℝ, HasDerivAt F (Complex.exp ((s : ℂ) - Complex.I * ((2 * ω * (1 - Real.exp (-s)) : ℝ) : ℂ)) * ((heat ω a b p q s - Real.exp s / (4 * ω) : ℝ) : ℂ)) s := fun s => by
    have k1 : HasDerivAt (fun s : ℝ => 2 * ω * (1 - Real.exp (-s))) (2 * freq ω s) s :=
      ((((hasDerivAt_id s).neg.exp).const_sub 1).const_mul (2 * ω)).congr_deriv (by simp [freq]; ring)
    have k2 : HasDerivAt (fun s : ℝ => (s : ℂ) - Complex.I * ((2 * ω * (1 - Real.exp (-s)) : ℝ) : ℂ)) (1 - Complex.I * ((2 * freq ω s : ℝ) : ℂ)) s :=
      ((hasDerivAt_id s).ofReal_comp).sub (k1.ofReal_comp.const_mul Complex.I)
    have k3 := ((Real.hasDerivAt_exp s).div_const (8 * ω)).ofReal_comp
    refine (k2.cexp.mul (((dZ s).sub_const (Complex.I / 4)).sub k3)).congr_deriv ?_
    have e1 : ((freq ω s : ℝ) : ℂ) * ((Real.exp s : ℝ) : ℂ) = (ω : ℂ) := by rw [← Complex.ofReal_mul, hexp]
    have hw : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    have e2 : ((freq ω s : ℝ) : ℂ) * (((Real.exp s : ℝ) : ℂ) / ω) = 1 := by rw [← mul_div_assoc, e1, div_self hw]
    set X := Complex.exp ((s : ℂ) - Complex.I * ((2 * ω * (1 - Real.exp (-s)) : ℝ) : ℂ))
    rw [heat]
    simp only [Pi.sub_apply]
    generalize en ω a b p q s = E
    generalize Z s = z
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat] at e2 ⊢
    have e3 : ((Real.exp s : ℝ) : ℂ) / (8 * ω) = 1 / 8 * (((Real.exp s : ℝ) : ℂ) / ω) := by field_simp
    have e4 : ((Real.exp s : ℝ) : ℂ) / (4 * ω) = 1 / 4 * (((Real.exp s : ℝ) : ℂ) / ω) := by field_simp
    rw [e3, e4]
    generalize ((Real.exp s : ℝ) : ℂ) / ω = y at e2 ⊢
    linear_combination X * (Complex.I / 4) * e2 + X * (freq ω s : ℂ) / 2 * Complex.I_sq
  have nX : ∀ s : ℝ, ‖Complex.exp ((s : ℂ) - Complex.I * ((2 * ω * (1 - Real.exp (-s)) : ℝ) : ℂ))‖ = Real.exp s := fun s => by
    rw [Complex.norm_exp]; congr 1
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have mono : ∀ s ∈ Icc 0 t, 1 ≤ freq ω s := fun s hs => h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hs.2])) hω.le)
  have bF : ∀ s : ℝ, s ∈ Icc 0 t → ‖Complex.exp ((s : ℂ) - Complex.I * ((2 * ω * (1 - Real.exp (-s)) : ℝ) : ℂ)) * ((heat ω a b p q s - Real.exp s / (4 * ω) : ℝ) : ℂ)‖ ≤
      Real.exp (2 * t) / (3 * ω) := fun s hs => by
    rw [norm_mul, nX, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨m1, m2⟩ := mode_above hω H hs.1 (mono s hs)
    have hW := freq_pos hω s
    have e : 1 / (3 * freq ω s) = Real.exp s / (3 * ω) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination (-3) * hexp s
    rw [e] at m2
    have m3 : Real.exp s / (4 * ω) ≤ Real.exp s / (3 * ω) := by gcongr; norm_num
    have m4 : 0 ≤ Real.exp s / (4 * ω) := by positivity
    have m5 : |heat ω a b p q s - Real.exp s / (4 * ω)| ≤ Real.exp s / (3 * ω) := by
      rw [abs_le, heat]; constructor <;> linarith
    calc Real.exp s * |heat ω a b p q s - Real.exp s / (4 * ω)| ≤ Real.exp s * (Real.exp s / (3 * ω)) := by gcongr
      _ = Real.exp (2 * s) / (3 * ω) := by rw [two_mul, Real.exp_add]; ring
      _ ≤ _ := by gcongr; exact hs.2
  have mv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (dF s).hasDerivWithinAt) bF (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  have Z0 : Z 0 = 0 := by
    have h : a 0 ^ 2 = 1 / (2 * ω) := by rw [H.a0, div_pow, Real.sq_sqrt (by positivity), one_pow]
    simp only [hZ]
    rw [H.p0, H.q0, H.b0, show freq ω 0 = ω by simp [freq]]
    push_cast; ring
  have nF0 : ‖F 0‖ ≤ 1 / 4 + 1 / (8 * ω) := by
    simp only [hF]
    rw [norm_mul, nX, Z0, Real.exp_zero, one_mul, zero_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    norm_num
  have nFt : Real.exp t * (1 / 4 - ‖Z t‖) ≤ ‖F t‖ := by
    simp only [hF]
    rw [norm_mul, nX]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have k1 : (1 : ℝ) / 4 ≤ ‖Complex.I / 4 + ((Real.exp t / (8 * ω) : ℝ) : ℂ)‖ := by
      have := Complex.abs_im_le_norm (Complex.I / 4 + ((Real.exp t / (8 * ω) : ℝ) : ℂ))
      have e : (Complex.I / 4 + ((Real.exp t / (8 * ω) : ℝ) : ℂ)).im = 1 / 4 := by
        rw [Complex.add_im, Complex.ofReal_im, add_zero, show Complex.I / 4 = ((1 / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul]; simp
      rw [e, abs_of_pos (by norm_num)] at this
      exact this
    have k2 := norm_sub_norm_le (Complex.I / 4 + ((Real.exp t / (8 * ω) : ℝ) : ℂ)) (Z t)
    rw [norm_sub_rev, ← sub_sub] at k2
    linarith
  have key : (1 - Real.exp (-t)) / 8 ≤ ‖Z t‖ := by
    have k1 := norm_sub_norm_le (F t) (F 0)
    rw [sub_zero, Real.norm_of_nonneg ht] at mv
    have k2 : Real.exp t * (1 / 4 - ‖Z t‖) ≤ 1 / 4 + (1 / 8 + t * Real.exp (2 * t) / 3) / ω := by
      have e : (1 / 8 + t * Real.exp (2 * t) / 3) / ω = 1 / (8 * ω) + Real.exp (2 * t) / (3 * ω) * t := by field_simp
      rw [e]; linarith
    have k3 : (1 / 8 + t * Real.exp (2 * t) / 3) / ω ≤ (Real.exp t - 1) / 8 := by
      rw [div_le_iff₀ hω]
      have : 0 ≤ t * Real.exp (2 * t) := by positivity
      nlinarith
    have k4 : Real.exp t * ((1 - Real.exp (-t)) / 8) = (Real.exp t - 1) / 8 := by
      rw [Real.exp_neg]; field_simp
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos t)
    rw [k4]; nlinarith
  -- `|Z|² = Q W + Q²`
  have nZ : ‖Z t‖ ^ 2 = heat ω a b p q t * freq ω t + heat ω a b p q t ^ 2 := by
    have w := wronskian hω H t
    have ns : ∀ x y : ℝ, ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have : (1 : ℝ) / 4 = (a t * q t - b t * p t) ^ 2 := by rw [w]; norm_num
    rw [hZ, ns, heat, en]
    linear_combination (freq ω t ^ 2) * this
  obtain ⟨m1, m2⟩ := mode_above hω H ht h1
  change 0 ≤ heat ω a b p q t at m1
  change heat ω a b p q t ≤ _ at m2
  have hW := freq_pos hω t
  have m3 : heat ω a b p q t ≤ freq ω t / 3 := m2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have m4 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have m5 : ((1 - Real.exp (-t)) / 8) ^ 2 ≤ ‖Z t‖ ^ 2 := pow_le_pow_left₀ (by positivity) key 2
  rw [nZ] at m5
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left m3 m1]

end mode

/-! ## 3. The entropy of the numbers of quanta -/

/-- The entropy of a number of quanta with mean `B`. -/
def entr (B : ℝ) : ℝ := (1 + B) * Real.log (1 + B) - B * Real.log B

/-- The law of the number of quanta with mean `B`: `n` of them with probability `(B/(1+B))^n/(1+B)`. -/
def geo (B : ℝ) (n : ℕ) : ℝ := (B / (1 + B)) ^ n / (1 + B)

theorem ratio_mem {B : ℝ} (hB : 0 ≤ B) : 0 ≤ B / (1 + B) ∧ B / (1 + B) < 1 :=
  ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

theorem geo_sum {B : ℝ} (hB : 0 ≤ B) : HasSum (geo B) 1 := by
  obtain ⟨h0, h1⟩ := ratio_mem hB
  have h := (hasSum_geometric_of_lt_one h0 h1).div_const (1 + B)
  have e : (1 - B / (1 + B))⁻¹ / (1 + B) = 1 := by
    have h1 : 1 + B ≠ 0 := by positivity
    rw [show 1 - B / (1 + B) = 1 / (1 + B) by field_simp; ring]; field_simp
  rw [e] at h
  exact h

/-- The mean number of quanta is `B`. -/
theorem geo_mean {B : ℝ} (hB : 0 ≤ B) : HasSum (fun n : ℕ => n * geo B n) B := by
  obtain ⟨h0, h1⟩ := ratio_mem hB
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := B / (1 + B)) (by rwa [Real.norm_of_nonneg h0])).div_const (1 + B)
  have e : B / (1 + B) / (1 - B / (1 + B)) ^ 2 / (1 + B) = B := by
    have h1 : 1 + B ≠ 0 := by positivity
    rw [show 1 - B / (1 + B) = 1 / (1 + B) by field_simp; ring]; field_simp
  rw [e] at h
  exact h.congr_fun fun n => by rw [geo, mul_div_assoc]

/-- **`entr B` is the entropy of the law of the number of quanta.** -/
theorem geo_entropy {B : ℝ} (hB : 0 ≤ B) : HasSum (fun n => Real.negMulLog (geo B n)) (entr B) := by
  rcases hB.eq_or_lt with rfl | h
  · have e : (fun n => Real.negMulLog (geo 0 n)) = fun _ => 0 := by
      funext n; rcases n with _ | n <;> simp [geo]
    rw [e, show entr 0 = 0 by simp [entr]]; exact hasSum_zero
  · have h1 : 0 < 1 + B := by positivity
    have k := ((geo_sum hB).mul_left (Real.log (1 + B))).add ((geo_mean hB).mul_left (Real.log (1 + B) - Real.log B))
    have e : Real.log (1 + B) * 1 + (Real.log (1 + B) - Real.log B) * B = entr B := by rw [entr]; ring
    rw [e] at k
    refine k.congr_fun fun n => ?_
    have : Real.log (geo B n) = n * (Real.log B - Real.log (1 + B)) - Real.log (1 + B) := by
      rw [geo, Real.log_div (by positivity) h1.ne', Real.log_pow, Real.log_div h.ne' h1.ne']
    rw [Real.negMulLog, this]; ring

theorem entr_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ entr B :=
  (geo_entropy hB).nonneg fun n => Real.negMulLog_nonneg (by unfold geo; positivity) (by
    obtain ⟨h0, h1⟩ := ratio_mem hB
    unfold geo
    rw [div_le_one (by positivity)]
    linarith [pow_le_one₀ (n := n) h0 h1.le])

theorem hasDerivAt_entr {B : ℝ} (hB : 0 < B) : HasDerivAt entr (Real.log ((1 + B) / B)) B := by
  have h1 : 0 < 1 + B := by positivity
  have k1 := ((hasDerivAt_id B).const_add 1).mul (((hasDerivAt_id B).const_add 1).log h1.ne')
  have k2 := (hasDerivAt_id B).mul ((hasDerivAt_id B).log hB.ne')
  refine (k1.sub k2).congr_deriv ?_
  rw [Real.log_div h1.ne' hB.ne']
  simp only [id]
  field_simp
  ring

/-- `entr B ≤ 6 B^{3/4}`. -/
theorem entr_le {B : ℝ} (hB : 0 ≤ B) : entr B ≤ 6 * B ^ (3 / 4 : ℝ) := by
  rcases hB.eq_or_lt with rfl | h
  · simp [entr]
  have h1 : 0 < 1 + B := by positivity
  -- `log(1+B) ≤ (4/3) B^{3/4}`, `log((1+B)/B) ≤ 4 B^{−1/4}`
  have k1 : Real.log (1 + B) ≤ 4 / 3 * B ^ (3 / 4 : ℝ) := by
    have m1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1 (3 / 4))
    rw [Real.log_rpow h1] at m1
    have m2 := Real.rpow_add_le_add_rpow zero_le_one hB (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
    rw [Real.one_rpow] at m2
    linarith
  have k2 : Real.log ((1 + B) / B) ≤ 4 * B ^ (-(1 / 4) : ℝ) := by
    have h2 : 0 < (1 + B) / B := by positivity
    have m1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2 (1 / 4))
    rw [Real.log_rpow h2] at m1
    have m2 := Real.rpow_add_le_add_rpow zero_le_one (inv_nonneg.2 hB) (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
    rw [Real.one_rpow, show 1 + B⁻¹ = (1 + B) / B by field_simp; ring, Real.inv_rpow hB, ← Real.rpow_neg hB] at m2
    linarith
  have e : entr B = Real.log (1 + B) + B * Real.log ((1 + B) / B) := by
    rw [entr, Real.log_div h1.ne' h.ne']; ring
  have e2 : B * B ^ (-(1 / 4) : ℝ) = B ^ (3 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one B]
    rw [← Real.rpow_add h]; norm_num
  have h3 : 0 ≤ B ^ (3 / 4 : ℝ) := by positivity
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left k2 hB]

theorem entr_mono {B B' : ℝ} (hB : 0 ≤ B) (h : B ≤ B') : entr B ≤ entr B' := by
  have hc : Continuous entr := by
    unfold entr
    have := Real.continuous_mul_log
    exact (this.comp (continuous_const.add continuous_id)).sub this
  have hm : MonotoneOn entr (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn ?_ ?_
    · intro x hx; rw [interior_Ici] at hx; exact (hasDerivAt_entr hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      have hx : 0 < x := hx
      rw [(hasDerivAt_entr hx).deriv]
      exact Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
  exact hm hB (hB.trans h) h

/-! ## 4. The temperature, and heat as temperature times entropy -/

/-- The temperature of a mode of frequency `W` with `B` quanta. (`0` when `B = 0`.) -/
def temp (W B : ℝ) : ℝ := W / Real.log ((1 + B) / B)

theorem temp_zero (W : ℝ) : temp W 0 = 0 := by simp [temp]

theorem log_ratio_pos {B : ℝ} (hB : 0 < B) : 0 < Real.log ((1 + B) / B) := Real.log_pos (by rw [lt_div_iff₀ hB]; linarith)

theorem temp_pos {W B : ℝ} (hW : 0 < W) (hB : 0 < B) : 0 < temp W B := div_pos hW (log_ratio_pos hB)

/-- **Detailed balance**: `|β|²/|α|² = e^{−W/T}`, and `T` is the only number with it. -/
theorem detailed_balance {W B : ℝ} (hW : 0 < W) (hB : 0 < B) {T : ℝ} : T = temp W B ↔ B / (1 + B) = Real.exp (-(W / T)) := by
  have hl := log_ratio_pos hB
  have h1 : 0 < 1 + B := by positivity
  have e : B / (1 + B) = Real.exp (-Real.log ((1 + B) / B)) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  constructor
  · rintro rfl
    rw [e, temp, div_div_cancel₀ hW.ne']
  · intro h
    rw [e, Real.exp_eq_exp, neg_inj] at h
    rw [temp, h, div_div_cancel₀ hW.ne']

section law

variable {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q)
include hω H

/-- The rate of the number of quanta, times the frequency, is the kinetic energy less the potential energy. -/
theorem hasDerivAt_occ (t : ℝ) : HasDerivAt (occ ω a b p q) ((p t ^ 2 + q t ^ 2 - freq ω t ^ 2 * (a t ^ 2 + b t ^ 2)) / 2 / freq ω t) t := by
  have hW := (freq_pos hω t).ne'
  rw [funext (occ_eq hω H)]
  refine (((hasDerivAt_en hω H t).div (hasDerivAt_freq ω t) hW).sub_const _).congr_deriv ?_
  rw [en]; field_simp; ring

theorem be_differentiable (t : ℝ) : DifferentiableAt ℝ (be ω a b p q) t := by
  have hW := freq_pos hω t
  have k0 := (hasDerivAt_freq ω t).differentiableAt
  have k1 : DifferentiableAt ℝ (fun s => ((√(freq ω s / 2) : ℝ) : ℂ)) t :=
    (((k0.div_const 2).sqrt (by positivity)).hasDerivAt.ofReal_comp).differentiableAt
  have k2 : DifferentiableAt ℝ (fun s => (((freq ω s)⁻¹ : ℝ) : ℂ)) t := ((k0.inv hW.ne').hasDerivAt.ofReal_comp).differentiableAt
  have ka := (H.da t).ofReal_comp.differentiableAt
  have kb := (H.db t).ofReal_comp.differentiableAt
  have kp := (H.dp t).ofReal_comp.differentiableAt
  have kq := (H.dq t).ofReal_comp.differentiableAt
  exact k1.mul ((ka.add (kb.mul_const _)).sub (((kp.add (kq.mul_const _)).const_mul _).mul k2))

/-- Where no quantum is there, the entropy has the derivative `0`. -/
theorem entr_deriv_zero {t : ℝ} (h0 : occ ω a b p q t = 0) : HasDerivAt (fun s => entr (occ ω a b p q s)) 0 t := by
  have hb : be ω a b p q t = 0 := by rwa [occ, sq_eq_zero_iff, norm_eq_zero] at h0
  obtain ⟨K, hK⟩ := ((be_differentiable hω H t).isBigO_sub).bound
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun s : ℝ => 6 * |K| ^ (3 / 2 : ℝ) * |s - t| ^ (1 / 2 : ℝ)) (𝓝[≠] t) (𝓝 0) := by
    have : Continuous fun s : ℝ => 6 * |K| ^ (3 / 2 : ℝ) * |s - t| ^ (1 / 2 : ℝ) :=
      continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const fun _ => Or.inr (by norm_num))
    have h := (this.tendsto t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s hs hne
  have hne : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hne)
  rw [hb, sub_zero, Real.norm_eq_abs] at hs
  have hs' : ‖be ω a b p q s‖ ≤ |K| * |s - t| := hs.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hne.le)
  have e0 : entr 0 = 0 := by simp [entr]
  rw [slope_def_field, h0, e0, sub_zero, norm_div, Real.norm_of_nonneg (entr_nonneg (occ_nonneg ..)), Real.norm_eq_abs, div_le_iff₀ hne]
  refine (entr_le (occ_nonneg ..)).trans ?_
  have m1 : occ ω a b p q s ^ (3 / 4 : ℝ) = ‖be ω a b p q s‖ ^ (3 / 2 : ℝ) := by
    rw [occ, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have m2 : ‖be ω a b p q s‖ ^ (3 / 2 : ℝ) ≤ |K| ^ (3 / 2 : ℝ) * |s - t| ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (abs_nonneg _) hne.le]
    exact Real.rpow_le_rpow (norm_nonneg _) hs' (by norm_num)
  have m3 : |s - t| ^ (1 / 2 : ℝ) * |s - t| = |s - t| ^ (3 / 2 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one |s - t|]
    rw [← Real.rpow_add hne]; norm_num
  rw [m1, mul_assoc, mul_assoc, m3]
  exact mul_le_mul_of_nonneg_left m2 (by norm_num)

/-- **The first law of a mode, with its heat term written as temperature times entropy**, at every time. The rate of the heat is `T dS/dt` and the work `B dW/dt` on the quanta that are there;
it is also `−2(⟨V⟩ − ⟨V⟩_lowest)`, `V = W²(a² + b²)/2`, `⟨V⟩_lowest = W/4`; and `T dS/dt` is the kinetic energy less the potential energy. -/
theorem mode_first_law (t : ℝ) : ∃ dS : ℝ, HasDerivAt (fun s => entr (occ ω a b p q s)) dS t ∧
    HasDerivAt (heat ω a b p q) (temp (freq ω t) (occ ω a b p q t) * dS + occ ω a b p q t * -freq ω t) t ∧
    temp (freq ω t) (occ ω a b p q t) * dS + occ ω a b p q t * -freq ω t = -2 * (freq ω t ^ 2 * (a t ^ 2 + b t ^ 2) / 2 - freq ω t / 4) ∧
    temp (freq ω t) (occ ω a b p q t) * dS = (p t ^ 2 + q t ^ 2) / 2 - freq ω t ^ 2 * (a t ^ 2 + b t ^ 2) / 2 := by
  have hW := freq_pos hω t
  have dB := hasDerivAt_occ hω H t
  set G := (p t ^ 2 + q t ^ 2 - freq ω t ^ 2 * (a t ^ 2 + b t ^ 2)) / 2 with hG
  have dQ : HasDerivAt (heat ω a b p q) (G + occ ω a b p q t * -freq ω t) t := by
    rw [funext (heat_eq_occ hω H)]
    refine ((hasDerivAt_freq ω t).mul dB).congr_deriv ?_
    field_simp; ring
  have e1 : G + occ ω a b p q t * -freq ω t = -2 * (freq ω t ^ 2 * (a t ^ 2 + b t ^ 2) / 2 - freq ω t / 4) := by
    have := heat_eq_occ hω H t
    rw [heat, en] at this
    rw [hG]; linear_combination this
  have e2 : G = (p t ^ 2 + q t ^ 2) / 2 - freq ω t ^ 2 * (a t ^ 2 + b t ^ 2) / 2 := by rw [hG]; ring
  rcases (occ_nonneg ω a b p q t).eq_or_lt with h | h
  · -- a minimum of the number of quanta
    have hmin : IsLocalMin (occ ω a b p q) t := Eventually.of_forall fun s => by rw [← h]; exact occ_nonneg ..
    have h0 := hmin.hasDerivAt_eq_zero dB
    have hG0 : G = 0 := by rcases div_eq_zero_iff.1 h0 with h | h; exacts [h, absurd h hW.ne']
    refine ⟨0, entr_deriv_zero hω H h.symm, ?_, ?_, ?_⟩
    · rw [mul_zero]; rwa [hG0] at dQ
    · rw [mul_zero, ← e1, hG0]
    · rw [mul_zero, ← e2, hG0]
  · have hl := (log_ratio_pos h).ne'
    have k : temp (freq ω t) (occ ω a b p q t) * (Real.log ((1 + occ ω a b p q t) / occ ω a b p q t) * (G / freq ω t)) = G := by
      rw [temp]; field_simp
    refine ⟨_, (hasDerivAt_entr h).comp t dB, ?_, ?_, ?_⟩
    · rw [k]; exact dQ
    · rw [k]; exact e1
    · rw [k]; exact e2

end law

/-- **The first law of a finite set of modes**: the heat is `∑ W_k B_k` and its rate is `∑ T_k dS_k/dt + ∑ B_k dW_k/dt`. -/
theorem modes_first_law {ι : Type*} (s : Finset ι) {ω : ι → ℝ} {a b p q : ι → ℝ → ℝ} (hω : ∀ k ∈ s, 0 < ω k) (H : ∀ k ∈ s, Mode (ω k) (a k) (b k) (p k) (q k)) (t : ℝ) :
    ∃ dS : ι → ℝ, (∀ k ∈ s, HasDerivAt (fun r => entr (occ (ω k) (a k) (b k) (p k) (q k) r)) (dS k) t) ∧
      (∀ r, ∑ k ∈ s, heat (ω k) (a k) (b k) (p k) (q k) r = ∑ k ∈ s, freq (ω k) r * occ (ω k) (a k) (b k) (p k) (q k) r) ∧
      HasDerivAt (fun r => ∑ k ∈ s, heat (ω k) (a k) (b k) (p k) (q k) r)
        (∑ k ∈ s, temp (freq (ω k) t) (occ (ω k) (a k) (b k) (p k) (q k) t) * dS k + ∑ k ∈ s, occ (ω k) (a k) (b k) (p k) (q k) t * -freq (ω k) t) t := by
  classical
  have h : ∀ k, ∃ d, k ∈ s → HasDerivAt (fun r => entr (occ (ω k) (a k) (b k) (p k) (q k) r)) d t ∧
      HasDerivAt (heat (ω k) (a k) (b k) (p k) (q k)) (temp (freq (ω k) t) (occ (ω k) (a k) (b k) (p k) (q k) t) * d + occ (ω k) (a k) (b k) (p k) (q k) t * -freq (ω k) t) t := fun k => by
    by_cases hk : k ∈ s
    · obtain ⟨d, h1, h2, -⟩ := mode_first_law (hω k hk) (H k hk) t
      exact ⟨d, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose dS hS using h
  refine ⟨dS, fun k hk => (hS k hk).1, fun r => Finset.sum_congr rfl fun k hk => heat_eq_occ (hω k hk) (H k hk) r, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k hk => (hS k hk).2

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.bogoliubov
#print axioms RH.GravityLaw.RootIILimit.Heat.heat_eq_occ
#print axioms RH.GravityLaw.RootIILimit.Heat.occ_le
#print axioms RH.GravityLaw.RootIILimit.Heat.heat_lower
#print axioms RH.GravityLaw.RootIILimit.Heat.geo_entropy
#print axioms RH.GravityLaw.RootIILimit.Heat.entr_le
#print axioms RH.GravityLaw.RootIILimit.Heat.detailed_balance
#print axioms RH.GravityLaw.RootIILimit.Heat.mode_first_law
#print axioms RH.GravityLaw.RootIILimit.Heat.modes_first_law
