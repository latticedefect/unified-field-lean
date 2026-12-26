import Mathlib
import Vendor.Whole.Dec22.YangMillsTheta.AreaTransform

/-!
# The electron is light's own torus: one level for each unit of flux

Tom, 2026-12-26: "Push and chase U(1)": redo the match of `Dec26/ScratchAlpha/WilsonZeta.lean`, which was with the SU(2) torus, with light's own group.

Light's torus of area `A` with the angle `θ` is `light θ A = Σ_{n ∈ ℤ} cos(nθ) e^{−n²A}`: the two-dimensional U(1) gauge theory, `n` the charge that goes round.

* **`electron_is_light`**: for `|g| ≤ 2`, `x cosh(gx/2)/sinh x = (x/π)² ∫ e^{−(x/π)²A} light(θ, A) dA` with `θ = π(1 − g/2)` (`angle`). The electron in a field is light's torus over every area, with nothing added: the `1 + 2 …` of the SU(2) match was the charge `0`.
* **`light_flux`**: charge and flux. The same torus is `√(π/A) Σ_m e^{−(πm + θ/2)²/A}`, a sum over the units `m` of magnetic flux through it.
* **`flux_is_level`**: and one unit of flux, over every area, is one level of the electron, `x e^{−x|2m + 1 − g/2|}`. `levels`: flux of one sign is spin up, of the other spin down.
* **`run_and_wobble`**: `α` runs by light's torus with no angle, `x coth x`; the electron wobbles by the one with the angle `π`, `x/sinh x`.
* **`unit_drops`**: the unit in which the areas are measured drops out.
* **`lattice_light`**, `loop_one`: light's lattice with Wilson's weight goes to this torus when `N` plaquettes have `N/(2b) → t`; the loop of charge one around them goes to `e^{−t}`.

**What it teaches.** The match is now of the physics and not only of the counting. The electron's levels are the flux of light: a step in energy is a unit of flux, and the electron's spin is the flux's sign. The electron's magnet `g` is the angle of light's vacuum, and Dirac's
`g = 2` is the one with no angle. The zeta values come from the charges, the levels from the fluxes, and what carries one into the other is Jacobi's theta identity, the same that gives `ζ` its functional equation.

And it says why the rate of `α` does not know `α`. On the lattice `b = 1/e²`, so `t = e²N/2 = 2πα N`: `α` is the unit of area. The electron is a sum over every area, and there the unit drops out (`unit_drops`). To see `α` itself some area must be singled out.

**Triviality check.** `electron_is_light` is a transform of `exp` summed term by term, and `light_flux` is Poisson summation (`Complex.tsum_exp_neg_quadratic`); what is found is that the terms are the electron's levels one by one, with `g` as the angle. The angle is in the formula
with `|2m + 1 − g/2|`, so it needs `|g| ≤ 2`: the real electron, `g = 2.0023`, is just past the edge, where its lowest level is below zero and the torus has it above. `lattice_light` starts from the sum over charges, Fourier's series on the circle, which is put in, and uses the tree's
SU(2) limit (`tendsto_tsum_weight`) for all the charges at once. That `b = 1/e²` is the usual reading of Wilson's weight.

What is not here: a reason in two dimensions why the electron should sum over areas; light in four dimensions; the levels past `g = 2`; a value for `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RunningElectron

open Real Set Filter Topology MeasureTheory RH.YangMillsTheta RH.WilsonBessel

/-- `coth φ`. -/
def coth (φ : ℝ) : ℝ := cosh φ / sinh φ

/-! ## The partition function -/

/-- **The electron's partition function in a magnetic field**: the sum over its levels `2n + 1 ∓ g/2`, orbit and spin, is `cosh(g x/2)/sinh x`. -/
theorem partition (g : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-x * (2 * n + 1 - g / 2)) + exp (-x * (2 * n + 1 + g / 2))) (cosh (g * x / 2) / sinh x) := by
  have hq : exp (-(2 * x)) < 1 := by have := exp_lt_exp.2 (show -(2 * x) < 0 by linarith); rwa [exp_zero] at this
  have h := (hasSum_geometric_of_lt_one (exp_pos _).le hq).mul_left (2 * cosh (g * x / 2) * exp (-x))
  have hs : sinh x ≠ 0 := (sinh_pos_iff.2 hx).ne'
  have hf : (fun n : ℕ => exp (-x * (2 * n + 1 - g / 2)) + exp (-x * (2 * n + 1 + g / 2))) = fun n : ℕ => 2 * cosh (g * x / 2) * exp (-x) * exp (-(2 * x)) ^ n := by
    funext n
    rw [← exp_nat_mul, cosh_eq, show ((n : ℝ) * -(2 * x)) = -x * (2 * n) by ring]
    have e1 : exp (-x * (2 * n + 1 - g / 2)) = exp (g * x / 2) * exp (-x) * exp (-x * (2 * n)) := by rw [← exp_add, ← exp_add]; congr 1; ring
    have e2 : exp (-x * (2 * n + 1 + g / 2)) = exp (-(g * x / 2)) * exp (-x) * exp (-x * (2 * n)) := by rw [← exp_add, ← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  have hv : cosh (g * x / 2) / sinh x = 2 * cosh (g * x / 2) * exp (-x) * (1 - exp (-(2 * x)))⁻¹ := by
    have e3 : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
    have e4 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h1 : 1 - exp (-(2 * x)) ≠ 0 := by linarith
    have e5 : 1 - exp (-(2 * x)) = 2 * exp (-x) * sinh x := by rw [e3, sinh_eq]; linear_combination -e4
    have e6 := (exp_pos (-x)).ne'
    rw [e5]; field_simp
  rw [hf, hv]; exact h

/-! ## One integral -/

/-- The area under the bell from `0` to `v`. -/
def bell (v : ℝ) : ℝ := ∫ w in (0 : ℝ)..v, exp (-1 * w ^ 2)

theorem bell_deriv (v : ℝ) : HasDerivAt bell (exp (-1 * v ^ 2)) v := (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 v).hasDerivAt

theorem bell_top : Tendsto bell atTop (𝓝 (√π / 2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (f := fun w : ℝ => exp (-1 * w ^ 2)) 0 (integrable_exp_neg_mul_sq one_pos).integrableOn tendsto_id
  rw [integral_gaussian_Ioi, div_one] at h
  exact h

theorem bell_neg (v : ℝ) : bell (-v) = -bell v := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := v) fun w : ℝ => exp (-1 * w ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [bell, bell, h, intervalIntegral.integral_symm]

theorem bell_bot : Tendsto bell atBot (𝓝 (-(√π / 2))) := by
  have h := (bell_top.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun v => ?_
  rw [Function.comp, bell_neg, neg_neg]

/-- What the integral over areas is the derivative of. -/
def prim2 (y c A : ℝ) : ℝ :=
  if A ≤ 0 then 0 else √π / y * (exp (2 * y * c) * (bell (y * √A + c / √A) - √π / 2) + exp (-(2 * y * c)) * (bell (y * √A - c / √A) + √π / 2))

/-- **A flux `c` over every area**, the areas weighed by `e^{−y²A}`: `∫ e^{−y²A} √(π/A) e^{−c²/A} dA = (π/y) e^{−2yc}`. -/
theorem flux_integral {y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c) :
    IntegrableOn (fun A => exp (-y ^ 2 * A) * (√(π / A) * exp (-(c ^ 2 / A)))) (Ioi 0) ∧ ∫ A in Ioi (0 : ℝ), exp (-y ^ 2 * A) * (√(π / A) * exp (-(c ^ 2 / A))) = π / y * exp (-(2 * y * c)) := by
  have hd : ∀ A ∈ Ioi (0 : ℝ), HasDerivAt (prim2 y c) (exp (-y ^ 2 * A) * (√(π / A) * exp (-(c ^ 2 / A)))) A := fun A hA => by
    have hA : 0 < A := hA
    have hu : 0 < √A := sqrt_pos.2 hA
    have hsq : √A ^ 2 = A := sq_sqrt hA.le
    have h1 := hasDerivAt_sqrt hA.ne'
    have a1 : HasDerivAt (fun B => y * √B + c / √B) (y * (1 / (2 * √A)) + -(c * (1 / (2 * √A))) / √A ^ 2) A := by
      simpa using (h1.const_mul y).fun_add ((hasDerivAt_const A c).fun_div h1 hu.ne')
    have a2 : HasDerivAt (fun B => y * √B - c / √B) (y * (1 / (2 * √A)) - -(c * (1 / (2 * √A))) / √A ^ 2) A := by
      simpa using (h1.const_mul y).fun_sub ((hasDerivAt_const A c).fun_div h1 hu.ne')
    have b := (((((bell_deriv _).comp A a1).sub_const (√π / 2)).const_mul (exp (2 * y * c))).fun_add ((((bell_deriv _).comp A a2).add_const (√π / 2)).const_mul (exp (-(2 * y * c))))).const_mul (√π / y)
    refine (b.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hA] with B hB
      rw [prim2, if_neg (not_le.2 hB)]; rfl
    · have q1 : (y * √A) ^ 2 = y ^ 2 * A := by rw [mul_pow, hsq]
      have q2 : (c / √A) ^ 2 = c ^ 2 / A := by rw [div_pow, hsq]
      have q3 : (y * √A) * (c / √A) = y * c := by field_simp
      have e1 : exp (2 * y * c) * exp (-1 * (y * √A + c / √A) ^ 2) = exp (-y ^ 2 * A) * exp (-(c ^ 2 / A)) := by
        rw [← exp_add, ← exp_add]; congr 1; linear_combination -q1 - q2 - 2 * q3
      have e2 : exp (-(2 * y * c)) * exp (-1 * (y * √A - c / √A) ^ 2) = exp (-y ^ 2 * A) * exp (-(c ^ 2 / A)) := by
        rw [← exp_add, ← exp_add]; congr 1; linear_combination -q1 - q2 + 2 * q3
      have e3 : √(π / A) = √π / √A := sqrt_div pi_pos.le A
      rw [e3, ← mul_assoc, ← mul_assoc, e1, e2]
      field_simp
      ring
  have hpos : ∀ A ∈ Ioi (0 : ℝ), 0 ≤ exp (-y ^ 2 * A) * (√(π / A) * exp (-(c ^ 2 / A))) := fun A _ => by positivity
  have hs0 : Tendsto (fun A : ℝ => √A) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with A hA using sqrt_pos.2 hA
  have hy0 : Tendsto (fun A : ℝ => y * √A) (𝓝[>] 0) (𝓝 0) := by simpa using (hs0.mono_right nhdsWithin_le_nhds).const_mul y
  have hcont : ContinuousWithinAt (prim2 y c) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show prim2 y c 0 = 0 from if_pos le_rfl]
    have key : Tendsto (fun A : ℝ => √π / y * (exp (2 * y * c) * (bell (y * √A + c / √A) - √π / 2) + exp (-(2 * y * c)) * (bell (y * √A - c / √A) + √π / 2))) (𝓝[>] 0) (𝓝 0) := by
      rcases hc.eq_or_lt with rfl | hc
      · have h := (bell_deriv 0).continuousAt.tendsto.comp hy0
        have h0 : bell 0 = 0 := by simp [bell]
        rw [h0] at h
        have h2 := (((h.sub_const (√π / 2)).const_mul (exp (2 * y * 0))).add ((h.add_const (√π / 2)).const_mul (exp (-(2 * y * 0))))).const_mul (√π / y)
        refine (h2.congr fun A => ?_).trans (by simp)
        simp [Function.comp]
      · have hi : Tendsto (fun A : ℝ => c / √A) (𝓝[>] 0) atTop := by
          have := (tendsto_inv_nhdsGT_zero.comp hs0).const_mul_atTop hc
          exact this.congr fun A => by simp [Function.comp, div_eq_mul_inv]
        have h1 := bell_top.comp (hy0.add_atTop hi)
        have h2 := bell_bot.comp (hy0.add_atBot (tendsto_neg_atTop_atBot.comp hi))
        have h3 := (((h1.sub_const (√π / 2)).const_mul (exp (2 * y * c))).add ((h2.add_const (√π / 2)).const_mul (exp (-(2 * y * c))))).const_mul (√π / y)
        refine (h3.congr fun A => ?_).trans (by simp)
        simp only [Function.comp, sub_eq_add_neg]
    refine key.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with A hA
    rw [prim2, if_neg (not_le.2 hA)]
  have hlim : Tendsto (prim2 y c) atTop (𝓝 (π / y * exp (-(2 * y * c)))) := by
    have hy1 : Tendsto (fun A : ℝ => y * √A) atTop atTop := tendsto_sqrt_atTop.const_mul_atTop hy
    have hc1 : Tendsto (fun A : ℝ => c / √A) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    have h1 := bell_top.comp (hy1.atTop_add hc1)
    have h2 := bell_top.comp (hy1.atTop_add hc1.neg)
    have h3 := (((h1.sub_const (√π / 2)).const_mul (exp (2 * y * c))).add ((h2.add_const (√π / 2)).const_mul (exp (-(2 * y * c))))).const_mul (√π / y)
    have e : √π / y * (exp (2 * y * c) * (√π / 2 - √π / 2) + exp (-(2 * y * c)) * (√π / 2 + √π / 2)) = π / y * exp (-(2 * y * c)) := by
      have : √π * √π = π := mul_self_sqrt pi_pos.le
      rw [sub_self, mul_zero, zero_add, add_halves]
      linear_combination exp (-(2 * y * c)) / y * this
    rw [e] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with A hA
    rw [prim2, if_neg (not_le.2 hA)]
    simp only [Function.comp, sub_eq_add_neg]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos hlim, show prim2 y c 0 = 0 from if_pos le_rfl, sub_zero]

/-! ## Light's torus -/

/-- **Light's torus of area `A` with the angle `θ`**: the two-dimensional U(1) gauge theory, a sum over the charges `n ∈ ℤ` that go round. -/
def light (θ A : ℝ) : ℝ := ∑' n : ℤ, cos (n * θ) * exp (-(n : ℝ) ^ 2 * A)

theorem summable_charges {A : ℝ} (hA : 0 < A) : Summable fun n : ℤ => exp (-(n : ℝ) ^ 2 * A) := by
  have h := (hasSum_heatTrace hA).summable
  refine Summable.of_nat_of_neg_add_one ?_ (h.congr fun k => by push_cast; ring_nf)
  exact (summable_nat_add_iff 1).1 (h.congr fun k => by push_cast; ring_nf)

/-- **Charge and flux**: the same torus is a sum over the units `m` of magnetic flux through it, shifted by the angle. -/
theorem light_flux (θ : ℝ) {A : ℝ} (hA : 0 < A) : light θ A = √(π / A) * ∑' m : ℤ, exp (-((π * m + θ / 2) ^ 2 / A)) := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have ha : 0 < ((A / π : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := Complex.tsum_exp_neg_quadratic ha (-Complex.I * θ / (2 * π))
  have e1 : ∀ n : ℤ, Complex.exp (-π * ((A / π : ℝ) : ℂ) * n ^ 2 + 2 * π * (-Complex.I * θ / (2 * π)) * n) = Complex.exp (((-(n : ℝ) ^ 2 * A : ℝ) : ℂ) + ((-(n * θ) : ℝ) : ℂ) * Complex.I) := fun n => by
    congr 1; push_cast; field_simp
  have e2 : ∀ n : ℤ, Complex.exp (-π / ((A / π : ℝ) : ℂ) * (n + Complex.I * (-Complex.I * θ / (2 * π))) ^ 2) = ((exp (-((π * n + θ / 2) ^ 2 / A)) : ℝ) : ℂ) := fun n => by
    rw [Complex.ofReal_exp]; congr 1
    have : (n : ℂ) + Complex.I * (-Complex.I * θ / (2 * π)) = n + θ / (2 * π) := by linear_combination (-(θ : ℂ) / (2 * π)) * Complex.I_sq
    rw [this]; push_cast; field_simp
  have e3 : 1 / ((A / π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(π / A) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity), ← sqrt_eq_rpow, ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [one_div, ← sqrt_inv, inv_div]
  rw [tsum_congr e1, tsum_congr e2, e3, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at h
  have hs : Summable fun n : ℤ => Complex.exp (((-(n : ℝ) ^ 2 * A : ℝ) : ℂ) + ((-(n * θ) : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm ((summable_charges hA).congr fun n => ?_)
    rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_tsum hs] at h2
  rw [← h2, light]
  refine tsum_congr fun n => ?_
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, cos_neg, mul_comm]

/-! ## The electron -/

/-- The angle of light's torus that belongs to an electron with the magnet `g`: `g = 2` is no angle, `g = 0` is `π`. -/
def angle (g : ℝ) : ℝ := π * (1 - g / 2)

/-- **One unit of flux is one level of the electron**: the flux `m` through light's torus, over every area, is the level `|2m + 1 − g/2|`. -/
theorem flux_is_level (g : ℝ) {x : ℝ} (hx : 0 < x) (m : ℤ) :
    (x / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * (√(π / A) * exp (-((π * m + angle g / 2) ^ 2 / A))) = x * exp (-x * |2 * (m : ℝ) + 1 - g / 2|) := by
  have hy : 0 < x / π := by positivity
  have h := (flux_integral hy (abs_nonneg (π * m + angle g / 2))).2
  simp only [sq_abs] at h
  have e : |π * m + angle g / 2| = π / 2 * |2 * (m : ℝ) + 1 - g / 2| := by
    rw [angle, show π * (m : ℝ) + π * (1 - g / 2) / 2 = π / 2 * (2 * m + 1 - g / 2) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
  have hp := pi_pos.ne'
  rw [h, e, show -(2 * (x / π) * (π / 2 * |2 * (m : ℝ) + 1 - g / 2|)) = -x * |2 * (m : ℝ) + 1 - g / 2| by field_simp]
  field_simp

/-- The levels of the electron, two for each step, are the units of flux, one of each sign. -/
theorem levels {g : ℝ} (hg : |g| ≤ 2) {x : ℝ} (hx : 0 < x) : HasSum (fun m : ℤ => exp (-x * |2 * (m : ℝ) + 1 - g / 2|)) (cosh (g * x / 2) / sinh x) := by
  obtain ⟨g1, g2⟩ := abs_le.1 hg
  have h := partition g hx
  have s1 : Summable fun n : ℕ => exp (-x * (2 * n + 1 - g / 2)) := Summable.of_nonneg_of_le (fun n => (exp_pos _).le) (fun n => le_add_of_nonneg_right (exp_pos _).le) h.summable
  have s2 : Summable fun n : ℕ => exp (-x * (2 * n + 1 + g / 2)) := Summable.of_nonneg_of_le (fun n => (exp_pos _).le) (fun n => le_add_of_nonneg_left (exp_pos _).le) h.summable
  have hu := (s1.hasSum.add s2.hasSum).unique h
  rw [← hu]
  refine HasSum.of_nat_of_neg_add_one (s1.hasSum.congr_fun fun n => ?_) (s2.hasSum.congr_fun fun n => ?_)
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    rw [abs_of_nonneg (by linarith)]
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    rw [abs_of_nonpos (by linarith)]; ring_nf

/-- **The electron in a field is light's own torus over every area**, with nothing added: `x cosh(gx/2)/sinh x = (x/π)² ∫ e^{−(x/π)²A} light(θ, A) dA`, the electron's magnet `g` being the angle `θ = π(1 − g/2)`. -/
theorem electron_is_light {g : ℝ} (hg : |g| ≤ 2) {x : ℝ} (hx : 0 < x) :
    x * (cosh (g * x / 2) / sinh x) = (x / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * light (angle g) A := by
  have hy : 0 < x / π := by positivity
  have hy2 : (x / π) ^ 2 ≠ 0 := by positivity
  let G : ℤ → ℝ → ℝ := fun m A => exp (-(x / π) ^ 2 * A) * (√(π / A) * exp (-((π * m + angle g / 2) ^ 2 / A)))
  have hG : ∀ m, IntegrableOn (G m) (Ioi 0) := fun m => by
    have h := (flux_integral hy (abs_nonneg (π * m + angle g / 2))).1
    simpa only [sq_abs] using h
  have hv : ∀ m, ∫ A in Ioi (0 : ℝ), G m A = x / (x / π) ^ 2 * exp (-x * |2 * (m : ℝ) + 1 - g / 2|) := fun m => by
    have h := flux_is_level g hx m
    rw [div_mul_eq_mul_div, eq_div_iff hy2, mul_comm]; exact h
  have hs := (levels hg hx).mul_left (x / (x / π) ^ 2)
  have hn : ∀ m, ∫ A in Ioi (0 : ℝ), ‖G m A‖ = ∫ A in Ioi (0 : ℝ), G m A := fun m =>
    setIntegral_congr_fun measurableSet_Ioi fun A _ => norm_of_nonneg (by show 0 ≤ exp _ * (√(π / A) * exp _); positivity)
  have h := hasSum_integral_of_summable_integral_norm hG (by simp only [hn, hv]; exact hs.summable)
  have e : ∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * light (angle g) A = ∫ A in Ioi (0 : ℝ), ∑' m, G m A := by
    refine setIntegral_congr_fun measurableSet_Ioi fun A hA => ?_
    show exp (-(x / π) ^ 2 * A) * light (angle g) A = ∑' m : ℤ, exp (-(x / π) ^ 2 * A) * (√(π / A) * exp (-((π * m + angle g / 2) ^ 2 / A)))
    rw [light_flux _ hA, tsum_mul_left, tsum_mul_left]
  rw [e, ← h.tsum_eq, tsum_congr hv, hs.tsum_eq]
  field_simp

/-- **`α` runs by light's torus with no angle, the electron wobbles by the one with the angle `π`.** -/
theorem run_and_wobble {x : ℝ} (hx : 0 < x) :
    x * coth x = (x / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * light 0 A ∧
      x / sinh x = (x / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * light π A := by
  have h1 := electron_is_light (g := 2) (by norm_num) hx
  have h2 := electron_is_light (g := 0) (by norm_num) hx
  rw [show angle 2 = 0 by rw [angle]; ring, mul_div_cancel_left₀ x two_ne_zero] at h1
  rw [show angle 0 = π by rw [angle]; ring, zero_mul, zero_div, cosh_zero, mul_one_div] at h2
  exact ⟨h1, h2⟩

/-- **The unit of area drops out**: measure the areas in any other unit `c`, and the electron is the same. -/
theorem unit_drops (θ y : ℝ) {c : ℝ} (hc : 0 < c) :
    c * y ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(c * y ^ 2) * A) * light θ (c * A) = y ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-y ^ 2 * A) * light θ A := by
  have h := integral_comp_mul_left_Ioi (fun A => exp (-y ^ 2 * A) * light θ A) 0 hc
  rw [mul_zero, smul_eq_mul] at h
  have e : ∫ A in Ioi (0 : ℝ), exp (-(c * y ^ 2) * A) * light θ (c * A) = ∫ A in Ioi (0 : ℝ), exp (-y ^ 2 * (c * A)) * light θ (c * A) := by
    congr 1; funext A; congr 2; ring
  rw [e, h]; field_simp

/-! ## Light's torus on the lattice -/

/-- The mean of `cos nϑ` on one plaquette of light's lattice, with Wilson's weight `e^{b cos ϑ}`: a Wilson loop of charge `n` around one plaquette. -/
def plaquette (n : ℕ) (b : ℝ) : ℝ := bJ n b / bJ 0 b

/-- Light's loop is the SU(2) one times the loop of charge one. -/
theorem plaquette_succ (k : ℕ) {b : ℝ} (hb : 0 < b) : plaquette (k + 1) b = weight k b * plaquette 1 b := by
  have h0 := (bJ_pos 0 hb).ne'
  have h1 := (bJ_pos 1 hb).ne'
  rw [plaquette, plaquette, weight_eq k hb]; field_simp

theorem plaquette_pos (n : ℕ) {b : ℝ} (hb : 0 < b) : 0 < plaquette n b := div_pos (bJ_pos n hb) (bJ_pos 0 hb)

/-- At weak coupling the loop of charge one falls short of `1` by `1/(2b)`. -/
theorem plaquette_rate : Tendsto (fun b => b * (1 - plaquette 1 b)) atTop (𝓝 (1 / 2)) := by
  have hw := tendsto_weight 1
  have h1 := tendsto_one_of_rate hw
  have hi : Tendsto (fun b : ℝ => 2 / b) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (hw.const_sub 2).div (h1.add hi) (by norm_num)
  refine (h.congr' ?_).trans (by norm_num)
  filter_upwards [eventually_gt_atTop 0] with b hb
  have h0 := bJ_pos 0 hb
  have h1 := bJ_pos 1 hb
  have h2 := bJ_pos 2 hb
  have hr := bJ_rec 0 b
  norm_num at hr
  have e : weight 1 b + 2 / b = bJ 0 b / bJ 1 b := by
    rw [weight_eq 1 hb]; field_simp; linear_combination -hr
  show (2 - b * (1 - weight 1 b)) / (weight 1 b + 2 / b) = _
  have e2 : 2 - b * (1 - weight 1 b) = b * (weight 1 b + 2 / b) - b := by field_simp; ring
  rw [e2, e, plaquette]
  field_simp

section Limit

variable {ι : Type*} {l : Filter ι} {b : ι → ℝ} {N : ι → ℕ} {t : ℝ}

/-- **Light's Wilson loop**: the loop of charge one around `N` plaquettes goes to `e^{−t}` when `N/(2b) → t`. -/
theorem loop_one (hb : Tendsto b l atTop) (hN : Tendsto (fun i => (N i : ℝ) / (2 * b i)) l (𝓝 t)) : Tendsto (fun i => plaquette 1 (b i) ^ N i) l (𝓝 (exp (-t))) := by
  have hr := plaquette_rate.comp hb
  have h1 := (tendsto_one_of_rate plaquette_rate).comp hb
  have hpos : ∀ᶠ i in l, 0 < b i := hb.eventually_gt_atTop 0
  have hu : Tendsto (fun i => (N i : ℝ) * (plaquette 1 (b i) - 1)) l (𝓝 (-t)) := by
    have h := (hN.mul hr).const_mul (-2)
    rw [show -2 * (t * (1 / 2)) = -t by ring] at h
    refine h.congr' ?_
    filter_upwards [hpos] with i hi
    simp only [Function.comp]; field_simp; ring
  have hl : Tendsto (fun i => (N i : ℝ) * (plaquette 1 (b i) - 1) / plaquette 1 (b i)) l (𝓝 (-t)) := by
    have h := hu.div h1 one_ne_zero
    rw [div_one] at h
    exact h
  have hlog : Tendsto (fun i => (N i : ℝ) * log (plaquette 1 (b i))) l (𝓝 (-t)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hpos] with i hi
      have hw := plaquette_pos 1 hi
      rw [show (N i : ℝ) * (plaquette 1 (b i) - 1) / plaquette 1 (b i) = (N i : ℝ) * (1 - (plaquette 1 (b i))⁻¹) by field_simp]
      exact mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hw) (Nat.cast_nonneg _)
    · filter_upwards [hpos] with i hi
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (plaquette_pos 1 hi)) (Nat.cast_nonneg _)
  refine ((continuous_exp.tendsto _).comp hlog).congr' ?_
  filter_upwards [hpos] with i hi
  simp only [Function.comp]
  rw [← log_pow, exp_log (pow_pos (plaquette_pos 1 hi) _)]

/-- Light's torus with no angle, in the charges `±(k + 1)` and `0`: once and twice the tree's SU(2) torus. -/
theorem light_eq (ht : 0 < t) : light 0 t = 1 + 2 * heatTrace t := by
  have h := hasSum_heatTrace ht
  have h1 : HasSum (fun n : ℕ => exp (-((n : ℤ) : ℝ) ^ 2 * t)) (heatTrace t + 1) := by
    have h2 := (hasSum_nat_add_iff (f := fun n : ℕ => exp (-((n : ℤ) : ℝ) ^ 2 * t)) 1).1 (h.congr_fun fun k => by push_cast; ring_nf)
    simpa using h2
  have h3 : HasSum (fun n : ℤ => exp (-(n : ℝ) ^ 2 * t)) (heatTrace t + 1 + heatTrace t) := HasSum.of_nat_of_neg_add_one h1 (h.congr_fun fun k => by push_cast; ring_nf)
  rw [light]
  simp only [mul_zero, cos_zero, one_mul]
  rw [h3.tsum_eq]; ring

/-- **The lattice gives light's torus**: `N` plaquettes with Wilson's weight, all charges `n ∈ ℤ` going round, `N/(2b) → t`. -/
theorem lattice_light (ht : 0 < t) (hb : Tendsto b l atTop) (hN : Tendsto (fun i => (N i : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => 1 + 2 * ∑' k : ℕ, plaquette (k + 1) (b i) ^ N i) l (𝓝 (light 0 t)) := by
  have h := tendsto_tsum_weight ht hb hN (fun _ => 1) (fun _ => by norm_num)
  simp only [one_mul] at h
  have h2 := (((loop_one hb hN).mul h).const_mul 2).const_add 1
  rw [light_eq ht]
  refine h2.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with i hi
  rw [← tsum_mul_left]
  congr 2
  exact tsum_congr fun k => by rw [plaquette_succ k hi, mul_pow, mul_comm]

end Limit

end RH.RunningElectron
