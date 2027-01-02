import Vendor.Whole.Jan01.ShrinkingPair.HalfTurn

/-!
# What comes back from a charged hole: one wave at the edge, exactly

Tom, 2027-01-02: "Yes, go". The wave of a charged particle near the edge of a hole with as much charge as mass, `φ'' + (1 + 2l/x + (1/4 + u²)/x²) φ = 0` (`Throat.lean`): `x` is large at the edge, and far out the wave is made of two, `x^(1/2 + iu)` going in and `x^(1/2 − iu)` going out.

* `flux_split`: what flows is `u` times what goes in less what goes out. `flux_kept`: it is the same everywhere.
* **`far_end`**: a wave that is simple at the edge has, far out, the two sizes `e^(π(u − l)) cosh π(l + u)` and `e^(−π(u + l)) cosh π(l − u)`, up to one common factor. Every such wave, exactly.
* **`comes_back`**: for a wave whose charge `L` is pushed out by the hole and whose energy is below zero at the edge, more comes back than was sent: `1 + N` times as much, with **`N = (e^(−2π(L − u)) − e^(−2π(L + u)))/(1 + e^(−2π(L + u)))`** (`number`).

**How it is proved.** `HalfTurn.lean` follows one wave half-way round in the complex distance. At its two ends it is the wave for `l` and the wave for `−l`, each simple at the edge, and there what flows is known: `e^(πl)` and `−e^(−πl)`. Near the far end the two share what they are made of, each turned by half a turn: `e^(±πu)`. Two equations, two sizes.

**What it teaches.** Hawking's number comes from a half-turn in the distance too (`hawking_continuation`). So does this one.

**Triviality check.** Chen, Kim, Lin, Sun and Wu, 2012, by Whittaker's functions and the values of `Γ`. The proof by what flows at the two ends of a half-turn needs neither. New in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.ThroatWave

open Complex MeasureTheory Set Filter Topology RH.ShrinkingPair.HalfTurn
open RH.GravityLaw.Bogoliubov (integrableOn_rpow_exp gammaLaplace)

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. What flows -/

/-- **The wave near the edge.** -/
structure Near (l u : ℝ) (φ φ₁ : ℝ → ℂ) : Prop where
  one : ∀ x, 0 < x → HasDerivAt φ (φ₁ x) x
  two : ∀ x, 0 < x → HasDerivAt φ₁ (-((1 + 2 * l / x + (1 / 4 + u ^ 2) / x ^ 2 : ℝ) : ℂ) * φ x) x

/-- What flows. -/
def flux (φ φ₁ : ℝ → ℂ) (x : ℝ) : ℝ := (star (φ x) * φ₁ x).im

/-- What goes in, far out. -/
def goesIn (u : ℝ) (φ φ₁ : ℝ → ℂ) (x : ℝ) : ℝ := ‖x * φ₁ x - pp u * φ x‖ ^ 2 / (4 * u ^ 2 * x)

/-- What goes out. -/
def goesOut (u : ℝ) (φ φ₁ : ℝ → ℂ) (x : ℝ) : ℝ := ‖x * φ₁ x - pp (-u) * φ x‖ ^ 2 / (4 * u ^ 2 * x)

section law
variable {l u : ℝ} {φ φ₁ ψ ψ₁ : ℝ → ℂ}

/-- What has no slope on the half-line is constant there. -/
theorem const_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (h : ∀ x, 0 < x → HasDerivAt f 0 x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y := by
  have k : ∀ t, HasDerivAt (fun t => f (Real.exp t)) 0 t := fun t => by
    have := (h _ (Real.exp_pos t)).scomp t (Real.hasDerivAt_exp t)
    rwa [smul_zero] at this
  have := is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt) (fun t => (k t).deriv) (Real.log x) (Real.log y)
  simpa only [Real.exp_log hx, Real.exp_log hy] using this

theorem flux_split (hu : u ≠ 0) {x : ℝ} (hx : 0 < x) : flux φ φ₁ x = u * (goesIn u φ φ₁ x - goesOut u φ φ₁ x) := by
  have e : ‖x * φ₁ x - pp u * φ x‖ ^ 2 - ‖x * φ₁ x - pp (-u) * φ x‖ ^ 2 = 4 * u * x * flux φ φ₁ x := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, flux]
    have p1 := pp_re u
    have p2 := pp_im u
    have p3 := pp_re (-u)
    have p4 := pp_im (-u)
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, star_def, conj_re, conj_im, p1, p2, p3, p4]
    ring
  rw [goesIn, goesOut, ← sub_div, e]
  have := hx.ne'
  field_simp

theorem Near.flux_kept (h : Near l u φ φ₁) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : flux φ φ₁ x = flux φ φ₁ y := by
  refine const_pos (f := flux φ φ₁) (fun x hx => ?_) hx hy
  have h1 := (h.one x hx).star.mul (h.two x hx)
  have h2 := imCLM.hasFDerivAt.comp_hasDerivAt x h1
  refine h2.congr_deriv ?_
  show (star (φ₁ x) * φ₁ x + star (φ x) * (-((1 + 2 * l / x + (1 / 4 + u ^ 2) / x ^ 2 : ℝ) : ℂ) * φ x)).im = 0
  generalize (1 + 2 * l / x + (1 / 4 + u ^ 2) / x ^ 2 : ℝ) = q
  simp only [add_im, mul_im, mul_re, neg_re, neg_im, star_def, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

/-- Two waves keep their determinant. -/
theorem Near.cross (h : Near l u φ φ₁) (h' : Near l u ψ ψ₁) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : φ x * ψ₁ x - φ₁ x * ψ x = φ y * ψ₁ y - φ₁ y * ψ y := by
  refine const_pos (f := fun x => φ x * ψ₁ x - φ₁ x * ψ x) (fun x hx => ?_) hx hy
  refine (((h.one x hx).mul (h'.two x hx)).sub ((h.two x hx).mul (h'.one x hx))).congr_deriv ?_
  ring

theorem Near.conj (h : Near l u φ φ₁) : Near l u (fun x => star (φ x)) fun x => star (φ₁ x) := by
  refine ⟨fun x hx => (h.one x hx).star, fun x hx => (h.two x hx).star.congr_deriv ?_⟩
  rw [star_mul', star_neg, star_def, conj_ofReal]

end law

/-! ## 2. The wave of `HalfTurn.lean` on its two rays -/

/-- The two rays: `−2ix` for `σ = 1`, `2ix` for `σ = −1`. -/
def ray (σ x : ℝ) : ℂ := ((-(2 * σ * x) : ℝ) : ℂ) * I

section rays
variable {l u σ x : ℝ}

theorem sign_cases (hσ : σ ^ 2 = 1) : σ = 1 ∨ σ = -1 := by
  have h : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem ray_re (σ x : ℝ) : (ray σ x).re = 0 := by rw [ray, re_ofReal_mul, I_re, mul_zero]

theorem ray_norm (hσ : σ ^ 2 = 1) (hx : 0 < x) : ‖ray σ x‖ = 2 * x := by
  rw [ray, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_neg]
  rcases sign_cases hσ with rfl | rfl
  · rw [abs_of_pos (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

theorem ray_ne (hσ : σ ^ 2 = 1) (hx : 0 < x) : ray σ x ≠ 0 := norm_pos_iff.1 (by rw [ray_norm hσ hx]; linarith)

theorem ray_arg (hσ : σ ^ 2 = 1) (hx : 0 < x) : arg (ray σ x) = -(σ * (Real.pi / 2)) := by
  rcases sign_cases hσ with rfl | rfl
  · rw [ray, show ((-(2 * 1 * x) : ℝ) : ℂ) * I = ((2 * x : ℝ) : ℂ) * -I by push_cast; ring, arg_real_mul _ (by linarith), arg_neg_I]; ring
  · rw [ray, show ((-(2 * -1 * x) : ℝ) : ℂ) * I = ((2 * x : ℝ) : ℂ) * I by push_cast; ring, arg_real_mul _ (by linarith), arg_I]; ring

theorem ray_deriv (σ x : ℝ) : HasDerivAt (ray σ) (((-(2 * σ) : ℝ) : ℂ) * I) x := by
  have h2 : HasDerivAt (fun y : ℝ => ((-(2 * σ * y) : ℝ) : ℂ)) ((-(2 * σ) : ℝ) : ℂ) x := by
    have h3 : HasDerivAt (fun y : ℝ => -(2 * σ * y)) (-(2 * σ)) x := (((hasDerivAt_id x).const_mul (2 * σ)).neg).congr_deriv (by rw [mul_one])
    exact h3.ofReal_comp
  exact h2.mul_const I

/-- The wave on a ray, and its slope. -/
def on (l u σ x : ℝ) : ℂ := W l u (ray σ x)

def on1 (l u σ x : ℝ) : ℂ := ((-(2 * σ) : ℝ) : ℂ) * I * W1 l u (ray σ x)

/-- **On the two rays it is the wave for `l` and the wave for `−l`.** -/
theorem on_near (l u : ℝ) (hσ : σ ^ 2 = 1) : Near (σ * l) u (on l u σ) (on1 l u σ) := by
  constructor
  · intro x hx
    refine ((W_deriv (l := l) (u := u) (ray_re σ x).ge (ray_ne hσ hx)).comp x (ray_deriv σ x)).congr_deriv ?_
    rw [on1]; ring
  · intro x hx
    refine (((W1_deriv (l := l) (u := u) (ray_re σ x).ge (ray_ne hσ hx)).comp x (ray_deriv σ x)).const_mul (((-(2 * σ) : ℝ) : ℂ) * I)).congr_deriv ?_
    rw [on]
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hs : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg (fun y : ℝ => (y : ℂ)) hσ
    have hs0 : (σ : ℂ) ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have e1 : I * (l : ℂ) / ray σ x = -((σ : ℂ) * l / (2 * x)) := by
      rw [ray]; push_cast
      rw [div_eq_iff (mul_ne_zero (by simp [hs0, hx']) I_ne_zero)]
      field_simp
      linear_combination (-(l : ℂ)) * hs
    have e2 : (ray σ x) ^ 2 = -(4 * (x : ℂ) ^ 2) := by
      rw [ray]; push_cast
      linear_combination (4 * (σ : ℂ) ^ 2 * (x : ℂ) ^ 2) * I_sq - (4 * (x : ℂ) ^ 2) * hs
    rw [e1, e2]
    generalize W l u (ray σ x) = w
    push_cast
    have e3 : ((-(2 * (σ : ℂ))) * I) * ((-(2 * (σ : ℂ))) * I) = -4 := by linear_combination (4 * (σ : ℂ) ^ 2) * I_sq - 4 * hs
    have e4 : (1 / 4 - -((σ : ℂ) * l / (2 * x)) - (1 / 4 + (u : ℂ) ^ 2) / -(4 * (x : ℂ) ^ 2)) * 4 = 1 + 2 * (σ * l) / x + (1 / 4 + (u : ℂ) ^ 2) / (x : ℂ) ^ 2 := by field_simp; ring
    linear_combination ((1 / 4 - -((σ : ℂ) * l / (2 * x)) - (1 / 4 + (u : ℂ) ^ 2) / -(4 * (x : ℂ) ^ 2)) * w) * e3 - w * e4

/-- The parts that go in and out, by `P`. -/
theorem part_size {v : ℝ} (hσ : σ ^ 2 = 1) (hx : 0 < x) : ‖x * on1 l u σ x - pp v * on l u σ x‖ ^ 2 = ‖P l u v (ray σ x)‖ ^ 2 * Real.exp (σ * (Real.pi * v)) * (2 * x) := by
  have hz := ray_ne hσ hx
  have e1 : x * on1 l u σ x - pp v * on l u σ x = ray σ x * W1 l u (ray σ x) - pp v * W l u (ray σ x) := by
    have hr : ∀ w : ℂ, (x : ℂ) * (((-(2 * σ) : ℝ) : ℂ) * I * w) = ray σ x * w := fun w => by rw [ray]; push_cast; ring
    rw [on, on1, hr]
  have a1 : (-(1 / 2) - (v : ℂ) * I).re = -(1 / 2) := by rw [sub_re, re_ofReal_mul, I_re, mul_zero, sub_zero]; norm_num
  have a2 : (-(1 / 2) - (v : ℂ) * I).im = -v := by rw [sub_im, im_ofReal_mul, I_im, mul_one]; norm_num
  have x2 : 0 < 2 * x := by linarith
  have n1 : ‖(ray σ x) ^ (-(1 / 2) - (v : ℂ) * I)‖ ^ 2 = (2 * x)⁻¹ * (Real.exp (σ * (Real.pi * v)))⁻¹ := by
    rw [norm_cpow_of_ne_zero hz, a1, a2, ray_norm hσ hx, ray_arg hσ hx, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul x2.le, ← Real.exp_nat_mul, div_eq_mul_inv]
    congr 1
    · rw [show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    · congr 2; push_cast; ring
  rw [e1, P, norm_mul, mul_pow, n1]
  have := (Real.exp_pos (σ * (Real.pi * v))).ne'
  field_simp

/-! ## 3. At the edge -/

/-- The wave without its phase. -/
def body (l u : ℝ) (ζ : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (aa l u - 1) * (cexp (-(s : ℂ)) * (1 + s / ζ) ^ cc l u)

theorem split_power {ζ : ℂ} (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) {s : ℝ} (hs : 0 ≤ s) (c : ℂ) : (ζ + s) ^ c = ζ ^ c * (1 + s / ζ) ^ c ∧ 1 ≤ (1 + s / ζ).re := by
  have r1 : 1 ≤ (1 + (s : ℂ) / ζ).re := by
    rw [add_re, one_re, div_eq_mul_inv, re_ofReal_mul, inv_re]
    have : 0 ≤ s * (ζ.re / normSq ζ) := mul_nonneg hs (div_nonneg h (normSq_nonneg _))
    linarith
  have n1 : (1 + (s : ℂ) / ζ) ≠ 0 := fun h' => by rw [h', zero_re] at r1; norm_num at r1
  refine ⟨?_, r1⟩
  have e : ζ + s = ζ * (1 + s / ζ) := by field_simp
  have a1 := abs_arg_le_pi_div_two_iff.2 h
  have a2 : |arg (1 + (s : ℂ) / ζ)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (by linarith))
  obtain ⟨b1, b2⟩ := abs_le.1 a1
  obtain ⟨b3, b4⟩ := abs_lt.1 a2
  rw [e, cpow_def_of_ne_zero (mul_ne_zero h0 n1), cpow_def_of_ne_zero h0, cpow_def_of_ne_zero n1, ← Complex.exp_add, log_mul h0 n1 ⟨by linarith, by linarith⟩]
  congr 1; ring

theorem J_body {ζ : ℂ} (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : J (aa l u) (cc l u) ζ = ζ ^ cc l u * body l u ζ := by
  rw [J, body, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  show (s : ℂ) ^ (aa l u - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ cc l u) = ζ ^ cc l u * ((s : ℂ) ^ (aa l u - 1) * (cexp (-(s : ℂ)) * (1 + s / ζ) ^ cc l u))
  rw [(split_power h h0 (le_of_lt hs) (cc l u)).1]; ring

theorem body_far (l u : ℝ) (hσ : σ ^ 2 = 1) : Tendsto (fun x => body l u (ray σ x)) atTop (𝓝 (Gamma (aa l u))) := by
  have ha : 0 < (aa l u).re := a_re0
  have hG : Gamma (aa l u) = ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (aa l u - 1) * (cexp (-(s : ℂ)) * 1) := by
    have h1 := gammaLaplace (c := 1) ha (by rw [one_re]; norm_num)
    rw [one_cpow, one_mul] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only [one_mul, mul_one])
  rw [hG]
  refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => s ^ ((aa l u).re - 1) * Real.exp (-(1 * s)) * (1 ^ (cc l u).re * Real.exp (Real.pi * |(cc l u).im|))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    have hs' : (0 : ℝ) < s := hs
    obtain ⟨_, r1⟩ := split_power (ray_re σ x).ge (ray_ne hσ hx) hs'.le (cc l u)
    have n1 : (1 : ℝ) ≤ ‖1 + (s : ℂ) / ray σ x‖ := r1.trans ((le_abs_self _).trans (abs_re_le_norm _))
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs', Complex.norm_exp, sub_re, one_re, neg_re, ofReal_re, one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_of one_pos n1 c_re0.1) (by positivity)
  · exact (integrableOn_rpow_exp (by linarith) one_pos).mul_const _
  · refine Eventually.of_forall fun s => ?_
    have h1 : Tendsto (fun x : ℝ => (1 : ℂ) + s / ray σ x) atTop (𝓝 1) := by
      have h2 : Tendsto (fun x : ℝ => (s : ℂ) / ray σ x) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        have h3 : Tendsto (fun x : ℝ => |s| / (2 * x)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [norm_div, ray_norm hσ hx, norm_real, Real.norm_eq_abs]
      simpa using h2.const_add 1
    have h4 : Tendsto (fun x : ℝ => (1 + (s : ℂ) / ray σ x) ^ cc l u) atTop (𝓝 1) := by
      have := h1.cpow (tendsto_const_nhds (x := cc l u)) (Or.inl (by rw [one_re]; norm_num))
      rwa [one_cpow] at this
    exact (h4.const_mul _).const_mul _

theorem exp_ray (σ x : ℝ) : ‖cexp (-ray σ x / 2)‖ = 1 := by
  rw [ray, show -(((-(2 * σ * x) : ℝ) : ℂ) * I) / 2 = ((σ * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- **How large the wave is at the edge**: `e^(σπl)` times a number that is the same on both rays. -/
theorem on_far (l u : ℝ) (hσ : σ ^ 2 = 1) : Tendsto (fun x => ‖on l u σ x‖ ^ 2) atTop (𝓝 (Real.exp (σ * (Real.pi * l)) * ‖Gamma (aa l u)‖ ^ 2)) := by
  refine (((body_far l u hσ).norm.pow 2).const_mul (Real.exp (σ * (Real.pi * l)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hz := ray_ne hσ hx
  have e : pp u + cc l u = (l : ℂ) * I := by rw [pp, cc]; push_cast; ring
  rw [on, W, J_body (ray_re σ x).ge hz, norm_mul, exp_ray, one_mul, ← mul_assoc (ray σ x ^ pp u), ← cpow_add _ _ hz, e, norm_mul, mul_pow, norm_cpow_of_ne_zero hz, re_ofReal_mul, I_re, mul_zero, Real.rpow_zero, im_ofReal_mul, I_im, mul_one, ray_arg hσ hx, one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- **At the edge it is simple**: it only turns, one way. -/
theorem on_pure (l u : ℝ) (hσ : σ ^ 2 = 1) : Tendsto (fun x => on1 l u σ x - (σ : ℂ) * I * on l u σ x) atTop (𝓝 0) := by
  set K := ∫ s in Ioi (0 : ℝ), s ^ ((1 / 2 - 0 : ℝ) - 1) * Real.exp (-(1 * s)) with hK
  set C0 := Real.exp (Real.pi * |(cc l u).im|) * K with hC0
  set C1 := Real.exp (Real.pi * |(cc l u - 1).im|) * K with hC1
  set eu := Real.exp (Real.pi * |u|) with heu
  have cr := cc_re l u
  have lim : Tendsto (fun x : ℝ => 2 * |σ| * (eu * (‖cc l u‖ * C1 + ‖pp u‖ * C0)) / (2 * x)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hz := ray_ne hσ hx
  have hr := ray_norm hσ hx
  have r0 : 0 < 2 * x := by linarith
  have re0 := (ray_re σ x).ge
  have j0 : ‖J (aa l u) (cc l u) (ray σ x)‖ ≤ C0 * (2 * x) ^ (-(1 / 2) : ℝ) := by
    have := J_le (κ := 1 / 2) (τ := 0) (aa_re l u) (by norm_num) le_rfl (by norm_num) (c := cc l u) (by rw [cr]; norm_num) re0 hz
    rwa [hr] at this
  have j1 : ‖J (aa l u) (cc l u - 1) (ray σ x)‖ ≤ C1 * (2 * x) ^ (-(3 / 2) : ℝ) := by
    have := J_le (κ := 3 / 2) (τ := 0) (aa_re l u) (by norm_num) le_rfl (by norm_num) (c := cc l u - 1) (by rw [sub_re, one_re, cr]; norm_num) re0 hz
    rwa [hr] at this
  have z1 : ‖(ray σ x) ^ pp u‖ ≤ (2 * x) ^ (1 / 2 : ℝ) * eu := by
    have := pow_le (z := ray σ x) (c := pp u) hz
    rwa [pp_re, pp_im, abs_neg, hr] at this
  have z2 : ‖(ray σ x) ^ (pp u - 1)‖ ≤ (2 * x) ^ (-(1 / 2) : ℝ) * eu := by
    have := pow_le (z := ray σ x) (c := pp u - 1) hz
    rwa [sub_re, sub_im, one_re, one_im, sub_zero, pp_re, pp_im, abs_neg, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, hr] at this
  have e : on1 l u σ x - (σ : ℂ) * I * on l u σ x = ((-(2 * σ) : ℝ) : ℂ) * I * (cexp (-ray σ x / 2) * ((ray σ x) ^ pp u * (cc l u * J (aa l u) (cc l u - 1) (ray σ x)) + pp u * (ray σ x) ^ (pp u - 1) * J (aa l u) (cc l u) (ray σ x))) := by
    rw [on1, on, HalfTurn.W, HalfTurn.W1]; push_cast; ring
  rw [e, norm_mul, norm_mul, norm_I, mul_one, norm_mul, exp_ray, one_mul, norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_two]
  have p1 : (2 * x) ^ (1 / 2 : ℝ) * (2 * x) ^ (-(3 / 2) : ℝ) = (2 * x)⁻¹ := by rw [← Real.rpow_add r0, show (1 / 2 : ℝ) + -(3 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have p2 : (2 * x) ^ (-(1 / 2) : ℝ) * (2 * x) ^ (-(1 / 2) : ℝ) = (2 * x)⁻¹ := by rw [← Real.rpow_add r0, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have b1 : ‖(ray σ x) ^ pp u * (cc l u * J (aa l u) (cc l u - 1) (ray σ x))‖ ≤ ((2 * x) ^ (1 / 2 : ℝ) * eu) * (‖cc l u‖ * (C1 * (2 * x) ^ (-(3 / 2) : ℝ))) := by rw [norm_mul, norm_mul]; gcongr
  have b2 : ‖pp u * (ray σ x) ^ (pp u - 1) * J (aa l u) (cc l u) (ray σ x)‖ ≤ ‖pp u‖ * ((2 * x) ^ (-(1 / 2) : ℝ) * eu) * (C0 * (2 * x) ^ (-(1 / 2) : ℝ)) := by rw [norm_mul, norm_mul]; gcongr
  have b3 := (norm_add_le _ _).trans (add_le_add b1 b2)
  calc 2 * |σ| * ‖(ray σ x) ^ pp u * (cc l u * J (aa l u) (cc l u - 1) (ray σ x)) + pp u * (ray σ x) ^ (pp u - 1) * J (aa l u) (cc l u) (ray σ x)‖
      ≤ 2 * |σ| * (((2 * x) ^ (1 / 2 : ℝ) * eu) * (‖cc l u‖ * (C1 * (2 * x) ^ (-(3 / 2) : ℝ))) + ‖pp u‖ * ((2 * x) ^ (-(1 / 2) : ℝ) * eu) * (C0 * (2 * x) ^ (-(1 / 2) : ℝ))) := by gcongr
    _ = 2 * |σ| * (eu * (‖cc l u‖ * C1 * ((2 * x) ^ (1 / 2 : ℝ) * (2 * x) ^ (-(3 / 2) : ℝ)) + ‖pp u‖ * C0 * ((2 * x) ^ (-(1 / 2) : ℝ) * (2 * x) ^ (-(1 / 2) : ℝ)))) := by ring
    _ = _ := by rw [p1, p2]; ring

end rays

/-! ## 4. The far end -/

section far
variable {l u σ : ℝ}

/-- **What flows on each ray is known from the edge.** -/
theorem on_flux (l u : ℝ) (hσ : σ ^ 2 = 1) {x : ℝ} (hx : 0 < x) : flux (on l u σ) (on1 l u σ) x = σ * (Real.exp (σ * (Real.pi * l)) * ‖Gamma (aa l u)‖ ^ 2) := by
  have b := on_far l u hσ
  have p := on_pure l u hσ
  have e : ∀ y, flux (on l u σ) (on1 l u σ) y = σ * ‖on l u σ y‖ ^ 2 + (star (on l u σ y) * (on1 l u σ y - (σ : ℂ) * I * on l u σ y)).im := fun y => by
    rw [flux, ← normSq_eq_norm_sq, normSq_apply]
    simp only [star_def, mul_im, mul_re, sub_im, sub_re, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have s : Tendsto (fun y => (star (on l u σ y) * (on1 l u σ y - (σ : ℂ) * I * on l u σ y)).im) atTop (𝓝 0) := by
    have h1 := b.sqrt.mul (tendsto_zero_iff_norm_tendsto_zero.1 p)
    rw [mul_zero] at h1
    refine squeeze_zero_norm (fun y => ?_) h1
    rw [Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg _), ← norm_star (on l u σ y), ← norm_mul]
    exact abs_im_le_norm _
  have h1 := (b.const_mul σ).add s
  rw [add_zero] at h1
  have h2 : Tendsto (fun _ : ℝ => flux (on l u σ) (on1 l u σ) x) atTop (𝓝 (σ * (Real.exp (σ * (Real.pi * l)) * ‖Gamma (aa l u)‖ ^ 2))) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [← e]; exact (on_near l u hσ).flux_kept hy hx
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-- The two sizes far out, for what flows one. -/
def ins (l u : ℝ) : ℝ := Real.exp (Real.pi * (u - l)) * Real.cosh (Real.pi * (l + u)) / (u * Real.sinh (2 * (Real.pi * u)))

def outs (l u : ℝ) : ℝ := Real.exp (-(Real.pi * (u + l))) * Real.cosh (Real.pi * (l - u)) / (u * Real.sinh (2 * (Real.pi * u)))

/-- All in two numbers. -/
theorem ins_outs (l : ℝ) (hu : 0 < u) : let X := Real.exp (Real.pi * l); let Y := Real.exp (Real.pi * u)
    0 < Y ^ 2 - (Y ^ 2)⁻¹ ∧ ins l u = Y / X * (X * Y + (X * Y)⁻¹) / (u * (Y ^ 2 - (Y ^ 2)⁻¹)) ∧ outs l u = (X * Y)⁻¹ * (X / Y + Y / X) / (u * (Y ^ 2 - (Y ^ 2)⁻¹)) := by
  intro X Y
  have X0 : 0 < X := Real.exp_pos _
  have Y0 : 0 < Y := Real.exp_pos _
  have Y1 : 1 < Y := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hu)
  have Y2 : 1 < Y ^ 2 := one_lt_pow₀ Y1 two_ne_zero
  have s1 : Real.sinh (2 * (Real.pi * u)) = (Y ^ 2 - (Y ^ 2)⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg, ← Real.exp_nat_mul]; push_cast; rfl
  have c1 : Real.cosh (Real.pi * (l + u)) = (X * Y + (X * Y)⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg, mul_add, Real.exp_add]
  have c2 : Real.cosh (Real.pi * (l - u)) = (X / Y + Y / X) / 2 := by rw [Real.cosh_eq, Real.exp_neg, mul_sub, Real.exp_sub, inv_div]
  have e1 : Real.exp (Real.pi * (u - l)) = Y / X := by rw [mul_sub, Real.exp_sub]
  have e2 : Real.exp (-(Real.pi * (u + l))) = (X * Y)⁻¹ := by rw [Real.exp_neg, mul_add, Real.exp_add, mul_comm Y X]
  have pos : 0 < Y ^ 2 - (Y ^ 2)⁻¹ := sub_pos.2 ((inv_lt_one_of_one_lt₀ Y2).trans Y2)
  refine ⟨pos, ?_, ?_⟩
  · rw [ins, s1, c1, e1]; have := pos.ne'; field_simp
  · rw [outs, s1, c2, e2]; have := pos.ne'; field_simp

theorem ins_sub_outs (l : ℝ) (hu : 0 < u) : ins l u - outs l u = 1 / u := by
  obtain ⟨pos, h1, h2⟩ := ins_outs l hu
  have X0 := Real.exp_pos (Real.pi * l)
  have Y0 := Real.exp_pos (Real.pi * u)
  rw [h1, h2, ← sub_div, div_eq_div_iff (mul_pos hu pos).ne' hu.ne']
  field_simp
  ring

/-- **The two sizes of the wave of `HalfTurn.lean`.** -/
theorem on_limit (l : ℝ) (hu : 0 < u) : Tendsto (goesIn u (on l u 1) (on1 l u 1)) (𝓝[>] 0) (𝓝 (Real.exp (Real.pi * l) * ‖Gamma (aa l u)‖ ^ 2 * ins l u)) := by
  obtain ⟨pos, hi, -⟩ := ins_outs l hu
  set X := Real.exp (Real.pi * l) with hX
  set Y := Real.exp (Real.pi * u) with hY
  set G := ‖Gamma (aa l u)‖ ^ 2 with hG
  have X0 : 0 < X := Real.exp_pos _
  have Y0 : 0 < Y := Real.exp_pos _
  have s1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have s2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have cv : ∀ {σ v x : ℝ}, σ ^ 2 = 1 → 0 < x → ‖x * on1 l u σ x - pp v * on l u σ x‖ ^ 2 / (4 * u ^ 2 * x) = ‖P l u v (ray σ x)‖ ^ 2 * Real.exp (σ * (Real.pi * v)) / (2 * u ^ 2) := fun {σ v x} hσ hx => by
    rw [part_size hσ hx]
    have := hx.ne'
    have := hu.ne'
    field_simp
    ring
  have ex1 : Real.exp (1 * (Real.pi * u)) = Y := by rw [one_mul]
  have ex2 : Real.exp (1 * (Real.pi * -u)) = Y⁻¹ := by rw [one_mul, mul_neg, Real.exp_neg]
  have ex3 : Real.exp (-1 * (Real.pi * u)) = Y⁻¹ := by rw [neg_one_mul, Real.exp_neg]
  have ex4 : Real.exp (-1 * (Real.pi * -u)) = Y := by rw [mul_neg, neg_mul_neg, one_mul]
  have ex5 : Real.exp (1 * (Real.pi * l)) = X := by rw [one_mul]
  have ex6 : Real.exp (-1 * (Real.pi * l)) = X⁻¹ := by rw [neg_one_mul, Real.exp_neg]
  have eq1 : ∀ x, 0 < x → ‖P l u u (ray 1 x)‖ ^ 2 * Y - ‖P l u (-u) (ray 1 x)‖ ^ 2 * Y⁻¹ = 2 * u * (X * G) := fun x hx => by
    have h1 := on_flux l u s1 hx
    rw [flux_split hu.ne' hx, goesIn, goesOut, cv s1 hx, cv s1 hx, ex1, ex2, ex5, one_mul] at h1
    have := hu.ne'
    field_simp at h1 ⊢
    linarith
  have eq2 : ∀ x, 0 < x → ‖P l u u (ray (-1) x)‖ ^ 2 * Y⁻¹ - ‖P l u (-u) (ray (-1) x)‖ ^ 2 * Y = -(2 * u * (X⁻¹ * G)) := fun x hx => by
    have h1 := on_flux l u s2 hx
    rw [flux_split hu.ne' hx, goesIn, goesOut, cv s2 hx, cv s2 hx, ex3, ex4, ex6] at h1
    have := hu.ne'
    field_simp at h1 ⊢
    linarith
  have df : ∀ {v : ℝ}, v ^ 2 = u ^ 2 → Tendsto (fun x => ‖P l u v (ray (-1) x)‖ ^ 2 - ‖P l u v (ray 1 x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := fun {v} hv => by
    have h1 : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ => 2 * x) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
        rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have : (0 : ℝ) < x := hx
        show (0 : ℝ) < 2 * x
        linarith
    refine ((arc l u hv).comp h1).congr fun x => ?_
    have r1 : ((2 * x : ℝ) : ℂ) * I = ray (-1) x := by rw [ray]; push_cast; ring
    have r2 : -(((2 * x : ℝ) : ℂ) * I) = ray 1 x := by rw [ray]; push_cast; ring
    show ‖P l u v (((2 * x : ℝ) : ℂ) * I)‖ ^ 2 - ‖P l u v (-(((2 * x : ℝ) : ℂ) * I))‖ ^ 2 = _
    rw [r2, r1]
  have d1 := df (v := u) rfl
  have d2 := df (v := -u) (neg_sq u)
  have lim := (((tendsto_const_nhds (x := 2 * u * G * (X * Y + (X * Y)⁻¹))).add (d1.mul_const (Y ^ 2)⁻¹)).sub d2).mul_const (Y / (2 * u ^ 2) / (Y ^ 2 - (Y ^ 2)⁻¹))
  rw [zero_mul, add_zero, sub_zero] at lim
  have e0 : 2 * u * G * (X * Y + (X * Y)⁻¹) * (Y / (2 * u ^ 2) / (Y ^ 2 - (Y ^ 2)⁻¹)) = X * G * ins l u := by
    rw [hi]; have := pos.ne'; have := hu.ne'; field_simp
  rw [e0] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0 : ℝ) < x := hx
  rw [goesIn, cv s1 hx', ex1]
  have h1 := eq1 x hx'
  have h2 := eq2 x hx'
  generalize ‖P l u u (ray 1 x)‖ ^ 2 = A at *
  generalize ‖P l u (-u) (ray 1 x)‖ ^ 2 = B at *
  generalize ‖P l u u (ray (-1) x)‖ ^ 2 = A' at *
  generalize ‖P l u (-u) (ray (-1) x)‖ ^ 2 = B' at *
  have YY : Y * Y⁻¹ = 1 := mul_inv_cancel₀ Y0.ne'
  have key : 2 * u * G * (X * Y + (X * Y)⁻¹) + (A' - A) * (Y ^ 2)⁻¹ - (B' - B) = A * (Y ^ 2 - (Y ^ 2)⁻¹) := by
    rw [mul_inv, ← inv_pow]
    linear_combination (-Y) * h1 + Y⁻¹ * h2 + (-B + B') * YY
  rw [key]
  have hp := pos.ne'
  have hu' := hu.ne'
  generalize Y ^ 2 - (Y ^ 2)⁻¹ = D at hp ⊢
  fsr

/-- **The two sizes far out of every wave that is simple at the edge.** -/
theorem far_end (hu : 0 < u) {φ φ₁ : ℝ → ℂ} (h : Near l u φ φ₁) (pure : Tendsto (fun x => φ₁ x - I * φ x) atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    Tendsto (goesIn u φ φ₁) (𝓝[>] 0) (𝓝 (flux φ φ₁ y * ins l u)) ∧ Tendsto (goesOut u φ φ₁) (𝓝[>] 0) (𝓝 (flux φ φ₁ y * outs l u)) ∧ ((∃ x, 0 < x ∧ φ x ≠ 0) → 0 < flux φ φ₁ y) := by
  have s1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have H : Near l u (on l u 1) (on1 l u 1) := by have := on_near l u s1; rwa [one_mul] at this
  have pr : Tendsto (fun x => on1 l u 1 x - I * on l u 1 x) atTop (𝓝 0) := by have := on_pure l u s1; simpa only [ofReal_one, one_mul] using this
  have far := on_far l u s1
  have G0 : 0 < Real.exp (Real.pi * l) * ‖Gamma (aa l u)‖ ^ 2 := mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos a_re0)) 2)
  have fl : ∀ {x : ℝ}, 0 < x → flux (on l u 1) (on1 l u 1) x = Real.exp (Real.pi * l) * ‖Gamma (aa l u)‖ ^ 2 := fun {x} hx => by have := on_flux l u s1 hx; rwa [one_mul, one_mul] at this
  have nz : ∀ x, 0 < x → on l u 1 x ≠ 0 := fun x hx h0 => by
    have h1 := fl hx
    rw [flux, h0, star_zero, zero_mul, zero_im] at h1
    exact G0.ne h1
  -- the wave is bounded at the edge
  set f := |flux φ φ₁ y| with hf
  have bd : ∀ᶠ x in atTop, ‖φ x‖ ≤ f + 1 := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_zero_iff_norm_tendsto_zero.1 pure).eventually (gt_mem_nhds zero_lt_one)] with x hx hd
    have e : ‖φ x‖ ^ 2 = flux φ φ₁ x - (star (φ x) * (φ₁ x - I * φ x)).im := by
      rw [flux, ← normSq_eq_norm_sq, normSq_apply]
      simp only [star_def, mul_im, mul_re, sub_im, sub_re, conj_re, conj_im, I_re, I_im]
      ring
    have b1 : |(star (φ x) * (φ₁ x - I * φ x)).im| ≤ ‖φ x‖ := by
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_star]
      exact mul_le_of_le_one_right (norm_nonneg _) hd.le
    have b2 : flux φ φ₁ x ≤ f := by rw [h.flux_kept hx hy]; exact le_abs_self _
    have b3 := neg_le_of_abs_le b1
    have f0 : 0 ≤ f := abs_nonneg _
    by_contra hc
    push Not at hc
    nlinarith
  -- so it is a multiple of the one wave
  have zero : ∀ x, 0 < x → φ x * on1 l u 1 x - φ₁ x * on l u 1 x = 0 := by
    have l1 : Tendsto (fun x => φ x * on1 l u 1 x - φ₁ x * on l u 1 x) atTop (𝓝 0) := by
      have e : ∀ x, φ x * on1 l u 1 x - φ₁ x * on l u 1 x = φ x * (on1 l u 1 x - I * on l u 1 x) - (φ₁ x - I * φ x) * on l u 1 x := fun x => by ring
      have t1 : Tendsto (fun x => φ x * (on1 l u 1 x - I * on l u 1 x)) atTop (𝓝 0) := by
        have := (tendsto_zero_iff_norm_tendsto_zero.1 pr).const_mul (f + 1)
        rw [mul_zero] at this
        refine squeeze_zero_norm' ?_ this
        filter_upwards [bd] with x hx
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      have t2 : Tendsto (fun x => (φ₁ x - I * φ x) * on l u 1 x) atTop (𝓝 0) := by
        have := (tendsto_zero_iff_norm_tendsto_zero.1 pure).mul far.sqrt
        rw [zero_mul] at this
        refine squeeze_zero_norm (fun x => ?_) this
        rw [norm_mul, Real.sqrt_sq (norm_nonneg _)]
      have := t1.sub t2
      rw [sub_zero] at this
      exact this.congr fun x => (e x).symm
    intro x hx
    refine tendsto_nhds_unique (tendsto_const_nhds (x := φ x * on1 l u 1 x - φ₁ x * on l u 1 x)) (l1.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with z hz using h.cross H hz hx
  set k := φ 1 / on l u 1 1 with hk
  have mul : ∀ x, 0 < x → φ x = k * on l u 1 x ∧ φ₁ x = k * on1 l u 1 x := fun x hx => by
    have c : φ x / on l u 1 x = k := by
      refine const_pos (f := fun x => φ x / on l u 1 x) (fun x hx => ?_) hx one_pos
      refine ((h.one x hx).div (H.one x hx) (nz x hx)).congr_deriv ?_
      rw [show φ₁ x * on l u 1 x - φ x * on1 l u 1 x = -(φ x * on1 l u 1 x - φ₁ x * on l u 1 x) by ring, zero x hx, neg_zero, zero_div]
    have e1 : φ x = k * on l u 1 x := by rw [← c, div_mul_cancel₀ _ (nz x hx)]
    refine ⟨e1, mul_right_cancel₀ (nz x hx) ?_⟩
    have := zero x hx
    rw [e1] at this
    linear_combination -this
  have fx : ∀ x, 0 < x → flux φ φ₁ x = ‖k‖ ^ 2 * (Real.exp (Real.pi * l) * ‖Gamma (aa l u)‖ ^ 2) := fun x hx => by
    obtain ⟨e1, e2⟩ := mul x hx
    rw [← fl hx, flux, flux, e1, e2, star_mul', ← normSq_eq_norm_sq, normSq_apply]
    simp only [star_def, mul_im, mul_re, conj_re, conj_im]
    ring
  have gi : Tendsto (goesIn u φ φ₁) (𝓝[>] 0) (𝓝 (flux φ φ₁ y * ins l u)) := by
    have h1 := (on_limit l hu).const_mul (‖k‖ ^ 2)
    rw [show ‖k‖ ^ 2 * (Real.exp (Real.pi * l) * ‖Gamma (aa l u)‖ ^ 2 * ins l u) = flux φ φ₁ y * ins l u by rw [fx y hy]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨e1, e2⟩ := mul x hx
    rw [goesIn, goesIn, e1, e2, show (x : ℂ) * (k * on1 l u 1 x) - pp u * (k * on l u 1 x) = k * (x * on1 l u 1 x - pp u * on l u 1 x) by ring, norm_mul, mul_pow, mul_div_assoc]
  refine ⟨gi, ?_, ?_⟩
  · have h1 := gi.sub (tendsto_const_nhds (x := flux φ φ₁ y / u))
    rw [show flux φ φ₁ y * ins l u - flux φ φ₁ y / u = flux φ φ₁ y * outs l u by have := ins_sub_outs l hu; rw [div_eq_mul_one_div, ← this]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    have h2 := flux_split (φ := φ) (φ₁ := φ₁) hu.ne' hx'
    rw [h.flux_kept hx' hy] at h2
    rw [h2]; have := hu.ne'; field_simp; ring
  · rintro ⟨x, hx, hn⟩
    rw [fx y hy]
    have k0 : k ≠ 0 := fun h0 => hn (by rw [(mul x hx).1, h0, zero_mul])
    exact mul_pos (pow_pos (norm_pos_iff.2 k0) 2) G0

/-! ## 5. More comes back than was sent -/

/-- **How many pairs for each wave.** -/
def number (L u : ℝ) : ℝ := (Real.exp (-(2 * (Real.pi * (L - u)))) - Real.exp (-(2 * (Real.pi * (L + u))))) / (1 + Real.exp (-(2 * (Real.pi * (L + u)))))

theorem number_pos (L : ℝ) (hu : 0 < u) : 0 < number L u := by
  have := Real.pi_pos
  exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith))) (by positivity)

theorem ins_number (L : ℝ) (hu : 0 < u) : 0 < outs (-L) u ∧ ins (-L) u = (1 + number L u) * outs (-L) u := by
  obtain ⟨pos, h1, h2⟩ := ins_outs (-L) hu
  have hX : Real.exp (Real.pi * -L) = (Real.exp (Real.pi * L))⁻¹ := by rw [mul_neg, Real.exp_neg]
  have e1 : Real.exp (-(2 * (Real.pi * (L - u)))) = (Real.exp (Real.pi * u) / Real.exp (Real.pi * L)) ^ 2 := by rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-(2 * (Real.pi * (L + u)))) = ((Real.exp (Real.pi * L) * Real.exp (Real.pi * u)) ^ 2)⁻¹ := by rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [hX] at h1 h2
  rw [h1, h2, number, e1, e2]
  have X0 := Real.exp_pos (Real.pi * L)
  have Y0 := Real.exp_pos (Real.pi * u)
  generalize Real.exp (Real.pi * L) = X at *
  generalize Real.exp (Real.pi * u) = Y at *
  refine ⟨by positivity, ?_⟩
  have hp := pos.ne'
  have h3 : (1 : ℝ) + ((X * Y) ^ 2)⁻¹ ≠ 0 := by positivity
  have h5 : (1 : ℝ) + X ^ 2 * Y ^ 2 ≠ 0 := by positivity
  have n1 : Y / X⁻¹ * (X⁻¹ * Y + (X⁻¹ * Y)⁻¹) = X ^ 2 + Y ^ 2 := by fsr
  have n2 : (X⁻¹ * Y)⁻¹ * (X⁻¹ / Y + Y / X⁻¹) = (1 + X ^ 2 * Y ^ 2) / Y ^ 2 := by fsr
  have n3 : 1 + ((Y / X) ^ 2 - ((X * Y) ^ 2)⁻¹) / (1 + ((X * Y) ^ 2)⁻¹) = (X ^ 2 + Y ^ 2) * Y ^ 2 / (1 + X ^ 2 * Y ^ 2) := by
    have e : (1 : ℝ) + ((Y / X) ^ 2 - ((X * Y) ^ 2)⁻¹) / (1 + ((X * Y) ^ 2)⁻¹) = (1 + (Y / X) ^ 2) / (1 + ((X * Y) ^ 2)⁻¹) := by rw [eq_div_iff h3, add_mul, div_mul_cancel₀ _ h3]; ring
    rw [e, div_eq_div_iff h3 h5]
    fsr
  rw [n1, n2, n3]
  fsr

theorem star_pp (v : ℝ) : star (pp v) = pp (-v) := by
  apply Complex.ext
  · rw [star_def, conj_re, pp_re, pp_re]
  · rw [star_def, conj_im, pp_im, pp_im]

/-- **More comes back than was sent.** A wave that the hole pushes out (`−2L/x`) and that only falls in at the edge: what goes out far away is `1 + number L u` times what was sent in. -/
theorem comes_back {L : ℝ} (hu : 0 < u) {φ φ₁ : ℝ → ℂ} (h : Near (-L) u φ φ₁) (falls : Tendsto (fun x => φ₁ x + I * φ x) atTop (𝓝 0)) (some : ∃ x, 0 < x ∧ φ x ≠ 0) :
    ∃ sent : ℝ, 0 < sent ∧ Tendsto (goesIn u φ φ₁) (𝓝[>] 0) (𝓝 sent) ∧ Tendsto (goesOut u φ φ₁) (𝓝[>] 0) (𝓝 ((1 + number L u) * sent)) := by
  have p : Tendsto (fun x => star (φ₁ x) - I * star (φ x)) atTop (𝓝 0) := by
    have := falls.star
    rw [star_zero] at this
    refine this.congr fun x => ?_
    rw [star_add, star_mul', star_def, conj_I]; ring
  obtain ⟨t1, t2, t3⟩ := far_end hu h.conj p one_pos
  obtain ⟨o0, io⟩ := ins_number L hu
  have f0 := t3 (by obtain ⟨x, hx, hn⟩ := some; exact ⟨x, hx, star_ne_zero.2 hn⟩)
  have sw : ∀ v x : ℝ, ‖(x : ℂ) * star (φ₁ x) - pp v * star (φ x)‖ = ‖x * φ₁ x - pp (-v) * φ x‖ := fun v x => by
    rw [← norm_star ((x : ℂ) * φ₁ x - pp (-v) * φ x), star_sub, star_mul', star_mul', star_pp, neg_neg, star_def, conj_ofReal]
  have e1 : goesIn u (fun x => star (φ x)) (fun x => star (φ₁ x)) = goesOut u φ φ₁ := funext fun x => by rw [goesIn, goesOut, sw]
  have e2 : goesOut u (fun x => star (φ x)) (fun x => star (φ₁ x)) = goesIn u φ φ₁ := funext fun x => by rw [goesIn, goesOut, sw, neg_neg]
  rw [e1] at t1
  rw [e2] at t2
  refine ⟨_, mul_pos f0 o0, t2, ?_⟩
  rw [io] at t1
  convert t1 using 2
  ring

end far

end RH.ShrinkingPair.ThroatWave

end

#print axioms RH.ShrinkingPair.ThroatWave.flux_split
#print axioms RH.ShrinkingPair.ThroatWave.on_near
#print axioms RH.ShrinkingPair.ThroatWave.on_flux
#print axioms RH.ShrinkingPair.ThroatWave.on_limit
#print axioms RH.ShrinkingPair.ThroatWave.far_end
#print axioms RH.ShrinkingPair.ThroatWave.comes_back
