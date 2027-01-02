import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Gamma

/-!
# A wave near a charged hole, followed half-way round

Tom, 2027-01-02: "Yes, go", to the rate at which pairs form in a charged hole's own field. Near the edge of a hole with as much charge as mass the waves of a charged particle solve

`φ'' + (1 + 2l/x + (1/4 + u²)/x²) φ = 0`,

with `x` large at the edge and small far out (`ThroatWave.lean`, `Throat.lean`). Here is one solution, as a function of a complex distance `ζ`, on the half-plane to the right.

* `J a c`: the integral `∫ s^(a−1) e^(−s) (ζ + s)^c ds`; its slope, and its equation (`J_deriv`, `J_eq`).
* **`W_deriv`, `W1_deriv`**: `W = e^(−ζ/2) ζ^(1/2 − iu) J` solves `W'' = (1/4 − il/ζ − (1/4 + u²)/ζ²) W`. On `ζ = −2ix` and on `ζ = 2ix` that is the wave with `l` and the wave with `−l`.
* `P`: how much of each of the two far waves `ζ^(1/2 ± iu)` is in it. **`arc`**: near `ζ = 0` it is the same at both ends of a half-turn, up to something that dies.

**Why this way.** The two ends of the half-turn are two waves that one can follow to the edge, where each is simple. What they have in common at the far end settles both. No value of `Γ` is needed.

**Triviality check.** `W` is Whittaker's function, the integral Tricomi's. New in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.HalfTurn

open Complex MeasureTheory Set Filter Topology
open RH.GravityLaw.Bogoliubov (integrableOn_rpow_exp)

/-! ## 1. Distances in the half-plane -/

theorem norm_add_ge {ζ : ℂ} (h : 0 ≤ ζ.re) {s : ℝ} (hs : 0 ≤ s) : ‖ζ‖ ≤ ‖ζ + s‖ ∧ s ≤ ‖ζ + s‖ := by
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
    nlinarith
  · have h1 := (le_abs_self _).trans (abs_re_le_norm (ζ + s))
    rw [add_re, ofReal_re] at h1
    linarith

/-- Near a place of the half-plane one does not meet the cut. -/
theorem slit_near {w η : ℂ} (hw : 0 ≤ w.re) (h : ‖η‖ < ‖w‖) : w + η ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [add_re] at h1
  rw [add_im] at h2
  have h3 : ‖w‖ ^ 2 ≤ ‖η‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    have : w.im = -η.im := by linarith
    rw [this]; nlinarith
  exact absurd (le_of_sq_le_sq h3 (norm_nonneg _)) (not_le.2 h)

theorem slit {ζ : ℂ} (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : ζ ∈ slitPlane := by
  have := slit_near (w := ζ) (η := 0) h (by rw [norm_zero]; exact norm_pos_iff.2 h0)
  rwa [add_zero] at this

/-- The size of a power. -/
theorem pow_le {z c : ℂ} (hz : z ≠ 0) : ‖z ^ c‖ ≤ ‖z‖ ^ c.re * Real.exp (Real.pi * |c.im|) := by
  rw [norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 := abs_arg_le_pi z
  have h2 : |-(arg z * c.im)| ≤ Real.pi * |c.im| := by rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  exact (le_abs_self _).trans h2

/-- The same with the distance from below, for a power that falls. -/
theorem pow_le_of {z c : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖) (hc : c.re ≤ 0) : ‖z ^ c‖ ≤ r ^ c.re * Real.exp (Real.pi * |c.im|) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hr.trans_le hz)
  exact (pow_le hz0).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hz hc) (Real.exp_pos _).le)

/-! ## 2. The integral -/

/-- `∫ s^(a−1) e^(−s) (ζ + s)^c ds` over `s > 0`. -/
def J (a c ζ : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ c)

theorem J_meas (a c ζ : ℂ) : Measurable fun s : ℝ => (s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ c) := by fun_prop

theorem J_norm (a c ζ : ℂ) {s : ℝ} (hs : 0 < s) : ‖(s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ c)‖ = s ^ (a.re - 1) * Real.exp (-(1 * s)) * ‖(ζ + s) ^ c‖ := by
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, Complex.norm_exp, sub_re, one_re, neg_re, ofReal_re, one_mul, mul_assoc]

section half
variable {a c ζ : ℂ}

theorem J_int (ha : 0 < a.re) (hc : c.re ≤ 0) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : IntegrableOn (fun s : ℝ => (s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ c)) (Ioi 0) := by
  have n0 : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  refine ((integrableOn_rpow_exp (s := a.re - 1) (by linarith) one_pos).mul_const (‖ζ‖ ^ c.re * Real.exp (Real.pi * |c.im|))).mono' (J_meas a c ζ).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
  have hs' : (0 : ℝ) < s := hs
  rw [J_norm a c ζ hs']
  exact mul_le_mul_of_nonneg_left (pow_le_of n0 (norm_add_ge h hs'.le).1 hc) (by positivity)

/-- Its slope. -/
theorem J_deriv (ha : 0 < a.re) (hc : c.re ≤ 0) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : HasDerivAt (J a c) (c * J a (c - 1) ζ) ζ := by
  have n0 : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  have n2 : 0 < ‖ζ‖ / 2 := half_pos n0
  have near : ∀ {s : ℝ}, 0 < s → ∀ {z : ℂ}, z ∈ Metric.ball ζ (‖ζ‖ / 2) → z + s ∈ slitPlane ∧ ‖ζ‖ / 2 ≤ ‖z + s‖ := fun {s} hs {z} hz => by
    have h1 : ‖z - ζ‖ < ‖ζ‖ / 2 := by rwa [← dist_eq_norm]
    have h2 := (norm_add_ge h hs.le).1
    have e : z + s = (ζ + s) + (z - ζ) := by ring
    constructor
    · rw [e]
      exact slit_near (by rw [add_re, ofReal_re]; linarith) (by linarith)
    · have h3 := norm_sub_le_norm_add (ζ + s) (z - ζ)
      rw [← e] at h3; linarith
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun (z : ℂ) (s : ℝ) => (s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (z + s) ^ c)) (x₀ := ζ)
    (F' := fun (z : ℂ) (s : ℝ) => (s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (c * (z + s) ^ (c - 1))))
    (bound := fun s : ℝ => s ^ (a.re - 1) * Real.exp (-(1 * s)) * (‖c‖ * ((‖ζ‖ / 2) ^ (c - 1).re * Real.exp (Real.pi * |(c - 1).im|)))) (Metric.ball_mem_nhds ζ n2)
    (Eventually.of_forall fun z => (J_meas a c z).aestronglyMeasurable) (J_int ha hc h h0) ?_ ?_ ?_ ?_).2
  · refine key.congr_deriv ?_
    rw [J, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs z hz
    have hs' : (0 : ℝ) < s := hs
    have e : (s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (c * (z + s) ^ (c - 1))) = c * ((s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (z + s) ^ (c - 1))) := by ring
    rw [e, norm_mul, J_norm a (c - 1) z hs']
    have h1 := pow_le_of (c := c - 1) n2 (near hs' hz).2 (by rw [sub_re, one_re]; linarith)
    calc ‖c‖ * (s ^ (a.re - 1) * Real.exp (-(1 * s)) * ‖(z + s) ^ (c - 1)‖) ≤ ‖c‖ * (s ^ (a.re - 1) * Real.exp (-(1 * s)) * ((‖ζ‖ / 2) ^ (c - 1).re * Real.exp (Real.pi * |(c - 1).im|))) := by gcongr
      _ = _ := by ring
  · exact (integrableOn_rpow_exp (s := a.re - 1) (by linarith) one_pos).mul_const _
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs z hz
    have h1 := ((hasDerivAt_id z).add_const (s : ℂ)).cpow_const (c := c) (near hs hz).1
    exact ((h1.congr_deriv (by rw [mul_one]; rfl)).const_mul _).const_mul _

/-- One factor taken out. -/
theorem J_shift (ha : 0 < a.re) (hc : c.re ≤ 0) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : J a c ζ = ζ * J a (c - 1) ζ + J (a + 1) (c - 1) ζ := by
  have hc' : (c - 1).re ≤ 0 := by rw [sub_re, one_re]; linarith
  have i1 := (J_int ha hc' h h0).const_mul ζ
  have i2 := J_int (a := a + 1) (by rw [add_re, one_re]; linarith) hc' h h0
  rw [J, J, J, ← integral_const_mul, ← integral_add i1 i2]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hs)
  have hz : ζ + s ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 h0).trans_le (norm_add_ge h (le_of_lt hs)).1)
  have e1 : (ζ + s) ^ c = (ζ + s) ^ (c - 1) * (ζ + s) := by rw [cpow_sub _ _ hz, cpow_one, div_mul_cancel₀ _ hz]
  have e2 : (s : ℂ) ^ (a + 1 - 1) = (s : ℂ) ^ (a - 1) * s := by rw [show a + 1 - 1 = (a - 1) + 1 by ring, cpow_add _ _ hs', cpow_one]
  show (s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ c) = ζ * ((s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ (c - 1))) + (s : ℂ) ^ (a + 1 - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ (c - 1))
  rw [e1, e2]; ring

/-- By parts. -/
theorem J_parts (ha : 0 < a.re) (hc : c.re ≤ 0) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : J (a + 1) c ζ = a * J a c ζ + c * J (a + 1) (c - 1) ζ := by
  have n0 : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  have hc' : (c - 1).re ≤ 0 := by rw [sub_re, one_re]; linarith
  have ha' : 0 < (a + 1).re := by rw [add_re, one_re]; linarith
  have a0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  have i0 := (J_int ha hc h h0).const_mul a
  have i1 := J_int ha' hc h h0
  have i2 := (J_int ha' hc' h h0).const_mul c
  have i01 : IntegrableOn (fun s : ℝ => a * ((s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ c)) + c * ((s : ℂ) ^ (a + 1 - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ (c - 1)))) (Ioi 0) := i0.add i2
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => (s : ℂ) ^ a * (cexp (-(s : ℂ)) * (ζ + s) ^ c))
      (a * ((s : ℂ) ^ (a - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ c)) + c * ((s : ℂ) ^ (a + 1 - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ (c - 1))) - (s : ℂ) ^ (a + 1 - 1) * (cexp (-(s : ℂ)) * (ζ + s) ^ c)) s := fun s hs => by
    have hs' : (0 : ℝ) < s := hs
    have hsl : ζ + s ∈ slitPlane := slit (by rw [add_re, ofReal_re]; linarith) (norm_pos_iff.1 (n0.trans_le (norm_add_ge h hs'.le).1))
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ a) (a * (s : ℂ) ^ (a - 1)) s := by
      have := (((hasDerivAt_id (s : ℂ)).cpow_const (c := a) (Or.inl (by simpa using hs'))).comp_ofReal)
      simpa using this
    have h4 : HasDerivAt (fun s : ℝ => cexp (-(s : ℂ))) (cexp (-(s : ℂ)) * (-1)) s := h2.neg.cexp
    have h5 : HasDerivAt (fun s : ℝ => (ζ + s) ^ c) (c * (ζ + s) ^ (c - 1)) s := by
      have h6 := ((hasDerivAt_id (s : ℂ)).const_add ζ).cpow_const (c := c) (show ζ + id (s : ℂ) ∈ slitPlane from hsl)
      have := h6.comp_ofReal
      simpa using this
    have h45 : HasDerivAt (fun s : ℝ => cexp (-(s : ℂ)) * (ζ + s) ^ c) (cexp (-(s : ℂ)) * (-1) * (ζ + s) ^ c + cexp (-(s : ℂ)) * (c * (ζ + s) ^ (c - 1))) s := h4.mul h5
    refine (h3.mul h45).congr_deriv ?_
    rw [add_sub_cancel_right]; ring
  have hcw : ContinuousWithinAt (fun s : ℝ => (s : ℂ) ^ a * (cexp (-(s : ℂ)) * (ζ + s) ^ c)) (Ici 0) 0 := by
    have h1 : Continuous fun s : ℝ => (s : ℂ) ^ a := continuous_ofReal_cpow_const ha
    have h2 : Continuous fun s : ℝ => cexp (-(s : ℂ)) := by fun_prop
    have h3 : ContinuousAt (fun s : ℝ => (ζ + s) ^ c) 0 := by
      refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
      rw [ofReal_zero, add_zero]; exact slit h h0
    exact (h1.continuousAt.mul (h2.continuousAt.mul h3)).continuousWithinAt
  have hl : Tendsto (fun s : ℝ => (s : ℂ) ^ a * (cexp (-(s : ℂ)) * (ζ + s) ^ c)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re 1 one_pos).mul_const (‖ζ‖ ^ c.re * Real.exp (Real.pi * |c.im|))
    rw [zero_mul] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h2 := J_norm (a + 1) c ζ hs
    rw [add_sub_cancel_right, add_re, one_re, add_sub_cancel_right] at h2
    rw [h2, show -1 * s = -(1 * s) by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_of n0 (norm_add_ge h hs.le).1 hc) (by positivity)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hcw hd (i01.sub i1) hl
  rw [ofReal_zero, zero_cpow a0, zero_mul, sub_zero, integral_sub i01 i1, integral_add i0 i2, integral_const_mul, integral_const_mul] at hI
  exact (sub_eq_zero.1 hI).symm

/-- **The equation of the integral.** -/
theorem J_eq (ha : 0 < a.re) (hc : c.re ≤ 0) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) :
    J a c ζ - ζ * J a (c - 1) ζ = a * J a (c - 1) ζ + (c - 1) * (J a (c - 1) ζ - ζ * J a (c - 1 - 1) ζ) := by
  have hc' : (c - 1).re ≤ 0 := by rw [sub_re, one_re]; linarith
  have e1 := J_shift ha hc h h0
  have e2 := J_shift ha hc' h h0
  have e3 := J_parts ha hc' h h0
  linear_combination e1 + e3 - (c - 1) * e2

/-- How large it is, near and far. -/
theorem J_le {κ τ : ℝ} (ha : a.re = 1 / 2) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hτ2 : τ < 1 / 2) (hc : c.re = -κ - τ) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) :
    ‖J a c ζ‖ ≤ Real.exp (Real.pi * |c.im|) * (∫ s in Ioi (0 : ℝ), s ^ ((1 / 2 - τ) - 1) * Real.exp (-(1 * s))) * ‖ζ‖ ^ (-κ) := by
  have n0 : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  have i0 := (integrableOn_rpow_exp (s := (1 / 2 - τ) - 1) (by linarith) one_pos).const_mul (Real.exp (Real.pi * |c.im|) * ‖ζ‖ ^ (-κ))
  have e : Real.exp (Real.pi * |c.im|) * (∫ s in Ioi (0 : ℝ), s ^ ((1 / 2 - τ) - 1) * Real.exp (-(1 * s))) * ‖ζ‖ ^ (-κ) = ∫ s in Ioi (0 : ℝ), Real.exp (Real.pi * |c.im|) * ‖ζ‖ ^ (-κ) * (s ^ ((1 / 2 - τ) - 1) * Real.exp (-(1 * s))) := by
    rw [integral_const_mul]; ring
  rw [e]
  refine norm_integral_le_of_norm_le i0 ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
  have hs' : (0 : ℝ) < s := hs
  obtain ⟨g1, g2⟩ := norm_add_ge h hs'.le
  have n1 : 0 < ‖ζ + s‖ := n0.trans_le g1
  have b1 := pow_le (z := ζ + s) (c := c) (norm_pos_iff.1 n1)
  have b2 : ‖ζ + s‖ ^ c.re ≤ ‖ζ‖ ^ (-κ) * s ^ (-τ) := by
    rw [hc, sub_eq_add_neg, Real.rpow_add n1]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos n0 g1 (by linarith)) (Real.rpow_le_rpow_of_nonpos hs' g2 (by linarith)) (Real.rpow_nonneg n1.le _) (Real.rpow_nonneg n0.le _)
  rw [J_norm a c ζ hs', ha]
  have e2 : s ^ ((1 / 2 - τ) - 1) = s ^ ((1 / 2 : ℝ) - 1) * s ^ (-τ) := by rw [← Real.rpow_add hs']; congr 1; ring
  rw [e2]
  have b3 := b1.trans (mul_le_mul_of_nonneg_right b2 (Real.exp_pos _).le)
  calc s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * s)) * ‖(ζ + s) ^ c‖ ≤ s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * s)) * (‖ζ‖ ^ (-κ) * s ^ (-τ) * Real.exp (Real.pi * |c.im|)) := mul_le_mul_of_nonneg_left b3 (by positivity)
    _ = _ := by ring

end half

/-! ## 3. The wave -/

section wave
variable (l u : ℝ)

def aa : ℂ := 1 / 2 + ((u - l : ℝ) : ℂ) * I

def cc : ℂ := -1 / 2 + ((u + l : ℝ) : ℂ) * I

/-- The power `1/2 − iv`. -/
def pp (v : ℝ) : ℂ := 1 / 2 - (v : ℂ) * I

theorem aa_re : (aa l u).re = 1 / 2 := by rw [aa, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]; norm_num

theorem cc_re : (cc l u).re = -1 / 2 := by rw [cc, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]; norm_num

theorem pp_re (v : ℝ) : (pp v).re = 1 / 2 := by rw [pp, sub_re, re_ofReal_mul, I_re, mul_zero, sub_zero]; norm_num

theorem pp_im (v : ℝ) : (pp v).im = -v := by rw [pp, sub_im, im_ofReal_mul, I_im, mul_one]; norm_num

/-- **The wave.** -/
def W (ζ : ℂ) : ℂ := cexp (-ζ / 2) * (ζ ^ pp u * J (aa l u) (cc l u) ζ)

/-- Its slope. -/
def W1 (ζ : ℂ) : ℂ := cexp (-ζ / 2) * (ζ ^ pp u * (cc l u * J (aa l u) (cc l u - 1) ζ - J (aa l u) (cc l u) ζ / 2) + pp u * ζ ^ (pp u - 1) * J (aa l u) (cc l u) ζ)

variable {l u} {ζ : ℂ}

theorem c_re0 : (cc l u).re ≤ 0 ∧ (cc l u - 1).re ≤ 0 := by
  have := cc_re l u
  constructor
  · rw [this]; norm_num
  · rw [sub_re, one_re, this]; norm_num

theorem a_re0 : 0 < (aa l u).re := by rw [aa_re]; norm_num

theorem exp_half (ζ : ℂ) : HasDerivAt (fun ζ : ℂ => cexp (-ζ / 2)) (cexp (-ζ / 2) * (-1 / 2)) ζ := ((hasDerivAt_id ζ).neg.div_const 2).cexp

theorem W_deriv (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : HasDerivAt (W l u) (W1 l u ζ) ζ := by
  have d1 := (hasDerivAt_id ζ).cpow_const (c := pp u) (slit h h0)
  have d2 := J_deriv (a_re0 (l := l) (u := u)) (c_re0 (l := l) (u := u)).1 h h0
  refine ((exp_half ζ).mul (d1.mul d2)).congr_deriv ?_
  rw [W1]
  simp only [id, Pi.mul_apply]
  ring

/-- **The equation of the wave.** -/
theorem W1_deriv (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : HasDerivAt (W1 l u) ((1 / 4 - I * l / ζ - (1 / 4 + (u : ℂ) ^ 2) / ζ ^ 2) * W l u ζ) ζ := by
  have d1 := (hasDerivAt_id ζ).cpow_const (c := pp u) (slit h h0)
  have d1' := (hasDerivAt_id ζ).cpow_const (c := pp u - 1) (slit h h0)
  have d2 := J_deriv (a_re0 (l := l) (u := u)) (c_re0 (l := l) (u := u)).1 h h0
  have d3 := J_deriv (a_re0 (l := l) (u := u)) (c_re0 (l := l) (u := u)).2 h h0
  refine ((exp_half ζ).mul ((d1.mul ((d3.const_mul (cc l u)).sub (d2.div_const 2))).add ((d1'.const_mul (pp u)).mul d2))).congr_deriv ?_
  have hE := J_eq (a_re0 (l := l) (u := u)) (c_re0 (l := l) (u := u)).1 h h0
  have e1 : ζ ^ (pp u - 1) = ζ ^ pp u * ζ⁻¹ := by rw [cpow_sub _ _ h0, cpow_one, div_eq_mul_inv]
  have e2 : ζ ^ (pp u - 1 - 1) = ζ ^ pp u * ζ⁻¹ * ζ⁻¹ := by rw [cpow_sub _ _ h0, cpow_one, e1, div_eq_mul_inv]
  have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
  have hac : aa l u + cc l u = 1 - 2 * pp u := by rw [aa, cc, pp]; push_cast; ring
  have hcp : cc l u = I * l - pp u := by rw [cc, pp]; push_cast; ring
  have hpp : pp u * (pp u - 1) = -(1 / 4 + (u : ℂ) ^ 2) := by rw [pp]; linear_combination (u : ℂ) ^ 2 * I_sq
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id, mul_one, W, e1, e2, div_eq_mul_inv, ← inv_pow]
  generalize ζ ^ pp u = Z
  generalize cexp (-ζ * 2⁻¹) = E
  generalize J (aa l u) (cc l u) ζ = J0 at hE ⊢
  generalize J (aa l u) (cc l u - 1) ζ = J1 at hE ⊢
  generalize J (aa l u) (cc l u - 1 - 1) ζ = J2 at hE ⊢
  generalize ζ⁻¹ = z at hz ⊢
  generalize aa l u = a at *
  generalize cc l u = c at *
  generalize pp u = p at *
  linear_combination (E * Z * c * z) * hE + (E * Z * c * J1 * z) * hac + (E * Z * (c * J1 - c * (c - 1) * J2)) * hz - (E * Z * J0 * z) * hcp + (E * Z * J0 * z ^ 2) * hpp

/-! ## 4. The two far waves in it -/

/-- How much of the far wave `ζ^(1/2 + iv)` is in it, for `v = u` and for `v = −u`, without a constant. -/
def P (l u v : ℝ) (ζ : ℂ) : ℂ := ζ ^ (-(1 / 2) - (v : ℂ) * I) * (ζ * W1 l u ζ - pp v * W l u ζ)

theorem P_deriv {v : ℝ} (hv : v ^ 2 = u ^ 2) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : HasDerivAt (P l u v) (ζ ^ (-(1 / 2) - (v : ℂ) * I) * ((ζ / 4 - I * l) * W l u ζ)) ζ := by
  have d0 := (hasDerivAt_id ζ).cpow_const (c := -(1 / 2) - (v : ℂ) * I) (slit h h0)
  have d1 := ((hasDerivAt_id ζ).mul (W1_deriv (l := l) (u := u) h h0)).sub ((W_deriv (l := l) (u := u) h h0).const_mul (pp v))
  refine (d0.mul d1).congr_deriv ?_
  have e1 : ζ ^ (-(1 / 2) - (v : ℂ) * I - 1) = ζ ^ (-(1 / 2) - (v : ℂ) * I) * ζ⁻¹ := by rw [cpow_sub _ _ h0, cpow_one, div_eq_mul_inv]
  have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
  have hv' : (v : ℂ) ^ 2 = (u : ℂ) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hv
  simp only [Pi.mul_apply, Pi.sub_apply, id, mul_one, one_mul, e1, pp]
  generalize ζ ^ (-(1 / 2) - (v : ℂ) * I) = Z
  simp only [div_eq_mul_inv, ← inv_pow]
  generalize W1 l u ζ = w1
  generalize W l u ζ = w
  generalize ζ⁻¹ = z at hz ⊢
  linear_combination (Z * (-(1 / 2) - (v : ℂ) * I) * w1 - Z * I * l * w - Z * (1 / 4 + (u : ℂ) ^ 2) * w * z) * hz + (Z * z * w * (-(v : ℂ) ^ 2)) * I_sq + (Z * z * w) * hv'

/-- Near the far end it grows slowly. -/
theorem small (l u v : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ 0 → ‖ζ‖ ≤ 1 → ‖P l u v ζ‖ ≤ C * ‖ζ‖ ^ (-(1 / 4) : ℝ) ∧ ‖ζ ^ (-(1 / 2) - (v : ℂ) * I) * ((ζ / 4 - I * l) * W l u ζ)‖ ≤ C * ‖ζ‖ ^ (-(1 / 4) : ℝ) := by
  set K := ∫ s in Ioi (0 : ℝ), s ^ ((1 / 2 - 1 / 4 : ℝ) - 1) * Real.exp (-(1 * s)) with hK
  have K0 : 0 ≤ K := integral_nonneg_of_ae (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs; exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)
  set C0 := Real.exp (Real.pi * |(cc l u).im|) * K with hC0
  set C1 := Real.exp (Real.pi * |(cc l u - 1).im|) * K with hC1
  have C00 : 0 ≤ C0 := by positivity
  have C10 : 0 ≤ C1 := by positivity
  set eu := Real.exp (Real.pi * |u|) with heu
  set ev := Real.exp (Real.pi * |v|) with hev
  have eu0 : 0 < eu := Real.exp_pos _
  have ev0 : 0 < ev := Real.exp_pos _
  set D := eu * (‖cc l u‖ * C1 + C0 + ‖pp u‖ * C0) with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨ev * (D + ‖pp v‖ * (eu * C0)) + ev * ((1 + |l|) * (eu * C0)), by positivity, fun ζ h h0 h1 => ?_⟩
  have r0 : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  set q := ‖ζ‖ ^ (1 / 4 : ℝ) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos r0 _
  have q1 : q ≤ 1 := Real.rpow_le_one r0.le h1 (by norm_num)
  have pw : ∀ (t : ℝ) (n : ℕ), t = (n : ℝ) / 4 → ‖ζ‖ ^ t = q ^ n := fun t n ht => by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul r0.le, ht]; congr 1; ring
  have r4 : ‖ζ‖ = q ^ 4 := by have := pw 1 4 (by norm_num); rwa [Real.rpow_one] at this
  have r2 : ‖ζ‖ ^ (1 / 2 : ℝ) = q ^ 2 := pw _ 2 (by norm_num)
  have m1 : ‖ζ‖ ^ (-(1 / 4) : ℝ) = q⁻¹ := by rw [Real.rpow_neg r0.le]
  have m2 : ‖ζ‖ ^ (-(1 / 2) : ℝ) = (q ^ 2)⁻¹ := by rw [Real.rpow_neg r0.le, r2]
  have m5 : ‖ζ‖ ^ (-(5 / 4) : ℝ) = (q ^ 5)⁻¹ := by rw [Real.rpow_neg r0.le, pw (5 / 4) 5 (by norm_num)]
  have cr := cc_re l u
  have j0 : ‖J (aa l u) (cc l u) ζ‖ ≤ C0 * q⁻¹ := by
    have := J_le (κ := 1 / 4) (τ := 1 / 4) (aa_re l u) (by norm_num) (by norm_num) (by norm_num) (c := cc l u) (by rw [cr]; norm_num) h h0
    rwa [m1] at this
  have j1 : ‖J (aa l u) (cc l u - 1) ζ‖ ≤ C1 * (q ^ 5)⁻¹ := by
    have := J_le (κ := 5 / 4) (τ := 1 / 4) (aa_re l u) (by norm_num) (by norm_num) (by norm_num) (c := cc l u - 1) (by rw [sub_re, one_re, cr]; norm_num) h h0
    rwa [m5] at this
  have ex : ‖cexp (-ζ / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-ζ / 2).re = -ζ.re / 2 := by rw [show -ζ / 2 = (((1 / 2 : ℝ)) : ℂ) * (-ζ) by push_cast; ring, re_ofReal_mul, neg_re]; ring
    rw [this]; linarith
  have z1 : ‖ζ ^ pp u‖ ≤ q ^ 2 * eu := by
    have := pow_le (z := ζ) (c := pp u) h0
    rwa [pp_re, pp_im, abs_neg, r2] at this
  have z2 : ‖ζ ^ (pp u - 1)‖ ≤ (q ^ 2)⁻¹ * eu := by
    have := pow_le (z := ζ) (c := pp u - 1) h0
    rw [sub_re, sub_im, one_re, one_im, sub_zero, pp_re, pp_im, abs_neg, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, m2] at this
    exact this
  have z3 : ‖ζ ^ (-(1 / 2) - (v : ℂ) * I)‖ ≤ (q ^ 2)⁻¹ * ev := by
    have := pow_le (z := ζ) (c := -(1 / 2) - (v : ℂ) * I) h0
    have a1 : (-(1 / 2) - (v : ℂ) * I).re = -(1 / 2) := by rw [sub_re, re_ofReal_mul, I_re, mul_zero, sub_zero]; norm_num
    have a2 : (-(1 / 2) - (v : ℂ) * I).im = -v := by rw [sub_im, im_ofReal_mul, I_im, mul_one]; norm_num
    rwa [a1, a2, abs_neg, m2] at this
  have w0 : ‖W l u ζ‖ ≤ eu * C0 * q := by
    rw [W, norm_mul, norm_mul]
    calc ‖cexp (-ζ / 2)‖ * (‖ζ ^ pp u‖ * ‖J (aa l u) (cc l u) ζ‖) ≤ 1 * ((q ^ 2 * eu) * (C0 * q⁻¹)) := by gcongr
      _ = eu * C0 * q := by field_simp
  have w1 : ‖ζ * W1 l u ζ‖ ≤ D * q := by
    rw [W1, norm_mul, norm_mul]
    have b1 : ‖ζ ^ pp u * (cc l u * J (aa l u) (cc l u - 1) ζ - J (aa l u) (cc l u) ζ / 2)‖ ≤ (q ^ 2 * eu) * (‖cc l u‖ * (C1 * (q ^ 5)⁻¹) + C0 * q⁻¹) := by
      rw [norm_mul]
      refine mul_le_mul z1 ?_ (norm_nonneg _) (by positivity)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_div, Complex.norm_two]
      have : ‖J (aa l u) (cc l u) ζ‖ / 2 ≤ C0 * q⁻¹ := by have := norm_nonneg (J (aa l u) (cc l u) ζ); linarith
      exact add_le_add (mul_le_mul_of_nonneg_left j1 (norm_nonneg _)) this
    have b2 : ‖pp u * ζ ^ (pp u - 1) * J (aa l u) (cc l u) ζ‖ ≤ ‖pp u‖ * ((q ^ 2)⁻¹ * eu) * (C0 * q⁻¹) := by
      rw [norm_mul, norm_mul]; gcongr
    have b3 := (norm_add_le _ _).trans (add_le_add b1 b2)
    calc ‖ζ‖ * (‖cexp (-ζ / 2)‖ * ‖ζ ^ pp u * (cc l u * J (aa l u) (cc l u - 1) ζ - J (aa l u) (cc l u) ζ / 2) + pp u * ζ ^ (pp u - 1) * J (aa l u) (cc l u) ζ‖)
        ≤ q ^ 4 * (1 * ((q ^ 2 * eu) * (‖cc l u‖ * (C1 * (q ^ 5)⁻¹) + C0 * q⁻¹) + ‖pp u‖ * ((q ^ 2)⁻¹ * eu) * (C0 * q⁻¹))) := by rw [← r4]; gcongr
      _ = eu * (‖cc l u‖ * C1 + C0 * q ^ 4 + ‖pp u‖ * C0) * q := by field_simp
      _ ≤ D * q := by
        rw [hD]
        have : C0 * q ^ 4 ≤ C0 := mul_le_of_le_one_right C00 (pow_le_one₀ q0.le q1)
        gcongr
  rw [m1]
  constructor
  · rw [P, norm_mul]
    have b1 : ‖ζ * W1 l u ζ - pp v * W l u ζ‖ ≤ (D + ‖pp v‖ * (eu * C0)) * q := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul (pp v)]
      have := mul_le_mul_of_nonneg_left w0 (norm_nonneg (pp v))
      nlinarith
    calc ‖ζ ^ (-(1 / 2) - (v : ℂ) * I)‖ * ‖ζ * W1 l u ζ - pp v * W l u ζ‖ ≤ ((q ^ 2)⁻¹ * ev) * ((D + ‖pp v‖ * (eu * C0)) * q) := mul_le_mul z3 b1 (norm_nonneg _) (by positivity)
      _ = ev * (D + ‖pp v‖ * (eu * C0)) * q⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [norm_mul, norm_mul]
    have b1 : ‖ζ / 4 - I * l‖ ≤ 1 + |l| := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
      · rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    calc ‖ζ ^ (-(1 / 2) - (v : ℂ) * I)‖ * (‖ζ / 4 - I * l‖ * ‖W l u ζ‖) ≤ ((q ^ 2)⁻¹ * ev) * ((1 + |l|) * (eu * C0 * q)) := by gcongr
      _ = ev * ((1 + |l|) * (eu * C0)) * q⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- **Half-way round, near the far end, nothing changes**: the sizes at `−ir` and at `ir` differ by something that dies with `r`. -/
theorem arc (l u : ℝ) {v : ℝ} (hv : v ^ 2 = u ^ 2) : Tendsto (fun r : ℝ => ‖P l u v (r * I)‖ ^ 2 - ‖P l u v (-(r * I))‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := small l u v
  have bd : ∀ r : ℝ, 0 < r → r ≤ 1 → |‖P l u v (r * I)‖ ^ 2 - ‖P l u v (-(r * I))‖ ^ 2| ≤ 2 * Real.pi * C ^ 2 * r ^ (1 / 2 : ℝ) := fun r hr hr1 => by
    set g : ℝ → ℂ := fun θ => r * cexp (θ * I) with hg
    have gn : ∀ θ, ‖g θ‖ = r := fun θ => by rw [hg]; show ‖(r : ℂ) * cexp (θ * I)‖ = r; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
    have gz : ∀ θ, g θ ≠ 0 := fun θ => norm_pos_iff.1 (by rw [gn]; exact hr)
    have gr : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ (g θ).re := fun θ hθ => by
      show 0 ≤ ((r : ℂ) * cexp (θ * I)).re
      rw [re_ofReal_mul, exp_ofReal_mul_I_re]
      exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc hθ)
    have gd : ∀ θ, HasDerivAt g (g θ * I) θ := fun θ => by
      have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
      exact ((h2.mul_const I).cexp.const_mul (r : ℂ)).congr_deriv (by show _ = (r : ℂ) * cexp (θ * I) * I; ring)
    have hd : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), HasDerivWithinAt (fun θ => P l u v (g θ)) ((g θ) ^ (-(1 / 2) - (v : ℂ) * I) * ((g θ / 4 - I * l) * W l u (g θ)) * (g θ * I)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) θ := fun θ hθ =>
      ((P_deriv hv (gr θ hθ) (gz θ)).comp θ (gd θ)).hasDerivWithinAt
    have hb : ∀ θ ∈ Ico (-(Real.pi / 2)) (Real.pi / 2), ‖(g θ) ^ (-(1 / 2) - (v : ℂ) * I) * ((g θ / 4 - I * l) * W l u (g θ)) * (g θ * I)‖ ≤ C * r ^ (-(1 / 4) : ℝ) * r := fun θ hθ => by
      have h1 := (hC (g θ) (gr θ ⟨hθ.1, hθ.2.le⟩) (gz θ) (by rw [gn]; exact hr1)).2
      rw [gn] at h1
      rw [norm_mul, norm_mul (g θ), norm_I, mul_one, gn]
      exact mul_le_mul_of_nonneg_right h1 hr.le
    have pi0 := Real.pi_pos
    have key := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (Real.pi / 2) ⟨by linarith, le_rfl⟩
    have ge1 : g (Real.pi / 2) = r * I := by show (r : ℂ) * cexp (((Real.pi / 2 : ℝ) : ℂ) * I) = r * I; rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    have ge2 : g (-(Real.pi / 2)) = -(r * I) := by show (r : ℂ) * cexp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -(r * I); rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    have s1 := (hC (g (Real.pi / 2)) (gr _ ⟨by linarith, le_rfl⟩) (gz _) (by rw [gn]; exact hr1)).1
    have s2 := (hC (g (-(Real.pi / 2))) (gr _ ⟨le_rfl, by linarith⟩) (gz _) (by rw [gn]; exact hr1)).1
    rw [gn, ge1] at s1
    rw [gn, ge2] at s2
    simp only [ge1, ge2] at key
    rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at key
    have t1 : |‖P l u v (r * I)‖ - ‖P l u v (-(r * I))‖| ≤ C * r ^ (-(1 / 4) : ℝ) * r * Real.pi := (abs_norm_sub_norm_le _ _).trans key
    have t2 : |‖P l u v (r * I)‖ + ‖P l u v (-(r * I))‖| ≤ 2 * (C * r ^ (-(1 / 4) : ℝ)) := by rw [abs_of_nonneg (by positivity)]; linarith
    rw [show ‖P l u v (r * I)‖ ^ 2 - ‖P l u v (-(r * I))‖ ^ 2 = (‖P l u v (r * I)‖ - ‖P l u v (-(r * I))‖) * (‖P l u v (r * I)‖ + ‖P l u v (-(r * I))‖) by ring, abs_mul]
    refine (mul_le_mul t1 t2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have e : r ^ (1 / 2 : ℝ) = r ^ (-(1 / 4) : ℝ) * r ^ (-(1 / 4) : ℝ) * r := by
      nth_rewrite 4 [← Real.rpow_one r]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; norm_num
    rw [e]; ring
  have lim : Tendsto (fun r : ℝ => 2 * Real.pi * C ^ 2 * r ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
      rwa [Real.zero_rpow (by norm_num)] at this
    simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul (2 * Real.pi * C ^ 2)
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
  rw [Real.norm_eq_abs]
  exact bd r hr.1 hr.2.le

end wave

end RH.ShrinkingPair.HalfTurn

end

#print axioms RH.ShrinkingPair.HalfTurn.J_eq
#print axioms RH.ShrinkingPair.HalfTurn.W_deriv
#print axioms RH.ShrinkingPair.HalfTurn.W1_deriv
#print axioms RH.ShrinkingPair.HalfTurn.P_deriv
#print axioms RH.ShrinkingPair.HalfTurn.arc
