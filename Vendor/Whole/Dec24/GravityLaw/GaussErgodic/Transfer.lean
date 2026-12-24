import Vendor.Whole.Dec22.HartnollAdelic.LevyDilation
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The transfer operator of the Gauss map contracts Lipschitz constants by `5/6`

`gaussP f x = ∑_{m ≥ 0} w_m(x) f(1/(x + m + 1))`, `w_m(x) = (1 + x)/((x + m + 1)(x + m + 2))`, is the transfer operator of
`gaussMap` for `gaussMeasure`; conjugated by the Gauss density it is `mayer 1`.

* `gaussP_lip`: if `f` is `L`-Lipschitz on `[0, 1]`, `gaussP f` is `(5/6) L`-Lipschitz there.
* `gauss_duality`: `∫ f · (g ∘ gaussMap) dμ = ∫ gaussP f · g dμ`.
* `gauss_decay`: `|∫ f · (g ∘ gaussMap^[n]) dμ − ∫ f dμ ∫ g dμ| ≤ (5/6)ⁿ L ∫ |g| dμ`.
* `gauss_mixing`: for `f, g ∈ L²(μ)` the correlations tend to `∫ f ∫ g`.
* `gauss_ergodic`: `Ergodic gaussMap gaussMeasure`.

On the path: ergodicity of the eras of the billiard, from which its flow's ergodicity follows.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound
open scoped ENNReal

/-! ## 1. The weights -/

/-- The weight `w_m(x) = (1 + x)/((x + m + 1)(x + m + 2))` of the branch `x ↦ 1/(x + m + 1)`. -/
def gw (m : ℕ) (x : ℝ) : ℝ := (1 + x) / ((x + m + 1) * (x + m + 2))

/-- The branch `x ↦ 1/(x + m + 1)`. -/
def gb (m : ℕ) (x : ℝ) : ℝ := (x + m + 1)⁻¹

/-- The transfer operator of the Gauss map for the Gauss measure. -/
def gaussP (f : ℝ → ℝ) (x : ℝ) : ℝ := ∑' m : ℕ, gw m x * f (gb m x)

theorem gw_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gw m x := by unfold gw; positivity

theorem hasSum_telescope {a : ℕ → ℝ} (h : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.2 (h n.le_succ))]
  simp_rw [Finset.sum_range_sub']
  simpa using (tendsto_const_nhds (x := a 0)).sub h0

theorem tendsto_const_div_add (c d : ℝ) : Tendsto (fun n : ℕ => c / (d + n)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- The weights sum to one. -/
theorem hasSum_gw {x : ℝ} (hx : 0 ≤ x) : HasSum (fun m => gw m x) 1 := by
  have ha : Antitone fun n : ℕ => (1 + x) / (x + 1 + n) := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h := hasSum_telescope ha (tendsto_const_div_add (1 + x) (x + 1))
  have e0 : (1 + x) / (x + 1 + ((0 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_zero, add_zero, add_comm, div_self (by positivity)]
  rw [e0] at h
  refine h.congr_fun fun m => ?_
  have h1 : x + m + 1 ≠ 0 := by positivity
  have h2 : x + m + 2 ≠ 0 := by positivity
  have h3 : x + 1 + m ≠ 0 := by positivity
  have h4 : x + 1 + (m + 1) ≠ 0 := by positivity
  unfold gw
  push_cast
  field_simp
  ring

theorem gb_mem (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : gb m x ∈ Icc (0 : ℝ) 1 := by
  unfold gb
  refine ⟨by positivity, inv_le_one_of_one_le₀ ?_⟩
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- `f` is `L`-Lipschitz on `[0, 1]`. -/
def Lip (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|

theorem Lip.nonneg {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) : 0 ≤ L := by
  have := (abs_nonneg _).trans (h 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩)
  simpa using this

theorem Lip.continuousOn {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) : ContinuousOn f (Icc 0 1) := by
  have : LipschitzOnWith (Real.toNNReal L) f (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h.nonneg]; exact h x hx y hy
  exact this.continuousOn

theorem Lip.bound {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |f x| ≤ |f 0| + L := by
  have h1 := h x hx 0 ⟨le_rfl, zero_le_one⟩
  have h2 : L * |x - 0| ≤ L * 1 := by
    refine mul_le_mul_of_nonneg_left ?_ h.nonneg
    rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
  have h3 : |f x| ≤ |f x - f 0| + |f 0| := by simpa using abs_add_le (f x - f 0) (f 0)
  linarith

theorem summable_gaussP {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) {x : ℝ} (hx : 0 ≤ x) :
    Summable fun m => gw m x * f (gb m x) := by
  refine Summable.of_norm_bounded ((hasSum_gw hx).summable.mul_right (|f 0| + L)) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gw_nonneg m hx)]
  exact mul_le_mul_of_nonneg_left (h.bound (gb_mem m hx)) (gw_nonneg m hx)

/-! ## 2. The contraction -/

/-- The termwise bound: `1/((n + 2)(n + 3))`, with `1/3` more at `n = 0`. -/
def cb (n : ℕ) : ℝ := 1 / (((n : ℝ) + 2) * (n + 3)) + if n = 0 then 1 / 3 else 0

theorem hasSum_cb : HasSum cb (5 / 6) := by
  have ha : Antitone fun n : ℕ => (1 : ℝ) / (2 + n) := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h := hasSum_telescope ha (tendsto_const_div_add 1 2)
  have h2 := h.add (hasSum_ite_eq (0 : ℕ) (1 / 3 : ℝ))
  have e : (1 : ℝ) / (2 + ((0 : ℕ) : ℝ)) + 1 / 3 = 5 / 6 := by norm_num
  rw [e] at h2
  refine h2.congr_fun fun n => ?_
  unfold cb
  push_cast
  congr 1
  have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (2 : ℝ) + n ≠ 0 := by positivity
  have h5 : (2 : ℝ) + (n + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `1/(x + m + 1) − 1/(y + m + 1)` bounded by `|x − y|/((x + m + 1)(y + m + 1))`. -/
theorem gb_sub (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |gb m x - gb m y| = |x - y| / ((x + m + 1) * (y + m + 1)) := by
  have h1 : 0 < x + m + 1 := by positivity
  have h2 : 0 < y + m + 1 := by positivity
  have : gb m x - gb m y = -(x - y) / ((x + m + 1) * (y + m + 1)) := by
    unfold gb; field_simp; ring
  rw [this, abs_div, abs_neg, abs_of_pos (mul_pos h1 h2)]

theorem gb_sub_zero (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |gb m y - gb 0 y| = m / ((y + 1) * (y + m + 1)) := by
  have h1 : 0 < y + 1 := by positivity
  have h2 : 0 < y + m + 1 := by positivity
  have : gb m y - gb 0 y = -(m / ((y + 1) * (y + m + 1))) := by
    unfold gb; push_cast; field_simp; ring
  rw [this, abs_neg, abs_of_nonneg (by positivity)]

theorem gw_sub (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gw m x - gw m y = (x - y) * ((m : ℝ) * (m + 1) - (1 + x) * (1 + y)) /
      ((x + m + 1) * (y + m + 1) * ((x + m + 2) * (y + m + 2))) := by
  have h1 : x + m + 1 ≠ 0 := by positivity
  have h2 : y + m + 1 ≠ 0 := by positivity
  have h3 : x + m + 2 ≠ 0 := by positivity
  have h4 : y + m + 2 ≠ 0 := by positivity
  unfold gw
  field_simp
  ring

/-- The bound of one term of the difference `gaussP f x − gaussP f y`. -/
theorem term_bound {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) (m : ℕ) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    |gw m x * (f (gb m x) - f (gb m y)) + (gw m x - gw m y) * (f (gb m y) - f (gb 0 y))| ≤
      L * |x - y| * cb m := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hL := h.nonneg
  have hd : 0 ≤ |x - y| := abs_nonneg _
  have b1 := h _ (gb_mem m hx0) _ (gb_mem m hy0)
  have b2 := h _ (gb_mem m hy0) _ (gb_mem 0 hy0)
  rw [gb_sub m hx0 hy0] at b1
  rw [gb_sub_zero m hy0] at b2
  have hw := gw_nonneg m hx0
  have t1 : |gw m x * (f (gb m x) - f (gb m y))| ≤
      gw m x * (L * (|x - y| / ((x + m + 1) * (y + m + 1)))) := by
    rw [abs_mul, abs_of_nonneg hw]; exact mul_le_mul_of_nonneg_left b1 hw
  have t2 : |(gw m x - gw m y) * (f (gb m y) - f (gb 0 y))| ≤
      |gw m x - gw m y| * (L * (m / ((y + 1) * (y + m + 1)))) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [gw, cb, Nat.cast_zero, add_zero, zero_div, mul_zero, if_true, zero_add]
    have e : (1 + x) / ((x + 1) * (x + 2)) * (L * (|x - y| / ((x + 1) * (y + 1)))) =
        L * |x - y| * (1 / ((x + 2) * ((x + 1) * (y + 1)))) := by
      have : x + 1 ≠ 0 := by positivity
      have : x + 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL hd)
    norm_num
    rw [← mul_inv, ← mul_inv, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    nlinarith [mul_nonneg hx0 hy0, mul_nonneg (mul_nonneg hx0 hx0) hy0]
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    have p1 : (0 : ℝ) < m + 1 := by positivity
    have p2 : (0 : ℝ) < m + 2 := by positivity
    have p3 : (0 : ℝ) < m + 3 := by positivity
    -- the weight itself
    have w1 : gw m x ≤ 2 / (((m : ℝ) + 2) * (m + 2)) := by
      unfold gw
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : (1 + x) * ((m : ℝ) + 2) ≤ 2 * (x + m + 1) := by nlinarith
      have a2 := mul_le_mul a1 (show (m : ℝ) + 2 ≤ x + m + 2 by linarith) (by positivity) (by positivity)
      linarith
    have w2 : |x - y| / ((x + m + 1) * (y + m + 1)) ≤ |x - y| / (((m : ℝ) + 1) * (m + 1)) := by
      refine div_le_div_of_nonneg_left hd (by positivity) ?_
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have w3 : |gw m x - gw m y| ≤ |x - y| * ((m : ℝ) * (m + 1)) /
        (((m : ℝ) + 1) * (m + 1) * ((m + 2) * (m + 2))) := by
      rw [gw_sub m hx0 hy0, abs_div, abs_mul,
        abs_of_pos (show 0 < (x + m + 1) * (y + m + 1) * ((x + m + 2) * (y + m + 2)) by positivity)]
      have num : |(m : ℝ) * (m + 1) - (1 + x) * (1 + y)| ≤ (m : ℝ) * (m + 1) := by
        have : (0 : ℝ) ≤ (1 + x) * (1 + y) := by positivity
        have h4 : (1 + x) * (1 + y) ≤ 4 := by nlinarith
        rw [abs_le]
        constructor
        · nlinarith
        · linarith
      have den : ((m : ℝ) + 1) * (m + 1) * ((m + 2) * (m + 2)) ≤
          (x + m + 1) * (y + m + 1) * ((x + m + 2) * (y + m + 2)) := by
        have a1 : ((m : ℝ) + 1) * (m + 1) ≤ (x + m + 1) * (y + m + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have a2 : ((m : ℝ) + 2) * (m + 2) ≤ (x + m + 2) * (y + m + 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        exact mul_le_mul a1 a2 (by positivity) (by positivity)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left num hd) (by positivity) den
    have w4 : (m : ℝ) / ((y + 1) * (y + m + 1)) ≤ m / (m + 1) := by
      refine div_le_div_of_nonneg_left hm0.le (by positivity) ?_
      nlinarith [mul_nonneg hy0 hy0, mul_nonneg hy0 hm0.le]
    have s1 : gw m x * (L * (|x - y| / ((x + m + 1) * (y + m + 1)))) ≤
        2 / (((m : ℝ) + 2) * (m + 2)) * (L * (|x - y| / (((m : ℝ) + 1) * (m + 1)))) :=
      mul_le_mul w1 (mul_le_mul_of_nonneg_left w2 hL) (by positivity) (by positivity)
    have s2 : |gw m x - gw m y| * (L * (m / ((y + 1) * (y + m + 1)))) ≤
        |x - y| * ((m : ℝ) * (m + 1)) / (((m : ℝ) + 1) * (m + 1) * ((m + 2) * (m + 2))) *
          (L * (m / (m + 1))) :=
      mul_le_mul w3 (mul_le_mul_of_nonneg_left w4 hL) (by positivity) (by positivity)
    refine (add_le_add s1 s2).trans ?_
    have hc : cb m = 1 / (((m : ℝ) + 2) * (m + 3)) := by
      unfold cb; rw [if_neg hm.ne', add_zero]
    rw [hc]
    have e : 2 / (((m : ℝ) + 2) * (m + 2)) * (L * (|x - y| / (((m : ℝ) + 1) * (m + 1)))) +
        |x - y| * ((m : ℝ) * (m + 1)) / (((m : ℝ) + 1) * (m + 1) * ((m + 2) * (m + 2))) *
          (L * (m / (m + 1))) =
        L * |x - y| * ((2 + m ^ 2) / ((m + 1) ^ 2 * (m + 2) ^ 2)) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL hd)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 * ((2 : ℝ) + m ^ 2) * (m + 3) ≤ (m + 1) ^ 2 * (m + 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this p2.le]

/-- **The contraction**: if `f` is `L`-Lipschitz on `[0, 1]` then `gaussP f` is `(5/6) L`-Lipschitz on `[0, 1]`. -/
theorem gaussP_lip {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) : Lip (5 / 6 * L) (gaussP f) := by
  intro x hx y hy
  have sx := summable_gaussP h hx.1
  have sy := summable_gaussP h hy.1
  have wx := hasSum_gw hx.1
  have wy := hasSum_gw hy.1
  have key : HasSum (fun m => gw m x * (f (gb m x) - f (gb m y)) +
      (gw m x - gw m y) * (f (gb m y) - f (gb 0 y))) (gaussP f x - gaussP f y) := by
    have h1 := (sx.hasSum.sub sy.hasSum).sub ((wx.sub wy).mul_right (f (gb 0 y)))
    simp only [sub_self, zero_mul, sub_zero] at h1
    refine h1.congr_fun fun m => ?_
    ring
  have hb := hasSum_cb.mul_left (L * |x - y|)
  have hs : Summable fun m => |gw m x * (f (gb m x) - f (gb m y)) +
      (gw m x - gw m y) * (f (gb m y) - f (gb 0 y))| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => term_bound h m hx hy) hb.summable
  rw [← key.tsum_eq]
  calc _ ≤ ∑' m, |gw m x * (f (gb m x) - f (gb m y)) +
      (gw m x - gw m y) * (f (gb m y) - f (gb 0 y))| := by
        have := norm_tsum_le_tsum_norm (f := fun m => gw m x * (f (gb m x) - f (gb m y)) +
          (gw m x - gw m y) * (f (gb m y) - f (gb 0 y))) (by simpa [Real.norm_eq_abs] using hs)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ L * |x - y| * (5 / 6) := hasSum_le (fun m => term_bound h m hx hy) hs.hasSum hb
    _ = 5 / 6 * L * |x - y| := by ring

theorem gaussP_iter_lip {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) (n : ℕ) :
    Lip ((5 / 6) ^ n * L) (gaussP^[n] f) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact gaussP_lip ih

/-- `gaussP` is Mayer's operator at `s = 1` conjugated by the Gauss density. -/
theorem gaussP_eq_mayer (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ((gaussP f x : ℝ) : ℂ) =
      (1 + x) * mayer 1 (fun w => (f w.re : ℂ) / (1 + w)) (x : ℂ) := by
  unfold gaussP mayer
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have h1 : (0 : ℝ) < x + (m + 1) := by positivity
  have h2 : (0 : ℝ) < x + m + 1 := by positivity
  have h3 : (0 : ℝ) < x + m + 2 := by positivity
  have e1 : (x : ℂ) + (m + 1) = ((x + (m + 1) : ℝ) : ℂ) := by push_cast; ring
  have hc : ((x + (m + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  beta_reduce
  rw [e1, mul_one, Complex.cpow_neg, Complex.cpow_two, ← Complex.ofReal_inv, Complex.ofReal_re]
  have e2 : (x + ((m : ℝ) + 1))⁻¹ = gb m x := by unfold gb; ring_nf
  rw [e2]
  have h4 : (1 + gb m x) ≠ 0 := by unfold gb; positivity
  have : gw m x * f (gb m x) = (1 + x) * (((x + (m + 1)) ^ 2)⁻¹ * (f (gb m x) / (1 + gb m x))) := by
    have e3 : 1 + gb m x = (x + m + 2) / (x + m + 1) := by unfold gb; field_simp; ring
    rw [e3]
    unfold gw
    field_simp
    ring
  exact_mod_cast this

end RH.GravityLaw.GaussErgodic
