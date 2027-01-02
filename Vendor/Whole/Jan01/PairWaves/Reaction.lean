import Vendor.Whole.Jan01.PairWaves.EnergyLoss
import Vendor.Whole.Dec24.GravityLaw.Linearised.Gauge

/-!
# The tide that a stress has in its own field

For `OwnTide.lean` and `Spiral.lean`. A field that runs out of a source is the sum of two halves: one that is even in time, which is Newton's pull and its reversible corrections, and one that is odd.

* `half`: half of the field that runs out less the one that runs in. **`half_wave`**: it has no source, not even where the source of the whole field is. **`ownOdd_vacuum`**: so the odd half of the field of a kept stress solves Einstein's vacuum equations to first order everywhere, inside the bodies too.
* **`half_near`**: near the source it is a sum over the source at the same time, with even powers of the distance, and a bound for the rest. `odd_chain`, `taylor_chain`: from Taylor's formula.
* `tideOf`: the part `R_0i0j` of the curvature of a weak field. **`tide_gauge`**: no change of coordinates has one.
* `mass_kept`, `first_kept`, `second_kept`, `second_second`: what the conservation of the stress says of its moments.
* **`own_tide_near`**: for every kept stress the tide of the odd half is `(2/5)(Q⁽⁵⁾_ij − ⅓ δ_ij Q⁽⁵⁾_kk)`, `Q` the second moment, at every place where the source is, with a bound by the changes of the seventh order.

**What it teaches.** The pull that drags a source is no push of a wave that leaves. It is a free wave, smooth where the bodies are, and its tide is the same for all of them.

**Triviality check.** The result is Burke's and Thorne's (1969 to 1971), in the gauge where the field has one entry. Here it is the tide, so no gauge is chosen; the five sums with `1/120`, `1/6`, `1/3`, `1/2` come to `2/5` and `2/15`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised RH.ShrinkingPair RH.ColeyProblems
open scoped ContDiff

/-! ## 1. The half of the field that is odd in time -/

/-- Time turned round. -/
def rev : Coord 4 →L[ℝ] Coord 4 := ContinuousLinearMap.pi fun a => sg a • ContinuousLinearMap.proj a

theorem rev_apply (q : Coord 4) (a : Fin 4) : rev q a = sg a * q a := by simp [rev]
theorem rev_rev (q : Coord 4) : rev (rev q) = q := by funext a; rw [rev_apply, rev_apply, ← mul_assoc, sg_sq, one_mul]
theorem space_rev (q : Coord 4) : space (rev q) = space q := by funext i; rw [space_apply, rev_apply, space_apply]; simp [sg, Fin.succ_ne_zero]
theorem rev_ev (t : ℝ) (y : Coord 3) : rev (ev t y) = ev (-t) y := by
  funext a; rw [rev_apply]; refine Fin.cases ?_ (fun i => ?_) a
  · rw [ev_zero, ev_zero]; simp [sg]
  · rw [ev_succ, ev_succ]; simp [sg, Fin.succ_ne_zero]

theorem rev_d {g : Coord 4 → ℝ} (hg : Differentiable ℝ g) (a : Fin 4) (q : Coord 4) : coordPartial a (fun q => g (rev q)) q = sg a * coordPartial a g (rev q) := by
  have h : fderiv ℝ (fun q => g (rev q)) q = (fderiv ℝ g (rev q)).comp rev := ((hg (rev q)).hasFDerivAt.comp q rev.hasFDerivAt).fderiv
  rw [coordPartial, h, ContinuousLinearMap.comp_apply, coordPartial, ← smul_eq_mul, ← map_smul]
  congr 1; funext b; rw [rev_apply]
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

section half
variable {f : Coord 4 → ℝ}

theorem Src.rev (hf : Src f) : Src fun q => f (rev q) := by
  obtain ⟨a, ha⟩ := hf.supp
  exact ⟨hf.smooth.comp PairWaves.rev.contDiff, a, fun q hq => by have := ha _ hq; rwa [space_rev] at this⟩

/-- The field that runs in from the future. -/
def Adv (f : Coord 4 → ℝ) (q : Coord 4) : ℝ := Ret (fun q => f (rev q)) (rev q)

/-- **Half of what runs out less what runs in**: the part of the field that is odd in time. -/
def half (f : Coord 4 → ℝ) (q : Coord 4) : ℝ := (Ret f q - Adv f q) / 2

theorem adv_smooth (hf : Src f) : ContDiff ℝ ∞ (Adv f) := (ret_smooth hf.rev).comp rev.contDiff
theorem half_smooth (hf : Src f) : ContDiff ℝ ∞ (half f) := ((ret_smooth hf).sub (adv_smooth hf)).div_const _

theorem ret_mul (c : ℝ) (f : Coord 4 → ℝ) (p : Coord 4) : Ret (fun q => c * f q) p = c * Ret f p := by
  rw [Ret, Ret, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun z => by ring)

theorem adv_d (hf : Src f) (a : Fin 4) (q : Coord 4) : coordPartial a (Adv f) q = Adv (coordPartial a f) q := by
  show coordPartial a (fun q => Ret (fun q => f (PairWaves.rev q)) (PairWaves.rev q)) q = _
  rw [rev_d ((ret_smooth hf.rev).differentiable (by simp)), ret_d hf.rev, show coordPartial a (fun q => f (PairWaves.rev q)) = fun q => sg a * coordPartial a f (PairWaves.rev q) from funext fun q => rev_d hf.diff a q, ret_mul, ← mul_assoc, sg_sq, one_mul]; rfl

theorem half_d (hf : Src f) (a : Fin 4) (q : Coord 4) : coordPartial a (half f) q = half (coordPartial a f) q := by
  have h1 := (ret_smooth hf).differentiable (by simp) q
  have h2 := (adv_smooth hf).differentiable (by simp) q
  have e : half f = fun q => (1 / 2 : ℝ) * Ret f q + (-(1 / 2) : ℝ) * Adv f q := funext fun q => by rw [half]; ring
  rw [e, coordPartial_add (h1.const_mul _) (h2.const_mul _), coordPartial_const_mul, coordPartial_const_mul, ret_d hf, adv_d hf, half]; ring

theorem half_dd (hf : Src f) (a b : Fin 4) (q : Coord 4) : coordPartial a (coordPartial b (half f)) q = half (coordPartial a (coordPartial b f)) q := by
  rw [show coordPartial b (half f) = half (coordPartial b f) from funext fun q => half_d hf b q, half_d (hf.d b)]

/-- **It has no source**, not even where the source of the whole field is. -/
theorem half_wave (hf : Src f) (q : Coord 4) : box (half f) q = 0 := by
  have h1 := (ret_smooth hf.rev)
  have b : box (Adv f) q = box (Ret fun q => f (PairWaves.rev q)) (PairWaves.rev q) := by
    unfold box
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : coordPartial c (Adv f) = fun q => sg c * coordPartial c (Ret fun q => f (PairWaves.rev q)) (PairWaves.rev q) := funext fun q => rev_d (h1.differentiable (by simp)) c q
    rw [e, coordPartial_const_mul, rev_d ((d_smooth h1 c).differentiable (by simp)), ← mul_assoc (sg c) (sg c), sg_sq, one_mul]
  have a := ret_wave hf q
  have a' := ret_wave hf.rev (PairWaves.rev q)
  rw [rev_rev, ← b] at a'
  have e : box (half f) q = (box (Ret f) q - box (Adv f) q) / 2 := by
    have dd : ∀ c, coordPartial c (coordPartial c (half f)) q = (coordPartial c (coordPartial c (Ret f)) q - coordPartial c (coordPartial c (Adv f)) q) / 2 := fun c => by
      rw [half_dd hf, half, show coordPartial c (Ret f) = Ret (coordPartial c f) from funext fun q => ret_d hf c q, ret_d (hf.d c), show coordPartial c (Adv f) = Adv (coordPartial c f) from funext fun q => adv_d hf c q, adv_d (hf.d c)]
    unfold box; simp only [dd]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [e, a, a']; ring

/-- The two fields at an event, each place with its distance. -/
theorem ret_at (f : Coord 4 → ℝ) (t : ℝ) (x : Coord 3) : Ret f (ev t x) = ∫ y : Coord 3, (radius (x - y))⁻¹ * f (ev (t - radius (x - y)) y) := by
  rw [Ret, ← integral_sub_left_eq_self (fun z : Coord 3 => (radius z)⁻¹ * f (ev t x - tip 0 z)) volume x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e : ev t x - tip 0 (x - y) = ev (t - radius (x - y)) y := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [Pi.sub_apply, ev_zero, tip_zero, ev_zero, rho_zero]
    · rw [Pi.sub_apply, ev_succ, tip_succ, ev_succ, Pi.sub_apply, sub_sub_cancel]
  simp only [e]

theorem adv_at (f : Coord 4 → ℝ) (t : ℝ) (x : Coord 3) : Adv f (ev t x) = ∫ y : Coord 3, (radius (x - y))⁻¹ * f (ev (t + radius (x - y)) y) := by
  rw [Adv, rev_ev, ret_at]; refine integral_congr_ae (.of_forall fun y => ?_)
  show (radius (x - y))⁻¹ * f (rev (ev (-t - radius (x - y)) y)) = _
  rw [rev_ev]; congr 3; ring

theorem at_int (hf : Src f) (t : ℝ) (x : Coord 3) (s : ℝ) : Integrable fun y : Coord 3 => (radius (x - y))⁻¹ * f (ev (t + s * radius (x - y)) y) := by
  obtain ⟨a, ha⟩ := hf.supp
  have bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |f (ev (t + s * radius (x - y)) y)| ≤ C := by
    have c : Continuous fun y : Coord 3 => f (ev (t + s * radius (x - y)) y) := hf.smooth.continuous.comp (ev_continuous.comp ((continuous_const.add (continuous_const.mul (radius_cont.comp (continuous_const.sub continuous_id)))).prodMk continuous_id))
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Coord 3) a).exists_bound_of_continuousOn c.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : f (ev (t + s * radius (x - y)) y) = 0
    · rw [hy, abs_zero]; exact le_max_right _ _
    · have := ha _ hy; rw [space_ev] at this
      exact (hC y (mem_closedBall_zero_iff.2 this)).trans (le_max_left _ _)
  obtain ⟨C, C0, hC⟩ := bound
  have g := (int_inv (‖x‖ + a) C).comp_sub_left x
  refine g.mono' ?_ (.of_forall fun y => ?_)
  · have m : Measurable fun y : Coord 3 => radius (x - y) := radius_measurable.comp (measurable_const.sub measurable_id)
    exact (m.inv.mul ((hf.smooth.continuous.comp ev_continuous).measurable.comp ((measurable_const.add (measurable_const.mul m)).prodMk measurable_id))).aestronglyMeasurable
  · by_cases hy : f (ev (t + s * radius (x - y)) y) = 0
    · rw [hy, mul_zero, norm_zero]; exact indicator_nonneg (fun _ _ => by positivity) _
    · have := ha _ hy; rw [space_ev] at this
      have r0 : 0 ≤ (radius (x - y))⁻¹ := inv_nonneg.2 (radius_nonneg _)
      rw [indicator_of_mem (mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith))), norm_mul, Real.norm_of_nonneg r0, mul_comm]
      exact mul_le_mul (hC y) (inv_radius_le _) r0 C0

theorem half_at (hf : Src f) (t : ℝ) (x : Coord 3) : half f (ev t x) = ∫ y : Coord 3, (radius (x - y))⁻¹ * ((f (ev (t - radius (x - y)) y) - f (ev (t + radius (x - y)) y)) / 2) := by
  have i1 := at_int hf t x (-1)
  have i2 := at_int hf t x 1
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at i1 i2
  rw [half, ret_at, adv_at, ← integral_sub i1 i2, ← integral_div]
  exact integral_congr_ae (.of_forall fun y => by ring)
end half

/-! ## 2. Its value near the source -/

/-- **Taylor's formula with a bound**, for a chain of derivatives. -/
theorem taylor_chain {C : ℝ} : ∀ (n : ℕ) (G : ℕ → ℝ → ℝ), (∀ k s, HasDerivAt (G k) (G (k + 1) s) s) → (∀ s, |G n s| ≤ C) → ∀ t s, 0 ≤ s →
    |G 0 (t + s) - ∑ j ∈ Finset.range n, s ^ j / j.factorial * G j t| ≤ C * s ^ n / n.factorial := by
  intro n
  induction n with
  | zero => intro G _ hC t s _; simpa using hC (t + s)
  | succ n ih =>
    intro G hG hC t s hs
    have d : ∀ u, HasDerivAt (fun u => G 0 (t + u) - ∑ j ∈ Finset.range (n + 1), u ^ j / j.factorial * G j t) (G 1 (t + u) - ∑ j ∈ Finset.range n, u ^ j / j.factorial * G (j + 1) t) u := fun u => by
      have d1 : HasDerivAt (fun u => G 0 (t + u)) (G 1 (t + u)) u := by simpa using (hG 0 (t + u)).comp_const_add t u
      refine d1.fun_sub ?_
      have d2 : ∀ j ∈ Finset.range (n + 1), HasDerivAt (fun u : ℝ => u ^ j / j.factorial * G j t) ((j : ℝ) * u ^ (j - 1) / j.factorial * G j t) u := fun j _ => ((hasDerivAt_pow j u).div_const _).mul_const _
      refine (HasDerivAt.fun_sum d2).congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.factorial_succ]; push_cast
      have : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have b := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun u => G 0 (t + u) - ∑ j ∈ Finset.range (n + 1), u ^ j / j.factorial * G j t) (a := 0) (b := s) (B := fun u => C * u ^ (n + 1) / (n + 1).factorial)
      (B' := fun u => C * u ^ n / n.factorial) (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => (d u).hasDerivWithinAt) (by simp [Finset.sum_range_succ'])
      (fun u => by
        refine (((hasDerivAt_pow (n + 1) u).const_mul C).div_const _).congr_deriv ?_
        rw [Nat.factorial_succ]; push_cast
        have : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp) (fun u hu => by
        have := ih (fun k => G (k + 1)) (fun k s => hG (k + 1) s) hC t u hu.1
        simpa using this) (right_mem_Icc.2 hs)
    simpa using b

/-- What is odd in time, up to a power of the delay. -/
theorem odd_chain {C : ℝ} (K : ℕ) (G : ℕ → ℝ → ℝ) (hG : ∀ k s, HasDerivAt (G k) (G (k + 1) s) s) (hC : ∀ s, |G (2 * K + 1) s| ≤ C) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |(G 0 (t - s) - G 0 (t + s)) / 2 + ∑ k ∈ Finset.range K, s ^ (2 * k + 1) / (2 * k + 1).factorial * G (2 * k + 1) t| ≤ C * s ^ (2 * K + 1) / (2 * K + 1).factorial := by
  have p := taylor_chain (2 * K + 1) G hG hC t s hs
  have q := taylor_chain (C := C) (2 * K + 1) (fun k u => (-1) ^ k * G k (-u)) (fun k u => by
    have l : HasDerivAt (fun u : ℝ => -u) (-1) u := by simpa using (hasDerivAt_id u).fun_neg
    have := ((hG k (-u)).comp u l).const_mul ((-1 : ℝ) ^ k)
    refine this.congr_deriv ?_; rw [pow_succ]; ring) (fun u => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hC _) (-t) s hs
  simp only [pow_zero, one_mul, neg_neg, neg_add_rev] at q
  rw [show -s + t = t - s by ring] at q
  have e : ∀ K : ℕ, (∑ j ∈ Finset.range (2 * K + 1), s ^ j / j.factorial * ((-1) ^ j * G j t)) - ∑ j ∈ Finset.range (2 * K + 1), s ^ j / j.factorial * G j t = -2 * ∑ k ∈ Finset.range K, s ^ (2 * k + 1) / (2 * k + 1).factorial * G (2 * k + 1) t := fun K => by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (2 * K + 1 + 1), Finset.sum_range_succ _ (2 * K + 1), Finset.sum_range_succ _ K, mul_add, ← ih]
      have h1 : (-1 : ℝ) ^ (2 * K + 1) = -1 := Odd.neg_one_pow ⟨K, rfl⟩
      have h2 : (-1 : ℝ) ^ (2 * K + 1 + 1) = 1 := Even.neg_one_pow ⟨K + 1, by ring⟩
      rw [h1, h2]; ring
  have e' := e K
  rw [abs_le] at p q ⊢
  constructor <;> linarith [p.1, p.2, q.1, q.2]

/-- `n` changes in time. -/
def late (n : ℕ) (f : Coord 4 → ℝ) : Coord 4 → ℝ := (coordPartial 0)^[n] f

theorem late_succ (n : ℕ) (f : Coord 4 → ℝ) : late (n + 1) f = coordPartial 0 (late n f) := Function.iterate_succ_apply' _ _ _
theorem late_zero (f : Coord 4 → ℝ) : late 0 f = f := rfl
theorem late_add (m n : ℕ) (f : Coord 4 → ℝ) : late m (late n f) = late (m + n) f := (Function.iterate_add_apply _ _ _ _).symm

section near
variable {f : Coord 4 → ℝ}

theorem Src.late (hf : Src f) (n : ℕ) : Src (late n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [late_succ]; exact ih.d 0

/-- **The odd part of the field near the source**: sums over the source itself, at the same time, with even powers of the distance. -/
theorem half_near (hf : Src f) {A C : ℝ} (A0 : 0 ≤ A) (K : ℕ) (hA : ∀ n q, late n f q ≠ 0 → ‖space q‖ ≤ A) (hC : ∀ q, |late (2 * K + 1) f q| ≤ C) {x : Coord 3} (hx : ‖x‖ ≤ A) (t : ℝ) :
    |half f (ev t x) + ∑ k ∈ Finset.range K, ((2 * k + 1).factorial : ℝ)⁻¹ * slice (fun q => dist2 (x - space q) ^ k * late (2 * k + 1) f q) t| ≤ (2 * A) ^ 3 * (C * (6 * A) ^ (2 * K)) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have far : ∀ n s y, late n f (ev s y) ≠ 0 → ‖y‖ ≤ A := fun n s y h => by have := hA n _ h; rwa [space_ev] at this
  have sp : ∀ k, Src fun q => dist2 (x - space q) ^ k * late (2 * k + 1) f q := fun k => (hf.late _).mul (by unfold dist2; simp only [Pi.sub_apply, space_apply]; fun_prop)
  have i0 : Integrable fun y : Coord 3 => (radius (x - y))⁻¹ * ((f (ev (t - radius (x - y)) y) - f (ev (t + radius (x - y)) y)) / 2) := by
    have i1 := at_int hf t x (-1)
    have i2 := at_int hf t x 1
    simp only [neg_mul, one_mul, ← sub_eq_add_neg] at i1 i2
    exact ((i1.sub i2).div_const 2).congr (.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have i3 : Integrable fun y : Coord 3 => ∑ k ∈ Finset.range K, ((2 * k + 1).factorial : ℝ)⁻¹ * (dist2 (x - y) ^ k * late (2 * k + 1) f (ev t y)) :=
    integrable_finsetSum _ fun k _ => by have := (slice_int (sp k) t).const_mul ((2 * k + 1).factorial : ℝ)⁻¹; simpa only [space_ev] using this
  have e : half f (ev t x) + ∑ k ∈ Finset.range K, ((2 * k + 1).factorial : ℝ)⁻¹ * slice (fun q => dist2 (x - space q) ^ k * late (2 * k + 1) f q) t =
      ∫ y : Coord 3, ((radius (x - y))⁻¹ * ((f (ev (t - radius (x - y)) y) - f (ev (t + radius (x - y)) y)) / 2) + ∑ k ∈ Finset.range K, ((2 * k + 1).factorial : ℝ)⁻¹ * (dist2 (x - y) ^ k * late (2 * k + 1) f (ev t y))) := by
    rw [integral_add i0 i3, half_at hf]
    congr 1
    rw [integral_finsetSum _ fun k _ => by have := (slice_int (sp k) t).const_mul ((2 * k + 1).factorial : ℝ)⁻¹; simpa only [space_ev] using this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, slice]; simp only [space_ev]
  have v : ∫ y, (Metric.closedBall (0 : Coord 3) A).indicator (fun _ => C * (6 * A) ^ (2 * K)) y = (2 * A) ^ 3 * (C * (6 * A) ^ (2 * K)) := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real, Real.volume_pi_closedBall _ A0, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [e, ← v, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (int_ball A _) ?_
  have n0 : ∀ᵐ y : Coord 3, y ≠ x := by simp [ae_iff, measure_singleton]
  filter_upwards [n0] with y hyx
  have rp : 0 < radius (x - y) := lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hyx))) (norm_le_radius _)
  by_cases hy : ‖y‖ ≤ A
  · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy)]
    have o := odd_chain K (fun k s => late k f (ev s y)) (fun k s => by have := hasDerivAt_time (hf.late k) s y; rwa [← late_succ] at this) (fun s => hC _) t rp.le
    have rb : radius (x - y) ≤ 6 * A := (radius_le _).trans (by linarith [norm_sub_le x y])
    have g : (radius (x - y))⁻¹ * ((f (ev (t - radius (x - y)) y) - f (ev (t + radius (x - y)) y)) / 2) + ∑ k ∈ Finset.range K, ((2 * k + 1).factorial : ℝ)⁻¹ * (dist2 (x - y) ^ k * late (2 * k + 1) f (ev t y)) =
        (radius (x - y))⁻¹ * ((late 0 f (ev (t - radius (x - y)) y) - late 0 f (ev (t + radius (x - y)) y)) / 2 + ∑ k ∈ Finset.range K, radius (x - y) ^ (2 * k + 1) / (2 * k + 1).factorial * late (2 * k + 1) f (ev t y)) := by
      rw [mul_add, Finset.mul_sum, late_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← dist2_radius, ← pow_mul, pow_succ]; field_simp
    rw [g, norm_mul, Real.norm_of_nonneg (inv_pos.2 rp).le, Real.norm_eq_abs]
    have f1 : (1 : ℝ) ≤ (2 * K + 1).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    calc _ ≤ (radius (x - y))⁻¹ * (C * radius (x - y) ^ (2 * K + 1) / (2 * K + 1).factorial) := mul_le_mul_of_nonneg_left o (inv_pos.2 rp).le
      _ = C * radius (x - y) ^ (2 * K) / (2 * K + 1).factorial := by rw [pow_succ]; field_simp
      _ ≤ C * radius (x - y) ^ (2 * K) := div_le_self (by positivity) f1
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le rb _) C0
  · have z : ∀ n s, late n f (ev s y) = 0 := fun n s => by by_contra h; exact hy (far n _ _ h)
    have z0 : ∀ s, f (ev s y) = 0 := z 0
    simp only [z, z0]; simp [indicator_of_notMem fun h => hy (mem_closedBall_zero_iff.1 h)]
end near

/-! ## 3. What a kept stress keeps -/

/-- The change in time of a stress. -/
def rate (T : MetricField 4) : MetricField 4 := fun q => Matrix.of fun a b => coordPartial 0 (fun q => T q a b) q

section kept
variable {T : MetricField 4}

theorem rate_stress (hT : Stress T) : Stress (rate T) := by
  refine ⟨fun q => ?_, fun a b => (hT.src a b).d 0, fun b q => ?_⟩
  · ext a b
    show coordPartial 0 (fun q => T q b a) q = coordPartial 0 (fun q => T q a b) q
    rw [show (fun q => T q b a) = fun q => T q a b from funext fun q => (hT.symm q).apply a b]
  · have c : ∀ a, coordPartial a (fun q => rate T q a b) q = coordPartial 0 (coordPartial a fun q => T q a b) q := fun a => coordPartial_comm (by exact_mod_cast (contDiff_infty.1 (hT.src a b).smooth 2).contDiffAt) a 0
    have z : (fun q => ∑ a, sg a * coordPartial a (fun q => T q a b) q) = fun _ => 0 := funext fun q => hT.kept b q
    have d := congrFun (congrArg (coordPartial 0) z) q
    rw [coordPartial_sum Finset.univ fun a _ => (((hT.src a b).d a).diff q).const_mul _] at d
    simp only [coordPartial_const_mul] at d
    simp only [c, d]; simp [coordPartial]

/-- `n` changes in time of a stress. -/
def rates (n : ℕ) (T : MetricField 4) : MetricField 4 := fun q => Matrix.of fun a b => late n (fun q => T q a b) q

theorem rates_stress (hT : Stress T) (n : ℕ) : Stress (rates n T) := by
  induction n with
  | zero => exact hT
  | succ n ih =>
    have e : rates (n + 1) T = rate (rates n T) := by funext q; ext a b; show late (n + 1) _ q = coordPartial 0 (late n _) q; rw [late_succ]
    rw [e]; exact rate_stress ih

theorem kept0 (hT : Stress T) (b : Fin 4) (q : Coord 4) : coordPartial 0 (fun q => T q 0 b) q = ∑ k : Fin 3, coordPartial k.succ (fun q => T q k.succ b) q := by
  have h := hT.kept b q
  rw [Fin.sum_univ_succ] at h
  simp only [sg, if_true, Fin.succ_ne_zero, if_false, one_mul] at h; linarith

/-- **What changes along space can be put on the weight.** -/
theorem slice_parts {g w : Coord 4 → ℝ} (hg : Src g) (hw : ContDiff ℝ ∞ w) (i : Fin 3) (t : ℝ) : slice (fun q => w q * coordPartial i.succ g q) t = -slice (fun q => coordPartial i.succ w q * g q) t := by
  have h := slice_div (hg.mul hw) i t
  rw [show coordPartial i.succ (fun q => w q * g q) = fun q => coordPartial i.succ w q * g q + w q * coordPartial i.succ g q from funext fun q => coordPartial_mul (hw.differentiable (by simp) q) (hg.diff q) _, slice_add (hg.mul (d_smooth hw _)) ((hg.d _).mul hw)] at h
  linarith

theorem slice_mul (c : ℝ) (g : Coord 4 → ℝ) (t : ℝ) : slice (fun q => c * g q) t = c * slice g t := integral_const_mul _ _

theorem coord_d (i k : Fin 3) (q : Coord 4) : coordPartial i.succ (fun q : Coord 4 => q k.succ) q = if i = k then 1 else 0 := by rw [coordPartial_coord]; simp [Fin.succ_inj]

/-- The mass does not change. -/
theorem mass_kept (hT : Stress T) (b : Fin 4) (t : ℝ) : slice (coordPartial 0 fun q => T q 0 b) t = 0 := by
  rw [show coordPartial 0 (fun q => T q 0 b) = fun q => ∑ k : Fin 3, coordPartial k.succ (fun q => T q k.succ b) q from funext fun q => kept0 hT b q, slice_sum _ fun k _ => (hT.src _ _).d _]
  exact Finset.sum_eq_zero fun k _ => slice_div (hT.src _ _) k t

/-- The first moment changes by the momentum. -/
theorem first_kept (hT : Stress T) (i : Fin 3) (b : Fin 4) (t : ℝ) : slice (fun q => q i.succ * coordPartial 0 (fun q => T q 0 b) q) t = -slice (fun q => T q i.succ b) t := by
  have cx : ContDiff ℝ ∞ fun q : Coord 4 => q i.succ := by fun_prop
  simp only [kept0 hT b, Finset.mul_sum]
  rw [slice_sum _ fun k _ => ((hT.src k.succ b).d k.succ).mul cx]
  simp only [fun k => slice_parts (hT.src k.succ b) cx k t, coord_d, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_neg_distrib, Finset.sum_eq_single i (fun k _ hk => by simp only [if_neg hk]; simp [slice]) (fun h => absurd (Finset.mem_univ i) h)]
  simp only [if_true]

theorem first_second (hT : Stress T) (i : Fin 3) (t : ℝ) : slice (fun q => q i.succ * coordPartial 0 (coordPartial 0 fun q => T q 0 0) q) t = 0 := by
  have h := first_kept (rate_stress hT) i 0 t
  rw [show (fun q => rate T q 0 0) = coordPartial 0 fun q => T q 0 0 from rfl, show (fun q => rate T q i.succ 0) = coordPartial 0 fun q => T q 0 i.succ from by
    show coordPartial 0 (fun q => T q i.succ 0) = _; rw [show (fun q => T q i.succ 0) = fun q => T q 0 i.succ from funext fun q => (hT.symm q).apply 0 i.succ], mass_kept hT, neg_zero] at h
  exact h

/-- The second moment changes by the first moments of the momentum. -/
theorem second_kept (hT : Stress T) (i j : Fin 3) (t : ℝ) : slice (fun q => q i.succ * q j.succ * coordPartial 0 (fun q => T q 0 0) q) t = -(slice (fun q => q j.succ * T q 0 i.succ) t + slice (fun q => q i.succ * T q 0 j.succ) t) := by
  have cx : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : Coord 4 => q k.succ := fun k => by fun_prop
  have cw : ContDiff ℝ ∞ fun q : Coord 4 => q i.succ * q j.succ := (cx i).mul (cx j)
  have dw : ∀ k q, coordPartial (Fin.succ k) (fun q : Coord 4 => q i.succ * q j.succ) q = (if k = i then q j.succ else 0) + if k = j then q i.succ else 0 := fun k q => by
    rw [coordPartial_mul (by fun_prop) (by fun_prop), coord_d, coord_d]; split_ifs <;> ring
  have sy : ∀ k : Fin 3, (fun q => T q k.succ 0) = fun q => T q 0 k.succ := fun k => funext fun q => (hT.symm q).apply 0 k.succ
  simp only [kept0 hT 0, Finset.mul_sum]
  rw [slice_sum _ fun k _ => ((hT.src k.succ 0).d k.succ).mul cw]
  simp only [fun k => slice_parts (hT.src k.succ 0) cw k t, dw, add_mul, ite_mul, zero_mul]
  have sp : ∀ k, slice (fun q => (if k = i then q j.succ * T q k.succ 0 else 0) + if k = j then q i.succ * T q k.succ 0 else 0) t = (if k = i then slice (fun q => q j.succ * T q 0 i.succ) t else 0) + if k = j then slice (fun q => q i.succ * T q 0 j.succ) t else 0 := fun k => by
    have e : ∀ q, T q (Fin.succ k) 0 = T q 0 k.succ := fun q => congrFun (sy k) q
    simp only [e]
    by_cases h1 : k = i <;> by_cases h2 : k = j
    · subst h1; subst h2; simp only [if_true]; exact slice_add ((hT.src 0 k.succ).mul (cx k)) ((hT.src 0 k.succ).mul (cx k)) t
    · subst h1; simp only [if_true, if_neg h2, add_zero]
    · subst h2; simp only [if_true, if_neg h1, zero_add]
    · simp only [if_neg h1, if_neg h2, add_zero]; simp [slice]
  simp only [sp, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Twice the whole stress is the second change of the second moment.** -/
theorem second_second (hT : Stress T) (i j : Fin 3) (t : ℝ) : slice (fun q => q i.succ * q j.succ * coordPartial 0 (coordPartial 0 fun q => T q 0 0) q) t = 2 * slice (fun q => T q i.succ j.succ) t := by
  have h := second_kept (rate_stress hT) i j t
  have f1 := first_kept hT j i.succ t
  have f2 := first_kept hT i j.succ t
  have e : ∀ k : Fin 3, ∀ l : Fin 3, slice (fun q => q l.succ * rate T q 0 k.succ) t = slice (fun q => q l.succ * coordPartial 0 (fun q => T q 0 k.succ) q) t := fun k l => rfl
  rw [show (fun q => rate T q 0 0) = coordPartial 0 fun q => T q 0 0 from rfl, e, e, f1, f2, show (fun q => T q j.succ i.succ) = fun q => T q i.succ j.succ from funext fun q => (hT.symm q).apply i.succ j.succ] at h
  rw [h]; ring
end kept

/-! ## 4. The tide -/

/-- **The tide of a weak field**: the part `R_0i0j` of its curvature, to first order. -/
def tideOf (h : MetricField 4) (i j : Fin 3) (q : Coord 4) : ℝ :=
  -(1 / 2) * (coordPartial 0 (coordPartial 0 fun q => h q i.succ j.succ) q + coordPartial i.succ (coordPartial j.succ fun q => h q 0 0) q - coordPartial 0 (coordPartial i.succ fun q => h q 0 j.succ) q - coordPartial 0 (coordPartial j.succ fun q => h q 0 i.succ) q)

/-- **It does not depend on the coordinates**: what a change of coordinates adds to the field has no tide. -/
theorem tide_gauge {ξ : Coord 4 → Coord 4} (hξ : ∀ a, ContDiff ℝ ∞ fun q => ξ q a) (i j : Fin 3) (q : Coord 4) : tideOf (symGrad ξ) i j q = 0 := by
  have h3 : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) q := fun a => (contDiff_infty.1 (hξ a) 3).contDiffAt
  have l := linRiemann_symGrad h3 0 i.succ 0 j.succ
  have sm : ∀ a b, ContDiff ℝ ∞ fun q => symGrad ξ q a b := fun a b => (d_smooth (hξ b) a).add (d_smooth (hξ a) b)
  have c := fun a b k l => coordPartial_comm (f := fun q => symGrad ξ q k l) (by exact_mod_cast (contDiff_infty.1 (sm k l) 2).contDiffAt (x := q)) a b
  rw [tideOf, c 0 i.succ 0 j.succ]
  rw [show (fun q => symGrad ξ q i.succ 0) = fun q => symGrad ξ q 0 i.succ from funext fun q => (symGrad_isSymm ξ q).apply 0 i.succ] at l
  linarith

section tide
variable {T : MetricField 4}

/-- **The part of their own field that is odd in time**, trace-reversed. -/
def ownOdd (T : MetricField 4) : MetricField 4 := fun q => Matrix.of fun a b => 4 * half (fun q => T q a b) q

theorem ownOdd_dd (hT : Stress T) (k l a b : Fin 4) (q : Coord 4) : coordPartial k (coordPartial l fun q => ownOdd T q a b) q = 4 * half (coordPartial k (coordPartial l fun q => T q a b)) q := by
  have e : coordPartial l (fun q => ownOdd T q a b) = fun q => 4 * coordPartial l (half fun q => T q a b) q := funext fun q => coordPartial_const_mul _ _ _ _
  rw [e, coordPartial_const_mul, half_dd (hT.src a b)]

theorem half_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {F : ι → Coord 4 → ℝ} (h : ∀ i ∈ s, Src (F i)) (q : Coord 4) : half (fun q => ∑ i ∈ s, c i * F i q) q = ∑ i ∈ s, c i * half (F i) q := by
  rw [half, ret_sum s c h, Adv, ret_sum s c (F := fun i q => F i (rev q)) fun i hi => (h i hi).rev, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [half, Adv]; ring

theorem half_zero (q : Coord 4) : half (fun _ => 0) q = 0 := by simp [half, Adv, Ret]

/-- **The odd part is a field without a source**: it solves Einstein's vacuum equations to first order everywhere, inside the bodies as well. -/
theorem ownOdd_vacuum (hT : Stress T) (k j : Fin 4) (p : Coord 4) : linRicci (eta 4) (unbar (ownOdd T)) k j p = 0 := by
  have sm : ∀ a b, ContDiff ℝ ∞ fun q => ownOdd T q a b := fun a b => contDiff_const.mul (half_smooth (hT.src a b))
  refine lorenz_vacuum (fun a b => (contDiff_infty.1 (sm a b) 2).contDiffAt) (fun a b => ?_) (fun k b => ?_) k j
  · simp only [ownOdd_dd hT]
    have h := half_wave (hT.src a b) p
    unfold box at h; simp only [half_dd (hT.src a b)] at h
    rw [← mul_zero 4, ← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  · simp only [ownOdd_dd hT]
    have z : (fun q => ∑ a, sg a * coordPartial k (coordPartial a fun q => T q a b) q) = fun _ => 0 := funext fun q => by
      have d := congrFun (congrArg (coordPartial k) (funext (hT.kept b) : (fun q => ∑ a, sg a * coordPartial a (fun q => T q a b) q) = fun _ => 0)) q
      rw [coordPartial_sum Finset.univ fun a _ => (((hT.src a b).d a).diff q).const_mul _] at d
      simp only [coordPartial_const_mul] at d
      rw [d]; simp [coordPartial]
    have h := half_sum Finset.univ sg (F := fun a => coordPartial k (coordPartial a fun q => T q a b)) (fun a _ => ((hT.src a b).d a).d k) p
    rw [z, half_zero] at h
    rw [← mul_zero 4, h, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring

/-- The tide of the odd part, in its components. -/
theorem ownOdd_tide (hT : Stress T) (i j : Fin 3) (q : Coord 4) : tideOf (unbar (ownOdd T)) i j q = -2 * (half (coordPartial 0 (coordPartial 0 fun q => T q i.succ j.succ)) q
    - one3 i j / 2 * (-half (coordPartial 0 (coordPartial 0 fun q => T q 0 0)) q + ∑ k : Fin 3, half (coordPartial 0 (coordPartial 0 fun q => T q k.succ k.succ)) q)
    + (half (coordPartial i.succ (coordPartial j.succ fun q => T q 0 0)) q + ∑ k : Fin 3, half (coordPartial i.succ (coordPartial j.succ fun q => T q k.succ k.succ)) q) / 2
    - half (coordPartial 0 (coordPartial i.succ fun q => T q 0 j.succ)) q - half (coordPartial 0 (coordPartial j.succ fun q => T q 0 i.succ)) q) := by
  have sm : ∀ a b, ContDiffAt ℝ 2 (fun q => ownOdd T q a b) q := fun a b => (contDiff_infty.1 (contDiff_const.mul (half_smooth (hT.src a b))) 2).contDiffAt
  have n0 : ∀ k : Fin 3, (0 : Fin 4) ≠ k.succ := fun k => (Fin.succ_ne_zero k).symm
  rw [tideOf, two_unbar sm, two_unbar sm, two_unbar sm, two_unbar sm]
  simp only [ownOdd_dd hT, Fin.sum_univ_succ (n := 3), if_neg (n0 _), if_true, sg, Fin.succ_ne_zero, if_false, Fin.succ_inj, one3]
  split_ifs <;> simp only [Fin.sum_univ_three] <;> ring
end tide

/-! ## 5. Its value where the bodies are -/

section value
variable {T : MetricField 4}

theorem late_d {f : Coord 4 → ℝ} (hf : Src f) (n : ℕ) (a : Fin 4) : late n (coordPartial a f) = coordPartial a (late n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [late_succ, ih, late_succ]; funext q
    exact coordPartial_comm (by exact_mod_cast (contDiff_infty.1 (hf.late n).smooth 2).contDiffAt) 0 a

/-- **The fifth change of the second moment.** -/
def quint (T : MetricField 4) (i j : Fin 3) (t : ℝ) : ℝ := slice (fun q => q i.succ * q j.succ * late 5 (fun q => T q 0 0) q) t

/-- The square of the distance from `x`. -/
def away2 (x : Coord 3) (q : Coord 4) : ℝ := dist2 (x - space q)

theorem away2_smooth (x : Coord 3) : ContDiff ℝ ∞ (away2 x) := by unfold away2 dist2; simp only [Pi.sub_apply, space_apply]; fun_prop

theorem gap_d (x : Coord 3) (i k : Fin 3) (q : Coord 4) : coordPartial i.succ (fun q : Coord 4 => x k - q k.succ) q = -one3 i k := by
  have e : (fun q : Coord 4 => x k - q k.succ) = fun q => x k + (-1 : ℝ) * q k.succ := funext fun q => by ring
  have z : coordPartial i.succ (fun _ : Coord 4 => x k) q = 0 := by simp [coordPartial]
  rw [e, coordPartial_add (by fun_prop) (by fun_prop), z, coordPartial_const_mul, coord_d, one3]; ring

theorem away2_d (x : Coord 3) (i : Fin 3) (q : Coord 4) : coordPartial i.succ (away2 x) q = -2 * (x i - q i.succ) := by
  have e : away2 x = fun q => ∑ k : Fin 3, (x k - q k.succ) * (x k - q k.succ) := funext fun q => by rw [away2, dist2, Fin.sum_univ_three]; simp only [Pi.sub_apply, space_apply]; ring
  rw [e, coordPartial_sum Finset.univ fun k _ => by fun_prop]
  simp only [fun k => coordPartial_mul (f := fun q : Coord 4 => x k - q k.succ) (h := fun q : Coord 4 => x k - q k.succ) (p := q) (by fun_prop) (by fun_prop) i.succ, gap_d]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [one3, Ne.symm hk]) (fun h => absurd (Finset.mem_univ i) h)]
  simp [one3]; ring

/-- Both changes along space put on the weight. -/
theorem slice_parts2 {g w : Coord 4 → ℝ} (hg : Src g) (hw : ContDiff ℝ ∞ w) (i j : Fin 3) (t : ℝ) : slice (fun q => w q * coordPartial i.succ (coordPartial j.succ g) q) t = slice (fun q => coordPartial j.succ (coordPartial i.succ w) q * g q) t := by
  rw [slice_parts (hg.d _) hw, slice_parts hg (d_smooth hw _), neg_neg]

theorem away2_dd (x : Coord 3) (i j : Fin 3) (q : Coord 4) : coordPartial j.succ (coordPartial i.succ (away2 x)) q = 2 * one3 i j := by
  rw [show coordPartial i.succ (away2 x) = fun q => (-2 : ℝ) * (x i - q i.succ) from funext fun q => away2_d x i q, coordPartial_const_mul, gap_d]
  rw [show one3 j i = one3 i j by unfold one3; simp [eq_comm]]; ring

theorem away4_dd (x : Coord 3) (i j : Fin 3) (q : Coord 4) : coordPartial j.succ (coordPartial i.succ fun q => away2 x q ^ 2) q = 8 * ((x i - q i.succ) * (x j - q j.succ)) + 4 * one3 i j * away2 x q := by
  have dw : DifferentiableAt ℝ (away2 x) q := (away2_smooth x).differentiable (by simp) q
  have e : coordPartial i.succ (fun q => away2 x q ^ 2) = fun q => (-4 : ℝ) * (away2 x q * (x i - q i.succ)) := funext fun q => by
    have dw : DifferentiableAt ℝ (away2 x) q := (away2_smooth x).differentiable (by simp) q
    rw [show (fun q => away2 x q ^ 2) = fun q => away2 x q * away2 x q from funext fun q => sq _, coordPartial_mul dw dw, away2_d]; ring
  rw [e, coordPartial_const_mul, coordPartial_mul dw (by fun_prop), away2_d, gap_d, show one3 j i = one3 i j by unfold one3; simp [eq_comm]]; ring

/-- The moments of the fifth change, seen from `x`, are those seen from the centre. -/
theorem quint_from (hT : Stress T) (x : Coord 3) (i j : Fin 3) (t : ℝ) : slice (fun q => (x i - q i.succ) * (x j - q j.succ) * late 5 (fun q => T q 0 0) q) t = quint T i j t := by
  set g := late 5 fun q => T q 0 0 with hg
  have sg' : Src g := (hT.src 0 0).late 5
  have cx : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : Coord 4 => q k.succ := fun k => by fun_prop
  have m0 : slice g t = 0 := by
    have := mass_kept (rates_stress hT 4) 0 t; rw [hg, late_succ]; exact this
  have m1 : ∀ k : Fin 3, slice (fun q => q k.succ * g q) t = 0 := fun k => by
    have := first_second (rates_stress hT 3) k t; rw [hg, late_succ, late_succ]; exact this
  have e : (fun q => (x i - q i.succ) * (x j - q j.succ) * g q) = fun q => (x i * x j * g q + -(x i) * (q j.succ * g q)) + (-(x j) * (q i.succ * g q) + q i.succ * q j.succ * g q) := funext fun q => by ring
  rw [e, slice_add ((sg'.smul _).add ((sg'.mul (cx j)).smul _)) (((sg'.mul (cx i)).smul _).add (sg'.mul ((cx i).mul (cx j)))), slice_add (sg'.smul _) ((sg'.mul (cx j)).smul _), slice_add ((sg'.mul (cx i)).smul _) (sg'.mul ((cx i).mul (cx j))),
    slice_mul, slice_mul, slice_mul, m0, m1, m1, quint]; ring

theorem away_quint (hT : Stress T) (x : Coord 3) (t : ℝ) : slice (fun q => away2 x q * late 5 (fun q => T q 0 0) q) t = ∑ k : Fin 3, quint T k k t := by
  have sg' : Src (late 5 fun q => T q 0 0) := (hT.src 0 0).late 5
  have e : (fun q => away2 x q * late 5 (fun q => T q 0 0) q) = fun q => ∑ k : Fin 3, (x k - q k.succ) * (x k - q k.succ) * late 5 (fun q => T q 0 0) q := funext fun q => by
    rw [← Finset.sum_mul, away2, dist2, Fin.sum_univ_three]; simp only [Pi.sub_apply, space_apply]; ring
  rw [e, slice_sum _ fun k _ => sg'.mul (by fun_prop)]; exact Finset.sum_congr rfl fun k _ => quint_from hT x k k t

/-- **The four kinds of sums.** -/
theorem sum_a (hT : Stress T) (x : Coord 3) (i j : Fin 3) (t : ℝ) : ∑ k ∈ Finset.range 3, ((2 * k + 1).factorial : ℝ)⁻¹ * slice (fun q => dist2 (x - space q) ^ k * late (2 * k + 1) (coordPartial i.succ (coordPartial j.succ fun q => T q 0 0)) q) t = 1 / 120 * (8 * quint T i j t + 4 * one3 i j * ∑ k : Fin 3, quint T k k t) := by
  have s := hT.src 0 0
  have L : ∀ n, late n (coordPartial i.succ (coordPartial j.succ fun q => T q 0 0)) = coordPartial i.succ (coordPartial j.succ (late n fun q => T q 0 0)) := fun n => by rw [late_d (s.d _), late_d s]
  have z0 : slice (fun q => dist2 (x - space q) ^ 0 * coordPartial i.succ (coordPartial j.succ (late (2 * 0 + 1) fun q => T q 0 0)) q) t = 0 := by
    simp only [pow_zero, one_mul]; exact slice_div ((s.late _).d _) i t
  have z1 : slice (fun q => dist2 (x - space q) ^ 1 * coordPartial i.succ (coordPartial j.succ (late (2 * 1 + 1) fun q => T q 0 0)) q) t = 0 := by
    simp only [pow_one]
    have := slice_parts2 (s.late 3) (away2_smooth x) i j t
    simp only [away2_dd, slice_mul] at this
    have m := mass_kept (rates_stress hT 2) 0 t
    exact this.trans (by rw [show slice (late 3 fun q => T q 0 0) t = 0 by rw [late_succ]; exact m, mul_zero])
  have z2 : slice (fun q => dist2 (x - space q) ^ 2 * coordPartial i.succ (coordPartial j.succ (late (2 * 2 + 1) fun q => T q 0 0)) q) t = 8 * quint T i j t + 4 * one3 i j * ∑ k : Fin 3, quint T k k t := by
    have := slice_parts2 (s.late 5) ((away2_smooth x).pow 2) i j t
    have w := fun q => away4_dd x i j q
    rw [show (fun q => coordPartial j.succ (coordPartial i.succ fun q => away2 x q ^ 2) q * late 5 (fun q => T q 0 0) q) = fun q => 8 * ((x i - q i.succ) * (x j - q j.succ) * late 5 (fun q => T q 0 0) q) + 4 * one3 i j * (away2 x q * late 5 (fun q => T q 0 0) q) from funext fun q => by rw [w]; ring,
      slice_add (((s.late 5).mul (by fun_prop)).smul _) (((s.late 5).mul (away2_smooth x)).smul _), slice_mul, slice_mul, quint_from hT, away_quint hT] at this
    exact this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, L, z0, z1, z2]
  norm_num [Nat.factorial]

theorem sum_b (hT : Stress T) (x : Coord 3) (t : ℝ) : ∑ k ∈ Finset.range 2, ((2 * k + 1).factorial : ℝ)⁻¹ * slice (fun q => dist2 (x - space q) ^ k * late (2 * k + 1) (coordPartial 0 (coordPartial 0 fun q => T q 0 0)) q) t = 1 / 6 * ∑ k : Fin 3, quint T k k t := by
  have L : ∀ n, late n (coordPartial 0 (coordPartial 0 fun q => T q 0 0)) = late (n + 2) fun q => T q 0 0 := fun n => by rw [← late_add n 2]; rfl
  have z0 : slice (fun q => dist2 (x - space q) ^ 0 * late (2 * 0 + 1 + 2) (fun q => T q 0 0) q) t = 0 := by
    simp only [pow_zero, one_mul]; have m := mass_kept (rates_stress hT 2) 0 t; show slice (late 3 fun q => T q 0 0) t = 0; rw [late_succ]; exact m
  have z1 : slice (fun q => dist2 (x - space q) ^ 1 * late (2 * 1 + 1 + 2) (fun q => T q 0 0) q) t = ∑ k : Fin 3, quint T k k t := by
    simp only [pow_one]; exact away_quint hT x t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, L, z0, z1]
  norm_num [Nat.factorial]

theorem sum_c (hT : Stress T) (x : Coord 3) (i j : Fin 3) (t : ℝ) : ∑ k ∈ Finset.range 2, ((2 * k + 1).factorial : ℝ)⁻¹ * slice (fun q => dist2 (x - space q) ^ k * late (2 * k + 1) (coordPartial 0 (coordPartial i.succ fun q => T q 0 j.succ)) q) t = -(1 / 3) * slice (fun q => q i.succ * late 4 (fun q => T q 0 j.succ) q) t := by
  have s := hT.src 0 j.succ
  have L : ∀ n, late n (coordPartial 0 (coordPartial i.succ fun q => T q 0 j.succ)) = coordPartial i.succ (late (n + 1) fun q => T q 0 j.succ) := fun n => by
    rw [show coordPartial 0 (coordPartial i.succ fun q => T q 0 j.succ) = late 1 (coordPartial i.succ fun q => T q 0 j.succ) from rfl, late_add, late_d s]
  have z0 : slice (fun q => dist2 (x - space q) ^ 0 * coordPartial i.succ (late (2 * 0 + 1 + 1) fun q => T q 0 j.succ) q) t = 0 := by
    simp only [pow_zero, one_mul]; exact slice_div (s.late _) i t
  have z1 : slice (fun q => dist2 (x - space q) ^ 1 * coordPartial i.succ (late (2 * 1 + 1 + 1) fun q => T q 0 j.succ) q) t = -2 * slice (fun q => q i.succ * late 4 (fun q => T q 0 j.succ) q) t := by
    simp only [pow_one]
    have p := slice_parts (s.late 4) (away2_smooth x) i t
    have m : slice (late 4 fun q => T q 0 j.succ) t = 0 := by rw [late_succ]; exact mass_kept (rates_stress hT 3) j.succ t
    rw [show (fun q => coordPartial i.succ (away2 x) q * late 4 (fun q => T q 0 j.succ) q) = fun q => (-2 * x i) * late 4 (fun q => T q 0 j.succ) q + 2 * (q i.succ * late 4 (fun q => T q 0 j.succ) q) from funext fun q => by rw [away2_d]; ring,
      slice_add ((s.late 4).smul _) (((s.late 4).mul (by fun_prop)).smul _), slice_mul, slice_mul, m] at p
    exact p.trans (by ring)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, L, z0, z1]
  norm_num [Nat.factorial]; ring

theorem sum_d (hT : Stress T) (x : Coord 3) (i j : Fin 3) (t : ℝ) : ∑ k ∈ Finset.range 1, ((2 * k + 1).factorial : ℝ)⁻¹ * slice (fun q => dist2 (x - space q) ^ k * late (2 * k + 1) (coordPartial 0 (coordPartial 0 fun q => T q i.succ j.succ)) q) t = 1 / 2 * quint T i j t := by
  have h := second_second (rates_stress hT 3) i j t
  have q5 : quint T i j t = 2 * slice (late 3 fun q => T q i.succ j.succ) t := by
    rw [quint]; rw [late_succ, late_succ]; exact h
  have L : late 1 (coordPartial 0 (coordPartial 0 fun q => T q i.succ j.succ)) = late 3 fun q => T q i.succ j.succ := rfl
  rw [q5, Finset.sum_range_one]
  simp only [pow_zero, one_mul, mul_zero, zero_add, L]; norm_num [Nat.factorial]
  show slice (late 3 fun q => T q i.succ j.succ) t = _; ring

theorem sum_e (hT : Stress T) (x : Coord 3) (i j k : Fin 3) (t : ℝ) : ∑ l ∈ Finset.range 2, ((2 * l + 1).factorial : ℝ)⁻¹ * slice (fun q => dist2 (x - space q) ^ l * late (2 * l + 1) (coordPartial i.succ (coordPartial j.succ fun q => T q k.succ k.succ)) q) t = 1 / 6 * one3 i j * quint T k k t := by
  have s := hT.src k.succ k.succ
  have L : ∀ n, late n (coordPartial i.succ (coordPartial j.succ fun q => T q k.succ k.succ)) = coordPartial i.succ (coordPartial j.succ (late n fun q => T q k.succ k.succ)) := fun n => by rw [late_d (s.d _), late_d s]
  have z0 : slice (fun q => dist2 (x - space q) ^ 0 * coordPartial i.succ (coordPartial j.succ (late (2 * 0 + 1) fun q => T q k.succ k.succ)) q) t = 0 := by
    simp only [pow_zero, one_mul]; exact slice_div ((s.late _).d _) i t
  have z1 : slice (fun q => dist2 (x - space q) ^ 1 * coordPartial i.succ (coordPartial j.succ (late (2 * 1 + 1) fun q => T q k.succ k.succ)) q) t = one3 i j * quint T k k t := by
    simp only [pow_one]
    have p := slice_parts2 (s.late 3) (away2_smooth x) i j t
    simp only [away2_dd, slice_mul] at p
    have h := second_second (rates_stress hT 3) k k t
    have q5 : quint T k k t = 2 * slice (late 3 fun q => T q k.succ k.succ) t := by rw [quint]; rw [late_succ, late_succ]; exact h
    refine p.trans ?_; rw [q5]; ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, L, z0, z1]
  norm_num [Nat.factorial]; ring

/-- The supports of all changes. -/
theorem supp_d {f : Coord 4 → ℝ} {A : ℝ} (h : ∀ q, f q ≠ 0 → ‖space q‖ ≤ A) (a : Fin 4) : ∀ q, coordPartial a f q ≠ 0 → ‖space q‖ ≤ A := fun q hq => fderiv_supp h q fun e => hq (by rw [coordPartial, e]; rfl)

theorem supp_late {f : Coord 4 → ℝ} {A : ℝ} (h : ∀ q, f q ≠ 0 → ‖space q‖ ≤ A) : ∀ n q, late n f q ≠ 0 → ‖space q‖ ≤ A := fun n => by
  induction n with
  | zero => exact h
  | succ n ih => rw [late_succ]; exact supp_d ih 0

/-- **The tide of their own field where the bodies are**: two fifths of the fifth change of the second moment without its trace, the same at every place, up to what changes in the seventh order. -/
theorem own_tide_near (hT : Stress T) {A E : ℝ} (A0 : 0 ≤ A) (hA : ∀ a b q, T q a b ≠ 0 → ‖space q‖ ≤ A) {Ca Cb Cc Cd Ce : ℝ}
    (ha : ∀ i j : Fin 3, ∀ q, |late 7 (coordPartial i.succ (coordPartial j.succ fun q => T q 0 0)) q| ≤ Ca) (hb : ∀ q, |late 5 (coordPartial 0 (coordPartial 0 fun q => T q 0 0)) q| ≤ Cb)
    (hc : ∀ i j : Fin 3, ∀ q, |late 5 (coordPartial 0 (coordPartial i.succ fun q => T q 0 j.succ)) q| ≤ Cc) (hd : ∀ i j : Fin 3, ∀ q, |late 3 (coordPartial 0 (coordPartial 0 fun q => T q i.succ j.succ)) q| ≤ Cd)
    (he : ∀ i j k : Fin 3, ∀ q, |late 5 (coordPartial i.succ (coordPartial j.succ fun q => T q k.succ k.succ)) q| ≤ Ce)
    (ea : (2 * A) ^ 3 * (Ca * (6 * A) ^ 6) ≤ E) (eb : (2 * A) ^ 3 * (Cb * (6 * A) ^ 4) ≤ E) (ec : (2 * A) ^ 3 * (Cc * (6 * A) ^ 4) ≤ E) (ed : (2 * A) ^ 3 * (Cd * (6 * A) ^ 2) ≤ E) (ee : (2 * A) ^ 3 * (Ce * (6 * A) ^ 4) ≤ E)
    {x : Coord 3} (hx : ‖x‖ ≤ A) (i j : Fin 3) (t : ℝ) :
    |tideOf (unbar (ownOdd T)) i j (ev t x) - 2 / 5 * (quint T i j t - one3 i j / 3 * ∑ k : Fin 3, quint T k k t)| ≤ 17 * E := by
  have S := hT.src
  have sA : ∀ a b k l n q, late n (coordPartial k (coordPartial l fun q => T q a b)) q ≠ 0 → ‖space q‖ ≤ A := fun a b k l => supp_late (supp_d (supp_d (hA a b) l) k)
  have a1 := half_near (((S 0 0).d j.succ).d i.succ) A0 3 (sA 0 0 i.succ j.succ) (ha i j) hx t
  have b1 := half_near (((S 0 0).d 0).d 0) A0 2 (sA 0 0 0 0) hb hx t
  have c1 := half_near (((S 0 j.succ).d i.succ).d 0) A0 2 (sA 0 j.succ 0 i.succ) (hc i j) hx t
  have c2 := half_near (((S 0 i.succ).d j.succ).d 0) A0 2 (sA 0 i.succ 0 j.succ) (hc j i) hx t
  have d1 := fun i j : Fin 3 => half_near (((S i.succ j.succ).d 0).d 0) A0 1 (sA i.succ j.succ 0 0) (hd i j) hx t
  have e1 := fun k : Fin 3 => half_near (((S k.succ k.succ).d j.succ).d i.succ) A0 2 (sA k.succ k.succ i.succ j.succ) (he i j k) hx t
  rw [sum_a hT] at a1; rw [sum_b hT] at b1; rw [sum_c hT] at c1 c2
  simp only [sum_d hT] at d1; simp only [sum_e hT] at e1
  have m := second_kept (rates_stress hT 4) i j t
  have m' : quint T i j t = -(slice (fun q => q j.succ * late 4 (fun q => T q 0 i.succ) q) t + slice (fun q => q i.succ * late 4 (fun q => T q 0 j.succ) q) t) := by rw [quint, late_succ]; exact m
  have a2 := abs_le.1 (a1.trans ea); have b2 := abs_le.1 (b1.trans eb); have c3 := abs_le.1 (c1.trans ec); have c4 := abs_le.1 (c2.trans ec)
  have d2 := abs_le.1 ((d1 i j).trans ed)
  have d3 := fun k => abs_le.1 ((d1 k k).trans ed)
  have e2 := fun k => abs_le.1 ((e1 k).trans ee)
  have d30 := d3 0; have d31 := d3 1; have d32 := d3 2
  have e20 := e2 0; have e21 := e2 1; have e22 := e2 2
  rw [ownOdd_tide hT]
  simp only [Fin.sum_univ_three] at a2 b2 ⊢
  have o : one3 i j = 0 ∨ one3 i j = 1 := by unfold one3; split_ifs <;> simp
  rw [abs_le]
  rcases o with o | o <;> rw [o] at a2 e20 e21 e22 ⊢ <;> constructor <;> linarith [a2.1, a2.2, b2.1, b2.2, c3.1, c3.2, c4.1, c4.2, d2.1, d2.2, d30.1, d30.2, d31.1, d31.2, d32.1, d32.2, e20.1, e20.2, e21.1, e21.2, e22.1, e22.2]
end value

end RH.PairWaves

end

#print axioms RH.PairWaves.half_wave
#print axioms RH.PairWaves.odd_chain
#print axioms RH.PairWaves.half_near
#print axioms RH.PairWaves.rates_stress
#print axioms RH.PairWaves.first_second
#print axioms RH.PairWaves.second_second
#print axioms RH.PairWaves.tide_gauge
#print axioms RH.PairWaves.ownOdd_vacuum
#print axioms RH.PairWaves.own_tide_near
