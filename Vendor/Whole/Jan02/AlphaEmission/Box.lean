import Vendor.Whole.Jan01.PairWaves.Sky
import Vendor.Whole.Dec29.SpinSlip.PhotonCount
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The standing waves of a box, and the sum over them

Tom, 2027-01-02: "Write that join". For `Emission.lean`: the sum over the waves of light in a box with its frequencies between `a` and `b`, as the box grows.

* `waves a b n`: the waves `k` that fit in a box of side `2πn` closed on itself, `k` in `(1/n)ℤ³`, with `a ≤ |k| ≤ b`. There are finitely many (`waves_finite`).
* **`sky_axis`**: over the sky, an even function of the cosine with one axis adds up to `2π` times its integral over the cosine.
* `share α η a k`: what the wave `k` and its two directions take of a charge that is kicked to the rapidity `η`, times `n³`; it is worked out in `Emission.lean`.
* **`box_sum`**: as the box grows, the shares add to `given α η · log (b/a)`, with the `given` of `RH.SpinSlip`: the mean number for each e-fold of frequency, times the e-folds between `a` and `b`.

**How.** Mathlib's sum over the points of a fine lattice (`tendsto_tsum_div_pow_atTop_integral`); distance and direction from `RH.PairWaves.polar`; the zonal integral from the moments of the sky and Weierstrass.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlphaEmission

open Real Filter Topology MeasureTheory Set WithLp RH.PairWaves
open scoped Pointwise

/-! ## 1. The sky round an axis -/

/-- `0, 0, 2m`. -/
def twice (m : ℕ) : Fin 3 → ℕ := ![0, 0, 2 * m]

theorem bell_pos (m : ℕ) : 0 < bell (2 * m) := by
  induction m with
  | zero => rw [mul_zero, bell_zero]; exact sqrt_pos.2 pi_pos
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by ring, bell_step]; positivity

theorem sky_pow (m : ℕ) : sky (fun n => (n 2 ^ 2) ^ m) = 4 * π / (2 * m + 1) := by
  have t : ∑ a, twice m a = 2 * m := by simp [twice, Fin.sum_univ_three]
  have h := sky_mono (twice m) (by rw [t]; exact even_two_mul m)
  have q : mono (twice m) = fun n => (n 2 ^ 2) ^ m := funext fun y => by simp [mono, twice, Fin.prod_univ_three, pow_mul]
  have s : √π * √π = π := mul_self_sqrt pi_pos.le
  have w : ∏ a, bell (twice m a) = π * bell (2 * m) := by
    rw [Fin.prod_univ_three, show twice m 0 = 0 from rfl, show twice m 1 = 0 from rfl, show twice m 2 = 2 * m from rfl, bell_zero, s]
  rw [t, q, bell_step, w] at h
  have b := (bell_pos m).ne'
  have c : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  push_cast at h
  have : bell (2 * m) * ((2 * m + 1) * sky (fun n => (n 2 ^ 2) ^ m) - 4 * π) = 0 := by linear_combination 4 * h
  rw [eq_div_iff c]; linear_combination (mul_eq_zero.1 this).resolve_left b

theorem sky_poly (p : Polynomial ℝ) : sky (fun n => p.eval (n 2 ^ 2)) = 2 * π * ∫ c in (-1 : ℝ)..1, p.eval (c ^ 2) := by
  simp only [Polynomial.eval_eq_sum_range]
  rw [sky_sum (Finset.range (p.natDegree + 1)) (fun i => p.coeff i) (F := fun i n => (n 2 ^ 2) ^ i) (fun i _ => by fun_prop),
    intervalIntegral.integral_finsetSum (fun i _ => (by fun_prop : Continuous fun c : ℝ => p.coeff i * (c ^ 2) ^ i).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∫ c in (-1 : ℝ)..1, (c ^ 2) ^ i = 2 / (2 * i + 1) := by
    simp only [← pow_mul]
    rw [integral_pow, one_pow, Odd.neg_one_pow ⟨i, rfl⟩]; push_cast; ring
  rw [sky_pow, intervalIntegral.integral_const_mul, h]; ring

/-- **The sky round an axis**: an even function of the cosine adds up to `2π` times its integral over the cosine. -/
theorem sky_axis {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ c, f (-c) = f c) : sky (fun n => f (n 2)) = 2 * π * ∫ c in (-1 : ℝ)..1, f c := by
  have hπ := pi_pos
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun s => f √s) (by fun_prop) (ε / (8 * π)) (by positivity)
  set d := ε / (8 * π) with hd
  have near : ∀ c : ℝ, c ^ 2 ≤ 1 → |p.eval (c ^ 2) - f c| ≤ d := fun c hc => by
    have h := (hp (c ^ 2) ⟨sq_nonneg _, hc⟩).le
    have g : f √(c ^ 2) = f c := by rw [sqrt_sq_eq_abs]; rcases abs_choice c with h | h <;> rw [h]; exact he c
    simpa only [g] using h
  have sq : ∀ n : Fin 3 → ℝ, ∑ a, n a ^ 2 = 1 → n 2 ^ 2 ≤ 1 := fun n hn => by rw [Fin.sum_univ_three] at hn; nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  have cp : Continuous fun n : Fin 3 → ℝ => p.eval (n 2 ^ 2) := p.continuous.comp (by fun_prop)
  have cf : Continuous fun n : Fin 3 → ℝ => f (n 2) := by fun_prop
  have k : sky (fun _ => d) = d * (4 * π) := by rw [← sky_one, ← sky_mul]; simp
  have u1 : sky (fun n => f (n 2)) ≤ sky (fun n => p.eval (n 2 ^ 2)) + d * (4 * π) := by
    rw [← k, ← sky_add cp continuous_const]
    exact sky_mono_le cf (cp.add continuous_const) fun n hn => by linarith [(abs_le.1 (near _ (sq n hn))).1]
  have u2 : sky (fun n => p.eval (n 2 ^ 2)) ≤ sky (fun n => f (n 2)) + d * (4 * π) := by
    rw [← k, ← sky_add cf continuous_const]
    exact sky_mono_le cp (cf.add continuous_const) fun n hn => by linarith [(abs_le.1 (near _ (sq n hn))).2]
  have cp1 : Continuous fun c : ℝ => p.eval (c ^ 2) := p.continuous.comp (by fun_prop)
  have v : |(∫ c in (-1 : ℝ)..1, p.eval (c ^ 2)) - ∫ c in (-1 : ℝ)..1, f c| ≤ d * 2 := by
    rw [← intervalIntegral.integral_sub (cp1.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1) (C := d) (f := fun c => p.eval (c ^ 2) - f c) fun c hc => by
      rw [uIoc_of_le (by norm_num)] at hc
      exact near c (by nlinarith [hc.1, hc.2])
    norm_num at this ⊢; exact this
  rw [sky_poly] at u1 u2
  have e1 : d * (8 * π) = ε := by rw [hd]; field_simp
  obtain ⟨v1, v2⟩ := abs_le.1 v
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

/-! ## 2. The waves that fit -/

/-- The length of `k`: the frequency of the wave. -/
def freq (k : Fin 3 → ℝ) : ℝ := ‖toLp 2 k‖

theorem freq_cont : Continuous freq := continuous_norm.comp (PiLp.continuous_toLp 2 _)

theorem freq_sq (k : Fin 3 → ℝ) : freq k ^ 2 = ∑ j, k j ^ 2 := norm_sq3 k

theorem freq_nonneg (k : Fin 3 → ℝ) : 0 ≤ freq k := norm_nonneg _

theorem abs_le_freq (k : Fin 3 → ℝ) (i : Fin 3) : |k i| ≤ freq k := by
  refine abs_le_of_sq_le_sq ?_ (freq_nonneg k)
  rw [freq_sq]; exact Finset.single_le_sum (f := fun j => k j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The frequencies from `a` to `b`. -/
def shell (a b : ℝ) : Set (Fin 3 → ℝ) := {k | a ≤ freq k ∧ freq k ≤ b}

theorem shell_closed (a b : ℝ) : IsClosed (shell a b) := (isClosed_le continuous_const freq_cont).inter (isClosed_le freq_cont continuous_const)

theorem shell_bounded (a b : ℝ) : Bornology.IsBounded (shell a b) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max b 0, fun k hk => ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  exact fun i => (abs_le_freq k i).trans (hk.2.trans (le_max_left _ _))

theorem level_null (r : ℝ) : volume {k : Fin 3 → ℝ | freq k = r} = 0 := by
  have h := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage (s := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r) Metric.isClosed_sphere.measurableSet.nullMeasurableSet
  rw [Measure.addHaar_sphere] at h
  rw [← h]; congr 1; ext k; simp [freq]

theorem shell_edge (a b : ℝ) : volume (frontier (shell a b)) = 0 := by
  refine measure_mono_null (t := {k | freq k = a} ∪ {k | freq k = b}) (fun k hk => ?_) (measure_union_null (level_null a) (level_null b))
  rw [(shell_closed a b).frontier_eq] at hk
  by_contra hne
  rw [mem_union, not_or] at hne
  refine hk.2 (mem_interior.2 ⟨{k | a < freq k} ∩ {k | freq k < b}, fun q hq => ⟨hq.1.le, hq.2.le⟩,
    (isOpen_lt continuous_const freq_cont).inter (isOpen_lt freq_cont continuous_const), ⟨lt_of_le_of_ne hk.1.1 (Ne.symm hne.1), lt_of_le_of_ne hk.1.2 hne.2⟩⟩)

/-- **The waves of light in a box of side `2πn`**, closed on itself, with frequencies from `a` to `b`: a whole number of them fits along each side. -/
def waves (a b : ℝ) (n : ℕ) : Set (Fin 3 → ℝ) := shell a b ∩ (n : ℝ)⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin 3))) : Set (Fin 3 → ℝ))

theorem mem_waves {a b : ℝ} {n : ℕ} (hn : n ≠ 0) {k : Fin 3 → ℝ} : k ∈ waves a b n ↔ (a ≤ freq k ∧ freq k ≤ b) ∧ ∀ i, ∃ z : ℤ, k i = z / n := by
  haveI : NeZero n := ⟨hn⟩
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine and_congr Iff.rfl ?_
  have h := BoxIntegral.unitPartition.mem_smul_span_iff (n := n) (v := k)
  refine h.trans (forall_congr' fun i => exists_congr fun z => ?_)
  rw [eq_div_iff h0, eq_comm, mul_comm]; rfl

theorem waves_finite (a b : ℝ) (n : ℕ) : (waves a b n).Finite := by
  let B := Pi.basisFun ℝ (Fin 3)
  have hb : Bornology.IsBounded ((n : ℝ) • shell a b ∪ {0}) := ((shell_bounded a b).smul₀ _).union Bornology.isBounded_singleton
  refine ((ZSpan.setFinite_inter B hb).smul_set (a := (n : ℝ)⁻¹)).subset fun k hk => ?_
  obtain ⟨hs, y, hy, rfl⟩ := hk
  refine ⟨if n = 0 then 0 else y, ?_, ?_⟩
  · split_ifs with h
    · exact ⟨Or.inr rfl, Submodule.zero_mem _⟩
    · refine ⟨Or.inl ⟨_, hs, ?_⟩, hy⟩
      show (n : ℝ) • (n : ℝ)⁻¹ • y = y
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 h), one_smul]
  · split_ifs with h
    · simp [h]
    · rfl

instance (a b : ℝ) (n : ℕ) : Fintype (waves a b n) := (waves_finite a b n).fintype

/-! ## 3. The sum -/

/-- What a wave takes, times `n³`, written so that it is continuous also where `|k| < a`. -/
def share (α η a : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  α * tanh η ^ 2 / (8 * π ^ 2) * (1 - (k 2 / max (freq k) a) ^ 2) / max (freq k) a * (1 / (max (freq k) a - tanh η * k 2) ^ 2 + 1 / (max (freq k) a + tanh η * k 2) ^ 2)

theorem slower (η : ℝ) {w x : ℝ} (hw : 0 < w) (hx : |x| ≤ w) : |tanh η * x| < w := by
  have h := abs_tanh_lt_one η
  rw [abs_mul]
  rcases (abs_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hw
  · nlinarith [abs_nonneg (tanh η)]

theorem share_cont (α η : ℝ) {a : ℝ} (ha : 0 < a) : Continuous (share α η a) := by
  have hm : Continuous fun k => max (freq k) a := freq_cont.max continuous_const
  have h2 : Continuous fun k : Fin 3 → ℝ => k 2 := continuous_apply 2
  have p : ∀ k, 0 < max (freq k) a := fun k => lt_max_of_lt_right ha
  have q := fun k => abs_lt.1 (slower η (p k) ((abs_le_freq k 2).trans (le_max_left _ a)))
  unfold share
  refine ((continuous_const.mul (continuous_const.sub ((h2.div hm fun k => (p k).ne').pow 2))).div hm fun k => (p k).ne').mul
    ((continuous_const.div ((hm.sub (continuous_const.mul h2)).pow 2) fun k => ?_).add (continuous_const.div ((hm.add (continuous_const.mul h2)).pow 2) fun k => ?_))
  · have := (q k).2; exact pow_ne_zero 2 (sub_pos.2 this).ne'
  · have := (q k).1; exact pow_ne_zero 2 (by have h : 0 < max (freq k) a + tanh η * k 2 := by linarith
                                             exact h.ne')

/-- A cosine, kept between `−1` and `1`. -/
def clip (c : ℝ) : ℝ := max (-1) (min 1 c)

theorem clip_mem (c : ℝ) : clip c ∈ Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
theorem clip_eq {c : ℝ} (h : c ∈ Icc (-1 : ℝ) 1) : clip c = c := by rw [clip, min_eq_right h.2, max_eq_right h.1]
theorem clip_neg (c : ℝ) : clip (-c) = -clip c := by
  simp only [clip, min_def, max_def]; split_ifs <;> linarith

open RH.SpinSlip in
/-- The kick, looked at from both ends of the axis. -/
def both (η c : ℝ) : ℝ := kick η (clip c) + kick η (-clip c)

open RH.SpinSlip in
theorem both_cont (η : ℝ) : Continuous (both η) := by
  have hc : Continuous clip := by unfold clip; fun_prop
  refine ((kick_cont η).comp_continuous hc clip_mem).add ((kick_cont η).comp_continuous hc.neg fun c => ?_)
  have := clip_mem c; exact ⟨by linarith [this.2], by linarith [this.1]⟩

open RH.SpinSlip in
theorem both_integral (η : ℝ) : ∫ c in (-1 : ℝ)..1, both η c = 2 * ∫ c in (-1 : ℝ)..1, kick η c := by
  have i1 : IntervalIntegrable (kick η) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by norm_num)]; exact kick_cont η
  have i2 : IntervalIntegrable (fun c => kick η (-c)) volume (-1) 1 := by
    have := (IntervalIntegrable.iff_comp_neg (f := kick η) (a := -1) (b := 1)).1 i1; simpa using this.symm
  have h : ∫ c in (-1 : ℝ)..1, both η c = ∫ c in (-1 : ℝ)..1, (kick η c + kick η (-c)) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le (by norm_num)] at hc
    simp only [both, clip_eq hc]
  have n : ∫ c in (-1 : ℝ)..1, kick η (-c) = ∫ c in (-1 : ℝ)..1, kick η c := by
    have := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (kick η); simpa using this
  rw [h, intervalIntegral.integral_add i1 i2, n]; ring

open RH.SpinSlip in
theorem kick_tanh (η : ℝ) {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : kick η c = tanh η ^ 2 * (1 - c ^ 2) / (1 - tanh η * c) ^ 2 := by
  have hc := (cosh_pos η).ne'
  have ha := (ahead_pos η h1 h2).ne'
  have e : 1 - tanh η * c = ahead η c / cosh η := by rw [tanh_eq_sinh_div_cosh, ahead]; field_simp
  rw [kick_sideways η h1 h2, e, tanh_eq_sinh_div_cosh]; field_simp

/-- **Distance and direction**: in the shell the share is `1/|k|³` times what the direction gets. -/
theorem share_split (α η : ℝ) {a : ℝ} (ha : 0 < a) {k : Fin 3 → ℝ} (hk : a ≤ freq k) :
    share α η a k = 1 / freq k ^ 3 * (α / (8 * π ^ 2) * both η (((freq k)⁻¹ • k) 2)) := by
  have hw : 0 < freq k := ha.trans_le hk
  have hc : (freq k)⁻¹ * k 2 ∈ Icc (-1 : ℝ) 1 := by
    have := abs_le.1 (abs_le_freq k 2)
    rw [inv_mul_eq_div]; exact ⟨by rw [le_div_iff₀ hw]; linarith, by rw [div_le_iff₀ hw]; linarith⟩
  have q := abs_lt.1 (slower η hw (abs_le_freq k 2))
  have q1 : freq k - tanh η * k 2 ≠ 0 := by linarith [q.2]
  have q2 : freq k + tanh η * k 2 ≠ 0 := by linarith [q.1]
  have hn : -((freq k)⁻¹ * k 2) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have e1 : 1 - tanh η * ((freq k)⁻¹ * k 2) = (freq k - tanh η * k 2) / freq k := by field_simp
  have e2 : 1 - tanh η * -((freq k)⁻¹ * k 2) = (freq k + tanh η * k 2) / freq k := by field_simp; ring
  rw [share, max_eq_left hk, both, Pi.smul_apply, smul_eq_mul, clip_eq hc, kick_tanh η hc.1 hc.2, kick_tanh η hn.1 hn.2, e1, e2]
  have := pi_pos.ne'
  field_simp

/-- From `a` to `b` there are `log (b/a)` e-folds. -/
theorem folds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∫ ρ in Ioi (0 : ℝ), ρ ^ 2 * (Icc a b).indicator (fun ρ => 1 / ρ ^ 3) ρ = log (b / a) := by
  have e : (Ioi (0 : ℝ)).EqOn (fun ρ => ρ ^ 2 * (Icc a b).indicator (fun ρ => 1 / ρ ^ 3) ρ) ((Icc a b).indicator fun ρ => 1 / ρ) := fun ρ hρ => by
    have : ρ ≠ 0 := (mem_Ioi.1 hρ).ne'
    by_cases h : ρ ∈ Icc a b
    · simp only [indicator_of_mem h]; field_simp
    · simp only [indicator_of_notMem h, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Icc, inter_eq_right.2 fun ρ hρ => mem_Ioi.2 (ha.trans_le hρ.1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_one_div_of_pos ha (ha.trans_le hab)]

open RH.SpinSlip in
/-- Over the whole shell. -/
theorem share_integral (α η : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∫ k in shell a b, share α η a k = given α η * log (b / a) := by
  have h := polar ((Icc a b).indicator fun ρ => 1 / ρ ^ 3) fun n => α / (8 * π ^ 2) * both η (n 2)
  have e : (shell a b).indicator (share α η a) = fun y : Fin 3 → ℝ => (Icc a b).indicator (fun ρ => 1 / ρ ^ 3) ‖toLp 2 y‖ * (α / (8 * π ^ 2) * both η ((‖toLp 2 y‖⁻¹ • y) 2)) := funext fun y => by
    by_cases hy : y ∈ shell a b
    · have hy' : ‖toLp 2 y‖ ∈ Icc a b := hy
      rw [indicator_of_mem hy, indicator_of_mem hy', share_split α η ha hy.1]; rfl
    · have hy' : ‖toLp 2 y‖ ∉ Icc a b := hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy', zero_mul]
  have he : ∀ c, both η (-c) = both η c := fun c => by rw [both, both, clip_neg, neg_neg, add_comm]
  rw [← integral_indicator (shell_closed a b).measurableSet, e, h, folds ha hab, sky_mul, sky_axis (both_cont η) he, both_integral, given]
  have := pi_pos.ne'
  field_simp; ring

open RH.SpinSlip in
/-- **The sum over the waves of the box**, as the box grows: the mean number for an e-fold of frequency, times the e-folds. -/
theorem box_sum (α η : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Tendsto (fun n : ℕ => ∑ k : waves a b n, share α η a k / (n : ℝ) ^ 3) atTop (𝓝 (given α η * log (b / a))) := by
  have h := tendsto_tsum_div_pow_atTop_integral (shell a b) (share α η a) (share_cont α η ha) (shell_bounded a b) (shell_closed a b).measurableSet (shell_edge a b)
  rw [share_integral α η ha hab] at h
  refine h.congr fun n => ?_
  rw [Fintype.card_fin, ← Finset.sum_div]; congr 1
  exact tsum_fintype (L := .unconditional _) (fun k : waves a b n => share α η a k)

end RH.AlphaEmission

end

#print axioms RH.AlphaEmission.sky_axis
#print axioms RH.AlphaEmission.box_sum
