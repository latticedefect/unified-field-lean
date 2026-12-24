import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Approach

/-!
# The expansion changes slowly in the volume

For a `Flow b v t₀`, `S = ∑ b`, `P = ∑ b'`:

* `Flow.vel_le`, `Flow.expan_le`: `|bᵢ'| ≤ K P`, and `P(s) ≤ K P(T)` for `s ≤ T`, `K = velK b v t₁`.
* `Flow.pair_accel`, `Flow.pot_le_pair`: for the sum `A = P − bₖ'` of two velocities, `A' = eₖ (2 eₖ − ∑ e)` and
  `V ≤ 2 P A − (3/2) A²`.
* `Flow.log_drop`: while `|S|` grows by the factor `1 + δ`, `log P` falls by at most `ε |S|`.
* `Flow.log_expan_small`: `log P = o(|S|)` toward the singularity.

On the proof path: the rescaled solution uses `−bᵢ + ½ log P`; this file shows that the shift `½ log P` disappears in the limit, so that
the limits are limits of `−b` itself.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

/-- The constant of the velocity bounds before `t₁`. -/
def velK (b v : Fin 3 → ℝ → ℝ) (t₁ : ℝ) : ℝ := 1 + 9 / 4 * exp (lu b v t₁)

theorem one_le_velK (b v : Fin 3 → ℝ → ℝ) (t₁ : ℝ) : 1 ≤ velK b v t₁ := by
  have := Real.exp_pos (lu b v t₁); unfold velK; linarith

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

theorem Flow.sq_le {s T t₁ : ℝ} (hs : s ≤ T) (hT : T ≤ t₁) (ht₁ : t₁ < t₀) :
    v 0 s ^ 2 + v 1 s ^ 2 + v 2 s ^ 2 ≤ (velK b v t₁ * expan v T) ^ 2 := by
  have h1 := h.velocity_bound hs (hT.trans_lt ht₁)
  have h2 := Real.exp_le_exp.2 (h.lu_mono hT ht₁)
  have h3 := one_le_velK b v t₁
  refine h1.trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : 1 + 9 / 4 * exp (lu b v T) ≤ velK b v t₁ := by unfold velK; linarith
  nlinarith

/-- **`|bᵢ'| ≤ K P`.** -/
theorem Flow.vel_le {t t₁ : ℝ} (ht : t ≤ t₁) (ht₁ : t₁ < t₀) (i : Fin 3) : |v i t| ≤ velK b v t₁ * expan v t := by
  have h1 := h.sq_le le_rfl ht ht₁
  have hP := h.pos t (ht.trans_lt ht₁)
  have hK := one_le_velK b v t₁
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [sq_nonneg (v 0 t), sq_nonneg (v 1 t), sq_nonneg (v 2 t)]

/-- **`P(s) ≤ K P(T)`** for `s ≤ T`. -/
theorem Flow.expan_le {s T t₁ : ℝ} (hs : s ≤ T) (hT : T ≤ t₁) (ht₁ : t₁ < t₀) :
    expan v s ≤ velK b v t₁ * expan v T := by
  have hTt := hT.trans_lt ht₁
  have hP := h.pos T hTt
  have hK := one_le_velK b v t₁
  have h1 := h.energy_mono hs hTt
  rw [h.exp_lu hTt] at h1
  have h2 := (Real.exp_pos (4 / 3 * sumB b s)).le
  have h4 := Real.exp_le_exp.2 (h.lu_mono hT ht₁)
  have h3 : expan v s ^ 2 ≤ velK b v t₁ * expan v T ^ 2 := by
    have : (1 + 9 / 4 * exp (lu b v T)) * expan v T ^ 2 ≤ velK b v t₁ * expan v T ^ 2 :=
      mul_le_mul_of_nonneg_right (by unfold velK; linarith) (sq_nonneg _)
    linarith
  refine le_of_sq_le_sq (h3.trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- In terms of the volume the logarithms of the scale factors are Lipschitz. -/
theorem Flow.lip_vol {s t t₁ : ℝ} (hst : s ≤ t) (ht : t ≤ t₁) (ht₁ : t₁ < t₀) (i : Fin 3) :
    |b i t - b i s| ≤ velK b v t₁ * (sumB b t - sumB b s) := by
  have ht' := ht.trans_lt ht₁
  have a1 := mono_of_deriv (f := fun r => velK b v t₁ * sumB b r - b i r) (f' := fun r => velK b v t₁ * expan v r - v i r)
    (fun r hr => ((h.hasDerivAt_sumB hr).const_mul _).fun_sub (h.d1 r hr i)) hst ht' fun r hr =>
      sub_nonneg.2 ((le_abs_self _).trans (h.vel_le (hr.2.le.trans ht) ht₁ i))
  have a2 := mono_of_deriv (f := fun r => velK b v t₁ * sumB b r + b i r) (f' := fun r => velK b v t₁ * expan v r + v i r)
    (fun r hr => ((h.hasDerivAt_sumB hr).const_mul _).fun_add (h.d1 r hr i)) hst ht' fun r hr => by
      have := (abs_le.1 (h.vel_le (hr.2.le.trans ht) ht₁ i)).1
      linarith
  rw [abs_le]
  constructor <;> linarith

/-- `(P − bₖ')' = eₖ (2 eₖ − ∑ e)`. -/
theorem Flow.pair_accel {t : ℝ} (ht : t < t₀) (k : Fin 3) : HasDerivAt (fun r => expan v r - v k r)
    (exp (2 * b k t) * (2 * exp (2 * b k t) - (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)))) t := by
  refine ((h.hasDerivAt_expan ht).fun_sub (h.d2 t ht k)).congr_deriv ?_
  rw [wallForce_symm, pot, Fin.sum_univ_three]; ring

/-- `V ≤ 2 P A − (3/2) A²`, `A = P − bₖ'`. -/
theorem Flow.pot_le_pair {t : ℝ} (ht : t < t₀) (k : Fin 3) :
    pot b t ≤ 2 * expan v t * (expan v t - v k t) - 3 / 2 * (expan v t - v k t) ^ 2 := by
  have h1 := h.sum_sq ht
  have e : expan v t = v 0 t + v 1 t + v 2 t := rfl
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [e] at h1 ⊢
  · nlinarith [sq_nonneg (v 1 t - v 2 t)]
  · nlinarith [sq_nonneg (v 0 t - v 2 t)]
  · nlinarith [sq_nonneg (v 0 t - v 1 t)]

set_option maxHeartbeats 1600000 in
/-- **`log P` falls slowly**: while `|S|` grows by the factor `1 + δ`, it falls by at most `ε |S|`. -/
theorem Flow.log_drop {t₁ : ℝ} (ht₁ : t₁ < t₀) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε > 0, ∀ᶠ T in atBot, ∀ t ≤ T,
    -sumB b t ≤ (1 + δ) * -sumB b T → log (expan v T) - log (expan v t) ≤ ε * -sumB b T := by
  set K := velK b v t₁ with hK
  have hK1 : 1 ≤ K := one_le_velK b v t₁
  obtain ⟨c, hc, C1, hC1⟩ := h.lu_decay ht₁
  set c1 := c / 2 with hc1
  have hc10 : 0 < c1 := by positivity
  refine ⟨min 1 (c1 / (12 * K)), lt_min one_pos (by positivity), min_le_left _ _, fun ε₀ hε₀ => ?_⟩
  set δ := min 1 (c1 / (12 * K)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hKδ : K * δ ≤ c1 / 12 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (c1 / (12 * K))) (by linarith : 0 ≤ K)
    refine this.trans_eq ?_
    field_simp
  set ε := min ε₀ (c1 / 100) with hε
  have hε0 : 0 < ε := lt_min hε₀ (by positivity)
  have hε1 : ε ≤ c1 / 100 := min_le_right _ _
  obtain ⟨C2, hC2⟩ := h.scale_bound ht₁ (ε := c1 / 200) (by positivity)
  set N := 5 * K * exp |C2| with hN
  have hN0 : 0 < N := by positivity
  -- the conditions on the volume
  have hℓ : Tendsto (fun T => -sumB b T) atBot atTop := tendsto_neg_atBot_atTop.comp h.sumB_tendsto
  have t1 : Tendsto (fun x : ℝ => N * (x ^ 2 * exp (-(48 / 100 * c1 * x)))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 48 / 100 * c1))
    have h2 := this.const_mul (N / (48 / 100 * c1) ^ 2)
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, id]
    field_simp
  have t2 : Tendsto (fun x : ℝ => x * exp (-(ε * x))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hε0)
    have h2 := this.const_mul (1 / ε)
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, id, pow_one]
    field_simp
  filter_upwards [eventually_le_atBot t₁, hℓ.eventually_gt_atTop 1, hℓ.eventually_gt_atTop (3 * |C1| / c),
    hℓ.eventually (t1.eventually_lt_const (show (0 : ℝ) < 1 / 16 by norm_num)),
    hℓ.eventually (t2.eventually_lt_const (show (0 : ℝ) < 1 / 100 by norm_num))]
    with T hT hℓ1 hℓC hη hεℓ t htT hvol
  set ℓ := -sumB b T with hℓdef
  have hTt := hT.trans_lt ht₁
  have hP0 := h.pos T hTt
  set P0 := expan v T with hP0def
  have hℓ0 : 0 < ℓ := by linarith
  -- the unit of length is comparable to the volume
  set L := ℓ + 3 / 2 * log P0 with hL
  have hLu : lu b v T = -(4 / 3) * L := by rw [lu, hL, hℓdef]; ring
  have hLℓ : c1 * ℓ ≤ L := by
    have h1 := hC1 T hT
    rw [hLu] at h1
    have h2 : 3 * |C1| < ℓ * c := by rwa [div_lt_iff₀ hc] at hℓC
    have h3 := le_abs_self C1
    have h4 : c * sumB b T = -(c * ℓ) := by rw [hℓdef]; ring
    rw [hc1]
    linarith
  have hL0 : 0 < L := (mul_pos hc10 hℓ0).trans_le hLℓ
  by_contra hcon
  push Not at hcon
  have hPt := h.pos t (htT.trans_lt hTt)
  have hεε : ε * ℓ ≤ ε₀ * ℓ := mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ0.le
  set P1 := P0 * exp (-(ε * ℓ)) with hP1
  have hP10 : 0 < P1 := by positivity
  have hPt1 : expan v t ≤ P1 := by
    rw [← Real.exp_log hPt, hP1]
    conv_rhs => rw [← Real.exp_log hP0]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hcontP : ∀ r ≤ T, ContinuousAt (expan v) r := fun r hr => (h.hasDerivAt_expan (hr.trans_lt hTt)).continuousAt
  -- the last time at which `P ≤ P1`
  obtain ⟨t', ht', htmax⟩ : ∃ t' ∈ Icc t T ∩ expan v ⁻¹' Iic P1, ∀ r ∈ Icc t T ∩ expan v ⁻¹' Iic P1, r ≤ t' := by
    have hc' : IsClosed (Icc t T ∩ expan v ⁻¹' Iic P1) :=
      ContinuousOn.preimage_isClosed_of_isClosed (fun r hr => (hcontP r hr.2).continuousWithinAt) isClosed_Icc isClosed_Iic
    have hk := isCompact_Icc.of_isClosed_subset hc' inter_subset_left
    obtain ⟨m, hm⟩ := hk.exists_isGreatest ⟨t, ⟨le_rfl, htT⟩, hPt1⟩
    exact ⟨m, hm.1, fun r hr => hm.2 hr⟩
  have ht'T := ht'.1.2
  have hexpε : exp (-(ε * ℓ)) < 1 / 100 := by
    have : 1 * exp (-(ε * ℓ)) ≤ ℓ * exp (-(ε * ℓ)) := mul_le_mul_of_nonneg_right hℓ1.le (Real.exp_pos _).le
    linarith
  have hP1P0 : P1 < P0 / 100 := by
    have := mul_lt_mul_of_pos_left hexpε hP0
    rw [hP1]; linarith
  have ht'lt : t' < T := lt_of_le_of_ne ht'T fun e => by
    have : expan v t' ≤ P1 := ht'.2
    rw [e] at this
    have : P0 ≤ P1 := this
    linarith
  have hafter : ∀ r ∈ Ioc t' T, P1 < expan v r := fun r hr => by
    by_contra h2
    exact absurd (htmax r ⟨⟨ht'.1.1.trans hr.1.le, hr.2⟩, not_lt.1 h2⟩) (not_le.2 hr.1)
  have hge : ∀ r ∈ Icc t' T, P1 ≤ expan v r := fun r hr => by
    rcases hr.1.eq_or_lt with e | e
    · rw [← e]
      refine ge_of_tendsto ((hcontP t' ht'T).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t'))) ?_
      filter_upwards [Ioo_mem_nhdsGT ht'lt] with r hr
      exact (hafter r ⟨hr.1, hr.2.le⟩).le
    · exact (hafter r ⟨e, hr.2⟩).le
  have hPt' : expan v t' ≤ P1 := ht'.2
  -- the volume on the interval
  have hS : ∀ r ∈ Icc t' T, sumB b T - sumB b r ≤ δ * ℓ := fun r hr => by
    have h1 := h.sumB_mono (ht'.1.1.trans hr.1) (hr.2.trans_lt hTt)
    have h2 : (1 + δ) * ℓ = ℓ + δ * ℓ := by ring
    rw [h2] at hvol
    have h3 : ℓ = -sumB b T := rfl
    linarith
  -- one axis is far from its wall
  obtain ⟨k, hk⟩ : ∃ k, L / 3 ≤ -b k T + 1 / 2 * log P0 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 : ℓ = -(b 0 T + b 1 T + b 2 T) := rfl
    linarith
  have hK0 : 0 ≤ K := by linarith
  have hδℓ : K * (δ * ℓ) ≤ L / 12 := by
    have := mul_le_mul_of_nonneg_right hKδ hℓ0.le
    linarith
  have hxk : ∀ r ∈ Icc t' T, exp (2 * b k r) ≤ P0 * exp (-(L / 2)) := fun r hr => by
    have h1 := (abs_le.1 (h.lip_vol hr.2 hT ht₁ k)).1
    have h2 := mul_le_mul_of_nonneg_left (hS r hr) hK0
    conv_rhs => rw [← Real.exp_log hP0]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hxi : ∀ r ∈ Icc t' T, ∀ i, exp (2 * b i r) ≤ K * P0 * exp (|C2| + L / 100) := fun r hr i => by
    have hrt := hr.2.trans hT
    have hr0 := hrt.trans_lt ht₁
    have hPr := h.pos r hr0
    have h1 := hC2 r hrt i
    have h2 := hS r hr
    have h3 := h.sumB_mono hr.2 hTt
    have h4 : |sumB b r| ≤ 2 * ℓ := by
      have h5 : δ * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hδ1 hℓ0.le
      have h6 : ℓ = -sumB b T := rfl
      rw [abs_le]; constructor <;> linarith
    have h5 : c1 / 200 * |sumB b r| ≤ L / 100 := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c1 / 200)
      linarith
    have h6 : exp (2 * b i r) ≤ exp (|C2| + L / 100 + log (expan v r)) := Real.exp_le_exp.2 (by linarith [le_abs_self C2])
    rw [Real.exp_add _ (log _), Real.exp_log hPr] at h6
    refine h6.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h.expan_le hr.2 hT ht₁) (Real.exp_pos _).le
  -- the duration
  have hdur : T - t' ≤ ℓ * exp (L / 100) / P0 := by
    have h1 := mvt_ge (f := sumB b) (f' := expan v) (fun x hx => h.hasDerivAt_sumB (hx.2.trans_lt hTt)) hge
      (left_mem_Icc.2 ht'T) (right_mem_Icc.2 ht'T) ht'T
    have h2 := hS t' (left_mem_Icc.2 ht'T)
    have h3 : δ * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hδ1 hℓ0.le
    have h4 : P0 * (T - t') * exp (-(ε * ℓ)) ≤ ℓ := by
      have : P1 * (T - t') = P0 * (T - t') * exp (-(ε * ℓ)) := by rw [hP1]; ring
      linarith
    have h5 : ε * ℓ ≤ L / 100 := by
      have := mul_le_mul_of_nonneg_right hε1 hℓ0.le
      linarith
    rw [le_div_iff₀ hP0]
    have h6 : (T - t') * P0 = P0 * (T - t') * exp (-(ε * ℓ)) * exp (ε * ℓ) := by
      rw [mul_assoc (P0 * _), ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
    rw [h6]
    exact mul_le_mul h4 (Real.exp_le_exp.2 h5) (Real.exp_pos _).le hℓ0.le
  -- the sum of the two other velocities is almost constant
  set η := N * ℓ * exp (-(48 / 100 * L)) with hηdef
  have hη0 : 0 < η := by positivity
  have hηℓ : η * ℓ ≤ 1 / 16 := by
    have h1 : exp (-(48 / 100 * L)) ≤ exp (-(48 / 100 * c1 * ℓ)) := Real.exp_le_exp.2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ N * ℓ ^ 2)
    rw [hηdef]
    have e : N * ℓ * exp (-(48 / 100 * L)) * ℓ = N * ℓ ^ 2 * exp (-(48 / 100 * L)) := by ring
    rw [e]
    linarith
  set A := fun r => expan v r - v k r with hA
  have hacc : ∀ r ∈ Icc t' T, |exp (2 * b k r) * (2 * exp (2 * b k r) - (exp (2 * b 0 r) + exp (2 * b 1 r) + exp (2 * b 2 r)))| ≤
      P0 * exp (-(L / 2)) * (5 * (K * P0 * exp (|C2| + L / 100))) := fun r hr => by
    have x0 := hxi r hr 0
    have x1 := hxi r hr 1
    have x2 := hxi r hr 2
    have xk := hxi r hr k
    have p0 := Real.exp_pos (2 * b 0 r)
    have p1 := Real.exp_pos (2 * b 1 r)
    have p2 := Real.exp_pos (2 * b 2 r)
    have pk := Real.exp_pos (2 * b k r)
    rw [abs_mul, abs_of_pos pk]
    exact mul_le_mul (hxk r hr) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
  have hAA : ∀ r ∈ Icc t' T, |A r - A T| ≤ η * P0 := fun r hr => by
    have h1 := mvt_bound (f := A) (fun x hx => h.pair_accel (hx.2.trans_lt hTt) k) hacc (right_mem_Icc.2 ht'T) hr
    refine h1.trans ?_
    have h2 : |r - T| ≤ ℓ * exp (L / 100) / P0 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr.2)]; linarith [hr.1]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [hηdef, hN, show -(48 / 100 * L) = -(L / 2) + (L / 100) + (L / 100) by ring, Real.exp_add, Real.exp_add, Real.exp_add]
    field_simp
  -- the fall of `P` forces the sum to be large
  have hfall : P0 - P1 ≤ 2 * (max (A T) 0 + η * P0) * ℓ := by
    set M := max (A T) 0 + η * P0 with hM
    have hM0 : 0 ≤ M := add_nonneg (le_max_right _ _) (by positivity)
    have h1 := mvt_ge (f := fun r => 2 * M * sumB b r - expan v r) (f' := fun r => 2 * M * expan v r - pot b r) (C := 0)
      (fun x hx => ((h.hasDerivAt_sumB (hx.2.trans_lt hTt)).const_mul _).fun_sub (h.hasDerivAt_expan (hx.2.trans_lt hTt)))
      (fun x hx => by
        have hx0 := hx.2.trans_lt hTt
        have a1 : pot b x ≤ 2 * expan v x * A x - 3 / 2 * A x ^ 2 := h.pot_le_pair hx0 k
        have a2 : A x ≤ M := by linarith [(abs_le.1 (hAA x hx)).2, le_max_left (A T) 0]
        have a3 := mul_le_mul_of_nonneg_left a2 (h.pos x hx0).le
        linarith [sq_nonneg (A x)])
      (left_mem_Icc.2 ht'T) (right_mem_Icc.2 ht'T) ht'T
    have h2 := mul_le_mul_of_nonneg_left (hS t' (left_mem_Icc.2 ht'T)) (by positivity : 0 ≤ 2 * M)
    have h3 : 2 * M * (δ * ℓ) ≤ 2 * M * (1 * ℓ) := by gcongr
    have h4 : expan v T = P0 := rfl
    beta_reduce at h1
    linarith
  have hAT : 3 / 16 * P0 ≤ A T * ℓ := by
    have h2 : 2 * (max (A T) 0 + η * P0) * ℓ = 2 * (max (A T) 0 * ℓ) + 2 * P0 * (η * ℓ) := by ring
    rw [h2] at hfall
    have h3 := mul_le_mul_of_nonneg_left hηℓ (by positivity : 0 ≤ 2 * P0)
    rcases le_total (A T) 0 with h4 | h4
    · rw [max_eq_right h4] at hfall; linarith
    · rw [max_eq_left h4] at hfall; linarith
  have hAt : 1 / 8 * P0 ≤ A t' * ℓ := by
    have h1 := (abs_le.1 (hAA t' (left_mem_Icc.2 ht'T))).1
    have h2 := mul_le_mul_of_nonneg_right h1 hℓ0.le
    have h3 := mul_le_mul_of_nonneg_left hηℓ hP0.le
    linarith
  -- but it is at most a constant times `P`
  have hAP : A t' ≤ 8 / 3 * P1 := by
    have ht'0 := ht'T.trans_lt hTt
    have a1 : pot b t' ≤ 2 * expan v t' * A t' - 3 / 2 * A t' ^ 2 := h.pot_le_pair ht'0 k
    have a2 := pot_ge b t'
    rw [h.exp_lu ht'0] at a2
    have a3 : exp (lu b v t') ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := h.lu_mono ht'T hTt
      linarith
    have hPp := h.pos t' ht'0
    have a4 := mul_le_mul_of_nonneg_right a3 (sq_nonneg (expan v t'))
    by_contra h5
    push Not at h5
    have h6 : 8 / 3 * expan v t' < A t' := by linarith
    have h7 : 8 / 3 * expan v t' * (2 * expan v t') ≤ A t' * (3 / 2 * A t' - 2 * expan v t') :=
      mul_le_mul h6.le (by linarith) (by positivity) (by linarith)
    have h8 := pow_pos hPp 2
    linarith
  have h9 : A t' * ℓ ≤ 8 / 3 * P0 * (ℓ * exp (-(ε * ℓ))) := by
    refine (mul_le_mul_of_nonneg_right hAP hℓ0.le).trans_eq ?_
    rw [hP1]; ring
  have h10 := mul_lt_mul_of_pos_left hεℓ (by positivity : 0 < 8 / 3 * P0)
  linarith

/-- **`log P = o(|S|)`** toward the singularity. -/
theorem Flow.log_expan_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atBot, |log (expan v t)| ≤ ε * -sumB b t := by
  set t₁ := t₀ - 1 with ht₁
  have ht₁' : t₁ < t₀ := by linarith
  obtain ⟨δ, hδ, -, hdrop⟩ := h.log_drop ht₁'
  have hℓ : Tendsto (fun T => -sumB b T) atBot atTop := tendsto_neg_atBot_atTop.comp h.sumB_tendsto
  obtain ⟨T, hT⟩ := ((hdrop (ε / 2 * δ) (by positivity)).and ((eventually_le_atBot t₁).and
    (hℓ.eventually_gt_atTop 0))).exists_forall_of_atBot
  obtain ⟨-, hTt₁, hT0⟩ := hT T le_rfl
  set R := |log (expan v T)| + ε / 2 * δ * -sumB b T with hR
  have hR0 : 0 ≤ R := by positivity
  have key : ∀ n : ℕ, ∀ t ≤ T, -sumB b t ≤ (1 + δ) ^ n * -sumB b T → -log (expan v t) ≤ R + ε / 2 * -sumB b t := by
    intro n
    induction n with
    | zero =>
      intro t ht h1
      have h2 := (hT T le_rfl).1 t ht (h1.trans (by
        rw [pow_zero]; exact mul_le_mul_of_nonneg_right (by linarith) hT0.le))
      have h3 := neg_abs_le (log (expan v T))
      have h4 := h.sumB_mono ht (hTt₁.trans_lt ht₁')
      have h5 : 0 ≤ ε / 2 * -sumB b t := mul_nonneg (by linarith) (by linarith)
      linarith
    | succ n ih =>
      intro t ht h1
      rcases le_or_gt (-sumB b t) ((1 + δ) ^ n * -sumB b T) with h2 | h2
      · exact ih t ht h2
      -- the time at which the volume was smaller by the factor `1 + δ`
      have hd1 : 0 < 1 + δ := by linarith
      have h1' : -sumB b t / (1 + δ) ≤ (1 + δ) ^ n * -sumB b T := by
        rw [div_le_iff₀ hd1]; refine h1.trans_eq ?_; ring
      rcases le_or_gt (-sumB b T) (-sumB b t / (1 + δ)) with h3 | h3
      · have hc : ContinuousOn (fun r => -sumB b r) (Icc t T) := fun r hr =>
          ((h.hasDerivAt_sumB (hr.2.trans_lt (hTt₁.trans_lt ht₁'))).continuousAt.neg).continuousWithinAt
        have h0 : 0 < -sumB b t := by
          have := h.sumB_mono ht (hTt₁.trans_lt ht₁'); linarith
        have h4 : -sumB b t / (1 + δ) ≤ -sumB b t := div_le_self h0.le (by linarith)
        obtain ⟨r, hr, hre⟩ := intermediate_value_Icc' ht hc ⟨h3, h4⟩
        beta_reduce at hre
        have h5 := ih r hr.2 (hre ▸ h1')
        have h6 := (hT r hr.2).1 t hr.1 (by rw [hre]; exact (mul_div_cancel₀ _ hd1.ne').ge)
        have h7 : -sumB b t = (1 + δ) * -sumB b r := by rw [hre]; exact (mul_div_cancel₀ _ hd1.ne').symm
        rw [h7]
        linarith
      · rw [div_lt_iff₀ hd1] at h3
        have h6 := (hT T le_rfl).1 t ht (by linarith)
        have h3' := neg_abs_le (log (expan v T))
        have h4 := h.sumB_mono ht (hTt₁.trans_lt ht₁')
        have h5 : 0 ≤ ε / 2 * -sumB b t := mul_nonneg (by linarith) (by linarith)
        linarith
  set M := log (velK b v t₁ * expan v t₁) with hM
  filter_upwards [eventually_le_atBot T, hℓ.eventually_gt_atTop (2 * (R + |M|) / ε)] with t ht h1
  have h2 : 2 * (R + |M|) < -sumB b t * ε := by rwa [div_lt_iff₀ hε] at h1
  have htt := ht.trans (hTt₁)
  have hPt := h.pos t (htt.trans_lt ht₁')
  have h3 : log (expan v t) ≤ M := Real.log_le_log hPt (h.expan_le htt le_rfl ht₁')
  have h0 : 0 < -sumB b t := by have := h.sumB_mono ht (hTt₁.trans_lt ht₁'); linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, -sumB b t ≤ (1 + δ) ^ n * -sumB b T := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (-sumB b t / -sumB b T) (by linarith : 1 < 1 + δ)
    exact ⟨n, ((div_lt_iff₀ hT0).1 hn).le⟩
  have h4 := key n t ht hn
  rw [abs_le]
  constructor <;> linarith [abs_nonneg M, le_abs_self M]

end

end RH.GravityLaw.BianchiNine
