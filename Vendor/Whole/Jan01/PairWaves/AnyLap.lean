import Vendor.Whole.Jan01.PairWaves.Fall
import Vendor.Whole.Jan01.ShrinkingPair.LimitEnds
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One lap under any correction to Newton's law

Tom, 2027-01-01: "Chase them". The energy of two bodies is Newton's, `½p² + ½ℓ²k² − k` with `k = 1/r`, and any smooth correction `η U(η, k, p, ℓ)`. Where is the closest point after one lap?

* `LapMoves`: the motion, in `k`, `p` and the angle `φ`. `five`: the two numbers `X`, `Y` that stand still on Newton's ellipse; **`still_rates`**: the correction alone moves them.
* `near_ellipse`, `second_order`: for a time given in advance the motion keeps to its ellipse up to `C η`, and the push adds up to what it is on the ellipse, up to `C η²`.
* `onward U ℓ e`: that sum, over one turn. **`any_lap`**: there is a motion for more than a lap; every such motion comes to a closest point again, at the angle `2π + η · onward U ℓ e` up to `C η²`, and at the same distance up to `C η`.
* `goes_on`: a motion that cannot leave a compact part of its space in a time lasts for that time.

**Triviality check.** It is the first order of the theory of perturbations, as a theorem on the motions themselves. Mathlib has the local theorem on motions and not this.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology Real RH.ShrinkingPair

/-! ## 0. Tools -/

section tools
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **A motion that cannot leave a compact part of its space in the time `T₀` lasts for that time.** -/
theorem goes_on {F : E → E} {V K : Set E} (oV : IsOpen V) (hF : ∀ z ∈ V, ContDiffAt ℝ 1 F z) {z : E} (hz : z ∈ V) {T₀ : ℝ} (cK : IsCompact K) (KV : K ⊆ V)
    (H : ∀ (T : ℝ) (f : ℝ → E), T ≤ T₀ → f 0 = z → LimitEnds.Runs F V T f → ∀ t ∈ Ico 0 T, f t ∈ K) : ∃ f : ℝ → E, f 0 = z ∧ LimitEnds.Runs F V T₀ f := by
  rcases LimitEnds.longest oV hF hz with ⟨f, f0, hf⟩ | ⟨T, T0, f, f0, hf, hn⟩
  · exact ⟨f, f0, hf _⟩
  · rcases le_total T₀ T with h | h
    · exact ⟨f, f0, hf.mono h⟩
    · exfalso
      have inK := H T f h f0 hf
      obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn (f := F) fun z hz => (hF z (KV hz)).continuousAt.continuousWithinAt
      have lip : LipschitzOnWith (Real.toNNReal |B|) f (Ioo 0 T) :=
        (convex_Ioo 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := fun t => F (f t)) (fun t ht => (hf t ⟨ht.1.le, ht.2⟩).2.mono fun y hy => hy.1.le)
          fun t ht => NNReal.coe_le_coe.1 (by rw [coe_nnnorm, Real.coe_toNNReal _ (abs_nonneg B)]; exact (hB _ (inK t ⟨ht.1.le, ht.2⟩)).trans (le_abs_self B))
      have cau : Cauchy (map f (𝓝[<] T)) := (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le lip.uniformContinuousOn (le_principal_iff.2 (Ioo_mem_nhdsLT T0))
      obtain ⟨w, hw⟩ := CompleteSpace.complete cau
      refine hn ⟨w, KV (cK.isClosed.mem_of_tendsto hw ?_), hw⟩
      filter_upwards [Ioo_mem_nhdsLT T0] with t ht using inK t ⟨ht.1.le, ht.2⟩

omit [CompleteSpace E] in
/-- **A smooth number is bounded and steady where its entries are bounded.** -/
theorem flat [ProperSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) (D : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : E, ‖x‖ ≤ D → ‖y‖ ≤ D → |f x| ≤ B ∧ |f x - f y| ≤ B * ‖x - y‖ := by
  obtain ⟨B1, h1⟩ := (isCompact_closedBall (0 : E) D).exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B2, h2⟩ := (isCompact_closedBall (0 : E) D).exists_bound_of_continuousOn (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max (max B1 B2) 0, le_max_right _ _, fun x y hx hy => ?_⟩
  have mx := mem_closedBall_zero_iff.2 hx; have my := mem_closedBall_zero_iff.2 hy
  refine ⟨(h1 x mx).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  exact (convex_closedBall (0 : E) D).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable one_ne_zero z)
    (fun z hz => (h2 z hz).trans ((le_max_right _ _).trans (le_max_left _ _))) my mx
end tools

/-- A number that changes at the rate `c` or faster. -/
theorem climbs {f f' : ℝ → ℝ} {T c a b : ℝ} (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici 0) t) (hc : ∀ t ∈ Ico 0 T, c ≤ f' t) (a0 : 0 ≤ a) (ab : a ≤ b) (bT : b < T) : f a + c * (b - a) ≤ f b := by
  have mem : ∀ {t}, t ∈ Icc a b → t ∈ Ico 0 T := fun ht => ⟨a0.trans ht.1, ht.2.trans_lt bT⟩
  exact image_le_of_deriv_right_le_deriv_boundary (f := fun t => f a + c * (t - a)) (f' := fun _ => c) (B := f) (B' := f') (a := a) (b := b) (by fun_prop)
    (fun t _ => ((((hasDerivWithinAt_id t _).sub_const a).const_mul c).const_add (f a)).congr_deriv (by ring)) (by simp)
    (fun t ht => ((hd t (mem ht)).continuousWithinAt).mono fun u hu => a0.trans hu.1) (fun t ht => (hd t (mem (Ico_subset_Icc_self ht))).mono (Ici_subset_Ici.2 (a0.trans ht.1)))
    (fun t ht => hc t (mem (Ico_subset_Icc_self ht))) (right_mem_Icc.2 ab)

/-- A number that changes at the rate `c` at most. -/
theorem drifts {f f' : ℝ → ℝ} {T c b : ℝ} (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ici 0) t) (b0 : 0 ≤ b) (bT : b < T) (hc : ∀ t ∈ Ico 0 b, |f' t| ≤ c) : |f b - f 0| ≤ c * b := by
  have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := f) (f' := f') (C := c) (a := 0) (b := b) (fun s hs => ((hd s ⟨hs.1, hs.2.trans_lt bT⟩).continuousWithinAt).mono fun u hu => hu.1)
    (fun s hs => (hd s ⟨hs.1, hs.2.trans bT⟩).mono (Ici_subset_Ici.2 hs.1)) (fun s hs => by rw [Real.norm_eq_abs]; exact hc s hs) b (right_mem_Icc.2 b0)
  simpa [Real.norm_eq_abs] using this

/-! ## 1. The law -/

/-- The strength of the correction, and the three numbers of a motion: one over the distance, the momentum along the line, the angular momentum. -/
abbrev Four := ℝ × ℝ × ℝ × ℝ

/-- The slopes of a correction `U` to the energy. -/
def slopeK (U : Four → ℝ) (x : Four) : ℝ := fderiv ℝ U x (0, 1, 0, 0)
def slopeP (U : Four → ℝ) (x : Four) : ℝ := fderiv ℝ U x (0, 0, 1, 0)
def slopeL (U : Four → ℝ) (x : Four) : ℝ := fderiv ℝ U x (0, 0, 0, 1)

theorem slopes_smooth {U : Four → ℝ} (hU : ContDiff ℝ 2 U) : ContDiff ℝ 1 (slopeK U) ∧ ContDiff ℝ 1 (slopeP U) ∧ ContDiff ℝ 1 (slopeL U) := by
  have h := hU.fderiv_right (m := 1) (by norm_num)
  exact ⟨h.clm_apply contDiff_const, h.clm_apply contDiff_const, h.clm_apply contDiff_const⟩

/-- **The motion of the energy `½p² + ½L²k² − k + η U`** (`k = 1/r`), by its own clock: the numbers `k`, `p` and the angle `φ`, for the angular momentum `ℓ`. -/
structure LapMoves (U : Four → ℝ) (η ℓ T : ℝ) (k p φ : ℝ → ℝ) : Prop where
  dk : ∀ t ∈ Ico 0 T, HasDerivWithinAt k (-(k t ^ 2 * (p t + η * slopeP U (η, k t, p t, ℓ)))) (Ici 0) t
  dp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (k t ^ 2 * (ℓ ^ 2 * k t - 1 + η * slopeK U (η, k t, p t, ℓ))) (Ici 0) t
  dφ : ∀ t ∈ Ico 0 T, HasDerivWithinAt φ (ℓ * k t ^ 2 + η * slopeL U (η, k t, p t, ℓ)) (Ici 0) t

/-- From the closest point of Newton's ellipse `1/r = (1 + e cos φ)/ℓ²`. -/
structure FromClosest (ℓ e : ℝ) (k p φ : ℝ → ℝ) : Prop where
  k0 : k 0 = (1 + e) / ℓ ^ 2
  p0 : p 0 = 0
  φ0 : φ 0 = 0

/-! ## 2. The two numbers that stand still on an ellipse -/

/-- The five numbers `η, X, Y, sin φ, cos φ`, and the place that they belong to. -/
abbrev Five := ℝ × ℝ × ℝ × ℝ × ℝ
def spot (ℓ : ℝ) (z : Five) : Four := (z.1, (1 + z.2.1 * z.2.2.2.2 - z.2.2.1 * z.2.2.2.1) / ℓ ^ 2, (z.2.1 * z.2.2.2.1 + z.2.2.1 * z.2.2.2.2) / ℓ, ℓ)

def rateX (U : Four → ℝ) (ℓ : ℝ) (z : Five) : ℝ :=
  -(ℓ ^ 2 * (spot ℓ z).2.1 ^ 2 * slopeP U (spot ℓ z) * z.2.2.2.2) + ℓ * (spot ℓ z).2.1 ^ 2 * slopeK U (spot ℓ z) * z.2.2.2.1 + z.2.2.1 * slopeL U (spot ℓ z)
def rateY (U : Four → ℝ) (ℓ : ℝ) (z : Five) : ℝ :=
  ℓ ^ 2 * (spot ℓ z).2.1 ^ 2 * slopeP U (spot ℓ z) * z.2.2.2.1 + ℓ * (spot ℓ z).2.1 ^ 2 * slopeK U (spot ℓ z) * z.2.2.2.2 - z.2.1 * slopeL U (spot ℓ z)
def rateφ (U : Four → ℝ) (ℓ : ℝ) (z : Five) : ℝ := ℓ * (spot ℓ z).2.1 ^ 2 + z.1 * slopeL U (spot ℓ z)

theorem spot_smooth (ℓ : ℝ) : ContDiff ℝ 1 (spot ℓ) := by unfold spot; fun_prop

theorem rates_smooth {U : Four → ℝ} (hU : ContDiff ℝ 2 U) (ℓ : ℝ) : ContDiff ℝ 1 (rateX U ℓ) ∧ ContDiff ℝ 1 (rateY U ℓ) ∧ ContDiff ℝ 1 (rateφ U ℓ) ∧ ContDiff ℝ 1 (fun z => slopeL U (spot ℓ z)) := by
  obtain ⟨hk, hp, hL⟩ := slopes_smooth hU
  have s := spot_smooth ℓ
  have a := hk.comp s; have b := hp.comp s; have c := hL.comp s
  have k : ContDiff ℝ 1 fun z => (spot ℓ z).2.1 := by unfold spot; fun_prop
  simp only [Function.comp_def] at a b c
  exact ⟨by unfold rateX; fun_prop, by unfold rateY; fun_prop, by unfold rateφ; fun_prop, c⟩

/-- The five numbers of a motion at a time. -/
def five (η ℓ : ℝ) (k p φ : ℝ → ℝ) (t : ℝ) : Five :=
  (η, (ℓ ^ 2 * k t - 1) * cos (φ t) + ℓ * p t * sin (φ t), -((ℓ ^ 2 * k t - 1) * sin (φ t)) + ℓ * p t * cos (φ t), sin (φ t), cos (φ t))

theorem spot_five {ℓ : ℝ} (hℓ : ℓ ≠ 0) (η : ℝ) (k p φ : ℝ → ℝ) (t : ℝ) : spot ℓ (five η ℓ k p φ t) = (η, k t, p t, ℓ) := by
  have sc := sin_sq_add_cos_sq (φ t)
  simp only [spot, five, Prod.mk.injEq, true_and, and_true]
  constructor
  · field_simp; linear_combination (ℓ ^ 2 * k t - 1) * sc
  · field_simp; linear_combination ℓ * p t * sc

section motion
variable {U : Four → ℝ} {η ℓ T : ℝ} {k p φ : ℝ → ℝ}

/-- **Under Newton's law the two numbers stand still; the correction alone moves them.** -/
theorem still_rates (hℓ : ℓ ≠ 0) (h : LapMoves U η ℓ T k p φ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => (five η ℓ k p φ t).2.1) (η * rateX U ℓ (five η ℓ k p φ t)) (Ici 0) t ∧
      HasDerivWithinAt (fun t => (five η ℓ k p φ t).2.2.1) (η * rateY U ℓ (five η ℓ k p φ t)) (Ici 0) t ∧
      HasDerivWithinAt φ (rateφ U ℓ (five η ℓ k p φ t)) (Ici 0) t := by
  have dk := h.dk t ht; have dp := h.dp t ht; have dφ := h.dφ t ht
  have C := (dk.const_mul (ℓ ^ 2)).sub_const 1
  have D := dp.const_mul ℓ
  simp only [rateX, rateY, rateφ, spot_five hℓ]
  refine ⟨((C.fun_mul dφ.cos).fun_add (D.fun_mul dφ.sin)).congr_deriv ?_, ((C.fun_mul dφ.sin).fun_neg.fun_add (D.fun_mul dφ.cos)).congr_deriv ?_, dφ⟩
  · simp only [five]; ring
  · simp only [five]; ring
end motion

theorem five_norm {η X Y s c D : ℝ} : ‖((η, X, Y, s, c) : Five)‖ ≤ D ↔ |η| ≤ D ∧ |X| ≤ D ∧ |Y| ≤ D ∧ |s| ≤ D ∧ |c| ≤ D := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]

/-! ## 3. Near the ellipse for one lap -/

section lap
variable {U : Four → ℝ} {ℓ e : ℝ}

/-- How far the two numbers may go, and the slowest turn. -/
def gapR (e : ℝ) : ℝ := min e (1 - e) / 4
def slowest (ℓ e : ℝ) : ℝ := ℓ * ((1 - e) / (2 * ℓ ^ 2)) ^ 2 / 2

theorem gapR_pos (e0 : 0 < e) (e1 : e < 1) : 0 < gapR e ∧ gapR e ≤ e / 4 ∧ gapR e ≤ (1 - e) / 4 := by
  unfold gapR
  exact ⟨by have := lt_min e0 (sub_pos.2 e1); linarith, by linarith [min_le_left e (1 - e)], by linarith [min_le_right e (1 - e)]⟩

theorem low_k (e0 : 0 < e) (e1 : e < 1) {X Y s c : ℝ} (hX : |X - e| ≤ gapR e) (hY : |Y| ≤ gapR e) (hs : |s| ≤ 1) (hc : |c| ≤ 1) : (1 - e) / 2 ≤ 1 + X * c - Y * s := by
  obtain ⟨-, g2, g3⟩ := gapR_pos e0 e1
  have a : |X * c| ≤ e + gapR e := by
    rw [abs_mul]
    have : |X| ≤ e + gapR e := by have := abs_add_le (X - e) e; rw [sub_add_cancel, abs_of_pos e0] at this; linarith
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans this
  have b : |Y * s| ≤ gapR e := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans hY
  have := (abs_le.1 a).1; have := (abs_le.1 b).2
  linarith

/-- **For a time that is given in advance a motion keeps to its ellipse**, up to the size of the correction. -/
theorem near_ellipse (hU : ContDiff ℝ 2 U) (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) : ∃ B : ℝ, 1 ≤ B ∧ ∀ T₀ : ℝ, 0 < T₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η T : ℝ, 0 < η → η ≤ η₀ → T ≤ T₀ →
    ∀ k p φ : ℝ → ℝ, LapMoves U η ℓ T k p φ → FromClosest ℓ e k p φ → ∀ t ∈ Ico 0 T,
      |(five η ℓ k p φ t).2.1 - e| ≤ B * T₀ * η ∧ |(five η ℓ k p φ t).2.2.1| ≤ B * T₀ * η ∧ B * T₀ * η ≤ gapR e ∧ slowest ℓ e ≤ rateφ U ℓ (five η ℓ k p φ t) ∧ rateφ U ℓ (five η ℓ k p φ t) ≤ B := by
  obtain ⟨sX, sY, sφ, sL⟩ := rates_smooth hU ℓ
  obtain ⟨b1, n1, h1⟩ := flat sX 2
  obtain ⟨b2, n2, h2⟩ := flat sY 2
  obtain ⟨b3, n3, h3⟩ := flat sφ 2
  obtain ⟨b4, n4, h4⟩ := flat sL 2
  obtain ⟨g1, g2, g3⟩ := gapR_pos e0 e1
  have c0 : 0 < slowest ℓ e := by have := sub_pos.2 e1; unfold slowest; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = b1 + b2 + b3 + b4 + 1 := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; linarith
  refine ⟨B, B1, fun T₀ hT₀ => ⟨min 1 (min (gapR e / (2 * (B * T₀))) (slowest ℓ e / B)), by positivity, min_le_left _ _, fun η T η0 hη hT k p φ h st => ?_⟩⟩
  have B0 : 0 < B := by linarith
  have q1 : η ≤ 1 := hη.trans (min_le_left _ _)
  have q2 : B * T₀ * η ≤ gapR e / 2 := by
    have := hη.trans ((min_le_right _ _).trans (min_le_left _ _)); rw [le_div_iff₀ (by positivity)] at this; linarith
  have q3 : η * B ≤ slowest ℓ e := by
    have := hη.trans ((min_le_right _ _).trans (min_le_right _ _)); rwa [le_div_iff₀ B0] at this
  -- what holds as long as the two numbers are near
  have box : ∀ t, |(five η ℓ k p φ t).2.1 - e| ≤ gapR e → |(five η ℓ k p φ t).2.2.1| ≤ gapR e → |rateX U ℓ (five η ℓ k p φ t)| ≤ B ∧ |rateY U ℓ (five η ℓ k p φ t)| ≤ B ∧
      slowest ℓ e ≤ rateφ U ℓ (five η ℓ k p φ t) ∧ rateφ U ℓ (five η ℓ k p φ t) ≤ B := fun t hX hY => by
    have n : ‖five η ℓ k p φ t‖ ≤ 2 := by
      have x : |(five η ℓ k p φ t).2.1| ≤ 2 := by
        have := abs_add_le ((five η ℓ k p φ t).2.1 - e) e; rw [sub_add_cancel, abs_of_pos e0] at this; linarith
      exact five_norm.2 ⟨by rw [abs_of_pos η0]; linarith, x, hY.trans (by linarith), (abs_sin_le_one _).trans one_le_two, (abs_cos_le_one _).trans one_le_two⟩
    refine ⟨(h1 _ _ n n).1.trans (by rw [hB]; linarith), (h2 _ _ n n).1.trans (by rw [hB]; linarith), ?_, (le_abs_self _).trans ((h3 _ _ n n).1.trans (by rw [hB]; linarith))⟩
    have l := low_k e0 e1 hX hY (abs_sin_le_one (φ t)) (abs_cos_le_one (φ t))
    have kk : (1 - e) / (2 * ℓ ^ 2) ≤ (spot ℓ (five η ℓ k p φ t)).2.1 := by
      show _ ≤ (1 + (five η ℓ k p φ t).2.1 * cos (φ t) - (five η ℓ k p φ t).2.2.1 * sin (φ t)) / ℓ ^ 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ ℓ ^ 2)]
    have k2 := pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 e1.le) (by positivity)) kk 2
    have s4 := (abs_le.1 (h4 _ _ n n).1).1
    have s5 : -(η * B) ≤ η * slopeL U (spot ℓ (five η ℓ k p φ t)) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by rw [hB]; linarith) η0.le
    have s6 := mul_le_mul_of_nonneg_left k2 hℓ.le
    unfold rateφ
    show _ ≤ ℓ * (spot ℓ (five η ℓ k p φ t)).2.1 ^ 2 + η * _
    have s7 : slowest ℓ e * 2 = ℓ * ((1 - e) / (2 * ℓ ^ 2)) ^ 2 := by unfold slowest; ring
    linarith
  have dX := fun t ht => (still_rates hℓ.ne' h (t := t) ht).1
  have dY := fun t ht => (still_rates hℓ.ne' h (t := t) ht).2.1
  have X0 : (five η ℓ k p φ 0).2.1 = e := by simp only [five, st.k0, st.p0, st.φ0, cos_zero, sin_zero]; field_simp; ring
  have Y0 : (five η ℓ k p φ 0).2.2.1 = 0 := by simp only [five, st.k0, st.p0, st.φ0, cos_zero, sin_zero]; ring
  have step : ∀ {t}, t ∈ Ico 0 T → (∀ u ∈ Ico 0 t, |(five η ℓ k p φ u).2.1 - e| ≤ gapR e ∧ |(five η ℓ k p φ u).2.2.1| ≤ gapR e) →
      |(five η ℓ k p φ t).2.1 - e| ≤ B * T₀ * η ∧ |(five η ℓ k p φ t).2.2.1| ≤ B * T₀ * η := fun {t} ht hq => by
    have tT : η * B * t ≤ B * T₀ * η := by
      have := mul_le_mul_of_nonneg_left (ht.2.le.trans hT) (by positivity : 0 ≤ η * B); linarith
    have a := drifts (c := η * B) dX ht.1 ht.2 fun u hu => by rw [abs_mul, abs_of_pos η0]; exact mul_le_mul_of_nonneg_left (box u (hq u hu).1 (hq u hu).2).1 η0.le
    have b := drifts (c := η * B) dY ht.1 ht.2 fun u hu => by rw [abs_mul, abs_of_pos η0]; exact mul_le_mul_of_nonneg_left (box u (hq u hu).1 (hq u hu).2).2.1 η0.le
    rw [X0] at a; rw [Y0, sub_zero] at b
    exact ⟨a.trans tT, b.trans tT⟩
  intro t ht
  have cX : ∀ {g g' : ℝ → ℝ}, (∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici 0) s) → ContinuousOn g (Icc 0 t) := fun hg s hs => ((hg s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt).mono fun u hu => hu.1
  have iff : ∀ u, max |(five η ℓ k p φ u).2.1 - e| |(five η ℓ k p φ u).2.2.1| / gapR e ≤ 1 → |(five η ℓ k p φ u).2.1 - e| ≤ gapR e ∧ |(five η ℓ k p φ u).2.2.1| ≤ gapR e := fun u hu => by
    rw [div_le_one g1] at hu; exact max_le_iff.1 hu
  have good := stays (F := fun u => max |(five η ℓ k p φ u).2.1 - e| |(five η ℓ k p φ u).2.2.1| / gapR e) (τ := t)
    ((((cX dX).sub continuousOn_const).abs.sup (cX dY).abs).div_const _) (by simp [X0, Y0]) fun s hs hu => by
      have r := step (t := s) ⟨hs.1, hs.2.trans_lt ht.2⟩ fun u hu' => iff u (hu u ⟨hu'.1, hu'.2.le⟩)
      rw [div_lt_one g1]; exact max_lt (by linarith [r.1]) (by linarith [r.2])
  have q := fun u (hu : u ∈ Icc 0 t) => iff u (good u hu).le
  have r := step ht fun u hu => q u ⟨hu.1, hu.2.le⟩
  have b := box t (q t (right_mem_Icc.2 ht.1)).1 (q t (right_mem_Icc.2 ht.1)).2
  exact ⟨r.1, r.2, by linarith, b.2.2.1, b.2.2.2⟩
/-! ## 4. The second order -/

/-- At what rate, in the angle, the correction pushes the closest point back: taken on Newton's ellipse. -/
def pull0 (U : Four → ℝ) (ℓ e φ : ℝ) : ℝ := rateY U ℓ (0, e, 0, sin φ, cos φ) / rateφ U ℓ (0, e, 0, sin φ, cos φ)

/-- **How far the closest point moves on in one lap**, over the size of the correction. -/
def onward (U : Four → ℝ) (ℓ e : ℝ) : ℝ := -(∫ φ in (0 : ℝ)..2 * π, pull0 U ℓ e φ) / e

theorem rateφ_zero (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) (φ : ℝ) : rateφ U ℓ (0, e, 0, sin φ, cos φ) ≠ 0 := by
  have : 0 < 1 + e * cos φ := by nlinarith [neg_one_le_cos φ]
  simp only [rateφ, spot, zero_mul, sub_zero, add_zero]
  positivity

theorem pull0_smooth (hU : ContDiff ℝ 2 U) (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) : ContDiff ℝ 1 (pull0 U ℓ e) := by
  obtain ⟨-, sY, sφ, -⟩ := rates_smooth hU ℓ
  have z : ContDiff ℝ 1 fun φ : ℝ => ((0, e, 0, sin φ, cos φ) : Five) := by
    have := contDiff_sin (n := 1); have := contDiff_cos (n := 1); fun_prop
  exact (sY.comp z).div (sφ.comp z) fun φ => rateφ_zero hℓ e0 e1 φ

/-- What is left of the push when the push on the ellipse is taken off. -/
def lagging (U : Four → ℝ) (ℓ e : ℝ) (z : Four) : ℝ := rateY U ℓ (z.1, z.2.1, z.2.2.1, sin z.2.2.2, cos z.2.2.2) - pull0 U ℓ e z.2.2.2 * rateφ U ℓ (z.1, z.2.1, z.2.2.1, sin z.2.2.2, cos z.2.2.2)

theorem lagging_smooth (hU : ContDiff ℝ 2 U) (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) : ContDiff ℝ 1 (lagging U ℓ e) := by
  obtain ⟨-, sY, sφ, -⟩ := rates_smooth hU ℓ
  have z : ContDiff ℝ 1 fun z : Four => ((z.1, z.2.1, z.2.2.1, sin z.2.2.2, cos z.2.2.2) : Five) := by
    have := contDiff_sin (n := 1); have := contDiff_cos (n := 1); fun_prop
  have a := sY.comp z; have b := sφ.comp z
  have c : ContDiff ℝ 1 fun z : Four => pull0 U ℓ e z.2.2.2 := (pull0_smooth hU hℓ e0 e1).comp (by fun_prop)
  simp only [Function.comp_def] at a b
  exact a.sub (c.mul b)

theorem lagging_zero (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) (φ : ℝ) : lagging U ℓ e (0, e, 0, φ) = 0 := by
  simp only [lagging, pull0]; rw [div_mul_cancel₀ _ (rateφ_zero hℓ e0 e1 φ), sub_self]

/-- **The push adds up to what it is on the ellipse, up to the second order.** -/
theorem second_order (hU : ContDiff ℝ 2 U) (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) {T₀ : ℝ} (hT₀ : 0 < T₀) : ∃ C η₀ : ℝ, 1 ≤ C ∧ 0 < η₀ ∧ ∀ η T : ℝ, 0 < η → η ≤ η₀ → T ≤ T₀ →
    ∀ k p φ : ℝ → ℝ, LapMoves U η ℓ T k p φ → FromClosest ℓ e k p φ → (∀ a b, 0 ≤ a → a ≤ b → b < T → φ a + slowest ℓ e * (b - a) ≤ φ b) ∧ ∀ t ∈ Ico 0 T,
      |(five η ℓ k p φ t).2.1 - e| ≤ C * η ∧ |(five η ℓ k p φ t).2.2.1| ≤ C * η ∧ C * η ≤ 1 ∧ |(five η ℓ k p φ t).2.1 - e| ≤ e / 4 ∧ |φ t| ≤ C ∧
        |(five η ℓ k p φ t).2.2.1 - η * ∫ u in (0 : ℝ)..φ t, pull0 U ℓ e u| ≤ C * η ^ 2 := by
  obtain ⟨B, B1, H⟩ := near_ellipse hU hℓ e0 e1
  obtain ⟨η₁, h1, h1', H⟩ := H T₀ hT₀
  obtain ⟨g1, g2, g3⟩ := gapR_pos e0 e1
  have c0 : 0 < slowest ℓ e := by have := sub_pos.2 e1; unfold slowest; positivity
  obtain ⟨B2, n2, hB2⟩ := flat (lagging_smooth hU hℓ e0 e1) (max 2 (B * T₀))
  have BT : 0 < B * T₀ := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = B * T₀ + B2 * (1 + B * T₀) * T₀ + 1 := ⟨_, rfl⟩
  have pC : 0 ≤ B2 * (1 + B * T₀) * T₀ := by positivity
  have C1 : 1 ≤ C := by rw [hC]; linarith
  refine ⟨C, min η₁ (1 / C), C1, by positivity, fun η T η0 hη hT k p φ h st => ?_⟩
  have near := H η T η0 (hη.trans (min_le_left _ _)) hT k p φ h st
  have ηC : C * η ≤ 1 := by have := hη.trans (min_le_right _ _); rw [le_div_iff₀ (by linarith)] at this; linarith
  have dφ := fun t ht => (still_rates hℓ.ne' h (t := t) ht).2.2
  have dY := fun t ht => (still_rates hℓ.ne' h (t := t) ht).2.1
  refine ⟨fun a b a0 ab bT => climbs dφ (fun t ht => (near t ht).2.2.2.1) a0 ab bT, ?_⟩
  have φb : ∀ t ∈ Ico 0 T, |φ t| ≤ B * T₀ := fun t ht => by
    have := drifts (c := B) dφ ht.1 ht.2 fun u hu => by
      obtain ⟨-, -, -, a, b⟩ := near u ⟨hu.1, hu.2.trans ht.2⟩; rw [abs_of_pos (c0.trans_le a)]; exact b
    rw [st.φ0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (ht.2.le.trans hT) (by linarith))
  have small : ∀ t ∈ Ico 0 T, |lagging U ℓ e (η, (five η ℓ k p φ t).2.1, (five η ℓ k p φ t).2.2.1, φ t)| ≤ B2 * ((1 + B * T₀) * η) := fun t ht => by
    obtain ⟨a, b, c, -⟩ := near t ht
    have x : |(five η ℓ k p φ t).2.1| ≤ 2 := by
      have := abs_add_le ((five η ℓ k p φ t).2.1 - e) e; rw [sub_add_cancel, abs_of_pos e0] at this; linarith
    have η1 : |η| ≤ 2 := by rw [abs_of_pos η0]; linarith [hη.trans (min_le_left _ _)]
    have n1 : ‖((η, (five η ℓ k p φ t).2.1, (five η ℓ k p φ t).2.2.1, φ t) : Four)‖ ≤ max 2 (B * T₀) := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      exact ⟨le_max_of_le_left η1, le_max_of_le_left x, le_max_of_le_left (by linarith), le_max_of_le_right (φb t ht)⟩
    have n0 : ‖((0, e, 0, φ t) : Four)‖ ≤ max 2 (B * T₀) := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_zero]
      exact ⟨le_max_of_le_left two_pos.le, le_max_of_le_left (by rw [abs_of_pos e0]; linarith), le_max_of_le_left two_pos.le, le_max_of_le_right (φb t ht)⟩
    have l := (hB2 _ _ n1 n0).2
    rw [lagging_zero hℓ e0 e1, sub_zero] at l
    refine l.trans (mul_le_mul_of_nonneg_left ?_ n2)
    simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, max_le_iff, sub_zero, sub_self, abs_zero]
    have pη : 0 ≤ B * T₀ * η := by positivity
    exact ⟨by rw [abs_of_pos η0]; linarith, by linarith, by linarith, by nlinarith⟩
  have pc := (pull0_smooth hU hℓ e0 e1).continuous
  have dΓ : ∀ x, HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, pull0 U ℓ e u) (pull0 U ℓ e x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (pc.intervalIntegrable _ _) (pc.stronglyMeasurableAtFilter _ _) pc.continuousAt
  have dZ : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => (five η ℓ k p φ t).2.2.1 - η * ∫ u in (0 : ℝ)..φ t, pull0 U ℓ e u) (η * lagging U ℓ e (η, (five η ℓ k p φ t).2.1, (five η ℓ k p φ t).2.2.1, φ t)) (Ici 0) t :=
    fun t ht => ((dY t ht).fun_sub (((dΓ (φ t)).comp_hasDerivWithinAt t (dφ t ht)).const_mul η)).congr_deriv (by simp only [lagging, five]; ring)
  intro t ht
  obtain ⟨a, b, c, -⟩ := near t ht
  have BC : B * T₀ * η ≤ C * η := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) η0.le
  refine ⟨a.trans BC, b.trans BC, ηC, by linarith, (φb t ht).trans (by rw [hC]; linarith), ?_⟩
  have z := drifts (c := η * (B2 * ((1 + B * T₀) * η))) dZ ht.1 ht.2 fun u hu => by
    rw [abs_mul, abs_of_pos η0]; exact mul_le_mul_of_nonneg_left (small u ⟨hu.1, hu.2.trans ht.2⟩) η0.le
  have z0 : (five η ℓ k p φ 0).2.2.1 - η * ∫ u in (0 : ℝ)..φ 0, pull0 U ℓ e u = 0 := by
    simp only [five, st.k0, st.p0, st.φ0, cos_zero, sin_zero, intervalIntegral.integral_same]; ring
  rw [z0, sub_zero] at z
  have m := mul_le_mul_of_nonneg_left (ht.2.le.trans hT) (by positivity : 0 ≤ η * (B2 * ((1 + B * T₀) * η)))
  calc _ ≤ _ := z
    _ ≤ _ := m
    _ = B2 * (1 + B * T₀) * T₀ * η ^ 2 := by ring
    _ ≤ C * η ^ 2 := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (sq_nonneg _)
end lap

/-- The last step, for numbers: where the line between the two stands at right angles to the motion again. -/
theorem turn_num {e C G X Y θ Γ Γ₀ η : ℝ} (e0 : 0 < e) (e1 : e < 1) (C1 : 1 ≤ C) (G0 : 0 ≤ G) (η0 : 0 < η) (hη : 4 * C / e * η ≤ 1) (hX : |X - e| ≤ C * η) (hX' : |X - e| ≤ e / 4)
    (hY : |Y| ≤ C * η) (hθ : |θ| ≤ π / 2) (h0 : X * sin θ + Y * cos θ = 0) (hY2 : |Y - η * Γ| ≤ C * η ^ 2) (hΓ : |Γ - Γ₀| ≤ G * |θ|) :
    |θ| ≤ 4 * C / e * η ∧ |θ - η * (-Γ₀ / e)| ≤ ((4 * C / e) ^ 2 + (2 * C * (4 * C / e) + C + G * (4 * C / e)) / e) * η ^ 2 := by
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * C / e := ⟨_, rfl⟩
  rw [← hR] at hη ⊢
  have R0 : 0 < R := by rw [hR]; positivity
  have Xe : e / 2 ≤ X := by linarith [(abs_le.1 hX').1]
  have s1 : |sin θ| * (e / 2) ≤ C * η := by
    have a : |X * sin θ| ≤ C * η := by
      rw [show X * sin θ = -(Y * cos θ) by linarith, abs_neg, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)).trans hY
    rw [abs_mul, abs_of_pos (by linarith : 0 < X)] at a
    linarith [mul_le_mul_of_nonneg_right Xe (abs_nonneg (sin θ))]
  have tR : |θ| ≤ R * η := by
    have a := Real.mul_abs_le_abs_sin hθ
    have b : |θ| ≤ 2 * |sin θ| := by
      have p1 := pi_pos; have p2 := pi_le_four
      rw [div_mul_eq_mul_div, div_le_iff₀ p1] at a
      nlinarith [abs_nonneg (sin θ)]
    have c : R * η * (e / 4) = C * η := by rw [hR]; field_simp
    have : |θ| * (e / 4) ≤ R * η * (e / 4) := by rw [c]; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  refine ⟨tR, ?_⟩
  have t1 : |θ| ≤ 1 := tR.trans hη
  have tn := abs_nonneg θ
  have t2 : |θ| ^ 2 ≤ R ^ 2 * η ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ tn tR 2
  have cb : |1 - cos θ| ≤ |θ| := by
    rw [abs_of_nonneg (by linarith [cos_le_one θ])]
    have := one_sub_sq_div_two_le_cos (x := θ)
    have q : θ ^ 2 ≤ |θ| := by rw [← sq_abs]; nlinarith
    linarith
  have sb : |sin θ| ≤ |θ| := abs_sin_le_abs
  have ts : |θ - sin θ| ≤ |θ| ^ 2 := by
    have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x - sin x| ≤ x ^ 2 := fun x x0 x1 => by
      rcases x0.eq_or_lt with h | h
      · rw [← h]; simp
      · have a := sin_gt_sub_cube h
        have b := sin_le x0
        rw [abs_of_nonneg (by linarith)]
        have : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one x0 x1 (by norm_num)
        have := sq_nonneg x
        linarith
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h] at t1 ⊢; exact key θ h t1
    · have := key (-θ) (by linarith) (by rwa [abs_of_nonpos h] at t1)
      rw [sin_neg, ← neg_sub', abs_neg] at this
      rwa [abs_of_nonpos h]
  have id : θ - η * (-Γ₀ / e) = (θ - sin θ) + ((e - X) * sin θ + Y * (1 - cos θ) - (Y - η * Γ) - η * (Γ - Γ₀)) / e := by
    field_simp; linear_combination h0
  have b1 : |(e - X) * sin θ| ≤ C * R * η ^ 2 := by
    rw [abs_mul, abs_sub_comm]
    calc _ ≤ C * η * (R * η) := mul_le_mul hX (sb.trans tR) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b2 : |Y * (1 - cos θ)| ≤ C * R * η ^ 2 := by
    rw [abs_mul]
    calc _ ≤ C * η * (R * η) := mul_le_mul hY (cb.trans tR) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b3 : |η * (Γ - Γ₀)| ≤ G * R * η ^ 2 := by
    rw [abs_mul, abs_of_pos η0]
    calc _ ≤ η * (G * (R * η)) := mul_le_mul_of_nonneg_left (hΓ.trans (mul_le_mul_of_nonneg_left tR G0)) η0.le
      _ = _ := by ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add (ts.trans t2) ?_
  rw [abs_div, abs_of_pos e0, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ e0.le
  have c1 := abs_le.1 b1; have c2 := abs_le.1 b2; have c3 := abs_le.1 b3; have c4 := abs_le.1 hY2
  rw [abs_le]; constructor <;> nlinarith

/-! ## 5. One lap -/

/-- The law as a field of the three numbers. -/
def threeLaw (U : Four → ℝ) (η ℓ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(z.1 ^ 2 * (z.2.1 + η * slopeP U (η, z.1, z.2.1, ℓ))), z.1 ^ 2 * (ℓ ^ 2 * z.1 - 1 + η * slopeK U (η, z.1, z.2.1, ℓ)), ℓ * z.1 ^ 2 + η * slopeL U (η, z.1, z.2.1, ℓ))

theorem threeLaw_smooth {U : Four → ℝ} (hU : ContDiff ℝ 2 U) (η ℓ : ℝ) : ContDiff ℝ 1 (threeLaw U η ℓ) := by
  obtain ⟨hk, hp, hL⟩ := slopes_smooth hU
  have i : ContDiff ℝ 1 fun z : ℝ × ℝ × ℝ => ((η, z.1, z.2.1, ℓ) : Four) := by fun_prop
  have a := hk.comp i; have b := hp.comp i; have c := hL.comp i
  simp only [Function.comp_def] at a b c
  unfold threeLaw; fun_prop

theorem runs_moves {U : Four → ℝ} {η ℓ T : ℝ} {f : ℝ → ℝ × ℝ × ℝ} (h : LimitEnds.Runs (threeLaw U η ℓ) univ T f) : LapMoves U η ℓ T (fun t => (f t).1) (fun t => (f t).2.1) fun t => (f t).2.2 :=
  ⟨fun t ht => (h t ht).2.fst, fun t ht => (h t ht).2.snd.fst, fun t ht => (h t ht).2.snd.snd⟩

/-- The line and the size, from the two still numbers. -/
theorem line_size (η ℓ : ℝ) (k p φ : ℝ → ℝ) (t : ℝ) : ℓ * p t = (five η ℓ k p φ t).2.1 * sin (φ t) + (five η ℓ k p φ t).2.2.1 * cos (φ t) ∧
    ℓ ^ 2 * k t = 1 + (five η ℓ k p φ t).2.1 * cos (φ t) - (five η ℓ k p φ t).2.2.1 * sin (φ t) := by
  have := sin_sq_add_cos_sq (φ t)
  simp only [five]
  exact ⟨by linear_combination (-(ℓ * p t)) * this, by linear_combination (-(ℓ ^ 2 * k t - 1)) * this⟩

/-- Near its ellipse a motion stays in a box. -/
theorem in_lap_box {η ℓ e C : ℝ} {k p φ : ℝ → ℝ} {t : ℝ} (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) (a : |(five η ℓ k p φ t).2.1 - e| ≤ e / 4) (b : |(five η ℓ k p φ t).2.2.1| ≤ 1) (d : |φ t| ≤ C) :
    ‖(k t, p t, φ t)‖ ≤ max (4 / ℓ ^ 2) (max (3 / ℓ) C) := by
  obtain ⟨l, z⟩ := line_size η ℓ k p φ t
  generalize (five η ℓ k p φ t).2.1 = X at *
  generalize (five η ℓ k p φ t).2.2.1 = Y at *
  have X2 : |X| ≤ 2 := by have := abs_add_le (X - e) e; rw [sub_add_cancel, abs_of_pos e0] at this; linarith
  have i : ∀ {s c : ℝ}, |s| ≤ 1 → |c| ≤ 1 → |X * s| ≤ 2 ∧ |Y * c| ≤ 1 := fun {s c} hs hc => by
    rw [abs_mul, abs_mul]
    exact ⟨(mul_le_mul X2 hs (abs_nonneg _) two_pos.le).trans (by norm_num), (mul_le_mul b hc (abs_nonneg _) one_pos.le).trans (by norm_num)⟩
  have i1 := i (abs_sin_le_one (φ t)) (abs_cos_le_one (φ t))
  have i2 := i (abs_cos_le_one (φ t)) (abs_sin_le_one (φ t))
  have x1 := abs_le.1 i1.1; have x2 := abs_le.1 i1.2; have x3 := abs_le.1 i2.1; have x4 := abs_le.1 i2.2
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨le_max_of_le_left ?_, le_max_of_le_right (le_max_of_le_left ?_), le_max_of_le_right (le_max_of_le_right d)⟩
  · rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : 0 < ℓ ^ 2), ← abs_mul, mul_comm, z, abs_le]; constructor <;> linarith
  · rw [le_div_iff₀ hℓ]; nth_rewrite 1 [← abs_of_pos hℓ]; rw [← abs_mul, mul_comm, l, abs_le]; constructor <;> linarith

/-- And it is back at its distance. -/
theorem size_num {ℓ e C R X Y θ η k : ℝ} (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) (a : |X - e| ≤ C * η) (b : |Y| ≤ C * η) (t1 : |θ| ≤ R * η) (hηR : R * η ≤ 1) (z : ℓ ^ 2 * k = 1 + X * cos θ - Y * sin θ) :
    |k - (1 + e) / ℓ ^ 2| ≤ (2 * C + R) / ℓ ^ 2 * η := by
  have e' : k - (1 + e) / ℓ ^ 2 = ((X - e) * cos θ - e * (1 - cos θ) - Y * sin θ) / ℓ ^ 2 := by field_simp; linear_combination z
  have q1 : |(X - e) * cos θ| ≤ C * η := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans a
  have q2 : |Y * sin θ| ≤ C * η := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans b
  have q3 : |e * (1 - cos θ)| ≤ R * η := by
    have c1 := cos_le_one θ
    have c2 := one_sub_sq_div_two_le_cos (x := θ)
    rw [abs_of_nonneg (mul_nonneg e0.le (by linarith))]
    have s := sq_abs θ
    have n := abs_nonneg θ
    have : 1 - cos θ ≤ R * η := by nlinarith
    nlinarith [sub_nonneg.2 c1]
  rw [e', abs_div, abs_of_pos (by positivity : 0 < ℓ ^ 2)]
  have r1 := abs_le.1 q1; have r2 := abs_le.1 q2; have r3 := abs_le.1 q3
  calc _ ≤ (2 * C + R) * η / ℓ ^ 2 := div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    _ = _ := by ring

/-- **One lap under any correction.** Let `U` be any smooth correction to Newton's energy, of the strength `η`. From the closest point of an ellipse there is a motion for more than a lap; every such motion comes to a closest
point again, and it does so at the angle `2π + η · onward U ℓ e`, up to `C η²`, at the same distance up to `C η`. -/
theorem any_lap {U : Four → ℝ} {ℓ e : ℝ} (hU : ContDiff ℝ 2 U) (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) : ∃ T C η₀ : ℝ, 0 < T ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    (∃ k p φ : ℝ → ℝ, LapMoves U η ℓ T k p φ ∧ FromClosest ℓ e k p φ) ∧ ∀ k p φ : ℝ → ℝ, LapMoves U η ℓ T k p φ → FromClosest ℓ e k p φ →
      (∃ t ∈ Ico 0 T, φ t ∈ Icc (3 * π / 2) (5 * π / 2) ∧ p t = 0) ∧
        ∀ t ∈ Ico 0 T, φ t ∈ Icc (3 * π / 2) (5 * π / 2) → p t = 0 → |φ t - 2 * π - η * onward U ℓ e| ≤ C * η ^ 2 ∧ |k t - (1 + e) / ℓ ^ 2| ≤ C * η := by
  have c0 : 0 < slowest ℓ e := by have := sub_pos.2 e1; unfold slowest; positivity
  have pi0 := pi_pos
  obtain ⟨T, hT⟩ : ∃ T, T = 3 * π / slowest ℓ e := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨C, η₁, C1, h1, H⟩ := second_order hU hℓ e0 e1 T0
  have pc := (pull0_smooth hU hℓ e0 e1).continuous
  obtain ⟨G, G0, hG⟩ := flat (pull0_smooth hU hℓ e0 e1) 10
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * C / e := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = R ^ 2 + (2 * C * R + C + G * R) / e := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have KK : 0 ≤ (2 * C + R) / ℓ ^ 2 := by positivity
  refine ⟨T, K + (2 * C + R) / ℓ ^ 2, min η₁ (1 / R), T0, by positivity, fun η η0 hη => ⟨?_, fun k p φ h st => ?_⟩⟩
  · -- a motion for the whole time
    obtain ⟨f, f0, hf⟩ := goes_on (F := threeLaw U η ℓ) (V := univ) (z := ((1 + e) / ℓ ^ 2, 0, 0)) (T₀ := T) (K := Metric.closedBall 0 (max (4 / ℓ ^ 2) (max (3 / ℓ) C))) isOpen_univ
      (fun z _ => (threeLaw_smooth hU η ℓ).contDiffAt) (mem_univ _) (isCompact_closedBall _ _) (subset_univ _) fun T' f hT' f0 hf t ht => by
        have st : FromClosest ℓ e (fun t => (f t).1) (fun t => (f t).2.1) fun t => (f t).2.2 := ⟨by rw [f0], by rw [f0], by rw [f0]⟩
        obtain ⟨-, N⟩ := H η T' η0 (hη.trans (min_le_left _ _)) hT' _ _ _ (runs_moves hf) st
        obtain ⟨a, b, c, a', d, -⟩ := N t ht
        exact mem_closedBall_zero_iff.2 (in_lap_box hℓ e0 e1 a' (b.trans c) d)
    exact ⟨_, _, _, runs_moves hf, by rw [f0], by rw [f0], by rw [f0]⟩
  · obtain ⟨up, N⟩ := H η T η0 (hη.trans (min_le_left _ _)) le_rfl k p φ h st
    have hηR : R * η ≤ 1 := by have := hη.trans (min_le_right _ _); rw [le_div_iff₀ R0] at this; linarith
    have line := fun t => (line_size η ℓ k p φ t).1
    have size := fun t => (line_size η ℓ k p φ t).2
    constructor
    · -- the momentum along the line changes its sign
      have b2 : slowest ℓ e * (5 * π / 2 / slowest ℓ e) = 5 * π / 2 := by field_simp
      have bT : 5 * π / 2 / slowest ℓ e < T := by rw [hT]; exact div_lt_div_of_pos_right (by linarith) c0
      have b0 : 0 ≤ 5 * π / 2 / slowest ℓ e := by positivity
      have top := up 0 _ le_rfl b0 bT
      rw [st.φ0, zero_add, sub_zero, b2] at top
      have cφ : ContinuousOn φ (Icc 0 (5 * π / 2 / slowest ℓ e)) := fun s hs => ((h.dφ s ⟨hs.1, hs.2.trans_lt bT⟩).continuousWithinAt).mono fun u hu => hu.1
      have cp : ContinuousOn p (Icc 0 (5 * π / 2 / slowest ℓ e)) := fun s hs => ((h.dp s ⟨hs.1, hs.2.trans_lt bT⟩).continuousWithinAt).mono fun u hu => hu.1
      obtain ⟨t₁, i1, q1⟩ := intermediate_value_Icc b0 cφ (show 3 * π / 2 ∈ Icc (φ 0) _ from ⟨by rw [st.φ0]; positivity, by linarith⟩)
      obtain ⟨t₂, i2, q2⟩ := intermediate_value_Icc b0 cφ (show 5 * π / 2 ∈ Icc (φ 0) _ from ⟨by rw [st.φ0]; positivity, top⟩)
      have t12 : t₁ ≤ t₂ := by
        by_contra c; push Not at c
        have := up t₂ t₁ i2.1 c.le (i1.2.trans_lt bT)
        rw [q1, q2] at this
        nlinarith [mul_pos c0 (sub_pos.2 c)]
      have Xp : ∀ t ∈ Ico 0 T, 0 < (five η ℓ k p φ t).2.1 := fun t ht => by have := (abs_le.1 (N t ht).2.2.2.1).1; linarith
      have s1 : sin (3 * π / 2) = -1 := by rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
      have c1 : cos (3 * π / 2) = 0 := by rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
      have s2 : sin (5 * π / 2) = 1 := by rw [show 5 * π / 2 = π / 2 + 2 * π by ring, sin_add_two_pi, sin_pi_div_two]
      have c2 : cos (5 * π / 2) = 0 := by rw [show 5 * π / 2 = π / 2 + 2 * π by ring, cos_add_two_pi, cos_pi_div_two]
      have l1 := line t₁; rw [q1, s1, c1] at l1
      have l2 := line t₂; rw [q2, s2, c2] at l2
      have n1 : p t₁ ≤ 0 := by
        have := Xp t₁ ⟨i1.1, i1.2.trans_lt bT⟩
        by_contra c; push Not at c; have := mul_pos hℓ c; linarith
      have n2 : 0 ≤ p t₂ := by
        have := Xp t₂ ⟨i2.1, i2.2.trans_lt bT⟩
        by_contra c; push Not at c; have := mul_neg_of_pos_of_neg hℓ c; linarith
      obtain ⟨t, it, qt⟩ := intermediate_value_Icc t12 (cp.mono (Icc_subset_Icc i1.1 i2.2)) (show (0 : ℝ) ∈ Icc _ _ from ⟨n1, n2⟩)
      have tT : t < T := it.2.trans_lt (i2.2.trans_lt bT)
      refine ⟨t, ⟨i1.1.trans it.1, tT⟩, ⟨?_, ?_⟩, qt⟩
      · have := up t₁ t i1.1 it.1 tT; rw [q1] at this; linarith [mul_nonneg c0.le (sub_nonneg.2 it.1)]
      · have := up t t₂ (i1.1.trans it.1) it.2 (i2.2.trans_lt bT); rw [q2] at this; linarith [mul_nonneg c0.le (sub_nonneg.2 it.2)]
    · intro t ht hφ p0
      obtain ⟨a, b, c, a', d, f⟩ := N t ht
      have sθ : sin (φ t) = sin (φ t - 2 * π) := (sin_sub_two_pi _).symm
      have cθ : cos (φ t) = cos (φ t - 2 * π) := (cos_sub_two_pi _).symm
      have θb : |φ t - 2 * π| ≤ π / 2 := abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      have l := line t; rw [p0, mul_zero, sθ, cθ] at l
      have hΓ : |(∫ u in (0 : ℝ)..φ t, pull0 U ℓ e u) - ∫ u in (0 : ℝ)..2 * π, pull0 U ℓ e u| ≤ G * |φ t - 2 * π| := by
        rw [intervalIntegral.integral_interval_sub_left (pc.intervalIntegrable _ _) (pc.intervalIntegrable _ _)]
        have p4 := pi_le_four
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2 * π) (b := φ t) (C := G) (f := pull0 U ℓ e) fun u hu => by
          have hu' := uIoc_subset_uIcc hu
          have : ‖u‖ ≤ 10 := by
            rw [mem_uIcc] at hu'
            rw [Real.norm_eq_abs]
            rcases hu' with q | q <;> rw [abs_le] <;> constructor <;> linarith [hφ.1, hφ.2, q.1, q.2]
          exact (hG u u this this).1
        simpa [Real.norm_eq_abs] using this
      obtain ⟨t1, t2⟩ := turn_num e0 e1 C1 G0 η0 (by rw [← hR]; exact hηR) a a' b θb l.symm f hΓ
      rw [← hR] at t1 t2; rw [← hK] at t2
      have on : η * (-(∫ u in (0 : ℝ)..2 * π, pull0 U ℓ e u) / e) = η * onward U ℓ e := rfl
      rw [on] at t2
      refine ⟨t2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), ?_⟩
      have z := size t; rw [sθ, cθ] at z
      exact (size_num hℓ e0 e1 a b t1 hηR z).trans (mul_le_mul_of_nonneg_right (by linarith) η0.le)

end RH.PairWaves

end

#print axioms RH.PairWaves.goes_on
#print axioms RH.PairWaves.flat
#print axioms RH.PairWaves.still_rates
#print axioms RH.PairWaves.near_ellipse
#print axioms RH.PairWaves.second_order
#print axioms RH.PairWaves.turn_num
#print axioms RH.PairWaves.any_lap
