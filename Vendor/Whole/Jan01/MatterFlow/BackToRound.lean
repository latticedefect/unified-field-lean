import Vendor.Whole.Jan01.MatterFlow.OutOfRound

/-!
# Does the flow bring a universe with a field back to round? Three endings, and one number decides

Tom, 2027-01-01: "chase whether the flow brings it back to round". The flow of `Light.lean`, with the field along one side and no other matter that pushes, for a universe whose two sides across the field are equal at the start (a round one is the first case). `X` is the square of the side along the field, `Y` of a side across it, `q = κ/e²`, so that `qφ²` is the strength of the field in `rest_with_field_iff`.

* **`across_equal`**: the two sides across stay equal.
* **`product_law`**: `1/(XY)` grows at the constant rate `2`, with the field or without it. **`kept`**: `φ` and `X − qφ²` fall by one and the same factor, so the sign of `X − qφ²` never changes.
* **`back_to_round`**: if `X > qφ²` at the start, the universe goes back to round.
* **`on_the_line`**: if `X = qφ²`, it does not: `Y/X` tends to `2`.
* **`crushed`**: if `X < qφ²`, the side along the field goes to nothing beside the other two: `Y/X` tends to infinity, the field does not fade but tends to `φ₀ (1 − X₀/(qφ₀²))`, and `Y` tends to half of the strength that is left.
* **`round_again_iff`**: so a round universe with a field comes back to round exactly when `qφ² < X` at the start.
* **`own_time_ends`**, **`own_time_endless`**: in the flow's own time the first two end after a finite time, as a closed universe without a field does (`RH.HalphenFlow.universe_life`), and the third lasts for ever.
* `fieldFlow_iff`: the equations here are the flow of the tree's metric and of the tree's field.

**What it teaches.** The round shape wins against a weak field and loses against a strong one, and the line between them is where the square of the side equals the strength of the field. A strong field saves the universe from ending: what is left is a sphere of two dimensions with the field's lines through it, held open by them.

**Triviality check.** The system is solved exactly by the two laws, so each ending is a limit of known functions. The laws themselves are two lines once they are seen.

**Where the rest is.** That there is such a flow for all of the time `t` from every start, and only one, is `ForAllTime.lean`. In that time `t` the own time runs at the rate `e^{2Σb}`. The endings for two different sides across the field are in `Uneven.lean`. **Not here.** A fluid beside the field, with which `X − qφ²` is not kept.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open Filter Topology Set
open RH.GravityLaw RH.GravityLaw.BianchiNine RH.HalphenFlow
open RH.GaugeUniverse (gaugeStress)
open Real (exp log)

/-! ## 1. Tools -/

/-- A linear equation `v' = G v` from `0` on: every solution is its start times one positive function. -/
theorem linear_exp {G : ℝ → ℝ} (hG : ContinuousOn G (Ici 0)) :
    ∃ E : ℝ → ℝ, E 0 = 1 ∧ (∀ t, 0 < E t) ∧ (∀ t ≥ 0, HasDerivAt E (G t * E t) t) ∧ ∀ v : ℝ → ℝ, (∀ t ≥ 0, HasDerivAt v (G t * v t) t) → ∀ t ≥ 0, v t = v 0 * E t := by
  have hc : Continuous fun t => G (max t 0) := hG.comp_continuous (continuous_id.max continuous_const) fun t => mem_Ici.2 (le_max_right _ _)
  have hH : ∀ t ≥ (0 : ℝ), HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, G (max s 0)) (G t) t := fun t ht => by
    have h := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    rwa [max_eq_left ht] at h
  refine ⟨fun t => exp (∫ s in (0 : ℝ)..t, G (max s 0)), by simp, fun t => Real.exp_pos _, fun t ht => (hH t ht).exp.congr_deriv (mul_comm _ _), fun v hv t ht => ?_⟩
  have hd : ∀ s ≥ (0 : ℝ), HasDerivAt (fun t => v t * exp (-∫ s in (0 : ℝ)..t, G (max s 0))) 0 s := fun s hs => ((hv s hs).fun_mul (hH s hs).fun_neg.exp).congr_deriv (by ring)
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t) (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt) (fun s hs => (hd s hs.1).hasDerivWithinAt) t (right_mem_Icc.2 ht)
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- If a rate tends to `l`, the function over `a + 2t` tends to `l/2`. -/
theorem rate_limit {f f' : ℝ → ℝ} {a l : ℝ} (ha : 0 < a) (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hl : Tendsto f' atTop (𝓝 l)) : Tendsto (fun t => f t / (a + 2 * t)) atTop (𝓝 (l / 2)) := by
  have hg : ∀ t ≥ (0 : ℝ), HasDerivAt (fun t => f t - l / 2 * (a + 2 * t)) (f' t - l) t := fun t ht =>
    ((hf t ht).fun_sub ((((hasDerivAt_id t).const_mul 2).const_add a).const_mul (l / 2))).congr_deriv (by simp)
  have key : Tendsto (fun t => (f t - l / 2 * (a + 2 * t)) / (a + 2 * t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hl) (ε / 2) (half_pos hε)
    set T' := max T 0 with hT'
    set g := fun t => f t - l / 2 * (a + 2 * t) with hgd
    refine ⟨max T' (|g T'| / ε), fun t ht => ?_⟩
    have h1 : T' ≤ t := (le_max_left _ _).trans ht
    have h2 : |g T'| / ε ≤ t := (le_max_right _ _).trans ht
    have h0 : 0 ≤ T' := le_max_right _ _
    have ht0 : 0 ≤ t := h0.trans h1
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := fun t => f' t - l) (C := ε / 2) (a := T') (b := t) (fun s hs => (hg s (h0.trans hs.1)).hasDerivWithinAt)
      (fun s hs => by have := hT s ((le_max_left _ _).trans hs.1); rw [Real.dist_eq] at this; exact this.le) t (right_mem_Icc.2 h1)
    rw [Real.norm_eq_abs] at hm
    have h3 : |g t| ≤ |g T'| + ε / 2 * (t - T') := by have := abs_sub_abs_le_abs_sub (g t) (g T'); linarith
    have h4 : |g T'| ≤ ε * t := by rwa [div_le_iff₀ hε, mul_comm] at h2
    have hp : 0 < a + 2 * t := by linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    have h5 : ε / 2 * (t - T') ≤ ε / 2 * t := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 0 < ε * a := mul_pos hε ha
    have h7 : 0 ≤ ε * t := mul_nonneg hε.le ht0
    show |g t| < ε * (a + 2 * t)
    linarith
  refine ((key.add_const (l / 2)).congr' ?_).trans (by rw [zero_add])
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hp : a + 2 * t ≠ 0 := by positivity
  field_simp; ring

/-! ## 2. The flow -/

/-- The flow with the field along the first side, from the time `0` on, in the time of `flow_light_iff`. -/
structure FieldFlow (q : ℝ) (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ) : Prop where
  sides : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i + side i * (q / 2 * (exp (2 * c t 0) * φ t ^ 2))) t
  field : ∀ t ≥ 0, HasDerivAt φ (-(exp (2 * c t 0) ^ 2 * φ t)) t

/-- **These are the flows of the tree's metric and of the tree's field**, with the stress of the field as the source, at the coupling `q = κ/e²`. -/
theorem fieldFlow_iff {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} {κ e : ℝ} (he : e ≠ 0) :
    FieldFlow (κ / e ^ 2) c φ ↔ ∀ s ≥ 0, (∀ x : Coord 4, Real.sin (x 1) ≠ 0 → ∀ k j, HasDerivAt (fun s => still (c s) x k j)
      (-2 * (exp (2 * ∑ k, c s k) * (ricci (still (c s)) k j x - (κ * (0 - 0) / 2 + 0) * (still (c s) x k j + coframe x 0 k * coframe x 0 j) -
        κ * (gaugeStress e (still (c s)) (alongSide fun _ => φ s) x k j - gaugeStress e (still (c s)) (alongSide fun _ => φ s) x 0 0 * (coframe x 0 k * coframe x 0 j))))) s) ∧
      ∀ x : Coord 4, Real.sin (x 1) ≠ 0 → ∀ j, HasDerivAt (fun s => alongSide (fun _ => φ s) 0 j x) (exp (2 * ∑ k, c s k) * current (still (c s)) (alongSide fun _ => φ s) 0 j x) s := by
  have e1 : ∀ s i, wallForce (c s) i + push κ 0 0 0 (c s) + κ * (side i * (exp (2 * c s 0) * φ s ^ 2 / (2 * e ^ 2))) = wallForce (c s) i + side i * (κ / e ^ 2 / 2 * (exp (2 * c s 0) * φ s ^ 2)) := fun s i => by
    rw [stiff_no_push]; field_simp; ring
  constructor
  · intro h s hs
    exact ⟨(flow_light_iff he).2 fun i => (e1 s i).symm ▸ h.sides s hs i, field_flow_iff.2 (h.field s hs)⟩
  · intro h
    exact ⟨fun t ht i => (e1 t i) ▸ (flow_light_iff he).1 (h t ht).1 i, fun t ht => field_flow_iff.1 (h t ht).2⟩

theorem start_pos (c : ℝ → Fin 3 → ℝ) : 0 < (exp (2 * c 0 0) * exp (2 * c 0 1))⁻¹ := by positivity

section flow
variable {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ)
include h

theorem FieldFlow.cont (i : Fin 3) : ContinuousOn (fun t => exp (2 * c t i)) (Ici 0) := fun t ht => (((h.sides t ht i).const_mul 2).exp).continuousAt.continuousWithinAt

theorem FieldFlow.cont_field : ContinuousOn φ (Ici 0) := fun t ht => (h.field t ht).continuousAt.continuousWithinAt

theorem FieldFlow.dside {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) : HasDerivAt (fun t => exp (2 * c t i)) (2 * exp (2 * c t i) * (wallForce (c t) i + side i * (q / 2 * (exp (2 * c t 0) * φ t ^ 2)))) t :=
  (((h.sides t ht i).const_mul 2).exp).congr_deriv (by ring)

/-- **The two sides across the field stay equal.** -/
theorem FieldFlow.across_equal (h12 : c 0 1 = c 0 2) : ∀ t ≥ 0, c t 1 = c t 2 := by
  have s1 : side 1 = 1 := rfl
  have s2 : side 2 = 1 := rfl
  obtain ⟨E, -, -, -, hE⟩ := linear_exp (G := fun t => exp (2 * c t 0) ^ 2 - (exp (2 * c t 1) + exp (2 * c t 2)) ^ 2 + q * (exp (2 * c t 0) * φ t ^ 2))
    ((((h.cont 0).pow 2).sub (((h.cont 1).add (h.cont 2)).pow 2)).add (continuousOn_const.mul ((h.cont 0).mul (h.cont_field.pow 2))))
  intro t ht
  have hv := hE (fun t => exp (2 * c t 1) - exp (2 * c t 2)) (fun t ht => ((h.dside ht 1).fun_sub (h.dside ht 2)).congr_deriv (by rw [wallForce_one, wallForce_two, s1, s2]; ring)) t ht
  rw [h12, sub_self, zero_mul] at hv
  have := Real.exp_injective (sub_eq_zero.1 hv)
  linarith

variable (h12 : c 0 1 = c 0 2)
include h12

theorem FieldFlow.dX {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => exp (2 * c t 0)) (-(exp (2 * c t 0) ^ 3) - q * exp (2 * c t 0) ^ 2 * φ t ^ 2) t := by
  have s0 : side 0 = -1 := rfl
  refine (h.dside ht 0).congr_deriv ?_
  rw [wallForce_zero, ← h.across_equal h12 t ht, s0]; ring

theorem FieldFlow.dY {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => exp (2 * c t 1)) (exp (2 * c t 1) * (exp (2 * c t 0) ^ 2 - 2 * exp (2 * c t 0) * exp (2 * c t 1) + q * exp (2 * c t 0) * φ t ^ 2)) t := by
  have s1 : side 1 = 1 := rfl
  refine (h.dside ht 1).congr_deriv ?_
  rw [wallForce_one, ← h.across_equal h12 t ht, s1]; ring

/-- **The product law**: `1/(XY)` grows at the constant rate `2`, whatever the field. -/
theorem FieldFlow.product_law {t : ℝ} (ht : 0 ≤ t) : (exp (2 * c t 0) * exp (2 * c t 1))⁻¹ = (exp (2 * c 0 0) * exp (2 * c 0 1))⁻¹ + 2 * t := by
  have hd : ∀ s ≥ (0 : ℝ), HasDerivAt (fun t => (exp (2 * c t 0) * exp (2 * c t 1))⁻¹ - 2 * t) 0 s := fun s hs => by
    have hX := Real.exp_ne_zero (2 * c s 0)
    have hY := Real.exp_ne_zero (2 * c s 1)
    refine ((((h.dX h12 hs).fun_mul (h.dY h12 hs)).fun_inv (mul_ne_zero hX hY)).fun_sub ((hasDerivAt_id s).const_mul 2)).congr_deriv ?_
    field_simp; ring
  have := constant_of_has_deriv_right_zero (a := 0) (b := t) (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt) (fun s hs => (hd s hs.1).hasDerivWithinAt) t (right_mem_Icc.2 ht)
  simp only [mul_zero, sub_zero] at this
  linarith

/-- **The field and the distance from the line fall by one factor** `E`, with `E' = −X² E`. -/
theorem FieldFlow.kept : ∃ E : ℝ → ℝ, E 0 = 1 ∧ (∀ t, 0 < E t) ∧ (∀ t ≥ 0, HasDerivAt E (-(exp (2 * c t 0) ^ 2) * E t) t) ∧ (∀ t ≥ 0, φ t = φ 0 * E t) ∧ ∀ t ≥ 0, exp (2 * c t 0) - q * φ t ^ 2 = (exp (2 * c 0 0) - q * φ 0 ^ 2) * E t := by
  obtain ⟨E, h0, h1, h2, h3⟩ := linear_exp (G := fun t => -(exp (2 * c t 0) ^ 2)) ((h.cont 0).pow 2).neg
  refine ⟨E, h0, h1, h2, h3 φ fun t ht => (h.field t ht).congr_deriv (by ring), h3 (fun t => exp (2 * c t 0) - q * φ t ^ 2) fun t ht => ?_⟩
  exact ((h.dX h12 ht).fun_sub (((h.field t ht).fun_pow 2).const_mul q)).congr_deriv (by push_cast; ring)

/-- `1/X²` grows at the rate `2 (1 + qφ²/X)`. -/
theorem FieldFlow.dz {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => (exp (2 * c t 0) ^ 2)⁻¹) (2 + 2 * (q * φ t ^ 2 / exp (2 * c t 0))) t := by
  have hX := Real.exp_ne_zero (2 * c t 0)
  refine (((h.dX h12 ht).fun_pow 2).fun_inv (pow_ne_zero 2 hX)).congr_deriv ?_
  push_cast; field_simp; ring

/-- The ratio of the squares of the sides is `1/X²` over `1/(XY)`. -/
theorem FieldFlow.ratio {t : ℝ} (ht : 0 ≤ t) : exp (2 * (c t 1 - c t 0)) = (exp (2 * c t 0) ^ 2)⁻¹ / ((exp (2 * c 0 0) * exp (2 * c 0 1))⁻¹ + 2 * t) := by
  have hX := Real.exp_ne_zero (2 * c t 0)
  have hY := Real.exp_ne_zero (2 * c t 1)
  rw [← h.product_law h12 ht, mul_sub, Real.exp_sub]; field_simp

/-- If the ratio of the squares has a positive limit, the difference of the sides has half of its logarithm. -/
theorem FieldFlow.gap_limit {l : ℝ} (hl : 0 < l) (hz : Tendsto (fun t => 2 + 2 * (q * φ t ^ 2 / exp (2 * c t 0))) atTop (𝓝 (2 * l))) : Tendsto (fun t => c t 1 - c t 0) atTop (𝓝 (log l / 2)) := by
  have h1 := rate_limit (start_pos c) (fun t ht => h.dz h12 ht) hz
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h1
  refine (((Real.continuousAt_log hl.ne').tendsto.comp h1).div_const 2).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Function.comp]
  rw [← h.ratio h12 ht, Real.log_exp]; ring

/-! ## 3. The three endings -/

/-- While `X ≥ qφ²` the factor `E` goes to zero, and `1/X²` grows at most at the rate `4`. -/
theorem FieldFlow.fades (hq : 0 ≤ q) (h0 : q * φ 0 ^ 2 ≤ exp (2 * c 0 0)) {E : ℝ → ℝ} (e0 : E 0 = 1) (e1 : ∀ t, 0 < E t) (e2 : ∀ t ≥ 0, HasDerivAt E (-(exp (2 * c t 0) ^ 2) * E t) t) (e4 : ∀ t ≥ 0, exp (2 * c t 0) - q * φ t ^ 2 = (exp (2 * c 0 0) - q * φ 0 ^ 2) * E t) :
    (∀ t ≥ 0, (exp (2 * c t 0) ^ 2)⁻¹ ≤ (exp (2 * c 0 0) ^ 2)⁻¹ + 4 * t) ∧ Tendsto E atTop (𝓝 0) := by
  have hle : ∀ t ≥ 0, q * φ t ^ 2 / exp (2 * c t 0) ≤ 1 := fun t ht => by
    rw [div_le_one (Real.exp_pos _)]
    have := e4 t ht
    have := mul_nonneg (sub_nonneg.2 h0) (e1 t).le
    linarith
  have hz : ∀ t ≥ 0, (exp (2 * c t 0) ^ 2)⁻¹ ≤ (exp (2 * c 0 0) ^ 2)⁻¹ + 4 * t := fun t ht => by
    have hm : AntitoneOn (fun t => (exp (2 * c t 0) ^ 2)⁻¹ - 4 * t) (Ici 0) := by
      have hd : ∀ s ≥ (0 : ℝ), HasDerivAt (fun t => (exp (2 * c t 0) ^ 2)⁻¹ - 4 * t) (2 + 2 * (q * φ s ^ 2 / exp (2 * c s 0)) - 4 * 1) s := fun s hs => (h.dz h12 hs).fun_sub ((hasDerivAt_id s).const_mul 4)
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      have hs' : (0 : ℝ) ≤ s := interior_subset hs
      rw [(hd s hs').deriv]; linarith [hle s hs']
    have := hm (mem_Ici.2 (le_refl (0 : ℝ))) ht ht
    simp only [mul_zero, sub_zero] at this; linarith
  refine ⟨hz, ?_⟩
  set z := (exp (2 * c 0 0) ^ 2)⁻¹ with hzd
  have hzp : 0 < z := by positivity
  have h4 : ∀ t ≥ 0, E t ^ 4 ≤ z / (z + 4 * t) := fun t ht => by
    have hm : AntitoneOn (fun t => E t ^ 4 * (z + 4 * t)) (Ici 0) := by
      have hd : ∀ s ≥ (0 : ℝ), HasDerivAt (fun t => E t ^ 4 * (z + 4 * t)) (4 * E s ^ 4 * (1 - exp (2 * c s 0) ^ 2 * (z + 4 * s))) s := fun s hs =>
        (((e2 s hs).fun_pow 4).fun_mul (((hasDerivAt_id s).const_mul 4).const_add z)).congr_deriv (by simp; ring)
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      have hs' : (0 : ℝ) ≤ s := interior_subset hs
      rw [(hd s hs').deriv]
      have hX2 : 0 < exp (2 * c s 0) ^ 2 := by positivity
      have h5 : 1 ≤ exp (2 * c s 0) ^ 2 * (z + 4 * s) := by
        have := mul_le_mul_of_nonneg_left (hz s hs') hX2.le
        rwa [mul_inv_cancel₀ hX2.ne'] at this
      exact mul_nonpos_of_nonneg_of_nonpos (by have := e1 s; positivity) (by linarith)
    have := hm (mem_Ici.2 (le_refl (0 : ℝ))) ht ht
    simp only [e0, one_pow, one_mul, mul_zero, add_zero] at this
    have hp : 0 < z + 4 * t := by have : (0 : ℝ) ≤ t := ht; linarith
    rwa [le_div_iff₀ hp]
  have hlim : Tendsto (fun t : ℝ => z / (z + 4 * t)) atTop (𝓝 0) := (tendsto_const_nhds (x := z)).div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)))
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun t => ha.trans (e1 t), fun a ha => ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (pow_pos ha 4)), eventually_ge_atTop 0] with t h1 h2
  exact lt_of_pow_lt_pow_left₀ 4 ha.le ((h4 t h2).trans_lt h1)

/-- **A weak field: back to round.** If `qφ² < X` at the start, the difference between the sides goes to zero. -/
theorem FieldFlow.back_to_round (hq : 0 ≤ q) (h0 : q * φ 0 ^ 2 < exp (2 * c 0 0)) : Tendsto (fun t => c t 1 - c t 0) atTop (𝓝 0) := by
  obtain ⟨E, e0, e1, e2, e3, e4⟩ := h.kept h12
  obtain ⟨-, hE⟩ := h.fades h12 hq h0.le e0 e1 e2 e4
  have hψ : 0 < exp (2 * c 0 0) - q * φ 0 ^ 2 := sub_pos.2 h0
  have hg : Tendsto (fun t => q * φ t ^ 2 / exp (2 * c t 0)) atTop (𝓝 0) := by
    have hb : Tendsto (fun t => q * φ 0 ^ 2 / (exp (2 * c 0 0) - q * φ 0 ^ 2) * E t) atTop (𝓝 0) := by simpa using hE.const_mul (q * φ 0 ^ 2 / (exp (2 * c 0 0) - q * φ 0 ^ 2))
    refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ hb
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 : (exp (2 * c 0 0) - q * φ 0 ^ 2) * E t ≤ exp (2 * c t 0) := by rw [← e4 t ht]; have : 0 ≤ q * φ t ^ 2 := (by positivity); linarith
    have hpos := mul_pos hψ (e1 t)
    calc q * φ t ^ 2 / exp (2 * c t 0) ≤ q * φ t ^ 2 / ((exp (2 * c 0 0) - q * φ 0 ^ 2) * E t) := div_le_div_of_nonneg_left (by positivity) hpos h1
      _ = _ := by rw [e3 t ht]; have := (e1 t).ne'; field_simp
  have := h.gap_limit h12 one_pos (by simpa using (hg.const_mul 2).const_add 2)
  simpa using this

/-- **On the line: out of round for good.** If `qφ² = X` at the start, `Y/X` tends to `2`. -/
theorem FieldFlow.on_the_line (h0 : q * φ 0 ^ 2 = exp (2 * c 0 0)) : Tendsto (fun t => c t 1 - c t 0) atTop (𝓝 (log 2 / 2)) := by
  obtain ⟨E, -, -, -, -, e4⟩ := h.kept h12
  refine h.gap_limit h12 two_pos (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h1 := e4 t ht
  rw [h0, sub_self, zero_mul, sub_eq_zero] at h1
  rw [← h1, div_self (Real.exp_ne_zero _)]; norm_num

/-- **A strong field: crushed along its lines.** If `X < qφ²` at the start, the field tends to `φ₀ (1 − X₀/(qφ₀²))`, the square of a side across it to half of `q` times the square of that, and the ratio of the sides to infinity. -/
theorem FieldFlow.crushed (hq : 0 < q) (h0 : exp (2 * c 0 0) < q * φ 0 ^ 2) :
    Tendsto φ atTop (𝓝 (φ 0 * (1 - exp (2 * c 0 0) / (q * φ 0 ^ 2)))) ∧ Tendsto (fun t => exp (2 * c t 1)) atTop (𝓝 (q * (φ 0 * (1 - exp (2 * c 0 0) / (q * φ 0 ^ 2))) ^ 2 / 2)) ∧
      0 < q * (φ 0 * (1 - exp (2 * c 0 0) / (q * φ 0 ^ 2))) ^ 2 / 2 ∧ Tendsto (fun t => c t 1 - c t 0) atTop atTop := by
  obtain ⟨E, e0, e1, e2, e3, e4⟩ := h.kept h12
  have hX0 := Real.exp_pos (2 * c 0 0)
  set k := q * φ 0 ^ 2 with hk
  have hk0 : 0 < k := hX0.trans h0
  set m := 1 - exp (2 * c 0 0) / k with hm
  have hm0 : 0 < m := by rw [hm, sub_pos, div_lt_one hk0]; exact h0
  have hX : ∀ t ≥ 0, exp (2 * c t 0) = k * E t * (E t - m) := fun t ht => by
    have h1 := e4 t ht
    rw [e3 t ht] at h1
    have h2 : k * m = k - exp (2 * c 0 0) := by rw [hm]; field_simp
    linear_combination h1 + E t * h2
  have hδ : ∀ t ≥ 0, 0 < E t - m := fun t ht => by
    have h1 := Real.exp_pos (2 * c t 0)
    rw [hX t ht] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 (mul_pos hk0 (e1 t))
  have hE : Tendsto E atTop (𝓝 m) := by
    have hmono : MonotoneOn (fun t => (E t - m)⁻¹ - k ^ 2 * m ^ 3 * t) (Ici 0) := by
      have hd : ∀ s ≥ (0 : ℝ), HasDerivAt (fun t => (E t - m)⁻¹ - k ^ 2 * m ^ 3 * t) (k ^ 2 * E s ^ 3 - k ^ 2 * m ^ 3) s := fun s hs => by
        refine ((((e2 s hs).sub_const m).fun_inv (hδ s hs).ne').fun_sub ((hasDerivAt_id s).const_mul (k ^ 2 * m ^ 3))).congr_deriv ?_
        have := (hδ s hs).ne'
        rw [hX s hs]; field_simp
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      have hs' : (0 : ℝ) ≤ s := interior_subset hs
      rw [(hd s hs').deriv, ← mul_sub]
      exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_pow_left₀ hm0.le (by linarith [hδ s hs']) 3))
    have hinv : Tendsto (fun t => (E t - m)⁻¹) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (show 0 < k ^ 2 * m ^ 3 by positivity))
      filter_upwards [eventually_ge_atTop 0] with t ht
      have h1 := hmono (mem_Ici.2 (le_refl (0 : ℝ))) ht ht
      have h2 : 0 < (E 0 - m)⁻¹ := inv_pos.2 (hδ 0 le_rfl)
      simp only [mul_zero, sub_zero] at h1; simp only [id]; linarith
    have h3 := tendsto_inv_atTop_zero.comp hinv
    have h4 : Tendsto (fun t => E t - m) atTop (𝓝 0) := h3.congr fun t => by simp
    simpa using h4.add_const m
  have hφ : Tendsto φ atTop (𝓝 (φ 0 * m)) := (hE.const_mul (φ 0)).congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (e3 t ht).symm)
  have hX' : Tendsto (fun t => exp (2 * c t 0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => k * E t * (E t - m)) atTop (𝓝 (k * m * (m - m))) := (hE.const_mul k).mul (hE.sub_const m)
    rw [sub_self, mul_zero] at h1
    exact h1.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (hX t ht).symm)
  have hφ0 : φ 0 ≠ 0 := fun h1 => by rw [h1] at hk; simp at hk; linarith
  have hpos : 0 < q * (φ 0 * m) ^ 2 / 2 := by positivity
  have hY : Tendsto (fun t => exp (2 * c t 1)) atTop (𝓝 (q * (φ 0 * m) ^ 2 / 2)) := by
    have hd : ∀ t ≥ (0 : ℝ), HasDerivAt (fun t => (exp (2 * c t 0))⁻¹) (exp (2 * c t 0) + q * φ t ^ 2) t := fun t ht => by
      have := Real.exp_ne_zero (2 * c t 0)
      refine ((h.dX h12 ht).fun_inv this).congr_deriv ?_
      field_simp; ring
    have h1 := rate_limit (start_pos c) hd (by simpa using hX'.add ((hφ.pow 2).const_mul q))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hx := Real.exp_ne_zero (2 * c t 0)
    have hy := Real.exp_ne_zero (2 * c t 1)
    rw [← h.product_law h12 ht]; field_simp
  refine ⟨hφ, hY, hpos, ?_⟩
  have hXi : Tendsto (fun t => (exp (2 * c t 0))⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hX', Eventually.of_forall fun t => Real.exp_pos _⟩)
  have hr : Tendsto (fun t => exp (2 * c t 1) * (exp (2 * c t 0))⁻¹) atTop atTop := hY.pos_mul_atTop hpos hXi
  have hl := (Real.tendsto_log_atTop.comp hr).atTop_div_const two_pos
  refine hl.congr fun t => ?_
  simp only [Function.comp]
  rw [← Real.exp_neg, ← Real.exp_add, Real.log_exp]; ring

/-- **The flow's own time ends** for a weak field and on the line: it stays below a bound while `t` goes to infinity. -/
theorem FieldFlow.own_time_ends (hq : 0 ≤ q) (h0 : q * φ 0 ^ 2 ≤ exp (2 * c 0 0)) {S : ℝ → ℝ} (hS : ∀ t ≥ 0, HasDerivAt S (exp (2 * ∑ k, c t k)) t) : ∃ B, ∀ t ≥ 0, S t ≤ B := by
  obtain ⟨E, e0, e1, e2, e3, e4⟩ := h.kept h12
  obtain ⟨hz, -⟩ := h.fades h12 hq h0 e0 e1 e2 e4
  set a := (exp (2 * c 0 0) * exp (2 * c 0 1))⁻¹ with ha
  have ha0 : 0 < a := start_pos c
  set z := (exp (2 * c 0 0) ^ 2)⁻¹ with hzd
  have hz0 : 0 < z := by positivity
  set M := z / a + 2 with hM
  have hM0 : 0 < M := by positivity
  have hP : ∀ t ≥ (0 : ℝ), 0 < a + 2 * t := fun t ht => by have : (0 : ℝ) ≤ t := ht; linarith
  have hrate : ∀ t ≥ 0, exp (2 * ∑ k, c t k) ≤ √M * (√(a + 2 * t) * (a + 2 * t))⁻¹ := fun t ht => by
    have hp := hP t ht
    have hsp := Real.sqrt_pos.2 hp
    have pl := h.product_law h12 ht
    have hx := Real.exp_pos (2 * c t 0)
    have hy := Real.exp_pos (2 * c t 1)
    have e : exp (2 * ∑ k, c t k) = exp (2 * c t 1) * (a + 2 * t)⁻¹ := by
      rw [exp_two_sum, ← h.across_equal h12 t ht, ha, ← pl, inv_inv]; ring
    have hY2 : exp (2 * c t 1) ^ 2 ≤ M / (a + 2 * t) := by
      have h1 : exp (2 * c t 1) = (exp (2 * c t 0))⁻¹ * (a + 2 * t)⁻¹ := by rw [ha, ← pl]; field_simp
      have h2 : z + 4 * t ≤ M * (a + 2 * t) := by
        have : M * (a + 2 * t) = z + 4 * t + 2 * a + 2 * (z / a) * t := by rw [hM]; field_simp; ring
        rw [this]; have : 0 ≤ 2 * (z / a) * t := by have : (0 : ℝ) ≤ t := ht; positivity
        linarith
      rw [h1, mul_pow, inv_pow, le_div_iff₀ hp]
      calc (exp (2 * c t 0) ^ 2)⁻¹ * (a + 2 * t)⁻¹ ^ 2 * (a + 2 * t) ≤ M * (a + 2 * t) * (a + 2 * t)⁻¹ ^ 2 * (a + 2 * t) := by
            have := (hz t ht).trans h2
            have hnn : 0 ≤ (a + 2 * t)⁻¹ ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hnn) hp.le
        _ = M := by field_simp
    have hY : exp (2 * c t 1) ≤ √M * (√(a + 2 * t))⁻¹ := by
      have := Real.le_sqrt_of_sq_le hY2
      rwa [Real.sqrt_div hM0.le, div_eq_mul_inv] at this
    rw [e, mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hY (inv_pos.2 hp).le
  have hanti : AntitoneOn (fun t => S t + √M * (√(a + 2 * t))⁻¹) (Ici 0) := by
    have hd : ∀ s ≥ (0 : ℝ), HasDerivAt (fun t => S t + √M * (√(a + 2 * t))⁻¹) (exp (2 * ∑ k, c s k) - √M * (√(a + 2 * s) * (a + 2 * s))⁻¹) s := fun s hs => by
      have hp := hP s hs
      have hsp := (Real.sqrt_pos.2 hp).ne'
      have h1 : HasDerivAt (fun t : ℝ => a + 2 * t) 2 s := by simpa using ((hasDerivAt_id s).const_mul 2).const_add a
      refine ((hS s hs).fun_add (((h1.sqrt hp.ne').fun_inv hsp).const_mul √M)).congr_deriv ?_
      have hsq := Real.sq_sqrt hp.le
      rw [hsq]; field_simp; ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' : (0 : ℝ) ≤ s := interior_subset hs
    rw [(hd s hs').deriv]; linarith [hrate s hs']
  refine ⟨S 0 + √M * (√(a + 2 * 0))⁻¹, fun t ht => ?_⟩
  have h1 := hanti (mem_Ici.2 (le_refl (0 : ℝ))) ht ht
  have h2 : 0 ≤ √M * (√(a + 2 * t))⁻¹ := by positivity
  simp only at h1; linarith

/-- **With a strong field the flow's own time does not end.** -/
theorem FieldFlow.own_time_endless (hq : 0 < q) (h0 : exp (2 * c 0 0) < q * φ 0 ^ 2) {S : ℝ → ℝ} (hS : ∀ t ≥ 0, HasDerivAt S (exp (2 * ∑ k, c t k)) t) : Tendsto S atTop atTop := by
  obtain ⟨-, hY, hpos, -⟩ := h.crushed h12 hq h0
  set y := q * (φ 0 * (1 - exp (2 * c 0 0) / (q * φ 0 ^ 2))) ^ 2 / 2 with hy
  set a := (exp (2 * c 0 0) * exp (2 * c 0 1))⁻¹ with ha
  have ha0 : 0 < a := start_pos c
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hY.eventually (lt_mem_nhds (half_lt_self hpos))).and (eventually_ge_atTop 0))
  have hT0 : (0 : ℝ) ≤ T := (hT T le_rfl).2
  have hmono : MonotoneOn (fun t => S t - y / 4 * log (a + 2 * t)) (Ici T) := by
    have hd : ∀ s ≥ T, HasDerivAt (fun t => S t - y / 4 * log (a + 2 * t)) (exp (2 * ∑ k, c s k) - y / 4 * (2 / (a + 2 * s))) s := fun s hs => by
      have hs0 : (0 : ℝ) ≤ s := hT0.trans hs
      have h1 : HasDerivAt (fun t : ℝ => a + 2 * t) 2 s := by simpa using ((hasDerivAt_id s).const_mul 2).const_add a
      exact (hS s hs0).fun_sub ((h1.log (by positivity)).const_mul (y / 4))
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' : T ≤ s := interior_subset hs
    have hs0 : (0 : ℝ) ≤ s := hT0.trans hs'
    have hp : 0 < a + 2 * s := by positivity
    rw [(hd s hs').deriv]
    have e : exp (2 * ∑ k, c s k) = exp (2 * c s 1) * (a + 2 * s)⁻¹ := by
      rw [exp_two_sum, ← h.across_equal h12 s hs0, ha, ← h.product_law h12 hs0, inv_inv]; ring
    have h3 := mul_le_mul_of_nonneg_right (hT s hs').1.le (inv_pos.2 hp).le
    rw [e]
    have e5 : y / 4 * (2 / (a + 2 * s)) = y / 2 * (a + 2 * s)⁻¹ := by rw [div_eq_mul_inv 2]; ring
    rw [e5]; linarith
  have hlog : Tendsto (fun t => y / 4 * log (a + 2 * t) + (S T - y / 4 * log (a + 2 * T))) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ a (tendsto_id.const_mul_atTop two_pos))).const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop T] with t ht
  have := hmono (mem_Ici.2 (le_refl T)) ht ht
  simp only at this; linarith

end flow

/-- **A round universe with a field comes back to round exactly when the field is weak**: `qφ² < X` at the start. -/
theorem round_again_iff {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) (hq : 0 ≤ q) (hr : c 0 0 = c 0 1 ∧ c 0 1 = c 0 2) : Tendsto (fun t => aniso (c t)) atTop (𝓝 0) ↔ q * φ 0 ^ 2 < exp (2 * c 0 0) := by
  have ha : (fun t => aniso (c t)) =ᶠ[atTop] fun t => 2 * (c t 1 - c t 0) ^ 2 := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [aniso, ← h.across_equal hr.2 t ht]; ring
  rw [tendsto_congr' ha]
  constructor
  · intro hl
    by_contra hc
    rcases eq_or_lt_of_le (not_lt.1 hc) with h1 | h1
    · have h2 := ((h.on_the_line hr.2 h1.symm).pow 2).const_mul 2
      have h3 := tendsto_nhds_unique hl h2
      have : 0 < log 2 := Real.log_pos one_lt_two
      have : 0 < 2 * (log 2 / 2) ^ 2 := by positivity
      linarith
    · have hq0 : 0 < q := by
        rcases eq_or_lt_of_le hq with h2 | h2
        · rw [← h2, zero_mul] at h1; exact absurd h1 (not_lt.2 (Real.exp_pos _).le)
        · exact h2
      obtain ⟨-, -, -, h2⟩ := h.crushed hr.2 hq0 h1
      obtain ⟨t, h3, h4⟩ := ((hl.eventually (gt_mem_nhds one_pos)).and (h2.eventually_ge_atTop 1)).exists
      nlinarith
  · intro h0
    simpa using ((h.back_to_round hr.2 hq h0).pow 2).const_mul 2

end RH.MatterFlow

end

#print axioms RH.MatterFlow.fieldFlow_iff
#print axioms RH.MatterFlow.FieldFlow.across_equal
#print axioms RH.MatterFlow.FieldFlow.product_law
#print axioms RH.MatterFlow.FieldFlow.kept
#print axioms RH.MatterFlow.FieldFlow.back_to_round
#print axioms RH.MatterFlow.FieldFlow.on_the_line
#print axioms RH.MatterFlow.FieldFlow.crushed
#print axioms RH.MatterFlow.FieldFlow.own_time_ends
#print axioms RH.MatterFlow.FieldFlow.own_time_endless
#print axioms RH.MatterFlow.round_again_iff
