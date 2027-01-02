import Vendor.Whole.Jan01.MatterFlow.Uneven

/-!
# From every shape all three endings happen, and some field ends exactly on the line

Tom, 2027-01-01: "chase it with the two sides across different". `Uneven.lean` proves that a flow with a field along one side has one of three endings. Here each of them happens, whatever the three sides are at the start.

* **`near`**: on a finite stretch of time the flow depends continuously on its start.
* **`some_field_on_line`**: for any three sides and any coupling `q > 0` there is a field whose flow stays in the window for ever, so that `Y/X` and `W/X` tend to `2`.
* **`every_shape`**: for any three sides and any `q > 0` one field ends round, one on the line, one crushed.

**How.** The fields that end round are an open set, because such a flow is below the window at some finite time and its neighbours are too; so are the fields that end crushed. No field does both, a weak field does the first and a strong one the second. An interval is not the union of two such sets, so some field does neither, and it stays in the window.

**Triviality check.** The argument is the textbook one for a line between two open sets of starts. The content is that the two sets are open, which needs the sharp window of `Uneven.lean`, and that what is between them ends on the line.

**Not here.** That for given sides there is only one such field. Its value: for two equal sides across it is `qφ² = X` (`on_the_line`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open Filter Topology Set
open scoped NNReal
open RH.GravityLaw.BianchiNine RH.HalphenFlow
open Real (exp log)

/-- The bound of `stays_bounded`, as a function of the start. -/
def startBound (q T : ℝ) (y : (Fin 3 → ℝ) × ℝ) : ℝ := |reach q T y| + ‖y‖ + drop q T y * T

theorem continuous_startBound (q T : ℝ) : Continuous (startBound q T) := by
  have h1 : Continuous fun y : (Fin 3 → ℝ) × ℝ => fourth y.1 := by unfold fourth; fun_prop
  have h2 : Continuous (reach q T) := by
    have := h1.log fun y => (fourth_pos y.1).ne'
    unfold reach; fun_prop
  have h3 : Continuous (drop q T) := by unfold drop; fun_prop
  unfold startBound; fun_prop

/-- **The flow depends continuously on its start**, on a finite stretch of time. -/
theorem near {q : ℝ} (hq : 0 ≤ q) {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) {T : ℝ} (hT : 0 ≤ T) {U : Set ((Fin 3 → ℝ) × ℝ)} (hU : U ∈ 𝓝 (c T, φ T)) :
    ∃ δ > 0, ∀ {c' : ℝ → Fin 3 → ℝ} {φ' : ℝ → ℝ}, FieldFlow q c' φ' → dist (c' 0, φ' 0) (c 0, φ 0) < δ → (c' T, φ' T) ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  rcases eq_or_lt_of_le hT with h0 | h0
  · subst h0; exact ⟨ε, hε, fun _ hd => hεU (Metric.mem_ball.2 hd)⟩
  have d : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, FieldFlow q c φ → ∀ s ≥ 0, HasDerivAt (fun s => (c s, φ s)) (flowLaw q (c s, φ s)) s := fun h s hs => (hasDerivAt_pi.2 (h.sides s hs)).prodMk (h.field s hs)
  have cont : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, FieldFlow q c φ → ContinuousOn (fun s => (c s, φ s)) (Icc 0 T) := fun h s hs => (d h s hs.1).continuousAt.continuousWithinAt
  have bd : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, FieldFlow q c φ → ∀ s ∈ Icc 0 T, ‖(c s, φ s)‖ ≤ startBound q T (c 0, φ 0) := fun {c φ} h =>
    stays_bounded (y := fun s => (c s, φ s)) hq h0 le_rfl (cont h) fun s hs => d h s hs.1.le
  set r := startBound q T (c 0, φ 0) + 1 with hr
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzOnWith K (flowLaw q) (Metric.closedBall 0 r) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin 3 → ℝ) × ℝ) r).exists_bound_of_continuousOn ((contDiff_flowLaw q).continuous_fderiv one_ne_zero).continuousOn
    refine ⟨Real.toNNReal C, (convex_closedBall (0 : (Fin 3 → ℝ) × ℝ) r).lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => ((contDiff_flowLaw q).differentiable one_ne_zero) x) fun x hx => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC x hx).trans (Real.le_coe_toNNReal C)
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuous_iff.1 (continuous_startBound q T) (c 0, φ 0) 1 one_pos
  have hexp := Real.exp_pos (K * (T - 0))
  refine ⟨min δ (ε / (2 * exp (K * (T - 0)))), lt_min hδ (by positivity), fun {c' φ'} h' hd => hεU (Metric.mem_ball.2 ?_)⟩
  have h1 := (abs_lt.1 (by simpa [Real.dist_eq] using hδb _ (hd.trans_le (min_le_left _ _)))).2
  have h2 := dist_le_of_trajectories_ODE_of_mem (v := fun _ => flowLaw q) (s := fun _ => Metric.closedBall 0 r) (K := K) (a := 0) (b := T) (fun _ _ => hK)
    (cont h') (fun s hs => (d h' s hs.1).hasDerivWithinAt) (fun s hs => mem_closedBall_zero_iff.2 ((bd h' s ⟨hs.1, hs.2.le⟩).trans (by linarith)))
    (cont h) (fun s hs => (d h s hs.1).hasDerivWithinAt) (fun s hs => mem_closedBall_zero_iff.2 ((bd h s ⟨hs.1, hs.2.le⟩).trans (by linarith))) hd.le T (right_mem_Icc.2 hT)
  have h3 : min δ (ε / (2 * exp (K * (T - 0)))) * exp (K * (T - 0)) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hexp.le).trans (le_of_eq ?_)
    field_simp
  linarith

theorem continuous_edge : Continuous edge := by
  unfold edge
  exact Continuous.div (by fun_prop) (by fun_prop) fun c => by positivity

theorem edge_pos (c : Fin 3 → ℝ) : 0 < edge c := by unfold edge; positivity

/-- A universe does not end both round and crushed. -/
theorem not_both {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h1 : EndsRound c) (h2 : EndsCrushed q c φ) : False := by
  obtain ⟨f, -, -, -, -, -, h3, -⟩ := h2
  have h4 : ∀ᶠ t in atTop, aniso (c t) < 1 := h1.eventually (gt_mem_nhds one_pos)
  obtain ⟨t, h5, h6⟩ := (h4.and (h3.eventually_ge_atTop 1)).exists
  have h7 : (c t 1 - c t 0) ^ 2 ≤ aniso (c t) := by
    unfold aniso; nlinarith [sq_nonneg (c t 1 - c t 2), sq_nonneg (c t 2 - c t 0)]
  nlinarith

/-- **For every shape some field ends on the line.** For any three sides and any coupling `q > 0` there is a field along the first side whose flow stays in the window for ever. -/
theorem some_field_on_line {q : ℝ} (hq : 0 < q) (c₀ : Fin 3 → ℝ) : ∃ (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ), c 0 = c₀ ∧ 0 < φ 0 ∧ FieldFlow q c φ ∧
    (∀ t ≥ 0, exp (2 * c t 0) ≤ q * φ t ^ 2 ∧ q * φ t ^ 2 ≤ edge (c t)) ∧ EndsOnLine c := by
  choose c φ h0 h1 h using fun s : ℝ => flow_from hq.le c₀ s
  have hdist : ∀ s s', dist (c s' 0, φ s' 0) (c s 0, φ s 0) = dist s' s := fun s s' => by rw [h0, h0, h1, h1, Prod.dist_eq, dist_self]; exact max_eq_right dist_nonneg
  have hopen : ∀ V : Set ((Fin 3 → ℝ) × ℝ), IsOpen V → IsOpen {s | ∃ T ≥ 0, (c s T, φ s T) ∈ V} := fun V hV => isOpen_iff_mem_nhds.2 fun s ⟨T, hT, hs⟩ => by
    obtain ⟨δ, hδ, hn⟩ := near hq.le (h s) hT (hV.mem_nhds hs)
    filter_upwards [Metric.ball_mem_nhds s hδ] with s' hs'
    exact ⟨T, hT, hn (h s') (by rw [hdist]; exact hs')⟩
  have cs : Continuous fun y : (Fin 3 → ℝ) × ℝ => q * y.2 ^ 2 := by fun_prop
  have hA := hopen {y | q * y.2 ^ 2 < exp (2 * y.1 0)} (isOpen_lt cs (by fun_prop))
  have hB := hopen {y | edge y.1 < q * y.2 ^ 2} (isOpen_lt (continuous_edge.comp continuous_fst) cs)
  have he := edge_pos c₀
  set M := √(edge c₀ / q) + 1 with hM
  have hM1 : edge c₀ < q * M ^ 2 := by
    have a1 : √(edge c₀ / q) ^ 2 = edge c₀ / q := Real.sq_sqrt (by positivity)
    have a2 : q * (edge c₀ / q) = edge c₀ := by field_simp
    have a3 := Real.sqrt_nonneg (edge c₀ / q)
    have a4 : q * M ^ 2 = edge c₀ + q * (2 * √(edge c₀ / q) + 1) := by rw [hM, add_sq, a1, mul_add, mul_add, a2]; ring
    have a5 : 0 < q * (2 * √(edge c₀ / q) + 1) := by positivity
    linarith
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨s, hs, hsn⟩ : ∃ s ∈ Icc 0 M, s ∉ {s | ∃ T ≥ 0, (c s T, φ s T) ∈ {y : (Fin 3 → ℝ) × ℝ | q * y.2 ^ 2 < exp (2 * y.1 0)}} ∪ {s | ∃ T ≥ 0, (c s T, φ s T) ∈ {y : (Fin 3 → ℝ) × ℝ | edge y.1 < q * y.2 ^ 2}} := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, -, ⟨T, hT, a⟩, ⟨T', hT', b⟩⟩ := isPreconnected_Icc (a := (0 : ℝ)) (b := M) _ _ hA hB hcon
      ⟨0, left_mem_Icc.2 hM0, 0, le_rfl, by simp only [mem_setOf_eq, h1]; simpa using Real.exp_pos _⟩
      ⟨M, right_mem_Icc.2 hM0, 0, le_rfl, by simp only [mem_setOf_eq, h1, h0]; exact hM1⟩
    exact not_both ((h s).ends_round hq.le hT a) ((h s).ends_crushed hq.le hT' b)
  have hlo : ∀ t ≥ 0, exp (2 * c s t 0) ≤ q * φ s t ^ 2 := fun t ht => not_lt.1 fun hlt => hsn (Or.inl ⟨t, ht, hlt⟩)
  have hhi : ∀ t ≥ 0, q * φ s t ^ 2 ≤ edge (c s t) := fun t ht => not_lt.1 fun hlt => hsn (Or.inr ⟨t, ht, hlt⟩)
  refine ⟨c s, φ s, h0 s, ?_, h s, fun t ht => ⟨hlo t ht, hhi t ht⟩, (h s).ends_on_line hq.le hlo hhi⟩
  rw [h1]
  refine lt_of_le_of_ne hs.1 fun e => ?_
  have h2 := hlo 0 le_rfl
  rw [h1, ← e] at h2
  have h3 := Real.exp_pos (2 * c 0 0 0)
  have h4 : q * (0 : ℝ) ^ 2 = 0 := by ring
  linarith

/-- **From every shape all three endings happen.** -/
theorem every_shape {q : ℝ} (hq : 0 < q) (c₀ : Fin 3 → ℝ) :
    (∃ (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ), c 0 = c₀ ∧ 0 < φ 0 ∧ FieldFlow q c φ ∧ EndsRound c) ∧ (∃ (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ), c 0 = c₀ ∧ 0 < φ 0 ∧ FieldFlow q c φ ∧ EndsOnLine c) ∧
      ∃ (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ), c 0 = c₀ ∧ 0 < φ 0 ∧ FieldFlow q c φ ∧ EndsCrushed q c φ := by
  refine ⟨?_, ?_, ?_⟩
  · have hx := Real.exp_pos (2 * c₀ 0)
    obtain ⟨c, φ, h0, h1, h⟩ := flow_from hq.le c₀ √(exp (2 * c₀ 0) / (2 * q))
    refine ⟨c, φ, h0, by rw [h1]; positivity, h, h.ends_round hq.le le_rfl ?_⟩
    rw [h0, h1, Real.sq_sqrt (by positivity)]
    have e : q * (exp (2 * c₀ 0) / (2 * q)) = exp (2 * c₀ 0) / 2 := by field_simp
    rw [e]; linarith
  · obtain ⟨c, φ, h0, h1, h, -, h2⟩ := some_field_on_line hq c₀
    exact ⟨c, φ, h0, h1, h, h2⟩
  · have hx := edge_pos c₀
    obtain ⟨c, φ, h0, h1, h⟩ := flow_from hq.le c₀ √(2 * edge c₀ / q)
    refine ⟨c, φ, h0, by rw [h1]; positivity, h, h.ends_crushed hq.le le_rfl ?_⟩
    rw [h0, h1, Real.sq_sqrt (by positivity)]
    have e : q * (2 * edge c₀ / q) = 2 * edge c₀ := by field_simp
    rw [e]; linarith

end RH.MatterFlow

end

#print axioms RH.MatterFlow.near
#print axioms RH.MatterFlow.some_field_on_line
#print axioms RH.MatterFlow.every_shape
