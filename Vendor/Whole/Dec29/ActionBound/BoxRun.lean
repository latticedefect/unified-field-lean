import Vendor.Whole.Dec25.WeakCoupling.FiniteSize
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One box followed in the coupling: a bound on its slope carries it, and a coupling with no small box breaks every bound

Tom, 2026-12-29: "Bound the difference. State the action-difference bound and prove it gives the step at a fixed fall".

`Z β t a b c` is a partition function on a box with four periods at the coupling `β`, with the properties `RH.OneBox.Box` (reflection positivity and the exchange of the axes). Nothing else of the theory is used, so this holds for any compact group.

* `cost Z a = 2 log Z(a; (2a)³) − log Z((2a)⁴) = −log (1 − defect)`: what is lost when the box `a` is doubled. `double`: a cost of at most `1/900` at `a` is at most `1/1650` at `2a`.
* `Edge Z a`: the cost is between these two numbers. `D β a` is the derivative of the cost in `β`, its slope.
* **`edge_step`**: if the slope is at most `K` while the box is on the edge, then a fall of the coupling by less than `(1/900 − 1/1650)/K` is paid.
* **`box_run`**: so a small box at `β₁`, and one bound `K` for the slope of the edge boxes on `[β₁, B]`, give a small box at every coupling of `[β₁, B]`.
* **`no_box_breaks`**: the same turned round. If `β⋆` has no small box, then below it edge boxes have slopes above every `K`. That is what a theory with a massless phase does (compact light, where the phase is known and not in Lean here).
* **`slope_of_small`**: and back. If every coupling of `[β₁, B]` has a small box, the slopes of the edge boxes there have a bound, because the edge boxes have bounded length (`cost_uniform`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ActionBound

open Filter Topology Real Set RH.OneBox RH.WeakCoupling

/-! ## The cost of one doubling -/

section one

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} {a : ℕ}

/-- **The cost** of doubling the box `a`, in units of `log Z`. -/
def cost (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (a : ℕ) : ℝ := 2 * log (Z a (2 * a) (2 * a) (2 * a)) - log (Z (2 * a) (2 * a) (2 * a) (2 * a))

theorem exp_cost (h : Box Z) (a : ℕ) : exp (-cost Z a) = Z (2 * a) (2 * a) (2 * a) (2 * a) / Z a (2 * a) (2 * a) (2 * a) ^ 2 := by
  have hU := h.pos a (2 * a) (2 * a) (2 * a)
  have hV := h.pos (2 * a) (2 * a) (2 * a) (2 * a)
  unfold cost
  rw [neg_sub, exp_sub, exp_log hV, two_mul (log _), exp_add, exp_log hU, sq]

/-- The defect is at most the cost. -/
theorem defect_le_cost (h : Box Z) (a : ℕ) : 1 - Z (2 * a) (2 * a) (2 * a) (2 * a) / Z a (2 * a) (2 * a) (2 * a) ^ 2 ≤ cost Z a := by
  rw [← exp_cost h]
  linarith [add_one_le_exp (-cost Z a)]

/-- The cost is little more than the defect. -/
theorem cost_le (h : Box Z) {u : ℝ} (hu : u < 1) (hd : 1 - Z (2 * a) (2 * a) (2 * a) (2 * a) / Z a (2 * a) (2 * a) (2 * a) ^ 2 ≤ u) : cost Z a ≤ (1 - u)⁻¹ - 1 := by
  rw [← exp_cost h] at hd
  have h1 : log (1 - u) ≤ -cost Z a := by
    rw [← log_exp (-cost Z a)]
    exact log_le_log (by linarith) (by linarith)
  linarith [one_sub_inv_le_log_of_pos (show 0 < 1 - u by linarith)]

/-- **Doubling**: a cost of at most `1/900` becomes one of at most `1/1650`. -/
theorem double (h : Box Z) (ha : 2 ≤ a) (hc : cost Z a ≤ 1 / 900) : cost Z (2 * a) ≤ 1 / 1650 := by
  have h1 := (defect_le_cost h a).trans hc
  have h2 := (h.scale ha (v := 1 / 900) (by norm_num) (by norm_num) (by linarith)).2.2.2
  refine (cost_le h (u := 1 / 10000) (by norm_num) (by linarith)).trans (by norm_num)

theorem small_of_cost (h : Box Z) (ha : 2 ≤ a) (hc : cost Z a ≤ 1 / 900) : Small Z := ⟨a, ha, ((defect_le_cost h a).trans hc).trans_lt (by norm_num)⟩

/-- A small box has a scale of small cost. -/
theorem cost_of_small (h : Box Z) (hs : Small Z) : ∃ a, 2 ≤ a ∧ cost Z a ≤ 1 / 900 := by
  obtain ⟨a, ha, h1⟩ := hs
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt h1 (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  have h2 : Tendsto (fun k : ℕ => (80 * u) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num))).exists
  refine ⟨2 ^ k * a, ha.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_⟩
  have h3 := h.scales ha hu0.le hu2.le (by linarith [(le_max_left _ (0 : ℝ)).trans hu1.le]) k
  exact (cost_le h (u := 1 / 1600) (by norm_num) (by linarith)).trans (by norm_num)

/-- **The box is on the edge**: its cost is between the value after a doubling and the value that is asked. -/
def Edge (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (a : ℕ) : Prop := 1 / 1650 ≤ cost Z a ∧ cost Z a ≤ 1 / 900

end one

/-! ## Following one box in the coupling -/

/-- **A bound on the slope, asked only between `u` and `v`, keeps `f` below `v`.** -/
theorem edge_step {f f' : ℝ → ℝ} {β' β K u v : ℝ} (h : β' ≤ β) (hd : ∀ s ∈ Icc β' β, HasDerivAt f (f' s) s) (h0 : f β' ≤ u) (huv : u < v) (hK : K * (β - β') < v - u)
    (hb : ∀ s ∈ Icc β' β, u ≤ f s → f s ≤ v → f' s ≤ K) : f β ≤ v := by
  rcases h.eq_or_lt with rfl | hlt
  · linarith
  have hl : 0 < β - β' := sub_pos.2 hlt
  set m := (v - u) / (β - β') with hm
  have hm0 : 0 < m := div_pos (by linarith) hl
  have hKm : K < m := (lt_div_iff₀ hl).2 hK
  have hml : m * (β - β') = v - u := div_mul_cancel₀ _ hl.ne'
  have key := image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := f') (a := β') (b := β) (B := fun s => u + m * (s - β')) (B' := fun _ => m)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simpa using h0)
    (fun s => by simpa using (((hasDerivAt_id s).sub_const β').const_mul m).const_add u)
    (fun s hs he => by
      have he : f s = u + m * (s - β') := he
      have h1 : 0 ≤ m * (s - β') := mul_nonneg hm0.le (sub_nonneg.2 hs.1)
      have h2 : m * (s - β') ≤ m * (β - β') := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hm0.le
      exact (hb s ⟨hs.1, hs.2.le⟩ (by linarith) (by linarith)).trans_lt hKm)
    (right_mem_Icc.2 h)
  have key : f β ≤ u + m * (β - β') := key
  linarith

section family

variable {Z : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ} {D : ℝ → ℕ → ℝ}

/-- **One bound for the slopes of the edge boxes carries a small box along the coupling.** -/
theorem box_run (hB : ∀ β, 0 ≤ β → Box (Z β)) (hd : ∀ a s, HasDerivAt (fun s => cost (Z s) a) (D s a) s) {K β₁ B : ℝ} (h1 : 0 ≤ β₁) (hs : Small (Z β₁))
    (hb : ∀ s ∈ Icc β₁ B, ∀ a, 2 ≤ a → Edge (Z s) (2 * a) → D s (2 * a) ≤ K) : ∀ β ∈ Icc β₁ B, Small (Z β) := by
  set K' := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  set δ := 1 / (2000 * K')
  have hδ : 0 < δ := by positivity
  have hKδ : K' * δ = 1 / 2000 := by simp only [δ]; field_simp
  have key : ∀ n : ℕ, ∀ β ∈ Icc β₁ B, β ≤ β₁ + n * δ → ∃ a, 2 ≤ a ∧ cost (Z β) a ≤ 1 / 900 := by
    intro n
    induction n with
    | zero =>
      intro β hβ h
      obtain rfl : β = β₁ := le_antisymm (by simpa using h) hβ.1
      exact cost_of_small (hB _ h1) hs
    | succ n ih =>
      intro β hβ h
      push_cast at h
      have m1 : β₁ ≤ max β₁ (β - δ) := le_max_left _ _
      have m2 : max β₁ (β - δ) ≤ β := max_le hβ.1 (by linarith)
      obtain ⟨a, ha, hc⟩ := ih (max β₁ (β - δ)) ⟨m1, m2.trans hβ.2⟩ (max_le (by have : 0 ≤ (n : ℝ) * δ := by positivity
                                                                                linarith) (by linarith))
      refine ⟨2 * a, by omega, edge_step (f := fun s => cost (Z s) (2 * a)) (f' := fun s => D s (2 * a)) (K := K') (u := 1 / 1650) m2 (fun s _ => hd (2 * a) s) (double (hB _ (h1.trans m1)) ha hc) (by norm_num) ?_ fun s hs h2 h3 =>
        (hb s ⟨m1.trans hs.1, hs.2.trans hβ.2⟩ a ha ⟨h2, h3⟩).trans (le_max_left _ _)⟩
      calc K' * (β - max β₁ (β - δ)) ≤ K' * δ := mul_le_mul_of_nonneg_left (by linarith [le_max_right β₁ (β - δ)]) hK'.le
        _ = 1 / 2000 := hKδ
        _ < _ := by norm_num
  intro β hβ
  obtain ⟨n, hn⟩ := exists_nat_ge ((β - β₁) / δ)
  rw [div_le_iff₀ hδ] at hn
  obtain ⟨a, ha, hc⟩ := key n β hβ (by linarith)
  exact small_of_cost (hB _ (h1.trans hβ.1)) ha hc

/-- **A coupling with no small box breaks every bound**: below it there are edge boxes with slopes above any `K`. -/
theorem no_box_breaks (hB : ∀ β, 0 ≤ β → Box (Z β)) (hd : ∀ a s, HasDerivAt (fun s => cost (Z s) a) (D s a) s) {β₁ βs : ℝ} (h1 : 0 ≤ β₁) (h2 : β₁ ≤ βs) (hs : Small (Z β₁)) (hn : ¬ Small (Z βs)) (K : ℝ) :
    ∃ s ∈ Icc β₁ βs, ∃ a, 2 ≤ a ∧ Edge (Z s) (2 * a) ∧ K < D s (2 * a) := by
  by_contra hcon
  push Not at hcon
  exact hn (box_run hB hd h1 hs (fun s hs a ha he => hcon s hs a ha he) βs ⟨h2, le_rfl⟩)

/-- **Where every coupling has a small box the long boxes have no cost, uniformly.** -/
theorem cost_uniform (hB : ∀ β, 0 ≤ β → Box (Z β)) (hE : ∀ β, 0 ≤ β → Extensive (Z β)) (hd : ∀ a s, HasDerivAt (fun s => cost (Z s) a) (D s a) s) {β₁ B : ℝ} (h1 : 0 ≤ β₁)
    (hs : ∀ β ∈ Icc β₁ B, Small (Z β)) : ∃ A : ℕ, ∀ β ∈ Icc β₁ B, ∀ a, A ≤ a → cost (Z β) a < 1 / 1650 := by
  have key : ∃ A : ℕ, ∀ β ∈ Icc β₁ B, 0 ≤ β → ∀ a, A ≤ a → cost (Z β) a < 1 / 1650 := by
    refine isCompact_Icc.induction_on (p := fun S => ∃ A : ℕ, ∀ β ∈ S, 0 ≤ β → ∀ a, A ≤ a → cost (Z β) a < 1 / 1650) ⟨0, fun β h => absurd h (notMem_empty β)⟩ ?_ ?_ ?_
    · rintro S T hST ⟨A, hA⟩
      exact ⟨A, fun β hβ => hA β (hST hβ)⟩
    · rintro S T ⟨A, hA⟩ ⟨A', hA'⟩
      exact ⟨max A A', fun β hβ h0 a ha => hβ.elim (fun h => hA β h h0 a ((le_max_left _ _).trans ha)) fun h => hA' β h h0 a ((le_max_right _ _).trans ha)⟩
    · intro β₀ hβ₀
      have h0 := h1.trans hβ₀.1
      obtain ⟨L, hL, hc⟩ := cost_of_small (hB β₀ h0) (hs β₀ hβ₀)
      have hc' : cost (Z β₀) L < 1 / 100 := hc.trans_lt (by norm_num)
      set c := -log (80 * (1 / 100)) / (2 * L)
      have hc0 : 0 < c := div_pos (neg_pos.2 (log_neg (by norm_num) (by norm_num))) (by positivity)
      have ht : Tendsto (fun a : ℕ => 16 * exp (-(c * a))) atTop (𝓝 (16 * 0)) :=
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)).const_mul 16
      obtain ⟨A, hA⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (16 * 0 : ℝ) < 1 / 2000 by norm_num)))
      refine ⟨{β | cost (Z β) L < 1 / 100}, mem_nhdsWithin_of_mem_nhds ((hd L β₀).continuousAt.eventually (gt_mem_nhds hc')), max A (2 * L), fun β hβ hβ0 a ha => ?_⟩
      have hb := hB β hβ0
      have e1 : excess (Z β) a ≤ exp (-(c * a)) := excess_exp hb hL (u := 1 / 100) (by norm_num) (by norm_num) (by linarith [defect_le_cost hb L, show cost (Z β) L < 1 / 100 from hβ]) ((le_max_right _ _).trans ha)
      have e2 := defect_le_excess hb (hE β hβ0) (show 2 ≤ a by omega)
      have e3 := hA a ((le_max_left _ _).trans ha)
      exact (cost_le hb (u := 1 / 2000) (by norm_num) (by linarith)).trans_lt (by norm_num)
  obtain ⟨A, hA⟩ := key
  exact ⟨A, fun β hβ => hA β hβ (h1.trans hβ.1)⟩

/-- **And back: small boxes on `[β₁, B]` bound the slopes of the edge boxes there**, for a theory whose slopes are bounded at each length. -/
theorem slope_of_small (hB : ∀ β, 0 ≤ β → Box (Z β)) (hE : ∀ β, 0 ≤ β → Extensive (Z β)) (hd : ∀ a s, HasDerivAt (fun s => cost (Z s) a) (D s a) s) {C : ℕ → ℝ} (hC : Monotone C) (hD : ∀ a s, D s a ≤ C a)
    {β₁ B : ℝ} (h1 : 0 ≤ β₁) (hs : ∀ β ∈ Icc β₁ B, Small (Z β)) : ∃ K : ℝ, ∀ s ∈ Icc β₁ B, ∀ a, 2 ≤ a → Edge (Z s) (2 * a) → D s (2 * a) ≤ K := by
  obtain ⟨A, hA⟩ := cost_uniform hB hE hd h1 hs
  refine ⟨C A, fun s hs a _ he => (hD _ s).trans (hC ?_)⟩
  by_contra hlt
  exact absurd (hA s hs (2 * a) (not_le.1 hlt).le) (not_lt.2 he.1)

end family

end RH.ActionBound

end

#print axioms RH.ActionBound.edge_step
#print axioms RH.ActionBound.box_run
#print axioms RH.ActionBound.no_box_breaks
#print axioms RH.ActionBound.slope_of_small
