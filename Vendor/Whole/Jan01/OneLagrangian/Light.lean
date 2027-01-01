import Vendor.Whole.Dec30.ThesisDirac.WayPhases

/-!
# Light on the 24 ways: what the triangles say to a way
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Matrix Filter Topology RH.ThesisDirac
attribute [-instance] Classical.decEq Classical.propDecidable

/-- A step, four whole numbers. -/
abbrev Way := Fin 4 → ℤ

variable {S : Type*} [AddCommGroup S] (d : Way →+ S)

/-! ## Light: the angles on the ways -/

/-- The angle of a way taken back is the angle taken away. -/
def Back (θ : S → Way → ℝ) : Prop := ∀ x v, θ (x + d v) (-v) = -θ x v

/-- **Round a triangle**: out over `u`, on to the end of `w`, and back. -/
def round (θ : S → Way → ℝ) (x : S) (u w : Way) : ℝ := θ x u + θ (x + d u) (w - u) - θ x w

/-- **What the triangles say to the way `v`**: the sum of the angles round the eight triangles that it is a side of. -/
def feel (θ : S → Way → ℝ) (x : S) (v : Way) : ℝ := ∑ w ∈ ways.filter (fun w => w - v ∈ ways), round d θ x v w

/-- The cost of the angles: the squares round all triangles. -/
def lightCost [Fintype S] (θ : S → Way → ℝ) : ℝ := 1 / 2 * ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 ^ 2

theorem eight : ∀ v ∈ ways, (ways.filter (fun w => w - v ∈ ways)).card = 8 := by decide +kernel

theorem corners_split {M : Type*} [AddCommMonoid M] (f : Way → Way → M) : ∑ p ∈ corners, f p.1 p.2 = ∑ v ∈ ways, ∑ w ∈ ways.filter (fun w => w - v ∈ ways), f v w := by
  rw [corners, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm

theorem round_swap {θ : S → Way → ℝ} (h : Back d θ) (x : S) (u w : Way) : round d θ x w u = -round d θ x u w := by
  have e := h (x + d u) (w - u)
  rw [neg_sub, add_assoc, ← map_add, add_sub_cancel] at e
  rw [round, round, e]; ring

theorem round_shift {θ : S → Way → ℝ} (h : Back d θ) (x : S) (u w : Way) : round d θ (x + d u) (w - u) (-u) = round d θ x u w := by
  have e1 := h x u; have e2 := h x w
  have s : x + d u + d (w - u) = x + d w := by rw [add_assoc, ← map_add, add_sub_cancel]
  rw [round, round, s, show -u - (w - u) = -w by abel, e1, e2]; ring

/-- **Round a site the triangles cancel**: what they say to the 24 ways of a site adds up to nothing, whatever the angles are. -/
theorem feel_closed {θ : S → Way → ℝ} (h : Back d θ) (x : S) : ∑ v ∈ ways, feel d θ x v = 0 := by
  have e : ∑ v ∈ ways, feel d θ x v = ∑ v ∈ ways, ∑ w ∈ ways, if w - v ∈ ways then round d θ x v w else 0 :=
    Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
  have f : ∑ v ∈ ways, ∑ w ∈ ways, (if w - v ∈ ways then round d θ x v w else 0) = -∑ v ∈ ways, ∑ w ∈ ways, if w - v ∈ ways then round d θ x v w else 0 := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have n : v - w ∈ ways ↔ w - v ∈ ways := ⟨fun q => by have := ways_neg _ q; rwa [neg_sub] at this, fun q => by have := ways_neg _ q; rwa [neg_sub] at this⟩
    by_cases q : w - v ∈ ways
    · rw [if_pos q, if_pos (n.2 q), round_swap d h]
    · rw [if_neg q, if_neg fun c => q (n.1 c), neg_zero]
  rw [e]; linarith

/-- Taken back, a way hears the negative. -/
theorem feel_back {θ : S → Way → ℝ} (h : Back d θ) (x : S) (v : Way) : feel d θ (x + d v) (-v) = -feel d θ x v := by
  rw [feel, feel, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun w => w + v) (fun w => w - v) ?_ ?_ (fun w _ => by simp) (fun w _ => by simp) ?_
  · intro w hw; rw [Finset.mem_filter] at hw ⊢
    rw [sub_neg_eq_add] at hw; rw [add_sub_cancel_right]; exact ⟨hw.2, hw.1⟩
  · intro w hw; rw [Finset.mem_filter] at hw ⊢
    rw [sub_neg_eq_add, sub_add_cancel]; exact ⟨hw.2, hw.1⟩
  · intro w _
    have a := round_shift d h x v (w + v)
    rw [add_sub_cancel_right] at a
    rw [← a, round_swap d h]

variable {d} in
theorem round_add (θ δ : S → Way → ℝ) (s : ℝ) (x : S) (u w : Way) : round d (fun x v => θ x v + s * δ x v) x u w = round d θ x u w + s * round d δ x u w := by
  simp only [round]; ring

section Closed
variable [Fintype S]

/-- **How the cost answers a change of the angles.** -/
theorem light_varied {θ δ : S → Way → ℝ} (hθ : Back d θ) (hδ : Back d δ) : HasDerivAt (fun s : ℝ => lightCost d fun x v => θ x v + s * δ x v) (3 * ∑ x, ∑ v ∈ ways, δ x v * feel d θ x v) 0 := by
  have D : HasDerivAt (fun s : ℝ => lightCost d fun x v => θ x v + s * δ x v) (∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * round d δ x p.1 p.2) 0 := by
    have h := (HasDerivAt.fun_sum (u := Finset.univ) fun (x : S) _ => HasDerivAt.fun_sum (u := corners) fun p _ =>
      (((hasDerivAt_id' (0 : ℝ)).mul_const (round d δ x p.1 p.2)).const_add (round d θ x p.1 p.2)).fun_pow 2).const_mul (1 / 2 : ℝ)
    have e : (fun s : ℝ => lightCost d fun x v => θ x v + s * δ x v) = fun s => 1 / 2 * ∑ x, ∑ p ∈ corners, (round d θ x p.1 p.2 + s * round d δ x p.1 p.2) ^ 2 := by
      funext s; simp only [lightCost, round_add]
    rw [e]
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    norm_num; ring
  refine D.congr_deriv ?_
  -- each side of the triangle in turn
  let T := ∑ x, ∑ v ∈ ways, δ x v * feel d θ x v
  have t1 : ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * δ x p.1 = T := Finset.sum_congr rfl fun x _ => by
    rw [corners_split fun u w => round d θ x u w * δ x u]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [feel, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  have sym : ∀ f : Way → Way → ℝ, ∑ p ∈ corners, f p.1 p.2 = ∑ p ∈ corners, f p.2 p.1 := fun f => by
    refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    all_goals
      intro p hp; rw [corners, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
      have := ways_neg _ hp.2; rwa [neg_sub] at this
  have t3 : ∑ x, ∑ p ∈ corners, -(round d θ x p.1 p.2 * δ x p.2) = T := by
    rw [← t1]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [sym fun u w => -(round d θ x u w * δ x w)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [round_swap d hθ]; ring
  have t2 : ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * δ (x + d p.1) (p.2 - p.1) = T := by
    rw [← t1, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    have m : ∀ p : Way × Way, ∑ x, round d θ x p.1 p.2 * δ (x + d p.1) (p.2 - p.1) = ∑ x, round d θ x (p.2 - p.1) (-p.1) * δ x (p.2 - p.1) := fun p => by
      rw [← Equiv.sum_comp (Equiv.addRight (d p.1)) fun x => round d θ x (p.2 - p.1) (-p.1) * δ x (p.2 - p.1)]
      exact Finset.sum_congr rfl fun x _ => by rw [Equiv.coe_addRight, round_shift d hθ]
    rw [Finset.sum_congr rfl fun p _ => m p]
    refine Finset.sum_nbij' (fun p => (p.2 - p.1, -p.1)) (fun p => (-p.2, p.1 - p.2)) ?_ ?_ (fun p _ => by ext1 <;> simp) (fun p _ => by ext1 <;> simp) (fun _ _ => rfl)
    · intro p hp; rw [corners, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨hp.2, ways_neg _ hp.1.1⟩, ?_⟩
      have := ways_neg _ hp.1.2; rwa [show -p.1 - (p.2 - p.1) = -p.2 by abel]
    · intro p hp; rw [corners, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨ways_neg _ hp.1.2, ?_⟩, ?_⟩
      · have := ways_neg _ hp.2; rwa [neg_sub] at this
      · rw [show p.1 - p.2 - -p.2 = p.1 by abel]; exact hp.1.1
  have s : ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * round d δ x p.1 p.2 = T + T + T := by
    have q : T + T + T = ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * δ x p.1 + ∑ x, ∑ p ∈ corners, round d θ x p.1 p.2 * δ (x + d p.1) (p.2 - p.1) + ∑ x, ∑ p ∈ corners, -(round d θ x p.1 p.2 * δ x p.2) := by rw [t1, t2, t3]
    rw [q, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [round]; ring
  rw [s]; ring

end Closed

end RH.OneLagrangian

#print axioms RH.OneLagrangian.feel_closed
#print axioms RH.OneLagrangian.light_varied
