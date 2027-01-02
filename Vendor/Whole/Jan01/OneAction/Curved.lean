import Vendor.Whole.Jan01.OneLagrangian.Action
import Vendor.Whole.Dec30.ThesisDirac.WaysEinstein

/-!
# The curvature and light on one lattice: how each answers a change of the lengths

First file of the folder. `OneLagrangian` has the electron and light on the 24 ways, with all ways of one length. `ThesisDirac.FreeWays` has the curvature of the ways, with nothing on them. Here are both, on any lattice closed on itself with these ways, and the cost of light is taken in lengths that change.

* `bend`: the curvature `wayCurv` of a way, on any lattice with these ways. `bend_back`, **`bend_kept`**: Bianchi's identity. **`bend_pair`**: it is symmetric, so it is the slope of `curving`, half the sum of every change of a length times its curvature (**`curving_varied`**).
* `hold`: what a triangle costs when the squares of the lengths change by `ψ`, to first order: less for longer sides, more for more volume. `lightIn`: the cost of light with it; `lightIn_flat`: with no change it is `lightCost`.
* **`light_lengths`**: how the cost of light answers a change of the lengths: `pressed`, from the squares round the eight triangles of the way and round all triangles of the site.
* **`light_angles`**, `feelIn`, **`feelIn_closed`**: how it answers a change of the angles; round a site the triangles cancel, in any lengths.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneAction

open Matrix Filter Topology RH.ThesisDirac
open RH.OneLagrangian hiding round
attribute [-instance] Classical.decEq Classical.propDecidable

local notation "rnd" => RH.OneLagrangian.round

variable {S : Type*} [AddCommGroup S] (d : Way →+ S)

/-- A number on the ways that is the same for a way and its reverse, as the change of the square of its length is. -/
def Same (ψ : S → Way → ℝ) : Prop := ∀ x v, ψ (x + d v) (-v) = ψ x v

/-- A slope of `c + sA + s²B` at 0. -/
theorem slope_two (c A B : ℝ) : HasDerivAt (fun s : ℝ => c + s * A + s ^ 2 * B) A 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const A).const_add c).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const B)
  refine h.congr_deriv ?_; norm_num

/-! ## The curvature of the ways -/

/-- **The curvature of a way**, the tree's `wayCurv`, on any lattice with these ways. -/
def bend (ψ : S → Way → ℝ) (x : S) (v : Way) : ℝ := wayCurv (fun y w => ψ (x + d y) w) 0 v

theorem bend_eq (ψ : S → Way → ℝ) (x : S) (v : Way) : bend d ψ x v = (∑ w ∈ ways, (spoke v w : ℝ) * ψ x w + ∑ p ∈ corners, (rim v p : ℝ) * ψ (x + d p.1) (p.2 - p.1)) / 4 := by
  simp only [bend, wayCurv, map_zero, add_zero, zero_add]

theorem wayCurv_at (ψ : Way → Way → ℝ) (x v : Way) : wayCurv ψ x v = wayCurv (fun y w => ψ (x + y) w) 0 v := by simp only [wayCurv, add_zero, zero_add]

/-- On the lattice itself it is `wayCurv`. -/
theorem bend_is_wayCurv (ψ : Way → Way → ℝ) (x v : Way) : bend (AddMonoidHom.id Way) ψ x v = wayCurv ψ x v := (wayCurv_at ψ x v).symm

theorem same_seen {ψ : S → Way → ℝ} (h : Same d ψ) (x : S) (y w : Way) : ψ (x + d (y + w)) (-w) = ψ (x + d y) w := by
  have := h (x + d y) w; rwa [add_assoc, ← map_add] at this

theorem bend_back {ψ : S → Way → ℝ} (h : Same d ψ) (x : S) {v : Way} (hv : v ∈ ways) : bend d ψ (x + d v) (-v) = bend d ψ x v := by
  have k := wayCurv_back (ψ := fun y w => ψ (x + d y) w) (fun y w => same_seen d h x y w) 0 hv
  rw [zero_add, wayCurv_at _ v] at k
  simpa only [bend, map_add, ← add_assoc] using k

/-- **Bianchi's identity**: round a site the curvatures of the 24 ways, each along its way, add up to nothing. -/
theorem bend_kept {ψ : S → Way → ℝ} (h : Same d ψ) (x : S) (μ : Fin 4) : ∑ v ∈ ways, (v μ : ℝ) * bend d ψ x v = 0 :=
  wayCurv_kept (ψ := fun y w => ψ (x + d y) w) (fun y w => same_seen d h x y w) 0 μ

theorem bend_add (ψ φ : S → Way → ℝ) (s : ℝ) (x : S) (v : Way) : bend d (fun x v => ψ x v + s * φ x v) x v = bend d ψ x v + s * bend d φ x v := by
  simp only [bend_eq, mul_add, Finset.sum_add_distrib]
  rw [show ∑ w ∈ ways, (spoke v w : ℝ) * (s * φ x w) = s * ∑ w ∈ ways, (spoke v w : ℝ) * φ x w by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
    show ∑ p ∈ corners, (rim v p : ℝ) * (s * φ (x + d p.1) (p.2 - p.1)) = s * ∑ p ∈ corners, (rim v p : ℝ) * φ (x + d p.1) (p.2 - p.1) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  ring

section Closed
variable [Fintype S]

/-- **The curvature is symmetric**: a change `φ` of the lengths times the curvature of `ψ` is `ψ` times the curvature of `φ`, over the whole lattice. -/
theorem bend_pair (φ ψ : S → Way → ℝ) : ∑ x, ∑ v ∈ ways, φ x v * bend d ψ x v = ∑ x, ∑ v ∈ ways, ψ x v * bend d φ x v := by
  let A : (S → Way → ℝ) → (S → Way → ℝ) → ℝ := fun φ ψ => ∑ x, ∑ v ∈ ways, ∑ w ∈ ways, φ x v * ((spoke v w : ℝ) * ψ x w)
  let T : (S → Way → ℝ) → (S → Way → ℝ) → Way × (Way × Way) → ℝ := fun φ ψ q => (rim q.1 q.2 : ℝ) * ∑ x, φ x q.1 * ψ (x + d q.2.1) (q.2.2 - q.2.1)
  let B : (S → Way → ℝ) → (S → Way → ℝ) → ℝ := fun φ ψ => ∑ q ∈ (ways ×ˢ corners).filter (fun q => rim q.1 q.2 ≠ 0), T φ ψ q
  have split : ∀ φ ψ, ∑ x, ∑ v ∈ ways, φ x v * bend d ψ x v = (A φ ψ + B φ ψ) / 4 := fun φ ψ => by
    have b : B φ ψ = ∑ x, ∑ v ∈ ways, ∑ p ∈ corners, φ x v * ((rim v p : ℝ) * ψ (x + d p.1) (p.2 - p.1)) := by
      have f : B φ ψ = ∑ q ∈ ways ×ˢ corners, T φ ψ q := Finset.sum_filter_of_ne fun q _ h0 hz => h0 (by simp only [T, hz, Int.cast_zero, zero_mul])
      rw [f, Finset.sum_product, Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [T, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [b, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [bend_eq, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have a : A φ ψ = A ψ φ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => ?_
    rw [rule_symm.1 v hv w hw]; ring
  have b : B φ ψ = B ψ φ := by
    have mem : ∀ q ∈ (ways ×ˢ corners).filter (fun q => rim q.1 q.2 ≠ 0), (q.2.2 - q.2.1, (-q.2.1, q.1 - q.2.1)) ∈ (ways ×ˢ corners).filter (fun q => rim q.1 q.2 ≠ 0) := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
      obtain ⟨h5, h6⟩ := rule_symm.2 q.1 h3 q.2 h4 h2
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(Finset.mem_filter.1 h4).2, h5⟩, by rw [h6]; exact h2⟩
    have inv : ∀ q : Way × (Way × Way), ((q.1 - q.2.1) - (-q.2.1), (-(-q.2.1), (q.2.2 - q.2.1) - (-q.2.1))) = q := fun q => by ext <;> simp
    refine Finset.sum_nbij' (fun q => (q.2.2 - q.2.1, (-q.2.1, q.1 - q.2.1))) (fun q => (q.2.2 - q.2.1, (-q.2.1, q.1 - q.2.1))) mem mem (fun q _ => inv q) (fun q _ => inv q) fun q hq => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    simp only [T]
    rw [(rule_symm.2 q.1 h3 q.2 h4 h2).2, ← Equiv.sum_comp (Equiv.addRight (d q.2.1)) fun x => ψ x (q.2.2 - q.2.1) * φ (x + d (-q.2.1)) (q.1 - q.2.1 - -q.2.1)]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, map_neg, add_neg_cancel_right, sub_neg_eq_add, sub_add_cancel]; ring
  rw [split, split, a, b]

/-- **The action of the curvature**: half the sum of every change of a length times its curvature. -/
def curving (ψ : S → Way → ℝ) : ℝ := 1 / 2 * ∑ x, ∑ v ∈ ways, ψ x v * bend d ψ x v

/-- **Its slope is the curvature.** -/
theorem curving_varied (ψ φ : S → Way → ℝ) : HasDerivAt (fun s : ℝ => curving d fun x v => ψ x v + s * φ x v) (∑ x, ∑ v ∈ ways, φ x v * bend d ψ x v) 0 := by
  have e : (fun s : ℝ => curving d fun x v => ψ x v + s * φ x v) = fun s => curving d ψ + s * (∑ x, ∑ v ∈ ways, φ x v * bend d ψ x v) + s ^ 2 * curving d φ := by
    funext s
    have p := bend_pair d φ ψ
    have q : ∑ x, ∑ v ∈ ways, (ψ x v + s * φ x v) * bend d (fun x v => ψ x v + s * φ x v) x v =
        ∑ x, ∑ v ∈ ways, ψ x v * bend d ψ x v + s * (∑ x, ∑ v ∈ ways, φ x v * bend d ψ x v + ∑ x, ∑ v ∈ ways, ψ x v * bend d φ x v) + s ^ 2 * ∑ x, ∑ v ∈ ways, φ x v * bend d φ x v := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by rw [bend_add]; ring
    rw [curving, q, ← p, curving, curving]; ring
  rw [e]; exact slope_two _ _ _

/-! ## The three corners of a triangle -/

/-- A sum over all triangles may start from the next corner. -/
theorem turn (G : S → Way → Way → ℝ) : ∑ x, ∑ p ∈ corners, G (x + d p.1) (p.2 - p.1) (-p.1) = ∑ x, ∑ p ∈ corners, G x p.1 p.2 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  have m : ∀ p : Way × Way, ∑ x, G (x + d p.1) (p.2 - p.1) (-p.1) = ∑ x, G x (p.2 - p.1) (-p.1) := fun p => Equiv.sum_comp (Equiv.addRight (d p.1)) fun x => G x (p.2 - p.1) (-p.1)
  rw [Finset.sum_congr rfl fun p _ => m p]
  refine Finset.sum_nbij' (fun p => (p.2 - p.1, -p.1)) (fun p => (-p.2, p.1 - p.2)) ?_ ?_ (fun p _ => by ext1 <;> simp) (fun p _ => by ext1 <;> simp) (fun _ _ => rfl)
  · intro p hp; rw [corners, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.2, ways_neg _ hp.1.1⟩, ?_⟩
    have := ways_neg _ hp.1.2; rwa [show -p.1 - (p.2 - p.1) = -p.2 by abel]
  · intro p hp; rw [corners, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨ways_neg _ hp.1.2, ?_⟩, ?_⟩
    · have := ways_neg _ hp.2; rwa [neg_sub] at this
    · rw [show p.1 - p.2 - -p.2 = p.1 by abel]; exact hp.1.1

omit [AddCommGroup S] in
/-- And it may go round the other way. -/
theorem flip (G : S → Way → Way → ℝ) : ∑ x, ∑ p ∈ corners, G x p.2 p.1 = ∑ x, ∑ p ∈ corners, G x p.1 p.2 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    intro p hp; rw [corners, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    have := ways_neg _ hp.2; rwa [neg_sub] at this

end Closed

/-! ## Light in lengths that change -/

/-- The mean change of the metric at a site, `tr h`. -/
def mean (ψ : S → Way → ℝ) (x : S) : ℝ := (∑ v ∈ ways, ψ x v) / 12

/-- **What a triangle costs when the squares of the lengths change by `ψ`**, to first order: a longer side makes the field in it weaker, a larger volume makes it count more. -/
def hold (ψ : S → Way → ℝ) (x : S) (u w : Way) : ℝ := 1 - (ψ x u + ψ (x + d u) (w - u) + ψ x w) + 1 / 2 * (mean ψ x + mean ψ (x + d u) + mean ψ (x + d w))

theorem hold_swap {ψ : S → Way → ℝ} (h : Same d ψ) (x : S) (u w : Way) : hold d ψ x w u = hold d ψ x u w := by
  have e := h (x + d u) (w - u)
  rw [neg_sub, add_assoc, ← map_add, add_sub_cancel] at e
  rw [hold, hold, e]; ring

theorem hold_shift {ψ : S → Way → ℝ} (h : Same d ψ) (x : S) (u w : Way) : hold d ψ (x + d u) (w - u) (-u) = hold d ψ x u w := by
  have s : x + d u + d (w - u) = x + d w := by rw [add_assoc, ← map_add, add_sub_cancel]
  rw [hold, hold, s, show -u - (w - u) = -w by abel, h x u, h x w, map_neg, add_neg_cancel_right]; ring

theorem hold_add (ψ φ : S → Way → ℝ) (s : ℝ) (x : S) (u w : Way) : hold d (fun x v => ψ x v + s * φ x v) x u w = hold d ψ x u w + s * (hold d φ x u w - 1) := by
  have m : ∀ x, mean (fun x v => ψ x v + s * φ x v) x = mean ψ x + s * mean φ x := fun x => by
    simp only [mean, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp only [hold, m]; ring

/-- The squares round the eight triangles of a way. -/
def beside (θ : S → Way → ℝ) (x : S) (v : Way) : ℝ := ∑ w ∈ ways.filter (fun w => w - v ∈ ways), rnd d θ x v w ^ 2

/-- The squares round all triangles of a site. -/
def about (θ : S → Way → ℝ) (x : S) : ℝ := ∑ p ∈ corners, rnd d θ x p.1 p.2 ^ 2

/-- **What light presses on a way**: how its cost answers the length of the way. -/
def pressed (θ : S → Way → ℝ) (x : S) (v : Way) : ℝ := -(3 / 2) * beside d θ x v + about d θ x / 16

/-- **What the triangles say to a way**, in lengths that change. -/
def feelIn (ψ θ : S → Way → ℝ) (x : S) (v : Way) : ℝ := ∑ w ∈ ways.filter (fun w => w - v ∈ ways), hold d ψ x v w * rnd d θ x v w

theorem feelIn_flat (θ : S → Way → ℝ) (x : S) (v : Way) : feelIn d (fun _ _ => 0) θ x v = feel d θ x v := by
  simp [feelIn, feel, hold, mean]

/-- **Round a site the triangles cancel**, in any lengths. -/
theorem feelIn_closed {ψ θ : S → Way → ℝ} (hψ : Same d ψ) (h : Back d θ) (x : S) : ∑ v ∈ ways, feelIn d ψ θ x v = 0 := by
  have e : ∑ v ∈ ways, feelIn d ψ θ x v = ∑ v ∈ ways, ∑ w ∈ ways, if w - v ∈ ways then hold d ψ x v w * rnd d θ x v w else 0 := Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
  have f : ∑ v ∈ ways, ∑ w ∈ ways, (if w - v ∈ ways then hold d ψ x v w * rnd d θ x v w else 0) = -∑ v ∈ ways, ∑ w ∈ ways, if w - v ∈ ways then hold d ψ x v w * rnd d θ x v w else 0 := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have n : v - w ∈ ways ↔ w - v ∈ ways := ⟨fun q => by have := ways_neg _ q; rwa [neg_sub] at this, fun q => by have := ways_neg _ q; rwa [neg_sub] at this⟩
    by_cases q : w - v ∈ ways
    · rw [if_pos q, if_pos (n.2 q), round_swap d h, hold_swap d hψ]; ring
    · rw [if_neg q, if_neg fun c => q (n.1 c), neg_zero]
  rw [e]; linarith

/-- Sums over the eight triangles of a way, seen from its other end. -/
theorem eight_back {M : Type*} [AddCommMonoid M] (v : Way) (f : Way → M) : ∑ w ∈ ways.filter (fun w => w - -v ∈ ways), f w = ∑ w ∈ ways.filter (fun w => w - v ∈ ways), f (w - v) := by
  refine Finset.sum_nbij' (fun w => w + v) (fun w => w - v) ?_ ?_ (fun w _ => by simp) (fun w _ => by simp) (fun w _ => by simp)
  · intro w hw; rw [Finset.mem_filter] at hw ⊢
    rw [sub_neg_eq_add] at hw; rw [add_sub_cancel_right]; exact ⟨hw.2, hw.1⟩
  · intro w hw; rw [Finset.mem_filter] at hw ⊢
    rw [sub_neg_eq_add, sub_add_cancel]; exact ⟨hw.2, hw.1⟩

theorem feelIn_back {ψ θ : S → Way → ℝ} (hψ : Same d ψ) (h : Back d θ) (x : S) (v : Way) : feelIn d ψ θ (x + d v) (-v) = -feelIn d ψ θ x v := by
  rw [feelIn, eight_back, feelIn, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have a := round_shift d h x v w; have b := hold_shift d hψ x v w
  rw [← a, ← b, round_swap d h (x + d v) (w - v) (-v), hold_swap d hψ (x + d v) (w - v) (-v)]; ring

theorem beside_back {θ : S → Way → ℝ} (h : Back d θ) (x : S) (v : Way) : beside d θ (x + d v) (-v) = beside d θ x v := by
  rw [beside, eight_back, beside]
  refine Finset.sum_congr rfl fun w _ => ?_
  have a := round_shift d h x v w
  rw [← a, round_swap d h (x + d v) (w - v) (-v)]; ring

section Closed
variable [Fintype S]

/-- **The cost of light in lengths that change.** -/
def lightIn (ψ θ : S → Way → ℝ) : ℝ := 1 / 2 * ∑ x, ∑ p ∈ corners, hold d ψ x p.1 p.2 * rnd d θ x p.1 p.2 ^ 2

theorem lightIn_flat (θ : S → Way → ℝ) : lightIn d (fun _ _ => 0) θ = lightCost d θ := by simp [lightIn, lightCost, hold, mean]

/-- **How light answers the lengths.** -/
theorem light_lengths (ψ : S → Way → ℝ) {θ : S → Way → ℝ} (h : Back d θ) (φ : S → Way → ℝ) : HasDerivAt (fun s : ℝ => lightIn d (fun x v => ψ x v + s * φ x v) θ) (∑ x, ∑ v ∈ ways, φ x v * pressed d θ x v) 0 := by
  let q : S → Way → Way → ℝ := fun x u w => rnd d θ x u w ^ 2
  have qs : ∀ x u w, q x w u = q x u w := fun x u w => by simp only [q]; rw [round_swap d h]; ring
  have qt : ∀ x u w, q (x + d u) (w - u) (-u) = q x u w := fun x u w => by simp only [q]; rw [round_shift d h]
  have a1 : ∑ x, ∑ p ∈ corners, φ x p.1 * q x p.1 p.2 = ∑ x, ∑ v ∈ ways, φ x v * beside d θ x v := Finset.sum_congr rfl fun x _ => by
    rw [corners_split fun u w => φ x u * q x u w]; exact Finset.sum_congr rfl fun v _ => by rw [beside, Finset.mul_sum]
  have a2 : ∑ x, ∑ p ∈ corners, φ (x + d p.1) (p.2 - p.1) * q x p.1 p.2 = ∑ x, ∑ v ∈ ways, φ x v * beside d θ x v := by
    rw [← a1, ← turn d fun x u w => φ x u * q x u w]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [qt]
  have a3 : ∑ x, ∑ p ∈ corners, φ x p.2 * q x p.1 p.2 = ∑ x, ∑ v ∈ ways, φ x v * beside d θ x v := by
    rw [← a1, ← flip fun x u w => φ x u * q x u w]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [qs]
  have m1 : ∑ x, ∑ p ∈ corners, mean φ x * q x p.1 p.2 = ∑ x, ∑ v ∈ ways, φ x v * about d θ x / 12 := Finset.sum_congr rfl fun x _ => by
    rw [← Finset.mul_sum, show ∑ p ∈ corners, q x p.1 p.2 = about d θ x from rfl, mean, ← Finset.sum_div, ← Finset.sum_mul]; ring
  have m2 : ∑ x, ∑ p ∈ corners, mean φ (x + d p.1) * q x p.1 p.2 = ∑ x, ∑ v ∈ ways, φ x v * about d θ x / 12 := by
    rw [← m1, ← turn d fun x u w => mean φ x * q x u w]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [qt]
  have m3 : ∑ x, ∑ p ∈ corners, mean φ (x + d p.2) * q x p.1 p.2 = ∑ x, ∑ v ∈ ways, φ x v * about d θ x / 12 := by
    rw [← m2, ← flip fun x u w => mean φ (x + d u) * q x u w]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [qs]
  have A : 1 / 2 * ∑ x, ∑ p ∈ corners, (hold d φ x p.1 p.2 - 1) * q x p.1 p.2 = ∑ x, ∑ v ∈ ways, φ x v * pressed d θ x v := by
    have l : ∑ x, ∑ p ∈ corners, (hold d φ x p.1 p.2 - 1) * q x p.1 p.2 = -(∑ x, ∑ p ∈ corners, φ x p.1 * q x p.1 p.2 + ∑ x, ∑ p ∈ corners, φ (x + d p.1) (p.2 - p.1) * q x p.1 p.2 + ∑ x, ∑ p ∈ corners, φ x p.2 * q x p.1 p.2)
        + 1 / 2 * (∑ x, ∑ p ∈ corners, mean φ x * q x p.1 p.2 + ∑ x, ∑ p ∈ corners, mean φ (x + d p.1) * q x p.1 p.2 + ∑ x, ∑ p ∈ corners, mean φ (x + d p.2) * q x p.1 p.2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [hold]; ring
    have r : ∑ x, ∑ v ∈ ways, φ x v * pressed d θ x v = -(3 / 2) * ∑ x, ∑ v ∈ ways, φ x v * beside d θ x v + 3 / 4 * ∑ x, ∑ v ∈ ways, φ x v * about d θ x / 12 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by rw [pressed]; ring
    rw [l, a1, a2, a3, m1, m2, m3, r]; ring
  have e : (fun s : ℝ => lightIn d (fun x v => ψ x v + s * φ x v) θ) = fun s => lightIn d ψ θ + s * (∑ x, ∑ v ∈ ways, φ x v * pressed d θ x v) + s ^ 2 * 0 := by
    funext s
    rw [← A, lightIn, lightIn]
    have : ∑ x, ∑ p ∈ corners, hold d (fun x v => ψ x v + s * φ x v) x p.1 p.2 * rnd d θ x p.1 p.2 ^ 2 = ∑ x, ∑ p ∈ corners, hold d ψ x p.1 p.2 * rnd d θ x p.1 p.2 ^ 2 + s * ∑ x, ∑ p ∈ corners, (hold d φ x p.1 p.2 - 1) * q x p.1 p.2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [hold_add]; ring
    rw [this]; ring
  rw [e]; exact slope_two _ _ _

/-- **How light answers the angles**, in any lengths. -/
theorem light_angles {ψ θ δ : S → Way → ℝ} (hψ : Same d ψ) (hθ : Back d θ) : HasDerivAt (fun s : ℝ => lightIn d ψ fun x v => θ x v + s * δ x v) (3 * ∑ x, ∑ v ∈ ways, δ x v * feelIn d ψ θ x v) 0 := by
  let Q : S → Way → Way → ℝ := fun x u w => hold d ψ x u w * rnd d θ x u w
  have Qs : ∀ x u w, Q x w u = -Q x u w := fun x u w => by simp only [Q]; rw [round_swap d hθ, hold_swap d hψ]; ring
  have Qt : ∀ x u w, Q (x + d u) (w - u) (-u) = Q x u w := fun x u w => by simp only [Q]; rw [round_shift d hθ, hold_shift d hψ]
  have t1 : ∑ x, ∑ p ∈ corners, Q x p.1 p.2 * δ x p.1 = ∑ x, ∑ v ∈ ways, δ x v * feelIn d ψ θ x v := Finset.sum_congr rfl fun x _ => by
    rw [corners_split fun u w => Q x u w * δ x u]; exact Finset.sum_congr rfl fun v _ => by rw [feelIn, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  have t2 : ∑ x, ∑ p ∈ corners, Q x p.1 p.2 * δ (x + d p.1) (p.2 - p.1) = ∑ x, ∑ v ∈ ways, δ x v * feelIn d ψ θ x v := by
    rw [← t1, ← turn d fun x u w => Q x u w * δ x u]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [Qt]
  have t3 : ∑ x, ∑ p ∈ corners, -(Q x p.1 p.2 * δ x p.2) = ∑ x, ∑ v ∈ ways, δ x v * feelIn d ψ θ x v := by
    rw [← t1, ← flip fun x u w => Q x u w * δ x u]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [Qs]; ring
  have A : ∑ x, ∑ p ∈ corners, Q x p.1 p.2 * rnd d δ x p.1 p.2 = 3 * ∑ x, ∑ v ∈ ways, δ x v * feelIn d ψ θ x v := by
    have l : ∑ x, ∑ p ∈ corners, Q x p.1 p.2 * rnd d δ x p.1 p.2 = ∑ x, ∑ p ∈ corners, Q x p.1 p.2 * δ x p.1 + ∑ x, ∑ p ∈ corners, Q x p.1 p.2 * δ (x + d p.1) (p.2 - p.1) + ∑ x, ∑ p ∈ corners, -(Q x p.1 p.2 * δ x p.2) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [RH.OneLagrangian.round]; ring
    rw [l, t1, t2, t3]; ring
  have e : (fun s : ℝ => lightIn d ψ fun x v => θ x v + s * δ x v) = fun s => lightIn d ψ θ + s * (3 * ∑ x, ∑ v ∈ ways, δ x v * feelIn d ψ θ x v) + s ^ 2 * lightIn d ψ δ := by
    funext s
    have : ∑ x, ∑ p ∈ corners, hold d ψ x p.1 p.2 * rnd d (fun x v => θ x v + s * δ x v) x p.1 p.2 ^ 2 = ∑ x, ∑ p ∈ corners, hold d ψ x p.1 p.2 * rnd d θ x p.1 p.2 ^ 2 + 2 * s * ∑ x, ∑ p ∈ corners, Q x p.1 p.2 * rnd d δ x p.1 p.2 + s ^ 2 * ∑ x, ∑ p ∈ corners, hold d ψ x p.1 p.2 * rnd d δ x p.1 p.2 ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => by rw [round_add]; simp only [Q]; ring
    rw [lightIn, this, A, lightIn, lightIn]; ring
  rw [e]; exact slope_two _ _ _

end Closed

end RH.OneAction
