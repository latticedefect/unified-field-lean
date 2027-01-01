import Mathlib

/-!
# On a space with no edge a source has a field only if it sums to zero

A finite set `V` of places and a finite set `E` of arrows, each with a start `src e` and an end `tgt e`. Nothing leaves: every arrow ends at a place. This is every closed lattice of the tree: the ring, the
periodic lattices, a slice of the Yang–Mills lattice, the networks of the supersingular primes.

* `div j x`: what the current `j` carries out of the place `x` less what it carries in. `Joined`: two places with a chain of arrows between them. `Balanced s`: the source `s` sums to zero over each joined piece.
* **`current_iff`**: in any abelian group of charges (real charges, whole numbers, `ℤ/N`), a source is the outflow of some current exactly when it is balanced.
* **`field_iff`**: with a positive weight `c e` on each arrow, the field equation `div (c · df) = s` has a solution exactly when `s` is balanced. **`field_unique`**: the field is then fixed up to a constant on each piece.
* `field_iff_sum`: on a space of one piece the condition is one number, the sum of the source. **`no_lone_source`**: so a source that is nowhere negative and not zero has no field there.

**What it teaches.** What one place sends out another takes in. On an open lattice the surplus goes off to infinity (`RH.ThesisDirac.matter_field_exists`: there positive matter has a field); closed on itself it has nowhere to go.

**Triviality check.** That the sum is zero is one interchange of sums. The content is the converse: a balanced source has a current with values in the same group, and a field for every choice of weights.
These are known facts (the degree-zero homology of a graph, the Fredholm alternative for its Laplacian); searched for and not in the tree, which has the next degree, faces and links (`RH.CubeGlue.faceCode_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ClosedSums

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {A : Type*} [AddCommGroup A] (src tgt : E → V)

/-- What the current carries out of the place `x`, less what it carries in. -/
def div (j : E → A) (x : V) : A := ∑ e, ((if src e = x then j e else 0) - if tgt e = x then j e else 0)

/-- Two places with a chain of arrows of the set `on` between them, walked either way. -/
def Joined (on : Set E) : V → V → Prop := Relation.EqvGen fun x y => ∃ e ∈ on, src e = x ∧ tgt e = y

/-- The source sums to zero over each joined piece. -/
def Balanced (on : Set E) (s : V → A) : Prop := ∀ x, ∑ y with Joined src tgt on x y, s y = 0

variable {src tgt} {on : Set E}

theorem joined_arrow {e : E} (he : e ∈ on) : Joined src tgt on (src e) (tgt e) := .rel _ _ ⟨e, he, rfl, rfl⟩

/-- **A function paired with an outflow is its change along the arrows.** -/
theorem sum_mul_div {R : Type*} [CommRing R] (g : V → R) (j : E → R) : ∑ x, g x * div src tgt j x = ∑ e, (g (src e) - g (tgt e)) * j e := by
  simp only [div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  ring

/-- **The outflow over a joined piece is zero**: each arrow with a current on it starts and ends in the same piece. -/
theorem balanced_div {j : E → A} (hj : ∀ e ∉ on, j e = 0) : Balanced src tgt on (div src tgt j) := fun x => by
  simp only [div]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]
  by_cases he : e ∈ on
  · have h : Joined src tgt on x (src e) ↔ Joined src tgt on x (tgt e) :=
      ⟨fun h => h.trans _ _ _ (joined_arrow he), fun h => h.trans _ _ _ (joined_arrow he).symm⟩
    simp only [mem_filter, mem_univ, true_and, h, sub_self]
  · simp [hj e he]

theorem div_add (j k : E → A) : div src tgt (j + k) = div src tgt j + div src tgt k := by
  funext x
  simp only [div, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> abel

theorem div_neg (j : E → A) : div src tgt (-j) = -div src tgt j := by
  funext x
  simp only [div, Pi.neg_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> abel

/-- The sources that come from currents on the arrows `on`. -/
def outflows (src tgt : E → V) (on : Set E) : AddSubgroup (V → A) where
  carrier := {s | ∃ j : E → A, (∀ e ∉ on, j e = 0) ∧ div src tgt j = s}
  zero_mem' := ⟨0, fun _ _ => rfl, by funext x; simp [div]⟩
  add_mem' := by
    rintro _ _ ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨j + k, fun e he => by rw [Pi.add_apply, hj e he, hk e he, add_zero], div_add j k⟩
  neg_mem' := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨-j, fun e he => by rw [Pi.neg_apply, hj e he, neg_zero], div_neg j⟩

/-- A charge at one place and its opposite at a place joined to it have a current. -/
theorem pair_mem {x y : V} (h : Joined src tgt on x y) (a : A) : Pi.single x a - Pi.single y a ∈ outflows (A := A) src tgt on := by
  induction h with
  | rel x y h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    refine ⟨Pi.single e a, fun f hf => Pi.single_eq_of_ne (fun h => hf (by rw [h]; exact he)) _, ?_⟩
    funext z
    simp only [div, Pi.sub_apply, Pi.single_apply, sum_sub_distrib, ← ite_and]
    congr 1
    · rw [sum_eq_single e (fun f _ hf => if_neg fun h => hf h.2) (by simp)]; simp [eq_comm]
    · rw [sum_eq_single e (fun f _ hf => if_neg fun h => hf h.2) (by simp)]; simp [eq_comm]
  | refl x => rw [sub_self]; exact zero_mem _
  | symm x y _ ih => rw [← neg_sub]; exact neg_mem ih
  | trans x y z _ _ h1 h2 => rw [← sub_add_sub_cancel _ (Pi.single y a)]; exact add_mem h1 h2

/-- One place chosen in each piece. -/
def rep (src tgt : E → V) (on : Set E) (x : V) : V := (Quotient.mk (Relation.EqvGen.setoid fun x y => ∃ e ∈ on, src e = x ∧ tgt e = y) x).out

theorem joined_rep (x : V) : Joined src tgt on x (rep src tgt on x) :=
  (Quotient.exact (Quotient.out_eq (Quotient.mk (Relation.EqvGen.setoid fun x y => ∃ e ∈ on, src e = x ∧ tgt e = y) x))).symm

theorem rep_eq {x y : V} (h : Joined src tgt on x y) : rep src tgt on x = rep src tgt on y := by
  unfold rep; rw [Quotient.sound (s := Relation.EqvGen.setoid fun x y => ∃ e ∈ on, src e = x ∧ tgt e = y) h]

/-- **A source is the outflow of a current exactly when it sums to zero over each piece**, for charges in any abelian group. -/
theorem current_iff (s : V → A) : (∃ j : E → A, (∀ e ∉ on, j e = 0) ∧ div src tgt j = s) ↔ Balanced src tgt on s := by
  refine ⟨fun ⟨j, hj, h⟩ => h ▸ balanced_div hj, fun h => ?_⟩
  show s ∈ outflows src tgt on
  have e : s = ∑ x, (Pi.single x (s x) - Pi.single (rep src tgt on x) (s x)) := by
    rw [sum_sub_distrib, univ_sum_single]
    suffices z : ∑ x, (Pi.single (rep src tgt on x) (s x) : V → A) = 0 by rw [z, sub_zero]
    funext y
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.single_apply]
    rw [← sum_filter]
    by_cases hy : ∃ x, y = rep src tgt on x
    · obtain ⟨x, rfl⟩ := hy
      refine (sum_congr (filter_congr fun z _ => ⟨fun h => ?_, fun h => rep_eq h⟩) fun _ _ => rfl).trans (h x)
      exact (joined_rep x).trans _ _ _ (h ▸ (joined_rep z).symm)
    · rw [filter_false_of_mem fun x _ hx => hy ⟨x, hx⟩, sum_empty]
  rw [e]
  exact sum_mem fun x _ => pair_mem (joined_rep x) _

/-! ## The field -/

/-- The left side of the field equation: each arrow carries its weight times the fall of the field along it. -/
def fieldOp (src tgt : E → V) (c : E → ℝ) (f : V → ℝ) : V → ℝ := div src tgt fun e => c e * (f (src e) - f (tgt e))

theorem sum_mul_fieldOp (c : E → ℝ) (g f : V → ℝ) : ∑ x, g x * fieldOp src tgt c f x = ∑ e, c e * ((g (src e) - g (tgt e)) * (f (src e) - f (tgt e))) := by
  rw [fieldOp, sum_mul_div]; exact sum_congr rfl fun e _ => by ring

variable {c : E → ℝ}

/-- A field with no source is constant on each piece. -/
theorem flat_of_zero (hc : ∀ e, 0 ≤ c e) {f : V → ℝ} (h : fieldOp src tgt c f = 0) {x y : V} (hxy : Joined src tgt {e | 0 < c e} x y) : f x = f y := by
  have h0 := sum_mul_fieldOp (src := src) (tgt := tgt) c f f
  rw [h] at h0
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h0
  have h1 := (sum_eq_zero_iff_of_nonneg fun e _ => mul_nonneg (hc e) (mul_self_nonneg (f (src e) - f (tgt e)))).1 h0.symm
  induction hxy with
  | rel x y h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact sub_eq_zero.1 (mul_self_eq_zero.1 ((mul_eq_zero.1 (h1 e (mem_univ _))).resolve_left (ne_of_gt he)))
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ a b => exact a.trans b

theorem fieldOp_add (f g : V → ℝ) : fieldOp src tgt c (f + g) = fieldOp src tgt c f + fieldOp src tgt c g := by
  rw [fieldOp, fieldOp, fieldOp, ← div_add]; congr 1; funext e; simp only [Pi.add_apply]; ring

theorem fieldOp_smul (r : ℝ) (f : V → ℝ) : fieldOp src tgt c (r • f) = r • fieldOp src tgt c f := by
  funext x
  simp only [fieldOp, div, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- The field equation as a linear map of the functions with their sum of squares. -/
def fieldMap (src tgt : E → V) (c : E → ℝ) : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun f := WithLp.toLp 2 (fieldOp src tgt c f.ofLp)
  map_add' f g := by rw [WithLp.ofLp_add, fieldOp_add]; rfl
  map_smul' r f := by rw [WithLp.ofLp_smul, fieldOp_smul]; rfl

theorem fieldMap_symm : (fieldMap src tgt c).IsSymmetric := fun f g => by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  show ∑ x, g.ofLp x * fieldOp src tgt c f.ofLp x = ∑ x, fieldOp src tgt c g.ofLp x * f.ofLp x
  rw [sum_mul_fieldOp, sum_congr rfl fun x _ => mul_comm (fieldOp src tgt c g.ofLp x) _, sum_mul_fieldOp]
  exact sum_congr rfl fun e _ => by ring

/-- **The field equation with a source has a solution exactly when the source sums to zero over each piece.** -/
theorem field_iff (hc : ∀ e, 0 ≤ c e) (s : V → ℝ) : (∃ f, fieldOp src tgt c f = s) ↔ Balanced src tgt {e | 0 < c e} s := by
  constructor
  · rintro ⟨f, rfl⟩
    refine balanced_div fun e he => ?_
    rw [le_antisymm (not_lt.1 he) (hc e), zero_mul]
  · intro h
    have key : WithLp.toLp 2 s ∈ LinearMap.range (fieldMap src tgt c) := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range (fieldMap src tgt c)), fieldMap_symm.orthogonal_range, Submodule.mem_orthogonal]
      intro u hu
      have hu' : fieldOp src tgt c u.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.1 hu)
      obtain ⟨j, hj, hs⟩ := (current_iff s).2 h
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [← hs, sum_congr rfl fun x _ => mul_comm (div src tgt j x) (u.ofLp x), sum_mul_div]
      refine sum_eq_zero fun e _ => ?_
      by_cases he : e ∈ {e | 0 < c e}
      · rw [flat_of_zero hc hu' (joined_arrow he), sub_self, zero_mul]
      · rw [hj e he, mul_zero]
    obtain ⟨f, hf⟩ := key
    exact ⟨f.ofLp, congrArg WithLp.ofLp hf⟩

/-- **The field is fixed up to a constant on each piece.** -/
theorem field_unique (hc : ∀ e, 0 ≤ c e) (f g : V → ℝ) : fieldOp src tgt c f = fieldOp src tgt c g ↔ ∀ x y, Joined src tgt {e | 0 < c e} x y → f x - g x = f y - g y := by
  have e : fieldOp src tgt c (f + (-1 : ℝ) • g) = fieldOp src tgt c f - fieldOp src tgt c g := by rw [fieldOp_add, fieldOp_smul, neg_one_smul, sub_eq_add_neg]
  constructor
  · intro h x y hxy
    have := flat_of_zero hc (e.trans (sub_eq_zero.2 h)) hxy
    simpa [sub_eq_add_neg] using this
  · intro h
    rw [← sub_eq_zero, ← e]
    have z : (fun i => c i * ((f + (-1 : ℝ) • g) (src i) - (f + (-1 : ℝ) • g) (tgt i))) = 0 := funext fun i => by
      rcases (hc i).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]; rfl
      · have := h _ _ (joined_arrow h0)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination c i * this
    rw [fieldOp, z]; funext x; simp [div]

theorem balanced_iff_sum (h1 : ∀ x y, Joined src tgt on x y) [Nonempty V] (s : V → A) : Balanced src tgt on s ↔ ∑ x, s x = 0 := by
  have e : ∀ x, (univ.filter fun y => Joined src tgt on x y) = univ := fun x => filter_true_of_mem fun y _ => h1 x y
  simp only [Balanced, e, forall_const]

/-- On a space of one piece the condition is one number. -/
theorem field_iff_sum (hc : ∀ e, 0 ≤ c e) (h1 : ∀ x y, Joined src tgt {e | 0 < c e} x y) [Nonempty V] (s : V → ℝ) : (∃ f, fieldOp src tgt c f = s) ↔ ∑ x, s x = 0 := by
  rw [field_iff hc, balanced_iff_sum h1]

/-- **A source of one sign has no field on a closed space**, in one piece or in many. -/
theorem no_lone_source {s : V → ℝ} (hs : ∀ x, 0 ≤ s x) : (∃ f, fieldOp src tgt c f = s) ↔ s = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    have h := sum_mul_fieldOp (src := src) (tgt := tgt) c (fun _ => 1) f
    simp only [one_mul, sub_self, zero_mul, mul_zero, sum_const_zero] at h
    funext x
    exact (sum_eq_zero_iff_of_nonneg fun x _ => hs x).1 h x (mem_univ x)
  · rintro rfl
    exact ⟨0, by funext x; simp [fieldOp, div]⟩

end RH.ClosedSums
