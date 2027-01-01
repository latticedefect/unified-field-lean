import Vendor.Whole.Jan01.PlaneSeven.Wheel
import Vendor.Whole.Jan01.PlaneSeven.Curvature

/-!
# Five round one closes, six does not

`Curvature.finite_orbit` (OpenAI's) and `flat_wheel`, `orbit_infinite` (`Wheel.lean`) are about the same two moves: turn round a cell, cross an
edge. Here they are one statement, `Closes n`: if `turnⁿ = 1`, `cross² = 1` and `(turn ∘ cross)³ = 1`, every orbit is finite.

* **`five_closes`, `six_open`**: `Closes 5` holds and `Closes 6` fails; the lattice of the seven colours is the counterexample.
* `sign_law`: the tree's `groupArea 2 3 n` is negative at the first and zero at the second.
* **`group_five_finite`**: in any group, two elements with `R⁵ = S² = (RS)³ = 1` generate a finite group. The tree had one such group,
  `PSL₂(𝔽₅)` of order 60 (`RH.RHCurves.psl5_tri_vendored`); this is every one. `group_six_infinite`: with `R⁶ = 1` the group can be infinite.

**For the colours of the plane.** A cell and its neighbours of `k` different colours are `k − 1` round one: five for six colours, six for seven.

**Not here.** Six colours with no cell that has five different neighbours. This file does not prove that six colours fail. The bound in
`group_five_finite` is not sharp: the argument gives finiteness, not the order 60.
-/

set_option autoImplicit false

namespace RH.PlaneSeven

open RH.JitterbugStates.Hex RH.TriangleFamily

/-- **`n` round one closes up**: two moves with `turnⁿ = 1`, `cross² = 1`, `(turn ∘ cross)³ = 1` have only finite orbits. -/
def Closes (n : ℕ) : Prop :=
  ∀ (α : Type) (r s : α → α), (∀ x, r^[n] x = x) → Function.Involutive s → (∀ x, (r ∘ s)^[3] x = x) →
    ∀ x, Set.Finite {y | Relation.ReflTransGen (fun x y => y = r x ∨ y = s x) x y}

theorem iterate_ten {α : Type*} {r : α → α} (h : ∀ x, r^[5] x = x) (x : α) : r^[10] x = x := by
  rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply, h, h]

/-- **Five round one closes up.** -/
theorem five_closes : Closes 5 := fun _ r s hr hs ht =>
  Curvature.finite_orbit r s (iterate_ten hr) hs ht fun x => Or.inl (hr x)

/-- **Six round one does not**: the lattice of the seven colours goes on for ever. -/
theorem six_open : ¬ Closes 6 := fun h =>
  orbit_infinite (h _ turn cross flat_wheel.1 flat_wheel.2.1 flat_wheel.2.2 (0, 1))

/-- **The sign of the area decides at five and six.** -/
theorem sign_law : (groupArea 2 3 5 < 0 ∧ Closes 5) ∧ (groupArea 2 3 6 = 0 ∧ ¬ Closes 6) :=
  ⟨⟨five_six.1, five_closes⟩, five_six.2, six_open⟩

/-! ## The same for groups -/

/-- The elements reached from `1` by multiplying with `R` and `S` are the group they generate, when both have finite order. -/
theorem closure_subset_orbit {G : Type*} [Group G] {R S : G} (hR : IsOfFinOrder R) (hS : IsOfFinOrder S) :
    (Subgroup.closure {R, S} : Set G) ⊆ {y | Relation.ReflTransGen (fun x y => y = R * x ∨ y = S * x) 1 y} := by
  intro g hg
  have hg' : g ∈ Submonoid.closure {R, S} := by
    rw [← Subgroup.closure_toSubmonoid_of_isOfFinOrder (by rintro x (rfl | rfl) <;> assumption)]
    exact hg
  induction hg' using Submonoid.closure_induction_left with
  | one => exact Relation.ReflTransGen.refl
  | mul_left x hx y hy ih =>
    have hy' : y ∈ (Subgroup.closure {R, S} : Set G) := by
      rw [SetLike.mem_coe, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_isOfFinOrder (by rintro x (rfl | rfl) <;> assumption)]
      exact hy
    rcases hx with rfl | rfl
    · exact (ih hy').tail (Or.inl rfl)
    · exact (ih hy').tail (Or.inr rfl)

/-- **Two elements with `R⁵ = S² = (RS)³ = 1` generate a finite group.** -/
theorem group_five_finite {G : Type*} [Group G] {R S : G} (hR : R ^ 5 = 1) (hS : S ^ 2 = 1) (hRS : (R * S) ^ 3 = 1) :
    (Subgroup.closure {R, S} : Set G).Finite := by
  have hr : ∀ x : G, (R * ·)^[5] x = x := fun x => by rw [mul_left_iterate_apply, hR, one_mul]
  have hs : Function.Involutive (S * · : G → G) := fun x => by
    show S * (S * x) = x
    rw [← mul_assoc, ← pow_two, hS, one_mul]
  have ht : ∀ x : G, ((R * ·) ∘ (S * ·))^[3] x = x := fun x => by
    have e : ((R * ·) ∘ (S * ·) : G → G) = ((R * S) * ·) := by funext y; simp [mul_assoc]
    rw [e, mul_left_iterate_apply, hRS, one_mul]
  exact (Curvature.finite_orbit _ _ (iterate_ten hr) hs ht (fun x => Or.inl (hr x)) 1).subset
    (closure_subset_orbit (isOfFinOrder_iff_pow_eq_one.2 ⟨5, by norm_num, hR⟩) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, hS⟩))

/-- The turn as a permutation of the darts. -/
def turnPerm : Equiv.Perm (EZ × EZ) where
  toFun := turn
  invFun := turn^[5]
  left_inv d := flat_wheel.1 d
  right_inv d := by rw [← Function.iterate_succ_apply' turn 5 d]; exact flat_wheel.1 d

/-- The crossing as a permutation of the darts. -/
def crossPerm : Equiv.Perm (EZ × EZ) := flat_wheel.2.1.toPerm cross

/-- **With `R⁶ = 1` in place of `R⁵ = 1` the group can be infinite**: the turn and the crossing of the seven colours' lattice. -/
theorem group_six_infinite : turnPerm ^ 6 = 1 ∧ crossPerm ^ 2 = 1 ∧ (turnPerm * crossPerm) ^ 3 = 1 ∧
    (Subgroup.closure {turnPerm, crossPerm} : Set (Equiv.Perm (EZ × EZ))).Infinite := by
  refine ⟨Equiv.ext fun d => flat_wheel.1 d, Equiv.ext fun d => flat_wheel.2.1 d, Equiv.ext fun d => flat_wheel.2.2 d, fun hf => ?_⟩
  refine orbit_infinite ((hf.image fun g => g ((0, 1) : EZ × EZ)).subset fun d hd => ?_)
  change Relation.ReflTransGen _ _ d at hd
  induction hd with
  | refl => exact ⟨1, Subgroup.one_mem _, rfl⟩
  | tail _ e ih =>
    obtain ⟨g, hg, rfl⟩ := ih
    rcases e with rfl | rfl
    · exact ⟨turnPerm * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, rfl⟩
    · exact ⟨crossPerm * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, rfl⟩

end RH.PlaneSeven
