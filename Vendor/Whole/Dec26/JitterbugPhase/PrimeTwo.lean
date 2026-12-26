import Vendor.Whole.Dec26.JitterbugPhase.FourFlips
import Vendor.Whole.Dec26.JitterbugPhase.JitterbugPhase

/-!
# The prime two on light's rung: three doors, one place, and the jitterbug's mirror

Tom, 2026-12-26: "Push and chase", on the prime two as the full place of `D₄`.

The prime three has four ways on the cell, three legs and McKay's vertex (`ThreeLegs.lean`). Two would have three. The guess was that the three legs of `Gr(3, 6)` are the full place of the prime two, with no way back cut off. It is half right.

**The three are there.**
* **`door_sees_leg`**: the door of a leg, `1 − i`, `1 − j`, `1 − k`, sees its own leg of the star and nothing else of it: half of it is the leg's dual weight. `door_norm`: its norm is two. **`turn_doors`**: triality takes the doors round with the legs.

**They open on one place.**
* **`doors_one_place`**, `doors_meet`: every quaternion of norm two is a unit times any one of the doors, and each door is a unit times each other. `two_has_one_way`: so two has one way, where three has four. There is no tree of the prime two on this rung.

**What a door does.**
* **`door_is_quarter`**: it is a quarter turn of space about the leg's axis. `quarter_flip`: it takes the four flips of the prime three into one another.
* **`two_is_a_sign`**: so a shape on the cell keeps all of itself, up to a sign: `xyz`, the first of spin 6 and the one of spin 7 change it, the cubic ones do not.
* **`two_is_mirror`**: it is the jitterbug's mirror `t ↔ 1/t`, by any of the three doors. The cuboctahedron, `t = 1`, is where it stands still.
* **`two_turns_phase_back`**: on `Gr(3, 6)` it is `θ ↦ π/2 − θ`, a change of places of the six columns with signs. Light's phase `2θ` goes to `π − 2θ`: the circle is gone round the other way, and a charge `n` becomes `−n`.

**What it teaches.** The two whole primes do two different things on light's rung. Three moves: its flips never close, and matter thins out along them. Two only turns the cell in its place, and it is the turn that takes the jitterbug through its mirror and light's charge into its opposite. So the number `113` that
belongs to the prime two (`prime_alphas`) is a number of the holes in the dimension four, and not of this rung: here two sets no bound, and the edge is three's, `51`.

**Triviality check.** That Hurwitz's order has one prime over two, and that `1 + i` goes into itself around the units, is Hurwitz's. The tree has it as `S_two_mul` and `W₂` (`RH.EichlerW2`), and it has the mirror as a half turn about `(0, 1, −1)` (`RH.HalfTurns.jitterbug_half_turn`), which is `j − k`, another
quaternion of norm two. New is that the three doors are the three legs, and what two does to the phase. "Charge into its opposite" is the reading of a circle run backwards; no charge is in the statement.

What is not here: a tree of the prime two on another rung.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix RH.GrassmannCluster RH.DLadder.Four RH.Jitterbug
open scoped Quaternion

/-! ## The three doors -/

/-- The door of a leg at the prime two: `1 − i`, `1 − j`, `1 − k`. -/
def doorV : Fin 3 → V4 := ![(1, -1, 0, 0), (1, 0, -1, 0), (2, 1, 1, -2)]

theorem door_norm (l : Fin 3) : nrm (qv (doorV l)) = 2 := by
  have h : ∀ l, hnorm (doorV l).1 (doorV l).2.1 (doorV l).2.2.1 (doorV l).2.2.2 = 2 := by intro l; fin_cases l <;> decide
  have h2 := nrm_crd (qv (doorV l))
  rw [show crd (qv (doorV l)) = doorV l from crd_ofC _ _ _ _, h l] at h2
  exact_mod_cast h2

/-- **The door of a leg is its own**: against the star of `Gr(3, 6)` it sees that leg, twice over, and nothing of the centre or the other two. Half of it is the leg's dual weight. -/
theorem door_sees_leg (l : Fin 3) (i : Fin 4) : ip (doorV l) (rungV i) = if i = l.succ then 2 else 0 := by
  fin_cases l <;> fin_cases i <;> decide

/-- The three legs taken round. -/
def round3 : Fin 3 → Fin 3 := ![1, 2, 0]

/-- **Triality takes the doors round with the legs.** -/
theorem turn_doors (l : Fin 3) : turnQ (qv (doorV l)) = qv (doorV (round3 l)) ∧ ρ4 l.succ = (round3 l).succ := by
  refine ⟨?_, by revert l; decide⟩
  rw [turnQ_qv]; congr 1; revert l; decide

/-! ## They open on one place -/

/-- At the prime two there are no more quaternions than units: one way, where three has four. -/
theorem two_has_one_way : (S 2).card = (S 1).card := by
  have := card_S_two_pow 1
  rw [pow_one] at this
  rw [this, card_S_one]

/-- **Every quaternion of norm two is a unit times any one door**, by one unit. -/
theorem doors_one_place (l : Fin 3) {x : ℌ} (hx : x ∈ S 2) : ∃! c : ℌ, c ∈ S 1 ∧ x = c * qv (doorV l) := by
  have hmaps : Set.MapsTo (fun c : ℌ => c * qv (doorV l)) (S 1 : Finset ℌ) (S 2) := fun c hc => by
    exact Finset.mem_coe.2 (mem_S.2 (by rw [nrm_mul, mem_S.1 (Finset.mem_coe.1 hc), door_norm]))
  have hcan : ∀ c c' : ℌ, c * qv (doorV l) = c' * qv (doorV l) → c = c' := fun c c' h => by
    have h1 : nrm ((c - c') * qv (doorV l)) = 0 := by rw [sub_mul, h, sub_self]; exact nrm_eq_zero.2 rfl
    rw [nrm_mul, door_norm] at h1
    exact sub_eq_zero.1 (nrm_eq_zero.1 (by omega))
  obtain ⟨c, hc, e⟩ := Finset.surjOn_of_injOn_of_card_le _ hmaps (fun c _ c' _ h => hcan c c' h) two_has_one_way.le (Finset.mem_coe.2 hx)
  exact ⟨c, ⟨Finset.mem_coe.1 hc, e.symm⟩, fun c' ⟨_, h⟩ => hcan c' c (h.symm.trans e.symm)⟩

/-- **So the three doors open on one place**: each is a unit times each other. -/
theorem doors_meet (l m : Fin 3) : ∃ c ∈ S 1, qv (doorV m) = c * qv (doorV l) := by
  obtain ⟨c, ⟨h1, h2⟩, -⟩ := doors_one_place l (mem_S.2 (door_norm m))
  exact ⟨c, h1, h2⟩

/-! ## A door is a quarter turn -/

/-- The quarter turns of space about its three axes. -/
def quarter (l : Fin 3) (v : V3) : V3 := ![![v 0, v 2, -v 1], ![-v 2, v 1, v 0], ![v 1, -v 0, v 2]] l

/-- The three axes. -/
def axisZ : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

theorem door_is_axis (l : Fin 3) : (qv (doorV l) : ℍ[ℚ]) = ⟨1, -axisZ l 0, -axisZ l 1, -axisZ l 2⟩ := by
  fin_cases l <;> apply Quaternion.ext <;> simp [qv, doorV, axisZ, hq_re, hq_imI, hq_imJ, hq_imK] <;> norm_num

/-- **What a door does to space is a quarter turn about its leg's axis**, twice over. -/
theorem door_is_quarter (l : Fin 3) (v : V3) :
    (⟨1, -axisZ l 0, -axisZ l 1, -axisZ l 2⟩ : ℍ[ℝ]) * ⟨0, v 0, v 1, v 2⟩ * star (⟨1, -axisZ l 0, -axisZ l 1, -axisZ l 2⟩ : ℍ[ℝ]) = ⟨0, 2 * quarter l v 0, 2 * quarter l v 1, 2 * quarter l v 2⟩ := by
  fin_cases l <;> apply Quaternion.ext <;> simp [quarter, axisZ] <;> ring

/-- Which flip becomes which under a quarter turn. -/
def swapF : Fin 3 → Fin 4 → Fin 4 := ![![3, 2, 0, 1], ![1, 2, 3, 0], ![2, 0, 3, 1]]

/-- **The prime two takes the four flips of the prime three into one another.** -/
theorem quarter_flip (l : Fin 3) (m : Fin 4) (v : V3) : quarter l (flip m v) = flip (swapF l m) (quarter l v) := by
  funext i; fin_cases l <;> fin_cases m <;> fin_cases i <;> simp [quarter, flip, diagZ, swapF] <;> ring

/-- **At the prime two a shape is only given a sign**: `xyz`, the first of spin 6 and the one of spin 7 change it, the cubic ones do not. It keeps all of itself. -/
theorem two_is_a_sign (l : Fin 3) (v : V3) : shape3 (quarter l v) = -shape3 v ∧ shape4 (quarter l v) = shape4 v ∧ shape6 (quarter l v) = -shape6 v ∧ shape6' (quarter l v) = shape6' v ∧ shape7 (quarter l v) = -shape7 v := by
  fin_cases l <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [quarter, shape3, shape4, shape6, shape6', shape7] <;> first | ring1 | (left; ring1)

/-! ## It is the jitterbug's mirror -/

/-- **The prime two is the jitterbug's mirror `t ↔ 1/t`**: a quarter turn about any of the three axes takes the stage `1/t` to the stage `t`. -/
theorem two_is_mirror (l : Fin 3) {t : ℝ} (ht : t ≠ 0) {v : V3} (hv : v ∈ P t⁻¹) : quarter l (t • v) ∈ P t := by
  rw [mem_P] at hv
  fin_cases l <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_P, quarter, ht]

/-- The six axes after a quarter turn: a change of places with signs. -/
def mirrorW : Matrix (Fin 6) (Fin 6) ℝ := !![0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, -1, 0, 0]

theorem mirrorW_orth : mirrorWᵀ * mirrorW = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mirrorW, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The quarter turn about the first axis, as a matrix. -/
def quarterM : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, -1, 0]

theorem quarterM_eq (v : V3) : quarterM *ᵥ v = quarter 0 v := by
  funext i; fin_cases i <;> simp [quarterM, quarter, mulVec, dotProduct, Fin.sum_univ_succ]

theorem quarter_turn (θ : ℝ) : quarterM * turn (Real.pi / 2 - θ) = turn θ * mirrorW := by
  rw [turn, turn, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  ext i j; fin_cases i <;> fin_cases j <;> simp [quarterM, mirrorW, A, B, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **On `Gr(3, 6)` the prime two turns light's phase back**: `θ ↦ π/2 − θ`, by a change of places of the six columns. Light's phase is `2θ`, and it goes to `π − 2θ`: round the other way. -/
theorem two_turns_phase_back (θ : ℝ) : proj (Real.pi / 2 - θ) = mirrorWᵀ * proj θ * mirrorW := by
  have h : quarterMᵀ * quarterM = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [quarterM, Matrix.mul_apply, Fin.sum_univ_succ]
  have h1 : (turn (Real.pi / 2 - θ))ᵀ * turn (Real.pi / 2 - θ) = (quarterM * turn (Real.pi / 2 - θ))ᵀ * (quarterM * turn (Real.pi / 2 - θ)) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc quarterMᵀ, h, Matrix.one_mul]
  rw [proj, proj, h1, quarter_turn, transpose_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

end RH.JitterbugPhase
