import Vendor.Whole.Dec29.DiracHands.HandBound

/-!
# The charge on the double is sixteen times the charge with signed faces, the ways carrying their twists

Tom, 2026-12-29: "carry the charge floor into the signed frame".

The floor of the clog's charge in the tree (`RH.ClogLimit.cut_charge`) is for a field on the double of the block, where the faces carry no signs
and the twist sits in the signs of a few links (`RH.ClogLimit.lift`, `lsg`). This file carries the charge, the defect of one hand and the energy
from the double to the twisted torus itself, where the faces carry the twist (`RH.HandJoin`): the step that the signs of the double on the ways
round each cell need.

* `idx`, **`eps`**: the twist a way picks up. The charge of a cell compares the path through the four directions in the order `(a, b, c, d)` with
  the way in the order `(0, 1, 2, 3)`; where `1` comes before `0`, the two pass on either side of the twisted face of the short sheet and differ by
  its sign, and likewise where `3` comes before `2`. `eps y a b c d` is the product of those signs at the place `y`.
* `chargeT`, `handT`: the charge and the defect of one hand of a field with signed faces, each term of the way weighted by `eps`.
  **`handsT_le`**: Bogomolny's inequality for them, `σ · charge + defect ≤ energy/2`.
* **`path_lsg`**, **`sign_eps`**: on the double, the signs of the links along a path in the order `(a, b, c, d)`, and against the way's, are `eps`
  at the place below.
* **`lift_curl`**, **`lift_way`**: a face and a way of the double are the signed face and the way below, up to the signs of their links.
* **`lift_charge`**: the charge on the double is `16 · chargeT`. **`lift_hand`**: the defect of one hand on the double is `16 · handT`.
  **`lift_enS`**: the energy on the double is `16 · enS`.

So every statement about the charge or the defect of a lifted field on the double is a statement in the signed frame, divided by `16`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HandJoin

open Real Finset Quaternion StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP RH.ClogLimit RH.Clog

variable {L : ℕ} [NeZero L]

/-! ## The twist a way picks up -/

/-- The place of `i` in the order `(a, b, c, d)`. -/
def idx (a b c d i : Fin 4) : ℕ := if a = i then 0 else if b = i then 1 else if c = i then 2 else 3

/-- **The twist a way picks up**: the sign of the twisted face of the short sheet where `1` comes before `0`, and of the long sheet where `3`
comes before `2`. -/
def eps (y : LatticeSite L) (a b c d : Fin 4) : ℝ :=
  (if idx a b c d 1 < idx a b c d 0 then sgn (twBit crossed y 0 1 = 1) else 1) *
    (if idx a b c d 3 < idx a b c d 2 then sgn (twBit crossed y 2 3 = 1) else 1)

lemma eps_sq (y : LatticeSite L) (a b c d : Fin 4) : eps y a b c d * eps y a b c d = 1 := by
  unfold eps
  split_ifs
  · rw [mul_mul_mul_comm, sgn_sq, sgn_sq, one_mul]
  · rw [mul_one, sgn_sq]
  · rw [one_mul, sgn_sq]
  · norm_num

/-- The charge of a field with signed faces, each term weighted by the twist its way picks up. -/
def chargeT (V : LatticeConfig 2 L) : ℝ :=
  ∑ y, 1 / 4 * S4 fun a b c d =>
    eps y a b c d * lc a b c d * ((wayS (stp L) V y)⁻¹ * (curlS (stp L) V (twC L) a b y * curlS (stp L) V (twC L) c d (y + stp L a + stp L b))).re

/-- The defect of one hand of a field with signed faces, the same weights. -/
def handT (σ : ℝ) (V : LatticeConfig 2 L) : ℝ :=
  ∑ y, 1 / 4 * S4 fun a b c d => |lc a b c d| * (‖curlS (stp L) V (twC L) a b y -
    (σ * eps y a b c d * lc a b c d) • (wayS (stp L) V y * star (curlS (stp L) V (twC L) c d (y + stp L a + stp L b)))‖ ^ 2 / 2)

/-- **Bogomolny's inequality with the ways' twists**: `σ · charge + defect ≤ energy/2`. -/
theorem handsT_le (V : LatticeConfig 2 L) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    σ * chargeT V + handT σ V ≤ enS (stp L) (twC L) V / 2 := by
  have key : σ * chargeT V + handT σ V = ∑ y, 1 / 4 * S4 (fun a b k d => |lc a b k d| *
      (‖curlS (stp L) V (twC L) a b y‖ ^ 2 / 2 + ‖curlS (stp L) V (twC L) k d (y + stp L a + stp L b)‖ ^ 2 / 2)) := by
    rw [chargeT, mul_sum, handT, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, mul_comm σ (1 / 4 : ℝ), mul_assoc, ← mul_add]
    congr 1
    unfold S4
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
    have hs : σ * eps y a b k d = 1 ∨ σ * eps y a b k d = -1 := by
      have := eps_sq y a b k d
      rcases hσ with rfl | rfl
      · rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
      · rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
    have := RH.DiracHands.term_sign (p := curlS (stp L) V (twC L) a b y) (q := curlS (stp L) V (twC L) k d (y + stp L a + stp L b))
      (wayS_unit (stp L) V y) hs a b k d
    linarith
  rw [key]
  exact halfS_le (stp L) (twC L) V

/-! ## The signs of the double along a path -/

lemma lsg_even (y : Site (2 * L)) {κ : Fin 4} (h1 : κ ≠ 1) (h3 : κ ≠ 3) : lsg y κ = 1 := by
  unfold lsg; rw [sgn_false (by tauto), sgn_false (by tauto), one_mul]

lemma lsg_one (y : Site (2 * L)) : lsg y 1 = sgn (hf L (y 1) = 0 ∧ fr (y 0)) := by
  unfold lsg; rw [sgn_false (p := (1 : Fin 4) = 3 ∧ _) (fun a => absurd a.1 (by decide)), mul_one]; exact sgn_congr (by simp)

lemma lsg_three (y : Site (2 * L)) : lsg y 3 = sgn (hf L (y 3) = 0 ∧ fr (y 2)) := by
  unfold lsg; rw [sgn_false (p := (3 : Fin 4) = 1 ∧ _) (fun a => absurd a.1 (by decide)), one_mul]; exact sgn_congr (by simp)

lemma stp_apply (M : ℕ) (i k : Fin 4) : stp M i k = if k = i then 1 else 0 := by
  unfold stp; rw [Pi.single_apply]

lemma lsg_zero (y : Site (2 * L)) : lsg y 0 = 1 := lsg_even y (by decide) (by decide)

lemma lsg_two (y : Site (2 * L)) : lsg y 2 = 1 := lsg_even y (by decide) (by decide)

set_option maxHeartbeats 4000000 in
/-- **The signs of the links along a path in the order `(a, b, c, d)`.** -/
theorem path_lsg (x : Site (2 * L)) {a b c d : Fin 4} (hl : lc a b c d ≠ 0) :
    lsg x a * lsg (x + stp (2 * L) a) b * lsg (x + stp (2 * L) a + stp (2 * L) b) c * lsg (x + stp (2 * L) a + stp (2 * L) b + stp (2 * L) c) d =
      sgn (hf L (x 1) = 0 ∧ fr (x 0 + if idx a b c d 0 < idx a b c d 1 then 1 else 0)) *
        sgn (hf L (x 3) = 0 ∧ fr (x 2 + if idx a b c d 2 < idx a b c d 3 then 1 else 0)) := by
  have hz := lcz_ne hl
  rcases RH.ThickClog.four a with rfl | rfl | rfl | rfl <;> rcases RH.ThickClog.four b with rfl | rfl | rfl | rfl <;>
    rcases RH.ThickClog.four c with rfl | rfl | rfl | rfl <;> rcases RH.ThickClog.four d with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd (by decide +kernel) hz
    | (simp (config := { decide := true }) only [lsg_one, lsg_three, lsg_zero, lsg_two, Pi.add_apply, stp_apply, idx, add_zero, zero_add,
        one_mul, mul_one, if_true, if_false]
       try ring)

lemma idx_ne {a b c d : Fin 4} (hl : lc a b c d ≠ 0) : idx a b c d 0 ≠ idx a b c d 1 ∧ idx a b c d 2 ≠ idx a b c d 3 := by
  have hz := lcz_ne hl
  rcases RH.ThickClog.four a with rfl | rfl | rfl | rfl <;> rcases RH.ThickClog.four b with rfl | rfl | rfl | rfl <;>
    rcases RH.ThickClog.four c with rfl | rfl | rfl | rfl <;> rcases RH.ThickClog.four d with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd (by decide +kernel) hz
    | (unfold idx; decide)

lemma sgn_step (H : Prop) [Decidable H] (z : ZMod (2 * L)) :
    sgn (H ∧ fr (z + 1)) * sgn (H ∧ fr z) = sgn (H ∧ hf L z = 0) := by
  refine sgn_xor ?_
  have := fr_step (L := L) z
  by_cases hH : H <;> simp only [hH, true_and, false_and, iff_self, not_true_eq_false] <;> tauto

/-- **Against the way's, the signs along a path are the twist it picks up below.** -/
theorem sign_eps (x : Site (2 * L)) {a b c d : Fin 4} (hl : lc a b c d ≠ 0) :
    (lsg x 0 * lsg (x + stp (2 * L) 0) 1 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3) *
      (lsg x a * lsg (x + stp (2 * L) a) b * lsg (x + stp (2 * L) a + stp (2 * L) b) c * lsg (x + stp (2 * L) a + stp (2 * L) b + stp (2 * L) c) d) =
    eps (dn x) a b c d := by
  have h0 : lc 0 1 2 3 ≠ 0 := by rw [lc_0123]; norm_num
  rw [path_lsg x h0, path_lsg x hl]
  have i0 : idx 0 1 2 3 0 < idx 0 1 2 3 1 := by decide
  have i2 : idx 0 1 2 3 2 < idx 0 1 2 3 3 := by decide
  rw [if_pos i0, if_pos i2]
  obtain ⟨n01, n23⟩ := idx_ne hl
  have t01 : twBit crossed (dn x) 0 1 = 1 ↔ hf L (x 1) = 0 ∧ hf L (x 0) = 0 := by
    unfold twBit dn; have : crossed (plane 0 1) = 1 := by decide
    rw [this]; split_ifs with h <;> simp_all [and_comm]
  have t23 : twBit crossed (dn x) 2 3 = 1 ↔ hf L (x 3) = 0 ∧ hf L (x 2) = 0 := by
    unfold twBit dn; have : crossed (plane 2 3) = 1 := by decide
    rw [this]; split_ifs with h <;> simp_all [and_comm]
  unfold eps
  have s1 := sgn_step (hf L (x 1) = 0) (x 0)
  have s3 := sgn_step (hf L (x 3) = 0) (x 2)
  rw [sgn_congr t01, sgn_congr t23, ← s1, ← s3]
  have q1 : sgn (hf L (x 1) = 0 ∧ fr (x 0 + 1)) * sgn (hf L (x 1) = 0 ∧ fr (x 0 + 1)) = 1 := sgn_sq _
  have q3 : sgn (hf L (x 3) = 0 ∧ fr (x 2 + 1)) * sgn (hf L (x 3) = 0 ∧ fr (x 2 + 1)) = 1 := sgn_sq _
  set A1 := sgn (hf L (x 1) = 0 ∧ fr (x 0 + 1))
  set A3 := sgn (hf L (x 3) = 0 ∧ fr (x 2 + 1))
  set B1 := sgn (hf L (x 1) = 0 ∧ fr (x 0))
  set B3 := sgn (hf L (x 3) = 0 ∧ fr (x 2))
  rcases lt_or_gt_of_ne n01 with c01 | c01 <;> rcases lt_or_gt_of_ne n23 with c23 | c23
  · rw [if_pos c01, if_pos c23, if_neg (by omega), if_neg (by omega)]
    linear_combination A3 * A3 * q1 + q3
  · rw [if_pos c01, if_neg (by omega), if_neg (by omega), if_pos c23, add_zero]
    linear_combination A3 * B3 * q1
  · rw [if_neg (by omega), if_pos c23, if_pos c01, if_neg (by omega), add_zero]
    linear_combination A1 * B1 * q3
  · rw [if_neg (by omega), if_neg (by omega), if_pos c01, if_pos c23, add_zero, add_zero]
    ring

/-! ## A face and a way of the double -/

lemma dn_add (x : Site (2 * L)) (μ : Fin 4) : dn (x + stp (2 * L) μ) = dn x + stp L μ := dn_step x μ

lemma key_sign (x : Site (2 * L)) (a b : Fin 4) :
    lsg x b * lsg (x + stp (2 * L) b) a = (lsg x a * lsg (x + stp (2 * L) a) b) * sgn (twC L (dn x) a b = 1) := by
  have sq : (lsg x a * lsg (x + stp (2 * L) a) b) * (lsg x a * lsg (x + stp (2 * L) a) b) = 1 := by
    rw [mul_mul_mul_comm, lsg_sq, lsg_sq, one_mul]
  rcases lt_trichotomy a b with h | rfl | h
  · have hf := lsg_face x h
    have ht : twC L (dn x) a b = twBit crossed (dn x) a b := if_neg (ne_of_lt h)
    rw [ht, ← hf]
    linear_combination (-(lsg x b * lsg (x + stp (2 * L) b) a)) * sq
  · have : twC L (dn x) a a = 0 := if_pos rfl
    rw [this, sgn_false (by decide), mul_one]
  · have hf := lsg_face x h
    have ht : twC L (dn x) a b = twBit crossed (dn x) b a := by unfold twC; rw [if_neg (ne_of_gt h), twBit_symm]
    rw [ht, ← hf]
    linear_combination (-(lsg x b * lsg (x + stp (2 * L) b) a)) * sq

/-- **A face of the double is the signed face below, up to the signs of its links.** -/
theorem lift_curl (u : LatticeConfig 2 L) (x : Site (2 * L)) (a b : Fin 4) :
    curl (stp (2 * L)) (lift u) a b x = (lsg x a * lsg (x + stp (2 * L) a) b) • curlS (stp L) u (twC L) a b (dn x) := by
  unfold curl lift curlS path
  rw [dn_add, dn_add, qt_cs, qt_mul, qt_mul, smul_mul_smul_comm, smul_mul_smul_comm, key_sign x a b, smul_sub, smul_smul]

/-- **A way of the double is the way below, up to the signs of its links.** -/
theorem lift_way (u : LatticeConfig 2 L) (x : Site (2 * L)) :
    way (stp (2 * L)) (lift u) x = (lsg x 0 * lsg (x + stp (2 * L) 0) 1 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 *
      lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3) • wayS (stp L) u (dn x) := by
  unfold way word lift wayS
  simp only [dn_add, qt_mul, smul_mul_smul_comm]

lemma inv_sgn_smul {r : ℝ} (hr : r * r = 1) {q : Q} (hq : q ≠ 0) : (r • q)⁻¹ = r • q⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [smul_mul_smul_comm, hr, one_smul, mul_inv_cancel₀ hq]

lemma wayS_ne (u : LatticeConfig 2 L) (y : LatticeSite L) : wayS (stp L) u y ≠ 0 := by
  intro h; have := wayS_unit (stp L) u y; rw [h, norm_zero] at this; norm_num at this

lemma way_sign_sq (x : Site (2 * L)) :
    (lsg x 0 * lsg (x + stp (2 * L) 0) 1 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3) *
      (lsg x 0 * lsg (x + stp (2 * L) 0) 1 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3) = 1 := by
  have := lsg_sq x 0; have := lsg_sq (x + stp (2 * L) 0) 1; have := lsg_sq (x + stp (2 * L) 0 + stp (2 * L) 1) 2
  have := lsg_sq (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3
  linear_combination (lsg (x + stp (2 * L) 0) 1 * lsg (x + stp (2 * L) 0) 1 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 *
    lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3 *
    lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3) * (lsg_sq x 0) +
    (lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3 *
    lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3) * (lsg_sq (x + stp (2 * L) 0) 1) +
    (lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3) *
    (lsg_sq (x + stp (2 * L) 0 + stp (2 * L) 1) 2) + lsg_sq (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3

/-- **The charge on the double is sixteen times the charge with signed faces.** -/
theorem lift_charge (u : LatticeConfig 2 L) : charge (stp (2 * L)) (lift u) = 16 * chargeT u := by
  rw [RH.DiracHands.charge_terms]
  have hx : ∀ x : Site (2 * L), 1 / 4 * S4 (fun a b c d => lc a b c d * ((way (stp (2 * L)) (lift u) x)⁻¹ *
      (curl (stp (2 * L)) (lift u) a b x * curl (stp (2 * L)) (lift u) c d (x + stp (2 * L) a + stp (2 * L) b))).re) =
      (fun y : LatticeSite L => 1 / 4 * S4 fun a b c d => eps y a b c d * lc a b c d *
        ((wayS (stp L) u y)⁻¹ * (curlS (stp L) u (twC L) a b y * curlS (stp L) u (twC L) c d (y + stp L a + stp L b))).re) (dn x) := by
    intro x
    simp only
    congr 1
    refine S4_congr fun a b c d => ?_
    by_cases hl : lc a b c d = 0
    · rw [hl]; ring
    rw [lift_way, lift_curl, lift_curl]
    simp only [dn_add]
    rw [inv_sgn_smul (way_sign_sq x) (wayS_ne u (dn x))]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Quaternion.re_smul, smul_eq_mul, ← sign_eps x hl]
    ring
  rw [sum_congr rfl fun x _ => hx x]
  exact (dn_sum (L := L) (fun y : LatticeSite L => 1 / 4 * S4 fun a b c d => eps y a b c d * lc a b c d *
    ((wayS (stp L) u y)⁻¹ * (curlS (stp L) u (twC L) a b y * curlS (stp L) u (twC L) c d (y + stp L a + stp L b))).re)).trans rfl

/-- **The defect of one hand on the double is sixteen times the defect with signed faces.** -/
theorem lift_hand (σ : ℝ) (u : LatticeConfig 2 L) : RH.DiracHands.hand (stp (2 * L)) σ (lift u) = 16 * handT σ u := by
  unfold RH.DiracHands.hand
  have hx : ∀ x : Site (2 * L), 1 / 4 * S4 (fun a b c d => |lc a b c d| * (‖curl (stp (2 * L)) (lift u) a b x - (σ * lc a b c d) •
      (way (stp (2 * L)) (lift u) x * star (curl (stp (2 * L)) (lift u) c d (x + stp (2 * L) a + stp (2 * L) b)))‖ ^ 2 / 2)) =
      (fun y : LatticeSite L => 1 / 4 * S4 fun a b c d => |lc a b c d| * (‖curlS (stp L) u (twC L) a b y -
        (σ * eps y a b c d * lc a b c d) • (wayS (stp L) u y * star (curlS (stp L) u (twC L) c d (y + stp L a + stp L b)))‖ ^ 2 / 2)) (dn x) := by
    intro x
    simp only
    congr 1
    refine S4_congr fun a b c d => ?_
    by_cases hl : lc a b c d = 0
    · rw [hl]; simp
    set s1 := lsg x a * lsg (x + stp (2 * L) a) b
    set sw := lsg x 0 * lsg (x + stp (2 * L) 0) 1 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1) 2 * lsg (x + stp (2 * L) 0 + stp (2 * L) 1 + stp (2 * L) 2) 3
    set s3 := lsg (x + stp (2 * L) a + stp (2 * L) b) c * lsg (x + stp (2 * L) a + stp (2 * L) b + stp (2 * L) c) d
    have h1 : s1 * s1 = 1 := by rw [mul_mul_mul_comm, lsg_sq, lsg_sq, one_mul]
    have hs : sw * (s1 * s3) = eps (dn x) a b c d := by rw [← sign_eps x hl]; ring
    have ha : |s1| = 1 := by rw [abs_mul, lsg_abs, lsg_abs, one_mul]
    have hn : ‖curl (stp (2 * L)) (lift u) a b x - (σ * lc a b c d) • (way (stp (2 * L)) (lift u) x *
        star (curl (stp (2 * L)) (lift u) c d (x + stp (2 * L) a + stp (2 * L) b)))‖ =
        ‖curlS (stp L) u (twC L) a b (dn x) - (σ * eps (dn x) a b c d * lc a b c d) • (wayS (stp L) u (dn x) *
        star (curlS (stp L) u (twC L) c d (dn x + stp L a + stp L b)))‖ := by
      rw [lift_way, lift_curl, lift_curl]
      simp only [dn_add]
      rw [Quaternion.star_smul, smul_mul_smul_comm, smul_smul]
      have e : σ * lc a b c d * (sw * s3) = s1 * (σ * eps (dn x) a b c d * lc a b c d) := by
        rw [← hs]; linear_combination (-(σ * lc a b c d * (sw * s3))) * h1
      rw [e, show (s1 * (σ * eps (dn x) a b c d * lc a b c d)) • (wayS (stp L) u (dn x) * star (curlS (stp L) u (twC L) c d (dn x + stp L a + stp L b))) =
        s1 • ((σ * eps (dn x) a b c d * lc a b c d) • (wayS (stp L) u (dn x) * star (curlS (stp L) u (twC L) c d (dn x + stp L a + stp L b)))) from
        (smul_smul _ _ _).symm, ← smul_sub, norm_smul, Real.norm_eq_abs, ha, one_mul]
    rw [hn]
  rw [sum_congr rfl fun x _ => hx x]
  exact (dn_sum (L := L) (fun y : LatticeSite L => 1 / 4 * S4 fun a b c d => |lc a b c d| * (‖curlS (stp L) u (twC L) a b y -
    (σ * eps y a b c d * lc a b c d) • (wayS (stp L) u y * star (curlS (stp L) u (twC L) c d (y + stp L a + stp L b)))‖ ^ 2 / 2))).trans rfl

/-- **The energy on the double is sixteen times the energy with signed faces.** -/
theorem lift_enS (u : LatticeConfig 2 L) : en (stp (2 * L)) (lift u) = 16 * enS (stp L) (twC L) u := by
  rw [lift_en, enS_twisted]; ring

end RH.HandJoin

end

#print axioms RH.HandJoin.handsT_le
#print axioms RH.HandJoin.sign_eps
#print axioms RH.HandJoin.lift_charge
#print axioms RH.HandJoin.lift_hand
#print axioms RH.HandJoin.lift_enS
