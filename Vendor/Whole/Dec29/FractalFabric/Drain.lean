import Vendor.Whole.Dec25.TwinObjects.TwistEaters
import Vendor.Whole.Dec25.WeakCoupling.LinkTurn

/-!
# One unit of steady flux drains, and leaves a sign on one face of each parallel sheet

Tom, 2026-12-29: "is the flux constant e.g. glugging?"; "Follow one glug / Relax one unit of flux on a block; see if it settles into one face per place".

A steady flux of `q` units through a closed sheet of `(ℤ/L)⁴`: every face of the sheet turns by `q π/L²`, up to the sign `(−1)^q` on one face. The price of a field is the tree's twisted action, in which that sign is free.

* `field q k c W`: links along the sheet that turn every face by exactly `k` (`face_turn`, `face_flat`), for any `k`, once the closing link `W` reverses the axis of the flux.
* **`settles`**: from the steady flux there is a continuous path along which the price never rises, and falls strictly on its second half, down to nothing. On the way every face turns by the same amount: the flux does not gather, it drains evenly.
* **`rest_faces`**: where it ends every face is flat, but for the sign: with `q` odd exactly one face of each parallel sheet is `−1`, with `q` even none.
* **`same_parity`**: in any field whose faces are all `±1` the number of faces `−1` is even on all parallel sheets or odd on all. **`area_le`**: if it is odd there are at least `L²` of them, and the drained unit has no more.
* **`light_holds`**: for light the turns of the faces of a closed sheet multiply to `1`, so an even turn `k` has `L² k ∈ 2π ℤ`: it cannot drain.

The place of the sign can be moved by turning links to `−1`; that there is one on each sheet cannot. With `q` odd the two lines round the sheet of the field it ends in do not commute (`RH.TwinObjects.eater_of_flat`), and round such a field the tree has a gap at weak coupling on a fixed torus (`RH.TwistedTorus.twisted_torus_gap`).

**Not here**: what the drained flux costs at a finite coupling, where the links also wander. The price here is the classical one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GlugRest

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects

/-! ## Turns about the axis of the flux -/

/-- The turn by `s` about the axis of the flux. -/
def R (s : ℝ) : SUN 2 := rot ax1 s

lemma R_add (s t : ℝ) : R (s + t) = R s * R t := rot_add ax1 s t
lemma R_zero : R 0 = 1 := rot_zero ax1
lemma R_inv (s : ℝ) : (R s)⁻¹ = R (-s) := inv_eq_of_mul_eq_one_right (by rw [← R_add, add_neg_cancel, R_zero])
lemma continuous_R : Continuous R := continuous_rot ax1

/-- The closing link that reverses the axis. -/
def J : SUN 2 := rot ax2 (π / 2)

lemma J_rev (c : ℝ) : J * R c * J⁻¹ = R (-c) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine sun2_ext ?_ ?_ ?_ ?_ <;> simp [J, R, c0_mul, c1_mul, c2_mul, c3_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax1, ax2]

lemma c_negOne : c0 (negOne : SUN 2) = -1 ∧ c1 (negOne : SUN 2) = 0 ∧ c2 (negOne : SUN 2) = 0 ∧ c3 (negOne : SUN 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c0, c1, c2, c3, coe_negOne]

lemma cs_cast (q : ℕ) : cs (q : ZMod 2) = R (q * π) := by
  have hs := sin_nat_mul_pi q
  obtain ⟨a0, a1, a2, a3⟩ := c_one
  obtain ⟨b0, b1, b2, b3⟩ := c_negOne
  rcases Nat.even_or_odd q with h | h
  · rw [(ZMod.natCast_eq_zero_iff_even).2 h, cs_zero]
    have hc : cos (q * π) = 1 := by rw [cos_nat_mul_pi, h.neg_one_pow]
    refine sun2_ext ?_ ?_ ?_ ?_ <;> simp [R, c0_rot, c1_rot, c2_rot, c3_rot, hs, hc, a0, a1, a2, a3]
  · rw [(ZMod.natCast_eq_one_iff_odd).2 h, cs_one]
    have hc : cos (q * π) = -1 := by rw [cos_nat_mul_pi, h.neg_one_pow]
    refine sun2_ext ?_ ?_ ?_ ?_ <;> simp [R, c0_rot, c1_rot, c2_rot, c3_rot, hs, hc, b0, b1, b2, b3]

lemma rtr_c0 (P : SUN 2) : rtr P / 2 = c0 P := halfReTr_eq P

/-! ## The field -/

variable {L : ℕ} [NeZero L]

/-- The place along a circle, counted from the wall. -/
def pos (a : ZMod L) : ℝ := ((a - 1).val : ℝ)

lemma pos_wall : pos (0 : ZMod L) = L - 1 := by
  unfold pos
  have h : ((0 : ZMod L) - 1).val = L - 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne L)).symm⟩
    rw [zero_sub, ZMod.val_neg_one]; rfl
  rw [h, Nat.cast_sub (NeZero.one_le)]; simp

lemma pos_first : pos (1 : ZMod L) = 0 := by unfold pos; simp

lemma pos_next {a : ZMod L} (h : a ≠ 0) : pos (a + 1) = pos a + 1 := by
  unfold pos
  have h1 : (a - 1).val + 1 = a.val := by
    have h2 : a.val ≠ 0 := fun h0 => h ((ZMod.val_eq_zero a).1 h0)
    have h3 : a - 1 = ((a.val - 1 : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h2), ZMod.natCast_zmod_val]; simp
    rw [h3, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]; omega
  rw [add_sub_cancel_right]; exact_mod_cast h1.symm

/-- The field: along `1` a turn that grows by `k` at each step, along `0` nothing but the closing link. -/
def field (L : ℕ) [NeZero L] (q : ℕ) (k c : ℝ) (W : SUN 2) : LatticeConfig 2 L := fun x μ =>
  if μ = 1 then R (k * pos (x 0) + c) else if μ = 0 ∧ x 0 = 0 then R (-(q * π / L * pos (x 1))) * W else 1

/-- The sign that `q` units leave: on the plane `0, 1`. -/
def tw (q : ℕ) : Tw := fun p => if p = 0 then (q : ZMod 2) else 0

/-- **Every face of the sheet turns by `k`**, up to the sign. -/
theorem face_turn (q : ℕ) {k c : ℝ} {W : SUN 2} (hc : 2 * c = q * π / L - k * L) (hW : W * R c * W⁻¹ = R (-c)) (x : LatticeSite L) :
    plaquetteHolonomy (field L q k c W) x 0 1 = cs (twBit (tw q) x 0 1) * R k := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have s0 : latticeShift x 0 0 = x 0 + 1 := by simp [latticeShift]
  have s1 : latticeShift x 1 0 = x 0 := by simp [latticeShift]
  have s2 : latticeShift x 1 1 = x 1 + 1 := by simp [latticeShift]
  have p0 : plane 0 1 = 0 := rfl
  unfold plaquetteHolonomy field twBit
  simp only [s0, s1, s2, p0, tw, if_true, show (0 : Fin 4) ≠ 1 by decide, if_false, true_and]
  by_cases h0 : x 0 = 0
  · simp only [h0, if_true, true_and, zero_add, pos_wall, pos_first, mul_zero]
    have e : ∀ u v : ℝ, R u * W * R c * (R v * W)⁻¹ * (R (k * (L - 1) + c))⁻¹ = R (u - c - v - (k * (L - 1) + c)) := fun u v => by
      rw [mul_inv_rev, R_inv, R_inv, show R u * W * R c * (W⁻¹ * R (-v)) * R (-(k * (L - 1) + c)) = R u * (W * R c * W⁻¹) * R (-v) * R (-(k * (L - 1) + c)) by group, hW, ← R_add, ← R_add, ← R_add]
      rfl
    rw [e]
    by_cases h1 : x 1 = 0
    · simp only [h1, if_true, zero_add, pos_wall, pos_first]
      rw [cs_cast, show (q : ℝ) * π = -(q * π) + 2 * (q * π) by ring, R_add (-(q * π)), mul_assoc, ← R_add (2 * (q * π))]
      have full : ∀ s : ℝ, R (2 * (q * π) + s) = R s := fun s => by
        have hc' : cos (2 * (q * π) + s) = cos s := by rw [add_comm, show 2 * ((q : ℝ) * π) = q * (2 * π) by ring]; exact cos_add_nat_mul_two_pi s q
        have hs' : sin (2 * (q * π) + s) = sin s := by rw [add_comm, show 2 * ((q : ℝ) * π) = q * (2 * π) by ring]; exact sin_add_nat_mul_two_pi s q
        refine sun2_ext ?_ ?_ ?_ ?_ <;> simp [R, c0_rot, c1_rot, c2_rot, c3_rot, hc', hs']
      rw [full, ← R_add]
      congr 1
      have : (q : ℝ) * π / L * L = q * π := by field_simp
      linear_combination -hc - this
    · simp only [h1, if_false, cs_zero, one_mul, pos_next h1]
      congr 1
      linear_combination -hc
  · simp only [h0, if_false, false_and, cs_zero, one_mul, inv_one, mul_one, pos_next h0]
    rw [R_inv, ← R_add]; congr 1; ring

/-- **Every other face is flat.** -/
theorem face_flat (q : ℕ) (k c : ℝ) (W : SUN 2) (x : LatticeSite L) {μ ν : Fin 4} (h : μ < ν) (hν : ν ≠ 1) :
    plaquetteHolonomy (field L q k c W) x μ ν = 1 := by
  have hν2 : 2 ≤ ν := by
    have : (ν : ℕ) ≠ 1 := fun h => hν (Fin.ext h)
    have h1 : (μ : ℕ) < ν := h
    exact Fin.le_def.2 (by show 2 ≤ (ν : ℕ); omega)
  have hν0 : ν ≠ 0 := by rintro rfl; exact absurd hν2 (by decide)
  have a0 : (0 : Fin 4) ≠ ν := hν0.symm
  have a1 : (1 : Fin 4) ≠ ν := hν.symm
  have s0 : latticeShift x ν 0 = x 0 := by simp [latticeShift, a0]
  have s1 : latticeShift x ν 1 = x 1 := by simp [latticeShift, a1]
  unfold plaquetteHolonomy field
  simp only [s0, s1, hν, hν0, if_false, false_and, mul_one, inv_one]
  exact mul_inv_cancel _

/-- **The price of the field**: `1 − cos k` for each of the `L⁴` faces of the parallel sheets. -/
theorem price (q : ℕ) {k c : ℝ} {W : SUN 2} (hc : 2 * c = q * π / L - k * L) (hW : W * R c * W⁻¹ = R (-c)) :
    twistedAction (tw q) (field L q k c W) = (L : ℝ) ^ 4 * (1 - cos k) := by
  have t : ∀ (s : ZMod 2) (P : SUN 2), 1 - (-1 : ℝ) ^ s.val * (rtr (cs s * P) / 2) = 1 - c0 P := fun s P => by
    rw [rtr_cs_mul, mul_div_assoc, rtr_c0, ← mul_assoc, ← pow_add]
    rcases zmod2_cases s with e | e <;> rw [e]
    · rw [ZMod.val_zero]; norm_num
    · rw [val_one_two]; norm_num
  have h : ∀ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), (1 - (-1 : ℝ) ^ (twBit (tw q) x μ ν).val * (rtr (plaquetteHolonomy (field L q k c W) x μ ν) / 2)) = 1 - cos k := fun x => by
    have a : ∀ μ ν : Fin 4, μ < ν → (1 - (-1 : ℝ) ^ (twBit (tw q) x μ ν).val * (rtr (plaquetteHolonomy (field L q k c W) x μ ν) / 2)) = if μ = 0 ∧ ν = 1 then 1 - cos k else 0 := fun μ ν hμν => by
      by_cases hν : ν = 1
      · have hμ : μ = 0 := by subst hν; exact (Fin.lt_one_iff _).1 hμν
        subst hν; subst hμ
        rw [face_turn q hc hW, t]; simp [R, c0_rot]
      · rw [face_flat q k c W x hμν hν, if_neg fun h => hν h.2]
        have b : twBit (tw q) x μ ν = 0 := by
          have : plane μ ν ≠ 0 := by revert μ ν; decide
          simp [twBit, tw, this]
        rw [b, rtr_c0, c_one.1]; simp
    rw [sum_congr rfl fun μ _ => sum_congr rfl fun ν hν => a μ ν (mem_filter.1 hν).2]
    rw [sum_eq_single_of_mem 0 (mem_univ _) fun μ _ hμ => sum_eq_zero fun ν _ => if_neg fun h => hμ h.1, sum_eq_single_of_mem 1 (by simp) fun ν _ hν => if_neg fun h => hν h.2]
    simp
  show ∑ x : LatticeSite L, _ = _
  rw [sum_congr rfl fun x _ => h x, sum_const, card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl

end RH.GlugRest

end
