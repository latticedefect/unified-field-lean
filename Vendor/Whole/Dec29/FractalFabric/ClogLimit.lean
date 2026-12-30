import Vendor.Whole.Dec29.FractalFabric.Cut
import Vendor.Whole.Dec29.FractalFabric.ClogCost

/-!
# The cheapest clog tends to `π²` as the block thickens

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens", and "at one point it won't be smooth anymore at bedrock".

Two crossed units on a block of side `L`. `Clog.lean` and `ClogCost.lean` have the least cost between `2` and `π²` at every `L`. Here is the limit.

* `lift`, `lift_crossed`, `lift_en`: a field of `SU(2)` with two crossed units, drawn on the double of the block, where the faces carry no signs; it costs sixteen times as much there.
* **`clog_low`**: for every `ε > 0`, on every block from some size on, every field with two crossed units costs at least `π² − ε`.
* **`clog_limit`**: so the least cost tends to `π²`.
* **`clog_rate`**: and the partition function of the clog is at most `e^{−(π² − ε)β}`, at every coupling, on every block from that size on.

How it goes. A cheapest field on a large block is calm (`calm`): its curl is spread over the block. Cut along a slice it is a loop, with a turn (`pth_loop`); the turn changes sign half way round, so it passes through real part `0` on a layer, and there it has an axis. Pushed to `±1` off the layer, it hardly changes the charge (`loop_charge`). Then the charge is a flux through the layer, and that flux is an odd number of half turns (`odd_flux`), because the one unit goes through the layer and the other makes the layer cross every row an odd number of times. The charge is at most twice the cost (`charge_le`), and an odd multiple of `2π²` is never less than `2π²`.

**Not here**: the size from which it holds, which comes from the fact that the least cost cannot rise for ever; the rate of the approach; blocks with sides in other proportions. On a few steps the clog is a few flips and costs less.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Real StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.GlugRest RH.Clog Filter Topology

/-! ## `SU(2)` as unit quaternions -/

/-- An element as a quaternion. -/
def qt (X : SUN 2) : Q := ⟨c0 X, c1 X, c3 X, c2 X⟩

lemma qt_mul (X Y : SUN 2) : qt (X * Y) = qt X * qt Y := by
  ext
  · show c0 (X * Y) = (qt X * qt Y).re; rw [c0_mul, Quaternion.re_mul]; show _ = c0 X * c0 Y - c1 X * c1 Y - c3 X * c3 Y - c2 X * c2 Y; ring
  · show c1 (X * Y) = (qt X * qt Y).imI; rw [c1_mul, Quaternion.imI_mul]; show _ = c0 X * c1 Y + c1 X * c0 Y + c3 X * c2 Y - c2 X * c3 Y; ring
  · show c3 (X * Y) = (qt X * qt Y).imJ; rw [c3_mul, Quaternion.imJ_mul]; show _ = c0 X * c3 Y - c1 X * c2 Y + c3 X * c0 Y + c2 X * c1 Y; ring
  · show c2 (X * Y) = (qt X * qt Y).imK; rw [c2_mul, Quaternion.imK_mul]; show _ = c0 X * c2 Y + c1 X * c3 Y - c3 X * c1 Y + c2 X * c0 Y; ring

lemma nsq (q : Q) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

lemma qt_unit (X : SUN 2) : ‖qt X‖ = 1 := by
  have h : ‖qt X‖ ^ 2 = 1 := by rw [nsq]; show c0 X ^ 2 + c1 X ^ 2 + c3 X ^ 2 + c2 X ^ 2 = 1; linarith [sum_sq X]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma qt_far (X Y : SUN 2) : ‖qt X - qt Y‖ ^ 2 = far X Y ^ 2 := by
  rw [far_sq, c0_div, nsq]
  show (c0 X - c0 Y) ^ 2 + (c1 X - c1 Y) ^ 2 + (c3 X - c3 Y) ^ 2 + (c2 X - c2 Y) ^ 2 = _
  linear_combination sum_sq X + sum_sq Y

lemma qt_cs (s : ZMod 2) (Y : SUN 2) : qt (cs s * Y) = sgn (s = 1) • qt Y := by
  have h1 : cs 1 = R π := by have := cs_cast 1; simpa using this
  have h2 : qt (R π) = -1 := by
    ext
    · show c0 (R π) = -1; simp [R, c0_rot]
    · show c1 (R π) = -0; simp [R, c1_rot]
    · show c3 (R π) = -0; simp [R, c3_rot]
    · show c2 (R π) = -0; simp [R, c2_rot]
  rcases zmod2_cases s with h | h <;> rw [h]
  · rw [cs_zero, one_mul, sgn_false (by decide), one_smul]
  · rw [h1, qt_mul, h2, show sgn ((1 : ZMod 2) = 1) = -1 from if_pos rfl]; simp

/-! ## The double of the block -/

section lift

variable {L : ℕ} [NeZero L]

/-- The place on the block below. -/
def dn (x : Site (2 * L)) : LatticeSite L := fun i => hf L (x i)

/-- The second half of the circle, one step on. -/
def fr (z : ZMod (2 * L)) : Prop := ¬ (1 ≤ z.val ∧ z.val ≤ L)

instance (z : ZMod (2 * L)) : Decidable (fr z) := inferInstanceAs (Decidable (¬ _))

/-- The signs that take the signs off the faces. -/
def lsg (x : Site (2 * L)) (μ : Fin 4) : ℝ := sgn (μ = 1 ∧ hf L (x 1) = 0 ∧ fr (x 0)) * sgn (μ = 3 ∧ hf L (x 3) = 0 ∧ fr (x 2))

/-- **A field of `SU(2)`, drawn on the double of the block.** -/
def lift (u : LatticeConfig 2 L) : Site (2 * L) → Fin 4 → Q := fun x μ => lsg x μ • qt (u (dn x) μ)

lemma fr_half (z : ZMod (2 * L)) : fr (z + (L : ZMod (2 * L))) ↔ ¬ fr z := by
  have hv := ZMod.val_lt z
  have hL := NeZero.pos L
  unfold fr
  rw [val_half hL, mul_one]
  split_ifs <;> constructor <;> intro h <;> omega

lemma sgn_xor {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h : ¬ (p ↔ q) ↔ r) : sgn p * sgn q = sgn r := by
  unfold sgn; by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all

lemma hf_half (z : ZMod (2 * L)) : hf L (z + (L : ZMod (2 * L))) = hf L z := by rw [map_add, map_natCast, ZMod.natCast_self, add_zero]

lemma lsg_sq (x : Site (2 * L)) (μ : Fin 4) : lsg x μ * lsg x μ = 1 := by
  unfold lsg; rw [mul_mul_mul_comm, sgn_sq, sgn_sq, one_mul]

lemma lsg_abs (x : Site (2 * L)) (μ : Fin 4) : |lsg x μ| = 1 := by unfold lsg; rw [abs_mul, sgn_abs, sgn_abs, one_mul]

lemma add_half (x : Site (2 * L)) (ν i : Fin 4) : (x + L • stp (2 * L) ν) i = if i = ν then x i + (L : ZMod (2 * L)) else x i := by
  rw [Pi.add_apply, nstp]; split_ifs <;> simp

lemma dn_half (x : Site (2 * L)) (ν : Fin 4) : dn (x + L • stp (2 * L) ν) = dn x := by
  funext i; unfold dn; rw [add_half]; split_ifs
  · exact hf_half _
  · rfl

lemma lsg_half (x : Site (2 * L)) (ν μ : Fin 4) : lsg (x + L • stp (2 * L) ν) μ = dk 0 0 ν μ x * lsg x μ := by
  have key : lsg (x + L • stp (2 * L) ν) μ * lsg x μ = dk 0 0 ν μ x := by
    unfold lsg
    rw [mul_mul_mul_comm]
    have a1 : sgn (μ = 1 ∧ hf L ((x + L • stp (2 * L) ν) 1) = 0 ∧ fr ((x + L • stp (2 * L) ν) 0)) * sgn (μ = 1 ∧ hf L (x 1) = 0 ∧ fr (x 0)) = sgn (ν = 0 ∧ μ = 1 ∧ hf L (x μ) = 0) := by
      refine sgn_xor ?_
      have e1 : hf L ((x + L • stp (2 * L) ν) 1) = hf L (x 1) := congrFun (dn_half x ν) 1
      rw [e1, add_half]
      by_cases hν : 0 = ν
      · subst hν; rw [if_pos rfl, fr_half]
        constructor
        · intro h
          by_cases hμ : μ = 1
          · subst hμ; exact ⟨rfl, rfl, by tauto⟩
          · exact absurd ⟨fun a => absurd a.1 hμ, fun a => absurd a.1 hμ⟩ h
        · rintro ⟨_, rfl, h2⟩; tauto
      · rw [if_neg hν]
        exact ⟨fun h => absurd Iff.rfl h, fun h => absurd h.1.symm hν⟩
    have a2 : sgn (μ = 3 ∧ hf L ((x + L • stp (2 * L) ν) 3) = 0 ∧ fr ((x + L • stp (2 * L) ν) 2)) * sgn (μ = 3 ∧ hf L (x 3) = 0 ∧ fr (x 2)) = sgn (ν = 2 ∧ μ = 3 ∧ hf L (x μ) = 0) := by
      refine sgn_xor ?_
      have e1 : hf L ((x + L • stp (2 * L) ν) 3) = hf L (x 3) := congrFun (dn_half x ν) 3
      rw [e1, add_half]
      by_cases hν : 2 = ν
      · subst hν; rw [if_pos rfl, fr_half]
        constructor
        · intro h
          by_cases hμ : μ = 3
          · subst hμ; exact ⟨rfl, rfl, by tauto⟩
          · exact absurd ⟨fun a => absurd a.1 hμ, fun a => absurd a.1 hμ⟩ h
        · rintro ⟨_, rfl, h2⟩; tauto
      · rw [if_neg hν]
        exact ⟨fun h => absurd Iff.rfl h, fun h => absurd h.1.symm hν⟩
    rw [a1, a2]
    unfold dk sgn
    by_cases p : ν = 0 ∧ μ = 1 ∧ hf L (x μ) = 0
    · have q : ¬ (ν = 2 ∧ μ = 3 ∧ hf L (x μ) = 0) := by rintro ⟨h1, _⟩; rw [p.1] at h1; exact absurd h1 (by decide)
      simp [p, q]
    · by_cases q : ν = 2 ∧ μ = 3 ∧ hf L (x μ) = 0 <;> simp [p, q]
  rw [← key, mul_assoc, lsg_sq, mul_one]

/-- **The drawing has two crossed units.** -/
theorem lift_crossed (u : LatticeConfig 2 L) : Crossed L 0 0 (lift u) where
  unit x μ := by unfold lift; rw [norm_smul, Real.norm_eq_abs, lsg_abs, qt_unit, one_mul]
  deck ν x μ := by unfold lift; rw [dn_half, lsg_half, smul_smul]

lemma dn_step (x : Site (2 * L)) (μ : Fin 4) : dn (x + stp (2 * L) μ) = latticeShift (dn x) μ := by
  funext i
  unfold dn
  by_cases h : i = μ
  · subst h; simp [stp, latticeShift]
  · rw [stp_ne h]; simp [latticeShift, h]

lemma hf_zero (z : ZMod (2 * L)) : hf L z = 0 ↔ z.val = 0 ∨ z.val = L := by
  have hv := ZMod.val_lt z
  have hL := NeZero.pos L
  have h1 : hf L z = ((z.val : ℕ) : ZMod L) := by conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  rw [h1, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have : k < 2 := by by_contra h; have : L * 2 ≤ L * k := Nat.mul_le_mul_left L (not_lt.1 h); omega
    interval_cases k <;> omega
  · rintro (h | h) <;> rw [h]
    · exact dvd_zero L

lemma fr_step (z : ZMod (2 * L)) : ¬ (fr (z + 1) ↔ fr z) ↔ hf L z = 0 := by
  have hv := ZMod.val_lt z
  have hL := NeZero.pos L
  rw [hf_zero]
  have h3 : z + 1 = ((z.val + 1 : ℕ) : ZMod (2 * L)) := by push_cast; rw [ZMod.natCast_zmod_val]
  have h4 : (z + 1).val = if z.val = 2 * L - 1 then 0 else z.val + 1 := by
    rw [h3, ZMod.val_natCast]
    split_ifs with h5
    · rw [h5, show 2 * L - 1 + 1 = 2 * L by omega, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold fr
  rw [h4]
  split_ifs <;> constructor <;> intro h <;> omega

/-- The signs of the links round a face are the sign of the face below. -/
lemma lsg_face (x : Site (2 * L)) {μ ν : Fin 4} (hμν : μ < ν) : lsg x μ * lsg (x + stp (2 * L) μ) ν * (lsg x ν * lsg (x + stp (2 * L) ν) μ) = sgn (twBit crossed (dn x) μ ν = 1) := by
  have one : ∀ (y : Site (2 * L)) (κ : Fin 4), κ ≠ 1 → κ ≠ 3 → lsg y κ = 1 := fun y κ h1 h3 => by
    unfold lsg; rw [sgn_false (by tauto), sgn_false (by tauto), one_mul]
  have l1 : ∀ y : Site (2 * L), lsg y 1 = sgn (hf L (y 1) = 0 ∧ fr (y 0)) := fun y => by
    unfold lsg; rw [sgn_false (p := (1 : Fin 4) = 3 ∧ _) (fun a => absurd a.1 (by decide)), mul_one]; exact sgn_congr (by simp)
  have l3 : ∀ y : Site (2 * L), lsg y 3 = sgn (hf L (y 3) = 0 ∧ fr (y 2)) := fun y => by
    unfold lsg; rw [sgn_false (p := (3 : Fin 4) = 1 ∧ _) (fun a => absurd a.1 (by decide)), one_mul]; exact sgn_congr (by simp)
  have st1 : ∀ (y : Site (2 * L)) (i : Fin 4), (y + stp (2 * L) i) i = y i + 1 := fun y i => by simp [stp]
  have tw : ∀ i j : Fin 4, twBit crossed (dn x) i j = if hf L (x i) = 0 ∧ hf L (x j) = 0 then crossed (plane i j) else 0 := fun i j => rfl
  have no : ∀ i j : Fin 4, crossed (plane i j) = 0 → sgn (twBit crossed (dn x) i j = 1) = 1 := fun i j hij => by
    rw [tw, hij]; refine sgn_false ?_; split_ifs <;> decide
  have cases : (μ = 0 ∧ ν = 1) ∨ (μ = 2 ∧ ν = 3) ∨ (μ = 0 ∧ ν = 2) ∨ (μ = 0 ∧ ν = 3) ∨ (μ = 1 ∧ ν = 2) ∨ (μ = 1 ∧ ν = 3) := by revert μ ν; decide
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one x 0 (by decide) (by decide), one _ 0 (by decide) (by decide), one_mul, mul_one, l1, l1, st1, stp_ne (by decide), tw, show crossed (plane 0 1) = 1 by decide]
    refine sgn_xor ?_
    have := fr_step (x 0)
    by_cases a : hf L (x 1) = 0
    · by_cases b : hf L (x 0) = 0 <;> simp only [a, b, true_and, and_true, if_true, if_false, and_self] <;> simp <;> tauto
    · simp [a]
  · rw [one x 2 (by decide) (by decide), one _ 2 (by decide) (by decide), one_mul, mul_one, l3, l3, st1, stp_ne (by decide), tw, show crossed (plane 2 3) = 1 by decide]
    refine sgn_xor ?_
    have := fr_step (x 2)
    by_cases a : hf L (x 3) = 0
    · by_cases b : hf L (x 2) = 0 <;> simp only [a, b, true_and, and_true, if_true, if_false, and_self] <;> simp <;> tauto
    · simp [a]
  · rw [no 0 2 (by decide), one x 0 (by decide) (by decide), one _ 2 (by decide) (by decide), one x 2 (by decide) (by decide), one _ 0 (by decide) (by decide)]; norm_num
  · rw [no 0 3 (by decide), one x 0 (by decide) (by decide), one _ 0 (by decide) (by decide), l3, l3, stp_ne (by decide), stp_ne (by decide), one_mul, mul_one, sgn_sq]
  · rw [no 1 2 (by decide), one _ 2 (by decide) (by decide), one x 2 (by decide) (by decide), l1, l1, stp_ne (by decide), stp_ne (by decide), mul_one, one_mul, sgn_sq]
  · rw [no 1 3 (by decide), l1, l1, l3, l3, stp_ne (by decide), stp_ne (by decide), stp_ne (by decide), stp_ne (by decide), mul_mul_mul_comm, mul_comm (sgn (hf L (x 3) = 0 ∧ _)), mul_mul_mul_comm]
    rw [sgn_sq, sgn_sq, one_mul]

/-- One face of the drawing costs what the face below costs. -/
lemma lift_face (u : LatticeConfig 2 L) (x : Site (2 * L)) {μ ν : Fin 4} (hμν : μ < ν) : ‖curl (stp (2 * L)) (lift u) μ ν x‖ ^ 2 = 2 * cost (twBit crossed (dn x) μ ν) (plaquetteHolonomy u (dn x) μ ν) := by
  set b := twBit crossed (dn x) μ ν with hb
  set X := u (dn x) μ * u (latticeShift (dn x) μ) ν with hX
  set Y := u (dn x) ν * u (latticeShift (dn x) ν) μ with hY
  have e1 : curl (stp (2 * L)) (lift u) μ ν x = (lsg x μ * lsg (x + stp (2 * L) μ) ν) • (qt X - qt (cs b * Y)) := by
    have h1 := lsg_face x hμν
    rw [← hb] at h1
    have h2 : lsg x ν * lsg (x + stp (2 * L) ν) μ = lsg x μ * lsg (x + stp (2 * L) μ) ν * sgn (b = 1) := by
      rw [← h1]
      have q1 := lsg_sq x μ
      have q2 := lsg_sq (x + stp (2 * L) μ) ν
      linear_combination (-(lsg x ν * lsg (x + stp (2 * L) ν) μ)) * (q1 * (lsg (x + stp (2 * L) μ) ν * lsg (x + stp (2 * L) μ) ν) + q2)
    unfold curl lift
    rw [dn_step, dn_step, smul_mul_smul_comm, smul_mul_smul_comm, ← qt_mul, ← qt_mul, ← hX, ← hY, qt_cs, smul_sub, smul_smul, h2]
  have e2 : far (plaquetteHolonomy u (dn x) μ ν) (cs b) = far X (cs b * Y) := by
    rw [← far_right Y]
    congr 1
    unfold plaquetteHolonomy
    rw [hX, hY]; group
  rw [e1, norm_smul, Real.norm_eq_abs, abs_mul, lsg_abs, lsg_abs, one_mul, one_mul, qt_far, cost_far, e2]; ring

/-- Every place of the block has sixteen above it. -/
lemma dn_sum (F : LatticeSite L → ℝ) : ∑ x : Site (2 * L), F (dn x) = 16 * ∑ y, F y := by
  have hL := NeZero.pos L
  have inj : Function.Injective fun z : ZMod (2 * L) => (hf L z, decide (z.val < L)) := fun a b h => by
    simp only [Prod.mk.injEq] at h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have h1 : ∀ z : ZMod (2 * L), hf L z = ((z.val : ℕ) : ZMod L) := fun z => by conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    have h2 := h.1
    rw [h1, h1, ZMod.natCast_eq_natCast_iff] at h2
    have h3 : a.val < L ↔ b.val < L := by simpa using h.2
    refine ZMod.val_injective _ ?_
    unfold Nat.ModEq at h2
    by_cases c : a.val < L
    · rwa [Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt (h3.1 c)] at h2
    · have c' : ¬ b.val < L := fun d => c (h3.2 d)
      rw [Nat.mod_eq_sub_mod (not_lt.1 c), Nat.mod_eq_sub_mod (not_lt.1 c'), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      omega
  have bij : Function.Bijective fun z : ZMod (2 * L) => (hf L z, decide (z.val < L)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_bool]; ring
  set e : Site (2 * L) ≃ LatticeSite L × (Fin 4 → Bool) := (Equiv.piCongrRight fun _ => Equiv.ofBijective _ bij).trans (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => ZMod L) fun _ => Bool) with he
  have e1 : ∀ x, dn x = (e x).1 := fun x => rfl
  simp only [e1]
  rw [Equiv.sum_comp e fun p => F p.1, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]; norm_num

/-- **The drawing costs sixty-four times the field**: sixteen places for each, and `en` counts four times. -/
theorem lift_en (u : LatticeConfig 2 L) : en (stp (2 * L)) (lift u) = 64 * twistedAction crossed u := by
  have h1 : ∀ x : Site (2 * L), ∑ μ, ∑ ν, ‖curl (stp (2 * L)) (lift u) μ ν x‖ ^ 2 = 4 * ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), cost (twBit crossed (dn x) μ ν) (plaquetteHolonomy u (dn x) μ ν) := fun x => by
    have e1 : ∀ μ ν : Fin 4, ‖curl (stp (2 * L)) (lift u) μ ν x‖ ^ 2 = (if μ < ν then ‖curl (stp (2 * L)) (lift u) μ ν x‖ ^ 2 else 0) + (if ν < μ then ‖curl (stp (2 * L)) (lift u) ν μ x‖ ^ 2 else 0) := fun μ ν => by
      rcases lt_trichotomy μ ν with h | h | h
      · rw [if_pos h, if_neg h.not_gt, add_zero]
      · subst h; rw [curl_self]; simp
      · rw [if_neg h.not_gt, if_pos h, zero_add, curl_swap, norm_neg]
    have e2 : ∑ μ : Fin 4, ∑ ν : Fin 4, (if ν < μ then ‖curl (stp (2 * L)) (lift u) ν μ x‖ ^ 2 else 0) = ∑ μ : Fin 4, ∑ ν : Fin 4, (if μ < ν then ‖curl (stp (2 * L)) (lift u) μ ν x‖ ^ 2 else 0) := sum_comm
    rw [sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => e1 μ ν]
    simp only [sum_add_distrib]
    rw [e2, ← two_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [mul_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun ν _ => ?_
    split_ifs with h
    · rw [lift_face u x h]; ring
    · simp
  unfold en
  simp only [h1]
  rw [← mul_sum, dn_sum fun y => ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), cost (twBit crossed y μ ν) (plaquetteHolonomy u y μ ν)]
  have e3 : twistedAction crossed u = ∑ y : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), cost (twBit crossed y μ ν) (plaquetteHolonomy u y μ ν) := rfl
  rw [e3]; ring

lemma low_lift (u : LatticeConfig 2 L) : low L ≤ 64 * twistedAction crossed u := by
  rw [← lift_en]; exact low_le ⟨0, 0, lift_crossed u⟩

end lift

/-! ## The limit -/

/-- The least cost of two crossed units on a block of side `L`. -/
def leastClog (L : ℕ) [NeZero L] : ℝ := sInf (Set.range fun U : LatticeConfig 2 L => twistedAction crossed U)

lemma leastClog_le {L : ℕ} [NeZero L] (U : LatticeConfig 2 L) : leastClog L ≤ twistedAction crossed U := csInf_le ⟨2, by rintro _ ⟨V, rfl⟩; exact clog_floor V⟩ ⟨U, rfl⟩

lemma le_leastClog {L : ℕ} [NeZero L] {a : ℝ} (h : ∀ U : LatticeConfig 2 L, a ≤ twistedAction crossed U) : a ≤ leastClog L := le_csInf (Set.range_nonempty _) (by rintro _ ⟨V, rfl⟩; exact h V)

/-- **On every block from some size on, two crossed units cost at least `π² − ε`.** -/
theorem clog_low {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ U : LatticeConfig 2 L, π ^ 2 - ε ≤ twistedAction crossed U := by
  have hπ : 1 ≤ 64 * π ^ 2 := by nlinarith [pi_gt_three]
  have hS : ∀ (L : ℕ) [NeZero L], low L ≤ 64 * π ^ 2 := fun L _ => (low_lift (both L)).trans (by linarith [clog_ceiling (L := L)])
  obtain ⟨C, hC, L₁, _, hcalm⟩ := calm hπ hS fun L _ => ⟨lift (both L), 0, 0, lift_crossed _⟩
  set C' := max C 1 with hC'
  have t0 : Tendsto (fun L : ℕ => root4 C' L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => C' / (L : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C'
    have h2 := (Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0 |>.comp h1
    simpa [root4, Function.comp_def] using h2
  have K0 : 0 < |bigK (64 * π ^ 2) C'| + 1 := by positivity
  obtain ⟨L₂, h2⟩ := (eventually_atTop.1 (t0.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 1500) (64 * ε / (|bigK (64 * π ^ 2) C'| + 1)) by positivity))))
  refine ⟨max (max L₁ 2) L₂, fun L _ hL U => ?_⟩
  have l1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 : 2 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have r := h2 L ((le_max_right _ _).trans hL)
  have r1 := r.le.trans (min_le_left _ _)
  have r2 := r.le.trans (min_le_right _ _)
  rw [le_div_iff₀ K0] at r2
  obtain ⟨V, ⟨w, w', hV⟩, hVe⟩ := exists_least (L := L) (NeZero.pos L) ⟨lift (both L), 0, 0, lift_crossed _⟩
  have h4 := (hcalm L l1 V ⟨w, w', hV⟩ hVe).2
  have hc := cut_bound hV l2 (S := 64 * π ^ 2) (C := C') (by positivity) (hVe.le.trans (hS L)) (le_max_right _ _) (h4.trans (by gcongr; exact le_max_left _ _)) r1
  rw [hVe] at hc
  have h5 := low_lift U
  have h6 : bigK (64 * π ^ 2) C' * root4 C' L ≤ 64 * ε := by
    have h7 : 0 ≤ root4 C' L := Real.sqrt_nonneg _
    calc _ ≤ (|bigK (64 * π ^ 2) C'| + 1) * root4 C' L := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) h7
      _ = root4 C' L * (|bigK (64 * π ^ 2) C'| + 1) := mul_comm _ _
      _ ≤ _ := r2
  linarith

/-- **The cheapest clog tends to `π²` as the block thickens.** -/
theorem clog_limit : Tendsto (fun n : ℕ => leastClog (n + 1)) atTop (𝓝 (π ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, h⟩ := clog_low (half_pos hε)
  refine ⟨L₀, fun n hn => ?_⟩
  have h1 := le_leastClog (h (n + 1) (hn.trans (Nat.le_succ n)))
  have h2 := (leastClog_le (both (n + 1))).trans_lt clog_ceiling
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **At every coupling**: on every block from some size on, the partition function of two crossed units is at most `e^{−(π² − ε)β}`. -/
theorem clog_rate {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ β : ℝ, 0 ≤ β → twistedZ L β crossed ≤ exp (-((π ^ 2 - ε) * β)) := by
  obtain ⟨L₀, h⟩ := clog_low hε
  exact ⟨L₀, fun L _ hL _ hβ => twistedZ_le L (h L hL) hβ⟩

end RH.ClogLimit

end

#print axioms RH.ClogLimit.lift_en
#print axioms RH.ClogLimit.clog_low
#print axioms RH.ClogLimit.clog_limit
#print axioms RH.ClogLimit.clog_rate
