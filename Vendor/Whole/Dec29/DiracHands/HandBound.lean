import Vendor.Whole.Dec29.DiracHands.HandJoin
import Vendor.Whole.Dec29.FractalFabric.ClogCost

/-!
# The defect of one hand of the cheapest clog, bounded

Tom, 2026-12-29: "bound the cheapest clog's one-hand defect".

`HandJoin.lean` put the hand-over on one frame, an `SU(2)` field with signed faces, and charged the defect of one hand relative to the twist
(`RH.HandJoin.hand_over_approx`). Here that defect is bounded, by Bogomolny's inequality in the same frame: the defect of one hand is what the
energy has beyond the charge. `RH.DiracHands.hands_le` is the same inequality for fields with no signs; its proof goes through unchanged.

* `chargeS`, `enS`: the charge and four times the energy of a field with signed faces. **`enS_far`**: the energy is the sum of `far(face, sign)²`.
* **`handsS_le`**: `σ · charge + defect ≤ energy/2`, for `σ = ±1`. **`handS_min_le`**: the smaller defect is at most `energy/2 − |charge|`.
  **`chargeS_le`**: `|charge| ≤ energy/2`.
* For the twisted torus with two crossed units, `RH.Clog.crossed` on `(ℤ/L)⁴` (`twC`: its bits, nothing on the diagonal):
  **`enS_twisted`**: four times the energy is four times the twisted action. **`exists_cheapest`**: a cheapest clog exists.
  **`cheapest_defect`**: it has a hand whose defect is less than `2π² − |charge|` (by `RH.Clog.clog_ceiling`, its action is less than `π²`).

**What it teaches.** The cheapest clog's defect of one hand is the room its price leaves above its charge. It is below `2π²` less the charge, so it
goes to nothing exactly when the charge, read with the twist, climbs to `2π²`: the lower half of `price → π²`, in the frame of the hand-over.

**Not here.** A floor for `|chargeS|` of the cheapest clog. The tree has the floor `16π² − ε` for the charge of the cheapest field on the double of
the block read from a good cut (`RH.ClogLimit.cut_charge`), in the frame with no signs; carrying it to this frame needs the signs of the double on
the ways round each cell, and is not done.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HandJoin

open Finset Quaternion StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP RH.ClogLimit RH.Clog RH.ClogString RH.ThickClog RH.TwinObjects RH.GlugRest

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A)

/-! ## Bogomolny's inequality with signed faces -/

/-- The charge of a field with signed faces. -/
def chargeS (tw : A → Fin 4 → Fin 4 → ZMod 2) (V : A → Fin 4 → G) : ℝ :=
  ∑ x, 1 / 4 * S4 fun a b c d => lc a b c d * ((wayS e V x)⁻¹ * (curlS e V tw a b x * curlS e V tw c d (x + e a + e b))).re

/-- Four times the energy of a field with signed faces. -/
def enS (tw : A → Fin 4 → Fin 4 → ZMod 2) (V : A → Fin 4 → G) : ℝ := ∑ x, ∑ μ, ∑ ν, ‖curlS e V tw μ ν x‖ ^ 2

/-- **The energy is the sum of the faces' squared distances from their signs.** -/
theorem enS_far (tw : A → Fin 4 → Fin 4 → ZMod 2) (V : A → Fin 4 → G) :
    enS e tw V = ∑ x, ∑ μ, ∑ ν, far (plaqA e V x μ ν) (cs (tw x μ ν)) ^ 2 := by
  unfold enS; simp only [norm_curlS]

lemma halfS_le (tw : A → Fin 4 → Fin 4 → ZMod 2) (V : A → Fin 4 → G) :
    ∑ x, 1 / 4 * S4 (fun a b k d => |lc a b k d| * (‖curlS e V tw a b x‖ ^ 2 / 2 + ‖curlS e V tw k d (x + e a + e b)‖ ^ 2 / 2)) ≤ enS e tw V / 2 := by
  set c : Fin 4 → Fin 4 → A → ℝ := fun a b x => ‖curlS e V tw a b x‖ with hc
  set E : Fin 4 → Fin 4 → ℝ := fun a b => ∑ x, c a b x ^ 2 with hE
  have hE0 : ∀ a b, 0 ≤ E a b := fun a b => sum_nonneg fun x _ => sq_nonneg _
  have h2 : ∑ x, 1 / 4 * S4 (fun a b k d => |lc a b k d| * (c a b x ^ 2 / 2 + c k d (x + e a + e b) ^ 2 / 2)) =
      1 / 4 * S4 fun a b k d => |lc a b k d| * (E a b / 2 + E k d / 2) := by
    rw [← mul_sum, S4_sum]
    congr 1
    refine S4_congr fun a b k d => ?_
    rw [← mul_sum, sum_add_distrib, ← sum_div, ← sum_div]
    simp only [add_assoc]
    rw [shift_sum (fun x => c k d x ^ 2)]
  have h3 : S4 (fun a b k d => |lc a b k d| * E a b) ≤ 2 * ∑ a, ∑ b, E a b := by
    unfold S4
    rw [mul_sum]; refine sum_le_sum fun a _ => ?_
    rw [mul_sum]; refine sum_le_sum fun b _ => ?_
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (lc_count a b) (hE0 a b)
  have h4 : S4 (fun a b k d => |lc a b k d| * E k d) = S4 fun a b k d => |lc a b k d| * E a b := by
    rw [← S4_pair fun a b k d => |lc a b k d| * E a b]
    exact S4_congr fun a b k d => by rw [lc_pair]
  have h5 : S4 (fun a b k d => |lc a b k d| * (E a b / 2 + E k d / 2)) = S4 fun a b k d => |lc a b k d| * E a b := by
    have : S4 (fun a b k d => |lc a b k d| * (E a b / 2 + E k d / 2)) =
        1 / 2 * S4 (fun a b k d => |lc a b k d| * E a b) + 1 / 2 * S4 (fun a b k d => |lc a b k d| * E k d) := by
      unfold S4; simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun d _ => by ring
    rw [this, h4]; ring
  have h6 : ∑ a, ∑ b, E a b = enS e tw V := by
    unfold enS; symm; rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
  show ∑ x, 1 / 4 * S4 (fun a b k d => |lc a b k d| * (c a b x ^ 2 / 2 + c k d (x + e a + e b) ^ 2 / 2)) ≤ enS e tw V / 2
  rw [h2, h5]
  linarith

/-- **Bogomolny's inequality with signed faces**: `σ · charge + defect ≤ energy/2`. -/
theorem handsS_le (tw : A → Fin 4 → Fin 4 → ZMod 2) (V : A → Fin 4 → G) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    σ * chargeS e tw V + handS e tw σ V ≤ enS e tw V / 2 := by
  have key : σ * chargeS e tw V + handS e tw σ V =
      ∑ x, 1 / 4 * S4 (fun a b k d => |lc a b k d| * (‖curlS e V tw a b x‖ ^ 2 / 2 + ‖curlS e V tw k d (x + e a + e b)‖ ^ 2 / 2)) := by
    rw [chargeS, mul_sum, handS, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, mul_comm σ (1 / 4 : ℝ), mul_assoc, ← mul_add]
    congr 1
    unfold S4
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
    have := RH.DiracHands.term_sign (p := curlS e V tw a b x) (q := curlS e V tw k d (x + e a + e b)) (wayS_unit e V x) hσ a b k d
    linarith
  rw [key]
  exact halfS_le e tw V

lemma handS_nonneg (tw : A → Fin 4 → Fin 4 → ZMod 2) (σ : ℝ) (V : A → Fin 4 → G) : 0 ≤ handS e tw σ V :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (by positivity))

/-- **The smaller defect is at most what the charge leaves of half the energy.** -/
theorem handS_min_le (tw : A → Fin 4 → Fin 4 → ZMod 2) (V : A → Fin 4 → G) :
    min (handS e tw 1 V) (handS e tw (-1) V) ≤ enS e tw V / 2 - |chargeS e tw V| := by
  rcases le_total 0 (chargeS e tw V) with h | h
  · have := handsS_le e tw V (σ := 1) (Or.inl rfl)
    rw [abs_of_nonneg h]
    exact (min_le_left _ _).trans (by linarith)
  · have := handsS_le e tw V (σ := -1) (Or.inr rfl)
    rw [abs_of_nonpos h]
    exact (min_le_right _ _).trans (by linarith)

/-- **The charge is at most half the energy.** -/
theorem chargeS_le (tw : A → Fin 4 → Fin 4 → ZMod 2) (V : A → Fin 4 → G) : |chargeS e tw V| ≤ enS e tw V / 2 := by
  have h1 := handsS_le e tw V (σ := 1) (Or.inl rfl)
  have h2 := handsS_le e tw V (σ := -1) (Or.inr rfl)
  have n1 := handS_nonneg e tw 1 V
  have n2 := handS_nonneg e tw (-1) V
  rw [abs_le]; constructor <;> linarith

end RH.HandJoin

/-! ## The cheapest clog on the twisted torus -/

namespace RH.HandJoin

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP RH.ClogLimit RH.Clog RH.ClogString RH.TwinObjects RH.ThickClog

variable {L : ℕ} [NeZero L]

/-- The bits of two crossed units, nothing on the diagonal. -/
def twC (L : ℕ) (x : LatticeSite L) (μ ν : Fin 4) : ZMod 2 := if μ = ν then 0 else twBit crossed x μ ν

lemma plaqA_stp (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) :
    plaqA (stp L) U x μ ν = plaquetteHolonomy U x μ ν := by
  unfold plaqA path plaquetteHolonomy latticeShift stp
  group

lemma twBit_symm (x : LatticeSite L) (μ ν : Fin 4) : twBit crossed x ν μ = twBit crossed x μ ν := by
  have hp : plane ν μ = plane μ ν := by revert μ ν; decide
  unfold twBit
  by_cases h : x μ = 0 ∧ x ν = 0
  · rw [if_pos h.symm, if_pos h, hp]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

lemma far_plaq_symm (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) :
    far (plaquetteHolonomy U x ν μ) (cs (twC L x ν μ)) = far (plaquetteHolonomy U x μ ν) (cs (twC L x μ ν)) := by
  have hinv : plaquetteHolonomy U x ν μ = (plaquetteHolonomy U x μ ν)⁻¹ := by unfold plaquetteHolonomy; group
  have ht : twC L x ν μ = twC L x μ ν := by unfold twC; rw [twBit_symm]; simp only [eq_comm]
  rw [hinv, ht]
  conv_lhs => rw [← cs_inv (twC L x μ ν)]
  rw [far_inv]

lemma sum_four_symm (g : Fin 4 → Fin 4 → ℝ) (hs : ∀ μ ν, g ν μ = g μ ν) (hd : ∀ μ, g μ μ = 0) :
    ∑ μ, ∑ ν, g μ ν = 2 * ∑ μ, ∑ ν ∈ univ.filter (fun ν => μ < ν), g μ ν := by
  simp (config := { decide := true }) only [Fin.sum_univ_four, sum_filter, if_true, if_false]
  linarith [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, hd 0, hd 1, hd 2, hd 3]

/-- **Four times the energy is four times the twisted action**, for two crossed units. -/
theorem enS_twisted (U : LatticeConfig 2 L) : enS (stp L) (twC L) U = 4 * twistedAction crossed U := by
  rw [enS_far]
  have hx : ∀ x : LatticeSite L, ∑ μ, ∑ ν, far (plaqA (stp L) U x μ ν) (cs (twC L x μ ν)) ^ 2 =
      4 * ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), cost (twBit crossed x μ ν) (plaquetteHolonomy U x μ ν) := fun x => by
    simp only [plaqA_stp]
    rw [sum_four_symm (fun μ ν => far (plaquetteHolonomy U x μ ν) (cs (twC L x μ ν)) ^ 2)
      (fun μ ν => by simp only [far_plaq_symm]) (fun μ => by
        have h1 : plaquetteHolonomy U x μ μ = 1 := by unfold plaquetteHolonomy; group
        have h2 : twC L x μ μ = 0 := by unfold twC; rw [if_pos rfl]
        show far (plaquetteHolonomy U x μ μ) (cs (twC L x μ μ)) ^ 2 = 0
        rw [h1, h2, cs_zero, far_self]; norm_num)]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun ν hν => ?_
    have hne : μ ≠ ν := ne_of_lt (mem_filter.1 hν).2
    rw [cost_far, twC, if_neg hne]; ring
  rw [sum_congr rfl fun x _ => hx x, ← mul_sum]
  rfl

/-- **A cheapest clog exists.** -/
theorem exists_cheapest : ∃ U : LatticeConfig 2 L, twistedAction crossed U = leastClog L := by
  obtain ⟨U, -, hU⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := LatticeConfig 2 L)) (continuous_twistedAction (L := L) crossed).continuousOn
  refine ⟨U, le_antisymm (le_leastClog fun V => hU (Set.mem_univ V)) (leastClog_le U)⟩

/-- **The cheapest clog's defect of one hand**: it has a hand whose defect, relative to its twist, is at most twice its price less its charge,
and so less than `2π²` less its charge. -/
theorem cheapest_defect : ∃ U : LatticeConfig 2 L, twistedAction crossed U = leastClog L ∧
    min (handS (stp L) (twC L) 1 U) (handS (stp L) (twC L) (-1) U) ≤ 2 * leastClog L - |chargeS (stp L) (twC L) U| ∧
    min (handS (stp L) (twC L) 1 U) (handS (stp L) (twC L) (-1) U) < 2 * π ^ 2 - |chargeS (stp L) (twC L) U| := by
  obtain ⟨U, hU⟩ := exists_cheapest (L := L)
  have h := handS_min_le (stp L) (twC L) U
  rw [enS_twisted, hU] at h
  have hc : leastClog L < π ^ 2 := (leastClog_le (both L)).trans_lt clog_ceiling
  exact ⟨U, hU, by linarith, by linarith⟩

end RH.HandJoin

end

#print axioms RH.HandJoin.handsS_le
#print axioms RH.HandJoin.handS_min_le
#print axioms RH.HandJoin.chargeS_le
#print axioms RH.HandJoin.enS_twisted
#print axioms RH.HandJoin.cheapest_defect
