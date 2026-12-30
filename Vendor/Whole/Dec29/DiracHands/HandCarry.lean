import Vendor.Whole.Dec29.DiracHands.HandFloor

/-!
# The hand-over carried to the defect with the ways' twists, and joined to the charge floor

Tom, 2026-12-29: "Carry it over" (the hand-over of `RH.HandJoin.hand_over_approx`, from `handS` to `handT`).

The hand-over uses one term of the defect of one hand: the term `(0, 1, 2, 3)`, which matches a face of the short sheet with its long face across
the corner. That way picks up no twist (`eps_first`: in the order `(0, 1, 2, 3)` neither `1` before `0` nor `3` before `2`), so the term is the
same in `handS` and in `handT`, and the hand-over holds with `handT` as it stands.

* `mis`: how far a face of the short sheet is from its long face carried round the corner. **`hand_over_terms`**: at every place the commutator
  of the two short lines is within `Σ (far(long face, its sign) + ‖mis‖)` of the sheet's flip (the proof of `hand_over_approx`, each face's
  term kept).
* **`sum_mis_sq`**: on the twisted torus, `Σ ‖mis‖² ≤ 8 · handT` (the term `(0, 1, 2, 3)` of each place is in `handT`).
* `rim`: the commutator of the two short lines through a place of the twisted torus. **`sheet_twist`**: every short sheet carries one twist, so
  its flip is `cs 1`.
* **`hand_over_mean`**: summed over the `L⁴` places, the commutators' distance from the flip is at most `L²` times the total turn of the long
  faces plus `L⁴ √(8 · handT)`. Each face is in `L²` sheets through the places, and by Cauchy–Schwarz `Σ ‖mis‖ ≤ L² √(8 · handT)`; so on
  average over the places the error is `√(8 · handT)`, where the sheet by sheet bound `hand_over_approx` has `L² √(8 · defect)`.
* **`cheapest_hand_over`**: with `RH.HandJoin.charge_floor`, for every `ε > 0`, on every block from some size on, every cheapest clog has a hand
  `σ` with `handT σ ≤ ε` and the hand-over on average with error `√(8ε)`. **`cheapest_free_ring`**: if all its short rings are free (the two
  lines commute at every place), the long faces turn by at least `2 − √(8ε)` per short sheet (there are `L²`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HandJoin

open Finset Quaternion StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP RH.ClogLimit RH.Clog RH.ClogString RH.ThickClog RH.TwinObjects

section gen

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A) {l : ℕ} [NeZero l]

/-- How far a face of the short sheet is from its long face, carried round the corner. -/
def mis (tw : A → Fin 4 → Fin 4 → ZMod 2) (σ : ℝ) (V : A → Fin 4 → G) (y : A) : Q :=
  curlS e V tw 0 1 y - (σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1)))

/-- **The hand-over, face by face**: the commutator of the two short lines is within the total turn of the long faces, plus how far each face of
the sheet is from its long face, of the sheet's flip. -/
theorem hand_over_terms (h0 : l • e 0 = 0) (h1 : l • e 1 = 0) {tw : A → Fin 4 → Fin 4 → ZMod 2} {σ : ℝ} (hσ : |σ| = 1) (V : A → Fin 4 → G)
    (x : A) :
    far (colL (sh1 e l V x) 0 l * rowL (sh0 e l V x) 0 l * (colL (sh1 e l V x) 0 l)⁻¹ * (rowL (sh0 e l V x) 0 l)⁻¹)
        (cs (∑ b ∈ range l, ∑ a ∈ range l, tw (x + a • e 0 + b • e 1) 0 1)) ≤
      ∑ b ∈ range l, ∑ a ∈ range l,
        (far (plaqA e V (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3) (cs (tw (x + a • e 0 + b • e 1 + e 0 + e 1) 2 3)) +
          ‖mis e tw σ V (x + a • e 0 + b • e 1)‖) := by
  refine (ring_le_facesB (sh0 e l V x) (sh1 e l V x) (fun a b => tw (x + a • e 0 + b • e 1) 0 1)).trans
    (sum_le_sum fun b _ => sum_le_sum fun a _ => ?_)
  show far (sface (sh0 e l V x) (sh1 e l V x) a b) (cs (tw (x + a • e 0 + b • e 1) 0 1)) ≤ _
  set y := x + a • e 0 + b • e 1
  rw [sface_sheet e h0 h1, ← norm_curlS, ← norm_curlS]
  have hlc : |lc 0 1 2 3| = 1 := by rw [lc_0123, abs_one]
  have hq : ‖(σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1)))‖ = ‖curlS e V tw 2 3 (y + e 0 + e 1)‖ := by
    simp only [norm_smul, norm_mul, Quaternion.norm_star, wayS_unit, Real.norm_eq_abs]
    rw [hσ, hlc]; ring
  unfold mis
  linarith [norm_sub_norm_le (curlS e V tw 0 1 y) ((σ * lc 0 1 2 3) • (wayS e V y * star (curlS e V tw 2 3 (y + e 0 + e 1))))]

end gen

/-! ## On the twisted torus -/

variable {L : ℕ} [NeZero L]

lemma stp_nsmul (μ : Fin 4) : L • stp L μ = 0 := by
  funext k; rw [Pi.smul_apply, stp_apply]; split_ifs <;> simp

/-- **The first way picks up no twist.** -/
lemma eps_first (y : LatticeSite L) : eps y 0 1 2 3 = 1 := by
  unfold eps idx; simp

/-- **The faces' mismatches are in the defect with the ways' twists.** -/
theorem sum_mis_sq (σ : ℝ) (V : LatticeConfig 2 L) : ∑ y, ‖mis (stp L) (twC L) σ V y‖ ^ 2 ≤ 8 * handT σ V := by
  set F : LatticeSite L → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun y a b c d => |lc a b c d| * (‖curlS (stp L) V (twC L) a b y -
    (σ * eps y a b c d * lc a b c d) • (wayS (stp L) V y * star (curlS (stp L) V (twC L) c d (y + stp L a + stp L b)))‖ ^ 2 / 2) with hF
  have F0 : ∀ y a b c d, 0 ≤ F y a b c d := fun y a b c d => mul_nonneg (abs_nonneg _) (by positivity)
  have hS : ∀ y, F y 0 1 2 3 ≤ S4 (F y) := fun y => by
    unfold S4
    refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 y a _ _ _) (mem_univ 0))
    refine le_trans ?_ (single_le_sum (fun b _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 y 0 b _ _) (mem_univ 1))
    refine le_trans ?_ (single_le_sum (fun c _ => sum_nonneg fun _ _ => F0 y 0 1 c _) (mem_univ 2))
    exact single_le_sum (fun d _ => F0 y 0 1 2 d) (mem_univ 3)
  have hF0 : ∀ y, F y 0 1 2 3 = ‖mis (stp L) (twC L) σ V y‖ ^ 2 / 2 := fun y => by
    rw [hF]; unfold mis; simp only [eps_first, mul_one, lc_0123, abs_one, one_mul]
  have hT : handT σ V = ∑ y, 1 / 4 * S4 (F y) := rfl
  calc ∑ y, ‖mis (stp L) (twC L) σ V y‖ ^ 2 = ∑ y, 2 * F y 0 1 2 3 := sum_congr rfl fun y _ => by rw [hF0]; ring
    _ ≤ ∑ y, 8 * (1 / 4 * S4 (F y)) := sum_le_sum fun y _ => by linarith [hS y]
    _ = 8 * handT σ V := by rw [hT, mul_sum]

/-- The commutator of the two short lines through a place of the twisted torus. -/
def rim (V : LatticeConfig 2 L) (x : LatticeSite L) : G :=
  colL (sh1 (stp L) L V x) 0 L * rowL (sh0 (stp L) L V x) 0 L * (colL (sh1 (stp L) L V x) 0 L)⁻¹ * (rowL (sh0 (stp L) L V x) 0 L)⁻¹

/-- **Every short sheet carries one twist.** -/
lemma sheet_twist (x : LatticeSite L) : ∑ b ∈ range L, ∑ a ∈ range L, twC L (x + a • stp L 0 + b • stp L 1) 0 1 = 1 := by
  have hc : crossed (plane 0 1) = 1 := by decide
  have e1 : ∀ a b : ℕ, twC L (x + a • stp L 0 + b • stp L 1) 0 1 =
      if x 1 + (b : ZMod L) = 0 then (if x 0 + (a : ZMod L) = 0 then 1 else 0) else 0 := by
    intro a b
    unfold twC twBit
    rw [if_neg (by decide), hc]
    simp only [Pi.add_apply, nstp]
    by_cases h1 : x 1 + (b : ZMod L) = 0 <;> by_cases h0 : x 0 + (a : ZMod L) = 0 <;> simp [h0, h1]
  have cnt : ∀ z : ZMod L, ∑ a ∈ range L, (if z + (a : ZMod L) = 0 then (1 : ZMod 2) else 0) = 1 := by
    intro z
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    have hf : (range L).filter (fun a : ℕ => z + (a : ZMod L) = 0) = ({(-z).val} : Finset ℕ) := by
      ext a; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨ha, h⟩
        have h2 : (a : ZMod L) = -z := by linear_combination h
        rw [← h2, ZMod.val_cast_of_lt ha]
      · rintro rfl
        exact ⟨ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
    rw [hf, card_singleton, Nat.cast_one]
  simp only [e1]
  have hb : ∀ b : ℕ, ∑ a ∈ range L, (if x 1 + (b : ZMod L) = 0 then (if x 0 + (a : ZMod L) = 0 then (1 : ZMod 2) else 0) else 0) =
      if x 1 + (b : ZMod L) = 0 then 1 else 0 := by
    intro b; split_ifs with h
    · exact cnt (x 0)
    · exact sum_const_zero
  simp only [hb]
  exact cnt (x 1)

/-- **The hand-over on the twisted torus, summed over the places**: the commutators of the short lines are, in total, within `L²` times the total
turn of the long faces plus `L⁴ √(8 · handT)` of the flip. On average over the places the error is `√(8 · handT)`. -/
theorem hand_over_mean {σ : ℝ} (hσ : |σ| = 1) (V : LatticeConfig 2 L) :
    ∑ x, far (rim V x) (cs 1) ≤ (L : ℝ) ^ 2 * ∑ y, far (plaqA (stp L) V y 2 3) (cs (twC L y 2 3)) + (L : ℝ) ^ 4 * √(8 * handT σ V) := by
  have h0 := stp_nsmul (L := L) 0
  have h1 := stp_nsmul (L := L) 1
  have tr : ∀ (f : LatticeSite L → ℝ) (c : LatticeSite L), ∑ x, f (x + c) = ∑ y, f y := fun f c => Equiv.sum_comp (Equiv.addRight c) f
  have shift : ∀ f : LatticeSite L → ℝ, ∑ x, ∑ b ∈ range L, ∑ a ∈ range L, f (x + a • stp L 0 + b • stp L 1) = (L : ℝ) ^ 2 * ∑ y, f y := by
    intro f
    calc ∑ x, ∑ b ∈ range L, ∑ a ∈ range L, f (x + a • stp L 0 + b • stp L 1)
        = ∑ b ∈ range L, ∑ a ∈ range L, ∑ x, f (x + (a • stp L 0 + b • stp L 1)) := by
          rw [sum_comm]; refine sum_congr rfl fun b _ => ?_; rw [sum_comm]; simp only [add_assoc]
      _ = ∑ b ∈ range L, ∑ a ∈ range L, ∑ y, f y := by simp only [tr]
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
  have each : ∀ x, far (rim V x) (cs 1) ≤ ∑ b ∈ range L, ∑ a ∈ range L,
      (far (plaqA (stp L) V (x + a • stp L 0 + b • stp L 1 + stp L 0 + stp L 1) 2 3)
          (cs (twC L (x + a • stp L 0 + b • stp L 1 + stp L 0 + stp L 1) 2 3)) +
        ‖mis (stp L) (twC L) σ V (x + a • stp L 0 + b • stp L 1)‖) := fun x => by
    have := hand_over_terms (stp L) h0 h1 (tw := twC L) hσ V x
    rwa [sheet_twist] at this
  have long : ∑ x, ∑ b ∈ range L, ∑ a ∈ range L, far (plaqA (stp L) V (x + a • stp L 0 + b • stp L 1 + stp L 0 + stp L 1) 2 3)
      (cs (twC L (x + a • stp L 0 + b • stp L 1 + stp L 0 + stp L 1) 2 3)) = (L : ℝ) ^ 2 * ∑ y, far (plaqA (stp L) V y 2 3) (cs (twC L y 2 3)) := by
    rw [shift fun y => far (plaqA (stp L) V (y + stp L 0 + stp L 1) 2 3) (cs (twC L (y + stp L 0 + stp L 1) 2 3))]
    congr 1
    have := tr (fun y => far (plaqA (stp L) V y 2 3) (cs (twC L y 2 3))) (stp L 0 + stp L 1)
    simp only [← add_assoc] at this
    exact this
  have hm : ∑ y, ‖mis (stp L) (twC L) σ V y‖ ≤ (L : ℝ) ^ 2 * √(8 * handT σ V) := by
    have c1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (LatticeSite L))) (f := fun y => ‖mis (stp L) (twC L) σ V y‖)
    have hc : ((univ : Finset (LatticeSite L)).card : ℝ) = (L : ℝ) ^ 4 := by
      rw [card_univ]; simp [LatticeSite, ZMod.card]
    rw [hc] at c1
    have c2 : (∑ y, ‖mis (stp L) (twC L) σ V y‖) ^ 2 ≤ (L : ℝ) ^ 4 * (8 * handT σ V) :=
      c1.trans (mul_le_mul_of_nonneg_left (sum_mis_sq σ V) (by positivity))
    have c3 := Real.abs_le_sqrt c2
    rw [abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.sqrt_mul (by positivity), show (L : ℝ) ^ 4 = ((L : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at c3
    exact c3
  calc ∑ x, far (rim V x) (cs 1)
      ≤ ∑ x, ∑ b ∈ range L, ∑ a ∈ range L,
          (far (plaqA (stp L) V (x + a • stp L 0 + b • stp L 1 + stp L 0 + stp L 1) 2 3)
              (cs (twC L (x + a • stp L 0 + b • stp L 1 + stp L 0 + stp L 1) 2 3)) +
            ‖mis (stp L) (twC L) σ V (x + a • stp L 0 + b • stp L 1)‖) := sum_le_sum fun x _ => each x
    _ = (L : ℝ) ^ 2 * ∑ y, far (plaqA (stp L) V y 2 3) (cs (twC L y 2 3)) + (L : ℝ) ^ 2 * ∑ y, ‖mis (stp L) (twC L) σ V y‖ := by
        simp only [sum_add_distrib]
        rw [long, shift fun y => ‖mis (stp L) (twC L) σ V y‖]
    _ ≤ _ := by
        have : (L : ℝ) ^ 2 * ∑ y, ‖mis (stp L) (twC L) σ V y‖ ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * √(8 * handT σ V)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        nlinarith

/-! ## The cheapest clog -/

/-- **The hand-over for the cheapest clog**: for every `ε > 0`, on every block from some size on, every cheapest clog has a hand whose defect with
the ways' twists is at most `ε`, and with it the hand-over holds on average over the places with error `√(8ε)`. -/
theorem cheapest_hand_over {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ u : LatticeConfig 2 L,
    twistedAction crossed u = leastClog L → ∃ σ : ℝ, |σ| = 1 ∧ handT σ u ≤ ε ∧
      ∑ x, far (rim u x) (cs 1) ≤ (L : ℝ) ^ 2 * ∑ y, far (plaqA (stp L) u y 2 3) (cs (twC L y 2 3)) + (L : ℝ) ^ 4 * √(8 * ε) := by
  obtain ⟨L₀, hL₀⟩ := charge_floor hε
  refine ⟨L₀, fun L _ hL u hu => ?_⟩
  have hm := (hL₀ L hL u hu).2
  have go : ∀ σ : ℝ, |σ| = 1 → handT σ u ≤ ε → ∃ σ : ℝ, |σ| = 1 ∧ handT σ u ≤ ε ∧
      ∑ x, far (rim u x) (cs 1) ≤ (L : ℝ) ^ 2 * ∑ y, far (plaqA (stp L) u y 2 3) (cs (twC L y 2 3)) + (L : ℝ) ^ 4 * √(8 * ε) := by
    intro σ hσ hd
    refine ⟨σ, hσ, hd, (hand_over_mean hσ u).trans ?_⟩
    have : √(8 * handT σ u) ≤ √(8 * ε) := Real.sqrt_le_sqrt (by linarith)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 4)
    linarith
  rcases min_le_iff.1 hm with h | h
  · exact go 1 (by norm_num) h
  · exact go (-1) (by norm_num) h

/-- **A free ring is paid for by the long plane, for the cheapest clog**: if the short lines commute at every place, the long faces turn by at
least `2 − √(8ε)` per short sheet. -/
theorem cheapest_free_ring {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ u : LatticeConfig 2 L,
    twistedAction crossed u = leastClog L → (∀ x, rim u x = 1) →
      (2 - √(8 * ε)) * (L : ℝ) ^ 2 ≤ ∑ y, far (plaqA (stp L) u y 2 3) (cs (twC L y 2 3)) := by
  obtain ⟨L₀, hL₀⟩ := cheapest_hand_over hε
  refine ⟨L₀, fun L _ hL u hu hfree => ?_⟩
  obtain ⟨σ, -, -, h⟩ := hL₀ L hL u hu
  have hc : ((univ : Finset (LatticeSite L)).card : ℝ) = (L : ℝ) ^ 4 := by
    rw [card_univ]; simp [LatticeSite, ZMod.card]
  have h2 : ∑ x, far (rim u x) (cs 1) = 2 * (L : ℝ) ^ 4 := by
    simp only [hfree, cs_one, far_one_negOne, sum_const, nsmul_eq_mul]
    rw [hc]; ring
  rw [h2] at h
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have : (2 - √(8 * ε)) * (L : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ (∑ y, far (plaqA (stp L) u y 2 3) (cs (twC L y 2 3))) * (L : ℝ) ^ 2 := by nlinarith [h]
  exact le_of_mul_le_mul_right this hL2

end RH.HandJoin

end

#print axioms RH.HandJoin.hand_over_terms
#print axioms RH.HandJoin.sum_mis_sq
#print axioms RH.HandJoin.sheet_twist
#print axioms RH.HandJoin.hand_over_mean
#print axioms RH.HandJoin.cheapest_hand_over
#print axioms RH.HandJoin.cheapest_free_ring
