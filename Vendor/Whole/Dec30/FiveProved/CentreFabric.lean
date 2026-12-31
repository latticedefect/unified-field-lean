import Vendor.Whole.Dec29.FabricDuality.Wegner
import Vendor.Whole.Dec30.FiveProved.CentreHeat

/-!
# CentreHeat wired to the tree's `ℤ/2` fabric: the box is `gaugeSum`, the twist is `wrap`, the count is the code's second distance

Tom, 2026-12-30: "search the entire tree ... make sure things are called differently", then "Wire them". `RH.CentreHeat` (join
554) wrote the `ℤ/2` gauge theory on finite sums. The tree had it already, on the cube, as `RH.FabricDuality.gaugeSum`, the
theory of Wegner's duality, and it had the twist as `RH.CubeGlue.wrap`. This file joins them.

**Used by name.** `RH.FabricDuality.gaugeSum`, `incid`, `flux_apply`, `area` (`Vendor/Whole/Dec29/FabricDuality/Wegner.lean`);
`RH.ThroatLattice.codeSum`; `RH.ColourGlue.turn` (`Vendor/Whole/Dec23/CubeGlue/ColourSum.lean`); `RH.CubeGlue.Face`, `Link`,
`wrap`, `wrap_apply`; `StatementsV3.LatticeSite`, `latticeShift`; `RH.CentreHeat.zb`, `bL`, `tw`, `en`, `frust`, `card_le_en`,
`heat_fails_centre`, `lossZ2`, `twLossZ2`, `mkw`, `wil`, `dbl`, `zmod2_cases`.

**What is here.**
* `cube L`: the cube `(ℤ/L)⁴` as a box of `CentreHeat`; its sites, links and plaquettes are the fabric's `LatticeSite L`,
  `Link L`, `Face L`, with nothing to translate.
* `incid_apply`, **`flux_eq_bL`**: the fabric's flux `(v ᵥ* incid L) p` is `CentreHeat`'s plaquette variable (the signs of
  `turn` vanish modulo 2).
* `gaugeSumTw` (the fabric with centre signs on the faces), `gaugeSumTw_zero`; **`zb_eq_gaugeSumTw`**,
  **`zb_zero_eq_gaugeSum`**: `CentreHeat`'s box on the cube is the fabric's gauge theory, `gaugeSum` with no signs.
* `twWord`, `twWord_eq`, **`wrap_eq_twWord`**: `CentreHeat`'s 't Hooft twist is the word of `wrap` for the plane `(0, 1)`.
* **`twisted_flux_area`**: every flux pattern of the fabric with the twist added has area (`RH.FabricDuality.area`) at least
  `L²`. This is `card_le_en` on the cube, and it is the fabric code's second distance, on the cocycle side, in the class of
  that twist. `RH.ToricCode.faceCode_parameters` and `sq_le_card_odd` give the first distance, on the closed surfaces.
  Wegner's duality (`surfaces_twists`) exchanges the two sides, but the relabelling of cubes as dual links is not written
  there, so the second distance is proved directly here rather than from the first.
* `four_mul_lt_four_pow`; **`heat_fails_fabric`**: on every cube of side `L ≥ 2`, the tree's `gaugeSum` with Wilson's
  weights `e^{±β}` on the side `2L` and the blocked weights on the side `L` fails the heat inequality at every large `β`.

**What it teaches.** The counterexample of join 554 is a statement about the tree's own `ℤ/2` fabric, the one whose duality
`RH.FabricDuality.wegner` relates weak to strong coupling at `½ log(1 + √2)`. The heat inequality fails on the weak side of
that duality, the side where the fabric is ordered and the twist costs an area. The area bound that drives the failure is
the code's second distance, the twin of the distance `L²` that `RH.ToricCode` uses for the area law of the flux at strong
coupling. The same distance appears on both sides: it gives the area law on the strong side and breaks the heat inequality
on the weak side.

**Triviality check.** `flux_eq_bL` and `zb_eq_gaugeSumTw` are identities of integrands; the content is that the two
definitions describe the same theory. `twisted_flux_area` and `heat_fails_fabric` carry the content of `card_le_en` and
`heat_fails_centre` over unchanged.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace RH.CentreFabric

open Finset Matrix Filter Real StatementsV3 RH.CubeGlue RH.ColourGlue RH.FabricDuality RH.ThroatLattice

/-- The cube `(ℤ/L)⁴` as a box of `RH.CentreHeat`. -/
abbrev cube (L : ℕ) : Fin 4 → ℕ := fun _ => L

instance cube_neZero (L : ℕ) [h : NeZero L] (i : Fin 4) : NeZero (cube L i) := h

variable {L : ℕ} [NeZero L]

/-- The incidence of the fabric modulo 2: a face meets each of its four links once. -/
theorem incid_apply (l : Link L) (p : Face L) :
    ((turn p l : ℤ) : ZMod 2) = (if (p.1, p.2.1.1) = l then 1 else 0) + (if (latticeShift p.1 p.2.1.1, p.2.1.2) = l then 1 else 0) +
      (if (latticeShift p.1 p.2.1.2, p.2.1.1) = l then 1 else 0) + (if (p.1, p.2.1.2) = l then 1 else 0) := by
  simp only [turn, sub_eq_add_neg, Int.cast_add, Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero,
    ZMod.neg_eq_self_mod_two]

/-- **The fabric's flux of a face is CentreHeat's plaquette variable.** -/
theorem flux_eq_bL (σ : Link L → ZMod 2) (p : Face L) : (σ ᵥ* incid L) p = RH.CentreHeat.bL (cube L) p σ := by
  rw [flux_apply]
  simp only [incid_apply, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  simp only [RH.CentreHeat.bL, RH.CentreHeat.plaq, RH.CentreHeat.ev, latticeShift, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- The fabric's `ℤ/2` gauge theory with centre signs `s` on the faces (`RH.FabricDuality.gaugeSum` at `s = 0`). -/
def gaugeSumTw (L : ℕ) [NeZero L] (X Y : ℝ) (s : Face L → ZMod 2) : ℝ :=
  ∑ v : Link L → ZMod 2, ∏ p, if s p + (v ᵥ* incid L) p = 0 then X else Y

theorem gaugeSumTw_zero (X Y : ℝ) : gaugeSumTw L X Y 0 = gaugeSum L X Y := by
  simp [gaugeSumTw, gaugeSum, codeSum]

/-- **CentreHeat's box on the cube is the fabric's gauge theory**, with any centre signs. -/
theorem zb_eq_gaugeSumTw (w : ZMod 2 → ℝ) (s : Face L → ZMod 2) :
    RH.CentreHeat.zb (cube L) w s = gaugeSumTw L (w 0) (w 1) s := by
  unfold RH.CentreHeat.zb gaugeSumTw
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun σ => ?_
  refine Fintype.prod_equiv (Equiv.refl _) _ _ fun p => ?_
  simp only [Equiv.refl_apply, flux_eq_bL]
  rcases RH.CentreHeat.zmod2_cases (s p + RH.CentreHeat.bL (cube L) p σ) with h | h <;> simp [h]

/-- **With no signs it is `RH.FabricDuality.gaugeSum`**: the tree's `ℤ/2` gauge theory, the one of Wegner's duality. -/
theorem zb_zero_eq_gaugeSum (w : ZMod 2 → ℝ) : RH.CentreHeat.zb (cube L) w 0 = gaugeSum L (w 0) (w 1) := by
  rw [zb_eq_gaugeSumTw, gaugeSumTw_zero]

/-- The word of 't Hooft's twist: the faces of the plane `(0, 1)` at the place `(0, 0)`. -/
def twWord (L : ℕ) : Face L → ZMod 2 := fun p => if p.2 = ⟨(0, 1), by decide⟩ ∧ p.1 0 = 0 ∧ p.1 1 = 0 then 1 else 0

theorem twWord_eq : twWord L = RH.CentreHeat.tw (cube L) := rfl

/-- **The twist is `wrap`**: pairing a face word with the twist's word is the tree's functional `RH.CubeGlue.wrap` of the
plane `(0, 1)`, the one that detects a closed surface wrapping that plane. -/
theorem wrap_eq_twWord (c : Face L → ZMod 2) : wrap ⟨(0, 1), by decide⟩ c = ∑ p, twWord L p * c p := by
  rw [wrap_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single ⟨(0, 1), by decide⟩]
  · simp only [twWord, true_and]
    split_ifs <;> simp
  · intro q hq
    simp [twWord, hq]

/-- **Every twisted flux pattern of the fabric has area at least `L²`** (`RH.FabricDuality.area`): the flux of a link
configuration with 't Hooft's twist added never closes in fewer than `L²` faces. `RH.CentreHeat.card_le_en` on the cube.
This is the second distance of the fabric's code, on the cocycle side; `RH.ToricCode.faceCode_parameters` is the first,
on the closed surfaces. -/
theorem twisted_flux_area (v : Link L → ZMod 2) : L ^ 2 ≤ area (fun p => twWord L p + (v ᵥ* incid L) p) := by
  have h := RH.CentreHeat.card_le_en (cube L) v
  have e : area (fun p => twWord L p + (v ᵥ* incid L) p) = RH.CentreHeat.en (cube L) (RH.CentreHeat.tw (cube L)) v := by
    unfold area RH.CentreHeat.en RH.CentreHeat.frust
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, flux_eq_bL, twWord_eq]
    rcases RH.CentreHeat.zmod2_cases (RH.CentreHeat.tw (cube L) p + RH.CentreHeat.bL (cube L) p v) with h | h <;>
      simp [h]
  rw [e, sq]
  exact h

theorem four_mul_lt_four_pow {n : ℕ} (hn : 2 ≤ n) : 4 * n < 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega

/-- **The heat inequality fails for the fabric's `ℤ/2` gauge theory at weak coupling**, on every cube of side `L ≥ 2`:
with Wilson's weights `e^{±β}` on the cube of side `2L` and the Migdal–Kadanoff weights `(ω⁴)^{*4}` on the cube of side
`L`, the twisted fabric gives up strictly more free energy at the step than the plain one. `RH.CentreHeat.heat_fails_centre`
written in the tree's own `gaugeSum`. -/
theorem heat_fails_fabric (hL : 2 ≤ L) : ∀ᶠ β in atTop,
    Real.log (gaugeSum L (RH.CentreHeat.mkw (RH.CentreHeat.wil β) 0) (RH.CentreHeat.mkw (RH.CentreHeat.wil β) 1)) -
        Real.log (gaugeSum (2 * L) (Real.exp β) (Real.exp (-β))) <
      Real.log (gaugeSumTw L (RH.CentreHeat.mkw (RH.CentreHeat.wil β) 0) (RH.CentreHeat.mkw (RH.CentreHeat.wil β) 1)
          (twWord L)) -
        Real.log (gaugeSumTw (2 * L) (Real.exp β) (Real.exp (-β)) (twWord (2 * L))) := by
  have hn : 4 * (cube L 0 * cube L 1) < 4 ^ (cube L 2 * cube L 3) := by
    have h2 : 2 ≤ L * L := le_trans hL (Nat.le_mul_of_pos_left L (by omega))
    simpa [cube] using four_mul_lt_four_pow h2
  filter_upwards [RH.CentreHeat.heat_fails_centre (cube L) hn] with β hβ
  unfold RH.CentreHeat.lossZ2 RH.CentreHeat.twLossZ2 at hβ
  have hdbl : RH.CentreHeat.dbl (cube L) = cube (2 * L) := rfl
  have hw0 : RH.CentreHeat.wil β 0 = Real.exp β := by simp [RH.CentreHeat.wil]
  have hw1 : RH.CentreHeat.wil β 1 = Real.exp (-β) := by simp [RH.CentreHeat.wil]
  have e1 := zb_zero_eq_gaugeSum (L := L) (RH.CentreHeat.mkw (RH.CentreHeat.wil β))
  have e2 := zb_eq_gaugeSumTw (L := L) (RH.CentreHeat.mkw (RH.CentreHeat.wil β)) (twWord L)
  have e3 := zb_zero_eq_gaugeSum (L := 2 * L) (RH.CentreHeat.wil β)
  have e4 := zb_eq_gaugeSumTw (L := 2 * L) (RH.CentreHeat.wil β) (twWord (2 * L))
  rw [hw0, hw1] at e3 e4
  rw [← e1, ← e2, ← e3, ← e4]
  exact hβ

end RH.CentreFabric
