import Vendor.Whole.Dec25.ToricCode.TwistArea
import Vendor.Whole.Dec25.ToricCode.SheetBridge

/-!
# The Wilson area law at strong coupling, from the twist

Tom, 2026-12-25: "Bound the other sheets", "be aggresive and push here", "agents to prove all this stuff".

`TwistArea.lean` bounds the twist deficit of the 4D `SU(2)` box by `L² (576 ε)^{L²}`, `ε = 1 − e^{−2β}`, for the seam of
any plane. `SheetBridge.lean` writes the stiffness of the time sheet on the lattice of OpenAI's statement as that deficit and
passes a bound on it through ym_gap's Tomboulis–Yaffe inequality (`RH.PenroseProcess.wilson_le_stiffness`). Here the two meet.
For `β ≥ 0` with `576 (1 − e^{−2β}) ≤ ½`, on a torus of even side `m`:

* **`pairStiff_sheet_le`**: the stiffness of the time sheet's pair is at most `½ (1152 ε)^{m²}`. `LIVE_PROOF.md` §2 had
  this open: "on the four-dimensional lattice a bound that falls with the cross-section, `pairStiff ≤ K e^{−ρn²}`".
* **`wilson_area_strong`**: on the lattice of OpenAI's statement, the rectangles `R × T` of a plane (`i`, time) with
  `m = 2^p R = 2^{q'} T`, `q' ≥ 1`, have `|⟨W(R × T)⟩| ≤ 3 (1152 ε)^{R T}`.
* **`wilsonExpectation_area_strong`**: the same for the tree's own lattice and its rectangle `rectHol`.
* `wilson_area_strong_beta`: in the coupling, `|⟨W(R × T)⟩| ≤ 3 (2304 β)^{R T}` when `2304 β ≤ 1`.

How it goes: `word_deficit_area` at the seam of the pair `(i, 3)` at `(0, 0)`, with `m² ≤ 2^{m²}` (`word_deficit_pow`), is
the hypothesis of `wilson_area_of_word_deficit` with `K = 1` and `x = 1152 ε`; the front factor `(4^t + 1)(½)^t` is at most
`3` for `0 ≤ t ≤ 1` (`front_le_three`, `area_frac`).

What is not here: weak coupling. The condition is `576 (1 − e^{−2β}) ≤ ½`, about `β ≤ 1/2304`. ym_gap has an area law at
strong coupling by a direct expansion (`StrongAnimals.wilson_rect_area_law`, not in this build); this one goes through the
twist, so the only place the coupling enters is the bound on the deficit, `hδ` of `wilson_area_of_word_deficit`. The
rectangles are those of `wilson_le_stiffness`: a corner at `0`, a plane containing time, sides `m/2^p` and `m/2^{q'}`.

On the proof path: confinement of the lattice's Wilson loops is now one inequality on the tree's own lattice,
`Z − wordZ ≤ Z · K x^{m²}` with `x < 1`, and it is proved where the sheets can be counted.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 RH.CubeGlue RH.OpenaiLawBridge RH.PenroseProcess YangMills.SpecialUnitary
open YMCentre.Compactified (halfReTr)
open YangMills (timeAxis Axis Site Directions wilsonLaw)
open YangMills.VortexMerge (sheet)
open YangMills.WilsonDoubling (coreHaar rect)
open YangMills.StiffnessPair (cellX cellY)
open YangMills.ErgoStiffness (pairStiff)

/-- The deficit with the count of places folded into the base: `Z − Z_seam ≤ Z (1152 (1 − e^{−2β}))^{L²}`. -/
theorem word_deficit_pow {L : ℕ} [NeZero L] (q : Pair) (a b : ZMod L) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    wilsonPartitionFunction 2 L β - wordZ (planeSeam q a b) β ≤
      wilsonPartitionFunction 2 L β * (1 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (L ^ 2)) := by
  have hX : 0 ≤ (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) := mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ)
  have h2 : (L : ℝ) ^ 2 ≤ 2 ^ (L ^ 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := L ^ 2)).le
  refine (word_deficit_area q a b hβ h).trans (mul_le_mul_of_nonneg_left ?_ (wilsonPartitionFunction_pos 2 L β).le)
  rw [one_mul, mul_pow (2 : ℝ)]
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hX _)

/-- The front factor of the Tomboulis–Yaffe bound at `δ/2 = ½ x^{m²}` is at most `3`. -/
theorem front_le_three {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ((4 : ℝ) ^ t + 1) * ((1 : ℝ) / 2) ^ t ≤ 3 := by
  have e : (4 : ℝ) ^ t * ((1 : ℝ) / 2) ^ t = 2 ^ t := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have a : (2 : ℝ) ^ t ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
  have b : ((1 : ℝ) / 2) ^ t ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) h0
  nlinarith

/-- The rectangle's share of the plane is between `0` and `1`. -/
theorem area_frac {m p q' R T : ℕ} (hm : 0 < m) (hR : 2 ^ p * R = m) (hT : 2 ^ q' * T = m) :
    0 ≤ (R * T : ℝ) / ((m : ℝ) * m) ∧ (R * T : ℝ) / ((m : ℝ) * m) ≤ 1 := by
  have hRm : (R : ℝ) ≤ m := by
    exact_mod_cast (Nat.le_mul_of_pos_left R (Nat.two_pow_pos p)).trans_eq hR
  have hTm : (T : ℝ) ≤ m := by
    exact_mod_cast (Nat.le_mul_of_pos_left T (Nat.two_pow_pos q')).trans_eq hT
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact mul_le_mul hRm hTm (Nat.cast_nonneg _) hm'.le

/-- **The stiffness of the time sheet falls with the cross-section**, at strong coupling: at most
`½ (1152 (1 − e^{−2β}))^{m²}`. -/
theorem pairStiff_sheet_le {m : ℕ+} {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {i : Axis} (hi : i ≠ timeAxis) :
    pairStiff (cellX β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p))
        (cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p)) ≤
      1 / 2 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (m.val ^ 2) := by
  have hZ := wilsonPartitionFunction_pos 2 m β
  rw [pairStiff_sheet β hi, div_le_iff₀ (by positivity)]
  refine (word_deficit_pow (L := m) _ 0 0 hβ h).trans_eq ?_
  ring

/-- **The Wilson area law at strong coupling, on the lattice of OpenAI's statement**:
`|⟨W(R × T)⟩| ≤ 3 (1152 (1 − e^{−2β}))^{R T}`. -/
theorem wilson_area_strong {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {i : Axis} (hi : i ≠ timeAxis)
    (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))‖ ≤
      3 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (R * T) := by
  have hX : 0 ≤ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ))
  have hb := wilson_area_of_word_deficit hL β hi p q' R T hR hT hq' zero_le_one hX
    (word_deficit_pow (L := m) _ 0 0 hβ h)
  obtain ⟨t0, t1⟩ := area_frac m.pos hR hT
  exact hb.trans (mul_le_mul_of_nonneg_right (front_le_three t0 t1) (pow_nonneg hX _))

/-- **The same on the tree's own lattice**, for its rectangle `rectHol`. -/
theorem wilsonExpectation_area_strong {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {i : Fin 4} (hi : i < 3)
    (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    |wilsonExpectation 2 m β (fun U => halfReTr (rectHol U 0 i 3 R T))| ≤
      3 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (R * T) := by
  have hX : 0 ≤ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ))
  have hb := wilsonExpectation_rect_area hL β hi p q' R T hR hT hq' zero_le_one hX
    (word_deficit_pow (L := m) _ 0 0 hβ h)
  obtain ⟨t0, t1⟩ := area_frac m.pos hR hT
  exact hb.trans (mul_le_mul_of_nonneg_right (front_le_three t0 t1) (pow_nonneg hX _))

/-- In the coupling itself: `|⟨W(R × T)⟩| ≤ 3 (2304 β)^{R T}` when `2304 β ≤ 1`. -/
theorem wilson_area_strong_beta {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β)
    (h : 4 * (sheetBase : ℝ) * β ≤ 1) {i : Axis} (hi : i ≠ timeAxis)
    (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))‖ ≤
      3 * (4 * (sheetBase : ℝ) * β) ^ (R * T) := by
  have hs : (0 : ℝ) ≤ sheetBase := Nat.cast_nonneg _
  have hle : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ (sheetBase : ℝ) * (2 * β) :=
    mul_le_mul_of_nonneg_left (eps_le β) hs
  have hX : 0 ≤ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) :=
    mul_nonneg (by norm_num) (mul_nonneg hs (eps_nonneg hβ))
  refine (wilson_area_strong hL hβ (hle.trans (by linarith)) hi p q' R T hR hT hq').trans ?_
  have h1 : (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (R * T) ≤ (4 * (sheetBase : ℝ) * β) ^ (R * T) :=
    pow_le_pow_left₀ hX (by linarith) _
  linarith

end RH.ToricCode
