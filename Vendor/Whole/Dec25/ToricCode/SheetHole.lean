import Vendor.Whole.Dec25.ToricCode.WilsonArea
import Vendor.Whole.Dec25.YmChainJoins.BoxHole
import Vendor.Whole.Dec25.YmChainJoins.FluxFourier

/-!
# The hole of the time sheet

`WilsonArea.lean` bounds the stiffness of the time sheet's pair of levels at strong coupling. `StiffnessAreaLaw.lean` reads a pair
of levels `0 ≤ y ≤ x` as the horizons of a hole with `2M = x + y` and `a² = x y`, on which the stiffness is the share of `M²`
that the Penrose process can mine. Here the sheet's hole is written in the tree's own partition functions and the bound is put on
it. `SU(2)`, side `L` or `m`; `Z = wilsonPartitionFunction 2 L β`, `W = wordZ w β` with `w` the seam, `ε = 1 - e^{-2β}`,
`X = 1152 ε`; `M = wordMass L β = Z/2`, `a = wordSpin w β = √(Z² - W²)/2`.

* **`sheet_levels`**: the outer level of the sheet's pair is `(Z + W)/2` and the inner one `(Z - W)/2`, at every `β` and side.
  `sheet_levels_flux`: they are `RH.OneBox.noFluxZ` and `RH.OneBox.fluxZ` of the box `m⁴`, the weights of the states with no
  flux and with odd flux.
* **`word_hole`**: whenever `W ≤ Z`, for any word `w`, the horizons of `(M, a)` are `(Z ± W)/2`, the mined share `1 - irrShare`
  is `(Z - W)/(2 Z)` and `(a/M)² = 1 - (W/Z)²`. **`sheet_hole`**: on an even side, at every `β`, this is the hole of the sheet's
  cell.
* **`sheet_mined_le`**, **`sheet_spin_sq_le`**, **`sheet_horizon_ratio_le`**: for `β ≥ 0` and `576 ε ≤ ½` the mined share is at
  most `½ X^(m²)`, the spin squared at most `2 X^(m²)` and `r₋/r₊` at most `X^(m²)`. `seam_hole_le` is the three for the seam of
  any pair of directions at any place, on any side `L ≥ 2`. `seam_spin_tendsto`: for `576 ε < ½` the spin goes to `0` as the side
  grows.
* `sheet_spin_vs_stiffness`: `(a/M)²/4 ≤ pairStiff ≤ (a/M)²/2`. **`wilson_le_sheet_spin`**: at every `β`, on an even side,
  `|⟨W(R × T)⟩| ≤ (4^t + 1) ((a/M)²/2)^t`, `t = R T/m²`. ym_gap has the same bound on OpenAI's whole construction as
  `SpinWilson.wilson_le_spinSq`.
* `twistedZ_eq_wordZ`: 't Hooft's twisted partition function of a class `n` is `wordZ` of its sheets.
  **`wordZ_planeSeam_eq_seamZ`**: the seams of the six pairs of directions, at every place, have one partition function (the
  symmetry `RH.TwinObjects.twistedZ_symm` of the axes). `seam_levels`: so all six holes are the flux hole of the box.

**Against the hole of the doubled box** (`RH.YmChainJoins.BoxHole`, spin squared `2 · boxDefect`). That hole is read off a doubling
of the time period and this one off a twist; they are not one hole, but on `β ≥ 0` the flux weight ties them:

* `box_flux_mined_le`: on the box `L₀ × (2L₀)³`, for every `SU(N)` and `z` with `z² = 1`, the mined share of the flux hole is at
  most half the spin squared of a `BoxHole`.
* **`sheet_vs_box`**: on the side `2L₀`, with `s` the spin of a `BoxHole` at `L₀`, the mined share of the seam's hole is at most
  `(s²/2)² / (1 - s²/2)`: the period doubles, so the flux weight is squared. `seam_deficit_le_boxDefect` is this without a hole.
  **`wilson_le_boxDefect`**: so the Wilson loops on the side `2L₀` are bounded by `boxDefect` at every `β ≥ 0`.
* No bound the other way is here: `RH.OneBox.boxDefect_le` has also the defect of the sector with no flux, which a twist does not
  see.

Test for triviality: `word_hole`, `sheet_hole` and `sheet_spin_vs_stiffness` are changes of variable from `(Z, W)` to `(M, a)`;
they say nothing on `W`. The bounds with `X` are `word_deficit_pow` in these variables. What is not a change of variable:
`W ≤ Z` (reflection positivity on an even side, positivity of the transfer kernel for `β ≥ 0`), `wordZ_planeSeam_eq_seamZ`,
`sheet_vs_box`, and the Wilson bounds (Tomboulis–Yaffe).

What is not here: weak coupling for the bounds with `X`.

On the proof path: `dag/plans/2026-12-25_big_picture.md` §10.15 names the share of the time sheet's hole that can be mined as the
open number of confinement. At strong coupling it is exponentially small in the area, `sheet_mined_le`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory Filter Topology StatementsV3 RH.CubeGlue RH.OneBox RH.CentreFlux RH.OpenaiLawBridge RH.PenroseProcess
open RH.KerrComplexTime (rp rm)
open RH.YmChainJoins (BoxHole boxHole_spin seamZ_eq_twistedZ fluxZ_eq_fourier)
open YMCentre.Toy2D YMCentre.Twist YMCentre.Twist.ElectricRP
open YMCentre.Compactified (halfReTr)
open YangMills (timeAxis Axis Site Directions wilsonLaw)
open YangMills.VortexMerge (sheet)
open YangMills.WilsonDoubling (coreHaar rect)
open YangMills.StiffnessPair (cellX cellY cellX_add_cellY)
open YangMills.ErgoStiffness (pairStiff)

/-! ## The hole of two weights -/

theorem sqrt_levels (Z W : ℝ) : √((Z + W) / 2 * ((Z - W) / 2)) = √(Z ^ 2 - W ^ 2) / 2 := by
  rw [show (Z + W) / 2 * ((Z - W) / 2) = (Z ^ 2 - W ^ 2) / 2 ^ 2 by ring, Real.sqrt_div' _ (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- For `0 ≤ W ≤ Z` the hole with `M = Z/2`, `a = √(Z² - W²)/2` has the horizons `(Z ± W)/2`, the mined share `(Z - W)/(2Z)` and
`(a/M)² = 1 - (W/Z)²`. -/
theorem hole_of_weights {Z W : ℝ} (hZ : 0 < Z) (hW : 0 ≤ W) (h : W ≤ Z) :
    rp (Z / 2) (√(Z ^ 2 - W ^ 2) / 2) = (Z + W) / 2 ∧ rm (Z / 2) (√(Z ^ 2 - W ^ 2) / 2) = (Z - W) / 2 ∧
      1 - irrShare (Z / 2) (√(Z ^ 2 - W ^ 2) / 2) = (Z - W) / (2 * Z) ∧
      (√(Z ^ 2 - W ^ 2) / 2 / (Z / 2)) ^ 2 = 1 - (W / Z) ^ 2 := by
  have hM : ((Z + W) / 2 + (Z - W) / 2) / 2 = Z / 2 := by ring
  have hy : 0 ≤ (Z - W) / 2 := by linarith
  have hxy : (Z - W) / 2 ≤ (Z + W) / 2 := by linarith
  have h1 := rp_pair hy hxy
  have h2 := irrShare_pair hy hxy (by linarith)
  rw [hM, sqrt_levels] at h1 h2
  refine ⟨h1.1, h1.2, ?_, ?_⟩
  · rw [h2, sub_sub_cancel, pairStiff, show (Z + W) / 2 + (Z - W) / 2 = Z by ring, div_div]
  · have h3 : 0 ≤ Z ^ 2 - W ^ 2 := by nlinarith
    rw [div_div_div_cancel_right₀ (two_ne_zero' ℝ), div_pow, Real.sq_sqrt h3, div_pow, sub_div, div_self (by positivity)]

/-- A bound `Z - W ≤ Z B` on that hole. -/
theorem hole_bounds {Z W B : ℝ} (hZ : 0 < Z) (hW : 0 ≤ W) (h : W ≤ Z) (hB : Z - W ≤ Z * B) :
    1 - irrShare (Z / 2) (√(Z ^ 2 - W ^ 2) / 2) ≤ 1 / 2 * B ∧ (√(Z ^ 2 - W ^ 2) / 2 / (Z / 2)) ^ 2 ≤ 2 * B ∧
      rm (Z / 2) (√(Z ^ 2 - W ^ 2) / 2) / rp (Z / 2) (√(Z ^ 2 - W ^ 2) / 2) ≤ B := by
  obtain ⟨h1, h2, h3, h4⟩ := hole_of_weights hZ hW h
  have hB0 : 0 ≤ B := by
    by_contra hc
    nlinarith [mul_neg_of_pos_of_neg hZ (not_le.1 hc)]
  rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · have hu : 1 - W / Z ≤ B := by
      rw [one_sub_div hZ.ne', div_le_iff₀ hZ]
      linarith
    have hu1 : W / Z ≤ 1 := (div_le_one hZ).2 h
    nlinarith [div_nonneg hW hZ.le]
  · rw [div_div_div_cancel_right₀ (two_ne_zero' ℝ), div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hB0 hW]

/-- The mined share lies between a quarter and a half of the spin squared. -/
theorem share_vs_spin {Z W : ℝ} (hZ : 0 < Z) (hW : 0 ≤ W) (h : W ≤ Z) :
    (1 - (W / Z) ^ 2) / 4 ≤ (Z - W) / (2 * Z) ∧ (Z - W) / (2 * Z) ≤ (1 - (W / Z) ^ 2) / 2 := by
  have e : (Z - W) / (2 * Z) = (1 - W / Z) / 2 := by field_simp
  have h0 := div_nonneg hW hZ.le
  have h1 := (div_le_one hZ).2 h
  rw [e]
  constructor <;> nlinarith

/-! ## The hole of a word -/

variable {L : ℕ} [NeZero L]

/-- The mass of the hole of a word on the faces: half the partition function. -/
def wordMass (L : ℕ) [NeZero L] (β : ℝ) : ℝ := wilsonPartitionFunction 2 L β / 2

/-- The spin parameter of the hole of the word `w`: `√(Z² - W²)/2`, `W` the partition function twisted by `w`. -/
def wordSpin (w : Face L → ZMod 2) (β : ℝ) : ℝ := √(wilsonPartitionFunction 2 L β ^ 2 - wordZ w β ^ 2) / 2

/-- **The hole of a word**, whenever its twist does not raise the partition function. -/
theorem word_hole (w : Face L → ZMod 2) {β : ℝ} (h : wordZ w β ≤ wilsonPartitionFunction 2 L β) :
    rp (wordMass L β) (wordSpin w β) = (wilsonPartitionFunction 2 L β + wordZ w β) / 2 ∧
      rm (wordMass L β) (wordSpin w β) = (wilsonPartitionFunction 2 L β - wordZ w β) / 2 ∧
      1 - irrShare (wordMass L β) (wordSpin w β) =
        (wilsonPartitionFunction 2 L β - wordZ w β) / (2 * wilsonPartitionFunction 2 L β) ∧
      (wordSpin w β / wordMass L β) ^ 2 = 1 - (wordZ w β / wilsonPartitionFunction 2 L β) ^ 2 :=
  hole_of_weights (wilsonPartitionFunction_pos 2 L β) (wordZ_nonneg w) h

/-! ## The seams of the six pairs are one twist -/

/-- **'t Hooft's twisted partition function is `wordZ` of the sheets of the class.** -/
theorem twistedZ_eq_wordZ (n : Tw) (β : ℝ) :
    twistedZ L β n = wordZ (fun p : Face L => twBit n p.1 p.2.1.1 p.2.1.2) β := by
  unfold twistedZ wordZ
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have hS : twistedAction n U =
      ∑ p : Face L, (1 - halfReTr (cs (twBit n p.1 p.2.1.1 p.2.1.2) * hol U p)) := by
    unfold twistedAction sgnAction
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_pairs_lt (fun μ ν => 1 - (-1 : ℝ) ^ (twBit n x μ ν).val * (rtr (plaquetteHolonomy U x μ ν) / 2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [halfReTr_cs_mul]
    rfl
  simp only [hS]
  rw [← neg_mul, Finset.mul_sum, Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [plaqWeight, ← Real.exp_add]
  congr 1
  ring

omit [NeZero L] in
/-- The sheet of the class with one unit on the plane of `r` is the seam of `r` at `(0, 0)`. -/
theorem twBit_single (r : Pair) (p : Face L) :
    twBit (RH.TwinObjects.Fano.single (plane r.1.1 r.1.2)) p.1 p.2.1.1 p.2.1.2 = planeSeam r 0 0 p := by
  have key : ∀ r s : Pair, (RH.TwinObjects.Fano.single (plane r.1.1 r.1.2) (plane s.1.1 s.1.2) : ZMod 2) =
      if s = r then 1 else 0 := by decide
  unfold twBit planeSeam
  rw [key]
  by_cases h : p.2 = r
  · subst h; simp
  · simp [h]

/-- A permutation of the axes takes the plane `(0, 1)` to any plane. -/
theorem exists_act_single (r : Pair) : ∃ σ : Equiv.Perm (Fin 4),
    act σ (RH.TwinObjects.Fano.single 0) = RH.TwinObjects.Fano.single (plane r.1.1 r.1.2) := by
  revert r
  decide

/-- **The seam of every pair of directions, at every place, has the partition function of the seam of the twist.** -/
theorem wordZ_planeSeam_eq_seamZ (r : Pair) (a b : ZMod L) (β : ℝ) :
    wordZ (planeSeam r a b) β = seamZ 2 L negOne β := by
  obtain ⟨σ, hσ⟩ := exists_act_single r
  rw [wordZ_planeSeam r β a b 0 0, seamZ_eq_twistedZ, ← RH.TwinObjects.twistedZ_symm (L := L) β σ, hσ, twistedZ_eq_wordZ]
  simp only [twBit_single]

/-- **The two levels of a seam are the flux sectors of the box**: no flux outside, odd flux inside. -/
theorem seam_levels (r : Pair) (a b : ZMod L) (β : ℝ) :
    noFluxZ 2 negOne_central negOne_sq β L L L L = (wilsonPartitionFunction 2 L β + wordZ (planeSeam r a b) β) / 2 ∧
      fluxZ 2 negOne_central negOne_sq β L L L L = (wilsonPartitionFunction 2 L β - wordZ (planeSeam r a b) β) / 2 := by
  have h0 : twistedZ L β 0 = wilsonPartitionFunction 2 L β := by
    rw [← wordZ_zero, twistedZ_eq_wordZ]
    congr 1
    funext p
    unfold twBit
    split_ifs <;> rfl
  obtain ⟨h1, h2⟩ := fluxZ_eq_fourier (L := L) β
  rw [wordZ_planeSeam_eq_seamZ, seamZ_eq_twistedZ, h1, h2, h0]
  exact ⟨rfl, rfl⟩

/-- For `β ≥ 0` and a side of at least two, no seam raises the partition function. -/
theorem wordZ_planeSeam_le (hL : 2 ≤ L) (r : Pair) (a b : ZMod L) {β : ℝ} (hβ : 0 ≤ β) :
    wordZ (planeSeam r a b) β ≤ wilsonPartitionFunction 2 L β := by
  have h := fluxZ_nonneg (hz := negOne_central) (hz2 := negOne_sq) hβ hL L L L
  rw [(seam_levels r a b β).2] at h
  linarith

/-- **The hole of a seam at strong coupling**: mined share, spin squared and ratio of the horizons fall with the area. -/
theorem seam_hole_le (hL : 2 ≤ L) (r : Pair) (a b : ZMod L) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    1 - irrShare (wordMass L β) (wordSpin (planeSeam r a b) β) ≤
        1 / 2 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (L ^ 2) ∧
      (wordSpin (planeSeam r a b) β / wordMass L β) ^ 2 ≤
        2 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (L ^ 2) ∧
      rm (wordMass L β) (wordSpin (planeSeam r a b) β) / rp (wordMass L β) (wordSpin (planeSeam r a b) β) ≤
        (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (L ^ 2) :=
  hole_bounds (wilsonPartitionFunction_pos 2 L β) (wordZ_nonneg _) (wordZ_planeSeam_le hL r a b hβ)
    (by simpa only [one_mul] using word_deficit_pow r a b hβ h)

/-- **At strong coupling the seam's hole tends to the hole with no spin** as the side grows. -/
theorem seam_spin_tendsto (r : Pair) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) < 1 / 2) :
    Tendsto (fun k : ℕ => (wordSpin (planeSeam (L := k + 2) r 0 0) β / wordMass (k + 2) β) ^ 2) atTop (𝓝 0) := by
  have hX : 0 ≤ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) :=
    mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ))
  have hX1 : 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) < 1 := by linarith
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one hX hX1).const_mul 2
  rw [mul_zero] at hg
  refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) hg
  refine (seam_hole_le (L := k + 2) (by omega) r 0 0 hβ h.le).2.1.trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hX hX1.le (by nlinarith)) zero_le_two

/-! ## The time sheet -/

/-- **The levels of the time sheet's pair**: the outer one is `(Z + W)/2`, the inner one `(Z - W)/2`. -/
theorem sheet_levels {m : ℕ+} (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) :
    cellX β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p) =
        (wilsonPartitionFunction 2 m β + wordZ (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β) / 2 ∧
      cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p) =
        (wilsonPartitionFunction 2 m β - wordZ (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β) / 2 := by
  have hZ := wilsonPartitionFunction_pos 2 m β
  have h1 := cellX_add_cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p)
  rw [cellZ_one_eq_wilsonZ, wilsonZ_su2] at h1
  have h2 := pairStiff_sheet (m := m) β hi
  rw [pairStiff, h1, div_eq_div_iff hZ.ne' (by positivity)] at h2
  have h3 := mul_right_cancel₀ hZ.ne' (show
    cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p) * 2 *
      wilsonPartitionFunction 2 m β = _ by rw [← h2]; ring)
  constructor <;> linarith

/-- **The levels of the time sheet's pair are the flux sectors of the box**: the outer level is the weight of the states with no
flux, the inner level the weight of the states with odd flux. -/
theorem sheet_levels_flux {m : ℕ+} (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) :
    cellX β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p) =
        noFluxZ 2 negOne_central negOne_sq β m m m m ∧
      cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p) =
        fluxZ 2 negOne_central negOne_sq β m m m m := by
  obtain ⟨h1, h2⟩ := seam_levels (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0 β
  rw [h1, h2]
  exact sheet_levels β hi

/-- On an even side the sheet does not raise the partition function, at every `β`. -/
theorem sheet_word_le {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) :
    wordZ (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β ≤ wilsonPartitionFunction 2 m β := by
  have h := (sheet_pair_is_hole hL β isScalar_negPub negPub_mul_self neg_one_eq_chi hi).1
  rw [(sheet_levels β hi).2] at h
  linarith

/-- **The hole of the time sheet**, on an even side at every `β`: its mass and spin parameter are those of the sheet's cell, and
its horizons, mined share and spin are those of the word. -/
theorem sheet_hole {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) :
    let x := cellX β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p)
    let y := cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p)
    let Z := wilsonPartitionFunction 2 m β
    let w := planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0
    (x + y) / 2 = wordMass m β ∧ √(x * y) = wordSpin w β ∧
      rp (wordMass m β) (wordSpin w β) = x ∧ rm (wordMass m β) (wordSpin w β) = y ∧
      1 - irrShare (wordMass m β) (wordSpin w β) = (Z - wordZ w β) / (2 * Z) ∧
      (wordSpin w β / wordMass m β) ^ 2 = 1 - (wordZ w β / Z) ^ 2 := by
  intro x y Z w
  have hx : x = (Z + wordZ w β) / 2 := (sheet_levels β hi).1
  have hy : y = (Z - wordZ w β) / 2 := (sheet_levels β hi).2
  obtain ⟨h1, h2, h3, h4⟩ := word_hole w (sheet_word_le hL β hi)
  rw [hx, hy]
  exact ⟨by unfold wordMass; ring, sqrt_levels _ _, h1, h2, h3, h4⟩

/-- **What can be mined from the hole of the time sheet is exponentially small in the area**, at strong coupling. -/
theorem sheet_mined_le {m : ℕ+} (hm : 2 ≤ m.val) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {i : Axis} (hi : i ≠ timeAxis) :
    1 - irrShare (wordMass m β) (wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β) ≤
      1 / 2 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (m.val ^ 2) :=
  (seam_hole_le (L := m) hm _ 0 0 hβ h).1

/-- **The spin of the sheet's hole is exponentially small in the area**, at strong coupling. -/
theorem sheet_spin_sq_le {m : ℕ+} (hm : 2 ≤ m.val) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {i : Axis} (hi : i ≠ timeAxis) :
    (wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β / wordMass m β) ^ 2 ≤
      2 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (m.val ^ 2) :=
  (seam_hole_le (L := m) hm _ 0 0 hβ h).2.1

/-- **The inner horizon of the sheet's hole shrinks against the outer one exponentially in the area**, at strong coupling. -/
theorem sheet_horizon_ratio_le {m : ℕ+} (hm : 2 ≤ m.val) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {i : Axis} (hi : i ≠ timeAxis) :
    rm (wordMass m β) (wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β) /
        rp (wordMass m β) (wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β) ≤
      (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (m.val ^ 2) :=
  (seam_hole_le (L := m) hm _ 0 0 hβ h).2.2

/-- **The stiffness of the sheet against the spin of its hole**: `(a/M)²/4 ≤ pairStiff ≤ (a/M)²/2`, on an even side at every
`β`. -/
theorem sheet_spin_vs_stiffness {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) :
    (wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β / wordMass m β) ^ 2 / 4 ≤
        pairStiff (cellX β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p))
          (cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p)) ∧
      pairStiff (cellX β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p))
          (cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p)) ≤
        (wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β / wordMass m β) ^ 2 / 2 := by
  have hle := sheet_word_le hL β hi
  rw [pairStiff_sheet β hi, (word_hole _ hle).2.2.2]
  exact share_vs_spin (wilsonPartitionFunction_pos 2 m β) (wordZ_nonneg _) hle

/-- **The Wilson loops are bounded by the spin of the sheet's hole**, at every `β`:
`|⟨W(R × T)⟩| ≤ (4^t + 1) ((a/M)²/2)^t`, `t = R T/m²`. -/
theorem wilson_le_sheet_spin {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis)
    (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))‖ ≤
      ((4 : ℝ) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) + 1) *
        ((wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β / wordMass m β) ^ 2 / 2)
          ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) := by
  have hZ := wilsonPartitionFunction_pos 2 m β
  have hle := sheet_word_le hL β hi
  refine wilson_le_of_word_deficit hL β hi p q' R T hR hT hq' ?_
  have h := (share_vs_spin hZ (wordZ_nonneg _) hle).2
  rw [← (word_hole _ hle).2.2.2, div_le_iff₀ (by positivity)] at h
  linarith

/-! ## Against the hole of the doubled box -/

/-- **On the box `L₀ × (2L₀)³` the mined share of the flux hole is at most half the spin squared of the doubling's hole.** -/
theorem box_flux_mined_le {N : ℕ} {z : SUN N} {hz : ∀ g, z * g = g * z} {hz2 : z * z = 1} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ}
    (hL₀ : 2 ≤ L₀) {M a : ℝ} (hh : BoxHole N β L₀ M a) :
    1 - irrShare ((noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) + fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) / 2)
        (√(noFluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) * fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀))) ≤
      (a / M) ^ 2 / 2 := by
  have : NeZero L₀ := ⟨by omega⟩
  have h0 := fluxZ_nonneg (hz := hz) (hz2 := hz2) hβ hL₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h1 := fluxZ_lt (hz := hz) (hz2 := hz2) (β := β) L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h2 := fluxFrac_le_boxDefect (hz := hz) (hz2 := hz2) hβ hL₀
  rw [irrShare_pair h0 h1.le (h0.trans_lt h1), pairStiff, ← boxZ_eq_sec, boxHole_spin hh]
  unfold fluxFrac at h2
  linarith

/-- **The deficit of a seam on the side `2L₀` against the defect of the box at `L₀`**: at most `D²/(1 - D)`, at every `β ≥ 0`. -/
theorem seam_deficit_le_boxDefect {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hL : L = 2 * L₀) (r : Pair) (a b : ZMod L) {β : ℝ} (hβ : 0 ≤ β) :
    (wilsonPartitionFunction 2 L β - wordZ (planeSeam r a b) β) / (2 * wilsonPartitionFunction 2 L β) ≤
      boxDefect 2 β L₀ ^ 2 / (1 - boxDefect 2 β L₀) := by
  have : NeZero L₀ := ⟨by omega⟩
  obtain ⟨hN, hF⟩ := seam_levels r a b β
  have hZ : boxZ 2 β L L L L = wilsonPartitionFunction 2 L β := by
    rw [boxZ_eq_sec 2 negOne_central negOne_sq, hN, hF]; ring
  have e : (wilsonPartitionFunction 2 L β - wordZ (planeSeam r a b) β) / (2 * wilsonPartitionFunction 2 L β) =
      fluxZ 2 negOne_central negOne_sq β L L L L / boxZ 2 β L L L L := by
    rw [hF, hZ, div_div]
  rw [e]
  clear e hZ hN hF
  subst hL
  have hZ₁ : 0 < boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have hZ₂ : 0 < boxZ 2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have hF₂ : fluxZ 2 negOne_central negOne_sq β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) ≤
      fluxZ 2 negOne_central negOne_sq β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 :=
    ((boxTwist 2 negOne_central negOne_sq β (2 * L₀) (2 * L₀) (2 * L₀)).spectral_sec (siteKernel_symm _ β)
      (siteKernel_nonneg _ hβ) (by norm_num)).sq_le hL₀
  have hf0 := fluxFrac_nonneg (hz := negOne_central) (hz2 := negOne_sq) hβ hL₀
  have hf := fluxFrac_le_boxDefect (hz := negOne_central) (hz2 := negOne_sq) hβ hL₀
  have hD : 1 - boxDefect 2 β L₀ =
      boxZ 2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 := by
    unfold boxDefect; ring
  have hD0 : 0 < 1 - boxDefect 2 β L₀ := by rw [hD]; positivity
  calc _ ≤ fluxZ 2 negOne_central negOne_sq β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 /
          boxZ 2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) := div_le_div_of_nonneg_right hF₂ hZ₂.le
    _ = fluxFrac 2 negOne_central negOne_sq β L₀ ^ 2 / (1 - boxDefect 2 β L₀) := by
        rw [hD, fluxFrac]
        field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hf0 hf 2) hD0.le

/-- **The sheet's hole against the box's hole**: with `s/M` the spin of a hole of the box at `L₀`, what can be mined from the hole
of a seam on the side `2L₀` is at most `(s²/2M²)² / (1 - s²/2M²)`. -/
theorem sheet_vs_box {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hL : L = 2 * L₀) (r : Pair) (a b : ZMod L) {β : ℝ} (hβ : 0 ≤ β) {M s : ℝ}
    (hh : BoxHole 2 β L₀ M s) :
    1 - irrShare (wordMass L β) (wordSpin (planeSeam r a b) β) ≤ ((s / M) ^ 2 / 2) ^ 2 / (1 - (s / M) ^ 2 / 2) := by
  rw [(word_hole _ (wordZ_planeSeam_le (by omega) r a b hβ)).2.2.1, boxHole_spin hh, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  exact seam_deficit_le_boxDefect hL₀ hL r a b hβ

/-- **The box defect bounds the Wilson loops of the doubled side**, at every `β ≥ 0`: with `D = boxDefect 2 β L₀`, on the side
`2L₀`, `|⟨W(R × T)⟩| ≤ (4^t + 1) (D²/(1 - D))^t`. -/
theorem wilson_le_boxDefect {m : ℕ+} {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hL : m.val = 2 * L₀) {β : ℝ} (hβ : 0 ≤ β) {i : Axis}
    (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))‖ ≤
      ((4 : ℝ) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) + 1) *
        (boxDefect 2 β L₀ ^ 2 / (1 - boxDefect 2 β L₀)) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) := by
  have hZ := wilsonPartitionFunction_pos 2 m β
  have h := seam_deficit_le_boxDefect (L := m) hL₀ hL (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0 hβ
  rw [div_le_iff₀ (by positivity)] at h
  have h2 := wilson_le_of_word_deficit hL β hi p q' R T hR hT hq'
    (δ := 2 * (boxDefect 2 β L₀ ^ 2 / (1 - boxDefect 2 β L₀))) (by linarith)
  rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h2

end RH.ToricCode
