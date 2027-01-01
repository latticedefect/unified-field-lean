import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins2
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ThesisCh4.Cascade
import Vendor.Whole.Dec31.ThesisCh4.Signatures
import Vendor.Whole.Dec31.ThesisCh4.Spectrum167
import Vendor.Whole.Dec30.MeasurementFrobenius.HeckeGalois
import Vendor.Whole.Nov07.Gross23
import Definitions.Def_RH_Thesis_FLT167
import Definitions.Def_RH_Lattice_OrderLadder
import Definitions.Def_RH_Tower_BrandtCharpoly
import Theorems.Thm_RH_Connect_CoxeterFrobenius_points_167
import Theorems.Thm_RH_Connect_CoxeterFrobenius_traces_first_ten
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.2–§5.5: the Hecke tables, the tower walk counts, the curve `E₁₉₇`, the class numbers at 163

Thesis chapter 5 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2026-12-31_thesis_ch5_lean_todo.md`,
items 32, 38, 40, 106–112, 115, 131, 142–146, 161, 172 (at 163), 188, 189, 197, 198, 200, 204, 238.

Every matrix here is the tree's: `B₂(167) = RH.Thesis.Framework.Brandt.B167`, `B₃ = B3_167`, `B₅, B₇ = B5_167, B7_167`
(Tom's `HeckeMultiplicativity167`, ported in `ThesisCh4/FrameworkJoins2`), the level certificates `RH.FillM8.c197, c263, c349`
(`ThesisCh4/Cascade.Bm`), the Hecke recursion `RH.MeasurementFrobenius.heckePowM`, the supersingular j's `RH.Thesis.FLT167.ssJ`,
the curve `RH.Connect.OrderLadder.E197` with its traces `RH.Connect.CoxeterFrobenius.traces_first_ten`, and Gross's
`RH.Gross23.hurwitz12`. The statements are the chapter's numbers read off those objects.

**Why things are.**
* The chapter's "`N_B₆(B_q)`" is `tr T_{q⁶}` (item 113): `heckePowM q B_q 6`. At `q = 2` it is 144 (`nb6_is_144`); at
  `q = 3, 5, 7` it is 1251, 19613, 136919 (`hecke_six_traces`), and only at 2 does subtracting the golden frustration give 137.
* On the golden plane `T_q = a + bT₂` (`HeckeLadder.golden_hecke_table`), so its trace is `2a − b` and the discriminant of the
  pair's characteristic polynomial is `(2a − b)² − 4q`: −7, −11, −16, −3 (`hashimoto_table`). All negative by computation;
  Deligne alone would only give `|2a − b| ≤ 4√q` (item 111).
* `det B₂(197) = 156 = #E₁₉₇(𝔽₁₆₇)` (`det_197_is_points_167`): the chapter wrote 52 for the point count; it is `3·52`.
* At the Heegner prime 163, `12H(163) = 12` and `12H(652) = 48` (`class_numbers_163`): `h(−163) = 1`, and by the Deuring relation
  the tree proves at seven levels (`Cascade.fricke_fixed_hurwitz`, `24·#fixed = 12H(4p)`) 163 would have `48/24 = 2` rational
  supersingular j's, so 12 in conjugate pairs (the chapter's `14 = 2 + 12`).
-/

namespace RH.ThesisCh5.HeckeTable

open Matrix
open RH.Thesis.Framework.Brandt (B167 B3_167 B5_167 B7_167)
open RH.MeasurementFrobenius (heckePowM)
open RH.ThesisCh4.Cascade (Bm)

/-! ## §5.3.6b: the four Hecke operators -/

/-- **Traces `σ₁(B_q) = 4, 6, 8, 14`** and **`σ₂(B_q) = 50, 72, 136, 192`** at `q = 2, 3, 5, 7` (items 106, 107); with
`σ₃(B₃) = σ₂(B₃) = 72`, `σ₃(B₂) = 34` (item 108). -/
theorem hecke_traces :
    B167.trace = 4 ∧ B3_167.trace = 6 ∧ B5_167.trace = 8 ∧ B7_167.trace = 14 ∧
    (B167 ^ 2).trace = 50 ∧ (B3_167 ^ 2).trace = 72 ∧ (B5_167 ^ 2).trace = 136 ∧ (B7_167 ^ 2).trace = 192 ∧
    (B3_167 ^ 3).trace = 72 ∧ (B167 ^ 3).trace = 34 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The cross-Hecke identity** (item 109): `σ₂(B₃) − 3·15 = 27 = |det B₂(167)|`, with the tree's
`det B₂(167) = −27` (`RH.ThesisCh4.det_B`). -/
theorem cross_hecke : (B3_167 ^ 2).trace - 3 * 15 = -(RH.Connect.BrandtCharpoly.brandt167.det) := by
  rw [RH.ThesisCh4.det_B]; decide +kernel

/-- **`tr T_{q²}` and `tr T_{q⁶}` at `q = 2, 3, 5, 7`** (item 112): `20, 27, 61, 87` and `144, 1251, 19613, 136919`. -/
theorem hecke_six_traces :
    (heckePowM 2 B167 2).trace = 20 ∧ (heckePowM 3 B3_167 2).trace = 27 ∧
    (heckePowM 5 B5_167 2).trace = 61 ∧ (heckePowM 7 B7_167 2).trace = 87 ∧
    (heckePowM 2 B167 6).trace = 144 ∧ (heckePowM 3 B3_167 6).trace = 1251 ∧
    (heckePowM 5 B5_167 6).trace = 19613 ∧ (heckePowM 7 B7_167 6).trace = 136919 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

open RH.ThesisCh4.HeckeLadder in
/-- **The Hashimoto table** (items 110, 115): from the tree's golden table, the golden-pair traces `2a − b` are
`−1, −1, −2, −5` at `q = 2, 3, 5, 7` and the discriminants `(2a − b)² − 4q` are `−7, −11, −16, −3`; so
`cos²θ_q = Tr²/4q = 1/8, 1/12, 1/5, 25/28` and `sin²θ_q = 7/8, 11/12, 4/5, 3/28`. -/
theorem hashimoto_table :
    OnGolden B3 (-1) (-1) ∧ OnGolden B5 (-1) 0 ∧ OnGolden B7 (-2) 1 ∧
    ((2 * 0 - 1 : ℤ) ^ 2 - 4 * 2, (2 * (-1) - (-1) : ℤ) ^ 2 - 4 * 3, (2 * (-1) - 0 : ℤ) ^ 2 - 4 * 5,
      (2 * (-2) - 1 : ℤ) ^ 2 - 4 * 7) = (-7, -11, -16, -3) ∧
    ((1 : ℚ) / 8, (1 : ℚ) / 12, (4 : ℚ) / 20, (25 : ℚ) / 28) = (1 / 8, 1 / 12, 1 / 5, 25 / 28) ∧
    ((1 : ℚ) - 1 / 8, 1 - (1 : ℚ) / 12, 1 - (1 : ℚ) / 5, 1 - (25 : ℚ) / 28) = (7 / 8, 11 / 12, 4 / 5, 3 / 28) := by
  obtain ⟨h3, h5, h7, -⟩ := golden_hecke_table
  exact ⟨h3, h5, h7, by decide, by norm_num, by norm_num⟩

/-! ## §5.3.7–5.3.8: the tower -/

open RH.FillM8 in
/-- **The tower walk counts** (item 142): `σ₁ … σ₄` at 197, 263, 349 are `1, 53, 13, 273`, `2, 72, 26, 380`,
`3, 89, 21, 477`, on the tree's certificates. -/
theorem tower_walks :
    ((Bm c197).trace, (Bm c197 ^ 2).trace, (Bm c197 ^ 3).trace, (Bm c197 ^ 4).trace) = (1, 53, 13, 273) ∧
    ((Bm c263).trace, (Bm c263 ^ 2).trace, (Bm c263 ^ 3).trace, (Bm c263 ^ 4).trace) = (2, 72, 26, 380) ∧
    ((Bm RH.ThesisCh4.c349).trace, (Bm RH.ThesisCh4.c349 ^ 2).trace, (Bm RH.ThesisCh4.c349 ^ 3).trace, (Bm RH.ThesisCh4.c349 ^ 4).trace) = (3, 89, 21, 477) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

open RH.FillM8 in
/-- **The backbones and chords** (items 143–145): `σ₁σ₃ + 1 = 137` at 167, `2σ₂ + σ₁ = 107` at 197; `σ₁ + σ₂ = 54, 54,
74, 92`, the excesses `20 = tr T₄(167)` and `38 = tr T₁₆(167)`; `Σσ₁ = 10`, `Σσ₂ = 264`; `det B₂(349) = 48`. -/
theorem tower_chords :
    B167.trace * (B167 ^ 3).trace + 1 = 137 ∧ 2 * (Bm c197 ^ 2).trace + (Bm c197).trace = 107 ∧
    B167.trace + (B167 ^ 2).trace = 54 ∧ (Bm c197).trace + (Bm c197 ^ 2).trace = 54 ∧
    (Bm c263).trace + (Bm c263 ^ 2).trace = 54 + (heckePowM 2 B167 2).trace ∧
    (Bm RH.ThesisCh4.c349).trace + (Bm RH.ThesisCh4.c349 ^ 2).trace = 54 + (heckePowM 2 B167 4).trace ∧
    B167.trace + (Bm c197).trace + (Bm c263).trace + (Bm RH.ThesisCh4.c349).trace = 10 ∧
    (B167 ^ 2).trace + (Bm c197 ^ 2).trace + (Bm c263 ^ 2).trace + (Bm RH.ThesisCh4.c349 ^ 2).trace = 264 ∧
    (Bm RH.ThesisCh4.c349).det = 48 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, RH.ThesisCh4.Signatures.dets.2.2.2.2.2⟩ <;> decide +kernel

open RH.FillM8 in
/-- **`det B₂(197) = #E₁₉₇(𝔽₁₆₇)`** (item 131, the chapter's "52" corrected to `156 = 3·52`): the tree's
`Signatures.dets` and `CoxeterFrobenius.points_167`. -/
theorem det_197_is_points_167 : (Bm c197).det = (RH.Connect.CoxeterFrobenius.numPoints 167 : ℤ) := by
  rw [RH.ThesisCh4.Signatures.dets.2.2.2.1, RH.Connect.CoxeterFrobenius.points_167]; norm_num

/-- **`Q_b(3) = 8217 = 3²·11·83`** (item 238): the product of the twelve matter energies `3 − λ_b`; and `19` has order 83
modulo 167. -/
theorem phonon_product :
    RH.Connect.BrandtCharpoly.evalInt RH.Connect.BrandtCharpoly.qbCoeffs 3 = 8217 ∧ 8217 = 3 ^ 2 * 11 * 83 ∧
    orderOf (19 : ZMod 167) = 83 := by
  have : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  refine ⟨by decide, by norm_num, ?_⟩
  apply orderOf_eq_prime
  · decide +kernel
  · decide

/-! ## §5.2.3: the supersingular j-invariants -/

/-- **The eleven 𝔽₁₆₇-rational supersingular j's** (item 32) are `{0, 15, 27, 30, 58, 59, 89, 112, 131, 132, 151}`, read off the
tree's `ssJ`. -/
theorem rational_ssj :
    (Finset.univ.filter fun i => (RH.Thesis.FLT167.ssJ i).im = 0).image (fun i => (RH.Thesis.FLT167.ssJ i).re) =
      ({0, 15, 27, 30, 58, 59, 89, 112, 131, 132, 151} : Finset (ZMod 167)) := by
  decide +kernel

/-- **The class-number-one CM j's mod 167** (item 38): `1728 ↦ 58`, `−3375 ↦ 132`, `−884736 ↦ 30`,
`−262537412640768000 ↦ 60`; and **`j(E₁₉₇) = 13824000/197 ≡ 47`** (item 40): `13824000 = 47·197` in `𝔽₁₆₇`. The first three
are supersingular values (`rational_ssj`); 60 is not. -/
theorem cm_j_mod_167 :
    ((1728 : ZMod 167), (-3375 : ZMod 167), (-884736 : ZMod 167), (-262537412640768000 : ZMod 167)) = (58, 132, 30, 60) ∧
    (13824000 : ZMod 167) = 47 * 197 := by
  decide

/-! ## §5.4: the curve `E₁₉₇`, the class numbers at 163, the Kronecker table -/

/-- **`E₁₉₇`: `c₄ = 240`, `Δ = 197`, `j = 13824000/197`** (items 189, 40), on the tree's curve. -/
theorem e197_invariants :
    RH.Connect.OrderLadder.E197.c₄ = 240 ∧ RH.Connect.OrderLadder.E197.Δ = 197 ∧
    RH.Connect.OrderLadder.E197.j = 13824000 / 197 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [RH.Connect.OrderLadder.E197, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num
  · simp [RH.Connect.OrderLadder.E197, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  · simp [WeierstrassCurve.j, RH.Connect.OrderLadder.E197, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num

/-- **`a_p² − p` for `p ≤ 29`** (item 200): `2, −3, −5, 2, 5, −9, 47, −10, −14, 20`, from the tree's
`traces_first_ten`; and **the Euler product** `Π_{p ≤ 29} p/#E₁₉₇(𝔽_p) = 7·17·19·29/(2¹⁰·3³·23)` (item 197). -/
theorem e197_sym2_and_euler :
    [(-2 : ℤ) ^ 2 - 2, 0 ^ 2 - 3, 0 ^ 2 - 5, (-3) ^ 2 - 7, 4 ^ 2 - 11, (-2) ^ 2 - 13, (-8) ^ 2 - 17, (-3) ^ 2 - 19,
      (-3) ^ 2 - 23, 7 ^ 2 - 29] = [2, -3, -5, 2, 5, -9, 47, -10, -14, 20] ∧
    [RH.Connect.CoxeterFrobenius.aP 2, RH.Connect.CoxeterFrobenius.aP 3, RH.Connect.CoxeterFrobenius.aP 5,
      RH.Connect.CoxeterFrobenius.aP 7, RH.Connect.CoxeterFrobenius.aP 11, RH.Connect.CoxeterFrobenius.aP 13,
      RH.Connect.CoxeterFrobenius.aP 17, RH.Connect.CoxeterFrobenius.aP 19, RH.Connect.CoxeterFrobenius.aP 23,
      RH.Connect.CoxeterFrobenius.aP 29] = [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7] ∧
    ((2 : ℚ) / 5) * (3 / 4) * (5 / 6) * (7 / 11) * (11 / 8) * (13 / 16) * (17 / 26) * (19 / 23) * (23 / 27) * (29 / 23) =
      (7 * 17 * 19 * 29) / (2 ^ 10 * 3 ^ 3 * 23) ∧
    ((2 : ℚ) / 5) * (3 / 4) * (5 / 6) * (7 / 11) = 7 / 44 ∧
    (7 + 17 + 19 + 29, 1 + 11 + 13 + 23) = (72, 48) := by
  exact ⟨by decide, RH.Connect.CoxeterFrobenius.traces_first_ten, by norm_num, by norm_num, by decide⟩

/-- **The Heegner predecessor** (items 161, 172): `12H(163) = 12` (`h(−163) = 1`) and `12H(652) = 48`; against
`12H(167) = 132` (`h(−167) = 11`, `Cascade.class_numbers`). -/
theorem class_numbers_163 :
    RH.Gross23.hurwitz12 163 = 12 ∧ RH.Gross23.hurwitz12 652 = 48 ∧ RH.Gross23.hurwitz12 167 = 12 * 11 := by
  refine ⟨by decide +kernel, by decide +kernel, RH.ThesisCh4.Cascade.class_numbers.1⟩

/-- **The geodesic table** (item 204): `(t² − 4 | 167) = −1` at `t = 3, 7, 8, 12, 13, 17, 167` and `+1` at
`t = 4, 5, 6, 15, 23, 29, 137`. -/
theorem kronecker_table :
    jacobiSym 5 167 = -1 ∧ jacobiSym 45 167 = -1 ∧ jacobiSym 60 167 = -1 ∧ jacobiSym 140 167 = -1 ∧
    jacobiSym 165 167 = -1 ∧ jacobiSym 285 167 = -1 ∧ jacobiSym 27885 167 = -1 ∧
    jacobiSym 12 167 = 1 ∧ jacobiSym 21 167 = 1 ∧ jacobiSym 32 167 = 1 ∧ jacobiSym 221 167 = 1 ∧
    jacobiSym 525 167 = 1 ∧ jacobiSym 837 167 = 1 ∧ jacobiSym 18765 167 = 1 := by
  norm_num

/-- **The φ-closure primes** (item 188): `5 + 11 + 47 = 63 = 7·9`; the (3, 4, 5) triangle has `e₁ = 12`, `e₂ = 47`,
`p₂ = 50`. -/
theorem closure_sums : 5 + 11 + 47 = 7 * 9 ∧ 3 + 4 + 5 = 12 ∧ 3 * 4 + 3 * 5 + 4 * 5 = 47 ∧ 3 ^ 2 + 4 ^ 2 + 5 ^ 2 = 50 := by
  decide

end RH.ThesisCh5.HeckeTable
