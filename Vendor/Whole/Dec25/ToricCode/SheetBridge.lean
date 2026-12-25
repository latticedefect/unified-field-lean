import Vendor.Whole.Dec25.ToricCode.TwistDeletion
import Vendor.Whole.Dec24.OpenaiLawBridge.Letter
import Vendor.Whole.Dec24.PenroseProcess.SheetBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRScale

/-!
# The stiffness of the time sheet, written on the tree's own lattice

`RH.PenroseProcess.wilson_le_stiffness` bounds the Wilson loops of OpenAI's lattice by the stiffness of the pair of the time
sheet. The seam of the twist on the tree's 4D lattice is a word on the faces, and `wordZ w β` is the partition function with the
faces of the word `w` multiplied by `-1` (`SeamWord.lean`). Here the two are identified for `SU(2)`, so that a bound on the
deficit `Z - wordZ w` of the sheet's word is a bound on the Wilson loops. `m` is the side of the torus, `Z` is
`wilsonPartitionFunction 2 m β`.

* `negPub`: the element `-1` of `SU(2)` in the public gauge group `suGroup 1`; it is scalar and of order two, and
  `-1 = chi 2 1`. `coreHaar_su2`: the two Haar measures are the same.
* **`twistedPartition_eq_wordZ`**: for every integer field `n` on the faces the public twisted partition function at `-1` is
  `wordZ` of `n` modulo 2. `wilsonZ_su2`: with no twist it is `Z`. **`twistedPartition_sheet`**: the sheet of the plane
  (`i`, time) at `(a, b)` is `planeSeam` of the pair `(i, 3)` at `(a, b)`.
* **`pairStiff_sheet`**: the stiffness of the time sheet's pair is `(Z - wordZ) / (2 Z)`.
* **`wilson_le_of_word_deficit`**: if `Z - wordZ ≤ Z δ` then a rectangle `R × T` of the plane (`i`, time) with `m = 2^p R`,
  `m = 2^q' T`, `q' ≥ 1`, has `|⟨W⟩| ≤ (4^t + 1) (δ/2)^t`, `t = R T / m²`.
* **`wilson_area_of_word_deficit`**: for `δ = K x^(m²)` this is `(4^t + 1) (K/2)^t x^(R T)`.
* `rectHol U x μ ν R T`: the holonomy round a rectangle of the tree's lattice. `rectHol_one`: for `R = T = 1` it is
  `plaquetteHolonomy`; `rectHol_eq_rectangle`: in the plane `(1, 2)` it is Seth's `R35.Twist.rectangle`.
  `wilsonExpectation_rect`: its mean half trace is the real part of the public loop's mean.
  **`wilsonExpectation_rect_le`**, **`wilsonExpectation_rect_area`**: the two bounds on the tree's lattice.

On which theorems of the tree: `RH.OpenaiLawBridge.measurePreserving_pubEquiv`, `configEquiv_apply` and
`wilsonExpectation_eq_public` (the two lattices are one), `YMCentre.Twist.ElectricRP.rtr_cs_mul` (a centre sign on a face),
`RH.PenroseProcess.vortex_deficit_eq_stiffness`, `cellZ_one_eq_wilsonZ`, `wilson_le_stiffness` and `sheet_stiffness_nonneg`,
`YangMills.PinnedStiffness.cellZ_torus_scalar`.

What is not here: the bound on the deficit. It is the hypothesis `hδ`, and `RH.ToricCode.word_deficit_le` is stated for the
same `wordZ`.

Why it is here: the count of the sets of faces on which a seam cannot be undone is done on the tree's lattice, and the
Tomboulis–Yaffe inequality is proved on OpenAI's. This file is the step between them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 RH.CubeGlue RH.OpenaiLawBridge RH.PenroseProcess YangMills.SpecialUnitary
open YMCentre.Toy2D YMCentre.Twist.ElectricRP
open YMCentre.Compactified (halfReTr)
open YangMills (timeAxis Axis Site Directions wilsonLaw wilsonZ IsScalar wilsonLoop twistedEnergy twistedPartition)
open YangMills.FluxSectors (chi)
open YangMills.VortexMerge (sheet)
open YangMills.WilsonDoubling (coreHaar rect)
open YangMills.PinnedStiffness (cellZ_torus_scalar)
open YangMills.StiffnessPair (cellX cellY)
open YangMills.ErgoStiffness (pairStiff)

/-! ## The centre element -/

/-- The element `-1` of `SU(2)` in the public gauge group. -/
def negPub : (suGroup 1).image := suEquiv 1 YMIRBasin.ConcreteHaar.negOne

theorem isScalar_negPub : IsScalar negPub (-1) := by
  show ((YMIRBasin.ConcreteHaar.negOne : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [YMIRBasin.ConcreteHaar.coe_negOne, neg_smul, one_smul]

theorem negPub_mul_self : negPub * negPub = 1 := by
  show suEquiv 1 YMIRBasin.ConcreteHaar.negOne * suEquiv 1 YMIRBasin.ConcreteHaar.negOne = 1
  rw [← map_mul, negOne_mul_self, map_one]

theorem neg_one_eq_chi : (-1 : ℂ) = chi 2 1 := by
  have h := ZMod.stdAddChar_coe (N := 2) 1
  push_cast at h
  rw [chi, h, show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

theorem repDim_su2 : (suGroup 1).core.repDim = 2 := rfl

/-- The Haar measure of the public gauge group is the one the bridge uses. -/
theorem coreHaar_su2 : coreHaar (suGroup 1) = ((suGauge 1).probHaar : Measure (suGroup 1).image) := rfl

/-! ## One face -/

theorem halfReTr_cs_mul (z : ZMod 2) (P : SUN 2) : halfReTr (cs z * P) = (-1 : ℝ) ^ z.val * halfReTr P := by
  have h := rtr_cs_mul z P
  unfold rtr at h
  rw [halfReTr, halfReTr, h, mul_div_assoc]

/-- A plaquette of the public configuration is the tree's plaquette holonomy. -/
theorem plaquette_pubEquiv {m : ℕ+} (U : LatticeConfig 2 m) (x : LatticeSite m) (i j : Fin 4) :
    YangMills.plaquette (g := suGroup 1) (l := m) (pubEquiv 1 m U) x i j = suEquiv 1 (plaquetteHolonomy U x i j) := by
  simp only [plaquetteHolonomy, latticeShift, map_mul, map_inv, mul_assoc]
  rfl

theorem wilsonLoop_square_pubEquiv {m : ℕ+} (U : LatticeConfig 2 m) (p : Face m) :
    (wilsonLoop (g := suGroup 1) (l := m) (pubEquiv 1 m U) (YangMills.square p.1 p.2.1.1 p.2.1.2)).re =
      halfReTr (hol U p) := by
  rw [YangMills.re_wilsonLoop_square, plaquette_pubEquiv]
  rfl

/-- The factor `(-1)^k` on a public plaquette is the centre sign of `k` modulo 2 on the tree's face. -/
theorem twisted_face {m : ℕ+} (k : ℤ) (U : LatticeConfig 2 m) (p : Face m) :
    ((-1 : ℂ) ^ k * wilsonLoop (g := suGroup 1) (l := m) (pubEquiv 1 m U)
      (YangMills.square p.1 p.2.1.1 p.2.1.2)).re = halfReTr (cs (k : ZMod 2) * hol U p) := by
  rw [halfReTr_cs_mul, ← wilsonLoop_square_pubEquiv]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have e : ((2 * c : ℤ) : ZMod 2) = 0 := by push_cast; rw [h2, zero_mul]
    rw [e, (even_two_mul c).neg_one_zpow]; simp
  · have e : ((2 * c + 1 : ℤ) : ZMod 2) = 1 := by push_cast; rw [h2, zero_mul, zero_add]
    rw [e, (odd_two_mul_add_one c).neg_one_zpow, val_one_two]; simp

/-! ## The partition functions -/

/-- **The public twisted partition function at `-1` is `wordZ` of the twist modulo 2**, for every integer field on the
faces. -/
theorem twistedPartition_eq_wordZ {m : ℕ+} (β : ℝ) (n : Site m × Directions → ℤ) :
    twistedPartition (g := suGroup 1) (l := m) β (coreHaar (suGroup 1)) (-1) n =
      wordZ (L := m) (fun p => (n p : ZMod 2)) β := by
  unfold twistedPartition wordZ
  rw [coreHaar_su2, ← (measurePreserving_pubEquiv 1 m).integral_comp'
    (fun V => Real.exp (-β * twistedEnergy (g := suGroup 1) (l := m) (-1) n V)), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [twistedEnergy]
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [twisted_face (n p) U p, plaqWeight, ← Real.exp_add]
  congr 1
  ring

/-- **The public partition function at `SU(2)` is the tree's.** -/
theorem wilsonZ_su2 (m : ℕ+) (β : ℝ) :
    wilsonZ (g := suGroup 1) m β (coreHaar (suGroup 1)) = wilsonPartitionFunction 2 m β := by
  have h := twistedPartition_eq_wordZ (m := m) β 0
  unfold twistedPartition at h
  simp only [YangMills.twistedEnergy_zero] at h
  rw [wilsonZ, h, wilsonZ_eq_prod, wordZ]
  simp only [Pi.zero_apply, Int.cast_zero, cs_zero, one_mul]

/-- The time sheet modulo 2 is the seam of the pair `(i, 3)`. -/
theorem sheet_cast_eq_planeSeam {m : ℕ+} {i : Fin 4} (hi : i < 3) (a b : ZMod m) :
    (fun p : Face m => ((sheet (l := m) i a b p : ℤ) : ZMod 2)) = planeSeam (⟨(i, 3), hi⟩ : Pair) a b := by
  funext p
  have h : p.2 = (⟨(i, 3), hi⟩ : Pair) ↔ p.2.val = (i, timeAxis) := Subtype.ext_iff
  simp only [sheet, planeSeam, h, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rfl

/-- **The public partition function twisted by a time sheet is `wordZ` of the seam.** -/
theorem twistedPartition_sheet {m : ℕ+} (β : ℝ) {i : Fin 4} (hi : i < 3) (a b : ZMod m) :
    twistedPartition (g := suGroup 1) (l := m) β (coreHaar (suGroup 1)) (-1) (sheet i a b) =
      wordZ (planeSeam (⟨(i, 3), hi⟩ : Pair) a b) β := by
  rw [twistedPartition_eq_wordZ, sheet_cast_eq_planeSeam hi]

/-! ## The stiffness -/

theorem lt_three_of_ne {i : Fin 4} (hi : i ≠ timeAxis) : i < 3 := lt_of_le_of_ne (Fin.le_last i) hi

/-- The stiffness of the torus under the twist `(-1)^n` is half the deficit of the word of `n`. -/
theorem pairStiff_eq_word {m : ℕ+} (β : ℝ) (n : Site m × Directions → ℤ) :
    pairStiff (cellX β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ n p))
        (cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ n p)) =
      (wilsonPartitionFunction 2 m β - wordZ (L := m) (fun p => (n p : ZMod 2)) β) /
        (2 * wilsonPartitionFunction 2 m β) := by
  have hτ : ∀ p, negPub ^ n p * negPub ^ n p = 1 := fun p => by
    rw [← (Commute.refl negPub).mul_zpow, negPub_mul_self, one_zpow]
  have h := vortex_deficit_eq_stiffness β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1))
    (fun p => negPub ^ n p) hτ
  rw [cellZ_torus_scalar β _ isScalar_negPub, cellZ_one_eq_wilsonZ, wilsonZ_su2, twistedPartition_eq_wordZ] at h
  have hZ := (wilsonPartitionFunction_pos 2 m β).ne'
  rw [eq_div_iff (mul_ne_zero two_ne_zero hZ), ← mul_assoc, mul_comm _ (2 : ℝ), ← h, sub_mul, one_mul,
    div_mul_cancel₀ _ hZ]

/-- **The stiffness of the time sheet on the tree's lattice**: `(Z - wordZ) / (2 Z)`. -/
theorem pairStiff_sheet {m : ℕ+} (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) :
    pairStiff (cellX β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p))
        (cellY β (Measure.pi fun _ : Site m × Axis => coreHaar (suGroup 1)) (fun p => negPub ^ sheet i 0 0 p)) =
      (wilsonPartitionFunction 2 m β - wordZ (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β) /
        (2 * wilsonPartitionFunction 2 m β) := by
  rw [pairStiff_eq_word, sheet_cast_eq_planeSeam (lt_three_of_ne hi)]

/-! ## The Wilson loops -/

/-- **A bound on the deficit of the sheet's word bounds the Wilson loops.** -/
theorem wilson_le_of_word_deficit {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis)
    (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') {δ : ℝ}
    (hδ : wilsonPartitionFunction 2 m β -
        wordZ (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β ≤ wilsonPartitionFunction 2 m β * δ) :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))‖ ≤
      ((4 : ℝ) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) + 1) * (δ / 2) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) := by
  have h := wilson_le_stiffness hL β isScalar_negPub negPub_mul_self neg_one_eq_chi hi p q' R T hR hT hq'
  have h0 := sheet_stiffness_nonneg hL β isScalar_negPub negPub_mul_self neg_one_eq_chi hi
  rw [pairStiff_sheet β hi] at h h0
  have hZ := wilsonPartitionFunction_pos 2 m β
  have hle : (wilsonPartitionFunction 2 m β - wordZ (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β) /
      (2 * wilsonPartitionFunction 2 m β) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h4 : ((suGroup 1).core.repDim : ℝ) ^ 2 = 4 := by rw [repDim_su2]; norm_num
  rw [h4] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hle (by positivity)) (by positivity))

/-- The power `A / m²` of `K x^(m²) / 2`. -/
theorem rpow_area {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (m : ℕ+) (A : ℕ) :
    (K * x ^ (m.val ^ 2) / 2) ^ ((A : ℝ) / ((m.val : ℝ) * m.val)) =
      (K / 2) ^ ((A : ℝ) / ((m.val : ℝ) * m.val)) * x ^ A := by
  have hm : (m.val : ℝ) ≠ 0 := by exact_mod_cast m.pos.ne'
  rw [show K * x ^ (m.val ^ 2) / 2 = K / 2 * x ^ (m.val ^ 2) by ring, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast x (m.val ^ 2), ← Real.rpow_mul hx, ← Real.rpow_natCast x A]
  congr 2
  push_cast
  field_simp

/-- **The area form**: if the deficit of the sheet's word is at most `K x^(m²)` of `Z`, the Wilson loop falls like
`x^(R T)`. -/
theorem wilson_area_of_word_deficit {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis)
    (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') {K x : ℝ} (hK : 0 ≤ K)
    (hx : 0 ≤ x)
    (hδ : wilsonPartitionFunction 2 m β -
        wordZ (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) β ≤
          wilsonPartitionFunction 2 m β * (K * x ^ (m.val ^ 2))) :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))‖ ≤
      ((4 : ℝ) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) + 1) * (K / 2) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) *
        x ^ (R * T) := by
  have h := wilson_le_of_word_deficit hL β hi p q' R T hR hT hq' hδ
  have e := rpow_area hK hx m (R * T)
  push_cast at e
  rwa [e, ← mul_assoc] at h

/-! ## The rectangle as a walk -/

section Walks

open YM YM.Lattice

variable {S K : Type*} [AddCommGroup S] [One S] [Group K]

theorem stop_replicate_pos (x : Four S) (i : Fin 4) (R : ℕ) :
    stop x (List.replicate R (posDir i)) = x + R • step i := by
  induction R generalizing x with
  | zero => simp [stop]
  | succ R ih =>
    rw [List.replicate_succ, stop, ih, succ_nsmul']
    simp [Step.vec, posDir, add_assoc]

theorem reverse_replicate_pos (i : Fin 4) (R : ℕ) :
    YM.Lattice.reverse (List.replicate R (posDir i)) = List.replicate R (negDir i) := by
  simp [YM.Lattice.reverse]

theorem travel_replicate_neg (U : Links S K) (x : Four S) (i : Fin 4) (R : ℕ) :
    travel U (x + R • step i) (List.replicate R (negDir i)) = (travel U x (List.replicate R (posDir i)))⁻¹ := by
  rw [← stop_replicate_pos, ← reverse_replicate_pos, travel_reverse]

theorem stop_replicate_neg (x : Four S) (i : Fin 4) (R : ℕ) :
    stop (x + R • step i) (List.replicate R (negDir i)) = x := by
  rw [← stop_replicate_pos, ← reverse_replicate_pos, reverse_stop]

/-- The rectangle's walk is two rows out and the two opposite rows back. -/
theorem travel_rectWalk (U : Links S K) (x : Four S) (i j : Fin 4) (R T : ℕ) :
    travel U x (YangMills.TomboulisYaffe.rectWalk i j R T) =
      travel U x (List.replicate R (posDir i)) * travel U (x + R • step i) (List.replicate T (posDir j)) *
        (travel U (x + T • step j) (List.replicate R (posDir i)))⁻¹ * (travel U x (List.replicate T (posDir j)))⁻¹ := by
  unfold YangMills.TomboulisYaffe.rectWalk
  simp only [travel_append, stop_append, stop_replicate_pos]
  rw [add_right_comm x (R • step i) (T • step j), travel_replicate_neg, stop_replicate_neg, travel_replicate_neg]

end Walks

/-! ## The rectangle on the tree's lattice -/

/-- The product of the `R` links in the direction `μ` from `x`. -/
def rowHol {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ : Fin 4) : ℕ → SUN N
  | 0 => 1
  | R + 1 => rowHol U x μ R * U (x + Pi.single μ (R : ZMod L)) μ

/-- The holonomy round the `R × T` rectangle in the plane (`μ`, `ν`) with its corner at `x`. -/
def rectHol {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) : SUN N :=
  rowHol U x μ R * rowHol U (x + Pi.single μ (R : ZMod L)) ν T *
    (rowHol U (x + Pi.single ν (T : ZMod L)) μ R)⁻¹ * (rowHol U x ν T)⁻¹

/-- The `1 × 1` rectangle is the plaquette. -/
theorem rectHol_one {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) :
    rectHol U x μ ν 1 1 = plaquetteHolonomy U x μ ν := by
  simp [rectHol, rowHol, plaquetteHolonomy, latticeShift]

theorem rowHol_eq_horizontal {L : ℕ} (U : LatticeConfig 2 L) (z : LatticeSite L) (t s : ℕ) :
    rowHol U (R35.Twist.pt z t 0) 1 s = R35.Twist.horizontal U z t s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [rowHol, R35.Twist.horizontal, ih]; simp [R35.Twist.pt]

theorem rowHol_eq_tran {L : ℕ} (U : LatticeConfig 2 L) (z : LatticeSite L) (s : ℕ) :
    rowHol U z 2 s = R35.Twist.tran U z s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [rowHol, R35.Twist.tran, ih]; rfl

/-- In the plane `(1, 2)` the rectangle is Seth's `R35.Twist.rectangle`. -/
theorem rectHol_eq_rectangle {L : ℕ} (U : LatticeConfig 2 L) (z : LatticeSite L) (t m k : ℕ) :
    rectHol U (R35.Twist.pt z t 0) 1 2 m k = R35.Twist.rectangle z t m k U := by
  have h1 : R35.Twist.pt z t 0 + Pi.single 1 (m : ZMod L) = R35.Twist.pt z t m := by simp [R35.Twist.pt]
  have h2 : R35.Twist.pt z t 0 + Pi.single 2 (k : ZMod L) = R35.Twist.pt (R35.Twist.tp z k) t 0 := by
    simp only [R35.Twist.pt, R35.Twist.tp]; abel
  rw [rectHol, h1, h2]
  simp only [rowHol_eq_horizontal, rowHol_eq_tran]
  simp only [R35.Twist.rectangle, R35.Twist.transport, R35.Twist.backPath, ContinuousMap.coe_mk, mul_assoc]

theorem nsmul_step {L : ℕ} (i : Fin 4) (R : ℕ) :
    R • (YM.Lattice.step i : LatticeSite L) = Pi.single i (R : ZMod L) := by
  rw [YM.Lattice.step, ← Pi.single_smul, nsmul_one]

theorem travel_row_configEquiv {n : ℕ} {m : ℕ+} (U : LatticeConfig (n + 1) m) (x : LatticeSite m) (μ : Fin 4) (R : ℕ) :
    YM.Lattice.travel (configEquiv n m U) x (List.replicate R (YM.Lattice.posDir μ)) = suEquiv n (rowHol U x μ R) := by
  induction R with
  | zero => simp [YM.Lattice.travel, rowHol]
  | succ R ih =>
    rw [List.replicate_succ', YM.Lattice.travel_append, ih, stop_replicate_pos, nsmul_step, rowHol, map_mul]
    simp only [YM.Lattice.travel, YM.Lattice.Step.pos_read, mul_one]
    rfl

/-- The submission's rectangle walk reads off the tree's rectangle holonomy, for every `SU(n + 1)`. -/
theorem travel_rect_configEquiv {n : ℕ} {m : ℕ+} (U : LatticeConfig (n + 1) m) (x : LatticeSite m) (μ ν : Fin 4)
    (R T : ℕ) :
    YM.Lattice.travel (configEquiv n m U) x (YangMills.TomboulisYaffe.rectWalk μ ν R T) =
      suEquiv n (rectHol U x μ ν R T) := by
  rw [travel_rectWalk]
  simp only [nsmul_step, travel_row_configEquiv, rectHol, map_mul, map_inv]

theorem re_rect_pubEquiv {m : ℕ+} (U : LatticeConfig 2 m) (x : LatticeSite m) (μ ν : Fin 4) (R T : ℕ) :
    (rect (g := suGroup 1) (l := m) (pubEquiv 1 m U) x μ ν R T).re = halfReTr (rectHol U x μ ν R T) := by
  have h : rect (g := suGroup 1) (l := m) (pubEquiv 1 m U) x μ ν R T =
      Matrix.trace ((rectHol U x μ ν R T : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) / ((2 : ℕ) : ℂ) := by
    show Matrix.trace ((suGauge 1).mat (YM.Lattice.travel (configEquiv 1 m U) x
      (YangMills.TomboulisYaffe.rectWalk μ ν R T))) / ((2 : ℕ) : ℂ) = _
    rw [travel_rect_configEquiv, suEquiv_mat]
    rfl
  rw [h, Complex.div_natCast_re, halfReTr]
  norm_num

/-- **The mean half trace of the tree's rectangle is the real part of the public Wilson loop's mean.** -/
theorem wilsonExpectation_rect {m : ℕ+} (β : ℝ) (x : LatticeSite m) (μ ν : Fin 4) (R T : ℕ) :
    wilsonExpectation 2 m β (fun U => halfReTr (rectHol U x μ ν R T)) =
      (∫ U, rect U x μ ν R T ∂wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))).re := by
  have hi : Integrable (fun U : YangMills.Configuration (suGroup 1) m => rect U x μ ν R T)
      (wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))) :=
    YangMills.VortexMerge.integrable_of_bound _ β (YangMills.WilsonDoubling.continuous_rect x μ ν R T).measurable
      (fun U => YangMills.WilsonDoubling.norm_rect_le_one U x μ ν R T)
  rw [wilsonExpectation_eq_public 1 m β, ← RCLike.re_eq_complex_re, ← integral_re hi]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  show halfReTr (rectHol ((pubEquiv 1 m).symm V) x μ ν R T) = (rect V x μ ν R T).re
  rw [← re_rect_pubEquiv, MeasurableEquiv.apply_symm_apply]

/-- **A bound on the deficit of the sheet's word bounds the Wilson loops of the tree's lattice.** -/
theorem wilsonExpectation_rect_le {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) (β : ℝ) {i : Fin 4} (hi : i < 3)
    (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') {δ : ℝ}
    (hδ : wilsonPartitionFunction 2 m β - wordZ (planeSeam (L := m) (⟨(i, 3), hi⟩ : Pair) 0 0) β ≤
      wilsonPartitionFunction 2 m β * δ) :
    |wilsonExpectation 2 m β (fun U => halfReTr (rectHol U 0 i 3 R T))| ≤
      ((4 : ℝ) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) + 1) * (δ / 2) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) := by
  rw [wilsonExpectation_rect]
  exact (Complex.abs_re_le_norm _).trans (wilson_le_of_word_deficit hL β (i := i) hi.ne p q' R T hR hT hq' hδ)

/-- **The area form on the tree's lattice.** -/
theorem wilsonExpectation_rect_area {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) (β : ℝ) {i : Fin 4} (hi : i < 3)
    (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') {K x : ℝ} (hK : 0 ≤ K)
    (hx : 0 ≤ x)
    (hδ : wilsonPartitionFunction 2 m β - wordZ (planeSeam (L := m) (⟨(i, 3), hi⟩ : Pair) 0 0) β ≤
      wilsonPartitionFunction 2 m β * (K * x ^ (m.val ^ 2))) :
    |wilsonExpectation 2 m β (fun U => halfReTr (rectHol U 0 i 3 R T))| ≤
      ((4 : ℝ) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) + 1) * (K / 2) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) *
        x ^ (R * T) := by
  rw [wilsonExpectation_rect]
  exact (Complex.abs_re_le_norm _).trans (wilson_area_of_word_deficit hL β (i := i) hi.ne p q' R T hR hT hq' hK hx hδ)

end RH.ToricCode
