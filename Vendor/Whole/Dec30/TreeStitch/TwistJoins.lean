import Vendor.Whole.Dec29.CentreDuality.Duality
import Vendor.Whole.Dec29.FractalFabric.Clog
import Vendor.Whole.Dec29.LoefflerSU3.Wilson
import Vendor.Whole.Dec29.ColourMorph.Block
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2
import Vendor.Whole.Nov17.YmGapNewer.Z2Vacua
import Vendor.Whole.Dec29.FabricDuality.Wegner
import Vendor.Whole.Dec30.FiveProved.CentreStitch
import Vendor.Whole.Dec29.TwistedTorus.Gap

/-!
# Twist joins: the twisted tori, the held colour and the `ℤ/2` vacua, each written once

Tom, 2026-12-30: "we have a lot of lean but a lot of stuff not connected", "we have like 2-3 things of math that are the
same thing".

1. **Hard twists never outweigh their soft class, class by class.** `le_of_duality`: for every spectrum `Z` on the 64
   twist classes with Tom's duality (`YMCentre.Twist.Duality`, thm:duality of v2-10), `Z[m_t, m_s] ≤ Z[0, m_s]`: removing
   the temporal part of a twist never lowers its weight. It is Fourier inversion on `ℤ₂³`:
   `8 (Z[0, m_s] − Z[m_t, m_s]) = 2 Σ_{k·m_t = 1} Z_e[m_s, k] ≥ 0`. `crossed_le_single`: so for Wilson's `SU(2)` on
   `(ℤ/L)⁴` (`RH.CentreDuality.duality`), the fractal fabric's crossed pair `RH.Clog.crossed` (planes `(01)` and `(23)`,
   hard) weighs no more than the single twist of the plane `(23)` (soft). `RH.CentreDuality.twisted_hard_le_soft` is the
   average form and needs the `S₄` symmetry; this is pointwise and needs nothing beyond the duality.
2. **Loeffler's class at 2 lies in no held-colour block.** `not_held_block`: no conjugate of Loeffler's Frobenius class at
   2 (`RH.LoefflerSU3.LoefflerForm`) is `RH.ColourMorph.colour k = k ⊕ 1` for any `k ∈ SU(2)`. The trace is invariant
   (`trace_conj_SUN`), `tr (k ⊕ 1) = tr k + 1` (`blk_trace`), `tr k` is real on `SU(2)`
   (`YMIRBasin.ConcreteHaar.im_trace`), and `Im tr g₂ = √259/16 ≠ 0` (`trace_two_im_ne`).
3. **ym_gap's eight vacua live on the tree's `ℤ/2` fabric.** `Zs_eq_gaugeSum`: ym_gap's gauge sum
   `YangMills.Z2Torus.Zs n q = Σ_s q^{|d1 s|}` is `RH.FabricDuality.gaugeSum n 1 q`, the fabric's `ℤ/2` gauge theory with
   faces weighing `1` and `q` (`RH.CentreStitch.gaugeSum_eq_cubeSum` and ym_gap's `sum_d2T_eq_sum_d1`, the duality of
   cubes and links, read back). `vacuum_bound_fabric`: ym_gap's
   `vacuum_bound` read on the fabric at `q = e^{−2β}`, its dual parameter `(1 − q)/(1 + q)` being `tanh β`
   (`RH.FabricDuality.dual_coupling`): the doubling defect of the fabric at `e^{−2β}` is at least `(45/16) log 2 + log P_even`
   plus the doubling defect at `tanh β`.
4. **Two families of twisted `SU(2)` partition functions are one.** `Z0_eq_twistedZ`, `Z1_eq_twistedZ`: on the cubic box
   `L⁴`, the twisted torus's `RH.TwistedTorus.Z0` (one unit of twist in the plane `(23)`, at the corner of the far walls)
   and `Z1` (a second unit in `(01)`) are Seth's `twistedZ` at `Pi.single 5 1` and at `RH.Clog.crossed`. The sites of the
   box are moved one step in every direction (`boxSite`), which takes the far walls to the zero planes of Seth's sheet;
   then `RH.CentreDuality.twistedZ_eq_sigZ` and `RH.ToricCode.sigZ_congr`. `Z1_le_Z0`: so rows 1 and 4 give
   `Z1 ≤ Z0` on the cubic box; `odd_sector_eq`: the box's odd flux sector `RH.TwistedTorus.Zs L β (−1) L L` is half of
   `twistedZ[(23)] − twistedZ[crossed]`, so its positivity (`Zs_spec`) and row 1 are the same inequality.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TreeStitch.TwistJoins

open StatementsV3

/-! ## 1. Hard twists never outweigh their soft class -/

section twist

open YMCentre.Twist

attribute [local instance 10000] instDecidableEqFin

/-- **Removing the temporal part of a twist never lowers its weight.** For every spectrum `Z` on the 64 twist classes with
Tom's duality (every electric sector `Z_e[m_s, k] ≥ 0`), `Z[m_t, m_s] ≤ Z[0, m_s]`. The duality's eight inequalities in
the slice `m_s` and Fourier inversion on `ℤ₂³` give `8 (Z[0, m_s] − Z[m_t, m_s]) = 2 Σ_{k·m_t = 1} Z_e[m_s, k]`. The class
`(0, m_s)` is soft, so every hard class weighs no more than the soft class of its spatial twist. -/
theorem le_of_duality {Z : Tw → ℝ} (h : Duality Z) (mt ms : Fin 3 → ZMod 2) :
    Z (tw mt ms) ≤ Z (tw 0 ms) := by
  have hk : ∀ x y z : ZMod 2, 0 ≤ ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2,
      (-1 : ℝ) ^ (x * a + y * b + z * c).val * Z (tw ![a, b, c] ms) := by
    intro x y z
    have := h ms ![x, y, z]
    rw [Ze, sum3] at this
    exact this
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have e0 : (0 : Fin 3 → ZMod 2) = ![0, 0, 0] := by funext i; fin_cases i <;> rfl
  have h000 := hk 0 0 0
  have h001 := hk 0 0 1
  have h010 := hk 0 1 0
  have h011 := hk 0 1 1
  have h100 := hk 1 0 0
  have h101 := hk 1 0 1
  have h110 := hk 1 1 0
  have h111 := hk 1 1 1
  simp only [RH.CentreDuality.sum_z2, zero_mul, one_mul, add_zero, zero_add, h11, ZMod.val_zero,
    YMCentre.Twist.ElectricRP.val_one_two, pow_zero, pow_one, neg_mul] at h000 h001 h010 h011 h100 h101 h110 h111
  rw [e0]
  revert mt
  refine forall3 ?_
  intro a b c
  show Z (tw ![a, b, c] ms) ≤ Z (tw ![0, 0, 0] ms)
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> linarith

/-- **On the `SU(2)` torus the crossed pair weighs no more than one twist.** The fractal fabric's two crossed units
`RH.Clog.crossed` (the planes `(01)` and `(23)`, a hard class) against the single twist of the plane `(23)` (soft), for Wilson's
`SU(2)` on `(ℤ/L)⁴`, `L ≥ 2`, `β ≥ 0`: `le_of_duality` at `m_t = (1, 0, 0)`, `m_s = (0, 0, 1)` with
`RH.CentreDuality.duality`. -/
theorem crossed_le_single (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    YMCentre.Twist.ElectricRP.twistedZ L β RH.Clog.crossed ≤
      YMCentre.Twist.ElectricRP.twistedZ L β (Pi.single 5 1) := by
  have e1 : RH.Clog.crossed = tw ![1, 0, 0] ![0, 0, 1] := by funext p; fin_cases p <;> rfl
  have e2 : (Pi.single 5 1 : Tw) = tw 0 ![0, 0, 1] := by
    funext p
    rw [Pi.single_apply]
    fin_cases p <;> rfl
  rw [e1, e2]
  exact le_of_duality (RH.CentreDuality.duality L hL hβ) _ _

end twist

/-! ## 2. Loeffler's class at 2 lies in no held-colour block -/

/-- **Loeffler's Frobenius class at 2 is not in any conjugate of the held-colour `SU(2)`.** No conjugate `h g₂ h⁻¹` of the
class at 2 of Loeffler's `U(3)` form is `k ⊕ 1` (`RH.ColourMorph.colour`) for any `k ∈ SU(2)`: the trace of `k ⊕ 1` is
`tr k + 1`, real, while `Im tr g₂ = √259/16`. The form's group at 2 is not the `SU(2)` that holding one colour leaves. -/
theorem not_held_block (L : RH.LoefflerSU3.LoefflerForm) (h : SUN 3) (k : SUN 2) :
    h * L.g 2 * h⁻¹ ≠ RH.ColourMorph.colour k := by
  intro e
  have t := congrArg (fun x : SUN 3 => (Matrix.trace (x : Matrix (Fin 3) (Fin 3) ℂ)).im) e
  simp only [trace_conj_SUN] at t
  have t2 : (Matrix.trace (L.g 2 : Matrix (Fin 3) (Fin 3) ℂ)).im =
      (Matrix.trace (k : Matrix (Fin 2) (Fin 2) ℂ) + 1).im := by
    rw [t]
    exact congrArg Complex.im (RH.ColourMorph.blk_trace (k : Matrix (Fin 2) (Fin 2) ℂ))
  rw [Complex.add_im, Complex.one_im, add_zero, YMIRBasin.ConcreteHaar.im_trace] at t2
  exact L.trace_two_im_ne t2

/-! ## 3. ym_gap's eight vacua on the tree's `ℤ/2` fabric -/

/-- **ym_gap's `ℤ/2` gauge sum is the fabric's `ℤ/2` gauge theory.** `Zs n q = Σ_s q^{|d1 s|}` over the link fields of
`(ℤ/n)⁴` is `RH.FabricDuality.gaugeSum n 1 q`, each face weighing `1` at flux zero and `q` at flux one. -/
theorem Zs_eq_gaugeSum (n : ℕ+) (q : ℝ) :
    YangMills.Z2Torus.Zs n q = RH.FabricDuality.gaugeSum n.val 1 q := by
  rw [RH.CentreStitch.gaugeSum_eq_cubeSum]
  simp only [one_pow, one_mul]
  exact (YangMills.Z2Torus.sum_d2T_eq_sum_d1 n (fun k => q ^ k)).symm

/-- **ym_gap's vacuum bound on the fabric, across Wegner's duality.** At `q = e^{−2β}`, `β > 0`, the dual parameter
`(1 − q)/(1 + q)` of `YangMills.Z2Torus.vacuum_bound` is `tanh β` (`RH.FabricDuality.dual_coupling`), so for the fabric's
`ℤ/2` gauge theory: the doubling defect `log Z_n − log Z_{2n}/16` at `e^{−2β}` is at least `(45/16) log 2 + log P_even` plus
the doubling defect at `tanh β`. -/
theorem vacuum_bound_fabric (n : ℕ+) {β : ℝ} (hβ : 0 < β) :
    (45 / 16) * Real.log 2 + Real.log (YangMills.Z2Torus.Peven n (Real.exp (-2 * β)))
        + (Real.log (RH.FabricDuality.gaugeSum n.val 1 (Real.tanh β))
          - Real.log (RH.FabricDuality.gaugeSum (2 * n : ℕ+).val 1 (Real.tanh β)) / 16)
      ≤ Real.log (RH.FabricDuality.gaugeSum n.val 1 (Real.exp (-2 * β)))
          - Real.log (RH.FabricDuality.gaugeSum (2 * n : ℕ+).val 1 (Real.exp (-2 * β))) / 16 := by
  have hq : 0 < Real.exp (-2 * β) := Real.exp_pos _
  have hq1 : Real.exp (-2 * β) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := YangMills.Z2Torus.vacuum_bound n hq hq1
  rw [← RH.FabricDuality.dual_coupling β] at h
  simpa only [Zs_eq_gaugeSum] using h

/-! ## 4. The twisted torus's boxes are Seth's twisted tori -/

section box

open RH.TwistedTorus RH.ToricCode RH.CentreDuality
open YMCentre.Twist.ElectricRP (cs cs_zero cs_one)

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-- The sites of the box `L⁴`, `L = m + 1`, as those of `(ℤ/L)⁴`, unshifted. -/
def boxPlain (m : ℕ) : BX (m + 1) (m + 1) (m + 1) ≃ LatticeSite (m + 1) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

/-- The sites of the box as those of `(ℤ/L)⁴`, moved one step in every direction: the far walls go to the zero planes. -/
def boxSite (m : ℕ) : BX (m + 1) (m + 1) (m + 1) ≃ LatticeSite (m + 1) :=
  (boxPlain m).trans (Equiv.addRight 1)

theorem boxPlain_shift (m : ℕ) (μ : Fin 4) (x : BX (m + 1) (m + 1) (m + 1)) :
    boxPlain m (shf (m + 1) (m + 1) (m + 1) μ x) = boxPlain m x + Pi.single μ 1 := by
  have hr : ∀ y : Fin (m + 1), finRotate (m + 1) y = y + 1 := fun y => finRotate_apply y
  funext i
  show _ = boxPlain m x i + (Pi.single μ 1 : LatticeSite (m + 1)) i
  fin_cases μ <;> fin_cases i <;> first
    | (rw [Pi.single_eq_same]; first | rfl | exact hr _)
    | (rw [Pi.single_eq_of_ne (by decide), add_zero]; rfl)

/-- The box's shifts are the lattice's shifts. -/
theorem boxSite_shift (m : ℕ) (μ : Fin 4) (x : BX (m + 1) (m + 1) (m + 1)) :
    boxSite m (shf (m + 1) (m + 1) (m + 1) μ x) = lsh (m + 1) μ (boxSite m x) := by
  show boxPlain m (shf (m + 1) (m + 1) (m + 1) μ x) + 1 = latticeShift (boxPlain m x + 1) μ
  rw [boxPlain_shift, latticeShift, add_right_comm]

theorem fin_add_one_eq_zero (m : ℕ) (y : Fin (m + 1)) : (y + 1 : Fin (m + 1)) = 0 ↔ (y : ℕ) + 1 = m + 1 := by
  have hy := y.isLt
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_add_one] at h'
    split_ifs at h' with hl
    · rw [hl, Fin.val_last]
    · simp at h'
  · intro h
    have hl : y = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hl, Fin.last_add_one]

/-- A far wall of the box is a zero plane of the lattice. -/
theorem wall_iff (m : ℕ) (μ : Fin 4) (x : BX (m + 1) (m + 1) (m + 1)) : wall μ x ↔ boxSite m x μ = 0 := by
  fin_cases μ
  · exact (fin_add_one_eq_zero m x.1).symm
  · exact (fin_add_one_eq_zero m x.2.1).symm
  · exact (fin_add_one_eq_zero m x.2.2.1).symm
  · exact (fin_add_one_eq_zero m x.2.2.2).symm

/-- The single twist of the plane `(23)` read on the planes `(μ, ν)`. -/
theorem single_plane (μ ν : Fin 4) : (Pi.single 5 1 : YMCentre.Twist.Tw) (YMCentre.Twist.plane μ ν) =
    if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then 1 else 0 := by
  revert μ ν
  decide

/-- The twist of the box's small torus is Seth's sheet of the plane `(23)`. -/
theorem sW_eq (m : ℕ) (x : BX (m + 1) (m + 1) (m + 1)) (μ ν : Fin 4) :
    sW x μ ν = cs (sheet (Pi.single 5 1 : YMCentre.Twist.Tw) (boxSite m x) μ ν) := by
  have w2 := wall_iff m 2 x
  have w3 := wall_iff m 3 x
  unfold sW sheet
  rw [single_plane]
  by_cases h2 : boxSite m x 2 = 0 <;> by_cases h3 : boxSite m x 3 = 0 <;> fin_cases μ <;> fin_cases ν <;>
    simp [w2, w3, h2, h3, cs_zero, cs_one, RH.CentreFlux.negOne_eq]

/-- Both units of twist of the box are Seth's sheet of the crossed pair. -/
theorem sB_eq (m : ℕ) (x : BX (m + 1) (m + 1) (m + 1)) (μ ν : Fin 4) :
    sB x μ ν = cs (sheet RH.Clog.crossed (boxSite m x) μ ν) := by
  have w0 := wall_iff m 0 x
  have w1 := wall_iff m 1 x
  have w2 := wall_iff m 2 x
  have w3 := wall_iff m 3 x
  unfold sB sW s01 sheet RH.Clog.crossed
  by_cases h0 : boxSite m x 0 = 0 <;> by_cases h1 : boxSite m x 1 = 0 <;> by_cases h2 : boxSite m x 2 = 0 <;>
    by_cases h3 : boxSite m x 3 = 0 <;> fin_cases μ <;> fin_cases ν <;>
    simp [w0, w1, w2, w3, h0, h1, h2, h3, YMCentre.Twist.plane, cs_zero, cs_one, RH.CentreFlux.negOne_eq]

/-- **The twisted torus's box with one unit of twist is Seth's twisted torus of the plane `(23)`.** On the cubic box `L⁴`,
`RH.TwistedTorus.Z0 L β L L = twistedZ L β (Pi.single 5 1)`, at every `β`. -/
theorem Z0_eq_twistedZ (L : ℕ) [NeZero L] (β : ℝ) :
    Z0 L β L L = YMCentre.Twist.ElectricRP.twistedZ L β (Pi.single 5 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  rw [twistedZ_eq_sigZ]
  have hY : FaceSign (fun y μ ν => cs (sheet (L := m + 1) (Pi.single 5 1 : YMCentre.Twist.Tw) y μ ν)) :=
    faceSign_cs _ fun y μ ν => sheet_symm _ y μ ν
  exact sigZ_congr (fun μ => ⇑(shf (m + 1) (m + 1) (m + 1) μ)) (lsh (m + 1)) hY (boxSite m) (Equiv.refl _)
    (fun μ x => boxSite_shift m μ x) (fun x μ ν => sW_eq m x μ ν) β

/-- **The twisted torus's box with both units of twist is Seth's twisted torus of the crossed pair.** On the cubic box
`L⁴`, `RH.TwistedTorus.Z1 L β L L = twistedZ L β RH.Clog.crossed`, at every `β`. -/
theorem Z1_eq_twistedZ (L : ℕ) [NeZero L] (β : ℝ) :
    Z1 L β L L = YMCentre.Twist.ElectricRP.twistedZ L β RH.Clog.crossed := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  rw [twistedZ_eq_sigZ]
  have hY : FaceSign (fun y μ ν => cs (sheet (L := m + 1) RH.Clog.crossed y μ ν)) :=
    faceSign_cs _ fun y μ ν => sheet_symm _ y μ ν
  exact sigZ_congr (fun μ => ⇑(shf (m + 1) (m + 1) (m + 1) μ)) (lsh (m + 1)) hY (boxSite m) (Equiv.refl _)
    (fun μ x => boxSite_shift m μ x) (fun x μ ν => sB_eq m x μ ν) β

/-- **The second unit of twist never adds weight on the cubic box**, from Seth's duality (rows 1 and 4). -/
theorem Z1_le_Z0 (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) : Z1 L β L L ≤ Z0 L β L L := by
  rw [Z1_eq_twistedZ, Z0_eq_twistedZ]
  exact crossed_le_single L hL hβ

/-- **The box's odd flux sector is half the difference of Seth's two twisted tori**: `Zs L β (−1) L L =
(twistedZ[(23)] − twistedZ[crossed])/2`. Its positivity (`RH.TwistedTorus.Zs_spec`) and `crossed_le_single` are one
inequality. -/
theorem odd_sector_eq (L : ℕ) [NeZero L] (β : ℝ) :
    RH.TwistedTorus.Zs L β (-1) L L =
      (YMCentre.Twist.ElectricRP.twistedZ L β (Pi.single 5 1) -
        YMCentre.Twist.ElectricRP.twistedZ L β RH.Clog.crossed) / 2 := by
  rw [Zs_eq (l := L) β (s := -1) (by norm_num) (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) L, Z0_eq_twistedZ,
    Z1_eq_twistedZ]
  ring

end box

end RH.TreeStitch.TwistJoins

#print axioms RH.TreeStitch.TwistJoins.le_of_duality
#print axioms RH.TreeStitch.TwistJoins.crossed_le_single
#print axioms RH.TreeStitch.TwistJoins.not_held_block
#print axioms RH.TreeStitch.TwistJoins.Zs_eq_gaugeSum
#print axioms RH.TreeStitch.TwistJoins.vacuum_bound_fabric
#print axioms RH.TreeStitch.TwistJoins.Z0_eq_twistedZ
#print axioms RH.TreeStitch.TwistJoins.Z1_eq_twistedZ
#print axioms RH.TreeStitch.TwistJoins.Z1_le_Z0
#print axioms RH.TreeStitch.TwistJoins.odd_sector_eq
