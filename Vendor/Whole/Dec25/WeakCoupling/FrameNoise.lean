import Vendor.Whole.Dec25.WeakCoupling.OnePrinciple

/-!
# The noise of the frames is free to undo, and costs the whole cell when it is not undone

Tom, 2026-12-26: "so figure otu the noise issue with the shutka and out knoweldge of codes and everything"; "we have two fields and the phi filed"; "there seems to be 3 cubic, hexangoan dn sqrt5 alwasy and when
they cancel we see the bare 5".

Turning the links of a cell in two colours should take a fixed bite out of a twist of the third at every scale. ym_gap found (`PLAN.md` row R8, `scratch_onmodel/NOTES.md`, 2026-11-23) that the jitter of the
links spoils it, for turns fixed in advance and with a jitter put on each link by itself. In the words of a code, most of the jitter is an error that a decoder undoes exactly: a change of frame at the sites.

* **`decode_free`**: scramble the frames in any way; the turn that follows them costs what it costs in the clean frames.
* **`mean_two_links`**: not decoded, two links of one direction are uncorrelated. **`undecoded_cost`**: so with any weights `w` the cost is exactly `6 m ∑ w²`, `m` the mean plaquette: every link pays
  alone and nothing cancels. For a smooth turn of a cell of side `ℓ` by the angle `1/ℓ` this is of the size `ℓ²`.

**Computed, not proved** (thermal fields; the frames that make the links smoothest, found by relaxation, in place of a decoder).

The cost of turning a cell, over `β`, side 8 at `β = 32` on `16⁴`: not decoded 109, with the frames rounded to the 24 Hurwitz units 57, to the 120 icosians 21, with any frame 2.9. The icosians average every spin
from ½ to 11/2 to zero (ym_gap `IcosianOperators.unitSum_zero`), the Hurwitz units to 5/2, and the quartic moment of twelve directions cancels at the golden rung only (`jitterbug_quartic`); they are the better
code, but what is left between their frames still pays by the size of the cell.

The bite, `E[J T]²/E[T²]` for the twist `J` of a cell and the two-turn test `T` at a side `ℓ`, per unit of the twist, where the twist itself has the size `β`:

| `β`, lattice | side 2 | 3 | 4 | 6 | all sides together |
|---|---|---|---|---|---|
| 4, `16⁴` | 0.47(3) | 0.40(2) | 0.22(1) | | 0.51(3) |
| 8, `24⁴` | 0.36(3) | 0.39(3) | 0.34(2) | 0.14(1) | 0.50(3) |
| 32, `24⁴` | 0.32(7) | 0.43(5) | 0.48(3) | 0.47(3) | 0.70(7) |
| 8, `12⁴`, not decoded | 0.002(1) | 0.000 | | | 0.011(3) |

So the jitter is what kills the bite, decoding brings it back, and it does not shrink as the coupling weakens. At `β = 32` all sides together give 0.43(4) in a window of half-width 5 and 0.70(7) in one of 10; the running
of the coupling is 0.26 for one doubling.

**What is not here.** None of the table is proved. The frames that decode depend on the field, so the integration by parts of `TwoTurns.mean_twoTurn` does not apply to them as it stands: the overlap `E[J T]` comes
out 1.0 to 1.9 times what it would be. And one decoding is not enough: at `β = 8` the bite is down to 0.14 at the side 6, and at `β = 4` the cost of a cell rises from 2.7 at the side 4 to 4.2 at 6 and 8.8 at 8, on `24⁴`.
Past that size the links have to be averaged and decoded again. A proof needs a decoder with a bound at every scale. No gap follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink staple shiftBack otherDir otherDir_ne latticeShift_shiftBack shiftBack_latticeShift shiftBack_ne_self forwardStaple backwardStaple)
open YMIRBasin.ConcreteLink (Link latticeShift_ne_self)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {d : Fin 4}

/-! ### A frame error is corrected exactly -/

/-- Every link turned at its end. -/
def turnAll (r : LatticeSite L → Fin 4 → SUN 2) (U : LatticeConfig 2 L) : LatticeConfig 2 L := fun x μ => U x μ * r x μ

/-- The turns read in new frames. -/
def reframe (g : LatticeSite L → SUN 2) (r : LatticeSite L → Fin 4 → SUN 2) : LatticeSite L → Fin 4 → SUN 2 := fun x μ => g (latticeShift x μ) * r x μ * (g (latticeShift x μ))⁻¹

lemma turnAll_reframe (g : LatticeSite L → SUN 2) (r : LatticeSite L → Fin 4 → SUN 2) (U : LatticeConfig 2 L) :
    turnAll (reframe g r) (gaugeTransform g U) = gaugeTransform g (turnAll r U) := by
  funext x μ; simp only [turnAll, reframe, gaugeTransform]; group

/-- **Decoding is free**: however the frames are scrambled, the turn that follows them costs what it costs in the clean frames. -/
theorem decode_free (β : ℝ) (g : LatticeSite L → SUN 2) (r : LatticeSite L → Fin 4 → SUN 2) (U : LatticeConfig 2 L) :
    wilsonAction 2 L β (turnAll (reframe g r) (gaugeTransform g U)) = wilsonAction 2 L β (turnAll r U) := by
  rw [turnAll_reframe]; exact wilsonAction_gaugeTransform 2 L β g _

/-! ### Not decoded, every link pays alone -/

/-- An element that turns the colour `a` to its negative. -/
def flipper : Fin 3 → SUN 2 := ![unit 1, unit 0, unit 0]

lemma cv_flipper (a : Fin 3) (P : SUN 2) : cv a (flipper a * P * (flipper a)⁻¹) = -cv a P := by
  fin_cases a
  · show cv 0 (unit 1 * P * (unit 1)⁻¹) = -cv 0 P
    colours; ring
  · show cv 1 (unit 0 * P * (unit 0)⁻¹) = -cv 1 P
    colours; ring
  · show cv 2 (unit 0 * P * (unit 0)⁻¹) = -cv 2 P
    colours; ring

/-- The six plaquettes at a link are read in the frame at its end. -/
lemma pf_gauge (g : LatticeSite L → SUN 2) (z : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) :
    pf d z k (gaugeTransform g U) = g (latticeShift z d) * pf d z k U * (g (latticeShift z d))⁻¹ := by
  have h : latticeShift (latticeShift z (otherDir d k)) d = latticeShift (latticeShift z d) (otherDir d k) := by simp only [latticeShift]; exact add_right_comm _ _ _
  simp only [pf, forwardStaple, gaugeTransform, h]; group

lemma pb_gauge (g : LatticeSite L → SUN 2) (z : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) :
    pb d z k (gaugeTransform g U) = g (latticeShift z d) * pb d z k U * (g (latticeShift z d))⁻¹ := by
  have h : latticeShift (latticeShift (shiftBack z (otherDir d k)) d) (otherDir d k) = latticeShift z d := by
    have h1 : latticeShift (latticeShift (shiftBack z (otherDir d k)) d) (otherDir d k) = latticeShift (latticeShift (shiftBack z (otherDir d k)) (otherDir d k)) d := by
      simp only [latticeShift]; exact add_right_comm _ _ _
    rw [h1, latticeShift_shiftBack]
  simp only [pb, backwardStaple, gaugeTransform, h, latticeShift_shiftBack]; group

/-- The frame turned at one site only. -/
def spin (a : Fin 3) (e : LatticeSite L) : LatticeSite L → SUN 2 := fun y => if y = e then flipper a else 1

lemma six_spin_self (a : Fin 3) (z : LatticeSite L) (U : LatticeConfig 2 L) : six (cv a) d z (gaugeTransform (spin a (latticeShift z d)) U) = -six (cv a) d z U := by
  simp only [six, pf_gauge, pb_gauge, spin, if_true, cv_flipper, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma six_spin_ne (a : Fin 3) {z e : LatticeSite L} (h : latticeShift z d ≠ e) (U : LatticeConfig 2 L) : six (cv a) d z (gaugeTransform (spin a e) U) = six (cv a) d z U := by
  simp only [six, pf_gauge, pb_gauge, spin, if_neg h, one_mul, inv_one, mul_one]

/-- **Two links of one direction do not know of each other**: their net fluxes of one fixed colour are uncorrelated. -/
theorem mean_two_links (β : ℝ) (a : Fin 3) {z z' : LatticeSite L} (h : z ≠ z') : ∫ U, six (cv a) d z U * six (cv a) d z' U ∂(wilsonLaw L β) = 0 := by
  have hne : latticeShift z d ≠ latticeShift z' d := fun hc => h (by simpa [shiftBack_latticeShift] using congrArg (fun y => shiftBack y d) hc)
  have h1 := wilsonExpectation_gaugeTransform 2 L β (spin a (latticeShift z' d)) (fun U => six (cv a) d z U * six (cv a) d z' U)
  simp only [six_spin_self, six_spin_ne a hne, mul_neg] at h1
  rw [← wilsonLaw_mean, ← wilsonLaw_mean, integral_neg] at h1
  linarith

/-- The mean of `½tr` over the six plaquettes at a link is six times the mean plaquette. -/
lemma mean_six (β : ℝ) (z : LatticeSite L) : ∫ U, six c0 d z U ∂(wilsonLaw L β) = 6 * meanFull L β 0 0 1 := by
  have e1 : ∀ (x : LatticeSite L) k U, c0 (pf d x k U) = c0 (plaquetteHolonomy U x d (otherDir d k)) := fun x k U => by
    rw [pf, half_comm]; congr 1; simp only [plaquetteHolonomy, forwardStaple]; group
  have e2 : ∀ k U, c0 (pb d z k U) = c0 (plaquetteHolonomy U (shiftBack z (otherDir d k)) d (otherDir d k)) := fun k U => by
    set y := shiftBack z (otherDir d k) with hy
    have hz : latticeShift y (otherDir d k) = z := latticeShift_shiftBack _ _
    have h1 : pb d z k U = ((U (latticeShift y d) (otherDir d k))⁻¹ * (U y d)⁻¹) * (U y (otherDir d k) * U z d) := by simp only [pb, backwardStaple, ← hy]; group
    have h2 : (plaquetteHolonomy U y d (otherDir d k))⁻¹ = (U y (otherDir d k) * U z d) * ((U (latticeShift y d) (otherDir d k))⁻¹ * (U y d)⁻¹) := by
      simp only [plaquetteHolonomy, hz]; group
    rw [h1, half_comm, ← h2, c0_inv]
  have i1 : ∀ (x : LatticeSite L) (k : Fin 3), Integrable (fun U => c0 (plaquetteHolonomy U x d (otherDir d k))) (wilsonLaw L β) := fun x k =>
    (ic (continuous_c0.comp (continuous_pf (d := d) x k))).congr (Eventually.of_forall fun U => e1 x k U)
  have m1 : ∀ (x : LatticeSite L) (k : Fin 3), ∫ U, c0 (plaquetteHolonomy U x d (otherDir d k)) ∂(wilsonLaw L β) = meanFull L β 0 0 1 := fun x k => meanFull_eq β x (otherDir_ne d k).symm
  have i2 : ∀ k : Fin 3, Integrable (fun U => c0 (plaquetteHolonomy U z d (otherDir d k)) + c0 (plaquetteHolonomy U (shiftBack z (otherDir d k)) d (otherDir d k))) (wilsonLaw L β) := fun k =>
    (i1 z k).add (i1 _ k)
  simp only [six, e1, e2]
  rw [integral_finsetSum _ fun k _ => i2 k, Finset.sum_congr rfl fun k _ => (integral_add (i1 z k) (i1 (shiftBack z (otherDir d k)) k)).trans (by rw [m1, m1])]
  simp; ring

/-- **What a turn costs when the frames are not decoded**: with any weights `w` on the links of one direction and one fixed colour, `β` times the mean square of the first derivative is `6 m ∑ w²`, `m` the
mean plaquette. Every link pays alone and nothing cancels, so over a cell the cost is the size of the cell. -/
theorem undecoded_cost (hL : 2 ≤ L) (hβ : β ≠ 0) (a : Fin 3) (w : LatticeSite L → ℝ) :
    β * ∫ U, (∑ z, w z * six (cv a) d z U) ^ 2 ∂(wilsonLaw L β) = 6 * meanFull L β 0 0 1 * ∑ z, w z ^ 2 := by
  have := wilsonLaw_prob (L := L) β
  have c : ∀ z, Continuous (six (L := L) (cv a) d z) := fun z => continuous_six (continuous_cv a) z
  have diag : ∀ z, β * ∫ U, six (cv a) d z U * six (cv a) d z U ∂(wilsonLaw L β) = 6 * meanFull L β 0 0 1 := fun z => by
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin 4, σ ≠ d := exists_ne d
    have h := mean_En_En (β := β) (m := (⊥ : MeasurableSpace (LatticeConfig 2 L))) (x := z) (ρ := d) (σ := σ) hL hσ hβ bot_le
      (fun s hs U g => by rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp) a a (h := fun _ => 1) stronglyMeasurable_const (C := 1) (Eventually.of_forall fun U => by simp)
    simp only [one_mul, if_true, En_eq] at h
    have e : ∀ U, lf c0 wS (read8 z d σ U) = six c0 d z U := fun U => by
      have := lf_wS c0 U z d σ (U z d)
      refine this.trans ?_
      simp only [staple, Fin.sum_univ_six, Fin.sum_univ_three, six, pf, pb]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    simp only [e] at h
    rw [← mean_six (d := d) β z, ← h]; rfl
  have i : ∀ z z', Integrable (fun U => (w z * six (cv a) d z U) * (w z' * six (cv a) d z' U)) (wilsonLaw L β) := fun z z' =>
    ic ((continuous_const.mul (c z)).mul (continuous_const.mul (c z')))
  have e : ∀ U, (∑ z, w z * six (cv a) d z U) ^ 2 = ∑ z, ∑ z', (w z * six (cv a) d z U) * (w z' * six (cv a) d z' U) := fun U => by rw [sq, Finset.sum_mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun z' _ => i z z', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun z' _ => i z z', Finset.sum_eq_single z]
  · have h1 : ∀ U, (w z * six (cv a) d z U) * (w z * six (cv a) d z U) = w z ^ 2 * (six (cv a) d z U * six (cv a) d z U) := fun U => by ring
    simp only [h1]; rw [integral_const_mul, ← diag z]; ring
  · intro z' _ hz
    have h1 : ∀ U, (w z * six (cv a) d z U) * (w z' * six (cv a) d z' U) = w z * w z' * (six (cv a) d z U * six (cv a) d z' U) := fun U => by ring
    simp only [h1]; rw [integral_const_mul, mean_two_links β a hz.symm, mul_zero]
  · intro h; exact absurd (mem_univ z) h

end Lattice

end RH.SharedLink

end
