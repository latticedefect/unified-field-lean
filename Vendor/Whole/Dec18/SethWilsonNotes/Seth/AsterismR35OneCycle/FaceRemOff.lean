import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.FaceErasures
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.MainOff
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PolyProjected

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Face

noncomputable section

variable {L : ℕ} [NeZero L] {μ ν : Fin 4} {β : ℝ}

/-- Weight each of the four Haar readings separately, retaining all modes. -/
def readings (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (p : ℝ) : GraphReadings :=
  let r := slice β x μ ν
  let w := polyWeight (sGross p)
  ⟨r 0, r 1, r 2,
    ⟨∑' k, w k * (r k).eTot, ∑' k, w k * (r k).e34,
      ∑' k, w k * (r k).eIn, ∑' k, w k * (r k).eOut⟩⟩

def budget (β p : ℝ) : ℝ :=
  lowEnergy (sGross p) (wilsonMode β 1) (wilsonMode β 2) + wilsonPolyEnergy β

private theorem total_series (hβ : 0 < β) (p : ℝ) :
    HasSum (fun k => polyWeight (sGross p) k * wilsonMode β k ^ 2) (1 + budget β p) := by
  have h0 : polyWeight (sGross p) 0 = 1 := by simp [polyWeight, grossWeight]
  have h1 : polyWeight (sGross p) 1 = Real.exp (3 / 2 * sGross p) := by
    simp [polyWeight, grossWeight_one]
  have h2 : polyWeight (sGross p) 2 = Real.exp (4 * sGross p) := by
    simp [polyWeight, grossWeight_two]
  have hw : wilsonMode β 0 = 1 := by simp [wilsonMode, cHat_zero hβ]
  have hn (n : ℕ) : wilsonMode β (n+3) = ((n : ℝ) + 4) * cHat β (n+3) := by
    unfold wilsonMode
    push_cast
    ring
  apply (hasSum_nat_add_iff' 3).mp
  simp only [polyWeight_high, hn, Finset.sum_range_succ, Finset.sum_range_zero,
    h0, h1, h2, hw, zero_add, one_pow, one_mul]
  convert (wilson_poly_summable hβ).hasSum using 1 <;>
    first | rfl | (unfold budget lowEnergy wilsonPolyEnergy; ring)

private theorem vacuum_series (p : ℝ) :
    HasSum (fun k => polyWeight (sGross p) k * (if k = 0 then 1 else 0)) 1 := by
  have h0 : polyWeight (sGross p) 0 = 1 := by simp [polyWeight, grossWeight]
  apply (hasSum_nat_add_iff' 1).mp
  simp [h0]

/-- All four sums converge. Only the total retains any positive-spin term. -/
theorem weighted_series (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) (p : ℝ) :
    let r := slice β x μ ν
    let w := polyWeight (sGross p)
    HasSum (fun k => w k * (r k).eTot) (1 + budget β p) ∧
    HasSum (fun k => w k * (r k).e34) 1 ∧
    HasSum (fun k => w k * (r k).eIn) 1 ∧
    HasSum (fun k => w k * (r k).eOut) 1 := by
  simp only [slice_eq hL hβ x hμν]
  exact ⟨total_series hβ p, vacuum_series p, vacuum_series p, vacuum_series p⟩

/-- In particular the raw j0 reading consists of four ones. -/
theorem readings_eq (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) (p : ℝ) :
    readings β x μ ν p =
      ⟨⟨1,1,1,1⟩, ⟨wilsonMode β 1 ^ 2,0,0,0⟩, ⟨wilsonMode β 2 ^ 2,0,0,0⟩,
       ⟨1 + budget β p,1,1,1⟩⟩ := by
  obtain ⟨ht, ha, hi, ho⟩ := weighted_series hL hβ x hμν p
  have hw : wilsonMode β 0 = 1 := by simp [wilsonMode, cHat_zero hβ]
  simp only [readings, ht.tsum_eq, ha.tsum_eq, hi.tsum_eq, ho.tsum_eq]
  simp [slice_eq hL hβ x hμν, hw]

private theorem budget_nonneg (β p : ℝ) : 0 ≤ budget β p := by
  have ht : 0 ≤ wilsonPolyEnergy β :=
    tsum_nonneg fun n => mul_nonneg (polyTailWeights.nonneg n) (sq_nonneg _)
  exact add_nonneg (by unfold lowEnergy; positivity) ht

private theorem clamp (x : ℝ) (hx : 0 ≤ x) : max 0 ((1 + x) - 1 - 1 + 1) = x := by
  rw [show 1 + x - 1 - 1 + 1 = x by ring, max_eq_right hx]

/-- After the vacuum subtraction the only possibly nonzero cell is the fourth. -/
theorem cells_eq (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) (p : ℝ) :
    let r := readings β x μ ν p
    r.q0 = ⟨0,0,0,0⟩ ∧ r.q12 = ⟨0,0,0,wilsonMode β 1 ^ 2⟩ ∧
    r.q2 = ⟨0,0,0,wilsonMode β 2 ^ 2⟩ ∧ r.qg = ⟨0,0,0,budget β p⟩ := by
  rw [readings_eq hL hβ x hμν p]
  simp only [GraphReadings.q0, GraphReadings.q12, GraphReadings.q2, GraphReadings.qg,
    GraphSlice.cells, clamp _ (budget_nonneg β p)]
  simp [max_eq_right (sq_nonneg _)]

/-- Exact signed subtraction with the polynomial high-spin budget. -/
theorem remOff_eq (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) (p : ℝ) :
    (readings β x μ ν p).remOff p = wilsonLp1c β p := by
  obtain ⟨hz, hh, ho, hg⟩ := cells_eq hL hβ x hμν p
  simp only [GraphReadings.remOff, hz, hh, ho, hg, Quad.off, zero_add, sub_zero]
  rfl

/-- The two-link component under independent Haar links at the reference law. -/
theorem haar_remOff (hL : 2 ≤ L) (hβ : 0 < β) {p : ℝ} (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) :
    let f := mixed x μ ν (density β x μ ν)
    Integrable (fun U => |f U| ^ p) (latticeHaar 2 L) ∧
      (∫ U, |f U| ^ p ∂(latticeHaar 2 L)) ^ (1/p) ≤ (readings β x μ ν p).remOff p := by
  simp only [mixed_density hL β x hμν, remOff_eq hL hβ x hμν]
  exact wilson_face_haar_lp1c hL hβ hp x hμν

/-- Full Wilson law with its exact finite partition function factor. -/
theorem wilson_cubic_remOff (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L) (hμν : μ ≠ ν) :
    let f := mixed x μ ν (density β x μ ν)
    Integrable (fun U => |f U| ^ 3 * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      wilsonExpectation 2 L β (fun U => |f U| ^ 3) ≤
        (readings β x μ ν 4).remOff 4 ^ 3 * wilsonPartitionFunction 2 L (4 * β) ^ (1 / (4 : ℝ)) /
          wilsonPartitionFunction 2 L β := by
  simp only [mixed_density hL β x hμν, remOff_eq hL hβ x hμν]
  exact wilson_face_cubic hL hβ x hμν

end

end R35.Face
