import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairEnergy
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.FaceRemOff

set_option autoImplicit false

open StatementsV3 YMCentre.Toy2D

namespace R35.Pair

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ} {μ ν ρ : Fin 4}

/-- Sum all four columns of the actual adjacent pair independently. -/
def readings (β : ℝ) (x : LatticeSite L) (μ ν ρ : Fin 4) (p : ℝ) : GraphReadings :=
  let r := slice β x μ ν ρ
  let w := polyWeight (sGross p)
  ⟨r 0, r 1, r 2,
    ⟨∑' k, w k * (r k).eTot, ∑' k, w k * (r k).e34,
      ∑' k, w k * (r k).eIn, ∑' k, w k * (r k).eOut⟩⟩

/-- The index k is the doubled spin of A. Each term retains the whole B factor. -/
theorem weighted_series (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (p : ℝ) :
    let r := slice β x μ ν ρ
    let w := polyWeight (sGross p)
    HasSum (fun k => w k * (r k).eTot) (M β * (1 + Face.budget β p)) ∧
    HasSum (fun k => w k * (r k).e34) 1 ∧
    HasSum (fun k => w k * (r k).eIn) (1 + Face.budget β p) ∧
    HasSum (fun k => w k * (r k).eOut) (M β) := by
  obtain ⟨ht, ha, _, _⟩ := Face.weighted_series hL hβ x hμν p
  simp only [Face.slice_eq hL hβ x hμν] at ht ha
  have ho := ha.mul_left (M β)
  rw [mul_one] at ho
  simp only [slice_eq hL hβ x hμν hμρ hρν, mul_left_comm _ (M β)]
  exact ⟨ht.mul_left (M β), ha, ht, ho⟩

theorem readings_eq (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (p : ℝ) :
    readings β x μ ν ρ p =
      ⟨⟨M β,1,1,M β⟩,
       ⟨M β * wilsonMode β 1 ^ 2,0,wilsonMode β 1 ^ 2,0⟩,
       ⟨M β * wilsonMode β 2 ^ 2,0,wilsonMode β 2 ^ 2,0⟩,
       ⟨M β * (1 + Face.budget β p),1,1 + Face.budget β p,M β⟩⟩ := by
  obtain ⟨ht, ha, hi, ho⟩ := weighted_series hL hβ x hμν hμρ hρν p
  have hw : wilsonMode β 0 = 1 := by simp [wilsonMode, cHat_zero hβ]
  simp only [readings, ht.tsum_eq, ha.tsum_eq, hi.tsum_eq, ho.tsum_eq]
  simp [slice_eq hL hβ x hμν hμρ hρν, hw]

private theorem budget_nonneg (β p : ℝ) : 0 ≤ Face.budget β p := by
  have ht : 0 ≤ wilsonPolyEnergy β :=
    tsum_nonneg fun n => mul_nonneg (polyTailWeights.nonneg n) (sq_nonneg _)
  exact add_nonneg (by unfold lowEnergy; positivity) ht

private theorem clamp (m a : ℝ) (hm : 1 ≤ m) (ha : 0 ≤ a) :
    max 0 (m * (1 + a) - (1 + a) - m + 1) = (m - 1) * a := by
  rw [show m * (1 + a) - (1 + a) - m + 1 = (m - 1) * a by ring,
    max_eq_right (mul_nonneg (sub_nonneg.mpr hm) ha)]

private theorem positive_cells (m a : ℝ) (hm : 1 ≤ m) (ha : 0 ≤ a) :
    GraphSlice.cells ⟨m*a,0,a,0⟩ 0 = ⟨0,0,a,(m-1)*a⟩ := by
  have hd : max 0 (m*a - a) = (m-1)*a := by
    rw [show m*a-a = (m-1)*a by ring, max_eq_right (mul_nonneg (sub_nonneg.mpr hm) ha)]
  simp [GraphSlice.cells, hd, max_eq_right ha]

private theorem gross_cells (m a : ℝ) (hm : 1 ≤ m) (ha : 0 ≤ a) :
    GraphSlice.cells ⟨m * (1+a),1,1+a,m⟩ 1 = ⟨0,m-1,a,(m-1)*a⟩ := by
  simp only [GraphSlice.cells, clamp m a hm ha, show 1 + a - 1 = a by ring,
    max_eq_right (sub_nonneg.mpr hm), max_eq_right ha, sub_self, max_self]

/-- At k = 0 only the second cell survives, whereas k > 0 fills the last two. -/
theorem cells_eq (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (p : ℝ) :
    let r := readings β x μ ν ρ p
    let a := wilsonMode β 1 ^ 2
    let b := wilsonMode β 2 ^ 2
    let g := Face.budget β p
    r.q0 = ⟨0,M β - 1,0,0⟩ ∧ r.q12 = ⟨0,0,a,(M β - 1)*a⟩ ∧
    r.q2 = ⟨0,0,b,(M β - 1)*b⟩ ∧ r.qg = ⟨0,M β - 1,g,(M β - 1)*g⟩ := by
  have hm := (one_lt_M hβ).le
  rw [readings_eq hL hβ x hμν hμρ hρν p]
  refine ⟨?_, positive_cells _ _ hm (sq_nonneg _), positive_cells _ _ hm (sq_nonneg _),
    gross_cells _ _ hm (budget_nonneg β p)⟩
  simp only [GraphReadings.q0, show M β - 1 - M β + 1 = 0 by ring,
    sub_self, max_self, max_eq_right (sub_nonneg.mpr hm)]

/-- A strictly positive spin-zero off-corner mass cancels exactly against the
matching term of the weighted spectrum, before the high-spin clamp. -/
theorem signed_off (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (p : ℝ) :
    let r := readings β x μ ν ρ p
    r.q0.off = M β - 1 ∧ 0 < r.q0.off ∧
    r.q12.off = M β * wilsonMode β 1 ^ 2 ∧
    r.q2.off = M β * wilsonMode β 2 ^ 2 ∧
    r.qg.off - r.q0.off = M β * Face.budget β p := by
  obtain ⟨hz, hh, ho, hg⟩ := cells_eq hL hβ x hμν hμρ hρν p
  simp only [hz, hh, ho, hg, Quad.off, add_zero, zero_add, true_and]
  exact ⟨sub_pos.mpr (one_lt_M hβ), by ring, by ring, by ring⟩

theorem remOff_explicit (hL : 2 ≤ L) (hβ : 0 < β) (x : LatticeSite L)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) (p : ℝ) :
    (readings β x μ ν ρ p).remOff p =
      lp1c p (sGross p) 0 (M β * wilsonMode β 1 ^ 2) (M β * wilsonMode β 2 ^ 2)
        (M β * Face.budget β p) := by
  obtain ⟨_, _, hh, ho, hg⟩ := signed_off hL hβ x hμν hμρ hρν p
  rw [GraphReadings.remOff, hg, hh, ho]

end

end R35.Pair
