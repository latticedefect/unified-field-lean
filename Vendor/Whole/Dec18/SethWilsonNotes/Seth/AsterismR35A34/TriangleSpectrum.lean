import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TrianglePythagoras
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleEnergy
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDivergence
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleVacuum

set_option autoImplicit false

namespace R35.Triangle

noncomputable section

variable {β : ℝ}

/-- Make all four tags by evaluating the graph, including four separate gross sums. -/
def readings (β p : ℝ) : GraphReadings := readingsOf (raw β) p

theorem raw_eq (hβ : 0 < β) (k : ℕ) :
    raw β k = (mass β k).readings (if k = 0 then 1 else 0) := by
  have ha : (if k = 0 then 1 else 0) + (mass β k).a = energy (projected β k false false) := by
    by_cases hk : k = 0
    · subst k
      have hz := e34_j0 hβ
      simp only [raw, graph_eq_energy] at hz
      simp [mass_zero, hz]
    · simp [mass, hk]
  simp only [raw, graph_eq_energy, Quad.readings, ha]
  simp only [mass, b_pythagoras, c_pythagoras, d_pythagoras, F]
  congr 1 <;> ring

theorem q0_eq (hβ : 0 < β) (p : ℝ) : (readings β p).q0 = mass β 0 := by
  apply GraphReadings.q0_of_readings (mass_nonneg β 0) (mass_zero β)
  exact raw_eq hβ 0

theorem q12_eq (hβ : 0 < β) (p : ℝ) : (readings β p).q12 = mass β 1 := by
  change (raw β 1).cells 0 = _
  rw [raw_eq hβ]
  exact Quad.cells_readings (mass_nonneg _ _) 0

theorem q2_eq (hβ : 0 < β) (p : ℝ) : (readings β p).q2 = mass β 2 := by
  change (raw β 2).cells 0 = _
  rw [raw_eq hβ]
  exact Quad.cells_readings (mass_nonneg _ _) 0

theorem graph_summable (hβ : 0 < β) (s : ℝ) (i o : Bool) :
    Summable (fun k => polyWeight s k * graph β k i o) := by
  simp_rw [graph_eq_energy]
  exact projected_summable hβ s i o

theorem weighted_series (hβ : 0 < β) (p : ℝ) :
    let e := (readings β p).gross
    let w := polyWeight (sGross p)
    HasSum (fun k => w k * (raw β k).eTot) e.eTot ∧
    HasSum (fun k => w k * (raw β k).e34) e.e34 ∧
    HasSum (fun k => w k * (raw β k).eIn) e.eIn ∧
    HasSum (fun k => w k * (raw β k).eOut) e.eOut :=
  ⟨(graph_summable hβ _ true true).hasSum, (graph_summable hβ _ false false).hasSum,
    (graph_summable hβ _ true false).hasSum, (graph_summable hβ _ false true).hasSum⟩

theorem cell_series (hβ : 0 < β) (p : ℝ) :
    let w := polyWeight (sGross p)
    let g := (readings β p).qg
    HasSum (fun k => w k * (mass β k).a) g.a ∧ HasSum (fun k => w k * (mass β k).b) g.b ∧
    HasSum (fun k => w k * (mass β k).c) g.c ∧ HasSum (fun k => w k * (mass β k).d) g.d := by
  obtain ⟨ht, ha, hi, ho⟩ := weighted_series hβ p
  exact gross_cells (p := p) (raw_eq hβ) (mass_nonneg β)
    ht.summable ha.summable hi.summable ho.summable

theorem full_off_series (hβ : 0 < β) (p : ℝ) :
    HasSum (fun k => polyWeight (sGross p) k * (mass β k).off) (readings β p).qg.off := by
  obtain ⟨_, b, c, d⟩ := cell_series hβ p
  simpa only [Quad.off, mul_add] using (b.add c).add d

/-- Remove exactly spin zero before passing the remaining energy to lp1c. -/
theorem signed_off (hβ : 0 < β) (p : ℝ) :
    let g := readings β p
    HasSum (fun n : ℕ => polyWeight (sGross p) (n+1) * (mass β (n+1)).off)
      (g.qg.off - g.q0.off) := by
  dsimp only
  rw [q0_eq hβ, hasSum_nat_add_iff (f := fun k => polyWeight (sGross p) k * (mass β k).off) 1]
  have h0 : polyWeight (sGross p) 0 = 1 := by simp [polyWeight, grossWeight]
  simp only [Finset.sum_range_one, h0, one_mul, sub_add_cancel]
  exact full_off_series hβ p

theorem corner_series (hβ : 0 < β) (p : ℝ) :
    let g := readings β p
    HasSum (fun n => polyTailWeight n * (mass β (n+3)).a)
      (g.qg.a - g.q0.a - Real.exp (3 / 2 * sGross p) * g.q12.a - Real.exp (4 * sGross p) * g.q2.a) := by
  dsimp only
  rw [q0_eq hβ, q12_eq hβ, q2_eq hβ]
  exact remove_low (f := fun k => (mass β k).a) (cell_series hβ p).1

theorem off_series (hβ : 0 < β) (p : ℝ) :
    let g := readings β p
    HasSum (fun n => polyTailWeight n * (mass β (n+3)).off)
      (g.qg.off - g.q0.off - Real.exp (3 / 2 * sGross p) * g.q12.off -
        Real.exp (4 * sGross p) * g.q2.off) := by
  dsimp only
  rw [q0_eq hβ, q12_eq hβ, q2_eq hβ]
  exact remove_low (f := fun k => (mass β k).off) (full_off_series hβ p)

/-- The signed remainder in remOff is nonnegative even before applying the clamp. -/
theorem off_clamp (hβ : 0 < β) (p : ℝ) :
    let g := readings β p
    max 0 (g.qg.off - g.q0.off - 0 - Real.exp (3 / 2 * sGross p) * g.q12.off -
      Real.exp (4 * sGross p) * g.q2.off) = ∑' n, polyTailWeight n * (mass β (n+3)).off := by
  have hn := (off_series hβ p).nonneg fun n =>
    mul_nonneg (polyTailWeights.nonneg n) (mass_nonneg β (n+3)).off
  dsimp only
  rw [sub_zero, max_eq_right hn, (off_series hβ p).tsum_eq]

theorem remOff_eq (hβ : 0 < β) (p : ℝ) :
    (readings β p).remOff p =
      lp1c p (sGross p) 0 (mass β 1).off (mass β 2).off
        (∑' n : ℕ, polyWeight (sGross p) (n+1) * (mass β (n+1)).off) := by
  rw [GraphReadings.remOff, q12_eq hβ, q2_eq hβ, (signed_off hβ p).tsum_eq]

theorem q0_strict (hβ : 0 < β) (p : ℝ) :
    let g := readings β p
    g.q0 = ⟨0, legVariance β, legVariance β, legVariance β ^ 2⟩ ∧ 0 < g.q0.off := by
  dsimp only
  rw [q0_eq hβ]
  exact ⟨vacuum_cells hβ, zero_off_pos hβ⟩

/-- All four uncentered graph projections contain the same divergent corner at s > 0. -/
theorem graph_gross_diverges {s : ℝ} (hβ : 0 < β) (hs : 0 < s) (i o : Bool) :
    ¬ Summable (fun k => grossWeight s k * graph β k i o) := by
  have he (n : ℕ) : (mass β (n+3)).a ≤ graph β (n+3) i o := by
    have hx := raw_eq hβ (n+3)
    obtain ⟨_, hb, hc, hd⟩ := mass_nonneg β (n+3)
    simp only [raw, Quad.readings, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      if_false, zero_add, GraphSlice.mk.injEq] at hx
    rcases hx with ⟨ht, ha, hi, ho⟩
    cases i <;> cases o <;> linarith only [ht, ha, hi, ho, hb, hc, hd]
  intro h
  apply corner_gross_diverges hβ hs
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Real.exp_pos _).le (mass_nonneg β (n+3)).1)
    (fun n => mul_le_mul_of_nonneg_left (he n) (Real.exp_pos _).le)
    ((summable_nat_add_iff 3).mpr h)

theorem graph_gross_at_experiment {p : ℝ} (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (i o : Bool) :
    ¬ Summable (fun k => grossWeight (sGross p) k * graph β k i o) := by
  apply graph_gross_diverges hβ _ i o
  exact mul_pos (by norm_num : (0 : ℝ) < 2/3)
    (Real.log_pos (by rcases hp with rfl | rfl <;> norm_num))

end

end R35.Triangle
