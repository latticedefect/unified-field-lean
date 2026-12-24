import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardCross
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardLocal

set_option autoImplicit false

open StatementsV3 YMIRBasin.ConcreteLink R35.Spokes MeasureTheory

namespace R35.Ward

variable {L : ℕ} [NeZero L] {A B : Finset (Link L)}
local notation "E" => wilsonExpectation 2 L
variable {g h : LatticeConfig 2 L} {u v : LatticeConfig 2 L → ℝ}

theorem separated_cross (β : ℝ) (hu : Continuous u) (hv : Continuous v)
    (hg : On A g) (hh : On B h) (hd : Separated A B) :
    E β (fun U => K β g u U * K β h v U) =
      E β (fun U => rate β g U * rate β h U * delta h (delta g u) U * delta h (delta g v) U) :=
  cross β g h hu hv (local_commute hg hh hd) (rate_invariant β hg hh hd)
    (rate_invariant β hh hg hd.symm) (rate_invariant β hh.inv hg hd.symm)

theorem separated_sq (β : ℝ) (hu : Continuous u)
    (hg : On A g) (hh : On B h) (hd : Separated A B) :
    E β (fun U => K β g u U * K β h u U) =
      E β (fun U => rate β g U * rate β h U * delta h (delta g u) U ^ 2) := by
  rw [separated_cross β hu hu hg hh hd]
  simp only [sq, mul_assoc]

theorem separated_nonneg (β : ℝ) (hu : Continuous u)
    (hg : On A g) (hh : On B h) (hd : Separated A B) :
    0 ≤ E β (fun U => K β g u U * K β h u U) := by
  rw [separated_sq β hu hg hh hd, wilsonExpectation]
  refine div_nonneg (integral_nonneg fun U => ?_) (wilsonPartitionFunction_pos 2 L β).le
  unfold rate
  positivity

/-- Two single-link rotations on different links of no common plaquette. -/
theorem single_cross (β : ℝ) (hu : Continuous u) (hv : Continuous v)
    (e f : Link L) (a b : SUN 2) (hne : e ≠ f)
    (hoff : ∀ p ∈ faces L, e ∈ plaqLinks p.1 p.2.1 p.2.2 →
      f ∉ plaqLinks p.1 p.2.1 p.2.2) :
    let g := singleTurn e a
    let h := singleTurn f b
    E β (fun U => K β g u U * K β h v U) =
      E β (fun U => rate β g U * rate β h U * delta h (delta g u) U * delta h (delta g v) U) :=
  separated_cross β hu hv (single_on e a) (single_on f b) (single_separated e f hne hoff)

end R35.Ward
