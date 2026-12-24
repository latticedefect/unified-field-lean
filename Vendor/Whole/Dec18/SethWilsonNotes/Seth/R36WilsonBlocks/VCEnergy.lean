import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCBands

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist
open R35.Twist.FrontBase

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- A strict violation forces a large prediction for every inner
refresh that leaves the second observable unchanged. -/
theorem pred_high (β : ℝ) (S D : Finset (Link L)) (x : Ω) (hd : D ⊆ S)
    (X Y : C(Ω,ℝ)) (hy : Supports Dᶜ Y) (hbad : 0 < signedPair β S (15/34) X Y x) :
    let q := conditionalMean β D X
    (15/34:ℝ)^2 * total β S x (X*X) < total β S x (q*q) := by
  intro q
  have hgt : 15/34 * (total β S x (X*X) + total β S x (Y*Y)) < 2 * total β S x (X*Y) :=
    lt_of_not_ge fun h => hbad.not_ge ((signed_total β x S _ X Y).mpr h)
  have hxy : total β S x (X*Y) = total β S x (q*Y) := sub_cross β S D x hd X Y hy
  have hv := total_nonneg β S x (((15/34:ℝ) • Y - q)*((15/34:ℝ) • Y - q))
    (fun _ => mul_self_nonneg _)
  rw [square_total, mul_comm Y q] at hv
  rw [hxy] at hgt
  linarith only [hgt, hv]

theorem pred_le (β : ℝ) (S D : Finset (Link L)) (x : Ω) (hd : D ⊆ S)
    (X : C(Ω,ℝ)) :
    let q := conditionalMean β D X
    total β S x (q*q) ≤ total β S x (X*X) := by
  intro q
  have hq : total β S x (X*q) = total β S x (q*q) :=
    sub_cross β S D x hd X q (mean_outside β D X)
  have hv := total_nonneg β S x (((1:ℝ) • X - q)*((1:ℝ) • X - q))
    (fun _ => mul_self_nonneg _)
  rw [square_total, hq] at hv
  linarith only [hv]

theorem pred_zero (β : ℝ) (S D : Finset (Link L)) (x : Ω) (hd : D ⊆ S)
    (X : C(Ω,ℝ)) (hz : conditionalMean β S X x = 0) :
    conditionalMean β S (conditionalMean β D X) x = 0 := by
  have ht := sub_total β S D x hd X
  rw [total_eq, total_eq, hz, zero_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_right (pinned_mass_pos β S x).ne'

end R35.Twist
