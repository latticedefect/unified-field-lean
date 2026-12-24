import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- Test the inner Wilson average against any observable fixed by the
inner refresh, retaining the entire mass on the outer fiber. -/
theorem sub_cross (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (X Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) :
    total β S x (X * Y) = total β S x (conditionalMean β R X * Y) := by
  have he (F : C(Ω,ℝ)) : total β S x (F * Y) =
      refresh S (Y * refresh R (F * mass β)) x := by
    rw [← pull R Y _ hy, haar_union, Finset.union_eq_left.mpr hr, mul_comm F, ← mul_assoc]
    rfl
  rw [he, he, mean_fiber β R X]

theorem sub_total (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (X : C(Ω,ℝ)) : total β S x X = total β S x (conditionalMean β R X) := by
  simpa only [mul_one] using sub_cross β S R x hr X 1 (fun _ _ _ => rfl)

/-- Enlarging the refreshed region removes exactly the squared difference
between the two centered predictions. -/
theorem response_drop (β : ℝ) (S R D : Finset (Link L)) (x : Ω)
    (hr : R ⊆ S) (hd : D ⊆ R) (X : C(Ω,ℝ)) :
    let V := rowResponse β S R x X
    let W := rowResponse β S D x X
    total β S x (V*V) + total β S x ((W-V)*(W-V)) = total β S x (W*W) := by
  intro V W
  have hv : Supports Rᶜ V := by
    intro u v huv
    exact congrArg (fun t : ℝ => t - conditionalMean β S X x) (mean_outside β R X u v huv)
  have hv' : Supports Dᶜ V := by
    intro u v huv
    exact hv u v fun e he => huv e (Finset.mem_compl.mpr fun h => Finset.mem_compl.mp he (hd h))
  have hq : total β S x (conditionalMean β D X * V) = total β S x (conditionalMean β R X * V) :=
    (sub_cross β S D x (hd.trans hr) X V hv').symm.trans (sub_cross β S R x hr X V hv)
  have horth : total β S x ((W-V)*V) = 0 := by
    have he : W - V = conditionalMean β D X - conditionalMean β R X := by
      unfold W V rowResponse
      abel
    rw [he, sub_mul, map_sub, hq, sub_self]
  have hid : W*W = V*V + (W-V)*(W-V) + ((W-V)*V + (W-V)*V) := by ring
  rw [hid, map_add, map_add, map_add, horth, add_zero, add_zero]

theorem response_energy (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (X : C(Ω,ℝ)) :
    let q := conditionalMean β R X
    let v := rowResponse β S R x X
    total β S x (v*v) = total β S x (q*q) - conditionalMean β S X x * total β S x X := by
  intro q v
  let a := conditionalMean β S X x
  have hq : total β S x q = total β S x X := (sub_total β S R x hr X).symm
  have hv : total β S x v = 0 := by
    change total β S x (q - ContinuousMap.const Ω a) = 0
    rw [map_sub, hq, total_const, total_eq, sub_self]
  have he : v*v = (q*q - a • q) - a • v := by
    ext u
    change (q u - a) * (q u - a) = q u * q u - a * q u - a * (q u - a)
    ring
  rw [he, map_sub, map_sub, map_smul, map_smul, hq, hv, smul_zero, sub_zero, smul_eq_mul]

end R35.Twist
