import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMSign
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMRefresh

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
local notation "H" => latticeHaar 2 L

theorem haar_variance (β : ℝ) (S P : Finset (Link L)) (x : Ω) (X Y : C(Ω, ℝ))
    (p c a : ℝ) (hp : 0 ≤ p) (hc : 0 < c) (he : 1-p ≤ c^2)
    (hx : ∀ u, refresh P X u = a) (hs : Supports Pᶜ Y) (hy : conditionalMean β S Y x = 0)
    (ht : p * total β S x (refresh P ((c • X - Y)*(c • X - Y))) ≤
      total β S x ((c • X - Y)*(c • X - Y))) :
    signedPair β S c X Y x ≤ 0 := by
  let F := (c • X - Y)*(c • X - Y)
  have hlo : Y*Y - (2*c*a) • Y ≤ refresh P F := by
    intro u
    have hi (G : C(Ω, ℝ)) : Integrable (fun v => G (splice P u v)) H :=
      (pin P u G).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hyu : Integrable (fun _ : Ω => Y u * Y u) H := integrable_const _
    have hle : (∫ v, Y u * Y u - (2*c*Y u) * X (splice P u v) ∂H) ≤
        ∫ v, F (splice P u v) ∂H := by
      refine integral_mono (hyu.sub ((hi X).const_mul (2*c*Y u))) (hi F) ?_
      intro v
      change Y u * Y u - (2*c*Y u) * X (splice P u v) ≤
        (c * X (splice P u v) - Y (splice P u v)) * (c * X (splice P u v) - Y (splice P u v))
      rw [unchanged hs u v]
      linarith only [sq_nonneg (c * X (splice P u v))]
    rw [integral_sub hyu ((hi X).const_mul (2*c*Y u)), integral_const, probReal_univ, one_smul,
      integral_const_mul] at hle
    change Y u * Y u - (2*c*Y u) * refresh P X u ≤ refresh P F u at hle
    rw [hx u] at hle
    change Y u * Y u - (2*c*a) * Y u ≤ refresh P F u
    linarith only [hle]
  have hu := (mul_le_mul_of_nonneg_left (total_mono β S x hlo) hp).trans ht
  have hy' : total β S x Y = 0 := by rw [total_eq, hy, zero_mul]
  have hf : (c • X - Y)*(c • X - Y) = (c^2) • (X*X) + Y*Y - (2*c) • (X*Y) := by
    ext u
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hf] at hu
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hy', mul_zero, sub_zero] at hu
  rw [signed_total]
  apply le_of_mul_le_mul_left _ hc
  linarith only [hu, mul_le_mul_of_nonneg_right he
    (total_nonneg β S x (Y*Y) (fun _ => mul_self_nonneg _))]

end R35.Twist
