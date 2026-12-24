import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCMesh

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

def hat (N : ℕ) (i : Fin (N+1)) : C(SUN 2, ℝ) :=
  ⟨fun p => tent N i (phase p),
    (tent N i).continuous.comp
      (Real.continuous_arccos.comp YMCentre.Toy2D.continuous_halfReTr)⟩

theorem hat_nonneg (N : ℕ) (i : Fin (N+1)) (p : SUN 2) : 0 ≤ hat N i p :=
  tent_nonneg N i (phase p)

theorem hat_sum (N : ℕ) (p : SUN 2) : ∑ i, hat N i p = 1 :=
  tent_sum N (phase p) (Real.arccos_nonneg _) (Real.arccos_le_pi _)

theorem hat_conj (N : ℕ) (i : Fin (N+1)) (b p : SUN 2) : hat N i (b*p*b⁻¹) = hat N i p :=
  congrArg (tent N i) (phase_conj b p)

def fan (N : ℕ) (a : Fin (N+1) → ℝ) : C(SUN 2, ℝ) :=
  ⟨fun p => ∑ i, hat N i p * a i,
    continuous_finsetSum Finset.univ fun i _ => (hat N i).continuous.mul continuous_const⟩

theorem fan_conj (N : ℕ) (a : Fin (N+1) → ℝ) (b p : SUN 2) :
    fan N a (b*p*b⁻¹) = fan N a p := by
  simp only [fan, ContinuousMap.coe_mk, hat_conj]

theorem fan_sq (N : ℕ) (a : Fin (N+1) → ℝ) (p : SUN 2) (c y : ℝ) :
    (c * fan N a p - y)^2 ≤ ∑ i, hat N i p * (c * a i - y)^2 := by
  let z := c * fan N a p - y
  have h (i : Fin (N+1)) :
      (2*z*c) * (hat N i p * a i) - (2*z*y + z^2) * hat N i p ≤
        hat N i p * (c * a i - y)^2 := by
    linarith only [mul_nonneg (hat_nonneg N i p) (sq_nonneg (c * a i - y - z))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hat_sum] at hs
  change (2*z*c) * fan N a p - (2*z*y + z^2) * 1 ≤ _ at hs
  unfold z at hs
  linarith only [hs]

end R35.Twist
