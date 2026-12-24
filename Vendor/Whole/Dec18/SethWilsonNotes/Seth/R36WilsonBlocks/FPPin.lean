import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCInterface

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- Fix the exterior to x and retain just the coordinates in S. -/
def pin (S : Finset (Link L)) (x : Ω) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun z => F (splice S x z),
    F.continuous.comp (((exchange_cont S).comp (continuous_const.prodMk continuous_id)).fst)⟩

omit [NeZero L] in
theorem pin_support (S T : Finset (Link L)) (x : Ω) (F : C(Ω, ℝ)) (h : Supports T F) :
    Supports (T ∩ S) (pin S x F) := by
  intro y z he
  change F (splice S x y) = F (splice S x z)
  apply h
  rintro ⟨p, d⟩ hk
  by_cases hs : (p, d) ∈ S
  · simp only [splice, if_pos hs]
    exact he (p, d) (Finset.mem_inter.mpr ⟨hk, hs⟩)
  · simp only [splice, if_neg hs]

def removeMean (β : ℝ) (S : Finset (Link L)) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  F - conditionalMean β S F

theorem remove_support (β : ℝ) (S T : Finset (Link L)) (F : C(Ω, ℝ))
    (he : Sᶜ ⊆ T) (h : Supports (T ∩ S) F) : Supports T (removeMean β S F) := by
  intro x y hxy
  exact congrArg₂ (fun a b : ℝ => a - b)
    (h x y fun k hk => hxy k (Finset.mem_inter.mp hk).1)
    (mean_outside β S F x y fun k hk => hxy k (he hk))

theorem remove_zero (β : ℝ) (S : Finset (Link L)) (F : C(Ω, ℝ)) (x : Ω) :
    refresh S (removeMean β S F * mass β) x = 0 := by
  have hi (G : C(Ω, ℝ)) : Integrable (fun u => G (splice S x u)) H :=
    (pin S x G).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub (G J : C(Ω, ℝ)) : refresh S (G - J) x = refresh S G x - refresh S J x :=
    integral_sub (hi G) (hi J)
  rw [removeMean, sub_mul, hsub, mean_fiber β S F, sub_self]

/-- Centering on every exterior leaves an already centered fiber unchanged. -/
theorem remove_pin (β : ℝ) (S : Finset (Link L)) (F : C(Ω, ℝ)) (x : Ω)
    (h : refresh S (F * mass β) x = 0) (u : Ω) :
    removeMean β S F (splice S x u) = F (splice S x u) := by
  have hp : 0 < refresh S (mass β) x := by
    rw [mass_split β S, pull _ _ _ (far_support β S), ContinuousMap.mul_apply]
    exact mul_pos (Real.exp_pos _) (denom_pos β S x)
  rw [mean_fiber β S F, pull _ _ _ (mean_outside β S F), ContinuousMap.mul_apply] at h
  have hz := (mul_eq_zero.mp h).resolve_right hp.ne'
  rw [removeMean, ContinuousMap.sub_apply, unchanged (mean_outside β S F) x u, hz, sub_zero]

end R35.Block
