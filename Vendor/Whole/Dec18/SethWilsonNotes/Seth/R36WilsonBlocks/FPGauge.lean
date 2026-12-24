import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPPin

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

/-- Gauge transformations acting identically on every link outside S. -/
def FixOff (S : Finset (Link L)) (g : LatticeSite L → SUN 2) : Prop :=
  ∀ x : Ω, ∀ k ∈ Sᶜ, gaugeTransform g x k.1 k.2 = x k.1 k.2

def Quiet (S : Finset (Link L)) (F : C(Ω, ℝ)) : Prop :=
  ∀ g, FixOff S g → ∀ x, F (gaugeTransform g x) = F x

theorem quiet_of_off {S : Finset (Link L)} {F : C(Ω, ℝ)} (hf : Supports Sᶜ F) :
    Quiet S F :=
  fun g hg x => hf (gaugeTransform g x) x (hg x)

theorem quiet_sub {S : Finset (Link L)} {F G : C(Ω, ℝ)}
    (hf : Quiet S F) (hg : Quiet S G) : Quiet S (F - G) :=
  fun g h x => congrArg₂ (fun a b : ℝ => a - b) (hf g h x) (hg g h x)

omit [NeZero L] in
private theorem splice_gauge (S : Finset (Link L)) (g : LatticeSite L → SUN 2) (x u : Ω) :
    splice S (gaugeTransform g x) (gaugeTransform g u) = gaugeTransform g (splice S x u) := by
  funext p d
  by_cases h : (p, d) ∈ S
  · simp only [splice, gaugeTransform, if_pos h]
  · simp only [splice, gaugeTransform, if_neg h]

theorem quiet_pin (S T : Finset (Link L)) (x : Ω) (F : C(Ω, ℝ))
    (hst : T ⊆ S) (hq : Quiet T F) : Quiet T (pin S x F) := by
  intro g hg u
  have he : splice S (gaugeTransform g x) (gaugeTransform g u) =
      splice S x (gaugeTransform g u) := by
    funext p d
    by_cases hs : (p, d) ∈ S
    · simp only [splice, if_pos hs]
    · simp only [splice, if_neg hs]
      exact hg x (p, d) (Finset.mem_compl.mpr fun ht => hs (hst ht))
  change F (splice S x (gaugeTransform g u)) = F (splice S x u)
  rw [← he, splice_gauge, hq g hg]

/-- Transform both copies of the configuration in the Haar integral. -/
private theorem quiet_refresh (A T : Finset (Link L)) (F : C(Ω, ℝ))
    (hq : Quiet T F) : Quiet T (refresh A F) := by
  intro g hg x
  have key := (measurePreserving_gaugeTransform 2 L g).integral_comp' (f := gaugeEquiv 2 L g)
    (fun u => F (splice A (gaugeTransform g x) u))
  simp only [gaugeEquiv_apply, splice_gauge, hq g hg] at key
  exact key.symm

private theorem mean_ratio (β : ℝ) (A : Finset (Link L)) (F : C(Ω, ℝ)) (x : Ω) :
    conditionalMean β A F x = refresh A (F * mass β) x / refresh A (mass β) x := by
  have hp : 0 < refresh A (mass β) x := by
    rw [mass_split β A, pull _ _ _ (far_support β A), ContinuousMap.mul_apply]
    exact mul_pos (Real.exp_pos _) (denom_pos β A x)
  apply (eq_div_iff hp.ne').mpr
  rw [mean_fiber β A F, pull _ _ _ (mean_outside β A F), ContinuousMap.mul_apply]

/-- Conditional averaging over any link set preserves the given gauge symmetry. -/
theorem quiet_mean (β : ℝ) (A T : Finset (Link L)) (F : C(Ω, ℝ)) (hq : Quiet T F) :
    Quiet T (conditionalMean β A F) := by
  have hm : Quiet T (mass β) := by
    intro g _ x
    change Real.exp (-wilsonAction 2 L β (gaugeTransform g x)) = Real.exp (-wilsonAction 2 L β x)
    rw [wilsonAction_gaugeTransform]
  have hf : Quiet T (F * mass β) :=
    fun g h x => congrArg₂ (fun a b : ℝ => a * b) (hq g h x) (hm g h x)
  intro g hg x
  rw [mean_ratio β A F (gaugeTransform g x), mean_ratio β A F x,
    quiet_refresh A T _ hf g hg x, quiet_refresh A T _ hm g hg x]

end R35.Block
