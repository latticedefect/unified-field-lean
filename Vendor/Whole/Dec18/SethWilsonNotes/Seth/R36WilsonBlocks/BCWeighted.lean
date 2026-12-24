import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCPair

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

theorem pull (A : Finset (Link L)) (J F : C(Ω, ℝ)) (hj : Supports Aᶜ J) :
    refresh A (J * F) = J * refresh A F := by
  ext x
  change (∫ u, J (splice A x u) * F (splice A x u) ∂H) =
    J x * ∫ u, F (splice A x u) ∂H
  simp_rw [unchanged hj x]
  exact integral_const_mul _ _

/-- Keep all plaquettes that touch at least one refreshed link. -/
def nearFaces (A : Finset (Link L)) : Finset (FaceId L) :=
  (faces L).filter fun q => ¬ plaqLinks q.1 q.2.1 q.2.2 ⊆ Aᶜ

def piece (β : ℝ) (s : Finset (FaceId L)) : C(Ω, ℝ) :=
  ⟨weight β s, continuous_weight β s⟩

omit [NeZero L] in
theorem piece_support (β : ℝ) (s : Finset (FaceId L)) (T : Finset (Link L))
    (hs : ∀ q ∈ s, plaqLinks q.1 q.2.1 q.2.2 ⊆ T) : Supports T (piece β s) := by
  intro x y he
  change weight β s x = weight β s y
  unfold weight
  apply congrArg Real.exp
  apply congrArg (fun z : ℝ => -β * z)
  exact Finset.sum_congr rfl fun q hq => contribution_congr fun k hk => he k (hs q hq hk)

theorem far_support (β : ℝ) (A : Finset (Link L)) :
    Supports Aᶜ (piece β (faces L \ nearFaces A)) := by
  apply piece_support
  intro q hq
  by_contra hf
  exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hf⟩)

theorem mass_split (β : ℝ) (A : Finset (Link L)) :
    mass β = piece β (faces L \ nearFaces A) * piece β (nearFaces A) := by
  ext x
  exact (boltzmann_faces β x).trans (split_weight β x (Finset.filter_subset _ _))

theorem denom_pos (β : ℝ) (A : Finset (Link L)) (x : Ω) :
    0 < refresh A (piece β (nearFaces A)) x := by
  have hc : Continuous (fun u => weight β (nearFaces A) (splice A x u)) :=
    (continuous_weight β _).comp (((exchange_cont A).comp
      (continuous_const.prodMk continuous_id)).fst)
  exact integral_exp_pos (hc.integrable_of_hasCompactSupport (μ := H)
    (HasCompactSupport.of_compactSpace _))

def conditionalMean (β : ℝ) (A : Finset (Link L)) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  let w := piece β (nearFaces A)
  ⟨fun x => refresh A (F * w) x / refresh A w x,
    (refresh A (F * w)).continuous.div (refresh A w).continuous (fun x => (denom_pos β A x).ne')⟩

theorem mean_outside (β : ℝ) (A : Finset (Link L)) (F : C(Ω, ℝ)) :
    Supports Aᶜ (conditionalMean β A F) := by
  intro x y he
  let w := piece β (nearFaces A)
  exact congrArg₂ (fun a b : ℝ => a / b) (refresh_support A (F * w) x y he)
    (refresh_support A w x y he)

theorem refresh_mass (β : ℝ) (A : Finset (Link L)) (F : C(Ω, ℝ)) :
    refresh A (F * mass β) =
      piece β (faces L \ nearFaces A) * refresh A (F * piece β (nearFaces A)) := by
  rw [mass_split β A, mul_left_comm F, pull _ _ _ (far_support β A)]

theorem mean_fiber (β : ℝ) (A : Finset (Link L)) (F : C(Ω, ℝ)) :
    refresh A (F * mass β) = refresh A (conditionalMean β A F * mass β) := by
  rw [refresh_mass β A, refresh_mass β A, pull _ _ _ (mean_outside β A F)]
  apply congrArg (fun g => piece β (faces L \ nearFaces A) * g)
  ext x
  exact (div_mul_cancel₀ _ (denom_pos β A x).ne').symm

end R35.Block
