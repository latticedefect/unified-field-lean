-- PORT: declarations of Mathlib 16edf57 `Mathlib.Topology.Spectral.ConstructibleTopology` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Topology.Constructible
public import WeilPortMathlib.Backport.Order.BooleanSubalgebra
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

@[expose] public section

variable {X : Type*} [TopologicalSpace X]

open TopologicalSpace Topology
open scoped Topology

-- PORT: 16edf57 (copied)
variable (X) in
@[simp]
lemma empty_mem_constructibleTopologySubbasis : ∅ ∈ constructibleTopologySubbasis X :=
  Or.intro_left _ ⟨isOpen_empty, isCompact_empty⟩

-- PORT: 16edf57 (copied)
lemma compl_image_constructibleTopologySubbasis :
    compl '' constructibleTopologySubbasis X = constructibleTopologySubbasis X := by
  grind [constructibleTopologySubbasis, isClosed_compl_iff, compl_compl]

-- PORT: 16edf57 (copied)
lemma latticeClosure_constructibleTopologySubbasis [CompactSpace X] [QuasiSeparatedSpace X] :
    latticeClosure (constructibleTopologySubbasis X) = { s | IsConstructible s } := by
  rw [← BooleanSubalgebra.closure_eq_latticeClosure (empty_mem_constructibleTopologySubbasis X)
      compl_image_constructibleTopologySubbasis]
  dsimp only [IsConstructible, SetLike.setOfPred_mem_eq]
  congr 1
  refine le_antisymm ?_ (BooleanSubalgebra.closure_mono ?_)
  · rw [BooleanSubalgebra.closure_le]
    rintro s (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · apply BooleanSubalgebra.subset_closure
      grind [QuasiSeparatedSpace.isRetrocompact_iff_isCompact]
    · rw [← compl_compl s]
      refine BooleanSubalgebra.compl_mem (BooleanSubalgebra.subset_closure ?_)
      grind [QuasiSeparatedSpace.isRetrocompact_iff_isCompact, IsClosed.isOpen_compl]
  · grind [QuasiSeparatedSpace.isRetrocompact_iff_isCompact, constructibleTopologySubbasis]

-- PORT: 16edf57 (copied)
lemma constructibleTopologySubbasis_subset_isConstructible
    [CompactSpace X] [QuasiSeparatedSpace X] :
    constructibleTopologySubbasis X ⊆ { s | IsConstructible s } := by
  simp [← latticeClosure_constructibleTopologySubbasis]

-- PORT: 16edf57 (copied)
private lemma generateFrom_latticeClosure {α : Type*} (s : Set (Set α)) :
    generateFrom (latticeClosure s) = generateFrom s := by
  let : TopologicalSpace α := generateFrom s
  refine le_antisymm (generateFrom_anti subset_latticeClosure) ?_
  refine le_generateFrom fun o hos => ?_
  induction hos using latticeClosure_sup_inf_induction with
  | mem _ has => exact isOpen_generateFrom_of_mem has
  | sup _ _ _ _ ha hb => exact ha.union hb
  | inf _ _ _ _ ha hb => exact ha.inter hb

-- PORT: 16edf57 (copied)
variable (X) in
lemma constructibleTopology_eq_generateFrom_isConstructible
    [CompactSpace X] [QuasiSeparatedSpace X] :
    constructibleTopology X = generateFrom { s | IsConstructible s } := by
  rw [constructibleTopology, ← generateFrom_latticeClosure (constructibleTopologySubbasis X),
    latticeClosure_constructibleTopologySubbasis]
