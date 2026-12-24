import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWeighted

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

/-- The common exterior together with the links of B outside A which
share a plaquette with a link in A. -/
def rim (A B : Finset (Link L)) : Finset (Link L) :=
  (A ∪ B)ᶜ ∪ ((B \ A) ∩ (nearFaces A).biUnion (fun q => plaqLinks q.1 q.2.1 q.2.2))

theorem rim_out (A B : Finset (Link L)) : rim A B ⊆ Aᶜ := by
  unfold rim
  intro k hk
  apply Finset.mem_compl.mpr
  rcases Finset.mem_union.mp hk with ho | hi
  · exact fun ha => Finset.mem_compl.mp ho (Finset.mem_union.mpr (Or.inl ha))
  · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2

theorem rim_common (A B : Finset (Link L)) : (A ∪ B)ᶜ ⊆ rim A B := by
  unfold rim
  intro k hk
  exact Finset.mem_union.mpr (Or.inl hk)

/-- Splicing the same fresh field into A leaves only the coordinates in T
to compare when the original observable is supported on A ∪ T. -/
private theorem refresh_trim (A T : Finset (Link L)) (G : C(Ω, ℝ))
    (hg : Supports (A ∪ T) G) : Supports T (refresh A G) := by
  intro x y he
  change (∫ u, G (splice A x u) ∂H) = ∫ u, G (splice A y u) ∂H
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  apply hg
  rintro ⟨z, d⟩ hk
  by_cases ha : (z, d) ∈ A
  · simp only [splice, if_pos ha]
  · simp only [splice, if_neg ha]
    exact he (z, d) ((Finset.mem_union.mp hk).resolve_left ha)

/-- For a B-exterior observable, the conditional mean over A depends on
the common exterior and the facing links in B. The masks may overlap. -/
theorem mean_rim (β : ℝ) (A B : Finset (Link L)) (F : C(Ω, ℝ))
    (hf : Supports Bᶜ F) : Supports (rim A B) (conditionalMean β A F) := by
  have ho : Bᶜ ⊆ A ∪ rim A B := by
    intro k hk
    by_cases ha : k ∈ A
    · exact Finset.mem_union.mpr (Or.inl ha)
    · apply Finset.mem_union.mpr
      right
      apply rim_common A B
      exact Finset.mem_compl.mpr fun hu =>
        Finset.mem_compl.mp hk ((Finset.mem_union.mp hu).resolve_left ha)
  let w := piece β (nearFaces A)
  have hw : Supports (A ∪ rim A B) w := by
    apply piece_support β (nearFaces A)
    intro q hq k hk
    by_cases hb : k ∈ B
    · by_cases ha : k ∈ A
      · exact Finset.mem_union.mpr (Or.inl ha)
      · unfold rim
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, ha⟩,
          Finset.mem_biUnion.mpr ⟨q, hq, hk⟩⟩
    · exact ho (Finset.mem_compl.mpr hb)
  have hfw : Supports (A ∪ rim A B) (F * w) := by
    intro x y he
    change F x * w x = F y * w y
    exact congrArg₂ (· * ·) (hf x y (fun k hk => he k (ho hk))) (hw x y he)
  intro x y he
  exact congrArg₂ (fun a b : ℝ => a / b)
    (refresh_trim A (rim A B) (F * w) hfw x y he)
    (refresh_trim A (rim A B) w hw x y he)

end R35.Block
