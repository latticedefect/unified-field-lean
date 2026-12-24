import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWeighted
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCFar
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.AsterismsCheck

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem refresh_preserves (A B : Finset (Link L)) (F : C(Ω, ℝ)) (hf : Supports B F) :
    Supports B (refresh A F) := by
  intro x y he
  change (∫ u, F (splice A x u) ∂H) = ∫ u, F (splice A y u) ∂H
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  apply hf
  intro k hk
  simp only [splice, he k hk]

/-- No plaquette couples the two blocks. The factors on untouched faces
were canceled exactly in mean_fiber, without discarding an interaction. -/
theorem mean_preserves (β : ℝ) (A B : Finset (Link L))
    (ha : ∀ q : FaceId L, plaqLinks q.1 q.2.1 q.2.2 ⊆ Aᶜ ∨
        plaqLinks q.1 q.2.1 q.2.2 ⊆ Bᶜ)
    (F : C(Ω, ℝ)) (hf : Supports Bᶜ F) :
    Supports Bᶜ (conditionalMean β A F) := by
  let w := piece β (nearFaces A)
  have hw : Supports Bᶜ w := piece_support _ _ _ fun q hq =>
    (ha q).resolve_left (Finset.mem_filter.mp hq).2
  have hp : Supports Bᶜ (F * w : C(Ω, ℝ)) := by
    intro x y he
    exact congrArg₂ (fun a b : ℝ => a * b) (hf x y he) (hw x y he)
  intro x y he
  exact congrArg₂ (fun a b : ℝ => a / b) (refresh_preserves A _ _ hp x y he)
    (refresh_preserves A _ _ hw x y he)

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "W" => Space (n*h)
local notation "K" => (exterior (n := n) (h := h) d β)

theorem exterior_generator {j : Fin n} (F : C(LatticeConfig 2 (n*h), ℝ))
    (hf : ExteriorFn d j F) : physical d β F ∈ K j :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨F, hf, rfl⟩)

theorem separated_invariance (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n} (ha : Apart i j) :
    ∀ y ∈ K j, lossMap K i y ∈ K j := by
  unfold exterior
  apply invariant_closed_span
  rintro _ ⟨F, hF, rfl⟩
  let A := mask (h := h) d i
  let G := conditionalMean β A F
  have hg : ExteriorFn d i G := (exterior_iff _ _ _).mpr (mean_outside _ _ _)
  have hg' : ExteriorFn d j G := (exterior_iff _ _ _).mpr
    (mean_preserves β _ _ (plaq_apart d hn hh ha) F ((exterior_iff _ _ _).mp hF))
  change lossMap K i (physical d β F) ∈ K j
  rw [loss_fiber d β i F G hg (mean_fiber β A F)]
  exact (K j).sub_mem (exterior_generator d β F hF) (exterior_generator d β G hg')

theorem separated_commute (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n} (ha : Apart i j)
    (x : W) :
    lossMap K i (lossMap K j x) = lossMap K j (lossMap K i x) :=
  loss_commute K i j (separated_invariance d β hn hh ha) x

theorem separated_square (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n} (ha : Apart i j)
    (x : W) : ⟪lossMap K i x, lossMap K j x⟫ = ‖lossMap K i (lossMap K j x)‖ ^ 2 := by
  apply pair_square
  rw [separated_commute d β hn hh ha]
  exact (K j)ᗮ.starProjection_apply_mem _

end R35.Block
