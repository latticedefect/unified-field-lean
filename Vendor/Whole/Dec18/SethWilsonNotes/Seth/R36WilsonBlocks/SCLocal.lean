import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCKernel
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCDegree

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- Only faces in the Wilson action contribute to the conditional density. -/
private theorem single_mean_away (β : ℝ) (e f : Link L) (ha : ¬ coface e f)
    (F : C(Ω, ℝ)) (hf : Supports ({f} : Finset (Link L))ᶜ F) :
    Supports ({f} : Finset (Link L))ᶜ (conditionalMean β {e} F) := by
  let w := piece β (nearFaces {e})
  have hw : Supports ({f} : Finset (Link L))ᶜ w := by
    refine piece_support β (nearFaces {e}) _ ?_
    intro q hq k hk
    apply Finset.mem_compl.mpr
    intro hkf
    rw [Finset.mem_singleton.mp hkf] at hk
    obtain ⟨hqf, hne⟩ := Finset.mem_filter.mp hq
    apply hne
    intro t ht
    apply Finset.mem_compl.mpr
    intro hte
    rw [Finset.mem_singleton.mp hte] at ht
    exact ha ⟨q, hqf, ht, hk⟩
  have hp : Supports ({f} : Finset (Link L))ᶜ (F * w : C(Ω, ℝ)) :=
    fun x y he => congrArg₂ (fun a b : ℝ => a * b) (hf x y he) (hw x y he)
  intro x y he
  exact congrArg₂ (fun a b : ℝ => a / b) (refresh_preserves {e} _ _ hp x y he)
    (refresh_preserves {e} _ _ hw x y he)

private theorem sc_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (K : ι → Submodule ℝ E) (i : ι)
    {x y : E} (hm : y ∈ K i) (he : x - y ∈ (K i)ᗮ) : lossMap K i x = x - y := by
  apply Submodule.eq_starProjection_of_mem_orthogonal he
  rw [sub_sub_cancel]
  exact Submodule.le_orthogonal_orthogonal _ hm

theorem single_far (d : Fin 4) (β : ℝ) (S : Finset (Link L)) (i j : S)
    (ha : ¬ coface i.val j.val) (x : Space L) :
    0 ≤ ⟪lossMap (singles d β S) i x, lossMap (singles d β S) j x⟫ := by
  let K := singles d β S
  have hinv : ∀ y ∈ K j, lossMap K i y ∈ K j := by
    change ∀ y ∈ offSpace d β {j.val}, lossMap K i y ∈ offSpace d β {j.val}
    unfold offSpace
    apply invariant_closed_span
    rintro _ ⟨F, hF, rfl⟩
    let G := conditionalMean β {i.val} F
    have hm : physical d β G ∈ K i := off_mem d β {i.val} G (mean_outside _ _ _)
    have ho : physical d β F - physical d β G ∈ (K i)ᗮ :=
      off_fiber d β {i.val} F G (mean_fiber β {i.val} F)
    have he : lossMap K i (physical d β F) = physical d β F - physical d β G :=
      sc_diff K i hm ho
    rw [he]
    exact (K j).sub_mem (off_mem d β {j.val} F hF)
      (off_mem d β {j.val} G (single_mean_away β i.val j.val ha F hF))
  have hm : lossMap K i (lossMap K j x) ∈ (K j)ᗮ := by
    rw [loss_commute K i j hinv x]
    exact (K j)ᗮ.starProjection_apply_mem _
  exact (sq_nonneg _).trans (pair_square K i j x hm).ge

end R35.Block
