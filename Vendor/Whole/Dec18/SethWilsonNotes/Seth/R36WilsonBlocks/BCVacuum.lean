import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCPair
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCIterate
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCComplete

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

theorem kernel_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] (K : ι → Submodule ℝ E)
    {y : E} (hy : y ∈ LinearMap.ker (generator K).toLinearMap) (i : ι) {z : E}
    (hz : z ∈ (K i)ᗮ) : ⟪y,z⟫ = 0 := by
  change generator K y = 0 at hy
  have he := (energy K y).symm
  rw [hy, inner_zero_right] at he
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖lossMap K i y‖)).mp
    he i (Finset.mem_univ i)
  have hv : lossMap K i y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hu : y ∈ (K i)ᗮᗮ := ((K i)ᗮ.starProjection_apply_eq_zero_iff).mp hv
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal hz hu

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- Change the test function, not the law used by the physical vector. -/
def undo (β : ℝ) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun x => F x / mass β x, F.continuous.div (mass β).continuous
    (fun _ => (Real.exp_pos _).ne')⟩

theorem undo_mass (β : ℝ) (F : C(Ω, ℝ)) : undo β F * mass β = F := by
  ext x
  exact div_mul_cancel₀ (F x) (Real.exp_pos _).ne'

theorem mass_undo (β : ℝ) (F : C(Ω, ℝ)) : undo β (F * mass β) = F := by
  ext x
  exact mul_div_cancel_right₀ (F x) (Real.exp_pos _).ne'

variable {n h : ℕ} [NeZero (n*h)]

theorem continuous_vacuum (d : Fin 4) (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h)
    (F : C(LatticeConfig 2 (n*h), ℝ)) (hf : wilsonExpectation 2 (n*h) β F = 0) :
    physical d β F ∈ (LinearMap.ker
      (generator (exterior (n := n) (h := h) d β)).toLinearMap)ᗮ := by
  intro y hy
  let P := fun G : C(LatticeConfig 2 (n*h), ℝ) => ⟪y, physical d β (undo β G)⟫
  have hz : P 0 = 0 := by
    have he : undo β (0 : C(LatticeConfig 2 (n*h), ℝ)) = 0 := by
      ext
      simp [undo]
    have hn₀ : physical d β (0 : C(LatticeConfig 2 (n*h), ℝ)) = 0 := by
      apply norm_eq_zero.mp
      rw [physical_norm]
      simp [wilsonExpectation]
    unfold P
    rw [he, hn₀, inner_zero_right]
  have hc (k : Link (n*h)) : ∃ i : Fin n, k ∈ mask (h := h) d i := by
    obtain ⟨i, hi⟩ := cover hn hh (k.1 d)
    exact ⟨i, (mem_mask d i k).mpr hi⟩
  have hi (i : Fin n) (G : C(LatticeConfig 2 (n*h), ℝ)) :
      P G = P (refresh (mask (h := h) d i) G) := by
    unfold P
    rw [← sub_eq_zero, ← inner_sub_right]
    apply kernel_orth (exterior (n := n) (h := h) d β) hy i
    apply same_fiber
    rw [undo_mass, undo_mass, refresh_twice]
  have hm : (∫ x, F x * Real.exp (-wilsonAction 2 (n*h) β x) ∂latticeHaar 2 (n*h)) = 0 := by
    rw [wilsonExpectation] at hf
    exact (div_eq_zero_iff.mp hf).resolve_right (wilsonPartitionFunction_pos 2 (n*h) β).ne'
  have hP := refresh_cover_zero (mask (n := n) (h := h) d) hc P hz hi (F * mass β) hm
  unfold P at hP
  rwa [mass_undo] at hP

/-- The joint kernel is invisible on every completed centered Wilson row.
No estimate on the spectrum of the block generator is used. -/
theorem wilson_vacuum (d : Fin 4) (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (t : ZMod (n*h)) :
    VacuumOn d β (exterior (n := n) (h := h) d β) t :=
  vacuum_of_continuous d β _ (continuous_vacuum d β hn hh) t

end R35.Block
