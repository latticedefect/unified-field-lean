import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCGraph
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCLocal
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCExterior

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

private theorem sc_losses {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (K : ι → Submodule ℝ E) (i j : ι)
    (hi : IsClosed (K i : Set E)) (hj : IsClosed (K j : Set E))
    (he : Edge (K i) (K j) (1/256)) (x : E) :
    -(1/256 : ℝ)*(‖lossMap K i x‖^2 + ‖lossMap K j x‖^2) ≤
      2*⟪lossMap K i x, lossMap K j x⟫ := by
  unfold lossMap
  have hp := edge_product hi hj (by norm_num) he x
  linarith only [hp, sq_nonneg (‖(K i)ᗮ.starProjection x‖ - ‖(K j)ᗮ.starProjection x‖)]

theorem single_near (d : Fin 4) (β : ℝ) (hb : |β| ≤ 1/32768)
    (S : Finset (Link L)) (i j : S) (x : Space L) :
    -(1/256 : ℝ)*(‖lossMap (singles d β S) i x‖^2 + ‖lossMap (singles d β S) j x‖^2) ≤
      2*⟪lossMap (singles d β S) i x, lossMap (singles d β S) j x⟫ :=
  sc_losses (singles d β S) i j (Submodule.isClosed_topologicalClosure _)
    (Submodule.isClosed_topologicalClosure _) (single_edge d β hb i.val j.val) x

private theorem sc_weaken (A : Finset (Link L)) (e : Link L)
    (he : e ∈ A) (U : C(Ω, ℝ)) (hu : Supports Aᶜ U) :
    Supports ({e} : Finset (Link L))ᶜ U := by
  intro x y h
  apply hu x y
  intro k hk
  apply h k
  apply Finset.mem_compl.mpr
  intro hke
  rw [Finset.mem_singleton.mp hke] at hk
  exact Finset.mem_compl.mp hk he

/-- Uniform for every pair of masks. Only U has to be conditionally centered. -/
theorem small_masks (d : Fin 4) (β : ℝ) (hb : |β| ≤ 1/32768) (A B : Finset (Link L))
    (U V : C(Ω, ℝ)) (hu : Supports Aᶜ U) (hv : Supports Bᶜ V)
    (hc : CenteredOff d β (A ∪ B) U) :
    ⟪physical d β U, physical d β V⟫ ≤ (15/34 : ℝ)*‖physical d β U‖*‖physical d β V‖ := by
  classical
  let S := A ∪ B
  let X := Finset.univ.filter (fun i : S => i.val ∈ A)
  refine graph_angle (singles d β S) (fun i j : S => coface i.val j.val)
    (fun _ _ => coface_symm) (coface_count S) (fun i j _ h => single_far d β S i j h)
    (fun i j _ _ => single_near d β hb S i j) X _ _ (restricted_kernel d β S U hc) ?_ ?_
  · intro i hi
    exact off_mem d β {i.val} U (sc_weaken A i.val (Finset.mem_filter.mp hi).2 U hu)
  · intro i hi
    have hb' : i.val ∈ B := (Finset.mem_union.mp i.property).resolve_left
      (fun ha => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
    exact off_mem d β {i.val} V (sc_weaken B i.val hb' V hv)

theorem small_pinned {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ) (hh : 2 ≤ h)
    (hb : |β| ≤ 1/32768) : PinnedTest d β n h (15/34) := by
  refine (pinned_iff d β hh (by norm_num : (0:ℝ) ≤ 15/34)).mpr ?_
  intro i j _ _ U V hU hV hc _
  refine small_masks d β hb (mask (h := h) d i) (mask (h := h) d j) U V ?_ ?_ hc
  · exact fun x y hxy => hU x y fun k hk => hxy k (rim_out _ _ hk)
  · exact fun x y hxy => hV x y fun k hk => hxy k (rim_out _ _ hk)

end R35.Block
