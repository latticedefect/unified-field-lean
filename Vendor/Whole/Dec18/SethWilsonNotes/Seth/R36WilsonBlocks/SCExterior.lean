import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCIntegral
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCKernel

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

open R35.Cross
local notation "W" => Space L

private def scLin (d : Fin 4) (β : ℝ) :
    C(LatticeConfig 2 L, ℝ) →ₗ[ℝ] Space L where
  toFun := physical d β
  map_add' F G := by
    unfold physical state
    rw [← map_add]
    apply congrArg (embed (latticeHaar 2 L))
    ext U
    simp [amplitude, orient, mul_add]
  map_smul' c F := by
    change physical d β (c • F) = c • physical d β F
    unfold physical state
    rw [← map_smul]
    apply congrArg (embed (latticeHaar 2 L))
    ext U
    simp [amplitude, orient, mul_left_comm]

private def scTests (d : Fin 4) (β : ℝ) (A : Finset (Link L)) : Submodule ℝ W where
  carrier := {v | ∃ F : C(Ω, ℝ), Supports Aᶜ F ∧ v = physical d β F}
  zero_mem' := ⟨0, fun _ _ _ => rfl, (map_zero (scLin (L := L) d β)).symm⟩
  add_mem' := by
    rintro _ _ ⟨F, hf, rfl⟩ ⟨G, hg, rfl⟩
    refine ⟨F + G, ?_, (map_add (scLin d β) F G).symm⟩
    intro x y he
    exact congrArg₂ (fun a b : ℝ => a + b) (hf x y he) (hg x y he)
  smul_mem' := by
    rintro c _ ⟨F, hf, rfl⟩
    refine ⟨c • F, ?_, (map_smul (scLin d β) c F).symm⟩
    intro x y he
    exact congrArg (fun a : ℝ => c • a) (hf x y he)

/-- Every vector in the completed exterior is approximated by individual
continuous exterior observables in the physical Hilbert norm. -/
private theorem scClosure (d : Fin 4) (β : ℝ) (A : Finset (Link L)) {x : W}
    (hx : x ∈ offSpace d β A) :
    x ∈ closure {v : W | ∃ F : C(Ω, ℝ), Supports Aᶜ F ∧ v = physical d β F} := by
  change x ∈ (Submodule.span ℝ (scTests d β A : Set W)).topologicalClosure at hx
  rw [Submodule.span_eq] at hx
  exact hx


private theorem sc_left (d : Fin 4) (β : ℝ) (hb : |β| ≤ 1/32768) (e : Link L)
    (p : W) (hp : p ∈ offSpace d β {e}) (V : C(Ω, ℝ)) :
    2 * ⟪p, physical d β V - physical d β (refresh {e} V)⟫ ≤
      1/256 * (‖p‖^2 + ‖physical d β V‖^2) := by
  let T := {z : W | 2 * ⟪z, physical d β V - physical d β (refresh {e} V)⟫ ≤
      1/256 * (‖z‖^2 + ‖physical d β V‖^2)}
  have ht : IsClosed T :=
    isClosed_le (continuous_const.mul (continuous_id.inner continuous_const))
      (continuous_const.mul ((continuous_id.norm.pow 2).add continuous_const))
  refine (closure_minimal ?_ ht) (scClosure d β {e} hp)
  rintro _ ⟨U, hu, rfl⟩
  exact sc_continuous d β hb e U V hu

private theorem sc_quad (d : Fin 4) (β : ℝ) (hb : |β| ≤ 1/32768) (e f : Link L)
    (p q : W) (hp : p ∈ offSpace d β {e})
    (ho : p ∈ (offSpace d β {e} ⊓ offSpace d β {f})ᗮ) (hq : q ∈ offSpace d β {f}) :
    2 * ⟪p,q⟫ ≤ 1/256 * (‖p‖^2 + ‖q‖^2) := by
  let T := {z : W | 2 * ⟪p,z⟫ ≤ 1/256 * (‖p‖^2 + ‖z‖^2)}
  have ht : IsClosed T :=
    isClosed_le (continuous_const.mul (continuous_const.inner continuous_id))
      (continuous_const.mul (continuous_const.add (continuous_id.norm.pow 2)))
  refine (closure_minimal ?_ ht) (scClosure d β {f} hq)
  rintro _ ⟨V, hv, rfl⟩
  have hm : physical d β (refresh {e} V) ∈ offSpace d β {e} ⊓ offSpace d β {f} :=
    ⟨off_mem d β _ _ (refresh_support _ _), off_mem d β _ _ (refresh_preserves _ _ _ hv)⟩
  have hz : ⟪p, physical d β (refresh {e} V)⟫ = 0 := by
    rw [real_inner_comm]
    exact ho _ hm
  have he := sc_left d β hb e p hp V
  rw [inner_sub_right, hz, sub_zero] at he
  exact he

/-- A bound on the angle of the completed single-link exteriors. -/
theorem single_edge (d : Fin 4) (β : ℝ) (hb : |β| ≤ 1/32768) (e f : Link L) :
    Edge (offSpace d β {e}) (offSpace d β {f}) (1/256) := by
  intro p hp ho q hq
  by_cases hpz : p = 0
  · simp [hpz]
  by_cases hqz : q = 0
  · simp [hqz]
  have hl := sc_quad d β hb e f (‖q‖ • p) (‖p‖ • q)
    (Submodule.smul_mem _ _ hp) (Submodule.smul_mem _ _ ho) (Submodule.smul_mem _ _ hq)
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_norm, mul_pow] at hl
  have hr := mul_pos (norm_pos_iff.mpr hpz) (norm_pos_iff.mpr hqz)
  apply le_of_mul_le_mul_left _ hr
  linarith only [hl]

end R35.Block
