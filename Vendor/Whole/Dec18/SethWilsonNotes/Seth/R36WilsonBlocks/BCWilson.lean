import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCCompare
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCGeometry
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCriterion

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open StatementsV3 R35.Spokes

noncomputable section
namespace R35.Block

variable {n h : ℕ} [NeZero (n * h)] (d : Fin 4) (β : ℝ)
local notation "Ω" => LatticeConfig 2 (n * h)
local notation "W" => Space (n * h)
local notation "T" => ZMod (n * h)

/-- Continuous observables of all link layers outside the block. -/
def ExteriorFn (d : Fin 4) (i : Fin n) (F : C(Ω, ℝ)) : Prop :=
  ∀ U V : Ω, (∀ z : LatticeSite (n * h), ¬Hits h i (z d) → U z = V z) → F U = F V

/-- Closed exterior space in the square-root Wilson density representation.
The projection onto it is conditional averaging in the weighted space. -/
def exterior (d : Fin 4) (β : ℝ) (i : Fin n) : Submodule ℝ W :=
  (Submodule.span ℝ {v | ∃ F : C(Ω, ℝ), ExteriorFn d i F ∧ v = physical d β F}).topologicalClosure

theorem boundary_le_exterior {t : T} {i : Fin n} (hm : ¬Hits h i t) :
    boundary d β t ≤ exterior (h := h) d β i := by
  unfold boundary exterior
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨F, rfl⟩
  refine ⟨probe F, ?_, rfl⟩
  intro U V e
  apply congrArg F
  funext z j
  exact congrFun (e z.val (by rw [z.property]; exact hm)) j.val

/-- For the comparison it suffices that the joint nullspace is vacuum on the two rows. -/
def VacuumOn (K : Fin n → Submodule ℝ W) (t : T) : Prop :=
  ∀ x : meanZero d β t, (x.val.val : W) ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ

/-- Signed correlation control on the two completed physical Wilson rows. -/
theorem wilson_unit (hn : 8 ≤ n) (hh : 2 ≤ h) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : SignedBound (exterior (n := n) (h := h) d β) ρ)
    (h0 : VacuumOn d β (exterior (n := n) (h := h) d β) 0)
    (h4 : VacuumOn d β (exterior (n := n) (h := h) d β) ((4*h : ℕ) : T))
    (x : meanZero d β (0 : T)) (y : meanZero d β ((4*h : ℕ) : T))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪(x.val.val : W), y.val.val⟫| ≤ 1 - ρ / 2 := by
  have hs : ((active hn).card : ℝ) ≤ 4 := by exact_mod_cast active_le hn
  have hx' (i : Fin n) (hm : ¬Hits h i 0) := boundary_le_exterior d β hm x.val.property
  have hy' (i : Fin n) (hm : ¬Hits h i ((4*h : ℕ) : T)) :=
    boundary_le_exterior d β hm y.val.property
  rw [show ρ / 2 = 2 * ρ / 4 by ring]
  have hx0 : ‖(x.val.val : W)‖ = 1 := hx
  have hy0 : ‖(y.val.val : W)‖ = 1 := hy
  refine compare_abs (exterior (n := n) (h := h) d β) (x:=x.val.val) (y:=y.val.val) hx0 hy0 (active hn) (by norm_num : (0:ℝ) < 4) hs ?_ ?_ hρ hb (h0 x) (h4 y)
  · intro i
    by_cases hi : Hits h i 0
    · exact Or.inr (hy' i (no_both hn hh hi))
    · exact Or.inl (hx' i hi)
  · intro i hi
    exact ⟨hx' i (outside hn hh hi).1, hy' i (outside hn hh hi).2⟩

/-- There is no semigroup or stochastic-time identification here.
This bounds the existing full centered Wilson row operator directly. -/
theorem wilson_norm (hn : 8 ≤ n) (hh : 2 ≤ h) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 2)
    (hb : SignedBound (exterior (n := n) (h := h) d β) ρ)
    (h0 : VacuumOn d β (exterior (n := n) (h := h) d β) 0)
    (h4 : VacuumOn d β (exterior (n := n) (h := h) d β) ((4*h : ℕ) : T)) :
    ‖rowTransfer d β (0 : T) ((4*h : ℕ) : T)‖ ≤ 1 - ρ / 2 := by
  have hc : 0 ≤ 1 - ρ / 2 := by linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro y hy
  let z := rowTransfer d β (0 : T) ((4*h : ℕ) : T) y
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · simpa [hz] using hc
  have hp := norm_pos_iff.mpr hz
  let x := ‖z‖⁻¹ • z
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have ht := wilson_unit d β hn hh hρ hb h0 h4 x y hx hy
  rw [← transfer_pair d β _ _ x.val y.val] at ht
  change |⟪x, z⟫| ≤ _ at ht
  unfold x at ht
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne',
    abs_of_pos hp] at ht
  exact ht

end R35.Block
