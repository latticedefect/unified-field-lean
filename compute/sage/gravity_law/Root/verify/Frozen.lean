import Vendor.Whole.Dec24.GravityLaw.Root.Theory
/-! Verifier's test: the clauses about `U` in `GowdyField` say nothing. Any `Q` can be replaced by one with a single space and `U = 1`. -/
set_option autoImplicit false
noncomputable section
namespace RH.GravityLaw.Root.VerifyPass3
open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints
open scoped Topology InnerProductSpace
variable {L : ℝ}

def frozen (Q : GowdyField L) : GowdyField L where
  H _ := Q.H 0
  normed _ := Q.normed 0
  inner _ := Q.inner 0
  complete _ := Q.complete 0
  vacuum := Q.vacuum
  φ := Q.W
  U _ _ := LinearIsometryEquiv.refl ℂ (Q.H 0)
  R := Q.R

theorem frozen_W (Q : GowdyField L) : (frozen Q).W = Q.W := by
  funext τ v h; exact LinearIsometryEquiv.ext fun x => rfl

theorem frozen_state (Q : GowdyField L) (w : List (Insertion L)) : (frozen Q).state w = Q.state w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Q.W a.1 a.2.1 a.2.2) ih

theorem frozen_clauses {Q : GowdyField L} (h : Q.Clauses) : (frozen Q).Clauses := by
  have e : (frozen Q).state = Q.state := funext (frozen_state Q)
  exact { cyclic := by rw [e]; exact h.cyclic
          evolution_refl := fun _ _ => rfl
          evolution_comp := fun _ _ _ _ => rfl
          time_continuous := h.time_continuous
          field_continuous := h.field_continuous
          time_slice := by rw [e]; exact h.time_slice
          rotation_group := h.rotation_group
          rotation_continuous := h.rotation_continuous
          rotation_vacuum := h.rotation_vacuum
          rotation_field := h.rotation_field
          causal := h.causal
          signal := h.signal
          decoupling := h.decoupling }

theorem frozen_isLimit {κ : Type*} {T : WaveSystem κ} {Q : GowdyField L} {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} (h : Q.IsLimit T g A V r) : (frozen Q).IsLimit T g A V r :=
  fun w w' => by rw [frozen_state, frozen_state]; exact h w w'

theorem frozen_classical {f : ℕ → Obs} {Q : ℝ → GowdyField L} (h : ClassicalLimit L f Q) :
    ClassicalLimit L f fun ħ => frozen (Q ħ) := h

/-- `GowdyExistence` gives, and so is equivalent to, the same statement with fields whose evolution is the identity. -/
theorem gowdyExistence_frozen {κ : Type*} {T : WaveSystem κ} (H : GowdyExistence T) :
    ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
      (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
      Separating f ∧ Renormalised Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L, (∀ ħ, ∃ Q₀ : GowdyField L, Q ħ = frozen Q₀) ∧
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).Clauses) ∧
        ClassicalLimit L f Q := fun L hL => by
  obtain ⟨f, Z, A, V, h1, h2, h3, h4⟩ := H L hL
  refine ⟨f, Z, A, V, h1, h2, h3, fun p hp => ?_⟩
  obtain ⟨Q, h5, h6⟩ := h4 p hp
  refine ⟨fun ħ => frozen (Q ħ), fun ħ => ⟨_, rfl⟩, fun ħ hħ => ?_, frozen_classical h6⟩
  obtain ⟨q, a, b, c⟩ := h5 ħ hħ
  exact ⟨q, a, frozen_isLimit b, frozen_clauses c⟩

#print axioms gowdyExistence_frozen
end RH.GravityLaw.Root.VerifyPass3
