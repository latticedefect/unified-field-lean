import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonCube.CubeSweep
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardRow

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false

open StatementsV3 R35.Ward R35.Spokes

namespace R35.Cube

variable {L : ℕ} [NeZero L] (β : ℝ) (s t : ZMod L) (c : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- The remaining quantitative hypothesis concerns only the Wilson
orbit sweeps. The finite sequence may depend on the centered input. -/
def SweepTest : Prop :=
  ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
    ∃ (n : ℕ) (g : Fin n → Ω), (∀ i, g i ^ 3 = 1) ∧ (∀ i, Silent t (g i)) ∧
      (1 - c ^ 2) * E β (fun U => probe F U ^ 2) ≤ paid β g (probe F)

theorem sweep_current (ht : SweepTest β s t c) : CurrentTest β s t c := by
  intro F hF
  obtain ⟨n,g,hg,hj,hp⟩ := ht F hF
  refine ⟨n,g,trials β g (probe F),hj,?_⟩
  rw [gain_paid β g (probe F) hg]
  exact hp

theorem sweep_iff_residual :
    SweepTest β s t c ↔
    ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
      ∃ (n : ℕ) (g : Fin n → Ω), (∀ i, g i ^ 3 = 1) ∧ (∀ i, Silent t (g i)) ∧
        E β (fun U => residual β g (probe F) U ^ 2) ≤
          c ^ 2 * E β (fun U => probe F U ^ 2) := by
  constructor <;> intro ht F hF
  · obtain ⟨n,g,hg,hj,hp⟩ := ht F hF
    refine ⟨n,g,hg,hj,?_⟩
    linarith only [hp, telescope β g (probe F) hg]
  · obtain ⟨n,g,hg,hj,hp⟩ := ht F hF
    refine ⟨n,g,hg,hj,?_⟩
    linarith only [hp, telescope β g (probe F) hg]

end R35.Cube
