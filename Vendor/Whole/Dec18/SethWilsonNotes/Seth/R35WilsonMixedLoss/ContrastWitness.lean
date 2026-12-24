import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastDeficit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastPaid

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false

open StatementsV3 YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

private theorem witness_lower {F J : Ω → ℝ}
    (hf : Continuous F) (hj : Continuous J) (hJ : Supports Aᶜ J)
    (hzF : E β F = 0) (hzJ : E β J = 0) {b : ℝ} (hb : b ≤ patchLoss β A (diff F)) :
    E β (fun U => F U * J U) ^ 2 + b * E β (fun U => J U ^ 2) ≤
      E β (fun U => F U ^ 2) * E β (fun U => J U ^ 2) := by
  have hs : ∀ B ∈ [A], Supports Bᶜ J := by simpa using hJ
  have he := paid_witness β [A] hf hj hs hzF hzJ
  simp only [paid, add_zero] at he
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb
    (source_square_nonneg β J))) he

/-- The first mark can depend on every link. A single centered pair near
equality must have a small weighted replacement error at every patch
disjoint from the target, provided the target has nonzero energy. -/
theorem patch_witness {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : Supports Aᶜ J) (hzF : E β F = 0) (hzJ : E β J = 0) :
    E β (fun U => F U * J U) ^ 2 + average β (jumpDiag β A F) / 2 * E β (fun U => J U ^ 2) ≤
      E β (fun U => F U ^ 2) * E β (fun U => J U ^ 2) :=
  witness_lower β A hf hj hJ hzF hzJ (patchLoss_diag β A hf)

theorem patch_witness_card {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : Supports Aᶜ J) (hzF : E β F = 0) (hzJ : E β J = 0)
    {M : ℕ} (hm : (boundary A).card ≤ M) :
    E β (fun U => F U * J U) ^ 2 +
      (1 - Real.tanh (2 * |β| * (M : ℝ)) ^ 2) / 2 *
        average β (fun p => jump A F p ^ 2) * E β (fun U => J U ^ 2) ≤
      E β (fun U => F U ^ 2) * E β (fun U => J U ^ 2) :=
  witness_lower β A hf hj hJ hzF hzJ (patchLoss_jump β A hf hm)

end R35.Cut

namespace R35.Spokes

open R35.Cut

/-- The factor two on average gives the full expectation over two
independent copies. The patch can depend on F but must avoid every target
mark. No cardinality estimate is used in this criterion. -/
theorem jump_visible {L : ℕ} [NeZero L] (β : ℝ) (s t : ZMod L) {c : ℝ}
    (h : ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
      ∃ A : Finset (Link L), avoidsRow t [A] ∧
        4 * (1 - c ^ 2) * wilsonExpectation 2 L β (fun U => probe F U ^ 2) ≤
          2 * average β (jumpDiag β A (probe F))) :
    VisibleTest β s t c := by
  intro F hF
  obtain ⟨A, hA, hw⟩ := h F hF
  refine ⟨[A], hA, Or.inr ?_⟩
  simp only [paid, add_zero]
  linarith only [hw, patchLoss_diag β A (probe F).continuous]

end R35.Spokes
