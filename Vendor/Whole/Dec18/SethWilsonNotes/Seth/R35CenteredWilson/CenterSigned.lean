import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCycle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterFinite

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3 R35.Cut YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Spokes

variable {L n : ℕ} [NeZero L] (β : ℝ) (A : Fin n → Finset (Link L))
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

def signedMark (F : Ω → ℝ) (p : Pair L) : ℝ := product β A p * diff F p

def predictor (F : Ω → ℝ) : Ω → ℝ := marginal β (signedMark β A F)

/-- The three-copy cycle term removes the residual orthogonal to every
difference of a one-copy mark. The factor 1/2 is already in triple. -/
def score (F : Ω → ℝ) : ℝ :=
  retained β A F - triple β (fun q => cycleSum (signedMark β A F) q ^ 2) / 3

theorem signed_cont {F : Ω → ℝ} (hf : Continuous F) : Continuous (signedMark β A F) :=
  (continuous_product β A).mul (diff_cont hf)

theorem signed_swap (F : Ω → ℝ) (p : Pair L) :
    signedMark β A F p.swap = -signedMark β A F p := by
  simp only [signedMark, product_swap, diff, Prod.fst_swap, Prod.snd_swap]
  rw [← mul_neg, neg_sub]

theorem predictor_mean {F : Ω → ℝ} (hf : Continuous F) : E β (predictor β A F) = 0 :=
  marginal_zero β (signed_cont β A hf) (signed_swap β A F)

theorem predictor_square {F : Ω → ℝ} (hf : Continuous F) :
    score β A F = E β (fun U => predictor β A F U ^ 2) := by
  have he : retained β A F = E β (fun U => predictor β A F U ^ 2) +
      loss β (signedMark β A F) := projection_square β (signed_cont β A hf) (signed_swap β A F)
  rw [score, he, cycle_loss β (signed_cont β A hf) (signed_swap β A F)]
  ring

theorem score_le_retained {F : Ω → ℝ} (hf : Continuous F) :
    score β A F ≤ retained β A F := by
  rw [score, cycle_loss β (signed_cont β A hf) (signed_swap β A F)]
  linarith only [loss_nonneg β (signedMark β A F)]

variable (hd : ∀ i j, i ≠ j → Disjoint (Cut.boundary (A i)) (Cut.boundary (A j)))
include hd

theorem predictor_identity {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hF : ∀ i, Supports (A i) F) (hJ : ∀ i, Supports (A i)ᶜ J) :
    E β (fun U => F U * J U) - E β F * E β J =
      E β (fun U => predictor β A F U * J U) :=
  (signed_product β A hd hf hj hF hJ).trans
    (signed_projection β (signed_cont β A hf) (signed_swap β A F) hj)

theorem signed_covariance {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hF : ∀ i, Supports (A i) F) (hJ : ∀ i, Supports (A i)ᶜ J)
    (hzJ : E β J = 0) :
    |E β (fun U => F U * J U)| ≤ Real.sqrt (score β A F) *
      Real.sqrt (E β (fun U => J U ^ 2)) := by
  have he := signed_product β A hd hf hj hF hJ
  rw [hzJ, mul_zero, sub_zero] at he
  rw [he, predictor_square β A hf]
  exact projected_cs β (signed_cont β A hf) (signed_swap β A F) hj hzJ

omit hd in
theorem row_signed (s t : ZMod L) {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
      score β (slab s t) (probe F) ≤ c ^ 2 * E β (fun U => probe F U ^ 2)) :
    ‖rowTransfer 0 β s t‖ ≤ c := by
  apply (row_criterion _ _ _ _ hc).mpr
  intro F J hF hJ
  have hb := Real.sqrt_le_sqrt (hr F hF)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc] at hb
  exact (signed_covariance β (slab s t) (slab_disjoint s t) (probe F).continuous
    (probe J).continuous (fun i => slab_source s t i F) (fun i => slab_target s t i J)
    hJ).trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))

end R35.Spokes
