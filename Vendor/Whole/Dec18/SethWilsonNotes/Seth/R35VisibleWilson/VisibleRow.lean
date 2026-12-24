import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleList
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterScale

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false

open StatementsV3 R35.Cut YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L
local notation "Patches" => List (Finset (Link L))

def avoidsRow (t : ZMod L) (l : Patches) : Prop :=
  ∀ A ∈ l, ∀ J : C(Slice 0 t, ℝ), Supports Aᶜ (probe J)

/-- A list can start directly with the source difference or with the
difference of the signed slab predictor. The choice and the list may
depend on F. The same choices must work for every target mark. -/
def VisibleTest (β : ℝ) (s t : ZMod L) (c : ℝ) : Prop :=
  ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 → ∃ l : Patches, avoidsRow t l ∧
    (score β (slab s t) (probe F) - paid β l (diff (predictor β (slab s t) (probe F))) ≤
        c ^ 2 * E β (fun U => probe F U ^ 2) ∨
     E β (fun U => probe F U ^ 2) - paid β l (diff (probe F)) ≤
        c ^ 2 * E β (fun U => probe F U ^ 2))

theorem source_visible (β : ℝ) (s t : ZMod L) {c : ℝ} (ht : SourceTest β s t c) :
    VisibleTest β s t c := by
  intro F hz
  refine ⟨[], fun A h => False.elim (List.not_mem_nil h), Or.inl ?_⟩
  simpa only [paid, sub_zero] using ht F hz

theorem predictor_bound (β : ℝ) {s t : ZMod L} (l : Patches)
    (F : C(Slice 0 s, ℝ)) (J : C(Slice 0 t, ℝ))
    (hJ : ∀ A ∈ l, Supports Aᶜ (probe J)) (hzJ : rowMean β J = 0) :
    |E β (fun U => probe F U * probe J U)| ≤
      Real.sqrt (score β (slab s t) (probe F) -
        paid β l (diff (predictor β (slab s t) (probe F)))) *
      Real.sqrt (E β (fun U => probe J U ^ 2)) := by
  have he := predictor_identity β (slab s t) (slab_disjoint s t)
    (probe F).continuous (probe J).continuous
    (fun i => slab_source s t i F) (fun i => slab_target s t i J)
  change E β (probe J) = 0 at hzJ
  rw [hzJ, mul_zero, sub_zero] at he
  rw [he, predictor_square β (slab s t) (probe F).continuous]
  exact pass_bound β l (expect_cont β (signed_cont β (slab s t) (probe F).continuous))
    (probe J).continuous hJ (predictor_mean β (slab s t) (probe F).continuous) hzJ

theorem visible_row (β : ℝ) (s t : ZMod L) {c : ℝ} (hc : 0 ≤ c)
    (ht : VisibleTest β s t c) : ‖rowTransfer 0 β s t‖ ≤ c := by
  apply (row_criterion _ _ _ _ hc).mpr
  intro F J hF hJ
  obtain ⟨l, hl, hb⟩ := ht F hF
  have hs : ∀ A ∈ l, Supports Aᶜ (probe J) := fun A ha => hl A ha J
  have bound {a : ℝ} (ha : a ≤ c ^ 2 * E β (fun U => probe F U ^ 2)) :
      Real.sqrt a ≤ c * Real.sqrt (E β (fun U => probe F U ^ 2)) := by
    have h := Real.sqrt_le_sqrt ha
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc] at h
  rcases hb with hp | hd
  · exact (predictor_bound β l F J hs hJ).trans
      (mul_le_mul_of_nonneg_right (bound hp) (Real.sqrt_nonneg _))
  · exact (pass_bound β l (probe F).continuous (probe J).continuous hs hF hJ).trans
      (mul_le_mul_of_nonneg_right (bound hd) (Real.sqrt_nonneg _))

end R35.Spokes
