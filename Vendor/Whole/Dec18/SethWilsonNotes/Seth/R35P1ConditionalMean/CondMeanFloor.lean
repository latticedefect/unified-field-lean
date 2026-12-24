import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35P1ConditionalMean.CondMean
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleList

/-!
# The conditional mean is the floor of Codex's visible passes

Link between `R35.P1.condMean` and `R35.Cut.pass` / `R35.Cut.paid` of the packet
`scratch/codex/r35-visible-wilson-2026-12-13`. Exact identity with its remainder kept.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open MeasureTheory StatementsV3 R35.Cut R35.Spokes YMIRBasin.ConcreteLink

noncomputable section
namespace R35.P1

variable {L : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- Any centred one-copy representative `G` of the pairings with `rstar β D F`, pushed through
any list of exchanges inside `D`, keeps at least the second moment of `rstar β D F`. -/
theorem pass_floor (l : List (Finset (Link L))) {D : Finset (Link L)} (hl : ∀ B ∈ l, B ⊆ D)
    {G F : Ω → ℝ} (hG : Continuous G) (hF : Continuous F) (hzG : E β G = 0)
    (hrep : E β (fun U => G U * rstar β D F U) = E β (fun U => rstar β D F U ^ 2)) :
    E β (fun U => G U ^ 2) - paid β l (diff G) =
      E β (fun U => rstar β D F U ^ 2) +
        Cut.average β (fun p => (pass β l (diff G) p - diff (rstar β D F) p) ^ 2) := by
  have hr := rstar_cont β D hF
  have hy := pass_cont β l (diff_cont hG)
  have hdr := diff_cont hr
  have hpair := pass_pair β l (diff_cont hG) hr
    (fun B hB => supports_mono (Finset.compl_subset_compl.mpr (hl B hB)) (rstar_supports β D F))
  have hcov := replica_covariance β hG hr
  have hsr := diff_square β hr (rstar_mean β D hF)
  have hsg := diff_square β hG hzG
  have hen := pass_energy β l (diff_cont hG)
  have hyy : Continuous (fun p => pass β l (diff G) p ^ 2) := hy.pow 2
  have hyd : Continuous (fun p => pass β l (diff G) p * diff (rstar β D F) p) := hy.mul hdr
  have hdd : Continuous (fun p => diff (rstar β D F) p ^ 2) := hdr.pow 2
  have e0 : Cut.average β (fun p => (pass β l (diff G) p - diff (rstar β D F) p) ^ 2) =
      Cut.average β (fun p =>
        (pass β l (diff G) p ^ 2 - pass β l (diff G) p * diff (rstar β D F) p) -
          (pass β l (diff G) p * diff (rstar β D F) p - diff (rstar β D F) p ^ 2)) :=
    congrArg (Cut.average β) (by funext p; ring)
  have hl1 : Continuous (fun p =>
      pass β l (diff G) p ^ 2 - pass β l (diff G) p * diff (rstar β D F) p) := hyy.sub hyd
  have hl2 : Continuous (fun p =>
      pass β l (diff G) p * diff (rstar β D F) p - diff (rstar β D F) p ^ 2) := hyd.sub hdd
  have e1 := average_sub β hl1 hl2
  have e2 := average_sub β hyy hyd
  have e3 := average_sub β hyd hdd
  rw [hzG, zero_mul, sub_zero, hrep] at hcov
  linarith

/-- Floor for the direct start `diff F` of Codex's `VisibleTest`. -/
theorem direct_floor (l : List (Finset (Link L))) {D : Finset (Link L)}
    (hl : ∀ B ∈ l, B ⊆ D) {F : Ω → ℝ} (hF : Continuous F) (hz : E β F = 0) :
    E β (fun U => (condMean β D F U - E β F) ^ 2) ≤
      E β (fun U => F U ^ 2) - paid β l (diff F) := by
  have h := pass_floor β l hl hF hF hz (rstar_cross β D hF)
  have hn : 0 ≤ Cut.average β (fun p => (pass β l (diff F) p - diff (rstar β D F) p) ^ 2) :=
    average_sq_nonneg β _
  have he : E β (fun U => (condMean β D F U - E β F) ^ 2) = E β (fun U => rstar β D F U ^ 2) :=
    rfl
  linarith

/-- Floor for the predictor start `diff (predictor β A F)` of Codex's `VisibleTest`. -/
theorem predictor_floor {n : ℕ} (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (Cut.boundary (A i)) (Cut.boundary (A j)))
    (l : List (Finset (Link L))) {D : Finset (Link L)} (hD : ∀ i, A i ⊆ D)
    (hl : ∀ B ∈ l, B ⊆ D) {F : Ω → ℝ} (hF : Continuous F) (hs : ∀ i, Supports (A i) F) :
    E β (fun U => (condMean β D F U - E β F) ^ 2) ≤
      score β A F - paid β l (diff (predictor β A F)) := by
  have hp : Continuous (predictor β A F) := expect_cont β (signed_cont β A hF)
  have h := pass_floor β l hl hp hF (predictor_mean β A hF) (predictor_rstar β A hd hD hF hs)
  have hsq := predictor_square β A hF
  have hn : 0 ≤ Cut.average β
      (fun p => (pass β l (diff (predictor β A F)) p - diff (rstar β D F) p) ^ 2) :=
    average_sq_nonneg β _
  have he : E β (fun U => (condMean β D F U - E β F) ^ 2) = E β (fun U => rstar β D F U ^ 2) :=
    rfl
  linarith

end R35.P1
