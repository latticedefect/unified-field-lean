import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchMixed
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeRatio

set_option autoImplicit false
set_option maxHeartbeats 300000

open MeasureTheory StatementsV3 R35.Spokes

noncomputable section
namespace R35.Cross.Patch

local notation "G" => SUN 2
local notation "Ω" => LatticeConfig 2

/-- Expand every edge separately, so the masks are the actual subgraphs. -/
def every : Patch := ⟨oct, oct, fun _ => 1, Finset.Subset.refl _,
    Finset.Subset.refl _, fun _ => by norm_num⟩

theorem every_term (β : ℝ) {S : Finset E} (hS : S ≠ ∅) (Z : E → G) (g : V → G) :
    every.centered β S Z g =
      ∏ e ∈ S, (Triangle.D β (g (left e) * Z e * (g (right e))⁻¹) - 1) := by
  simp [centered, product, ordinary, every, edge, hS]

theorem every_empty (β : ℝ) (Z : E → G) (g : V → G) :
    every.centered β ∅ Z g = 0 := by simp [centered, product, ordinary, every]

variable (P : Patch) {L : ℕ}

theorem centered_sum (β : ℝ) (Z : E → G) (g : V → G) :
    (∑ S ∈ P.masks, P.centered β S Z g) =
      (∏ e ∈ P.edges, (1 + P.edge β Z g e)) - 1 := by
  have he : (∅ : Finset E) ∈ P.edges.powerset := by simp
  refine (Finset.sum_congr rfl (fun S h => P.expand β h Z g)).trans ?_
  rw [P.partition, Finset.sum_erase_eq_sub he, Finset.prod_empty, Finset.prod_one_add]

theorem recover_full (hedges : P.edges = oct) (hcoeff : P.coeff = fun _ => 1)
    (β : ℝ) (x : LatticeSite L) (U : Ω L) (Z : E → G) :
    (∑ S ∈ P.masks, P.correction β x U S Z) = full.correction β x U ∅ Z := by
  have he (g : V → G) : (∑ S ∈ P.masks, P.centered β S Z g) = full.centered β ∅ Z g := by
    rw [P.centered_sum, hedges]
    simp [centered, full_product, edge, hcoeff]
  have hi (S : Finset E) (_ : S ∈ P.masks) :
      Integrable (fun g => weight β (mixed x) (refill U x g) * P.centered β S Z g) vertexHaar :=
    ((continuous_mixed_weight β x U).mul (P.continuous_centered β S Z)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold correction tilted
  rw [← Finset.sum_div, ← integral_finsetSum _ hi]
  simp_rw [← Finset.mul_sum, he]

theorem recover_every (β : ℝ) (x : LatticeSite L) (U : Ω L) (Z : E → G) :
    (∑ S ∈ every.masks, every.correction β x U S Z) = full.correction β x U ∅ Z :=
  every.recover_full rfl rfl β x U Z

theorem recover_ratio (β : ℝ) (x : LatticeSite L) (U : Ω L) :
    (∑ S ∈ every.masks, every.correction β x U S (z U x)) =
      Spokes.inner β x (fun _ => 1) U / temporal β x U - 1 := by
  rw [recover_every, centered_identity]
  rfl

theorem correction_abs (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (U : Ω L) (Z : E → G) :
    (∑ S ∈ P.masks, |P.correction β x U S Z|) ≤ 1/40 :=
  (Finset.sum_le_sum fun _ hS => P.correction_le hL hβ h x U hS Z).trans P.mixed_total_le

theorem correction_signed (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (U : Ω L) (Z : E → G) {w : Finset E → ℝ}
    (hw : ∀ S ∈ P.masks, |w S| ≤ 1) :
    |∑ S ∈ P.masks, w S * P.correction β x U S Z| ≤ 1/40 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (P.correction_abs hL hβ h x U Z)
  refine Finset.sum_le_sum fun S hS => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw S hS)

def signed [NeZero L] (β : ℝ) (x : LatticeSite L) (w : Finset E → C(Ω L, ℝ)) :
    C(Ω L, ℝ) :=
  ⟨fun U => ∑ S ∈ P.masks, w S U * P.correction β x U S (z U x),
    by
      refine continuous_finsetSum _ fun S _ => (w S).continuous.mul ?_
      simpa only [Function.comp_def, id] using
        (P.continuous_correction β x S).comp (continuous_id.prodMk (continuous_z x))⟩

end R35.Cross.Patch
