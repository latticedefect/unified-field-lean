import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchBound

set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3

noncomputable section
namespace R35.Cross.Patch

local notation "G" => SUN 2

variable (P : Patch) {β : ℝ}

def osc (S : Finset E) : ℝ := ∑ s ∈ P.fiber S, (7/90 : ℝ)^s.card

def variation (n : ℕ) : ℝ := (1 + (7:ℝ)/90)^n - 1

theorem osc_nonneg (S : Finset E) : 0 ≤ P.osc S :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem osc_total : (∑ S ∈ P.masks, P.osc S) = variation P.edges.card := by
  have he : (∅ : Finset E) ∈ P.edges.powerset := by simp
  unfold osc variation
  rw [P.partition, Finset.sum_erase_eq_sub he, Finset.card_empty, pow_zero]
  congr 1
  simpa only [Finset.prod_const] using
    (Finset.prod_one_add (f := fun _ => (7/90 : ℝ)) P.edges).symm

theorem product_le (hβ : 0 ≤ β) (h : β ≤ 3/50) {S : Finset E} (hm : S ∈ P.masks)
    (z : E → G) (g : V → G) :
    |P.product β S z g - (if S = ∅ then 1 else 0)| ≤ P.osc S := by
  rw [P.expand β hm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun s _ => prod_bound s _ (fun e _ => P.edge_bound hβ h z g e)

theorem pointwise (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) (g : V → G) :
    (∑ S ∈ P.masks, |P.product β S z g - (if S = ∅ then 1 else 0)|) ≤
      (1 + (7:ℝ)/90)^P.edges.card - 1 :=
  (Finset.sum_le_sum fun _ hs => P.product_le hβ h hs z g).trans_eq P.osc_total

theorem signed_pointwise (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) (g : V → G)
    {w : Finset E → ℝ} (hw : ∀ S ∈ P.masks, |w S| ≤ 1) :
    |∑ S ∈ P.masks, w S * (P.product β S z g - (if S = ∅ then 1 else 0))| ≤
      (1 + (7:ℝ)/90)^P.edges.card - 1 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (P.pointwise hβ h z g)
  refine Finset.sum_le_sum fun S hs => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw S hs)

theorem variation_mono {n m : ℕ} (h : n ≤ m) : variation n ≤ variation m :=
  sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+7/90) h) le_rfl

theorem variation_le : variation P.edges.card ≤ 3/2 := by
  apply (variation_mono ((Finset.card_le_card P.valid).trans (by decide : oct.card ≤ 12))).trans
  norm_num [variation]

theorem pointwise_le (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) (g : V → G) :
    (∑ S ∈ P.masks, |P.product β S z g - (if S = ∅ then 1 else 0)|) ≤ 3/2 :=
  (P.pointwise hβ h z g).trans P.variation_le

end R35.Cross.Patch
