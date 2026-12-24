import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor

set_option autoImplicit false

open StatementsV3 R35.Triangle

noncomputable section

namespace R35.Cross

local notation "G" => SUN 2

def fiveTwists (W I O : G) (e : E) : G :=
  if e = (v1,v3) then W else if e = (v0,v3) then I else if e = (v1,v2) then O⁻¹ else 1

theorem five_edges : neutralFive.ordinary =
    {(v1,v4),(v3,v4),(v1,v3),(v0,v4),(v0,v3),(v2,v4),(v1,v2)} := by decide

theorem five_io : neutralFive.io = {(v0,v2)} := by decide

theorem five_masks : neutralFive.masks = {∅, {(v0,v2)}} := by
  rw [Pattern.masks, five_io]
  decide

theorem five_labels : ∀ e : E, neutralFive.labels e = 0 := by decide

private theorem five_edge (β α : ℝ) (z : E → G) (g : V → G) (e : E) :
    1 + edge β α neutralFive z g e = D β (g (left e) * z e * (g (right e))⁻¹) := by
  rw [edge, five_labels, zpow_zero, one_mul]
  ring

private theorem D_inverse (β : ℝ) (x : G) : D β x⁻¹ = D β x := by
  rw [D, D, YMCentre.Toy2D.plaqWeight_inv]

def seven (β : ℝ) (W I O x y u v : G) : ℝ :=
  D β x * D β y * D β (x * W * y⁻¹) *
    (D β u * D β (u * I * y⁻¹)) * (D β v * D β (v * O * x⁻¹))

theorem five_product (β α : ℝ) (W I O x y u v w : G) :
    product β α neutralFive ∅ (fiveTwists W I O) (neutralFive.vertices x y u v w) =
      D β x * D β y * D β (x * W * y⁻¹) *
        (D β u * D β (u * I * y⁻¹)) * (D β v * D β (v * O * x⁻¹)) := by
  rw [product, Finset.prod_empty, mul_one, five_edges]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, five_edge]
  change D β (x * 1 * (1 : G)⁻¹) * (D β (y * 1 * (1 : G)⁻¹) *
    (D β (x * W * y⁻¹) * (D β (u * 1 * (1 : G)⁻¹) *
      (D β (u * I * y⁻¹) * (D β (v * 1 * (1 : G)⁻¹) * D β (x * O⁻¹ * v⁻¹)))))) = _
  have h : D β (x * O⁻¹ * v⁻¹) = D β (v * O * x⁻¹) := by
    rw [← D_inverse β (x * O⁻¹ * v⁻¹)]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [h]
  simp only [inv_one, mul_one, mul_assoc]

theorem five_selected_product (β α : ℝ) (W I O x y u v w : G) :
    product β α neutralFive {(v0,v2)} (fiveTwists W I O) (neutralFive.vertices x y u v w) =
      seven β W I O x y u v * (D β (u * v⁻¹) - 1) := by
  have h := five_product β α W I O x y u v w
  rw [product, Finset.prod_empty, mul_one] at h
  rw [product, Finset.prod_singleton, h, edge, five_labels, zpow_zero, one_mul]
  change seven β W I O x y u v * (D β (u * 1 * v⁻¹) - 1) = _
  rw [mul_one]

end R35.Cross
