import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutProduct

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L n : ℕ} [NeZero L]

theorem contrast_odd (β : ℝ) (A : Finset (Link L)) (p : Pair L) :
    contrast β A (exchange A p) = -contrast β A p := by
  unfold contrast field
  rw [exchange_inv A p, ← neg_sub, neg_div, Real.tanh_neg]

theorem product_odd (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j)))
    (i : Fin n) (p : Pair L) :
    product β A (exchange (A i) p) = -product β A p := by
  have he : (∏ j ∈ Finset.univ.erase i, contrast β (A j) (exchange (A i) p)) =
      ∏ j ∈ Finset.univ.erase i, contrast β (A j) p :=
    Finset.prod_congr rfl fun j hj =>
      contrast_invariant β (hd j i (Finset.mem_erase.mp hj).1) p
  have hi := Finset.mem_univ i
  rw [product, product,
    ← Finset.mul_prod_erase _ (fun j => contrast β (A j) (exchange (A i) p)) hi,
    ← Finset.mul_prod_erase _ (fun j => contrast β (A j) p) hi, contrast_odd, he, neg_mul]

/-- A second application of the same exchange gives the exact retained
quadratic norm, even with signed contrasts. -/
theorem self_overlap (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j)))
    {F : LatticeConfig 2 L → ℝ} (hf : Continuous F) (hF : ∀ i, Supports (A i) F) :
    average β (fun p => product β A p * diff F p * diff F p) = retained β A F := by
  have hc : Continuous (fun p => product β A p * diff F p * diff F p) :=
    ((continuous_product β A).mul (diff_cont hf)).mul (diff_cont hf)
  have he := insert_factors β A hd hc (by
    intro i p
    rw [product_odd β A hd, diff_odd (hF i)]
    ring) Finset.univ
  refine he.trans (congrArg (average β) (funext fun p => ?_))
  change product β A p * diff F p * diff F p * product β A p = _
  ring

end R35.Cut
