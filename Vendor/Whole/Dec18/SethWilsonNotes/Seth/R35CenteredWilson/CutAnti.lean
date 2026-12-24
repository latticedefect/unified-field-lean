import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutProduct

set_option autoImplicit false

open StatementsV3 YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L n : ℕ} [NeZero L]

theorem exponent_swap (β : ℝ) (p : Pair L) : exponent β p.swap = exponent β p :=
  add_comm _ _

theorem product_swap (β : ℝ) (A : Fin n → Finset (Link L)) (p : Pair L) :
    product β A p.swap = product β A p := by
  have he (i : Fin n) : exchange (A i) p.swap = (exchange (A i) p).swap := rfl
  simp only [product, contrast, field, he, exponent_swap]

end R35.Cut
