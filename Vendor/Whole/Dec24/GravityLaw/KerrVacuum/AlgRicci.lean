import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgGamma

/-!
# The Ricci table from the Riemann table, its trace, and its zeros

The contraction of the Riemann table is the Ricci table `RicT`; its trace with the inverse metric is `h2/S`; and it vanishes when
`h = C r`, `h1 = C`, `h2 = 0`.

On the proof path: the vacuum equations of the Kerr ansatz are read off these.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

variable {a r c S D v h : ℝ}

theorem alg_RicT (R : Rel a r c S D v h) (h1 h2 : ℝ) : ∀ k j : Fin 4,
    ∑ l, RmT a r c S D v h h1 h2 l j l k = RicT a r c S D v h h1 h2 k j := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [RmT, kerr_tab] <;> entries <;> kfin R

theorem alg_scalar (R : Rel a r c S D v h) (h1 h2 : ℝ) :
    ∑ k, ∑ j, giT a r c S D v h k j * RicT a r c S D v h h1 h2 k j = h2 / S := by
  simp only [kerr_tab]; entries; kfin R

theorem alg_RicT_cc (R : Rel a r c S D v h) (h1 h2 : ℝ) :
    RicT a r c S D v h h1 h2 2 2 = (r * h1 - h) / (S * v) := by
  simp only [kerr_tab]; entries; kfin R

theorem alg_vacuum {C : ℝ} (R : Rel a r c S D v (C * r)) : ∀ k j : Fin 4, RicT a r c S D v (C * r) C 0 k j = 0 := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [kerr_tab] <;> entries <;> kfin R

end RH.GravityLaw.KerrVacuum
