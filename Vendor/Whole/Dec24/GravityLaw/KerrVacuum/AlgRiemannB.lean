import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgRiemannDef

/-!
# The Riemann table from the Christoffel tables, the planes (0, 2), (1, 2)

`∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + Γ^m_{jk} Γ^l_{im} - Γ^m_{ik} Γ^l_{jm}` on the Christoffel tables is the Riemann table, for these `(i, j)`.

On the proof path: with `jet_Gm` this gives the Riemann tensor of the Kerr ansatz.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

variable {a r c S D v h : ℝ}

theorem alg_R02 (R : Rel a r c S D v h) (h1 h2 : ℝ) : ∀ l k : Fin 4,
    RmF a r c S D v h h1 h2 0 2 l k = R02 a r c S D v h h1 h2 l k := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [RmF, dGm, kerr_tab] <;> entries <;> kfin R

theorem alg_R12 (R : Rel a r c S D v h) (h1 h2 : ℝ) : ∀ l k : Fin 4,
    RmF a r c S D v h h1 h2 1 2 l k = R12 a r c S D v h h1 h2 l k := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [RmF, dGm, kerr_tab] <;> entries <;> kfin R

end RH.GravityLaw.KerrVacuum
