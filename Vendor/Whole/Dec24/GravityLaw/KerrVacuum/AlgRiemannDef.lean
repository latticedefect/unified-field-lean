import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgGamma

/-!
# The Riemann formula on the Christoffel tables

`∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + Γ^m_{jk} Γ^l_{im} - Γ^m_{ik} Γ^l_{jm}` on the Christoffel tables is the function `RmF`.

On the proof path: with `jet_Gm` this gives the Riemann tensor of the Kerr ansatz.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

/-- The partials `∂_m Γ^l_{ij}` of the Christoffel table, at `m l i j`. -/
def dGm (a r c S D v h h1 h2 : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, Gmr a r c S D v h h1 h2, Gmc a r c S D v h h1, 0]

/-- The Riemann tensor's formula on the Christoffel tables, at `i j l k`. -/
def RmF (a r c S D v h h1 h2 : ℝ) (i j l k : Fin 4) : ℝ :=
  dGm a r c S D v h h1 h2 i l j k - dGm a r c S D v h h1 h2 j l i k +
    ∑ m, (Gm a r c S D v h h1 m j k * Gm a r c S D v h h1 l i m - Gm a r c S D v h h1 m i k * Gm a r c S D v h h1 l j m)

end RH.GravityLaw.KerrVacuum
