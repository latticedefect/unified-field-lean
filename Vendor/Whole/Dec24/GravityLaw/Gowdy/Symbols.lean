import Vendor.Whole.Dec24.GravityLaw.Gowdy.Metric

/-!
# The derivatives of the Christoffel symbols of the Gowdy metric

`hasPD_gam`: at a point where `P`, `Q`, `λ` are C², the symbols `gam` have the `τ`- and `θ`-derivatives `gamT`, `gamX`.

On the proof path: with them the Ricci tensor is a polynomial identity in the jet.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology Matrix
open Filter

/-- The `τ`-derivatives of the symbols. -/
def gamT (j : Jet) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![-((1 / 4) * j.L00), -((1 / 4) * j.L01), 0, 0;
      -((1 / 4) * j.L01), -((1 / 2) * j.L0 * j.S⁻¹ ^ 2) - (1 / 4) * j.L00 * j.S⁻¹ ^ 2 + (1 / 2) * j.S⁻¹ ^ 2, 0, 0;
      0, 0, (1 / 2) * j.P0 ^ 2 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 4) * j.P0 * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.P0 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.P00 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.E * j.S⁻¹ * j.W⁻¹,
        (1 / 2) * j.Q * j.P0 ^ 2 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 4) * j.Q * j.P0 * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q * j.P0 * j.E * j.S⁻¹ * j.W⁻¹ + j.P0 * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 4) * j.Q0 * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.Q * j.P00 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.Q * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 2) * j.Q00 * j.E * j.S⁻¹ * j.W⁻¹;
      0, 0, (1 / 2) * j.Q * j.P0 ^ 2 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 4) * j.Q * j.P0 * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q * j.P0 * j.E * j.S⁻¹ * j.W⁻¹ + j.P0 * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 4) * j.Q0 * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.Q * j.P00 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.Q * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 2) * j.Q00 * j.E * j.S⁻¹ * j.W⁻¹,
        (1 / 2) * j.Q ^ 2 * j.P0 ^ 2 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 4) * j.Q ^ 2 * j.P0 * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.Q ^ 2 * j.P0 * j.E * j.S⁻¹ * j.W⁻¹ +
        (2) * j.Q * j.P0 * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.Q ^ 2 * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.Q * j.Q0 * j.L0 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 2) * j.Q ^ 2 * j.P00 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q ^ 2 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 2) * j.Q * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ +
        j.Q0 ^ 2 * j.E * j.S⁻¹ * j.W⁻¹ + j.Q * j.Q00 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.P0 ^ 2 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.P0 * j.L0 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ +
        (1 / 4) * j.P0 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.L0 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ -
        (1 / 2) * j.P00 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.E⁻¹ * j.S⁻¹ * j.W⁻¹]
  | 1 => !![(1 / 2) * j.L1 * j.S ^ 2 - (1 / 4) * j.L01 * j.S ^ 2, -((1 / 4) * j.L00), 0, 0;
      -((1 / 4) * j.L00), -((1 / 4) * j.L01), 0, 0;
      0, 0, -((1 / 2) * j.P0 * j.P1 * j.E * j.S * j.W⁻¹) - (1 / 4) * j.P1 * j.L0 * j.E * j.S * j.W⁻¹ +
        (3 / 4) * j.P1 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.P01 * j.E * j.S * j.W⁻¹,
        -((1 / 2) * j.Q * j.P0 * j.P1 * j.E * j.S * j.W⁻¹) - (1 / 4) * j.Q * j.P1 * j.L0 * j.E * j.S * j.W⁻¹ +
        (3 / 4) * j.Q * j.P1 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.P1 * j.Q0 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.P0 * j.Q1 * j.E * j.S * j.W⁻¹ - (1 / 4) * j.Q1 * j.L0 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.Q * j.P01 * j.E * j.S * j.W⁻¹ + (3 / 4) * j.Q1 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.Q01 * j.E * j.S * j.W⁻¹;
      0, 0, -((1 / 2) * j.Q * j.P0 * j.P1 * j.E * j.S * j.W⁻¹) - (1 / 4) * j.Q * j.P1 * j.L0 * j.E * j.S * j.W⁻¹ +
        (3 / 4) * j.Q * j.P1 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.P1 * j.Q0 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.P0 * j.Q1 * j.E * j.S * j.W⁻¹ - (1 / 4) * j.Q1 * j.L0 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.Q * j.P01 * j.E * j.S * j.W⁻¹ + (3 / 4) * j.Q1 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.Q01 * j.E * j.S * j.W⁻¹, -((1 / 2) * j.Q ^ 2 * j.P0 * j.P1 * j.E * j.S * j.W⁻¹) -
        (1 / 4) * j.Q ^ 2 * j.P1 * j.L0 * j.E * j.S * j.W⁻¹ + (3 / 4) * j.Q ^ 2 * j.P1 * j.E * j.S * j.W⁻¹ -
        j.Q * j.P1 * j.Q0 * j.E * j.S * j.W⁻¹ - j.Q * j.P0 * j.Q1 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.Q * j.Q1 * j.L0 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.Q ^ 2 * j.P01 * j.E * j.S * j.W⁻¹ +
        (3 / 2) * j.Q * j.Q1 * j.E * j.S * j.W⁻¹ - j.Q0 * j.Q1 * j.E * j.S * j.W⁻¹ -
        j.Q * j.Q01 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.P0 * j.P1 * j.E⁻¹ * j.S * j.W⁻¹ +
        (1 / 4) * j.P1 * j.L0 * j.E⁻¹ * j.S * j.W⁻¹ - (3 / 4) * j.P1 * j.E⁻¹ * j.S * j.W⁻¹ +
        (1 / 2) * j.P01 * j.E⁻¹ * j.S * j.W⁻¹]
  | 2 => !![0, 0, -(j.Q * j.P0 * j.Q0 * j.E ^ 2) - (1 / 2) * j.Q0 ^ 2 * j.E ^ 2 - (1 / 2) * j.Q * j.Q00 * j.E ^ 2 +
        (1 / 2) * j.P00, -(j.Q ^ 2 * j.P0 * j.Q0 * j.E ^ 2) - j.Q * j.Q0 ^ 2 * j.E ^ 2 -
        (1 / 2) * j.Q ^ 2 * j.Q00 * j.E ^ 2 + j.P0 * j.Q0 + j.Q * j.P00 + (1 / 2) * j.Q00;
      0, 0, -(j.Q * j.P0 * j.Q1 * j.E ^ 2) - (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.Q * j.Q01 * j.E ^ 2 +
        (1 / 2) * j.P01, -(j.Q ^ 2 * j.P0 * j.Q1 * j.E ^ 2) - j.Q * j.Q0 * j.Q1 * j.E ^ 2 -
        (1 / 2) * j.Q ^ 2 * j.Q01 * j.E ^ 2 + j.P1 * j.Q0 + j.Q * j.P01 + (1 / 2) * j.Q01;
      -(j.Q * j.P0 * j.Q0 * j.E ^ 2) - (1 / 2) * j.Q0 ^ 2 * j.E ^ 2 - (1 / 2) * j.Q * j.Q00 * j.E ^ 2 +
        (1 / 2) * j.P00, -(j.Q * j.P0 * j.Q1 * j.E ^ 2) - (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 -
        (1 / 2) * j.Q * j.Q01 * j.E ^ 2 + (1 / 2) * j.P01, 0, 0;
      -(j.Q ^ 2 * j.P0 * j.Q0 * j.E ^ 2) - j.Q * j.Q0 ^ 2 * j.E ^ 2 - (1 / 2) * j.Q ^ 2 * j.Q00 * j.E ^ 2 +
        j.P0 * j.Q0 + j.Q * j.P00 + (1 / 2) * j.Q00, -(j.Q ^ 2 * j.P0 * j.Q1 * j.E ^ 2) -
        j.Q * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.Q ^ 2 * j.Q01 * j.E ^ 2 + j.P1 * j.Q0 + j.Q * j.P01 +
        (1 / 2) * j.Q01, 0, 0]
  | 3 => !![0, 0, j.P0 * j.Q0 * j.E ^ 2 + (1 / 2) * j.Q00 * j.E ^ 2, j.Q * j.P0 * j.Q0 * j.E ^ 2 +
        (1 / 2) * j.Q0 ^ 2 * j.E ^ 2 + (1 / 2) * j.Q * j.Q00 * j.E ^ 2 - (1 / 2) * j.P00;
      0, 0, j.P0 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q01 * j.E ^ 2, j.Q * j.P0 * j.Q1 * j.E ^ 2 +
        (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q * j.Q01 * j.E ^ 2 - (1 / 2) * j.P01;
      j.P0 * j.Q0 * j.E ^ 2 + (1 / 2) * j.Q00 * j.E ^ 2, j.P0 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q01 * j.E ^ 2, 0, 0;
      j.Q * j.P0 * j.Q0 * j.E ^ 2 + (1 / 2) * j.Q0 ^ 2 * j.E ^ 2 + (1 / 2) * j.Q * j.Q00 * j.E ^ 2 -
        (1 / 2) * j.P00, j.Q * j.P0 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 +
        (1 / 2) * j.Q * j.Q01 * j.E ^ 2 - (1 / 2) * j.P01, 0, 0]

/-- The `θ`-derivatives of the symbols. -/
def gamX (j : Jet) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![-((1 / 4) * j.L01), -((1 / 4) * j.L11), 0, 0;
      -((1 / 4) * j.L11), -((1 / 4) * j.L01 * j.S⁻¹ ^ 2), 0, 0;
      0, 0, (1 / 2) * j.P0 * j.P1 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 4) * j.P0 * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 2) * j.P1 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.P01 * j.E * j.S⁻¹ * j.W⁻¹, (1 / 2) * j.Q * j.P0 * j.P1 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 4) * j.Q * j.P0 * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 2) * j.Q * j.P1 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.P1 * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 2) * j.P0 * j.Q1 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 4) * j.Q0 * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.Q * j.P01 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 2) * j.Q1 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.Q01 * j.E * j.S⁻¹ * j.W⁻¹;
      0, 0, (1 / 2) * j.Q * j.P0 * j.P1 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 4) * j.Q * j.P0 * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 2) * j.Q * j.P1 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 2) * j.P1 * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.P0 * j.Q1 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.Q * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 4) * j.Q0 * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 2) * j.Q * j.P01 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 2) * j.Q1 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 2) * j.Q01 * j.E * j.S⁻¹ * j.W⁻¹,
        (1 / 2) * j.Q ^ 2 * j.P0 * j.P1 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 4) * j.Q ^ 2 * j.P0 * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 2) * j.Q ^ 2 * j.P1 * j.E * j.S⁻¹ * j.W⁻¹ +
        j.Q * j.P1 * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ + j.Q * j.P0 * j.Q1 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 4) * j.Q ^ 2 * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ + (1 / 2) * j.Q * j.Q0 * j.L1 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.Q ^ 2 * j.P01 * j.E * j.S⁻¹ * j.W⁻¹ - j.Q * j.Q1 * j.E * j.S⁻¹ * j.W⁻¹ +
        j.Q0 * j.Q1 * j.E * j.S⁻¹ * j.W⁻¹ + j.Q * j.Q01 * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.P0 * j.P1 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.P0 * j.L1 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.P1 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ - (1 / 4) * j.L1 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ -
        (1 / 2) * j.P01 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹]
  | 1 => !![-((1 / 4) * j.L11 * j.S ^ 2), -((1 / 4) * j.L01), 0, 0;
      -((1 / 4) * j.L01), -((1 / 4) * j.L11), 0, 0;
      0, 0, -((1 / 2) * j.P1 ^ 2 * j.E * j.S * j.W⁻¹) - (1 / 4) * j.P1 * j.L1 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.P11 * j.E * j.S * j.W⁻¹, -((1 / 2) * j.Q * j.P1 ^ 2 * j.E * j.S * j.W⁻¹) -
        (1 / 4) * j.Q * j.P1 * j.L1 * j.E * j.S * j.W⁻¹ - j.P1 * j.Q1 * j.E * j.S * j.W⁻¹ -
        (1 / 4) * j.Q1 * j.L1 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.Q * j.P11 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.Q11 * j.E * j.S * j.W⁻¹;
      0, 0, -((1 / 2) * j.Q * j.P1 ^ 2 * j.E * j.S * j.W⁻¹) - (1 / 4) * j.Q * j.P1 * j.L1 * j.E * j.S * j.W⁻¹ -
        j.P1 * j.Q1 * j.E * j.S * j.W⁻¹ - (1 / 4) * j.Q1 * j.L1 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.Q * j.P11 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.Q11 * j.E * j.S * j.W⁻¹,
        -((1 / 2) * j.Q ^ 2 * j.P1 ^ 2 * j.E * j.S * j.W⁻¹) - (1 / 4) * j.Q ^ 2 * j.P1 * j.L1 * j.E * j.S * j.W⁻¹ -
        (2) * j.Q * j.P1 * j.Q1 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.Q * j.Q1 * j.L1 * j.E * j.S * j.W⁻¹ -
        (1 / 2) * j.Q ^ 2 * j.P11 * j.E * j.S * j.W⁻¹ - j.Q1 ^ 2 * j.E * j.S * j.W⁻¹ -
        j.Q * j.Q11 * j.E * j.S * j.W⁻¹ - (1 / 2) * j.P1 ^ 2 * j.E⁻¹ * j.S * j.W⁻¹ +
        (1 / 4) * j.P1 * j.L1 * j.E⁻¹ * j.S * j.W⁻¹ + (1 / 2) * j.P11 * j.E⁻¹ * j.S * j.W⁻¹]
  | 2 => !![0, 0, -(j.Q * j.P1 * j.Q0 * j.E ^ 2) - (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 -
        (1 / 2) * j.Q * j.Q01 * j.E ^ 2 + (1 / 2) * j.P01, -(j.Q ^ 2 * j.P1 * j.Q0 * j.E ^ 2) -
        j.Q * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.Q ^ 2 * j.Q01 * j.E ^ 2 + j.P0 * j.Q1 + j.Q * j.P01 +
        (1 / 2) * j.Q01;
      0, 0, -(j.Q * j.P1 * j.Q1 * j.E ^ 2) - (1 / 2) * j.Q1 ^ 2 * j.E ^ 2 - (1 / 2) * j.Q * j.Q11 * j.E ^ 2 +
        (1 / 2) * j.P11, -(j.Q ^ 2 * j.P1 * j.Q1 * j.E ^ 2) - j.Q * j.Q1 ^ 2 * j.E ^ 2 -
        (1 / 2) * j.Q ^ 2 * j.Q11 * j.E ^ 2 + j.P1 * j.Q1 + j.Q * j.P11 + (1 / 2) * j.Q11;
      -(j.Q * j.P1 * j.Q0 * j.E ^ 2) - (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.Q * j.Q01 * j.E ^ 2 +
        (1 / 2) * j.P01, -(j.Q * j.P1 * j.Q1 * j.E ^ 2) - (1 / 2) * j.Q1 ^ 2 * j.E ^ 2 -
        (1 / 2) * j.Q * j.Q11 * j.E ^ 2 + (1 / 2) * j.P11, 0, 0;
      -(j.Q ^ 2 * j.P1 * j.Q0 * j.E ^ 2) - j.Q * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.Q ^ 2 * j.Q01 * j.E ^ 2 +
        j.P0 * j.Q1 + j.Q * j.P01 + (1 / 2) * j.Q01, -(j.Q ^ 2 * j.P1 * j.Q1 * j.E ^ 2) -
        j.Q * j.Q1 ^ 2 * j.E ^ 2 - (1 / 2) * j.Q ^ 2 * j.Q11 * j.E ^ 2 + j.P1 * j.Q1 + j.Q * j.P11 +
        (1 / 2) * j.Q11, 0, 0]
  | 3 => !![0, 0, j.P1 * j.Q0 * j.E ^ 2 + (1 / 2) * j.Q01 * j.E ^ 2, j.Q * j.P1 * j.Q0 * j.E ^ 2 +
        (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q * j.Q01 * j.E ^ 2 - (1 / 2) * j.P01;
      0, 0, j.P1 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q11 * j.E ^ 2, j.Q * j.P1 * j.Q1 * j.E ^ 2 +
        (1 / 2) * j.Q1 ^ 2 * j.E ^ 2 + (1 / 2) * j.Q * j.Q11 * j.E ^ 2 - (1 / 2) * j.P11;
      j.P1 * j.Q0 * j.E ^ 2 + (1 / 2) * j.Q01 * j.E ^ 2, j.P1 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q11 * j.E ^ 2, 0, 0;
      j.Q * j.P1 * j.Q0 * j.E ^ 2 + (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q * j.Q01 * j.E ^ 2 -
        (1 / 2) * j.P01, j.Q * j.P1 * j.Q1 * j.E ^ 2 + (1 / 2) * j.Q1 ^ 2 * j.E ^ 2 +
        (1 / 2) * j.Q * j.Q11 * j.E ^ 2 - (1 / 2) * j.P11, 0, 0]


theorem continuous_base : Continuous base :=
  continuous_pi fun i => by fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1]

theorem hasPD_gam {P Q lam : Coord 2 → ℝ} {p : Coord 4} (hP : ContDiffAt ℝ 2 P (base p))
    (hQ : ContDiffAt ℝ 2 Q (base p)) (hL : ContDiffAt ℝ 2 lam (base p)) (k i j : Fin 4) :
    HasPD (fun q => gam (jt P Q lam q) k i j) (gamT (jt P Q lam p) k i j) (gamX (jt P Q lam p) k i j) p := by
  have two : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h1 := hasPD_E (Q := Q) (lam := lam) (hP.differentiableAt two)
  have h2 := hasPD_Ei (Q := Q) (lam := lam) (hP.differentiableAt two)
  have h3 := hasPD_S (P := P) (Q := Q) (lam := lam) (p := p)
  have h4 := hasPD_Si (P := P) (Q := Q) (lam := lam) (p := p)
  have h5 := hasPD_Wi (P := P) (Q := Q) (hL.differentiableAt two)
  have h6 := hasPD_Q (P := P) (lam := lam) (hQ.differentiableAt two)
  have k1 : HasPD (fun q => (jt P Q lam q).P0) (jt P Q lam p).P00 (jt P Q lam p).P01 p :=
    (hasPD_base (differentiableAt_coordPartial hP 0)).congr rfl (coordPartial_comm hP 1 0)
  have k2 : HasPD (fun q => (jt P Q lam q).P1) (jt P Q lam p).P01 (jt P Q lam p).P11 p :=
    hasPD_base (differentiableAt_coordPartial hP 1)
  have k3 : HasPD (fun q => (jt P Q lam q).Q0) (jt P Q lam p).Q00 (jt P Q lam p).Q01 p :=
    (hasPD_base (differentiableAt_coordPartial hQ 0)).congr rfl (coordPartial_comm hQ 1 0)
  have k4 : HasPD (fun q => (jt P Q lam q).Q1) (jt P Q lam p).Q01 (jt P Q lam p).Q11 p :=
    hasPD_base (differentiableAt_coordPartial hQ 1)
  have k5 : HasPD (fun q => (jt P Q lam q).L0) (jt P Q lam p).L00 (jt P Q lam p).L01 p :=
    (hasPD_base (differentiableAt_coordPartial hL 0)).congr rfl (coordPartial_comm hL 1 0)
  have k6 : HasPD (fun q => (jt P Q lam q).L1) (jt P Q lam p).L01 (jt P Q lam p).L11 p :=
    hasPD_base (differentiableAt_coordPartial hL 1)
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [gam, gamT, gamX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact HasPD.const 0
    | (apply HasPD.congr
       · hpd
       all_goals ring)

end RH.GravityLaw.Gowdy
