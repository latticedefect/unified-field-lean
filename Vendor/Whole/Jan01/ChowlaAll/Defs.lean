import Mathlib
import Vendor.Whole.Dec30.TwinPrime.Pellet
import Vendor.P2M.Sol.S_WeilStepanov_weil_stepanov

/-!
# Two-point Chowla over `𝔽_q[t]` in every degree: the objects

Tom, 2027-01-01: "Twin parity input". Over `ℤ` the input is `RH.TwinPrime.TwinParityZ`, two-point Chowla. Over `𝔽_q[t]`
the tree had it in degree 2 (`RH.TwinPrime.chowla_quadratic`); the joins record lists the higher degrees, "Weil's bound for
the curve `disc f · disc(f + h)`, which Carmon–Rudnick carried out for large `q`" (arXiv:1205.1599), as not here. This
folder proves it in every degree `n ≥ 2`, every shift `h ≠ 0` of degree `< n`, every odd `q ≥ 256 n²`.

The route (`PROOF.md`): Pellet's formula (`RH.TwinPrime.pellet`) turns `μ(f) μ(f + h)` into the quadratic character of
`disc f · disc(f + h)`; write `f = f_a + t` with `f_a = xⁿ + Σ aᵢ x^{i+1}` (`fam`); for each `a` the sum over `t` is a
character sum of one polynomial in `t`, bounded by Stepanov's method (`P2MW.S_WeilStepanov_weil_stepanov.solution`) when
that polynomial is not a square; it is not a square when the polynomial `Phi` of the coefficients does not vanish at `a`;
`Phi` is not the zero polynomial, and by Schwartz–Zippel it vanishes at most at `24 n² q^{n−2}` points.

Here: the objects, with the coefficients `a` as variables (`famGen`, `Dgen`, `Phi`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaAll

open Polynomial

variable {F : Type*} [Field F]

/-- The monic polynomial of degree `n` with lower coefficients `c`: `xⁿ + Σ_{i<n} cᵢ xⁱ`. Every monic polynomial of degree
`n` is one of these, once (`monicOf_injective`, `monicOf_range`). -/
def monicOf (n : ℕ) (c : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

/-- `f_a = xⁿ + Σ_{i<n−1} aᵢ x^{i+1}`: the monic polynomials of degree `n` with no constant term. -/
def fam (n : ℕ) (a : Fin (n - 1) → F) : F[X] :=
  X ^ n + ∑ i : Fin (n - 1), C (a i) * X ^ ((i : ℕ) + 1)

/-- `f_a` with the coefficients `aᵢ` as variables. -/
def famGen (n : ℕ) : (MvPolynomial (Fin (n - 1)) F)[X] :=
  X ^ n + ∑ i : Fin (n - 1), C (MvPolynomial.X i) * X ^ ((i : ℕ) + 1)

/-- `D(t) = disc_x (f_a(x) + h(x) + t)`, a polynomial in `t` whose coefficients are polynomials in `a`: the discriminant, over
the ring `R[t]`, of `f_a + h + t` as a polynomial in `x`. -/
def Dgen (n : ℕ) (h : F[X]) : (MvPolynomial (Fin (n - 1)) F)[X] :=
  discr (((famGen n + h.map MvPolynomial.C).map (Polynomial.C : MvPolynomial (Fin (n - 1)) F →+* _)) +
    Polynomial.C (Polynomial.X : (MvPolynomial (Fin (n - 1)) F)[X]))

/-- The bad coefficients: `a` is bad when `Phi` vanishes at `a`. Away from them `D₀(t) = disc(f_a + t)` keeps its degree and
is squarefree, `D_h(t) = disc(f_a + h + t)` keeps its degree, and the two are coprime, so `D₀ D_h` is not a square. -/
def Phi (n : ℕ) (h : F[X]) : MvPolynomial (Fin (n - 1)) F :=
  (Dgen n 0).leadingCoeff * (Dgen n h).leadingCoeff *
    resultant (Dgen n 0) (Dgen n h) * resultant (Dgen n 0) (derivative (Dgen n 0))

end RH.ChowlaAll
