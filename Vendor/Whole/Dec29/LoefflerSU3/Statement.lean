import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Loeffler's `U(3)` form, and Sato–Tate on `SU(3)`, as named statements

Tom, 2026-12-29: "Wire the SU(3) Wilson law", "Like wilson_of_wave, on a named Sato–Tate statement for this form; conditional".

The form (D. Loeffler, *Explicit calculations of automorphic forms for definite unitary groups*, LMS J. Comput. Math. 2008,
arXiv:0801.3176, §3 and §4.7; joins record §356). The definite unitary group `U3` over `E = ℚ(√−7)` at level `G(Ẑ)` has two
lattice classes: `O_E³`, and the lattice of the Jacobian of Klein's quartic, with stabiliser `±PSL₂(𝔽₇)`. In weight `(3,3)` there is a
Galois-conjugate pair of eigenforms. For a prime `p = 𝔭𝔭̄` split in `E`, the Satake polynomial at `𝔭` is
`X³ − t_{p,1} X² + p t_{p,2} X − p³ t_{p,3}`, and `T_{p,3}` acts by `(𝔭/𝔭̄)^{a − b + 3c} = 1` in weight `(3,3,0)` (Loeffler §2.2). At one of
the primes above 2 it is `X³ − ((−7 + √−259)/8) X² + ((−7 − √−259)/4) X − 8`, irreducible over `E(√−259)` (§4.7).

* `SU3Classes`: normalised Frobenius classes `g_p ∈ SU(3)` at the primes of a set `S`.
* `SU3Classes.classMean`: the prime average of `F(g_p)` weighted by `p^{−σ}`, as in `RH.PrimeLayer.angleMean`.
* `SatoTateSU3` (**named**): for every continuous class function `F`, the averages tend to `∫ F` on Haar
  measure of `SU(3)` as `σ → 1⁺`. For this form it is the Sato–Tate conjecture with group `SU(3)`. Since 2026-12-31 (`RH.GLnSatoTate`, joins record §625): constantterm/gln's accepted theorem has the equidistribution for
  every geometric Galois representation, over all primes of the field. Here one prime above each split `p` is taken, so the statement also asks that this choice does no harm; for `F(g⁻¹) = F(g)`, as for the plaquette, it does none.
* `LoefflerForm` (**named; transcribed from the paper, not proved here**). Its fields:
  - the split primes;
  - the eigenvalues `t_{p,1}`;
  - classes in `SU(3)` with trace `t_{p,1}/p`;
  - Loeffler's value at 2.
  That the normalised Satake parameters are unitary with product one is Ramanujan for the form, together with its trivial central
  character. Loeffler checks the first at 2 (§4.7, the deltoid test) and derives the second in weight `(3,3,0)`. The classes are fixed only
  up to conjugacy, which is why `SatoTateSU3` asks only about class functions.

Triviality. `SatoTateSU3` does not mention Wilson's weight or `LoefflerForm`. `LoefflerForm` does not mention Haar measure.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LoefflerSU3

open MeasureTheory Filter Topology StatementsV3

/-- A family of normalised Frobenius classes in `SU(3)`: at each prime `p ∈ S`, a representative `g p` of the class. -/
structure SU3Classes where
  /-- The primes at which the classes are given. -/
  S : Set ℕ
  /-- A representative of the normalised Frobenius class at `p`. -/
  g : ℕ → SUN 3

namespace SU3Classes

variable (C : SU3Classes)

/-- The primes of `S`. -/
abbrev Pr : Type := {p : Nat.Primes // (p : ℕ) ∈ C.S}

/-- The prime average of `F(g_p)` weighted by `p^{−σ}`. -/
def classMean (F : SUN 3 → ℝ) (σ : ℝ) : ℝ :=
  (∑' p : C.Pr, F (C.g (p.1 : ℕ)) * ((p.1 : ℕ) : ℝ) ^ (-σ)) / ∑' p : C.Pr, ((p.1 : ℕ) : ℝ) ^ (-σ)

end SU3Classes

/-- A class function on `SU(3)`. -/
def IsClassFun (F : SUN 3 → ℝ) : Prop := ∀ g h : SUN 3, F (g * h * g⁻¹) = F h

/-- **Sato–Tate on `SU(3)`** (named): for every continuous class function `F`, the `p^{−σ}`-weighted prime averages of
`F(g_p)` tend to `∫_{SU(3)} F dHaar` as `σ → 1⁺`. -/
def SatoTateSU3 (C : SU3Classes) : Prop :=
  ∀ F : SUN 3 → ℝ, Continuous F → IsClassFun F → Tendsto (C.classMean F) (𝓝[>] 1) (𝓝 (∫ g, F g ∂sunHaar 3))

/-- `√−259`, as `i √259`. -/
def sqrtNeg259 : ℂ := (Real.sqrt 259 : ℂ) * Complex.I

/-- `p` splits in `ℚ(√−7)`: `p ≡ 1, 2, 4 (mod 7)`. -/
def SplitSeven (p : ℕ) : Prop := p.Prime ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)

/-- **Loeffler's weight-`(3,3)` eigenform on `U3` over `ℚ(√−7)`** (named, from arXiv:0801.3176, §2.2, §4.5, §4.7): one of the conjugate pair,
with the prime above each split `p` chosen as there. At each split prime its normalised Frobenius class `g_p` is in `SU(3)` with
trace `t_{p,1}/p`, and at 2 `t_{2,1} = (−7 + √−259)/8`. -/
structure LoefflerForm extends SU3Classes where
  /-- The `T_{p,1}` eigenvalue at the chosen prime above `p`. -/
  t : ℕ → ℂ
  /-- The classes are given at the split primes. -/
  S_eq : S = {p | SplitSeven p}
  /-- The trace of the normalised class is `t_{p,1}/p`. -/
  trace_eq : ∀ p ∈ S, Matrix.trace (g p : Matrix (Fin 3) (Fin 3) ℂ) = t p / p
  /-- Loeffler's value at 2 (§4.7). -/
  at_two : t 2 = (-7 + sqrtNeg259) / 8

end RH.LoefflerSU3
