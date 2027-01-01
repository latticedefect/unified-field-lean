import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.Defs

/-!
# Twin primes over `𝔽_q[t]` in every degree: the statements of the elementary layer

Lichtman's proof (`Defs.lean`, `dag/plans/2027-01-01_twins_fixed_q_every_degree.md`) in four elementary parts on the two
cohomological inequalities `ClassComparison` (I) and `ShortComplete` (II):

* **`MainTermBound`** (Section 1, pp. 1–2): `a_j(h) = Σ_{C monic, deg j, (C, h) = 1} μ(C)/φ(C)`, and
  `Σ_{1 ≤ j ≤ J} j a_j(h) = −𝔖_q(h) + O_ε(q^{εn − J/2})` for `h ≠ 0`, `deg h < n`, `J ≤ n`: the Euler product
  `A_h(z) = (1 − z) H_h(z)`, Cauchy on `|z| ≤ √q`, `ω(h) = o(n)`. No hypothesis on `q`.
* **`ShortDivisors`** (Prop. 1, p. 2): for `q` odd, `q > (600ep)²`, `δ = ½ log_q(√q/(600ep))`, `g` monic squarefree of degree
  `1 ≤ m ≤ ⌊101n/200⌋` and `a` prime to `g`: `Σ_{F ≡ a (g)} Λ(F) = qⁿ/φ(g) + O(q^{(1−δ)(n−m)})`. From (I) by averaging over the
  classes, with the prime polynomial theorem `sum_polyLambda_monicOf`.
* **`LongDivisors`** (Prop. 2, pp. 4–6): the terms `j > ⌊101n/200⌋` of the expansion (1), `longSum n h`, are
  `O(n⁴ q^{(1−c₁)n})` for some `c₁ > 0`. From (II) and Pellet's formula, averaging over derivatives.
* The assembly (Section 1): `ShortDivisors F → LongDivisors F → TwinCountEveryDegree F`, with `MainTermBound F`.

## Here

`polyTotient`, `aSum`, `longSum`, `deltaQ`, and the three `Prop`s. Nothing assumes them.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- `φ(C) = |(F[X]/C)ˣ|`: the residues of degree `< deg C` prime to `C`. -/
def polyTotient {F : Type} [Field F] [Fintype F] [DecidableEq F] (C : F[X]) : ℕ :=
  haveI := Classical.decPred (fun c : Fin C.natDegree → F => IsCoprime (lowPoly C.natDegree c) C)
  (univ.filter fun c : Fin C.natDegree → F => IsCoprime (lowPoly C.natDegree c) C).card

/-- `a_j(h) = Σ_{C monic, deg j, (C, h) = 1} μ(C)/φ(C)`, the `j`-th coefficient of `A_h(z)`. -/
def aSum (j : ℕ) (h : F[X]) : ℝ :=
  haveI := Classical.decPred (fun c : Fin j → F => IsCoprime (monicOf j c) h)
  ∑ c : Fin j → F, if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) / polyTotient (monicOf j c) else 0

/-- The long divisors of the expansion (1): `Σ_{⌊101n/200⌋ < j ≤ n} j Σ_{C ∈ M_j, (C,h)=1} μ(C) Σ_{B ∈ M_{n−j}, (B,h)=1} Λ(h + CB)`. -/
def longSum (n : ℕ) (h : F[X]) : ℝ :=
  ∑ j ∈ Ioc (101 * n / 200) n, (j : ℝ) *
    ∑ c : Fin j → F,
      (haveI := Classical.propDecidable (IsCoprime (monicOf j c) h)
        if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
      ∑ b : Fin (n - j) → F,
        (haveI := Classical.propDecidable (IsCoprime (monicOf (n - j) b) h)
          if IsCoprime (monicOf (n - j) b) h then (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)

/-- `δ = ½ log_q(√q/(600ep))`, the saving of Prop. 1. -/
def deltaQ : ℝ :=
  (1 / 2) * Real.logb (Fintype.card F) (Real.sqrt (Fintype.card F) / (600 * Real.exp 1 * ringChar F))

/-- **The main term** (Section 1): `Σ_{1 ≤ j ≤ J} j a_j(h) = −𝔖_q(h) + O_ε(q^{εn − J/2})`, uniformly in `h ≠ 0` with `deg h < n`. -/
def MainTermBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n J : ℕ) (h : F[X]), h ≠ 0 → h.natDegree < n → J ≤ n →
    |∑ j ∈ Icc 1 J, (j : ℝ) * aSum F j h + singSeries F h| ≤
      C * (Fintype.card F : ℝ) ^ (ε * n - (J : ℝ) / 2)

/-- **Short divisors** (Lichtman's Prop. 1): for `q` odd, `q > (600ep)²`, `g` monic squarefree of degree `1 ≤ m ≤ ⌊101n/200⌋`,
`a` prime to `g`: `|Σ_{F ≡ a (g)} Λ(F) − qⁿ/φ(g)| ≤ C q^{(1−δ)(n−m)}`, one `C` for all `n`, `g`, `a`. -/
def ShortDivisors : Prop :=
  ringChar F ≠ 2 → (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ) →
    ∃ C : ℝ, ∀ (n : ℕ) (g a : F[X]), g.Monic → Squarefree g → 1 ≤ g.natDegree → g.natDegree ≤ 101 * n / 200 →
      IsCoprime a g →
        |(progSum F n g a : ℝ) - (Fintype.card F : ℝ) ^ n / polyTotient g| ≤
          C * (Fintype.card F : ℝ) ^ ((1 - deltaQ F) * ((n - g.natDegree : ℕ) : ℝ))

/-- **Long divisors** (Lichtman's Prop. 2): for `q` odd, `q > (600ep)²`, there are `c₁ > 0` and `C` with
`|longSum n h| ≤ C n⁴ q^{(1−c₁)n}` for every `h ≠ 0` of degree `< n`. -/
def LongDivisors : Prop :=
  ringChar F ≠ 2 → (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ) →
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C : ℝ, ∀ (n : ℕ) (h : F[X]), h ≠ 0 → h.natDegree < n →
      |longSum F n h| ≤ C * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c₁) * n)

end RH.TwinEveryDegree
