import Mathlib
import Vendor.Whole.Jan01.ChowlaAll.Defs

/-!
# Twin primes over `𝔽_q[t]` at a fixed `q`, in every degree: the objects and the statements

Tom, 2027-01-01: "degrees above 4, and the twin prime statement over ℤ is what we need to solve", then "Fixed-q every degree".

The route is J. D. Lichtman, "A short proof of the twin prime and Goldbach conjectures over F_q[T]" (`primitiveprime/TwinGoldFqt`
@ `67d6ad6`, `literature/papers/lichtman_2026-12-12_twin_goldbach_fqt.pdf`, read whole 2027-01-01), a short proof of
Sawin–Shusterman (Ann. of Math. 2022). The plan with every step is `dag/plans/2027-01-01_twins_fixed_q_every_degree.md`.

The proof is an elementary layer on two inequalities whose statements are elementary and whose proofs are étale cohomology:
* **`ClassComparison`** (the core of Lichtman's Prop. 1): two residue classes modulo a squarefree `g` of degree `m` carry prime
  powers of degree `n` within `n 2^{D+5n+2} q^{(D+1)/2}` of each other, `D = n − m`;
* **`ShortComplete`** (Lichtman's Lemma 3, after Sawin–Shusterman): a short sum of a product of quadratic characters at finitely
  many primes is its complete average up to `2 Σ_{i ≥ t−1} C(M, i) q^{−i/2}`.

**`TwinCountEveryDegree`** is the target, Lichtman's Theorem 1: for `q` odd, `q > (600ep)²`, there are `c > 0` and `C` with
`|Σ_{F monic, deg n} Λ(F) Λ(F + h) − 𝔖_q(h) qⁿ| ≤ C q^{(1−c)n}` for every `h ≠ 0` of degree `< n`.

## Here

* `polyLambda f`: `deg P` if `f` is a power of one irreducible `P`, else `0` (von Mangoldt over `F[X]`).
* `twinSum n h = Σ_{F monic, deg n} Λ(F) Λ(F + h)`, the monic polynomials of degree `n` written `monicOf n c`
  (`RH.ChowlaAll.monicOf`).
* `progSum n g a = Σ_{F monic, deg n, F ≡ a (g)} Λ(F)`.
* `singFactor h P`, `singSeries h = 𝔖_q(h)`, the product over the monic irreducible `P`.
* `quadChar P x`: the quadratic character of the residue field `F[X]/(P)`; `lowPoly`; `uLocal`, `avgLocal`: Lemma 3's `u_P`, `⟨u_P⟩`.
* The statements `ClassComparison`, `ShortComplete`, `TwinCountEveryDegree` (as `Prop`s, not assumed anywhere in this file).
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- **Von Mangoldt over `F[X]`**: `deg P` when `f = Pᵃ`, `a ≥ 1`, for one irreducible `P`; `0` otherwise (and at `0` and the units). -/
def polyLambda {F : Type} [Field F] [DecidableEq F] (f : F[X]) : ℕ :=
  haveI := Classical.decEq F[X]
  if (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card = 1 then
    ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, P.natDegree
  else 0

/-- `S_n(h) = Σ_{F monic, deg n} Λ(F) Λ(F + h)`. -/
def twinSum (n : ℕ) (h : F[X]) : ℕ :=
  ∑ c : Fin n → F, polyLambda (monicOf n c) * polyLambda (monicOf n c + h)

/-- `Σ_{F monic, deg n, F ≡ a (mod g)} Λ(F)`. -/
def progSum (n : ℕ) (g a : F[X]) : ℕ :=
  ∑ c : Fin n → F, if monicOf n c %ₘ g = a %ₘ g then polyLambda (monicOf n c) else 0

/-- The norm `|P| = q^{deg P}`. -/
def polyNorm {F : Type} [Field F] [Fintype F] (P : F[X]) : ℝ := (Fintype.card F : ℝ) ^ P.natDegree

/-- The factor of `𝔖_q(h)` at a monic irreducible `P`: `(1 − |P|⁻¹)⁻¹` if `P ∣ h`, `1 − (|P| − 1)⁻²` otherwise. -/
def singFactor {F : Type} [Field F] [Fintype F] [DecidableEq F] (h P : F[X]) : ℝ :=
  haveI := Classical.propDecidable (P ∣ h)
  if P ∣ h then (1 - (polyNorm P)⁻¹)⁻¹ else 1 - ((polyNorm P - 1) ^ 2)⁻¹

/-- The monic irreducible polynomials. -/
def MonicIrr : Type := {P : F[X] // P.Monic ∧ Irreducible P}

/-- **The singular series** `𝔖_q(h) = Π_{P | h} (1 − |P|⁻¹)⁻¹ Π_{P ∤ h} (1 − (|P| − 1)⁻²)`. -/
def singSeries (h : F[X]) : ℝ := ∏' P : MonicIrr F, singFactor h P.1

/-- **Lichtman's Theorem 1 (Sawin–Shusterman), the target.** For `q` a power of an odd prime `p` with `q > (600ep)²` there are
`c > 0` and `C` with `|S_n(h) − 𝔖_q(h) qⁿ| ≤ C q^{(1−c)n}` for every `n` and every `h ≠ 0` of degree `< n`. -/
def TwinCountEveryDegree : Prop :=
  ringChar F ≠ 2 → (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ) →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (n : ℕ) (h : F[X]), h ≠ 0 → h.natDegree < n →
      |(twinSum F n h : ℝ) - singSeries F h * (Fintype.card F : ℝ) ^ n| ≤
        C * (Fintype.card F : ℝ) ^ ((1 - c) * n)

/-- **Comparison of two residue classes** (the cohomological core of Lichtman's Prop. 1, p. 3): for `q` odd, `g` monic squarefree of
degree `m ≥ 1`, `n > m`, `D = n − m`, and `a, b` prime to `g`,
`|Σ_{F ≡ a} Λ(F) − Σ_{F ≡ b} Λ(F)| ≤ n 2^{D+5n+2} q^{(D+1)/2}`, the sums over the monic `F` of degree `n`. -/
def ClassComparison : Prop :=
  ringChar F ≠ 2 → ∀ (n : ℕ) (g a b : F[X]), g.Monic → Squarefree g → 1 ≤ g.natDegree → g.natDegree < n →
    IsCoprime a g → IsCoprime b g →
      |(progSum F n g a : ℝ) - progSum F n g b| ≤
        n * 2 ^ (n - g.natDegree + 5 * n + 2) * (Fintype.card F : ℝ) ^ (((n - g.natDegree : ℕ) + 1 : ℝ) / 2)

/-- The quadratic character of the residue field `F[X]/(P)` at the residue of `x` (for `P` irreducible), by Euler's definition:
`0` if `P ∣ x`, `1` if `x` is a square modulo `P`, `−1` otherwise. -/
def quadChar {F : Type} [Field F] (P x : F[X]) : ℝ :=
  haveI := Classical.propDecidable (P ∣ x)
  haveI := Classical.propDecidable (∃ y : F[X], P ∣ y ^ 2 - x)
  if P ∣ x then 0 else if ∃ y : F[X], P ∣ y ^ 2 - x then 1 else -1

/-- The polynomial `Σ_{i<d} cᵢ Xⁱ` of degree `< d`: the residues modulo a polynomial of degree `d`, and the short interval `deg v < t`. -/
def lowPoly {F : Type} [Field F] (d : ℕ) (c : Fin d → F) : F[X] := ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

/-- Lemma 3's local factor `u_P`: `0` on the punctures `C_P`, elsewhere `Π_{a ∈ S_P} η_P(x − a)`, `S_P ⊆ C_P`. -/
def uLocal {F : Type} [Field F] (P : F[X]) (Cp Sp : Finset F[X]) (x : F[X]) : ℝ :=
  haveI := Classical.propDecidable (∃ a ∈ Cp, P ∣ x - a)
  if ∃ a ∈ Cp, P ∣ x - a then 0 else ∏ a ∈ Sp, quadChar P (x - a)

/-- `⟨u_P⟩ = |P|⁻¹ Σ_{x ∈ F[X]/(P)} u_P(x)`. -/
def avgLocal (P : F[X]) (Cp Sp : Finset F[X]) : ℝ :=
  (polyNorm P)⁻¹ * ∑ c : Fin P.natDegree → F, uLocal P Cp Sp (lowPoly P.natDegree c)

/-- **Short against complete sums** (Lichtman's Lemma 3, p. 5, after Sawin–Shusterman): for `q` odd, finitely many monic irreducible
`P`, punctures `C_P` (distinct residues, as polynomials of degree `< deg P`) and `S_P ⊆ C_P`, `M = Σ_P |C_P| deg P`, and `t ≥ 1`:
`|q^{−t} Σ_{deg v < t} Π_P u_P(v mod P) − Π_P ⟨u_P⟩| ≤ 2 Σ_{i ≥ t−1} C(M, i) q^{−i/2}`. -/
def ShortComplete : Prop :=
  ringChar F ≠ 2 → ∀ (Ps : Finset F[X]) (Cp Sp : F[X] → Finset F[X]) (t : ℕ),
    (∀ P ∈ Ps, P.Monic ∧ Irreducible P) → (∀ P ∈ Ps, Sp P ⊆ Cp P) →
    (∀ P ∈ Ps, ∀ a ∈ Cp P, a.natDegree < P.natDegree) → 1 ≤ t →
      |(Fintype.card F : ℝ)⁻¹ ^ t * ∑ c : Fin t → F, ∏ P ∈ Ps, uLocal P (Cp P) (Sp P) (lowPoly t c) -
          ∏ P ∈ Ps, avgLocal F P (Cp P) (Sp P)| ≤
        2 * ∑ i ∈ range (∑ P ∈ Ps, (Cp P).card * P.natDegree + 1),
          if t - 1 ≤ i then ((∑ P ∈ Ps, (Cp P).card * P.natDegree).choose i : ℝ) *
            (Real.sqrt (Fintype.card F))⁻¹ ^ i else 0

end RH.TwinEveryDegree
