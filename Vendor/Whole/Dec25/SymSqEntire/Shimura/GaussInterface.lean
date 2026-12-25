import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisArith

/-!
# The arithmetic of the Eisenstein coefficients: the interface

`SymSqEntire` rests on `EisArithZero ∧ EisArithNonzero` (`EisArith.lean`; `symSqEntire_of_factor`, `Assembly.lean`). This
module cuts that conjunction into seven named `Prop`s to be proved apart, and proves by composition that they give it.
**No piece is proved in this module**: `eisArith_of_gaussPieces` is conditional on all seven. All seven are theorems of the
folder (`gaussTwist`, `gaussSign`, `oddLocal`, `twoPart`, `zeroSeries`, `coprimeSeries`, `gaussJoin`), composed in `Proved.lean`.

## The route

For odd `m` put `g(n, m) = ε_m⁻¹ ∑_{y mod m} (y/m) e(ny/m)` (`oddG`). Splitting `d = m x + 2^a y` modulo `c = 2^a m` and using
quadratic reciprocity once, every sign cancels: `K(n, 2^a m) = K(n, 2^a) g(n, m)`, and `g(n, ·)` is multiplicative on coprime
odd arguments (`GaussTwist`). So `K(n, c)` needs only

* `g(n, p^j)`, `p` odd: `g(1, p) = √p` is Gauss's sign (`GaussSign`), the rest are elementary (`OddLocal`, `OddValues`);
* `K(n, 2^a)` (`TwoPart`): `(1 + i)/2 · φ(2^a)` or `0` at `n = 0`; zero unless `2^a ∣ 8n` at `n ≠ 0`.

`n = 0`: `g(0, m) = φ(m)` for `m` a square, else `0`, so the series is geometric at `2` times `∑_{k odd} φ(k) k^{−4u}`
(`ZeroSeries`). `n ≠ 0`: over `m` prime to `2n` the series is `∑ (n/m) m^{−2u}` over squarefree `m`, a quadratic `L`-value
over `ζ(4u)` without the factors at `2n` (`CoprimeSeries`); the rest is the finite sum of `K(n, k) k^{−1/2−2u}` over
`4 ∣ k ∣ 8n²`, as `c = gcd(c, 8n²) · m` with `m` prime to `2n` whenever `K(n, c) ≠ 0` (`GaussJoin`). The bounds are free:
`‖K(n, k) k^{−1/2}‖ ≤ √k`, `k ≤ 8n²`, and the modulus of the character is `4|n|`.

## Numerical check (to stdout, 2026-12-25)

`GaussTwist`, `OddValues`, `GaussSign`, `TwoPart`: 7836 comparisons with no failure (21 values of `n` of both signs with
`n = 0`; `2 ≤ a ≤ 6`, odd `m ≤ 45`; `p ≤ 13`, `p^j < 3000`; the sign at 13 primes up to `103`; the 2-part for `|n| ≤ 70`,
`a ≤ 11`, and `n = 0`, `a ≤ 12`). `CoprimeSeries` and the full identity with the finite sum over `4 ∣ k ∣ 8n²` at `u = 1.3`,
`n = 3, −1, 12, 9, −7, 10, 1, −3, −45`: differences `≤ 3·10⁻⁶`, from the truncation of the sums.

**Used by name.** `gaussK`, `eisZ`, `epsD` (`Interface.lean`), `EisArithZero`, `EisArithNonzero` (`EisArith.lean`), Mathlib's
`jacobiSym`, `DirichletCharacter.LFunction`. **New**: `oddG`, the seven statements, and their composition.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex Finset

/-- `g(n, m) = ε_m⁻¹ ∑_{y mod m} (y/m) e(ny/m)`, the normalised quadratic Gauss sum of an odd modulus `m`. -/
def oddG (n : ℤ) (m : ℕ) : ℂ :=
  (epsD m)⁻¹ * ∑ y ∈ Finset.range m,
    (jacobiSym y m : ℂ) * cexp (2 * Real.pi * I * (((n : ℝ) * y / m : ℝ) : ℂ))

/-- **Piece 1.** Twisted multiplicativity: `K(n, 2^a m) = K(n, 2^a) g(n, m)` for `a ≥ 2`, `m` odd, and `g(n, ·)` is
multiplicative on coprime odd arguments (Chinese remainder theorem and quadratic reciprocity). -/
def GaussTwist : Prop :=
  (∀ (n : ℤ) (a m : ℕ), 2 ≤ a → Odd m → gaussK n (2 ^ a * m) = gaussK n (2 ^ a) * oddG n m) ∧
  (∀ (n : ℤ) (m k : ℕ), Odd m → Odd k → Nat.Coprime m k → oddG n (m * k) = oddG n m * oddG n k)

/-- **Piece 2.** Gauss's sign: `∑_{y mod p} (y/p) e(y/p) = ε_p √p` for every odd prime `p`. -/
def GaussSign : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → oddG 1 p = ((Real.sqrt p : ℝ) : ℂ)

/-- The values of `g(n, p^j)` at an odd prime `p`, for every integer `n` (`n = 0` and `p ∣ n` included). -/
def OddValues : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ (n : ℤ) (i : ℕ),
    (oddG n (p ^ (2 * i + 1)) =
      if (p : ℤ) ^ (2 * i) ∣ n then
        (jacobiSym (n / (p : ℤ) ^ (2 * i)) p : ℂ) * (p : ℂ) ^ (2 * i) * ((Real.sqrt p : ℝ) : ℂ)
      else 0) ∧
    (oddG n (p ^ (2 * i + 2)) =
      if (p : ℤ) ^ (2 * i + 2) ∣ n then (p : ℂ) ^ (2 * i + 2) - (p : ℂ) ^ (2 * i + 1)
      else if (p : ℤ) ^ (2 * i + 1) ∣ n then -(p : ℂ) ^ (2 * i + 1) else 0)

/-- **Piece 3.** The local sums at odd primes, from Gauss's sign. -/
def OddLocal : Prop := GaussSign → OddValues

/-- **Piece 4.** The 2-part: at `n = 0`, `K(0, 2^a) = (1 + i)/2 · 2^{a−1}` for `a` even and `0` for `a` odd (`a ≥ 2`);
at `n ≠ 0`, `K(n, 2^a) = 0` unless `2^a ∣ 8n`. -/
def TwoPart : Prop :=
  (∀ a : ℕ, 2 ≤ a → gaussK 0 (2 ^ a) = if Even a then (1 + I) / 2 * (2 : ℂ) ^ (a - 1) else 0) ∧
  (∀ n : ℤ, n ≠ 0 → ∀ a : ℕ, 2 ≤ a → gaussK n (2 ^ a) ≠ 0 → (2 : ℤ) ^ a ∣ 8 * n)

/-- **Piece 5.** The `n = 0` coefficient from the local data. -/
def ZeroSeries : Prop := GaussTwist → OddValues → TwoPart → EisArithZero

/-- The part of the series prime to `2n`: for `n ≠ 0` there is a character `χ` of modulus `4|n|` with
`ζ(4u) ∑_{(m, 2n) = 1} g(n, m) m^{−1/2−2u} = ∏_{p ∣ 2n} (1 − p^{−4u})⁻¹ · L(2u, χ)` for `Re u > 1`
(`χ(m) = (n/m)` for `m` odd). -/
def CoprimeValues : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∃ (q : ℕ) (χ : DirichletCharacter ℂ (q + 1)), q + 1 = 4 * n.natAbs ∧
    ∀ u : ℂ, 1 < u.re →
      riemannZeta (4 * u) *
          ∑' m : ℕ, (if Nat.Coprime m (2 * n).natAbs then oddG n m * (m : ℂ) ^ (-(1 / 2 + 2 * u)) else 0) =
        (∏ p ∈ (2 * n).natAbs.primeFactors, (1 - (p : ℂ) ^ (-(4 * u)))⁻¹) *
          DirichletCharacter.LFunction χ (2 * u)

/-- **Piece 6.** The coprime part as a quadratic `L`-value, from the local data. -/
def CoprimeSeries : Prop := GaussTwist → OddValues → CoprimeValues

/-- **Piece 7, the join.** The factorisation `c = gcd(c, 8n²) · m`, the finite Dirichlet polynomial
`h(k) = K(n, k) k^{−1/2}` on `4 ∣ k ∣ 8n²`, and the bounds. -/
def GaussJoin : Prop :=
  GaussTwist → OddValues → TwoPart → EisArithZero → CoprimeValues → EisArithZero ∧ EisArithNonzero

/-- The seven pieces give the two identities on which `SymSqEntire` rests. -/
theorem eisArith_of_gaussPieces (h1 : GaussTwist) (h2 : GaussSign) (h3 : OddLocal) (h4 : TwoPart) (h5 : ZeroSeries)
    (h6 : CoprimeSeries) (h7 : GaussJoin) : EisArithZero ∧ EisArithNonzero :=
  h7 h1 (h3 h2) h4 (h5 h1 (h3 h2) h4) (h6 h1 (h3 h2))

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.eisArith_of_gaussPieces
