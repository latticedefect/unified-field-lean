import Mathlib

/-!
# Prime pairs at almost every gap: the fringe picture, definitions

Tom, 2027-01-01: "Almost-every-gap pairs", "I think you're not seeing the heck waves and interference", "fucking think", "Go ahead".

Put a wave at every prime: `S(α) = Σ_{n ≤ x} Λ(n) e(nα)` (`primeWave`). Its intensity `|S|²` is the primes interfering with themselves,
and the `h`-th harmonic of that intensity is the pair count at gap `h`, `Σ_{n ≤ x − h} Λ(n) Λ(n + h)` (`pairCount`). At the rational
angles `a/q` the primes are in step (they fill the residues prime to `q` evenly): the bright fringes (`IsBright`, the arcs of width
`Q/(qx)` about `a/q`, `q ≤ Q = ⌊x^{1/4}⌋`), each `S ≈ μ(q)/φ(q) · T`, `T` the flat wave of all integers (`flatWave`). Their share of
gap `h` is `μ(q)² c_q(h)/φ(q)²` (`fringeTerm`, with Ramanujan's sum `c_q(h)`), and all of them together are the singular series
`𝔖(h)` (`singSeries`), which for even `h` is `2 C₂ ∏_{p ∣ h, p > 2} (p − 1)/(p − 2)` (`twinConst`): the clocks at 2, 3, 5, … multiplied
out. Off the bright fringes the tree's GRH makes the wave faint, and Parseval then leaves the pair count at `𝔖(h)(x − h)` for almost
every `h`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlmostEveryGap

open Complex

/-- `e(t) = e^{2πit}`. -/
def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The prime wave `S(α) = Σ_{n ≤ x} Λ(n) e(nα)`: a slit at every prime power `pᵏ`, of weight `log p`. -/
def primeWave (x : ℕ) (α : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * ee (n * α)

/-- The flat wave `T(β) = Σ_{n ≤ x} e(nβ)`: a slit at every integer. -/
def flatWave (x : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 x, ee (n * β)

/-- The pair count at gap `h`: `Σ_{n ≤ x − h} Λ(n) Λ(n + h)`. -/
def pairCount (x h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (x - h), ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)

/-- The number of clocks read: `Q = ⌊x^{1/4}⌋`. -/
def arcQ (x : ℕ) : ℕ := ⌊(x : ℝ) ^ (1 / 4 : ℝ)⌋₊

/-- `α` is on a bright fringe: within `Q/(q x)` of some `a/q` with `1 ≤ q ≤ Q`. -/
def IsBright (x : ℕ) (α : ℝ) : Prop :=
  ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ q ≤ arcQ x ∧ |α - a / q| ≤ (arcQ x : ℝ) / (q * x)

/-- Ramanujan's sum `c_q(h) = Σ_{d ∣ (q, h)} μ(q/d) d` (`= Σ_{a mod q, (a,q)=1} e(ah/q)`). -/
def ramanujanSum (q h : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q h).divisors, ArithmeticFunction.moebius (q / d) * (d : ℤ)

/-- The share of gap `h` carried by the fringes at denominator `q`: `μ(q)² c_q(h)/φ(q)²`. -/
def fringeTerm (q h : ℕ) : ℝ :=
  (ArithmeticFunction.moebius q : ℝ) ^ 2 * (ramanujanSum q h : ℝ) / (q.totient : ℝ) ^ 2

/-- The singular series `𝔖(h) = Σ_q μ(q)² c_q(h)/φ(q)²`: all the bright fringes' share of gap `h`. -/
def singSeries (h : ℕ) : ℝ := ∑' q : ℕ, fringeTerm q h

/-- The twin constant `C₂ = ∏_{p > 2} (1 − 1/(p − 1)²) = 0.6601…`. -/
def twinConst : ℝ := ∏' p : Nat.Primes, (if (p : ℕ) = 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2)

end RH.AlmostEveryGap
