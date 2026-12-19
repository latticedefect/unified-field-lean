import Definitions.Def_U64_Rank16Defs
import Vendor.Whole.Nov07.Gross23
import Vendor.Whole.Dec13.PhaseIndependence.DeltaAngles

/-!
# `τ(p)` as a Lefschetz point count on the `j`-line mod `p`

Deligne's `ρ_Δ` is the cusp part of `H¹` of the `j`-line with coefficients `Sym¹⁰` of the universal elliptic curve's
`H¹`. By Grothendieck–Lefschetz, the trace of `Frob_p` on that `H¹` is minus a sum over the `𝔽_p`-points of the
`j`-line: over the elliptic curves `E/𝔽_p`, each weighted by `1/|Aut E|`, of the `Sym¹⁰` trace of `Frob_E`. The trace
on the Eisenstein line is `1`. This file checks the resulting identity

  `∑_{E/𝔽_p} h₁₀(a_E, p) / |Aut E| = −1 − τ(p)`,

with `h_k(a, p) = ∑ αⁱβ^{k−i}` (`α + β = a`, `αβ = p`) the `Sym^k` trace, at every prime `5 ≤ p ≤ 19`.

The same identity has two more faces, checked at the same primes:
- Deuring's count (`deuring_count`): the models with trace `t` number `(p − 1)/2 · H(4p − t²)`, with `H` the Hurwitz
  class number (`RH.Gross23.hurwitz12 = 12 H`). The curves with trace `t` are counted by the ideal classes of the orders
  of `ℚ(√(t² − 4p))`; `t = 0` is the supersingular locus, the zero set of the Hasse invariant.
- Eichler–Selberg (`eichler_selberg_tau`): `τ(p) = −1 − ½ ∑_{t² < 4p} H(4p − t²) h₁₀(t, p)`, the trace formula for
  `T_p` on the weight-12 cusp forms.

Each curve is counted through its short Weierstrass models `y² = x³ + Ax + B`: an isomorphism class with automorphism
group `Aut E` has `(p − 1)/|Aut E|` of them. So the sum over the `(A, B)` with `4A³ + 27B² ≠ 0` is `(p − 1)(−1 − τ(p))`
(`lefschetz_tau`). `a_E = −∑ₓ (x³ + Ax + B | p)` (Legendre symbol), computed by Euler's criterion.
-/

namespace RH.LefschetzTau

/-- The `Sym^k` trace of a Frobenius with trace `a` and determinant `q`: `h₀ = 1`, `h₁ = a`,
`h_{k+2} = a·h_{k+1} − q·h_k`. -/
def symTrace : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 1
  | 1, a, _ => a
  | k + 2, a, q => a * symTrace (k + 1) a q - q * symTrace k a q

/-- The Legendre symbol `(r | p)` by Euler's criterion, for `p` an odd prime. -/
def legendre (p r : ℕ) : ℤ :=
  if r % p = 0 then 0 else if (r % p) ^ ((p - 1) / 2) % p = 1 then 1 else -1

/-- The Frobenius trace `a_E = p + 1 − #E(𝔽_p)` of `y² = x³ + Ax + B` over `𝔽_p`, as `−∑ₓ (x³ + Ax + B | p)`. -/
def frobTrace (p A B : ℕ) : ℤ :=
  -((List.range p).map fun x => legendre p (x ^ 3 + A * x + B)).sum

/-- The Lefschetz sum: `∑ h_k(a_E, p)` over the nonsingular short Weierstrass models `(A, B)` over `𝔽_p`. -/
def lefschetzSum (k p : ℕ) : ℤ :=
  ((List.range p).map fun A => ((List.range p).map fun B =>
    if (4 * A ^ 3 + 27 * B ^ 2) % p = 0 then 0 else symTrace k (frobTrace p A B) p).sum).sum

/-- **`τ(p)` is the Lefschetz point count of `Sym¹⁰` on the `j`-line**, at every prime `5 ≤ p ≤ 19`:
`∑_{(A, B)} h₁₀(a_E, p) = (p − 1)(−1 − τ(p))`, i.e. `∑_{E/𝔽_p} h₁₀(a_E, p)/|Aut E| = −1 − τ(p)`. On the proof path it
is the trace side of the rank-16 node `DeligneDelta` read étale: `τ(p)` is the trace of Frobenius on `H¹` of the
`j`-line with `Sym¹⁰` coefficients, computed from the points of the curve mod `p`. -/
theorem lefschetz_tau : ∀ p ∈ [5, 7, 11, 13, 17, 19],
    lefschetzSum 10 p = ((p : ℤ) - 1) * (-1 - RH.Rank16Holonomy.tau p) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    RH.PhaseIndependence.tau_five, RH.PhaseIndependence.tau_seven, RH.PhaseIndependence.tau_eleven,
    RH.PhaseIndependence.tau_thirteen, RH.PhaseIndependence.tau_seventeen, RH.PhaseIndependence.tau_nineteen]
  decide +kernel

/-- The Frobenius traces in the Hasse range: the integers `t` with `t² < 4p`. -/
def hasseRange (p : ℕ) : List ℤ :=
  ((List.range (2 * Nat.sqrt (4 * p) + 1)).map fun i => (i : ℤ) - Nat.sqrt (4 * p)).filter fun t => t ^ 2 < 4 * p

/-- Deuring's count: the number of nonsingular short Weierstrass models `y² = x³ + Ax + B` over `𝔽_p` whose Frobenius
trace is `t`. -/
def deuringCount (p : ℕ) (t : ℤ) : ℕ :=
  ((List.range p).map fun A => ((List.range p).filter fun B =>
    (4 * A ^ 3 + 27 * B ^ 2) % p ≠ 0 ∧ frobTrace p A B = t).length).sum

/-- **Deuring's count by trace**, at every prime `5 ≤ p ≤ 19` and every `t` with `t² < 4p`:
`24 · #{(A, B) : a_E = t} = (p − 1) · 12 H(4p − t²)`. On the proof path it is the point count on the `j`-line mod `p`
sorted by Frobenius: the class numbers of the CM orders, with the supersingular locus at `t = 0`. -/
theorem deuring_count : ∀ p ∈ [5, 7, 11, 13, 17, 19], ∀ t ∈ hasseRange p,
    24 * deuringCount p t = (p - 1) * RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat := by
  decide +kernel

/-- **The Eichler–Selberg trace formula for `τ`**, at every prime `5 ≤ p ≤ 19`:
`∑_{t² < 4p} 12 H(4p − t²) h₁₀(t, p) = 24 (−1 − τ(p))`. On the proof path it is the third face of the Lefschetz count:
the trace of `T_p` on the weight-12 cusp forms. -/
theorem eichler_selberg_tau : ∀ p ∈ [5, 7, 11, 13, 17, 19],
    ((hasseRange p).map fun t => (RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat : ℤ) * symTrace 10 t p).sum =
      24 * (-1 - RH.Rank16Holonomy.tau p) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    RH.PhaseIndependence.tau_five, RH.PhaseIndependence.tau_seven, RH.PhaseIndependence.tau_eleven,
    RH.PhaseIndependence.tau_thirteen, RH.PhaseIndependence.tau_seventeen, RH.PhaseIndependence.tau_nineteen]
  decide +kernel

end RH.LefschetzTau
