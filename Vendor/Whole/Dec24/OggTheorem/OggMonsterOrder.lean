import Vendor.Whole.Dec24.OggTheorem.OggJoins

/-!
# The primes dividing the Monster's order, read on the shtuka, the curves and the rings

`RH.OggShtuka.monsterOrder` is the order of the Monster group as a number,
`808017424794512875886459904961710757005754368000000000`; the group itself is not in this tree, and
`RH.OggShtuka.primeFactors_monsterOrder` computes the prime factors of that number as the 15 primes of `monsterPrimes`.
With Ogg's theorem (`ogg`, `oggCurves`, `oggRings`), a prime `p` divides that number exactly when

* Frobenius fixes every level-one supersingular place of the shtuka (`dvd_monsterOrder_iff_flipTrivial`),
* every supersingular curve in characteristic `p` has `j^p = j` (`dvd_monsterOrder_iff_forall_j_frob`),
* every maximal order of the definite quaternion algebra ramified exactly at `p` contains a square root of `−p`
  (`dvd_monsterOrder_iff_forall_containsSqrtNeg`).

On the proof path: the shtuka's Frobenius at its own prime, read against the Monster's order.
-/

set_option autoImplicit false

namespace RH.OggTheorem

/-- A prime divides the number `monsterOrder` exactly when it is one of the 15 primes of `monsterPrimes`. It is
`RH.OggShtuka.primeFactors_monsterOrder` read at one prime. On the proof path: the list in Ogg's theorem is the set of
prime divisors of the Monster's order. -/
theorem dvd_monsterOrder_iff_mem (p : ℕ) [hp : Fact p.Prime] :
    p ∣ RH.OggShtuka.monsterOrder ↔ p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  rw [← RH.OggShtuka.primeFactors_monsterOrder, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨hp.out, h, by unfold RH.OggShtuka.monsterOrder; norm_num⟩, fun h => h.2.1⟩

/-- **The primes dividing the Monster's order, on the shtuka.** Over every algebraically closed field `K` of
characteristic `p`, the prime `p` divides `monsterOrder` exactly when Frobenius fixes every level-one supersingular
place. It is `ogg` with `dvd_monsterOrder_iff_mem`. On the proof path: the shtuka's Frobenius at its own prime is trivial
exactly at the primes of the Monster's order. -/
theorem dvd_monsterOrder_iff_flipTrivial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    [DecidableEq K] (data : ModularCurve.ModularPolynomialData p) (hKr : ModularCurve.KroneckerCongruence p data) :
    p ∣ RH.OggShtuka.monsterOrder ↔ RH.OggShtuka.FlipTrivial p K 1 data hKr :=
  (dvd_monsterOrder_iff_mem p).trans (ogg p K data hKr).symm

/-- **The primes dividing the Monster's order, on the curves.** Over an algebraically closed field `κ` algebraic over
`𝔽_p`, the prime `p` divides `monsterOrder` exactly when every supersingular curve over `κ` has `j^p = j`. It is
`oggCurves` with `dvd_monsterOrder_iff_mem`. On the proof path: the supersingular `j` all lie in `𝔽_p` exactly at the
primes of the Monster's order. -/
theorem dvd_monsterOrder_iff_forall_j_frob (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ]
    [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] :
    p ∣ RH.OggShtuka.monsterOrder ↔
      ∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) → X.j ^ p = X.j :=
  (dvd_monsterOrder_iff_mem p).trans (oggCurves p κ).symm

open scoped Quaternion in
/-- **The primes dividing the Monster's order, in the rings.** For the definite quaternion algebra ramified exactly at
`p`, the prime `p` divides `monsterOrder` exactly when every maximal order contains a square root of `−p`. It is
`oggRings` with `dvd_monsterOrder_iff_mem`. On the proof path: the endomorphism `√−p` exists in every maximal order
exactly at the primes of the Monster's order. -/
theorem dvd_monsterOrder_iff_forall_containsSqrtNeg (p : ℕ) [Fact p.Prime] (a b : ℚ)
    (hdef : QuaternionAlgebra.IsDefiniteRamifiedExactlyAt a b p) :
    p ∣ RH.OggShtuka.monsterOrder ↔
      ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], QuaternionAlgebra.IsMaximalOrder Λ → RH.OggShtuka.ContainsSqrtNeg Λ p :=
  (dvd_monsterOrder_iff_mem p).trans (oggRings p a b hdef).symm

end RH.OggTheorem
