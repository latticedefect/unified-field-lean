import Vendor.Whole.Jan02.NightLight.PrimeWalkCount

/-!
# Fermions on a network: the sum over full and empty places is the product over the prime walks

Tom's §10.1.1b: the determinant of the network is the fermion's sum over histories.

**What the tree had**, used by name. Mathlib: the coefficients of `det(1 + XM)` are the sums of the principal minors (`Matrix.coeff_det_one_add_X_smul_eq_sum_minors`). `RH.SyntheticRR.ArtinLegs.det_one_sub_smul_levels`: `det(1 − zM) = ∑_k (−z)^k tr ∧^k M`, by the number of fermions.
`RH.ShtukaMassLaw` has the minors with one place left out, whose sum is the mass law. The product over the prime walks: `RH.NightLight.PrimeWalkCount.prime_product`.

* **`full_places`**: `∑_S (−z)^{#S} det B[S, S] = det(1 − zB)`, over all sets `S` of places, for every matrix over every commutative ring. A place is full, in `S`, or empty: no place holds two fermions. In the time of one step those of `S` go to places of `S`, each way with the sign of its permutation (`exchange`).
* **`full_is_primes`**: for a network with whole numbers of ways, and `|z| ‖B‖ < 1`, that sum is `∏_d (1 − z^d)^{π_d}`, with `π_d` the number of prime walks of length `d`. **`network_fermions`**: at 167 for every `|z| < ⅓`.

**What it teaches.** The left side has `2^H` terms and no walks; the right side has walks of every length and no sets. The usual account, not the proof here, is that a walk that meets itself is cancelled by the two walks it splits into. Each prime walk is itself like one fermion, there or not: a factor `1 − z^d`.

**Triviality check.** `full_places` is the expansion of a determinant in its rows; `full_is_primes` is that with `prime_product`.

**What it is not.** Free fermions: no two of them act on one another except by exclusion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.FullPlaces

open Finset Matrix Polynomial RH.NightLight.PrimeWalks RH.NightLight.PrimeWalkCount
open RH.Thesis.Framework.Brandt (B167)

/-- The amplitude of a set of full places. -/
def amplitude {n R : Type*} [CommRing R] [DecidableEq n] (B : Matrix n n R) (S : Finset n) : R :=
  (B.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det

/-- **Each way the full places can change among themselves, with its sign.** -/
theorem exchange {n R : Type*} [CommRing R] [DecidableEq n] (B : Matrix n n R) (S : Finset n) :
    amplitude B S = ∑ σ : Equiv.Perm S, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : S, B (σ i) i := by
  rw [amplitude, Matrix.det_apply']; rfl

/-- **The sum over full and empty places is the determinant.** -/
theorem full_places {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n] (B : Matrix n n R) (z : R) :
    ∑ S : Finset n, (-z) ^ #S * amplitude B S = (1 - z • B).det := by
  have h1 : (1 - z • B).det = (det (1 + (X : R[X]) • B.map C)).eval (-z) := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, sub_eq_add_neg] <;> ring
  have h2 : (det (1 + (X : R[X]) • B.map C)).natDegree < Fintype.card n + 1 := by
    have := Polynomial.natDegree_det_X_add_C_le B 1
    rw [Matrix.map_one C C_0 C_1, add_comm] at this
    omega
  rw [h1, Polynomial.eval_eq_sum_range' h2, ← powerset_univ, sum_powerset, card_univ]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_powersetCard.1 hS).2, amplitude, mul_comm]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **The sum over full and empty places is the product over the prime walks.** -/
theorem full_is_primes {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ} (hB : ∀ i j, 0 ≤ B i j) {z : ℂ} (hz : ‖z‖ * ‖cx B‖ < 1) :
    HasProd (fun d : ℕ+ => (1 - z ^ (d : ℕ)) ^ (primes (ways B) d).ncard) (∑ S : Finset (Fin k), (-z) ^ #S * amplitude (cx B) S) := by
  rw [full_places]; exact prime_product hB hz

/-- **Fermions on the network at 167.** -/
theorem network_fermions {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    HasProd (fun d : ℕ+ => (1 - z ^ (d : ℕ)) ^ (primes (ways B167) d).ncard) (∑ S : Finset (Fin 15), (-z) ^ #S * amplitude (cx B167) S) := by
  rw [full_places]; exact network_primes hz

end RH.NightLight.FullPlaces

#print axioms RH.NightLight.FullPlaces.exchange
#print axioms RH.NightLight.FullPlaces.full_places
#print axioms RH.NightLight.FullPlaces.full_is_primes
#print axioms RH.NightLight.FullPlaces.network_fermions
