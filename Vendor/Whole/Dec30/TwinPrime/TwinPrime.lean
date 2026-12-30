import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# The twin prime conjecture, stated in the tree

The statement is Prove2me's, word for word (`references/contribute.md`, where it is the worked example):
`theorem twin_prime (n : Nat) : ∃ p, p > n ∧ Nat.Prime p ∧ Nat.Prime (p + 2)`.

* `TwinPrimeStatement`: that statement as a `Prop`. Nothing in the tree assumes it.
* `twinPrimeStatement_iff_infinite`: it says exactly that `twinPrimes = {p | p.Prime ∧ (p + 2).Prime}` is infinite.
* `six_dvd_succ_of_twin`: every twin pair past `(3, 5)` is `(6k − 1, 6k + 1)`. So `(5, 7)` around `6` and `(11, 13)` around
  `12`, the kissing numbers `K₂`, `K₃` of `docs/DERIVATION_CHAIN_CLEAN.md`, are forced by the residues mod 6.
* `twin_3_5`, `twin_5_7`, `twin_11_13`, `twin_137_139`: pairs, checked by the kernel.

## What a proof needs, against the tree (all of disk searched 2026-12-30)

The target is `∑_{n ≤ x} Λ(n) Λ(n + 2) ≫ x`; Hardy–Littlewood predict `~ 2 C₂ x`, `C₂ = 0.6601618…`. With
`S(α) = ∑_{n ≤ x} Λ(n) e(nα)` the sum is `∫₀¹ |S(α)|² e(2α) dα`: the binary Goldbach integral with the shift `2` in place of
the even number.

* Primes in progressions. The tree's GRH (`New.grh`, grh-compact) puts primes in progressions to moduli up to `x^{1/2}`
  (level `½`), which Bombieri–Vinogradov gives on average without it. Maynard–Tao turn level `½` into gaps at most 600
  (Polymath8b: 246), level `1` (Elliott–Halberstam) into 12, its generalised form into 6. No level gives 2.
* Sieves. Mathlib's `SelbergSieve` and PNT+'s `BrunTitchmarsh` (`intake/raw/thesis_rh/lean_rh_final`) give the upper
  bound `π₂(x) ≪ x / log² x` and Brun's theorem, never a lower bound.
* Parity (Selberg). Sieve data cannot tell the `n` with an even number of prime factors from those with an odd number, and
  every prime is in the second set; Chen's `p + 2 = P₂` is as far as it goes. In the integral it is the minor arcs.
  `intake/raw/plans_2026-11-22/hecke_touch/scratch/even_barrier.py` measured them for the binary problem: the Parseval bound
  grows like `log N` against a main term of size `N`, while the true minor part is about 300 times smaller. The cancellation
  is in the numbers; no theorem about zeros of `L`-functions gives it at a single shift.
* Over `𝔽_q[t]` it is a theorem (Sawin–Shusterman, Ann. of Math. 2022, `q` odd and large against its characteristic).
  There `μ(f) = (−1)^{deg f} χ(disc f)`: the Möbius function is a quadratic character of the discriminant, and the twin
  count is a character sum whose error terms are traces of Frobenius, bounded by Deligne (`weil_conjectures`,
  `Ports/AxiomWeil`). **Proved here, in `Pellet.lean`**: `pellet` (Pellet's formula for every monic `f`, `q` odd),
  `quadraticChar_discr_of_irreducible` (`χ(disc f) = (−1)^{deg f − 1}` from Frobenius as an `n`-cycle on the roots),
  `discr_mul_of_monic`, `twinFq_characters`, and `twin_quadratic_iff` (a quadratic twin pair is exactly `d`, `d − 4`
  both non-squares); in `QuadraticCount.lean`, **`card_twin_quadratic_chi4`**: the degree-2 twin count is
  `N₂(q, 2) = q (q − 2 + χ₋₄(q)) / 4` for every odd `q`; in `CubicReduction.lean`, `CubicTorus.lean` and
  `CubicCharacter.lean`, the degree-3 twin count: **`nine_card_twin_cubic_two`**, `9 N₂(q, 3) = q (q² − q − 2)` for
  `q ≡ 2 mod 3`, and **`nine_card_twin_cubic_one`**, `9 N₂(q, 3) = q (q² − q − 2 + J(χ, χ)² + J(χ⁻¹, χ⁻¹)²)` for
  `q ≡ 1 mod 3`, `χ` a cubic character and `J` its Jacobi sum. The tree's exact counts
  (`hecke_touch/scratch/twin_ff_exact.py`) agree: the degree-2 error is `χ₋₄`, the degree-3 error
  `J² + J̄² = a_q² − 2q` for the CM curve `y² = x³ + 16`.
* Over `ℤ`, `μ(n)` is a character of nothing, and that is the missing input: a parity-sensitive estimate, such as
  `∑_{n ≤ x} λ(n) λ(n + 2) = o(x)` (two-point Chowla), or bilinear sums for `Λ` along `n, n + 2`.
-/

set_option autoImplicit false

namespace RH.TwinPrime

/-- **The twin prime conjecture**, Prove2me's statement word for word. -/
def TwinPrimeStatement : Prop :=
  ∀ n : Nat, ∃ p, p > n ∧ Nat.Prime p ∧ Nat.Prime (p + 2)

/-- The primes `p` with `p + 2` prime. -/
def twinPrimes : Set ℕ := {p | p.Prime ∧ (p + 2).Prime}

theorem mem_twinPrimes {p : ℕ} : p ∈ twinPrimes ↔ p.Prime ∧ (p + 2).Prime := Iff.rfl

/-- **The statement says the twin primes are infinite in number.** -/
theorem twinPrimeStatement_iff_infinite : TwinPrimeStatement ↔ twinPrimes.Infinite := by
  constructor
  · intro h
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨p, hp, h1, h2⟩ := h a
    exact ⟨p, mem_twinPrimes.2 ⟨h1, h2⟩, hp⟩
  · intro h n
    obtain ⟨p, hmem, hp⟩ := h.exists_gt n
    exact ⟨p, hp, (mem_twinPrimes.1 hmem).1, (mem_twinPrimes.1 hmem).2⟩

/-- **Every twin pair past `(3, 5)` sits around a multiple of 6.** -/
theorem six_dvd_succ_of_twin {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) : 6 ∣ p + 1 := by
  have h2 : ¬ 2 ∣ p := fun h => by have := hp.eq_one_or_self_of_dvd 2 h; omega
  have h3 : ¬ 3 ∣ p := fun h => by have := hp.eq_one_or_self_of_dvd 3 h; omega
  have h3' : ¬ 3 ∣ p + 2 := fun h => by have := hq.eq_one_or_self_of_dvd 3 h; omega
  have h6 : p % 6 = 5 := by
    have : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 6 <;> omega
  omega

theorem twin_3_5 : 3 ∈ twinPrimes := mem_twinPrimes.2 ⟨by norm_num, by norm_num⟩

theorem twin_5_7 : 5 ∈ twinPrimes := mem_twinPrimes.2 ⟨by norm_num, by norm_num⟩

theorem twin_11_13 : 11 ∈ twinPrimes := mem_twinPrimes.2 ⟨by norm_num, by norm_num⟩

theorem twin_137_139 : 137 ∈ twinPrimes := mem_twinPrimes.2 ⟨by norm_num, by norm_num⟩

end RH.TwinPrime
