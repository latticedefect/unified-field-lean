import Vendor.Whole.Dec30.FreyChain.TwinFrey
import Vendor.Whole.Dec30.TwinPrime.FrickeCharacter

/-!
# The Frey chain: the twin parity is the parity of the rank of the twin Frey curve

Tom, 2026-12-30: "Build the Frey chain: twin parity as the Frey curve's root number, then rank parity via weakBSD".

## Used by name

* `RH.TwinPrime.twin_frey_parity` (`FrickeCharacter.lean`): `μ(n) μ(n + 2) = nodeSigns n · χ₈(n) χ₈′(n + 2)` for odd `n` with `n(n + 2)`
  squarefree. `RH.TwinPrime.twin_parity_level` (`ParityInput.lean`): `μ(n) μ(n + 2) = μ((n + 1)² − 1)` for odd `n`.
  `RH.TwinPrime.TwinParityZ`: `(1/x) Σ_{m<x} μ(m² − 1) → 0`, the parity input of the twin prime problem.
* `RH.FreyChain.twinFrey_rank_parity`, `TwinFreySign`, `twinFrey_sign` (`TwinFrey.lean`), which rest on OpenAI's modularity and weakBSD
  through `RH.DensityFunctional.exists_sign`.

## Here

* **`chi8_mul_chi8'`**: `χ₈(n) χ₈′(n + 2) = 1` for every odd `n`. So the character in `twin_frey_parity` is not there:
  **`twin_parity_nodes`**, the twin parity is exactly the product of the Frey curve's local signs at its odd nodes, with no hypothesis.
* **`twin_parity_rank`**: with the classical local root numbers (`TwinFreySign`), for odd `n` with `n(n + 2)` squarefree,
  `μ(n) μ(n + 2) = −(−2/n) · (−1)^rank E_n(ℚ)`. The twin parity is the parity of the Mordell–Weil rank of `y² = x(x − n)(x + 2)`, up to
  a sign that depends only on `n` mod 8.
* `freyRankSign m`: that sign at `n = m − 1`, `0` when `m` is odd or `m² − 1` is not squarefree. **`moebius_eq_freyRankSign`**:
  `μ(m² − 1) = freyRankSign m` for every `m`.
* **`twinParityZ_iff_ranks`**: so the parity input is a statement about ranks: `TwinParityZ` holds exactly when the signs
  `−(−2/n)(−1)^rank E_n(ℚ)`, over the twin Frey curves with `n(n + 2)` squarefree, average to `0`.
* `frey_chain` states them together.

## What it teaches

The sieve cannot see the parity of the number of prime factors of `n(n + 2)`. The twin Frey curve sees it: every prime of `n(n + 2)` is a
node of `E_n`, each node contributes one local sign, the signs multiply to the parity exactly (`twin_parity_nodes`), and their product with the
factors at `2` and at infinity is the sign of the functional equation of `L(E_n, s)`, which modularity and weakBSD make `(−1)^rank`. So the
parity barrier of the twin prime problem is the distribution of the parity of the rank in the family `y² = x(x − n)(x + 2)`: twin primes need,
as their missing input, that these ranks are even as often as odd once the sign mod 8 is taken out. With strong BSD the same nodes enter the
leading coefficient: each is an `I₂` fibre with Tamagawa number `2`, so the odd part of `∏ c_p` is `2^{ω(n(n+2))}`, and the twin parity is the
parity of its exponent (checked numerically, `TwinFrey.lean`).

## What it is not

`TwinFreySign` is classical (Deligne's local constants, Rohrlich's `w_p = −a_p`, the factor at `2` for this family), a named statement here,
checked numerically on 1,295 curves; it is not proved in Lean. The averaging statement is `TwinParityZ` itself, rewritten, not proved: the
equivalence moves the open input from the Möbius function to the ranks. From memory, not in the tree: Tao proved in 2016 the logarithmically
averaged two-point Chowla conjecture, which is the logarithmic average of these signs tending to `0`; the plain average is open.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FreyChain

open Filter Topology

/-- **The character in `twin_frey_parity` is `1`**: `χ₈(n) χ₈′(n + 2) = 1` for every odd `n`. -/
theorem chi8_mul_chi8' {n : ℕ} (hn : Odd n) : ZMod.χ₈ (n : ZMod 8) * ZMod.χ₈' ((n + 2 : ℕ) : ZMod 8) = 1 := by
  obtain ⟨j, rfl⟩ := hn
  push_cast
  generalize (j : ZMod 8) = a
  revert a
  decide

/-- `χ₈′(n)² = 1` for every odd `n`. -/
theorem chi8'_sq {n : ℕ} (hn : Odd n) : ZMod.χ₈' (n : ZMod 8) ^ 2 = 1 := by
  obtain ⟨j, rfl⟩ := hn
  push_cast
  generalize (j : ZMod 8) = a
  revert a
  decide

/-- **The twin parity is the product of the twin Frey curve's local signs at its odd nodes**, exactly. -/
theorem twin_parity_nodes {n : ℕ} (hn : Odd n) (hs : Squarefree (n * (n + 2))) :
    (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = nodeSigns n := by
  rw [RH.TwinPrime.twin_frey_parity hn hs, chi8_mul_chi8' hn, mul_one, nodeSigns]

/-- **The twin parity is the parity of the rank of the twin Frey curve**, up to `−(−2/n)`: with the classical local root numbers, for odd
`n = 2k + 1` with `n(n + 2)` squarefree, `μ(n) μ(n + 2) = −(−2/n) (−1)^rank E_n(ℚ)`. -/
theorem twin_parity_rank (h : TwinFreySign) (k : ℕ) (hs : Squarefree (tw k * (tw k + 2))) :
    (ArithmeticFunction.moebius (tw k) : ℤ) * ArithmeticFunction.moebius (tw k + 2) =
      -(ZMod.χ₈' (tw k : ZMod 8)) * (-1) ^ Module.finrank ℤ (twinFrey k).toAffine.Point := by
  have hodd : Odd (tw k) := ⟨k, rfl⟩
  rw [twin_parity_nodes hodd hs, twinFrey_rank_parity h k hs]
  have hsq := chi8'_sq hodd
  linear_combination (-nodeSigns (tw k)) * hsq

/-- The rank sign of the twin Frey curve at `n = m − 1`: `−(−2/n)(−1)^rank E_n(ℚ)` when `m` is even, positive and `m² − 1` squarefree,
`0` otherwise. -/
def freyRankSign (m : ℕ) : ℤ :=
  if Even m ∧ 0 < m ∧ Squarefree (m ^ 2 - 1) then
    -(ZMod.χ₈' (tw (m / 2 - 1) : ZMod 8)) * (-1) ^ Module.finrank ℤ (twinFrey (m / 2 - 1)).toAffine.Point
  else 0

theorem not_squarefree_four_mul (t : ℕ) : ¬ Squarefree (4 * t) := fun h =>
  absurd (h 2 (Dvd.intro t (by ring))) (by decide)

/-- **`μ(m² − 1)` is the rank sign of the twin Frey curve at `m − 1`**, for every `m`. -/
theorem moebius_eq_freyRankSign (h : TwinFreySign) (m : ℕ) :
    (ArithmeticFunction.moebius (m ^ 2 - 1) : ℤ) = freyRankSign m := by
  unfold freyRankSign
  split_ifs with hc
  · obtain ⟨⟨j, hj⟩, hm, hsq⟩ := hc
    have hm2 : m = tw (m / 2 - 1) + 1 := by simp only [tw]; omega
    have hodd : Odd (tw (m / 2 - 1)) := ⟨m / 2 - 1, rfl⟩
    have e : m ^ 2 - 1 = tw (m / 2 - 1) * (tw (m / 2 - 1) + 2) := by
      conv_lhs => rw [hm2]
      have : (tw (m / 2 - 1) + 1) ^ 2 = tw (m / 2 - 1) * (tw (m / 2 - 1) + 2) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [e] at hsq
    have hlev := RH.TwinPrime.twin_parity_level hodd
    rw [← hm2] at hlev
    rw [← hlev]
    exact twin_parity_rank h (m / 2 - 1) hsq
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsq
    apply hc
    rcases Nat.even_or_odd m with he | ho
    · refine ⟨he, Nat.pos_of_ne_zero fun h0 => ?_, hsq⟩
      subst h0
      exact not_squarefree_zero (show Squarefree (0 : ℕ) by simpa using hsq)
    · exfalso
      obtain ⟨j, rfl⟩ := ho
      have e : (2 * j + 1) ^ 2 - 1 = 4 * (j * j + j) := by
        have : (2 * j + 1) ^ 2 = 4 * (j * j + j) + 1 := by ring
        rw [this, Nat.add_sub_cancel]
      rw [e] at hsq
      exact not_squarefree_four_mul _ hsq

/-- **The parity input of the twin prime problem is a statement about the ranks of the twin Frey curves**: `TwinParityZ` holds exactly
when the signs `−(−2/n)(−1)^rank E_n(ℚ)`, `n = m − 1`, average to `0`. -/
theorem twinParityZ_iff_ranks (h : TwinFreySign) :
    RH.TwinPrime.TwinParityZ ↔
      Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x, (freyRankSign m : ℝ)) / x) atTop (𝓝 0) := by
  unfold RH.TwinPrime.TwinParityZ
  have e : ∀ m : ℕ, ((ArithmeticFunction.moebius (m ^ 2 - 1) : ℤ) : ℝ) = (freyRankSign m : ℝ) := fun m => by
    rw [moebius_eq_freyRankSign h m]
  simp only [e]

/-- **The Frey chain.** For the twin Frey curves `E_n : y² = x(x − n)(x + 2)`: the twin parity is the product of the local signs at the odd
nodes; the sign of `L(E_n, s)` is `(−1)^rank`; with the classical local root numbers the twin parity is `−(−2/n)(−1)^rank E_n(ℚ)`; and the
parity input is the vanishing of the mean of those signs. -/
theorem frey_chain (h : TwinFreySign) :
    (∀ n : ℕ, Odd n → Squarefree (n * (n + 2)) →
      (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = nodeSigns n) ∧
    (∀ k : ℕ, ∃ Λ : ℂ → ℂ, OAI.NumberTheory.RankCircuits.HW.IsCompletion (twinFrey k) (RH.DensityFunctional.curveL (twinFrey k)) Λ ∧
      ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ (∀ s, Λ (2 - s) = w * Λ s) ∧ w = (-1) ^ Module.finrank ℤ (twinFrey k).toAffine.Point) ∧
    (∀ k : ℕ, Squarefree (tw k * (tw k + 2)) →
      (ArithmeticFunction.moebius (tw k) : ℤ) * ArithmeticFunction.moebius (tw k + 2) =
        -(ZMod.χ₈' (tw k : ZMod 8)) * (-1) ^ Module.finrank ℤ (twinFrey k).toAffine.Point) ∧
    (RH.TwinPrime.TwinParityZ ↔
      Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x, (freyRankSign m : ℝ)) / x) atTop (𝓝 0)) :=
  ⟨fun _ hn hs => twin_parity_nodes hn hs, twinFrey_sign, fun k hs => twin_parity_rank h k hs, twinParityZ_iff_ranks h⟩

end RH.FreyChain
