import Vendor.Whole.Dec30.TwinPrime.TwinFrey
import Vendor.Whole.Dec30.FreyChain.Chain
import Vendor.Whole.Dec30.TwinLink.WholeChain

/-!
# It is all forced: at every twin prime pair the twin Frey curve's rank parity is fixed by `p mod 8`, and the stable dimensions set the holes

Tom, 2026-12-30, on the twin Frey curve and its Hodge surface: "or its all forced adn the stable dimensions drive it".

## Used by name

* `RH.FreyChain.chi8_mul_chi8'` (`FreyChain/Chain.lean`): `χ₈(n) χ₈′(n + 2) = 1` for every odd `n`, so the factor that `twin_frey_parity`
  (`FrickeCharacter.lean`) carried as a character mod 8 is 1. `RH.FreyChain.chi8'_sq`: `χ₈′(n)² = 1`.
* `RH.FreyChain.twin_parity_nodes`: `μ(n) μ(n + 2) = nodeSigns n`, the product of the twin Frey curve's local signs at its odd nodes, exactly.
* `RH.FreyChain.twin_parity_rank`: with the classical local root numbers `TwinFreySign` (Deligne, Rohrlich; a named statement) and the tree's
  weakBSD, `μ(n) μ(n + 2) = −(−2/n) (−1)^rank E_n(ℚ)`.
* `RH.TwinPrime.two_fricke_signs` (`TwinFrey.lean`), `RH.TwinPrime.six_dvd_succ_of_twin` (`TwinPrime.lean`), `RH.ErgoHecke.mass`.

## Here

* **`two_fricke_signs_equal`**: the two Fricke signs at the twin level, the vacuum's `μ(n(n + 2))` and the Frey curve's product of local signs,
  are equal.
* **`twin_reduce_alike`**: for every odd `n`, `(2/n) = (−2/(n + 2))` as Jacobi symbols. **`twin_primes_reduce_alike`**: so at a twin prime pair
  `p, p + 2` the Frey curve's reductions are of the same type, both split or both non-split, the two local signs multiply to 1, and `6 ∣ p + 1`.
* **`twin_prime_rank_parity`**: at every twin prime pair `p = 2k + 1, p + 2`, `(−1)^rank E_p(ℚ) = −(−2/p)`: the rank parity of the twin Frey
  curve is forced by `p mod 8`. **`twin_prime_rank`**: for `p ≡ 1, 3 (mod 8)` (the twin pairs with `p ≡ 17, 11 (mod 24)`) the rank is odd, so
  positive, and `E_p` has infinitely many rational points; for `p ≡ 5, 7 (mod 8)` (`p ≡ 5, 23 (mod 24)`) it is even. **Checked numerically,
  not in Lean:** PARI's `ellrootno` equals `−(−2/p)` at all 82 twin prime pairs with `p < 3000`, and `ellrank` finds a point of infinite order
  at `p = 3, 11, 17, 41, 59`.
* **`kissing_twins`**: Tom's derivation chain has `3 = stable dimensions (only d where k_d² = Fibonacci)` with the kissing numbers `K₂ = 6`,
  `K₃ = 12` (`docs/DERIVATION_CHAIN_CLEAN.md`, the number web). They are the middles of the twins `(5, 7)` and `(11, 13)` (every twin middle past
  `(3, 5)` is a multiple of 6, `six_dvd_succ_of_twin`). Their pair holes weigh `3` and `6`, the stable dimension and `K₂`; their vacuum holes weigh
  `3²` and `6² = K₂²`; and `4 · 36 = 144 = K₃² = F(12)`, the twin square of `(11, 13)` and the only square Fibonacci number past 1.

**What it teaches.** Nothing in the twin parity is free. The mod-8 factor is 1, so at the twin level the vacuum's Fricke sign and the Frey curve's
product of local signs are the same number. At a pair of twin primes both of those are 1, the two local signs are forced to agree, and what is left
of the Frey curve's root number is its factor at 2, which depends only on `p mod 8`: through weakBSD, the rank parity of `E_p` is fixed by `p mod 8`,
and half the twin pairs (`p ≡ 11, 17 mod 24`) carry a Frey curve of positive rank. The parity input is still open: whether the signs
`−(−2/n)(−1)^rank E_n` average to 0 (`RH.FreyChain.twinParityZ_iff_ranks`).

**Triviality check.** `two_fricke_signs_equal` is `two_fricke_signs` with `chi8_mul_chi8'`; `twin_reduce_alike` is `chi8_mul_chi8'` with
`at_two`, `at_neg_two`, which is quadratic reciprocity for 2; `twin_prime_rank_parity` is `twin_parity_rank` at `μ(p) = μ(p + 2) = −1` with
`χ₈′² = 1`; `kissing_twins` is arithmetic. The content is what the identities force at the twin primes: the rank parity of `E_p` by `p mod 8`.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace RH.TwinPrime

/-- **The two Fricke signs at the twin level are equal**: the vacuum's `μ(n(n + 2))` and the Frey curve's product of local signs. -/
theorem two_fricke_signs_equal {n : ℕ} (hn : Odd n) (hs : Squarefree (n * (n + 2))) :
    (∏ p ∈ n.primeFactors, -jacobiSym 2 p) * (∏ p ∈ (n + 2).primeFactors, -jacobiSym (-2) p) =
      ArithmeticFunction.moebius (n * (n + 2)) := by
  rw [(two_fricke_signs hn hs).2.2, RH.FreyChain.chi8_mul_chi8' hn, mul_one]

/-- **The two Jacobi symbols of a twin pair agree**: for every odd `n`, `(2/n)(−2/(n + 2)) = 1`, so `(2/n) = (−2/(n + 2))`. At a twin prime pair
`p, p + 2` these are the twin Frey curve's reduction types at `p` and `p + 2`: both split or both non-split. -/
theorem twin_reduce_alike {n : ℕ} (hn : Odd n) :
    jacobiSym 2 n * jacobiSym (-2) (n + 2) = 1 ∧ jacobiSym 2 n = jacobiSym (-2) (n + 2) := by
  have hn2 : Odd (n + 2) := hn.add_even even_two
  have hprod : jacobiSym 2 n * jacobiSym (-2) (n + 2) = 1 := by
    rw [jacobiSym.at_two hn, jacobiSym.at_neg_two hn2]; exact RH.FreyChain.chi8_mul_chi8' hn
  refine ⟨hprod, ?_⟩
  have g1 : (2 : ℤ).gcd n = 1 := by
    show Int.gcd ((2 : ℕ) : ℤ) (n : ℤ) = 1
    rw [Int.gcd_natCast_natCast]; exact Nat.coprime_two_left.2 hn
  rcases jacobiSym.eq_one_or_neg_one g1 with h1 | h1 <;> rw [h1] at hprod ⊢ <;> linarith

/-- **At twin primes the two local signs cancel**: for twin primes `p, p + 2` with `p ≥ 5`, `(−(2/p))(−(−2/(p + 2))) = 1`, and the middle `p + 1` is a
multiple of 6. -/
theorem twin_primes_reduce_alike {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) :
    (-jacobiSym 2 p) * (-jacobiSym (-2) (p + 2)) = 1 ∧ jacobiSym 2 p = jacobiSym (-2) (p + 2) ∧ 6 ∣ p + 1 := by
  have hn : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨h1, h2⟩ := twin_reduce_alike hn
  exact ⟨by rw [neg_mul_neg]; exact h1, h2, six_dvd_succ_of_twin h5 hp hq⟩

/-- **At a twin prime pair the twin Frey curve's rank parity is forced by `p mod 8`**: with the classical local root numbers, for twin primes
`p = 2k + 1` and `p + 2`, `(−1)^rank E_p(ℚ) = −(−2/p)`. -/
theorem twin_prime_rank_parity (h : RH.FreyChain.TwinFreySign) {k : ℕ} (hp : (RH.FreyChain.tw k).Prime)
    (hq : (RH.FreyChain.tw k + 2).Prime) :
    (-1 : ℤ) ^ Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point = -(ZMod.χ₈' (RH.FreyChain.tw k : ZMod 8)) := by
  have hodd : Odd (RH.FreyChain.tw k) := ⟨k, rfl⟩
  have hne : RH.FreyChain.tw k ≠ RH.FreyChain.tw k + 2 := by omega
  have hs : Squarefree (RH.FreyChain.tw k * (RH.FreyChain.tw k + 2)) :=
    Nat.squarefree_mul_iff.2 ⟨(Nat.coprime_primes hp hq).2 hne, hp.squarefree, hq.squarefree⟩
  have h1 := RH.FreyChain.twin_parity_rank h k hs
  rw [ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq] at h1
  have hsq := RH.FreyChain.chi8'_sq hodd
  linear_combination (ZMod.χ₈' (RH.FreyChain.tw k : ZMod 8)) * h1 -
    (-1 : ℤ) ^ Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point * hsq

/-- **Half the twin pairs carry a Frey curve of positive rank**: at twin primes `p = 2k + 1`, `p + 2`, with the classical local root numbers, the
rank of `E_p(ℚ)` is odd, hence positive, when `p ≡ 1, 3 (mod 8)`, and even when `p ≡ 5, 7 (mod 8)`. -/
theorem twin_prime_rank (h : RH.FreyChain.TwinFreySign) {k : ℕ} (hp : (RH.FreyChain.tw k).Prime)
    (hq : (RH.FreyChain.tw k + 2).Prime) :
    ((RH.FreyChain.tw k % 8 = 1 ∨ RH.FreyChain.tw k % 8 = 3) →
      Odd (Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point) ∧
        0 < Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point) ∧
    ((RH.FreyChain.tw k % 8 = 5 ∨ RH.FreyChain.tw k % 8 = 7) →
      Even (Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point)) := by
  have hr := twin_prime_rank_parity h hp hq
  have h2 : RH.FreyChain.tw k % 2 = 1 := by simp only [RH.FreyChain.tw]; omega
  rw [ZMod.χ₈'_nat_eq_if_mod_eight] at hr
  have hne : (-1 : ℤ) ≠ 1 := by norm_num
  refine ⟨fun h8 => ?_, fun h8 => ?_⟩
  · have hodd : Odd (Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point) := by
      rw [← neg_one_pow_eq_neg_one_iff_odd hne, hr]; simp [h2, h8]
    exact ⟨hodd, hodd.pos⟩
  · rw [← neg_one_pow_eq_one_iff_even hne, hr]
    rcases h8 with h8 | h8 <;> simp [h2, h8]

/-- **The kissing twins and the stable dimension**: `(5, 7)` and `(11, 13)` are twin pairs with middles `6 = K₂` and `12 = K₃`; their pair holes weigh `3`
(the stable dimension) and `6 = K₂`, their vacuum holes `3²` and `6²`; and `4 · 6² = 144 = 12² = F(12)`. -/
theorem kissing_twins :
    (Nat.Prime 5 ∧ Nat.Prime 7 ∧ ((5 : ℝ) + 7) / 4 = 3 ∧ ErgoHecke.mass ((5 : ℝ) * 7) = 3 ^ 2) ∧
    (Nat.Prime 11 ∧ Nat.Prime 13 ∧ ((11 : ℝ) + 13) / 4 = 6 ∧ ErgoHecke.mass ((11 : ℝ) * 13) = 6 ^ 2) ∧
    4 * 6 ^ 2 = 12 ^ 2 ∧ Nat.fib 12 = 12 ^ 2 ∧ 6 ∣ 5 + 1 ∧ 6 ∣ 11 + 1 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by unfold ErgoHecke.mass; norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by unfold ErgoHecke.mass; norm_num⟩, by norm_num, by decide, by norm_num, by norm_num⟩

/-- **It is all forced.** The mod-8 factor is 1 and the twin parity is exactly the Frey curve's local signs (`RH.FreyChain`); the two Fricke signs
at the twin level are equal; the Jacobi symbols of every odd pair `n, n + 2` agree, so at twin primes the local signs cancel; with the classical
local root numbers the rank parity of the twin Frey curve at a twin prime pair is `−(−2/p)`; and the kissing twins' holes weigh the stable dimension
and `K₂`, with `4 · 6² = F(12)`. -/
theorem twin_forced_chain :
    (∀ n : ℕ, Odd n → ZMod.χ₈ (n : ZMod 8) * ZMod.χ₈' ((n + 2 : ℕ) : ZMod 8) = 1) ∧
    (∀ n : ℕ, Odd n → Squarefree (n * (n + 2)) →
      (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = RH.FreyChain.nodeSigns n) ∧
    (∀ n : ℕ, Odd n → Squarefree (n * (n + 2)) →
      (∏ p ∈ n.primeFactors, -jacobiSym 2 p) * (∏ p ∈ (n + 2).primeFactors, -jacobiSym (-2) p) =
        ArithmeticFunction.moebius (n * (n + 2))) ∧
    (∀ n : ℕ, Odd n → jacobiSym 2 n = jacobiSym (-2) (n + 2)) ∧
    (∀ p : ℕ, 5 ≤ p → p.Prime → (p + 2).Prime → (-jacobiSym 2 p) * (-jacobiSym (-2) (p + 2)) = 1 ∧ 6 ∣ p + 1) ∧
    (RH.FreyChain.TwinFreySign → ∀ k : ℕ, (RH.FreyChain.tw k).Prime → (RH.FreyChain.tw k + 2).Prime →
      (-1 : ℤ) ^ Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point = -(ZMod.χ₈' (RH.FreyChain.tw k : ZMod 8))) ∧
    type_of% kissing_twins :=
  ⟨fun _ hn => RH.FreyChain.chi8_mul_chi8' hn, fun _ hn hs => RH.FreyChain.twin_parity_nodes hn hs,
    fun _ hn hs => two_fricke_signs_equal hn hs, fun _ hn => (twin_reduce_alike hn).2,
    fun _ h5 hp hq => ⟨(twin_primes_reduce_alike h5 hp hq).1, (twin_primes_reduce_alike h5 hp hq).2.2⟩,
    fun h _ hp hq => twin_prime_rank_parity h hp hq, kissing_twins⟩

end RH.TwinPrime
