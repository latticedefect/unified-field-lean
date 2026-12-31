import Vendor.Whole.Dec14.FreyCollapse.FreyCollapse
import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# A bounce is Penrose's half-turn followed by a twist, and what it does to the nodes

Tom, 2026-12-31: "Ranks along the row: Work out how a bounce changes the rank parity of the epoch's curve", "the j invariants are a twist if you fucking do the penrose", "and change the dimension".

The epoch's curve of the Kasner parameter `u` is `L(u) : y² = x(x − 1)(x + u)` (`epochCurve`, the curve of `RH.PictureJoins.epoch_order_eq_rank` and `RH.BilliardBound.kasner_cubic`). A bounce inside an era is `u ↦ u − 1`; at the
end of an era it is `u ↦ 1/(u − 1)` (`RH.BilliardBound.bkl`).

* **`bounce_sheet`**, **`bounce_crossover`**: `L(u − 1)` is, up to moving `x` by `1`, the twist by `−1` of `L(−u)` (Boyle and Turok's sheet swap `u ↦ −u`, `RH.HalfTurns.sky_sheetM`), and the twist by `−u` of `L(−1/u)`
  (Penrose's crossover, `RH.HalfTurns.sky_crossM`). **`era_twist`**: `L(1/w)` is the twist by `−w` of `L(w)`. So every bounce is Penrose's half-turn of the epoch followed by a quadratic twist.
* **`penrose_j`**: hence `j(L(u − 1)) = j(L(−u)) = j(L(−1/u))`: the next epoch has the `j`-invariant of the current one moved by Penrose's map. Without that map the two `j`-invariants differ.
* **`dimension_twist`**: measured in units of `Q` the epoch's curve of `u = P/Q` is the root's curve `y² = x(x − Q)(x + P)`, the Frey curve of `Q + P` (`Root.lean`): changing the dimension of `x` is the twist by `Q`.
  `root_bounce_sheet`: on the root's curve the bounce `Q ↦ −Q` is again the sheet swap `P ↦ −P` and the twist by `−1`.
* **`old_node`**, **`new_node`**, `kept_node`, `reversed_node`: what a bounce does to the odd nodes of the root's curve. The nodes at the primes of `P + Q` close and those at the primes of `P − Q` open, all with the
  sign `(−P/p)`; at the primes of the reversed number `Q` nothing changes; at the primes of the kept number `P` the sign is multiplied by `(−1/p)`.
* **`bounce_nodes`**: so the product of the signs `−ε_p` of the odd nodes, before and after, is `∏_{p∣P} (−1/p) · ∏_{p∣P²−Q²} (−(−P/p))`, over odd primes.

**Triviality check.** The twists are identities of coefficients. `bounce_nodes` is a statement about Legendre symbols at three sets of primes that the bounce moves; it is not by definition.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open RH.CMCorners (jLegendre)
open WeierstrassCurve

/-! ## 1. Penrose's half-turn and the twist -/

section Penrose

variable {K : Type*} [Field K]

/-- The quadratic twist by `d` of `y² = x³ + a₂x² + a₄x + a₆`: `y² = x³ + d a₂ x² + d² a₄ x + d³ a₆`, which is `d y² = x³ + a₂x² + a₄x + a₆` with `x` measured in units of `d`. -/
def twist (d : K) (W : WeierstrassCurve K) : WeierstrassCurve K := ⟨0, d * W.a₂, 0, d ^ 2 * W.a₄, d ^ 3 * W.a₆⟩

/-- The epoch's curve of the Kasner parameter `u`: `y² = x(x − 1)(x + u)`. -/
abbrev epochCurve (u : K) : WeierstrassCurve K := RH.CMCorners.legendreCurve (-u)

/-- **Inside an era the bounce is the sheet swap and the twist by `−1`.** -/
theorem bounce_sheet (u : K) : (⟨1, 1, 0, 0⟩ : VariableChange K) • epochCurve (u - 1) = twist (-1) (epochCurve (-u)) := by
  ext <;> simp [variableChange_def, epochCurve, RH.CMCorners.legendreCurve, twist] <;> ring

/-- **Inside an era the bounce is Penrose's crossover and the twist by `−u`.** -/
theorem bounce_crossover {u : K} (hu : u ≠ 0) : twist (-u) (epochCurve (-1 / u)) = twist (-1) (epochCurve (-u)) := by
  ext <;> simp [epochCurve, RH.CMCorners.legendreCurve, twist] <;> field_simp <;> ring

/-- **At the end of an era the bounce `w ↦ 1/w` is the twist by `−w`**: twisted by `w`, `L(1/w)` is the twist by `−1` of `L(w)`. -/
theorem era_twist {w : K} (hw : w ≠ 0) : twist w (epochCurve (1 / w)) = twist (-1) (epochCurve w) := by
  ext <;> simp [epochCurve, RH.CMCorners.legendreCurve, twist] <;> field_simp <;> ring

/-- **The next epoch has the `j`-invariant of the current one moved by Penrose's map**: `j(L(u − 1)) = j(L(−u)) = j(L(−1/u))`. -/
theorem penrose_j {u : K} (hu : u ≠ 0) (hu1 : u ≠ 1) :
    jLegendre (-(u - 1)) = jLegendre (-(-u)) ∧ jLegendre (-(-1 / u)) = jLegendre (-(-u)) := by
  have h1 : u - 1 ≠ 0 := sub_ne_zero.2 hu1
  have h2 : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
  constructor
  · unfold jLegendre
    rw [show -(u - 1) = 1 - u by ring, neg_neg, show (1 - u) - 1 = -u by ring]
    field_simp
    ring
  · unfold jLegendre
    have e : -(-1 / u) = 1 / u := by ring
    rw [e, neg_neg]
    field_simp
    ring

/-- **Changing the dimension is a twist**: measured in units of `Q`, the epoch's curve of `u = P/Q` is the root's curve `y² = x(x − Q)(x + P)`. -/
theorem dimension_twist (P : K) {Q : K} (hQ : Q ≠ 0) : twist Q (epochCurve (P / Q)) = freyAB Q P := by
  ext <;> simp [epochCurve, RH.CMCorners.legendreCurve, twist, freyAB] <;> field_simp <;> ring

/-- **On the root's curve the bounce is the sheet swap and the twist by `−1`.** -/
theorem root_bounce_sheet (P Q : K) : freyAB (-Q) P = twist (-1) (freyAB Q (-P)) := by
  ext <;> simp [twist, freyAB] <;> ring

end Penrose

/-! ## 2. The odd nodes across a bounce -/

/-- The odd primes of `n`. -/
def oddPrimes (n : ℕ) : Finset ℕ := n.primeFactors.filter (· ≠ 2)

/-- The root that sits at the node of `y² = x(x − A)(x + B)` at the prime `p` (`RH.FreyCollapse.freyC`). -/
def nodeC (p : ℕ) (A B : ℤ) : ℤ := if (p : ℤ) ∣ A then B else if (p : ℤ) ∣ B then -A else A

/-- The product of the signs `−ε_p` of the odd nodes of `y² = x(x − A)(x + B)`. -/
def nodeSign (A B : ℤ) : ℤ := ∏ p ∈ oddPrimes (A * B * (A + B)).natAbs, -jacobiSym (nodeC p A B) p

theorem nodeC_cast (p : ℕ) [Fact p.Prime] (A B : ℤ) : ((nodeC p A B : ℤ) : ZMod p) = RH.FreyCollapse.freyC (A : ZMod p) (B : ZMod p) := by
  unfold nodeC RH.FreyCollapse.freyC
  by_cases hA : (p : ℤ) ∣ A
  · rw [if_pos hA, if_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).2 hA)]
  · have hA' : (A : ZMod p) ≠ 0 := fun h => hA ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).1 h)
    rw [if_neg hA, if_neg hA']
    by_cases hB : (p : ℤ) ∣ B
    · rw [if_pos hB, if_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).2 hB)]; push_cast; rfl
    · have hB' : (B : ZMod p) ≠ 0 := fun h => hB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).1 h)
      rw [if_neg hB, if_neg hB']

/-- **The sign in `nodeSign` is Frobenius's sign at the node** (`RH.FreyCollapse.frobSign`). -/
theorem node_frob (p : ℕ) [Fact p.Prime] (A B : ℤ) : jacobiSym (nodeC p A B) p = RH.FreyCollapse.frobSign p A B := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, nodeC_cast]; rfl

section Nodes

variable {p : ℕ} {P Q : ℤ}

theorem not_both (hp : p.Prime) (hc : IsCoprime P Q) (h1 : (p : ℤ) ∣ P) (h2 : (p : ℤ) ∣ Q) : False :=
  hp.one_lt.ne' (by simpa using Int.isUnit_iff_natAbs_eq.1 (hc.isUnit_of_dvd' h1 h2))

theorem odd_of_two (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ} (h : (p : ℤ) ∣ 2 * a) : (p : ℤ) ∣ a := by
  rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h)) hp2
  · exact h

/-- **A node at a prime of `P + Q` closes**, and its sign was `(−P/p)`. -/
theorem old_node (hp : p.Prime) (hp2 : p ≠ 2) (hc : IsCoprime P Q) (hd : (p : ℤ) ∣ P + Q) :
    nodeC p Q P = Q ∧ jacobiSym Q p = jacobiSym (-P) p ∧ ¬ (p : ℤ) ∣ -Q * P * (-Q + P) := by
  have hQ : ¬ (p : ℤ) ∣ Q := fun h => not_both hp hc ((dvd_add_left h).1 hd) h
  have hP : ¬ (p : ℤ) ∣ P := fun h => not_both hp hc h ((dvd_add_right h).1 hd)
  refine ⟨by simp [nodeC, hQ, hP], jacobiSym.mod_left' (Int.ModEq.eq (Int.modEq_iff_dvd.2 (by rw [show -P - Q = -(P + Q) by ring]; exact (dvd_neg).2 hd))), ?_⟩
  intro h
  rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
  · rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
    · exact hQ ((dvd_neg).1 h)
    · exact hP h
  · exact hP (odd_of_two hp hp2 (by rw [show 2 * P = (P + Q) + (-Q + P) by ring]; exact dvd_add hd h))

/-- **A node opens at each prime of `P − Q`**, with the sign `(−P/p)`. -/
theorem new_node (hp : p.Prime) (hp2 : p ≠ 2) (hc : IsCoprime P Q) (hd : (p : ℤ) ∣ P - Q) :
    nodeC p (-Q) P = -Q ∧ jacobiSym (-Q) p = jacobiSym (-P) p ∧ ¬ (p : ℤ) ∣ Q * P * (Q + P) := by
  have hQ : ¬ (p : ℤ) ∣ Q := fun h => not_both hp hc ((dvd_sub_left h).1 (by simpa using hd)) h
  have hP : ¬ (p : ℤ) ∣ P := fun h => not_both hp hc h ((dvd_sub_right h).1 hd)
  refine ⟨by simp [nodeC, hQ, hP], jacobiSym.mod_left' (Int.ModEq.eq (Int.modEq_iff_dvd.2 (by rw [show -P - -Q = -(P - Q) by ring]; exact (dvd_neg).2 hd))), ?_⟩
  intro h
  rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
  · rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
    · exact hQ h
    · exact hP h
  · exact hP (odd_of_two hp hp2 (by rw [show 2 * P = (Q + P) + (P - Q) by ring]; exact dvd_add h hd))

/-- At a prime of the reversed number `Q` the node keeps its sign. -/
theorem reversed_node (hp : p.Prime) (hc : IsCoprime P Q) (hd : (p : ℤ) ∣ Q) : nodeC p Q P = P ∧ nodeC p (-Q) P = P := by
  simp [nodeC, hd]

/-- At a prime of the kept number `P` the sign is multiplied by `(−1/p)`. -/
theorem kept_node (hp : p.Prime) (hc : IsCoprime P Q) (hd : (p : ℤ) ∣ P) : nodeC p Q P = -Q ∧ nodeC p (-Q) P = Q := by
  have hQ : ¬ (p : ℤ) ∣ Q := fun h => not_both hp hc hd h
  simp [nodeC, hQ, hd]

theorem coprime_pr (hp : p.Prime) {a : ℤ} (h : ¬ (p : ℤ) ∣ a) : a.gcd p = 1 := by
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h (Int.natCast_dvd.2 k))

end Nodes

theorem mem_oddPrimes {p n : ℕ} : p ∈ oddPrimes n ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ p ≠ 2 := by
  simp [oddPrimes, Nat.mem_primeFactors, and_assoc]

theorem oddPrimes_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : oddPrimes (a * b) = oddPrimes a ∪ oddPrimes b := by
  simp [oddPrimes, Nat.primeFactors_mul ha hb, Finset.filter_union]

theorem disjoint_of_coprime {a b : ℕ} (h : a.Coprime b) : Disjoint (oddPrimes a) (oddPrimes b) :=
  Finset.disjoint_filter_filter h.disjoint_primeFactors

theorem natAbs_coprime {a b : ℤ} (h : IsCoprime a b) : a.natAbs.Coprime b.natAbs := by
  have := Int.isCoprime_iff_gcd_eq_one.1 h
  rwa [Int.gcd_eq_natAbs] at this

/-- **What a bounce does to the signs of the odd nodes.** For coprime `P, Q` with `P, Q, P ± Q ≠ 0`, the product of `nodeSign` before (`y² = x(x − Q)(x + P)`) and after (`y² = x(x + Q)(x + P)`) is
`∏_{p∣P} (−1/p) · ∏_{p∣P²−Q²} (−(−P/p))`, over odd primes. -/
theorem bounce_nodes {P Q : ℤ} (hc : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (h1 : P + Q ≠ 0) (h2 : P - Q ≠ 0) :
    nodeSign (-Q) P * nodeSign Q P = (∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * ∏ p ∈ oddPrimes (P ^ 2 - Q ^ 2).natAbs, -jacobiSym (-P) p := by
  have nQ := Int.natAbs_ne_zero.2 hQ
  have nP := Int.natAbs_ne_zero.2 hP
  have n1 := Int.natAbs_ne_zero.2 h1
  have n2 := Int.natAbs_ne_zero.2 h2
  have cQP := natAbs_coprime hc.symm
  have cQ1 : Q.natAbs.Coprime (P + Q).natAbs := natAbs_coprime (by have := hc.symm.add_mul_left_right 1; rwa [mul_one] at this)
  have cP1 : P.natAbs.Coprime (P + Q).natAbs := natAbs_coprime (by have := hc.add_mul_left_right 1; rwa [mul_one, add_comm] at this)
  have cQ2 : Q.natAbs.Coprime (P - Q).natAbs := natAbs_coprime (by simpa [sub_eq_add_neg, add_comm] using (hc.symm.neg_left.add_mul_left_right 1).neg_left)
  have cP2 : P.natAbs.Coprime (P - Q).natAbs := natAbs_coprime (by have := hc.neg_right.add_mul_left_right 1; rwa [mul_one, neg_add_eq_sub] at this)
  have e1 : (Q * P * (Q + P)).natAbs = Q.natAbs * P.natAbs * (P + Q).natAbs := by rw [Int.natAbs_mul, Int.natAbs_mul, add_comm]
  have e2 : (-Q * P * (-Q + P)).natAbs = Q.natAbs * P.natAbs * (P - Q).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, show -Q + P = P - Q by ring]
  have e3 : (P ^ 2 - Q ^ 2).natAbs = (P + Q).natAbs * (P - Q).natAbs := by rw [← Int.natAbs_mul]; ring_nf
  have d12 : Disjoint (oddPrimes (P + Q).natAbs) (oddPrimes (P - Q).natAbs) := by
    rw [Finset.disjoint_left]
    intro p ha hb
    obtain ⟨hp, ha, -, hp2⟩ := mem_oddPrimes.1 ha
    obtain ⟨-, hb, -, -⟩ := mem_oddPrimes.1 hb
    have ha' : (p : ℤ) ∣ P + Q := Int.natCast_dvd.2 ha
    have hb' : (p : ℤ) ∣ P - Q := Int.natCast_dvd.2 hb
    exact not_both hp hc (odd_of_two hp hp2 (by rw [show 2 * P = (P + Q) + (P - Q) by ring]; exact dvd_add ha' hb'))
      (odd_of_two hp hp2 (by rw [show 2 * Q = (P + Q) - (P - Q) by ring]; exact dvd_sub ha' hb'))
  unfold nodeSign
  rw [e1, e2, e3, oddPrimes_mul (mul_ne_zero nQ nP) n1, oddPrimes_mul nQ nP, oddPrimes_mul (mul_ne_zero nQ nP) n2, oddPrimes_mul nQ nP,
    oddPrimes_mul n1 n2, Finset.prod_union (Finset.disjoint_union_left.2 ⟨disjoint_of_coprime cQ2, disjoint_of_coprime cP2⟩),
    Finset.prod_union (disjoint_of_coprime cQP), Finset.prod_union (Finset.disjoint_union_left.2 ⟨disjoint_of_coprime cQ1, disjoint_of_coprime cP1⟩),
    Finset.prod_union (disjoint_of_coprime cQP), Finset.prod_union d12]
  -- the primes of `Q`
  have sQ : (∏ p ∈ oddPrimes Q.natAbs, -jacobiSym (nodeC p (-Q) P) p) * ∏ p ∈ oddPrimes Q.natAbs, -jacobiSym (nodeC p Q P) p = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨hp, hd, -, -⟩ := mem_oddPrimes.1 hp
    have hd' : (p : ℤ) ∣ Q := Int.natCast_dvd.2 hd
    obtain ⟨a, b⟩ := reversed_node hp hc hd'
    rw [a, b, neg_mul_neg, ← sq, jacobiSym.sq_one (coprime_pr hp fun k => not_both hp hc k hd')]
  -- the primes of `P`
  have sP : (∏ p ∈ oddPrimes P.natAbs, -jacobiSym (nodeC p (-Q) P) p) * ∏ p ∈ oddPrimes P.natAbs, -jacobiSym (nodeC p Q P) p =
      ∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp, hd, -, -⟩ := mem_oddPrimes.1 hp
    have hd' : (p : ℤ) ∣ P := Int.natCast_dvd.2 hd
    obtain ⟨a, b⟩ := kept_node hp hc hd'
    rw [a, b, neg_mul_neg, ← jacobiSym.mul_left, show Q * -Q = -1 * Q ^ 2 by ring, jacobiSym.mul_left, jacobiSym.sq_one' (coprime_pr hp fun k => not_both hp hc hd' k), mul_one]
  -- the closing and the opening nodes
  have sC : ∏ p ∈ oddPrimes (P + Q).natAbs, -jacobiSym (nodeC p Q P) p = ∏ p ∈ oddPrimes (P + Q).natAbs, -jacobiSym (-P) p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp, hd, -, hp2⟩ := mem_oddPrimes.1 hp
    obtain ⟨a, b, -⟩ := old_node hp hp2 hc (Int.natCast_dvd.2 hd)
    rw [a, b]
  have sD : ∏ p ∈ oddPrimes (P - Q).natAbs, -jacobiSym (nodeC p (-Q) P) p = ∏ p ∈ oddPrimes (P - Q).natAbs, -jacobiSym (-P) p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp, hd, -, hp2⟩ := mem_oddPrimes.1 hp
    obtain ⟨a, b, -⟩ := new_node hp hp2 hc (Int.natCast_dvd.2 hd)
    rw [a, b]
  rw [← sP, ← sC, ← sD]
  linear_combination (∏ p ∈ oddPrimes P.natAbs, -jacobiSym (nodeC p (-Q) P) p) * (∏ p ∈ oddPrimes P.natAbs, -jacobiSym (nodeC p Q P) p) *
    (∏ p ∈ oddPrimes (P - Q).natAbs, -jacobiSym (nodeC p (-Q) P) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, -jacobiSym (nodeC p Q P) p) * sQ

end RH.SpinningTop
