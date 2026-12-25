import Vendor.Whole.Dec25.CongruentNumbers.TunnellGenusCount
import Vendor.Whole.Dec25.CongruentNumbers.TunnellTorsion

/-!
# The quaternion orders of Tunnell's genus, in Hamilton's quaternions

The two classes of the genus of `x² + 2y² + 32z²` (`TunnellGenusCount.lean`) are the index-`2` sublattices `Λ = {z even}` and
`Λ' = {x ≡ z mod 2}` of `(ℤ³, x² + 2y² + 8z²)`. A ternary lattice `L` has its quaternion order, the even Clifford algebra `C⁰(L)`
(Brzezinski; Gross–Lucianovic: ternary lattices up to isometry ↔ Gorenstein quaternion orders up to isomorphism). For
`x² + 2y² + 8z²` with orthogonal basis `e₁, e₂, e₃`, `C⁰` has basis `1, e₁e₂, e₂e₃, e₃e₁` with squares `−2, −16, −8`, and
`e₁e₂ ↦ i + j`, `e₂e₃ ↦ 4k`, `e₃e₁ ↦ 2(j − i)` puts it in the Lipschitz quaternions `ℍ[ℤ]` (the algebra ramified at `2, ∞`):

* **`tunnellOrderBase`** `= C⁰(x² + 2y² + 8z²) = {q : 4 ∣ q_j − q_i, 4 ∣ q_k}` (reduced discriminant `64`, Sage);
* **`tunnellOrder`** `= C⁰(Λ) = {q : 8 ∣ q_j − q_i, 8 ∣ q_k}`, basis `1, i + j, 4(j − i), 8k` (from `e₁, e₂, 2e₃`), reduced norm
  `a² + 2β² + 32δ² + 64c²` (`normSq_tunnellOrder`), reduced discriminant `256`;
* **`tunnellOrder'`** `= C⁰(Λ') = {q : 8 ∣ q_j − q_i, 8 ∣ q_k + 2(q_i + q_j)}`, basis `1, −(i + j) + 4k, 4(j − i), 8k` (from
  `e₂, e₁ + e₃, 2e₃`), reduced norm `a² + 18b² + 64bd + 64d² + 32c²` (`normSq_tunnellOrder'`).

Each is a subring (closed under the Hamilton product, by explicit witnesses), and both lie in `tunnellOrderBase`.

Found on the way (Sage): Pizer's order of level `32`, `ℤ + 2(1 + i)H` (`H` Hurwitz), has trace-zero lattices that are scaled sums
of three squares, not Tunnell's; the orders of Tunnell's lattices are these Clifford orders of discriminant `256`, whose
ideal-class Brandt module is larger than `2`. The rank-`2` Hecke module is that of the ternary genus itself:
**`GenusHeckeEigen`** says that `C(n) = R(2, 32; n) − R'(2; n)` (`= 2a(n)`) is a `T(p²)`-eigenvector with the eigenvalues
`a_p = p + 1 − #E(𝔽_p)` of `y² = x³ − x`, `C(p²n) + (−n/p) C(n) + p C(n/p²) = a_p C(n)` for odd `n` — the Shimura correspondence
for this genus. Checked in Sage for `p = 3, 5, 7, 11, 13` and odd `n < 4000/p²` (trivial character); not proved here.
-/

set_option autoImplicit false

open Quaternion

namespace RH.CongruentNumber

/-- `C⁰(x² + 2y² + 8z²)` in the Lipschitz quaternions: `{q : 4 ∣ q_j − q_i, 4 ∣ q_k}`. -/
def tunnellOrderBase : Subring ℍ[ℤ] where
  carrier := {q | 4 ∣ q.imJ - q.imI ∧ 4 ∣ q.imK}
  mul_mem' := by
    rintro x y ⟨⟨s1, hs1⟩, ⟨t1, ht1⟩⟩ ⟨⟨s2, hs2⟩, ⟨t2, ht2⟩⟩
    have e1 : x.imJ = x.imI + 4 * s1 := by linarith
    have e2 : y.imJ = y.imI + 4 * s2 := by linarith
    show _ ∧ _
    refine ⟨⟨s1 * y.re + 2 * t1 * y.imI + x.re * s2 + 4 * t1 * s2 - 2 * x.imI * t2 - 4 * s1 * t2, ?_⟩, ⟨t1 * y.re - s1 * y.imI + x.imI * s2 + x.re * t2, ?_⟩⟩
    · rw [imJ_mul, imI_mul, e1, e2, ht1, ht2]; ring
    · rw [imK_mul, e1, e2, ht1, ht2]; ring
  one_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq, imI_add, imJ_add, imK_add]
    exact ⟨by omega, by omega⟩
  zero_mem' := by simp
  neg_mem' := by
    rintro x ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, imI_neg, imJ_neg, imK_neg]
    exact ⟨by omega, by omega⟩

/-- **`C⁰(Λ)`, `Λ = (ℤ³, x² + 2y² + 32z²)`**: `{q : 8 ∣ q_j − q_i, 8 ∣ q_k}`. -/
def tunnellOrder : Subring ℍ[ℤ] where
  carrier := {q | 8 ∣ q.imJ - q.imI ∧ 8 ∣ q.imK}
  mul_mem' := by
    rintro x y ⟨⟨s1, hs1⟩, ⟨t1, ht1⟩⟩ ⟨⟨s2, hs2⟩, ⟨t2, ht2⟩⟩
    have e1 : x.imJ = x.imI + 8 * s1 := by linarith
    have e2 : y.imJ = y.imI + 8 * s2 := by linarith
    show _ ∧ _
    refine ⟨⟨s1 * y.re + 2 * t1 * y.imI + x.re * s2 + 8 * t1 * s2 - 2 * x.imI * t2 - 8 * s1 * t2, ?_⟩, ⟨t1 * y.re - s1 * y.imI + x.imI * s2 + x.re * t2, ?_⟩⟩
    · rw [imJ_mul, imI_mul, e1, e2, ht1, ht2]; ring
    · rw [imK_mul, e1, e2, ht1, ht2]; ring
  one_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq, imI_add, imJ_add, imK_add]
    exact ⟨by omega, by omega⟩
  zero_mem' := by simp
  neg_mem' := by
    rintro x ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, imI_neg, imJ_neg, imK_neg]
    exact ⟨by omega, by omega⟩

/-- **`C⁰(Λ')`, `Λ' = (ℤ³, 2u² + 4v² − 4vw + 9w²)`**: `{q : 8 ∣ q_j − q_i, 8 ∣ q_k + 2(q_i + q_j)}`. -/
def tunnellOrder' : Subring ℍ[ℤ] where
  carrier := {q | 8 ∣ q.imJ - q.imI ∧ 8 ∣ q.imK + 2 * (q.imI + q.imJ)}
  mul_mem' := by
    rintro x y ⟨⟨s1, hs1⟩, ⟨t1, ht1⟩⟩ ⟨⟨s2, hs2⟩, ⟨t2, ht2⟩⟩
    have e1 : x.imJ = x.imI + 8 * s1 := by linarith
    have e2 : y.imJ = y.imI + 8 * s2 := by linarith
    have e3 : x.imK = 8 * t1 - 4 * x.imI - 16 * s1 := by linarith
    have e4 : y.imK = 8 * t2 - 4 * y.imI - 16 * s2 := by linarith
    show _ ∧ _
    refine ⟨⟨s1 * y.re + 2 * t1 * y.imI + x.re * s2 + 8 * t1 * s2 - 2 * x.imI * t2 - 8 * s1 * t2, ?_⟩, ⟨t1 * y.re - 9 * s1 * y.imI + 9 * x.imI * s2 - 16 * t1 * s2 + x.re * t2 + 16 * s1 * t2, ?_⟩⟩
    · rw [imJ_mul, imI_mul, e1, e2, e3, e4]; ring
    · rw [imK_mul, imI_mul, imJ_mul, e1, e2, e3, e4]; ring
  one_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq, imI_add, imJ_add, imK_add]
    exact ⟨by omega, by omega⟩
  zero_mem' := by simp
  neg_mem' := by
    rintro x ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, imI_neg, imJ_neg, imK_neg]
    exact ⟨by omega, by omega⟩

theorem tunnellOrder_le_base : tunnellOrder ≤ tunnellOrderBase := by
  rintro x ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

theorem tunnellOrder'_le_base : tunnellOrder' ≤ tunnellOrderBase := by
  rintro x ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

/-- The generators of `C⁰(Λ)`: `i + j`, `4(j − i)`, `8k`. -/
theorem tunnellOrder_generators :
    (⟨0, 1, 1, 0⟩ : ℍ[ℤ]) ∈ tunnellOrder ∧ (⟨0, -4, 4, 0⟩ : ℍ[ℤ]) ∈ tunnellOrder ∧
      (⟨0, 0, 0, 8⟩ : ℍ[ℤ]) ∈ tunnellOrder := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

/-- The generators of `C⁰(Λ')`: `−(i + j) + 4k`, `4(j − i)`, `8k`. -/
theorem tunnellOrder'_generators :
    (⟨0, -1, -1, 4⟩ : ℍ[ℤ]) ∈ tunnellOrder' ∧ (⟨0, -4, 4, 0⟩ : ℍ[ℤ]) ∈ tunnellOrder' ∧
      (⟨0, 0, 0, 8⟩ : ℍ[ℤ]) ∈ tunnellOrder' := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

/-- **The reduced norm on `C⁰(Λ)`**: every element is `a + β(i + j) + δ·4(j − i) + c·8k`, of norm `a² + 2β² + 32δ² + 64c²`. -/
theorem normSq_tunnellOrder {q : ℍ[ℤ]} (hq : q ∈ tunnellOrder) :
    ∃ a β δ c : ℤ, q = ⟨a, β - 4 * δ, β + 4 * δ, 8 * c⟩ ∧ normSq q = a ^ 2 + 2 * β ^ 2 + 32 * δ ^ 2 + 64 * c ^ 2 := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hq
  refine ⟨q.re, q.imI + 4 * s, s, t, ?_, ?_⟩
  · ext <;> simp <;> linarith
  · rw [normSq_def', show q.imJ = q.imI + 8 * s by linarith, ht]
    ring

/-- **The reduced norm on `C⁰(Λ')`**: every element is `a + b(−(i + j) + 4k) + c·4(j − i) + d·8k`, of norm
`a² + 18b² + 64bd + 64d² + 32c²`. -/
theorem normSq_tunnellOrder' {q : ℍ[ℤ]} (hq : q ∈ tunnellOrder') :
    ∃ a b c d : ℤ, q = ⟨a, -b - 4 * c, -b + 4 * c, 4 * b + 8 * d⟩ ∧
      normSq q = a ^ 2 + 18 * b ^ 2 + 64 * b * d + 64 * d ^ 2 + 32 * c ^ 2 := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hq
  refine ⟨q.re, -q.imI - 4 * s, s, t, ?_, ?_⟩
  · ext <;> simp <;> linarith
  · rw [normSq_def', show q.imJ = q.imI + 8 * s by linarith,
      show q.imK = 8 * t - 4 * q.imI - 16 * s by linarith]
    ring

/-- **The Hecke eigen-relation of Tunnell's genus** (the Shimura correspondence for it), not proved here: for every odd prime
`p` and odd `n`, `C(n) = R(2, 32; n) − R'(2; n)` satisfies `C(p²n) + (−n/p) C(n) + p C(n/p²) = a_p C(n)`, with
`a_p = p + 1 − #E(𝔽_p)` for `E : y² = x³ − x`. Checked in Sage for `p ≤ 13`. -/
def GenusHeckeEigen : Prop :=
  ∀ p : ℕ, ∀ _ : Fact p.Prime, p ≠ 2 → ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C (p ^ 2 * n) + jacobiSym (-(n : ℤ)) p * C n + (if p ^ 2 ∣ n then (p : ℤ) * C (n / p ^ 2) else 0) =
      ((p : ℤ) + 1 - Nat.card (curveMod p 1).toAffine.Point) * C n

end RH.CongruentNumber
