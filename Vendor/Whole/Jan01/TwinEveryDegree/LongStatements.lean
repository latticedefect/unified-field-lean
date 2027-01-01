import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.VonMangoldt

/-!
# Prop. 2 (long divisors): the statement that splits it

Lichtman, p. 5: "Fix `j > J` and expand `Λ(N)` for `N = BC + h`. For each divisor `L | N` write `N = QZ`. Take `Q = L` if
`deg L ≤ n/2` and `Z = L` otherwise … All solutions of `BC + h = QZ` are given uniquely by `C = u + QW`, `Z = v₀ + BW`,
`v₀ = (h + Bu)/Q`, `W ∈ M_d`, `d = j − k > n/200`. The two cases give weights `jk μ(Q)` and `j(n − k)` times the respective sums
`Σ_{W ∈ M_d, (C,h)=1} μ(C)`, `Σ_{W ∈ M_d, (C,h)=1} μ(C)μ(Z)`. There are at most `q^{n−j+k} = q^{n−d}` pairs `B, Q` … It suffices to
bound each `W`-sum by `O_q(q^{d−c₁n})`."

* **`WSumBound F c₁ K`**: the two `W`-sums are at most `K q^{d − c₁ n}`, for all the data of (5).
* The two halves of Prop. 2: (b) `WSumBound F c₁ K → LongDivisors F` (the expansion and (5), elementary), and (c)
  `ShortComplete F → ∃ c₁ > 0, ∃ K, WSumBound F c₁ K` (Pellet with the derivative and Lemma 3, pp. 5–6). Both are stated here as
  `Prop`s; nothing assumes them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- **The `W`-sums of Prop. 2 are small**: for `n`, `h ≠ 0` of degree `< n`, `⌊101n/200⌋ < j ≤ n`, `2k ≤ n`, `d = j − k`,
`B ∈ M_{n−j}`, `Q ∈ M_k` with `(B, Q) = (Q, h) = (B, h) = 1`, `u` of degree `< k` with `Q ∣ Bu + h`, and `W` over `M_d`:
`|Σ_{(u+QW, h)=1} μ(u + QW)| ≤ K q^{d − c₁ n}` and `|Σ_{(u+QW, h)=1} μ(u + QW) μ((h + Bu)/Q + BW)| ≤ K q^{d − c₁ n}`. -/
def WSumBound (c₁ K : ℝ) : Prop :=
  ∀ (n : ℕ) (h : F[X]), h ≠ 0 → h.natDegree < n → ∀ (j k : ℕ), 101 * n / 200 < j → j ≤ n → 2 * k ≤ n →
    ∀ (B Q u : F[X]), B.Monic → B.natDegree = n - j → Q.Monic → Q.natDegree = k → IsCoprime B Q → IsCoprime Q h →
      IsCoprime B h → u.degree < k → Q ∣ B * u + h →
      |∑ w : Fin (j - k) → F, (if IsCoprime (u + Q * monicOf (j - k) w) h then
          (polyMoebius (u + Q * monicOf (j - k) w) : ℝ) else 0)| ≤
        K * (Fintype.card F : ℝ) ^ (((j - k : ℕ) : ℝ) - c₁ * n) ∧
      |∑ w : Fin (j - k) → F, (if IsCoprime (u + Q * monicOf (j - k) w) h then
          (polyMoebius (u + Q * monicOf (j - k) w) : ℝ) *
            polyMoebius ((B * u + h) /ₘ Q + B * monicOf (j - k) w) else 0)| ≤
        K * (Fintype.card F : ℝ) ^ (((j - k : ℕ) : ℝ) - c₁ * n)

/-- (b) **Prop. 2 from the `W`-sums** (the expansion of `Λ` and the parametrisation (5)). -/
def LongFromWSum : Prop :=
  ringChar F ≠ 2 → (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ) →
    ∀ c₁ K : ℝ, 0 < c₁ → WSumBound F c₁ K → LongDivisors F

/-- (c) **The `W`-sums from Lemma 3** (Pellet with the derivative, pp. 5–6). -/
def WSumFromShortComplete : Prop :=
  ShortComplete F → ringChar F ≠ 2 → (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ) →
    ∃ c₁ K : ℝ, 0 < c₁ ∧ WSumBound F c₁ K

variable {F}

/-- Prop. 2 from its two halves. -/
theorem longDivisors_of_halves (hb : LongFromWSum F) (hc : WSumFromShortComplete F) (hII : ShortComplete F) :
    LongDivisors F := by
  intro hF hq
  obtain ⟨c₁, K, hc₁, hW⟩ := hc hII hF hq
  exact hb hF hq c₁ K hc₁ hW hF hq

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.longDivisors_of_halves
