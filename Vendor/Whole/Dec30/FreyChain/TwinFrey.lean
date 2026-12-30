import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The twin Frey curve: its model, its nodes, and the sign of its `L`-function as the parity of its rank

Tom, 2026-12-30: "isn't the frey cureve like a big deal", then "Build the Frey chain: twin parity as the Frey curve's root number, then
rank parity via weakBSD"; "we have strong bsd now btw".

`RH.TwinPrime.FrickeCharacter` put the twin parity `μ(n) μ(n + 2)` on the local multiplicative signs of the twin Frey curve
`E_n : y² = x(x − n)(x + 2)`. This file makes `E_n` a curve of the tree, an elliptic curve over `ℚ` with the tree's entire `L`-function
`RH.DensityFunctional.curveL`, and puts the sign of its functional equation on its rank.

## Used by name

* `RH.DensityFunctional.exists_sign`, `sign_eq_neg_one_pow_rank` (`Dec24/DensityFunctional/WeakBSDApplied.lean`): for every elliptic curve
  over `ℚ` the sign `w` of `Λ(2 − s) = w Λ(s)` is `(−1)^rank E(ℚ)`. That is OpenAI's modularity (`LT.modularity`, the completion) with
  OpenAI's weakBSD (`RH.DensityFunctional.weakBSD_rat`), both compiled in this tree.
* `RH.DensityFunctional.curveL`, `HW.IsCompletion`; Mathlib's `WeierstrassCurve`, `WeierstrassCurve.Affine.equation_iff`, `jacobiSym`,
  `ZMod.χ₈'`.

## Here

* `twinFrey k`: `y² = x(x − n)(x + 2)` with `n = 2k + 1`, so `(n, n + 2)` runs over the odd pairs; **`twinFrey_equation`**.
* **`twinFrey_Δ`**: `Δ = 64 n² (n + 2)²`; **`twinFrey_c₄`**: `c₄ = 16 (n² + 2n + 4)`; so `E_n` is elliptic (the instance).
* **`node_at`**: an odd prime of `n(n + 2)` does not divide `n² + 2n + 4`: it divides `Δ` and not `c₄`, so the reduction there is a node,
  multiplicative, the two nodes of `RH.TwinPrime.twin_frey_reduction`.
* **`twinFrey_sign`**: `L(E_n, s)` has a completion whose sign is `±1` and equals `(−1)^rank E_n(ℚ)`. No hypothesis.
* **`TwinFreySign`**, a named statement: the classical local root numbers of `E_n`. For `n(n + 2)` squarefree the sign is
  `w_∞ w₂ ∏ w_p` with `w_∞ = −1`, `w₂ = (−2/n)` and, at the nodes, `w_p = −a_p`: `−(2/p)` at `p ∣ n` (split exactly when `2` is a square mod
  `p`) and `−(−2/p)` at `p ∣ n + 2`. The factorisation of the root number into local constants is Deligne's; `w_p = −a_p` at a multiplicative
  prime is classical (Rohrlich, "Variation of the root number in families of elliptic curves", 1993, §19), and `w₂ = (−2/n)` for this family
  is read off PARI's `ellrootno`. **Checked numerically, not in Lean:** on all 1,295 odd `n ≤ 4001` with `n(n + 2)` squarefree, PARI's root
  number of `[0, 2 − n, 0, −2n, 0]` equals `−(−2/n) ∏_{p∣n} (−(2/p)) ∏_{p∣n+2} (−(−2/p))`, and no smaller modulus than 8 fits the factor at `2`.
* **`twinFrey_rank_parity`**: with it, `(−1)^rank E_n(ℚ) = −(−2/n) ∏_{p∣n} (−(2/p)) ∏_{p∣n+2} (−(−2/p))`.

## Strong BSD

OpenAI proves strong BSD over `ℚ` (`OAI.NumberTheory.EllipticCurve.BSD.strong_bsd`, comparator-accepted); the tree carries it as the named
statement `RH.StrongBSD.StrongBSD`. For `E_n` it says more than the parity: the leading coefficient of `L(E_n, s)` at `1` is
`Ω R |Ш| ∏ c_p / |T|²`. At each odd prime of `n(n + 2)` the fibre is `I₂` (`v_p(Δ) = 2`, `p ∤ c₄`, `node_at`), so `c_p = 2` whether the node
splits or not, and the odd part of `∏ c_p` is `2^{ω(n(n+2))}`, whose exponent has the parity `μ(n) μ(n + 2)`. Checked numerically (PARI
`elllocalred`, all odd `n ≤ 2001` with `n(n + 2)` squarefree: conductor exponent `1` and `c_p = 2` at every odd bad prime, exponent `5` at `2`);
Tate's algorithm is not in Lean here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FreyChain

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-- The odd member `n = 2k + 1` of the pair `(n, n + 2)`. -/
abbrev tw (k : ℕ) : ℕ := 2 * k + 1

/-- **The twin Frey curve** `y² = x(x − n)(x + 2)`, `n = 2k + 1`: `a₂ = 2 − n`, `a₄ = −2n`. -/
def twinFrey (k : ℕ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 2 - (tw k : ℚ)
  a₃ := 0
  a₄ := -2 * (tw k : ℚ)
  a₆ := 0

theorem twinFrey_equation (k : ℕ) (x y : ℚ) :
    (twinFrey k).toAffine.Equation x y ↔ y ^ 2 = x * (x - tw k) * (x + 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [twinFrey, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination h

/-- **The discriminant**: `Δ = 64 n² (n + 2)²`, sixteen times the square of the product of the differences of the roots `0, n, −2`. -/
theorem twinFrey_Δ (k : ℕ) : (twinFrey k).Δ = 64 * (tw k : ℚ) ^ 2 * ((tw k : ℚ) + 2) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, twinFrey]
  ring

/-- `c₄ = 16 (n² + 2n + 4)`. -/
theorem twinFrey_c₄ (k : ℕ) : (twinFrey k).c₄ = 16 * ((tw k : ℚ) ^ 2 + 2 * tw k + 4) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, twinFrey]
  ring

instance (k : ℕ) : (twinFrey k).IsElliptic :=
  ⟨by rw [twinFrey_Δ, isUnit_iff_ne_zero]; positivity⟩

/-- **At an odd prime of the pair the reduction is a node**: such a prime divides `Δ = 64 n²(n + 2)²` and not `n² + 2n + 4 = c₄/16`. -/
theorem node_at (k p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hdvd : p ∣ tw k * (tw k + 2)) :
    ¬ p ∣ tw k ^ 2 + 2 * tw k + 4 := by
  intro h
  have h4 : p ∣ 4 := by
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · have e : tw k ^ 2 + 2 * tw k + 4 = tw k * (tw k + 2) + 4 := by ring
      rw [e] at h
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h1 _)).1 h
    · have e : tw k ^ 2 + 2 * tw k + 4 = (tw k + 2) * tw k + 4 := by ring
      rw [e] at h
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h1 _)).1 h
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact h4)
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)

/-- **The sign of the twin Frey curve is the parity of its rank**, with no hypothesis: `L(E_n, s)` has a completion `Λ` with
`Λ(2 − s) = w Λ(s)`, `w = ±1`, and `w = (−1)^rank E_n(ℚ)`. -/
theorem twinFrey_sign (k : ℕ) :
    ∃ Λ : ℂ → ℂ, IsCompletion (twinFrey k) (RH.DensityFunctional.curveL (twinFrey k)) Λ ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧
      (∀ s, Λ (2 - s) = w * Λ s) ∧ w = (-1) ^ Module.finrank ℤ (twinFrey k).toAffine.Point :=
  RH.DensityFunctional.exists_sign (twinFrey k)

/-- The product of the local signs at the nodes: `∏_{p∣n} (−(2/p)) ∏_{p∣n+2} (−(−2/p))`. -/
def nodeSigns (n : ℕ) : ℤ := (∏ p ∈ n.primeFactors, -jacobiSym 2 p) * ∏ p ∈ (n + 2).primeFactors, -jacobiSym (-2) p

/-- **The classical local root numbers of the twin Frey curve**, a named statement: for `n = 2k + 1` with `n(n + 2)` squarefree, the sign of
the functional equation of `L(E_n, s)` is `w_∞ w₂ ∏ w_p = −(−2/n) · nodeSigns n`. Deligne's factorisation into local constants, Rohrlich's
`w_p = −a_p` at the nodes, and `w₂ = (−2/n)`; checked numerically on all 1,295 odd `n ≤ 4001` with `n(n + 2)` squarefree. -/
def TwinFreySign : Prop :=
  ∀ k : ℕ, Squarefree (tw k * (tw k + 2)) → ∀ Λ : ℂ → ℂ,
    IsCompletion (twinFrey k) (RH.DensityFunctional.curveL (twinFrey k)) Λ → ∀ w : ℂ, (∀ s, Λ (2 - s) = w * Λ s) →
      w = ((-(ZMod.χ₈' (tw k : ZMod 8)) * nodeSigns (tw k) : ℤ) : ℂ)

/-- **The rank parity of the twin Frey curve from its nodes**: `(−1)^rank E_n(ℚ) = −(−2/n) ∏_{p∣n} (−(2/p)) ∏_{p∣n+2} (−(−2/p))`. -/
theorem twinFrey_rank_parity (h : TwinFreySign) (k : ℕ) (hs : Squarefree (tw k * (tw k + 2))) :
    (-1 : ℤ) ^ Module.finrank ℤ (twinFrey k).toAffine.Point = -(ZMod.χ₈' (tw k : ZMod 8)) * nodeSigns (tw k) := by
  obtain ⟨Λ, hΛ, w, -, hfe, hw⟩ := twinFrey_sign k
  have h1 := h k hs Λ hΛ w hfe
  rw [hw] at h1
  exact_mod_cast h1

end RH.FreyChain
