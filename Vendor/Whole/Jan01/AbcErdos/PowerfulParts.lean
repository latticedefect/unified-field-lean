import Vendor.Whole.Dec14.AbcFormalConjectures.AbcFormalConjectures

/-!
# Erdős 367 (i) and 935 (i), (iii): powerful parts of consecutive integers, from the tree's abc

Tom, 2027-01-01: "keep mining, do 367 935 145 208". Join 271 listed 367 and 935 as needing abc for the values of a polynomial.

The statements are Formal Conjectures' (`ErdosProblems/367.lean`, `935.lean` on `main`, the `@[category]` lines stripped), with their
`B r n`, the `r`-full part of `n`. Formal Conjectures also has, as solved with Lean proofs registered at Palomar, the implications from
its `ABC.abc`:
* `erdos_367.variants.parts_i_of_abc` (PALOMAR-2026-12-08-000078): abc gives `∏_{n ≤ m < n+k} B₂(m) ≤ n^{2 + o(1)}` for every `k ≥ 1`
  (de Weger and van de Woestijne, 1999, Prop. 3.3);
* `erdos_935.variants.parts_i_of_abc`, `parts_iii_of_abc` (PALOMAR-2026-12-08-000057): abc gives `Q₂(n(n+1)⋯(n+ℓ)) < n^{2+ε}` for large
  `n`, and `Q₂(n(n+1)⋯(n+ℓ))/n^{ℓ+1} → 0` for `ℓ ≥ 2`.

**Cited.** Those three implications (`AbcImpliesErdos367`, `AbcImpliesErdos935i`, `AbcImpliesErdos935iii`), word for word with `ABC.abc`
as the tree's `RH.AbcFormalConjectures.FC.ABC.abc_statement` (the same text, from Formal Conjectures).

**Proved.** `erdos_367_parts_i`, `erdos_935_parts_i`, `erdos_935_parts_iii`: the hypothesis `ABC.abc` is the tree's theorem
`RH.AbcFormalConjectures.fc_abc` (OpenAI's abc, compiled here), so the conclusions rest on the tree's abc and the cited implications.
(Formal Conjectures also lists unconditional Lean proofs: Høystad for 367 (i), Kearney for 935 (i), (iii).)

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AbcErdos

open Asymptotics Filter

namespace FC.Erdos367

/-- `B r n` is the `r`-full part of `n`: the product of prime powers `p^a ∥ n` with `a ≥ r` (Formal Conjectures, word for word). -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

/-- Formal Conjectures' `erdos_367.parts.i`, as a `Prop`. -/
def erdos_367_parts_i_statement : Prop := ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

end FC.Erdos367

namespace FC.Erdos935

/-- Formal Conjectures' `erdos_935.parts.i`, as a `Prop`. -/
def erdos_935_parts_i_statement : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((FC.Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- Formal Conjectures' `erdos_935.parts.iii`, as a `Prop`. -/
def erdos_935_parts_iii_statement : Prop :=
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((FC.Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0)

end FC.Erdos935

open RH.AbcFormalConjectures

/-- **Cited**: Formal Conjectures' `erdos_367.variants.parts_i_of_abc` (PALOMAR-2026-12-08-000078). -/
def AbcImpliesErdos367 : Prop := FC.ABC.abc_statement → FC.Erdos367.erdos_367_parts_i_statement

/-- **Cited**: Formal Conjectures' `erdos_935.variants.parts_i_of_abc` (PALOMAR-2026-12-08-000057). -/
def AbcImpliesErdos935i : Prop := FC.ABC.abc_statement → FC.Erdos935.erdos_935_parts_i_statement

/-- **Cited**: Formal Conjectures' `erdos_935.variants.parts_iii_of_abc` (PALOMAR-2026-12-08-000057). -/
def AbcImpliesErdos935iii : Prop := FC.ABC.abc_statement → FC.Erdos935.erdos_935_parts_iii_statement

/-- **Erdős 367 (i)**: `∏_{n ≤ m < n+k} B₂(m) ≤ n^{2+o(1)}`, from the tree's abc. -/
theorem erdos_367_parts_i (H : AbcImpliesErdos367) : FC.Erdos367.erdos_367_parts_i_statement := H fc_abc

/-- **Erdős 935 (i)**: `Q₂(n(n+1)⋯(n+ℓ)) < n^{2+ε}` for large `n`, from the tree's abc. -/
theorem erdos_935_parts_i (H : AbcImpliesErdos935i) : FC.Erdos935.erdos_935_parts_i_statement := H fc_abc

/-- **Erdős 935 (iii)**: `Q₂(n(n+1)⋯(n+ℓ))/n^{ℓ+1} → 0` for `ℓ ≥ 2`, from the tree's abc. -/
theorem erdos_935_parts_iii (H : AbcImpliesErdos935iii) : FC.Erdos935.erdos_935_parts_iii_statement := H fc_abc

end RH.AbcErdos

#print axioms RH.AbcErdos.erdos_367_parts_i
#print axioms RH.AbcErdos.erdos_935_parts_i
#print axioms RH.AbcErdos.erdos_935_parts_iii
