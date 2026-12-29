import Vendor.Whole.Dec29.StrongBSD.ShaDensities
import Mathlib.Algebra.Group.AddChar

/-!
# Ш as topological order: the BF partition function counts flat fields

Tom, 2026-12-29: "build all 3 please" (the third: Ш as topological order).

In physics a topological phase is described at low energy by a BF theory. Its path integral `Σ exp(2πi ∫ a ∪ δb)` over the two fields
counts the flat configurations, `δb = 0`, which are its ground states. These are invisible to every local operator. Carlson and Kim
(*A note on abelian arithmetic BF-theory*, arXiv:1911.02236, Bull. LMS 2022) put the same functional on `X = Spec O_F`, `F` totally
imaginary. The fields are `a ∈ H¹(X, 𝒜[n])` and `b ∈ H¹(X, ℬ[n])` for dual abelian varieties `A`, `B` with Néron models `𝒜`, `ℬ`. The
pairing is Artin–Verdier's into `H³(X, 𝔾_m) = ℚ/ℤ`, and `δ` is the Bockstein of `0 → ℬ[n] → ℬ[n²] → ℬ[n] → 0`. Their Proposition 1.2:
under semistability, finite Ш and `n` large,

  `Σ_{a, b} exp(2πi BF(a, b)) = |A(F)/n| · |B(F)/n| · |Ш(A)[n]|`.

Park and Park (arXiv:2602.19621) identify the functional with the Cassels–Tate pairing. So Ш is the arithmetic ground-state degeneracy.
Its classes are trivial at every place, invisible to every local probe, and the partition function counts them.

* **`bf_partition`**: for finite abelian groups, a perfect pairing `R → AddChar P ℂ` and a homomorphism `δ : Q → R`,
  `Σ_{a ∈ P} Σ_{b ∈ Q} ⟨a, δb⟩ = #{b : δb = 0} · |P|`. This is the mechanism of Carlson–Kim's Propositions 1.1 and 1.2: the
  orthogonality of characters, so that the path integral counts the flat fields.
* **`BFTheory`**: a finite BF theory for a curve at a level `n` killing Ш: fields `P`, `Q`, a perfect pairing and a Bockstein, with
  `|P| = |E(ℚ)/n| · |Ш|` (Selmer) and `|E(ℚ)/n|` flat fields (`Ker δ = ℬ(F)/n`). These are the two counts of Carlson–Kim's proof,
  through Česnavičius.
* **`sha_topological_of`**: under strong BSD the partition function of such a theory is
  `|E(ℚ)/n|² · L*(E, 1) · |E(ℚ)_tors|² / (Ω R ∏ c_p)`. With `sha_from_densities` it is a functional of the densities.

**What it teaches.** The density functional fixes the size of a sector that is invisible locally: Ш is the ground-state degeneracy of
an arithmetic BF theory, and the densities of the primes fix it. In a topological phase the degeneracy is fixed by global data, here
the leading coefficient of the `L`-function. The Cassels–Tate pairing plays the role of braiding. It makes `|Ш|` a square for
elliptic curves, as the toric code's degeneracy `n²` is `|e| · |m|`; that pairing is not in the tree.

**What is not trivial and what is.** `bf_partition` is a theorem about finite groups. `BFTheory` is a hypothesis: Carlson and Kim prove
its counts over totally imaginary fields. Over ℚ the real place has to be taken into account, and that is not claimed here.
`sha_topological` is `bf_partition` with `sha_eq`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open Filter Topology

/-! ## 1. The BF partition function counts flat fields -/

/-- **The BF partition function counts the flat fields.** For finite abelian groups `P`, `Q`, `R`, a pairing `R → AddChar P ℂ` that is
injective (perfect on the `R` side) and a homomorphism `δ : Q → R`, the sum `Σ_{a, b} ⟨a, δb⟩` is the number of `b` with `δb = 0`
times `|P|`. -/
theorem bf_partition {P Q R : Type*} [AddCommGroup P] [Fintype P] [AddCommGroup Q] [Fintype Q] [AddCommGroup R]
    (pair : R →+ AddChar P ℂ) (hpair : Function.Injective pair) (δ : Q →+ R) [DecidablePred fun b : Q => δ b = 0] :
    ∑ a : P, ∑ b : Q, pair (δ b) a = ((Finset.univ.filter fun b : Q => δ b = 0).card : ℂ) * Fintype.card P := by
  classical
  rw [Finset.sum_comm]
  have h : ∀ b : Q, ∑ a : P, pair (δ b) a = if δ b = 0 then (Fintype.card P : ℂ) else 0 := by
    intro b
    by_cases hb : δ b = 0
    · rw [if_pos hb, AddChar.sum_eq_ite, if_pos (by rw [hb, map_zero])]
    · rw [if_neg hb, AddChar.sum_eq_ite,
        if_neg (fun h0 => hb (hpair (h0.trans (map_zero pair).symm)))]
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-! ## 2. A BF theory for a curve -/

/-- `E(ℚ)/n`: the Mordell–Weil group modulo `n`. -/
abbrev mwModN (E : WeierstrassCurve ℚ) (n : ℕ) : Type :=
  E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) n).range

/-- **A finite BF theory for `E` at a level `n` that kills Ш**, with Carlson and Kim's two counts: the `a`-fields number
`|E(ℚ)/n| · |Ш|` (the `n`-Selmer group, `H¹(X, 𝒜[n])`), and the flat `b`-fields, `Ker δ`, number `|E(ℚ)/n|` (`ℬ(F)/n`). A hypothesis
here; Carlson and Kim prove these counts over totally imaginary fields (Prop. 1.2, via Česnavičius). -/
structure BFTheory (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) where
  P : Type
  Q : Type
  R : Type
  [addP : AddCommGroup P]
  [addQ : AddCommGroup Q]
  [addR : AddCommGroup R]
  [finP : Fintype P]
  [finQ : Fintype Q]
  pair : R →+ AddChar P ℂ
  pair_injective : Function.Injective pair
  δ : Q →+ R
  card_fields : Fintype.card P = Nat.card (mwModN E n) * Nat.card (LocallyTrivialClasses E)
  card_flat : Nat.card {b : Q // δ b = 0} = Nat.card (mwModN E n)

attribute [instance] BFTheory.addP BFTheory.addQ BFTheory.addR BFTheory.finP BFTheory.finQ

/-- **The partition function of a BF theory**, `Σ_{a, b} exp(2πi BF(a, b))`. -/
def BFTheory.partition {E : WeierstrassCurve ℚ} [E.IsElliptic] {n : ℕ} (T : BFTheory E n) : ℂ :=
  ∑ a : T.P, ∑ b : T.Q, T.pair (T.δ b) a

/-- **It counts `|E(ℚ)/n|² · |Ш|`**: the flat fields times the fields. -/
theorem BFTheory.partition_eq {E : WeierstrassCurve ℚ} [E.IsElliptic] {n : ℕ} (T : BFTheory E n) :
    T.partition = (Nat.card (mwModN E n) : ℂ) ^ 2 * Nat.card (LocallyTrivialClasses E) := by
  classical
  unfold BFTheory.partition
  rw [bf_partition T.pair T.pair_injective T.δ, T.card_fields]
  have hflat : (Finset.univ.filter fun b : T.Q => T.δ b = 0).card = Nat.card (mwModN E n) := by
    rw [← T.card_flat, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hflat]
  push_cast
  ring

/-- **Ш as topological order: the BF partition function is fixed by the `L`-function.** Under strong BSD, the partition function of a BF
theory for `E` at a level killing Ш is `|E(ℚ)/n|² · L*(E, 1) · |E(ℚ)_tors|² / (Ω R ∏ c_p)`: the arithmetic ground-state degeneracy from
the leading coefficient, and so, with `sha_from_densities`, from the densities of the primes. -/
theorem sha_topological_of {E : WeierstrassCurve ℚ} [E.IsElliptic] (hS : StrongBSD E) {L : ℂ → ℂ} (hL : Continues E L) {n : ℕ}
    (T : BFTheory E n)
    {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    T.partition = (Nat.card (mwModN E n) : ℂ) ^ 2 *
      (iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ)) := by
  rw [T.partition_eq, ← sha_eq_of_continues hS hL hC ht hb e, Complex.ofReal_natCast]

end RH.StrongBSD
