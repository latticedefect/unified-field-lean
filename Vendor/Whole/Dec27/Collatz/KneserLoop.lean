import Vendor.Whole.Dec27.Collatz.EigenLattice

/-!
# Kneser steps are balanced at index `p`; a loop's modification is balanced only when it is trivial

Tom, 2026-12-28: "Put it in Lean. Kneser steps balanced at index p, loop modification balanced only when trivial".

**What was there.** `RH.AbsoluteShtuka.KneserData.kneser_shtuka` (Instance A, Dec 14): Kneser's step at `p`, from an even
integral lattice `L` to its neighbour `L'`, is a `LegModification` with the single leg `p`, both indices `p`, balanced, change of
degree zero, `L'` again integral and even. It is the step the exchange coupling of the rank-16 genus runs on
(`RH.ExchangeCoupling`, the neighbour counts `b`, `c` at `p = 2`). From `EigenLattice`: the loop's modification `loopMod`
(the eigenlattice of the holonomy against `ℤ²`), `eigenMod_down` (`down = 1`), `eigenMod_up` (`up = G/gcd(G, S)`),
`index_eigenLattice`, `cycle_iff_balanced`.

* `ModTrivial E`: the modification changes nothing, `L = L'`; `balanced_of_trivial`: a trivial modification is balanced.
* **`kneser_balanced_nontrivial`**: a Kneser step has `down = up = p`, is balanced, and is not trivial.
* **`eigenMod_balanced_iff_trivial`**, **`loopMod_balanced_iff_trivial`**: the loop's modification is balanced exactly when it
  is trivial, its eigenlattice the whole of `ℤ²`; its step down is always 1 (`loopMod_down`), so it never has a Kneser step's
  indices (`loopMod_down_ne_kneser`).
* **`cycle_iff_trivial`**: a pattern with `3^m < 2^K` carries a whole-number cycle exactly when its modification is trivial.
* **`kneser_vs_loop`**: the two side by side.

**What it teaches.** Both are modifications of a lattice in the tree's sense, and both can satisfy the degree condition, but in
opposite ways. A Kneser step balances by going down by `p` and up by `p`: it changes the lattice and keeps the degree. A loop's
modification never goes down (`down = 1`, the eigenlattice is inside `ℤ²`), so it can balance only by not going up either: only by
changing nothing. A cycle is a loop whose modification is the identity; every other loop changes the lattice at its failing
primes and pays `log(G/gcd(G, S))` in degree.

**Triviality check.** The Kneser half is `kneser_shtuka` by name, with `L ≠ L'` from `p ≠ 1`. The loop half is
`index = 1 ↔ subgroup = ⊤` on `index_eigenLattice`, and `cycle_iff_trivial` is `cycle_iff_balanced` through it. What is new is the
comparison as a theorem. **Not here:** a loop modification that is a composite of Kneser steps, or any bound on the loop's change
of degree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open RH.AbsoluteShtuka

/-- A modification is trivial when it changes nothing: `L = L'`. -/
def ModTrivial {V : Type*} [AddCommGroup V] (E : LegModification V) : Prop := E.L = E.L'

/-- A trivial modification is balanced. -/
theorem balanced_of_trivial {V : Type*} [AddCommGroup V] (E : LegModification V) (h : ModTrivial E) : E.Balanced := by
  rw [LegModification.balanced_iff]
  unfold LegModification.down LegModification.up
  rw [h]

/-- The step down of a trivial modification is 1. -/
theorem down_of_trivial {V : Type*} [AddCommGroup V] (E : LegModification V) (h : ModTrivial E) : E.down = 1 := by
  unfold LegModification.down
  rw [h, inf_idem, AddSubgroup.relIndex_self]

/-- **Kneser's step at `p` is balanced at index `p` and is not trivial.** -/
theorem kneser_balanced_nontrivial {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}
    (K : KneserData B) :
    K.toLegModification.down = K.p ∧ K.toLegModification.up = K.p ∧ K.toLegModification.Balanced ∧
      ¬ ModTrivial K.toLegModification := by
  obtain ⟨-, hd, hu, hb, -⟩ := K.kneser_shtuka
  refine ⟨hd, hu, hb, fun ht => ?_⟩
  have h1 := down_of_trivial _ ht
  rw [hd] at h1
  exact K.hp.one_lt.ne' h1

/-- **The eigenlattice modification is balanced exactly when it is trivial.** -/
theorem eigenMod_balanced_iff_trivial {a S b : ℤ} (hab : a ≠ b) :
    (eigenMod a S b hab).Balanced ↔ ModTrivial (eigenMod a S b hab) := by
  rw [LegModification.balanced_iff, eigenMod_down, eigenMod_up]
  show 1 = eigenIndex a S b ↔ eigenLattice a S b = ⊤
  rw [← index_eigenLattice hab, eq_comm, AddSubgroup.index_eq_one]

/-- The loop's modification never steps down. -/
theorem loopMod_down (ε : ℕ → Bool) (K : ℕ) (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) : (loopMod ε K hne).down = 1 :=
  eigenMod_down hne

/-- **The loop's modification is balanced exactly when it is trivial.** -/
theorem loopMod_balanced_iff_trivial (ε : ℕ → Bool) (K : ℕ) (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) :
    (loopMod ε K hne).Balanced ↔ ModTrivial (loopMod ε K hne) :=
  eigenMod_balanced_iff_trivial hne

/-- **It never has the indices of a Kneser step.** -/
theorem loopMod_down_ne_kneser (ε : ℕ → Bool) (K : ℕ) (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) {V : Type*}
    [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} (Kn : KneserData B) :
    (loopMod ε K hne).down ≠ Kn.toLegModification.down := by
  rw [loopMod_down, (kneser_balanced_nontrivial Kn).1]
  exact Kn.hp.one_lt.ne

/-- **A pattern carries a whole-number cycle exactly when its modification is trivial.** -/
theorem cycle_iff_trivial (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ModTrivial (loopMod ε K (three_pow_ne_two_pow_of_lt hlt)) := by
  rw [cycle_iff_balanced ε hlt, loopMod_balanced_iff_trivial]

/-- **Side by side**: a Kneser step is balanced at index `p` and changes the lattice; a loop's modification never steps down,
and is balanced only when it changes nothing. -/
theorem kneser_vs_loop {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} (Kn : KneserData B)
    (ε : ℕ → Bool) (K : ℕ) (hne : (3 : ℤ) ^ patOdd ε K ≠ 2 ^ K) :
    (Kn.toLegModification.Balanced ∧ Kn.toLegModification.down = Kn.p ∧ Kn.toLegModification.up = Kn.p ∧
        ¬ ModTrivial Kn.toLegModification) ∧
      ((loopMod ε K hne).down = 1 ∧ ((loopMod ε K hne).Balanced ↔ ModTrivial (loopMod ε K hne))) := by
  obtain ⟨hd, hu, hb, ht⟩ := kneser_balanced_nontrivial Kn
  exact ⟨⟨hb, hd, hu, ht⟩, loopMod_down ε K hne, loopMod_balanced_iff_trivial ε K hne⟩

end RH.Collatz
