import Vendor.Whole.Nov20.GoldenRungs.GoldenRungs
import Vendor.Whole.Nov18.H4Fold.H4Fold
import Vendor.Whole.Nov17.YmGapNewer.E8Block

/-!
# `a² + ab − b²`: the golden rungs, the fold of `E₈`, and ym_gap's block

Three definitions of the norm of `ℤ[φ]`, and no file named two of them:
* `RH.GoldenRungs.normForm` (`Vendor/Whole/Nov20/GoldenRungs/GoldenRungs.lean`): what the step by `φ` keeps up to sign on `ℤ[φ]`.
* `RH.Connect.H4Fold.normZ` (`Vendor/Whole/Nov18/H4Fold/H4Fold.lean`): the norms of the five values `ν` that the reduced norm takes on
  the second shell of `E₈`, which it takes `120 · (1, 5, 6, 5, 1)` times (`shell2_split`).
* `YangMills.E8Block.Ico.N` (`Vendor/Whole/Nov17/YmGapNewer/E8Block.lean`): the field norm of the reduced norm of a quaternion over
  `ℤ[φ]`, kept by the block's step `up`.

**The same object**: `normForm_eq_normZ` (`rfl`), `N_eq_normForm`.

**From the sides together.**
* **`nr_up`**: ym_gap's step up a level is two golden rungs: the reduced norm `(A, B)` goes to `mulPhiZ (mulPhiZ (A, B))`; so
  `par_iterate`: after `n` levels the long length is multiplied by `φ^{2n}`, from `GoldenRungs.iterate_mulPhiZ`.
* **`card_nr_up`**: in any set of quaternions over `ℤ[φ]` closed under the step and its inverse, `ν` and `φ^{2n} ν` are taken equally
  often.
* `shell2_ladder`: of the five values of `H4Fold`, the first and the last are three levels apart and the second and the fourth are one
  level apart; the middle one has norm `5`, by itself. That is the symmetry of `1, 5, 6, 5, 1`. **What is not proved**: that the
  icosians of `H4Fold` (its `foldZ`) are such a set in the coordinates of `E8Block`; the symmetry is explained for sets closed under the
  step, and the two carriers are not identified here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

open RH.GoldenRungs GoldenIcosian YangMills.E8Block

/-! ## The same object -/

theorem normForm_eq_normZ : normForm = RH.Connect.H4Fold.normZ := rfl

/-- The reduced norm `A + Bφ` of a quaternion over `ℤ[φ]`, as a point of `ℤ[φ]`. -/
def nr (x : Ico) : Z2 := (Ico.A x, Ico.B x)

/-- **ym_gap's field norm is the norm form of the reduced norm.** -/
theorem N_eq_normForm (x : Ico) : Ico.N x = normForm (nr x) := rfl

/-! ## A level of the block is two rungs -/

/-- **One level up is two golden rungs.** -/
theorem nr_up (x : Ico) : nr (Ico.up x) = mulPhiZ^[2] (nr x) := by
  simp only [nr, Ico.A_up, Ico.B_up, Function.iterate_succ, Function.iterate_zero, Function.comp, id, mulPhiZ]
  exact Prod.ext rfl (by simp only; ring)

theorem nr_up_iterate (n : ℕ) (x : Ico) : nr (Ico.up^[n] x) = mulPhiZ^[2 * n] (nr x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', nr_up, ih, ← Function.iterate_add_apply, show 2 * (n + 1) = 2 + 2 * n by ring]

/-- **After `n` levels** the length in one four-space is multiplied by `φ^{2n}`, in the other by `ψ^{2n}`, and the field norm is
kept. -/
theorem par_iterate (n : ℕ) (x : Ico) :
    Ico.par (Ico.up^[n] x) = Real.goldenRatio ^ (2 * n) * Ico.par x ∧
      Ico.perp (Ico.up^[n] x) = Real.goldenConj ^ (2 * n) * Ico.perp x ∧ Ico.N (Ico.up^[n] x) = Ico.N x := by
  obtain ⟨h1, h2, -, -, h5⟩ := iterate_mulPhiZ (2 * n) (nr x)
  rw [← nr_up_iterate] at h1 h2 h5
  refine ⟨h1, h2, ?_⟩
  rw [N_eq_normForm, h5, pow_mul, neg_one_sq, one_pow, one_mul, N_eq_normForm]

theorem mulPhiZ_injective : Function.Injective mulPhiZ := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [mulPhiZ, Prod.mk.injEq] at h
  exact Prod.ext (by simp only; omega) h.1

/-- **`ν` and `φ^{2n} ν` are reduced norms equally often**, in any set closed under the step and its inverse. -/
theorem card_nr_up (L : Set Ico) (hL : ∀ x, x ∈ L ↔ Ico.up x ∈ L) (n : ℕ) (z : Z2) :
    Nat.card {x // x ∈ L ∧ nr x = z} = Nat.card {x // x ∈ L ∧ nr x = mulPhiZ^[2 * n] z} := by
  have hup : Function.Bijective Ico.up := ⟨Function.LeftInverse.injective Ico.down_up, Function.RightInverse.surjective Ico.up_down⟩
  have hLn : ∀ x, x ∈ L ↔ Ico.up^[n] x ∈ L := by
    induction n with
    | zero => exact fun x => Iff.rfl
    | succ n ih => exact fun x => by rw [Function.iterate_succ_apply', ← hL]; exact ih x
  refine Nat.card_congr ((Equiv.ofBijective _ (hup.iterate n)).subtypeEquiv fun x => ?_)
  rw [Equiv.ofBijective_apply, ← hLn, nr_up_iterate, (mulPhiZ_injective.iterate (2 * n)).eq_iff]

/-- **The five values on the second shell of `E₈` are three ladders**: `φ⁻²` and `3φ + 2 = φ⁴` are three levels apart, `2` and `2φ + 2`
one level, and `φ + 2`, of norm `5`, stands alone. -/
theorem shell2_ladder :
    RH.Connect.H4Fold.shell2Nu 4 = mulPhiZ^[2 * 3] (RH.Connect.H4Fold.shell2Nu 0) ∧
      RH.Connect.H4Fold.shell2Nu 3 = mulPhiZ^[2 * 1] (RH.Connect.H4Fold.shell2Nu 1) ∧
      (![1, 5, 6, 5, 1] : Fin 5 → ℕ) 4 = (![1, 5, 6, 5, 1] : Fin 5 → ℕ) 0 ∧
      (![1, 5, 6, 5, 1] : Fin 5 → ℕ) 3 = (![1, 5, 6, 5, 1] : Fin 5 → ℕ) 1 := by
  decide

/-- The counts of the ladder, in any set closed under the step. -/
theorem shell2_counts (L : Set Ico) (hL : ∀ x, x ∈ L ↔ Ico.up x ∈ L) :
    Nat.card {x // x ∈ L ∧ nr x = RH.Connect.H4Fold.shell2Nu 0} = Nat.card {x // x ∈ L ∧ nr x = RH.Connect.H4Fold.shell2Nu 4} ∧
      Nat.card {x // x ∈ L ∧ nr x = RH.Connect.H4Fold.shell2Nu 1} = Nat.card {x // x ∈ L ∧ nr x = RH.Connect.H4Fold.shell2Nu 3} := by
  rw [shell2_ladder.1, shell2_ladder.2.1]
  exact ⟨card_nr_up L hL 3 _, card_nr_up L hL 1 _⟩

end RH.TwinObjects

#print axioms RH.TwinObjects.normForm_eq_normZ
#print axioms RH.TwinObjects.N_eq_normForm
#print axioms RH.TwinObjects.nr_up
#print axioms RH.TwinObjects.par_iterate
#print axioms RH.TwinObjects.card_nr_up
#print axioms RH.TwinObjects.shell2_ladder
#print axioms RH.TwinObjects.shell2_counts
