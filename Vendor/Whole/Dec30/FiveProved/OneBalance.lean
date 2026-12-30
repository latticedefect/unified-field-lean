import Vendor.Whole.Dec12.OpenaiErh.OneSitePrice
import Vendor.Whole.Dec20.BsdRank.QuotientShtuka
import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDProof

/-!
# One balance: the closing steps of the zeros, the rank, abc and Beal on one object

Tom, 2026-12-30: "have you read the storyboard all of this shit is connecting math and physics is unifieying", "dude applying it to
the lean". The storyboard's III.13 (`scripts/explainer/STORYBOARD_3B1B.md`, "One mechanism?") says: "the closing step of OpenAI's
proofs for zeros (extended Riemann hypothesis), abc, Beal and the rank is written in the project as the balance of degrees of a
lattice changed at finitely many places; no single theorem has them all as instances", and lists `degChange_eq_sum`, `balanced_iff`,
`total_drop_le`, `frey_szpiro_legs`, `flagMod_degChange`, `quotMod_degChange_eq_sum`. This file is that single theorem.

**The object.** A lattice changed at finitely many places, `RH.AbsoluteShtuka.LegModification`: `L`, `L'`, `M = L ⊓ L'`, the steps
down `[L : M]` and up `[L' : M]` supported at the legs, and the change of degree `log [L' : M] − log [L : M]`
(`LegModification.degChange`). Its balance: the change is the sum of the local changes over the legs (`degChange_eq_sum`), zero
exactly when every leg balances (`balanced_iff_degChange`).

**The five closing steps on it** (`one_balance`):
* **the zeros** (OpenAI's extended Riemann hypothesis, its product formula as a price bound, `RH.OpenAIERH.Tensor.total_drop_le`):
  the total price drop of the one-site tensor `Z` over any primes is at most minus the change of degree of the quotient
  modification at the modulus `|Z|` (`erh_drop_le_degChange`, from `quotMod_degChange`: that change is `−log N`);
* **the rank's savings** (OpenAI's rank proof, its sum of savings `k log p` over common quotients, `RH.BsdRank.quotMod`): the change
  of degree of the quotient modification at `N` is the sum over its legs of `−v_p(N) log p` (`quotMod_degChange_eq_sum`);
* **the rank** (BSD's rank statement, compiled): the order of `L(E, s)` at `1` is the rank of `E(ℚ)` for every elliptic curve over
  `ℚ` (`RH.DensityFunctional.order_curveL_eq_finrank`);
* **abc** (Szpiro on the Frey modification `Δℤ ⊆ ℤ` of `A + B = C`): its change of degree is at most `(6 + ε) Σ_legs log p + log K`
  (`RH.AbsoluteShtuka.frey_szpiro_legs`);
* **Beal** (OpenAI's Beal, compiled): a perfect-power triple would put the Frey modification on or above Szpiro's line, change of
  degree at least `6 Σ_legs log p`, and no coprime such triple exists; the Frey chain closes (`RH.BealBridge.beal_on_shtuka`).

**What is one and what is not.** One object and one balance carry all five: three are bounds on its change of degree (the zeros from
above by `−degChange`, abc from above, Beal from below), one is its product formula (the savings), and the rank statement is the
order of vanishing that those savings count in OpenAI's proof. What is new here is the zeros' bound written as a change of degree
(`erh_drop_le_degChange`) and the five in one statement. They are not one inequality: abc and Beal are the two sides of Szpiro's line
on the same Frey modification, and the zeros' bound is on a different modification, the quotient at `|Z|`, the same one the rank's
savings use. Alpöge's proofs end on the same kind of balance and are not written here (the big picture's §3.3).
-/

set_option autoImplicit false

noncomputable section

namespace RH.FiveProved

open RH.AbsoluteShtuka RH.BsdRank RH.OpenAIERH.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
  OAI.NumberTheory.Transcendence.Tensor

/-- The quotient modification at `N` changes the degree by `−log N`. -/
theorem quotMod_degChange {N : ℕ} (hN : 0 < N) : (quotMod hN).degChange = -Real.log N := by
  rw [LegModification.degChange, quotMod_up hN, quotMod_down hN]
  simp

/-- **The zeros' closing step as a change of degree**: over any finite set of primes, the total `p`-adic price drop of the one-site
tensor `Z ≠ 0` is at most minus the change of degree of the quotient modification at `|Z|`. -/
theorem erh_drop_le_degChange {S : Type} {Z : ℤ} (hZ : Z ≠ 0) (T : Finset Nat.Primes)
    (P : ∀ p : Nat.Primes, FlexPrice S (@Rat.AbsoluteValue.padic p.1 ⟨p.2⟩)) :
    ∑ p ∈ T, ((P p).real (oneSite S) (scalar 1) - (P p).real (oneSite S) (scalar Z)) ≤
      -(quotMod (Int.natAbs_pos.2 hZ)).degChange := by
  rw [quotMod_degChange, neg_neg]
  have h : ((Z.natAbs : ℕ) : ℝ) = |(Z : ℝ)| := by simp
  rw [h]
  exact total_drop_le hZ T P

/-- **One balance.** The change of degree of a lattice changed at finitely many places is the sum of its local changes and is zero
exactly when it is balanced; and on that object: the zeros' total price drop is at most minus the change of degree of the quotient
modification at `|Z|`; the rank proof's savings are the quotient modification's local changes; the order of `L(E, s)` at `1` is the
rank; abc bounds the Frey modification's change of degree by Szpiro's line from above; Beal puts perfect powers on it from below and
excludes them. -/
theorem one_balance :
    (∀ {V : Type} [AddCommGroup V] (E : LegModification V),
      E.degChange = ∑ p ∈ E.legs, E.localChange p ∧ (E.Balanced ↔ E.degChange = 0)) ∧
    (∀ {S : Type} {Z : ℤ} (hZ : Z ≠ 0) (T : Finset Nat.Primes)
        (P : ∀ p : Nat.Primes, FlexPrice S (@Rat.AbsoluteValue.padic p.1 ⟨p.2⟩)),
      ∑ p ∈ T, ((P p).real (oneSite S) (scalar 1) - (P p).real (oneSite S) (scalar Z)) ≤
        -(quotMod (Int.natAbs_pos.2 hZ)).degChange) ∧
    type_of% (@quotMod_degChange_eq_sum) ∧
    type_of% (@RH.DensityFunctional.order_curveL_eq_finrank) ∧
    type_of% (@frey_szpiro_legs) ∧
    type_of% RH.BealBridge.beal_on_shtuka :=
  ⟨fun E => ⟨E.degChange_eq_sum, E.balanced_iff_degChange⟩, fun hZ T P => erh_drop_le_degChange hZ T P,
    @quotMod_degChange_eq_sum, @RH.DensityFunctional.order_curveL_eq_finrank, @frey_szpiro_legs,
    RH.BealBridge.beal_on_shtuka⟩

end RH.FiveProved

end
