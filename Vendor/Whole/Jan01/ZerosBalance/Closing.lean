import Vendor.Whole.Dec31.MeetIntegers.IntegerLegs
import Vendor.Whole.Dec30.FiveProved.OneBalance
import Vendor.Whole.Dec14.BealBridge.BealBridge

/-!
# The four closing steps as one inequality on one object

Tom, 2027-01-02: item 1 of `dag/plans/2027-01-02_balance_open_items_todo.md` ("one statement for the four closing steps").

**The object.** A modification `E` of `ℤⁿ` (`RH.AbsoluteShtuka.LegModification (Fin n → ℤ)`, `L` of finite index), read at
`∞` by `RH.MeetIntegers.IntegerLegs.realLat`. **Two numbers on it**: the Arakelov change
`Δ(E) = arDeg(L' ⊗ ℝ) − arDeg(L ⊗ ℝ)` (`arakelov`) and the leg height `ρ(E) = Σ_{p ∈ legs} log p` (`legHeight`).

**`closing_steps`**:

* (balance) `Δ(E) = Σ_{p ∈ legs} localChange_p(E)`: the product formula, for every such `E`;
* (zeros) the total price drop of the one-site tensor `Z ≠ 0` over any finite set of primes is at most `−Δ(quotMod |Z|)`;
* (rank) `Δ(quotMod N) = −Σ_{p ∣ N} v_p(N) log p`, the legs of `quotMod N` being the primes of `N`;
* (Beal, the flag) `Δ(flagMod F p k) = −k · ρ`;
* (Beal, the exclusion) a perfect-power triple would have `6 ρ(frey) ≤ Δ(frey)`, and no coprime one exists;
* (abc) `Δ(frey) ≤ (6 + ε) ρ(frey) + log K` for every coprime `A + B = C`.

The one inequality is the position of `Δ` against `ρ`: abc bounds it by `(6 + ε) ρ` from above, perfect powers would put it at
or above `6 ρ`, the rank and the flag sit exactly on their exponents times `ρ`, and the zeros' drop is bounded by it.

**Triviality check.** Each clause is the tree's theorem (`erh_drop_le_degChange`, `quotMod_degChange_eq_sum`,
`flagMod_degChange`, `freyMod_on_szpiro_line`, `beal_freyMod`, `frey_szpiro_legs`) carried to Arakelov degree by
`degChange_eq_arDeg` (join of 2026-12-31). New is that all six are stated on the one pair `(Δ, ρ)` of the one object.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ZerosBalance.Closing

open RH.AbsoluteShtuka RH.MeetIntegers.IntegerLegs RH.MeetIntegers.ArakelovTime RH.BsdRank RH.OpenAIERH.Tensor
  OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {n : ℕ}

/-- **The Arakelov change** `Δ(E) = arDeg(L' ⊗ ℝ) − arDeg(L ⊗ ℝ)` of a modification of `ℤⁿ`. -/
def arakelov (E : LegModification (Fin n → ℤ)) : ℝ := arDeg (realLat E.L') - arDeg (realLat E.L)

/-- **The leg height** `ρ(E) = Σ_{p ∈ legs} log p`. -/
def legHeight {V : Type*} [AddCommGroup V] (E : LegModification V) : ℝ := ∑ p ∈ E.legs, Real.log p

theorem arakelov_eq (E : LegModification (Fin n → ℤ)) (hL : E.L.index ≠ 0) : arakelov E = E.degChange :=
  degChange_eq_arDeg E hL

theorem index_top_ne_zero : (⊤ : AddSubgroup (Fin n → ℤ)).index ≠ 0 := by
  rw [AddSubgroup.index_top]; exact one_ne_zero

theorem freyZ_degChange (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (h : A + B = C) :
    (freyZ A B C hA hB h).degChange = (freyMod A B C hA hB h).degChange := by
  rw [LegModification.degChange, LegModification.degChange, freyZ, RH.CdBalance.mapLeg_up, RH.CdBalance.mapLeg_down]

theorem legHeight_flag (F : OAI.NumberTheory.Beal.Spectral.Flag) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    legHeight (RH.SpectralShtuka.flagMod F hp k) = Real.log p := by
  rw [legHeight]
  show ∑ q ∈ ({p} : Finset ℕ), Real.log q = _
  rw [Finset.sum_singleton]

theorem legHeight_freyZ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (h : A + B = C) :
    legHeight (freyZ A B C hA hB h) = legHeight (freyMod A B C hA hB h) := rfl

/-- **The four closing steps on one object.** -/
theorem closing_steps :
    -- the balance: `Δ` is the sum of the local changes
    (∀ (n : ℕ) (E : LegModification (Fin n → ℤ)), E.L.index ≠ 0 →
      arakelov E = ∑ p ∈ E.legs, E.localChange p) ∧
    -- the zeros: the price drop of `Z` is at most `−Δ(quotMod |Z|)`
    (∀ {S : Type} {Z : ℤ} (hZ : Z ≠ 0) (T : Finset Nat.Primes)
        (P : ∀ p : Nat.Primes, FlexPrice S (@Rat.AbsoluteValue.padic p.1 ⟨p.2⟩)),
      ∑ p ∈ T, ((P p).real (oneSite S) (scalar 1) - (P p).real (oneSite S) (scalar Z)) ≤
        -arakelov (quotMod (Int.natAbs_pos.2 hZ))) ∧
    -- the rank: `Δ(quotMod N) = −Σ_legs v_p(N) log p`
    (∀ {N : ℕ} (hN : 0 < N),
      arakelov (quotMod hN) = ∑ p ∈ N.primeFactors, -((N.factorization p : ℝ) * Real.log p)) ∧
    -- Beal, the flag: `Δ = −k ρ`
    (∀ (F : OAI.NumberTheory.Beal.Spectral.Flag) {p : ℕ} (hp : p.Prime) (k : ℕ),
      arakelov (RH.SpectralShtuka.flagMod F hp k) = -(k * legHeight (RH.SpectralShtuka.flagMod F hp k))) ∧
    -- Beal, the exclusion: perfect powers would put `Δ` at or above `6 ρ`, and there are none
    (∀ {A B C x y z i j k : ℕ} (hA : 0 < A) (hB : 0 < B) (h : A + B = C), 3 ≤ i → 3 ≤ j → 3 ≤ k →
      A = x ^ i → B = y ^ j → C = z ^ k → 6 * legHeight (freyZ A B C hA hB h) ≤ arakelov (freyZ A B C hA hB h)) ∧
    (∀ {A B C x y z i j k : ℕ}, 0 < A → 0 < B → A + B = C → Nat.Coprime A B → 3 ≤ i → 3 ≤ j → 3 ≤ k →
      A = x ^ i → B = y ^ j → C = z ^ k → False) ∧
    -- abc: `Δ ≤ (6 + ε) ρ + log K`
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B), Nat.Coprime A B → ∀ (h : A + B = C),
      arakelov (freyZ A B C hA hB h) ≤ (6 + ε) * legHeight (freyZ A B C hA hB h) + Real.log K) := by
  refine ⟨fun n E hL => by rw [arakelov, degChange_eq_arDeg E hL, E.degChange_eq_sum], fun hZ T P => ?_, fun hN => ?_,
    fun F p hp k => ?_, @fun A B C x y z i j k hA hB h hi hj hk hxA hyB hzC => ?_, fun hA hB h hAB hi hj hk hxA hyB hzC =>
      RH.BealBridge.beal_on_shtuka.2.1 hA hB h hAB hi hj hk hxA hyB hzC, fun ε hε => ?_⟩
  · have e := degChange_eq_arDeg (quotMod (Int.natAbs_pos.2 hZ)) (by
      show (⊤ : AddSubgroup (Fin 2 → ℤ)).index ≠ 0
      rw [AddSubgroup.index_top]; exact one_ne_zero)
    rw [arakelov, e]
    exact RH.FiveProved.erh_drop_le_degChange hZ T P
  · exact quot_arakelov hN
  · rw [legHeight_flag]
    exact flag_arakelov F hp k
  · have e := degChange_eq_arDeg (freyZ A B C hA hB h) (freyZ_index A B C hA hB h)
    rw [arakelov, e, freyZ_degChange, legHeight_freyZ, legHeight]
    exact RH.BealBridge.beal_on_shtuka.1 hA hB h hi hj hk hxA hyB hzC
  · obtain ⟨K, hK, hb⟩ := frey_szpiro_legs ε hε
    refine ⟨K, hK, fun A B C hA hB hAB h => ?_⟩
    have e := degChange_eq_arDeg (freyZ A B C hA hB h) (freyZ_index A B C hA hB h)
    rw [arakelov, e, freyZ_degChange, legHeight_freyZ, legHeight]
    exact hb A B C hA hB hAB h

end RH.ZerosBalance.Closing
