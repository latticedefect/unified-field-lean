import Vendor.Whole.Dec30.TwinLink.KuznetsovTerms

/-!
# Chirality in the twin chain: the two hands of the pentagram middle, which twin splits, and what Kuznetsov cannot see

Tom, 2026-12-30: "what if chiral?", "wire the chirality into the twin chain".

A twin middle past 6 sits at the pentagram turn `C¹² = x ↦ ζ² x`, at its mirror `C¹⁸ = x ↦ ζ³ x`, or at the identity (join 508). The mirror
is the conjugate fifth unit: `ζ³ = ζ̄²`, and the two turns are inverse (`mirror_turn`). Reflecting the middle, `K ↦ −K mod 30`, swaps the two
hands and swaps the lower and upper twin.

* **What sees the hand: splitting in `ℤ[φ]`** (`twin_hand`). At `C¹²` the lower twin splits and the upper is inert (`(11, 13)`); at the mirror
  `C¹⁸` the lower twin is inert and the upper splits (`(17, 19)`); at the identity both split (`(29, 31)`). So the twin chain's icosian count
  `120 K²` (join 452) holds at the lower twin on one hand and at the identity, and at the upper twin on the other hand, where the lower twin's
  count is `120 (p² + 1)` instead. The tree knew that one twin always splits (`twin_has_split`); the hand says which.
* **What does not: Kuznetsov's terms** (`kuznetsov_mirror_blind`). On both hands the Kloosterman weights are the same (`S(·; 2) = 1`,
  `S(·; 3) = 2`, `S(·; 5) = 2/φ`), and the phase reaches the sixth turn and never a Coxeter turn.
* **The ladder is chiral** (`ladder_one_hand`): its twin rungs sit only at `C¹²` or the identity, so their lower twins always split and carry
  `120 K²`.

**What was there**, used by name: `twin_square_counts`, `inert_twin`, `twin_has_split`, `icoSet` (join 452); `twin_middle_coxeter`,
`rung_middle_class`, `PentagramMiddle`, `ReverseMiddle`, `IdentityMiddle` (join 508); `kloost_two`, `kloost_three`,
`kloost_five_pentagram`, `root_mem_powers_iff`, `root_pow_div` (joins 512, 514); `zeta5_pow_five`, `zeta5_fifth` (join 470);
`GoldenIcosian.R_conj_vendored`, `Uset_normSq_vendored`; `wave_twin_link`.

* **`mirror_turn`**: `ζ³ = ζ̄²` and `ζ² · ζ³ = 1`.
* **`twin_hand`**, **`kuznetsov_mirror_blind`**, **`ladder_one_hand`**, **`chiral_twin_chain`**.

**Triviality check.** `twin_hand` is residue arithmetic mod 30 and 5 with the tree's counts; `kuznetsov_mirror_blind` reads join 514's values
on the two hands. The content is the split: the Coxeter middle's hand decides which twin the pentagon picks, and Kuznetsov's terms are blind to
it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil
open RH.BilliardBound (HeckeRec HeckeWave)

attribute [-instance] Classical.decEq Classical.propDecidable

local notation "φ" => goldenRatio

/-- **The mirror hand is the conjugate fifth unit**: `ζ³ = ζ̄²`, and the pentagram turn and its mirror are inverse, `ζ² ζ³ = 1`. -/
theorem mirror_turn : R φ zeta5 ^ 3 = star (R φ zeta5) ^ 2 ∧ R φ zeta5 ^ 2 * R φ zeta5 ^ 3 = 1 := by
  have hu : R φ zeta5 ∈ Uset φ := ⟨zeta5, (List.mem_filter.1 zeta5_fifth).1, rfl⟩
  have hn := Uset_normSq_vendored _ Real.goldenRatio_sq _ hu
  have h1 : star (R φ zeta5) * R φ zeta5 = 1 := by rw [Quaternion.star_mul_self, hn]; simp
  have h5 := zeta5_pow_five
  refine ⟨?_, by rw [← pow_add]; exact h5⟩
  calc R φ zeta5 ^ 3 = (star (R φ zeta5) * R φ zeta5) * R φ zeta5 ^ 3 := by rw [h1, one_mul]
    _ = star (R φ zeta5) * R φ zeta5 ^ 4 := by noncomm_ring
    _ = star (R φ zeta5) * ((star (R φ zeta5) * R φ zeta5) * R φ zeta5 ^ 4) := by rw [h1, one_mul]
    _ = star (R φ zeta5) ^ 2 * R φ zeta5 ^ 5 := by noncomm_ring
    _ = star (R φ zeta5) ^ 2 := by rw [h5, mul_one]

/-- `q` splits in `ℤ[φ]`: `q ≡ ±1 (mod 5)` (the hypothesis of `twin_square_counts`, `RH.GoldenLadder.split_count`). -/
def Splits (q : ℕ) : Prop := q % 5 = 1 ∨ q % 5 = 4

/-- `q` stays prime in `ℤ[φ]`: `q ≡ ±2 (mod 5)` (the hypothesis of `inert_twin`, `RH.IcosianPrimes.inert_count`). -/
def Inert (q : ℕ) : Prop := q % 5 = 2 ∨ q % 5 = 3

/-- **The hand of the middle decides which twin splits.** At the pentagram turn the lower twin splits and carries the twin square, the upper
is inert; at the mirror the lower twin is inert (`120 (p² + 1)`) and the upper splits; at the identity both split. -/
theorem twin_hand {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h7 : 7 ≤ p) :
    ((p + 1) % 30 = 12 ∧ PentagramMiddle (p + 1) ∧ Splits p ∧ Inert (p + 2) ∧
      (icoSet p).ncard = 120 * (p * (p + 2) + 1) ∧ (icoSet ((p + 2 : ℕ) : ℝ)).ncard = 120 * ((p + 2) ^ 2 + 1)) ∨
    ((p + 1) % 30 = 18 ∧ ReverseMiddle (p + 1) ∧ Inert p ∧ Splits (p + 2) ∧
      (icoSet p).ncard = 120 * (p ^ 2 + 1) ∧ (icoSet ((p + 2 : ℕ) : ℝ)).ncard = 120 * ((p + 2) * (p + 2 + 2) + 1)) ∨
    ((p + 1) % 30 = 0 ∧ IdentityMiddle (p + 1) ∧ Splits p ∧ Splits (p + 2) ∧
      (icoSet p).ncard = 120 * (p * (p + 2) + 1) ∧ (icoSet ((p + 2 : ℕ) : ℝ)).ncard = 120 * ((p + 2) * (p + 2 + 2) + 1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (p + 2).Prime := ⟨hq⟩
  have hp2 : p ≠ 2 := by omega
  have hq2 : p + 2 ≠ 2 := by omega
  rcases twin_middle_coxeter hp hq h7 with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
  · have s1 : Splits p := by unfold Splits; omega
    have i2 : Inert (p + 2) := by unfold Inert; omega
    exact Or.inl ⟨h, hm, s1, i2, (twin_square_counts p s1).1, (inert_twin (p + 2) hq2 i2).1⟩
  · have i1 : Inert p := by unfold Inert; omega
    have s2 : Splits (p + 2) := by unfold Splits; omega
    exact Or.inr (Or.inl ⟨h, hm, i1, s2, (inert_twin p hp2 i1).1, (twin_square_counts (p + 2) s2).1⟩)
  · have s1 : Splits p := by unfold Splits; omega
    have s2 : Splits (p + 2) := by unfold Splits; omega
    exact Or.inr (Or.inr ⟨h, hm, s1, s2, (twin_square_counts p s1).1, (twin_square_counts (p + 2) s2).1⟩)

/-- **Kuznetsov's terms are blind to the hand**: two twin pairs on opposite hands have the same Kloosterman weights at 2, 3 and 5, and their
phases reach the sixth turn and no Coxeter turn alike. -/
theorem kuznetsov_mirror_blind {p p' : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h7 : 7 ≤ p) (hp' : p'.Prime)
    (hq' : (p' + 2).Prime) (h7' : 7 ≤ p') (h12 : (p + 1) % 30 = 12) (h18 : (p' + 1) % 30 = 18) :
    kloosterman (p : ZMod 2) ((p + 2 : ℕ) : ZMod 2) = kloosterman (p' : ZMod 2) ((p' + 2 : ℕ) : ZMod 2) ∧
    kloosterman (p : ZMod 3) ((p + 2 : ℕ) : ZMod 3) = kloosterman (p' : ZMod 3) ((p' + 2 : ℕ) : ZMod 3) ∧
    kloosterman (p : ZMod 5) ((p + 2 : ℕ) : ZMod 5) = kloosterman (p' : ZMod 5) ((p' + 2 : ℕ) : ZMod 5) ∧
    Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 6) = Complex.exp (2 * ↑π * Complex.I / ((6 : ℕ) : ℂ)) ∧
    Complex.exp (2 * ↑π * Complex.I / ((p' + 1 : ℕ) : ℂ)) ^ ((p' + 1) / 6) = Complex.exp (2 * ↑π * Complex.I / ((6 : ℕ) : ℂ)) ∧
    (¬ ∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) ∧
    (¬ ∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p' + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) := by
  have hK : p + 1 ≠ 0 := by omega
  have hK' : p' + 1 ≠ 0 := by omega
  have o1 : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have o2 : p' % 2 = 1 := Nat.odd_iff.1 (hp'.odd_of_ne_two (by omega))
  refine ⟨by rw [kloost_two o1, kloost_two o2], by rw [kloost_three (by omega), kloost_three (by omega)],
    by rw [kloost_five_pentagram (by omega), kloost_five_pentagram (by omega)], root_pow_div (by norm_num) (by omega) hK,
    root_pow_div (by norm_num) (by omega) hK', fun hn => ?_, fun hn => ?_⟩
  · have := (root_mem_powers_iff (by norm_num) hK).1 hn; omega
  · have := (root_mem_powers_iff (by norm_num) hK').1 hn; omega

/-- **The golden ladder is chiral**: a twin rung sits at the pentagram turn or the identity, never the mirror, so its lower twin splits and
carries the twin square `120 K²`. -/
theorem ladder_one_hand {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hq : (p + 2).Prime) (hL : lucas m = p) :
    (p + 1) % 30 ≠ 18 ∧ Splits p ∧ (icoSet p).ncard = 120 * (p * (p + 2) + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hs : Splits p := by
    unfold Splits
    rcases rung_middle_class hm hp hq hL with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  exact ⟨rung_not_reverse hm hp hq hL, hs, (twin_square_counts p hs).1⟩

/-- **Chirality in the twin chain.** -/
theorem chiral_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    -- the two hands are mirror images: the conjugate fifth unit, inverse turns
    (R φ zeta5 ^ 3 = star (R φ zeta5) ^ 2 ∧ R φ zeta5 ^ 2 * R φ zeta5 ^ 3 = 1) ∧
    -- the hand decides which twin splits
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 7 ≤ p →
      ((p + 1) % 30 = 12 ∧ PentagramMiddle (p + 1) ∧ Splits p ∧ Inert (p + 2)) ∨
      ((p + 1) % 30 = 18 ∧ ReverseMiddle (p + 1) ∧ Inert p ∧ Splits (p + 2)) ∨
      ((p + 1) % 30 = 0 ∧ IdentityMiddle (p + 1) ∧ Splits p ∧ Splits (p + 2))) ∧
    -- Kuznetsov's weights are the same on both hands
    (∀ p p' : ℕ, p.Prime → (p + 2).Prime → 7 ≤ p → p'.Prime → (p' + 2).Prime → 7 ≤ p' →
      (p + 1) % 30 = 12 → (p' + 1) % 30 = 18 →
      kloosterman (p : ZMod 5) ((p + 2 : ℕ) : ZMod 5) = kloosterman (p' : ZMod 5) ((p' + 2 : ℕ) : ZMod 5) ∧
      kloosterman (p : ZMod 3) ((p + 2 : ℕ) : ZMod 3) = kloosterman (p' : ZMod 3) ((p' + 2 : ℕ) : ZMod 3)) ∧
    -- the ladder is on one hand
    (∀ m p : ℕ, Odd m → p.Prime → (p + 2).Prime → lucas m = p →
      (p + 1) % 30 ≠ 18 ∧ Splits p ∧ (icoSet p).ncard = 120 * (p * (p + 2) + 1)) ∧
    -- the first examples of each hand
    ((11 + 1) % 30 = 12 ∧ (17 + 1) % 30 = 18 ∧ (29 + 1) % 30 = 0) := by
  refine ⟨wave_twin_link hw, mirror_turn, fun p hp hq h7 => ?_, fun p p' hp hq h7 hp' hq' h7' h12 h18 => ?_,
    fun m p hm hp hq hL => ladder_one_hand hm hp hq hL, by norm_num⟩
  · rcases twin_hand hp hq h7 with ⟨h, hm, a, b, -, -⟩ | ⟨h, hm, a, b, -, -⟩ | ⟨h, hm, a, b, -, -⟩
    · exact Or.inl ⟨h, hm, a, b⟩
    · exact Or.inr (Or.inl ⟨h, hm, a, b⟩)
    · exact Or.inr (Or.inr ⟨h, hm, a, b⟩)
  · obtain ⟨-, h3, h5, -⟩ := kuznetsov_mirror_blind hp hq h7 hp' hq' h7' h12 h18
    exact ⟨h5, h3⟩

end RH.TwinLink
