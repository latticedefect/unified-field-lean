import Vendor.Whole.Dec30.TwinLink.BetweenChain
import Vendor.Whole.Dec30.TwinLink.CoxeterMiddles

/-!
# The twin rungs of the golden ladder and their Coxeter middles

Tom, 2026-12-30: "wire the twin rungs to their Coxeter middles".

A twin rung is an odd rung `m` whose Lucas number `p = L_m` is a lower twin; it sits at `m ≡ 5` or `7 (mod 8)` (join 461), and its middle
`K = p + 1` is `L_k L_{k+1}` or `5 F_k F_{k+1}` (join 465). Read as a power of E8's Coxeter element:

* at `m ≡ 5 (mod 8)`, `L_m ≡ 1 (mod 5)`, so `K ≡ 12 (mod 30)` and `C^K = C¹²`, the pentagram turn `x ↦ ζ² x`;
* at `m ≡ 7 (mod 8)`, `L_m ≡ 4 (mod 5)`, so `K ≡ 0 (mod 30)` and `C^K = 1`: the factor 5 of `5 F_k F_{k+1}` with the 6 of every twin middle
  makes `K` a multiple of the Coxeter number.

A general twin middle can also be `18 (mod 30)`, `C¹⁸ = x ↦ ζ³ x`, the pentagram turn back (`(17, 19)`, `(107, 109)`); on the golden ladder it
never is, because `L_m ≡ 2 (mod 5)` only at `m ≡ 0 (mod 4)`. So the ladder's twin rungs straddle the pentagram turn or the identity of E8's
Coxeter element and nothing else: rung 5 `(11, 13)` at `C¹²`, rung 7 `(29, 31)` at `C³⁰ = 1`, rung 13 `(521, 523)` at `C⁵²² = C¹²`.

**What was there**, used by name: `twin_rung_mod_eight`, `lucas_mod_three`, `lucas_twin_rungs` (join 461); `twin_rung_middle`, `ladder_phases`,
`rung_seven_coxeter` (join 465); `RH.GoldenLadder.lucas_add_two`; `twin_middle_turn` (join 497); `PentagramMiddle`, `ReverseMiddle`,
`IdentityMiddle`, `pentagram_middle_of`, `reverse_middle_of`, `identity_middle_of` (`CoxeterMiddles.lean`); `wave_twin_link` (join 436).

* `lucas_period_five`, `lucas_mod_five`: the Lucas numbers have period 4 modulo 5 (`2, 1, 3, 4`).
* **`rung_middle_class`**: a twin rung has `m ≡ 5 (mod 8)` and `K ≡ 12 (mod 30)`, or `m ≡ 7 (mod 8)` and `K ≡ 0 (mod 30)`.
* **`rung_coxeter_middle`**: so `C^K` is the pentagram turn at the first family and the identity at the second.
* **`twin_middle_coxeter`**: every twin middle past 6 is a pentagram turn, its reverse, or the identity; **`rung_not_reverse`**: no twin rung
  is at the reverse.
* **`rung_coxeter_chain`**: for every table wave, the twin link with these, the rungs 5, 7, 13 at `C¹²`, `1`, `C¹²`, and their middles as
  products (`12 = L₂ L₃`, `30 = 5 F₃ F₄`, `522 = L₆ L₇`).

**What it teaches.** The two families of twin rungs that join 461 found by the Lucas numbers modulo 3 are the two Coxeter middles. The
first family's middle is the pentagram turn of E8's Coxeter element, the thin rhomb's 144° (rungs 5, 13, …); the second family's middle is a
whole number of Coxeter cycles, the identity (rung 7 with `K = 30`, one cycle; further rungs with `K` a multiple of 30). Join 465's product
forms say the same thing in Fibonacci language: `5 F_k F_{k+1}` carries the factor 5 that closes the cycle. The golden ladder never reaches
the reverse pentagram turn, though other twin pairs do.

**Triviality check.** `rung_middle_class` combines the Lucas periods modulo 3 and 5 with the parity of `p`; the middles are `C³⁰ = 1` and the
readings of joins 472, 497. The content is the identification of the ladder's two families with the pentagram turn and the identity, and the
absence of the reverse class on the ladder.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)

attribute [-instance] Classical.decEq Classical.propDecidable

local notation "φ" => goldenRatio

/-- **The Lucas numbers have period 4 modulo 5**: `2, 1, 3, 4`. -/
theorem lucas_period_five (n : ℕ) : lucas (n + 4) % 5 = lucas n % 5 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h1 h2 =>
    have e1 : lucas (n + 2 + 4) = lucas (n + 1 + 4) + lucas (n + 4) := by
      rw [show n + 2 + 4 = (n + 4) + 2 by ring, RH.GoldenLadder.lucas_add_two, show n + 4 + 1 = n + 1 + 4 by ring]
    have e2 : lucas (n + 2) = lucas (n + 1) + lucas n := RH.GoldenLadder.lucas_add_two n
    omega

theorem lucas_mod_five (m : ℕ) : lucas m % 5 = lucas (m % 4) % 5 := by
  have key : ∀ q r : ℕ, lucas (r + 4 * q) % 5 = lucas r % 5 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [show r + 4 * (q + 1) = (r + 4 * q) + 4 by ring, lucas_period_five, ih]
  conv_lhs => rw [← Nat.mod_add_div m 4]
  exact key _ _

/-- **The two families of twin rungs are the two Coxeter middles**: `m ≡ 5 (mod 8)` with `K ≡ 12 (mod 30)`, or `m ≡ 7 (mod 8)` with
`K ≡ 0 (mod 30)`. -/
theorem rung_middle_class {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hq : (p + 2).Prime) (hL : lucas m = p) :
    (m % 8 = 5 ∧ (p + 1) % 30 = 12) ∨ (m % 8 = 7 ∧ (p + 1) % 30 = 0) := by
  have h8 := twin_rung_mod_eight hm hp hq hL
  have h3 := lucas_mod_three m
  have h5 := lucas_mod_five m
  rw [hL] at h3 h5
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hq
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  rcases h8 with h | h
  · left
    refine ⟨h, ?_⟩
    rw [h, show lucas 5 = 11 by decide] at h3
    rw [show m % 4 = 1 by omega, show lucas 1 = 1 by decide] at h5
    omega
  · right
    refine ⟨h, ?_⟩
    rw [h, show lucas 7 = 29 by decide] at h3
    rw [show m % 4 = 3 by omega, show lucas 3 = 4 by decide] at h5
    omega

/-- **The Coxeter middle of a twin rung**: the pentagram turn `C¹²` at `m ≡ 5 (mod 8)`, the identity at `m ≡ 7 (mod 8)`. -/
theorem rung_coxeter_middle {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hq : (p + 2).Prime) (hL : lucas m = p) :
    (m % 8 = 5 ∧ PentagramMiddle (p + 1)) ∨ (m % 8 = 7 ∧ IdentityMiddle (p + 1)) := by
  rcases rung_middle_class hm hp hq hL with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h, pentagram_middle_of h'⟩
  · exact Or.inr ⟨h, identity_middle_of h'⟩

/-- **Every twin middle past 6 is a pentagram turn, its reverse, or the identity of the Coxeter element.** -/
theorem twin_middle_coxeter {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h7 : 7 ≤ p) :
    ((p + 1) % 30 = 12 ∧ PentagramMiddle (p + 1)) ∨ ((p + 1) % 30 = 18 ∧ ReverseMiddle (p + 1)) ∨
      ((p + 1) % 30 = 0 ∧ IdentityMiddle (p + 1)) := by
  obtain ⟨h6, h5⟩ := twin_middle_turn hp hq h7
  have : (p + 1) % 30 = 12 ∨ (p + 1) % 30 = 18 ∨ (p + 1) % 30 = 0 := by omega
  rcases this with h | h | h
  · exact Or.inl ⟨h, pentagram_middle_of h⟩
  · exact Or.inr (Or.inl ⟨h, reverse_middle_of h⟩)
  · exact Or.inr (Or.inr ⟨h, identity_middle_of h⟩)

/-- **The golden ladder never meets the reverse pentagram turn.** -/
theorem rung_not_reverse {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hq : (p + 2).Prime) (hL : lucas m = p) : (p + 1) % 30 ≠ 18 := by
  rcases rung_middle_class hm hp hq hL with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- **The twin rungs and their Coxeter middles in the twin chain.** -/
theorem rung_coxeter_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    -- every twin rung: the pentagram turn or the identity, never the reverse
    (∀ m p : ℕ, Odd m → p.Prime → (p + 2).Prime → lucas m = p →
      ((m % 8 = 5 ∧ (p + 1) % 30 = 12 ∧ PentagramMiddle (p + 1)) ∨ (m % 8 = 7 ∧ (p + 1) % 30 = 0 ∧ IdentityMiddle (p + 1))) ∧
      (p + 1) % 30 ≠ 18) ∧
    -- every twin middle past 6: one of the three
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 7 ≤ p →
      ((p + 1) % 30 = 12 ∧ PentagramMiddle (p + 1)) ∨ ((p + 1) % 30 = 18 ∧ ReverseMiddle (p + 1)) ∨
        ((p + 1) % 30 = 0 ∧ IdentityMiddle (p + 1))) ∧
    -- rungs 5, 7, 13
    (lucas 5 + 1 = 12 ∧ PentagramMiddle 12) ∧ (lucas 7 + 1 = 30 ∧ IdentityMiddle 30) ∧
    (lucas 13 + 1 = 522 ∧ 522 % 30 = 12 ∧ PentagramMiddle 522) ∧
    -- the middles as products (join 465): the factor 5 closes the cycle
    (12 = lucas 2 * lucas 3 ∧ 30 = 5 * Nat.fib 3 * Nat.fib 4 ∧ 522 = lucas 6 * lucas 7) ∧
    -- rung 7's phase is minus one Coxeter turn
    (120 * π - 2 * π / 30 - π / 27000 ≤ 4 * π * √(29 * 31) ∧ 4 * π * √(29 * 31) ≤ 120 * π - 2 * π / 30) := by
  obtain ⟨-, -, hph⟩ := rung_seven_coxeter
  obtain ⟨⟨h12, -⟩, ⟨h30, -⟩, ⟨h522, -⟩⟩ := ladder_phases
  refine ⟨wave_twin_link hw, fun m p hm hp hq hL => ⟨?_, rung_not_reverse hm hp hq hL⟩, fun p hp hq h7 => twin_middle_coxeter hp hq h7,
    ⟨by decide, pentagram_middle_of (by norm_num)⟩, ⟨by decide, identity_middle_of (by norm_num)⟩,
    ⟨by decide, by norm_num, pentagram_middle_of (by norm_num)⟩, ⟨h12, h30, h522⟩, hph⟩
  rcases rung_middle_class hm hp hq hL with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h, h', pentagram_middle_of h'⟩
  · exact Or.inr ⟨h, h', identity_middle_of h'⟩

end RH.TwinLink
