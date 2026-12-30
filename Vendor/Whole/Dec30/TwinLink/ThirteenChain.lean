import Vendor.Whole.Dec30.TwinLink.SpinFrames
import Vendor.Whole.Dec30.TwinLink.ThirteenPrime
import Vendor.Whole.Dec29.DrumWalls.ShellShears

/-!
# 13 = 1 + 12 in the twin chain: the radius-1 ball, an exponent of E8, one Coxeter step past the pentagram turn

Tom, 2026-12-30: "Why 13 is prime. Chase 13 = 1 + 12, the radius-1 ball, against the twin pair (11, 13)"; earlier, "144 is in between 143
and 147".

The close packing's ball of radius 1 is the centre and the twelve contacts, 13 sites (`RH.DrumWalls.shells_count`), and the twelve contacts
are the twelve Coxeter frames (join 487). On the Coxeter side `13 = 12 + 1` is the exponent one step of `2π/30` past `C¹²`, the pentagram
turn, and it is prime because every exponent of E8 is 1 or a prime (`ThirteenPrime.lean`). The same file places every twin pair past
`(5, 7)` around the identity or a pentagram turn of the Coxeter element, and makes the classes twin pairs below 49.

**What was there**, used by name: `RH.DrumWalls.shells_count` (Dec29: balls of 1, 13, 55, 147 sites, shells 1, 12, 42, 92, the first shell
the contacts); `thin_angles` (join 433: the pentagram turn is `4π/5`); `thirteen_prime`, `exponents_prime`, `twin_classes`, `classes_twin`,
`twin_middle_turn`, `thirteen_hold` (`ThirteenPrime.lean`); `orbit_stabiliser`, `RH.TwelveRound.ringing_seven`, `wave_twin_link`
(joins 479, 436).

* **`thirteen_twin_chain`**: for every table wave: the twin link; the radius-1 ball has `13 = 1 + 12` sites, the centre and the twelve
  contacts, as many as the frames; 13 is an exponent of E8, coprime to 30 and below 49, so prime, and every exponent is 1 or prime; twin
  pairs past `(5, 7)` sit at `11, 17, 29` mod 30, and below 49 those classes are twin pairs; a twin middle is a multiple of 6 at the
  identity or a pentagram turn; the Coxeter powers `C¹¹, C¹², C¹³` and the eigenvalues at 11, 12, 13 (`ThirteenHold`); twelve Coxeter steps
  are the pentagram turn `4π/5`; and `143 = 12² − 1`, `147 = 12² + 3` (the ball of radius 3), `55` (the ball of radius 2).

**What it teaches.** 13 enters the picture twice as `1 + 12`. In the close packing it is the centre with its twelve contacts. In E8 it is
the exponent next to `C¹²`: the twin middle 12, read as a power of the Coxeter element, is the pentagram turn (the thin rhomb's 144°),
and both of its neighbours are exponents because 12 is a multiple of 6 that is not a pentagon turn (`12 ≡ 2 mod 5`). Every exponent of E8
is prime because the Coxeter number `30` is the primorial `2 · 3 · 5` and all exponents are below `7²`. So the answer to "why is 13 prime"
in this tree is: 13 is a Coxeter exponent of E8, and the sieve of 30 has nothing left to remove below 49. The pentagon picks 11 (an H₄
exponent, `≡ 1 mod 5`); the pentagram picks 13 (`≡ 3 mod 5`). Past 49 this reasoning stops: the classes `11, 17, 29` mod 30 are necessary
for a twin pair, not sufficient. On "144 between 143 and 147": `143 = 11 · 13` is the product of the two exponents around the
pentagram turn, the point the twin link reads, and `147 = 144 + 3` is the ball of radius 3, which the cube's turns move as the 144 pairs of
contacts plus three (`RH.DrumWalls.nodes_are_pairs`).

**Triviality check.** `thirteen_twin_chain` assembles. The arithmetic is the sieve of Eratosthenes up to 7; the content is that it coincides
with E8's Coxeter exponents, and that the twin middle at `(11, 13)` is the pentagram turn of the Coxeter element. Not here: a reason for twin
primes beyond 49.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio

/-- **13 = 1 + 12, in the close packing and in E8.** -/
theorem thirteen_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    -- the radius-1 ball: the centre and the twelve contacts, as many as the frames
    (RH.DrumWalls.ballF 1).card = 13 ∧ RH.DrumWalls.shellF 1 = RH.TwelveRound.contacts 2 ∧
    (RH.TwelveRound.contacts 2).card = orbitZ.ncard ∧ (RH.DrumWalls.ballF 1).card = 1 + orbitZ.ncard ∧
    -- why 13 is prime
    (13 ∈ RH.Connect.E8Arithmetic.e8Exponents ∧ Nat.Coprime 13 30 ∧ 13 < 7 ^ 2 ∧ Nat.Prime 13) ∧
    (∀ m ∈ RH.Connect.E8Arithmetic.e8Exponents, m = 1 ∨ m.Prime) ∧
    -- twin pairs and the exponent classes
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 7 ≤ p → p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 29) ∧
    (∀ p : ℕ, 7 ≤ p → p + 2 < 49 → (p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 29) → p.Prime ∧ (p + 2).Prime) ∧
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 7 ≤ p → 6 ∣ p + 1 ∧ ((p + 1) % 5 = 0 ∨ (p + 1) % 5 = 2 ∨ (p + 1) % 5 = 3)) ∧
    -- the Coxeter powers and eigenvalues at 11, 12, 13
    ThirteenHold ∧
    -- twelve Coxeter steps are the pentagram turn
    (12 : ℝ) * (2 * π / 30) = 4 * π / 5 ∧ Complex.arg (fifthTurn ^ 2) = 4 * π / 5 ∧
    -- 143, 144, 147
    11 * 13 = 12 ^ 2 - 1 ∧ (RH.DrumWalls.ballF 3).card = 12 ^ 2 + 3 ∧ (RH.DrumWalls.ballF 2).card = 55 := by
  obtain ⟨-, h12, -⟩ := orbit_stabiliser.2
  obtain ⟨-, -, -, -, hb1, hb2, hb3, hsh⟩ := RH.DrumWalls.shells_count
  obtain ⟨-, h13e, h13c, h13l, h13p⟩ := thirteen_prime
  have hc : (RH.TwelveRound.contacts 2).card = orbitZ.ncard := by rw [h12, RH.TwelveRound.ringing_seven.1]
  exact ⟨wave_twin_link hw, hb1, hsh, hc, by rw [hb1, h12], ⟨h13e, h13c, h13l, h13p⟩, exponents_prime,
    fun p hp hq h7 => twin_classes hp hq h7, fun p h7 h49 hc => classes_twin h7 h49 hc,
    fun p hp hq h7 => twin_middle_turn hp hq h7, thirteen_hold, by ring, thin_angles.1, by norm_num, by rw [hb3]; norm_num,
    hb2⟩

end RH.TwinLink
