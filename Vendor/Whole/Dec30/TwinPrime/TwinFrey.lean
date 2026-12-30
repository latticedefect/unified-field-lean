import Vendor.Whole.Dec30.TwinPrime.FrickeCharacter
import Vendor.Whole.Dec24.InversionPath.ArithJoin
import Vendor.Whole.Dec30.TwinLink.PairHole

/-!
# The twin Frey curve: two Fricke signs at the twin level, the sheet swap, and the hole on the circle

Tom, 2026-12-30, on `FrickeCharacter.lean`: "isn't this huge math wise and should connect".

**Where it stands.** That the twin parity `μ(n) μ(n + 2)` is, up to a periodic factor, the root number of a family of elliptic curves is the
twin case of a pattern known in general: Helfgott showed that in a non-isotrivial family the root number is a periodic factor times the
Liouville function of the discriminant's multiplicative part, and that its average vanishes if Chowla holds for that polynomial. So the
statement does not break parity. What it does is put the missing input on objects the tree already has: the Frey curve and its sheet swap,
its Hecke holes, its root number, and the rank theorem. This file makes those joins.

**What was there**, used by name: the Frey curve `RH.FreyStitch.freyAB A B : y² = x(x − A)(x + B)` and `freyAB_Δ` (`Δ = 16(AB(A + B))²`);
`RH.InversionPath.frey_is_sheet_quotient` (the Frey curve is the sheet-swap quotient of Turok's time torus at the modulus `−B/A`),
`frey_swap` (exchanging `A` and `B` fixes `Δ` and `c₄`), `frey_hole_inversion` (at a good prime the Frey curve is a Hecke hole with
`a_p² < 4p`, its horizons swapped by the inversion); `twin_frey_parity`, `twin_parity_level`, `moebius_fricke` (joins 527, 532);
`pair_past_edge`, `pair_hole_horizons` (join 492). Cited and not imported (the import would load the weakBSD cone):
`RH.DensityFunctional.order_curveL_eq_finrank` (for every elliptic curve over `ℚ`, the order of `L(E, s)` at 1 is the rank), and OpenAI's
root number as minus the Fricke eigenvalue of the newform (`BSD/TameSign.lean`).

* **`twinFrey`**: the twin pair's curve, `freyAB n 2`, `y² = x(x − n)(x + 2)`, the Frey curve of `n + 2 = n + 2`. **`twinFrey_cubic`**: its
  right side is `x(x − n)(x + 2)`. **`twinFrey_Δ`**: `Δ = 64 (n(n + 2))²`.
* **`twinFrey_bad_primes`**: for odd `n`, an odd prime divides `Δ` exactly when it divides `n(n + 2) = (n + 1)² − 1`: the odd bad primes of the
  twin Frey curve are the primes of the twin level.
* **`twinFrey_sheet`**: it is the sheet-swap quotient at the modulus `−2/n`, and the swap `n ↔ 2` fixes `Δ` and `c₄`.
* **`two_fricke_signs`**: at the twin level `N = n(n + 2)` (odd `n`, `N` squarefree) the vacuum's Fricke sign is `μ(N)` (the Möbius vector of the
  holes, `moebius_fricke`), and the product of the Frey curve's local multiplicative signs is `μ(N) χ₈(n) χ₈′(n + 2)`. The two Fricke signs at the
  twin level differ by a character mod 8.
* **`twinFrey_good_hole`**: at a good prime `p` the twin Frey curve is a Hecke hole inside the edge, `a_p² < 4p`, its two horizons swapped by the
  inversion. **`twin_pair_past_edge`**: the twin pair itself, read as a hole at its level, is past the edge with horizons `n/2` and `(n + 2)/2`.
* **`twin_frey_chain`** states them together.

**What it teaches.** The twin pair carries two holes. As a pair of primes at its level it is a hole past Ramanujan's edge, with its horizons on
the two primes. Its Frey curve is a family of holes, one at each prime. At every good prime that hole sits inside the edge with its horizons on the
circle, and at the pair's own primes, the twin level, it is multiplicative and leaves a sign `−a_p`. Those signs multiply to the vacuum's Fricke
sign at the twin level, `μ(n(n + 2))`, times a character mod 8. Through the root number of the Frey curve (classical local root numbers) and the
rank theorem in the tree (`order_curveL_eq_finrank`), the parity input over `ℤ` becomes this: the ranks of the twin Frey curves are even as often
as odd. The Frey curve is also the sheet quotient of the inversion, the swap that turns three Hamming codes into Golay and swaps the pair's
horizons, so the twin parity sits on the same inversion as the rest of the twin chain.

**Triviality check.** `twinFrey_cubic` and `twinFrey_Δ` are ring identities from `freyAB_Δ`; `twinFrey_bad_primes` is primality of `p`;
`twinFrey_sheet`, `twinFrey_good_hole` and `twin_pair_past_edge` are the tree's theorems at `A = n`, `B = 2`; `two_fricke_signs` is
`twin_frey_parity` with multiplicativity of `μ`. The content is the reading. Not here: the Frey curve's local root numbers (Rohrlich), which would
identify the product with its root number; the parity theorem for the family; `TwinParityZ`.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace RH.TwinPrime

/-- **The twin Frey curve**: `y² = x(x − n)(x + 2)`, the Frey curve `freyAB n 2` of `n + 2 = n + 2`. -/
def twinFrey {R : Type*} [CommRing R] (n : R) : WeierstrassCurve R := RH.FreyStitch.freyAB n 2

/-- Its right side is `x(x − n)(x + 2)`. -/
theorem twinFrey_cubic {R : Type*} [CommRing R] (n x : R) :
    x ^ 3 + (twinFrey n).a₂ * x ^ 2 + (twinFrey n).a₄ * x + (twinFrey n).a₆ = x * (x - n) * (x + 2) := by
  simp only [twinFrey, RH.FreyStitch.freyAB]
  ring

/-- **Its discriminant**: `Δ = 64 (n(n + 2))²`. -/
theorem twinFrey_Δ {R : Type*} [CommRing R] (n : R) : (twinFrey n).Δ = 64 * (n * (n + 2)) ^ 2 := by
  rw [twinFrey, RH.FreyStitch.freyAB_Δ]
  ring

/-- **Its odd bad primes are the primes of the twin level**: for an odd prime `p`, `p ∣ Δ` exactly when `p ∣ n(n + 2) = (n + 1)² − 1`. -/
theorem twinFrey_bad_primes (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℤ) ∣ (twinFrey (n : ℤ)).Δ ↔ p ∣ n * (n + 2)) ∧ n * (n + 2) = (n + 1) ^ 2 - 1 := by
  refine ⟨?_, ?_⟩
  · rw [twinFrey_Δ]
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have h64 : ¬ (p : ℤ) ∣ 64 := by
      intro h
      have h2 : (p : ℤ) ∣ 2 ^ 6 := by norm_num; exact h
      have : (p : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow h2
      have : p ∣ 2 := by exact_mod_cast this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    constructor
    · intro h
      rcases hpz.dvd_or_dvd h with h | h
      · exact absurd h h64
      · have := hpz.dvd_of_dvd_pow h
        exact_mod_cast this
    · intro h
      have : (p : ℤ) ∣ (n : ℤ) * ((n : ℤ) + 2) := by exact_mod_cast h
      exact Dvd.dvd.mul_left (Dvd.dvd.pow this two_ne_zero) _
  · rw [show (n + 1) ^ 2 = n * (n + 2) + 1 by ring]; simp

/-- **It is the sheet-swap quotient at the modulus `−2/n`**, and the swap `n ↔ 2` fixes `Δ` and `c₄` (`RH.InversionPath.frey_is_sheet_quotient`,
`frey_swap`). -/
theorem twinFrey_sheet {K : Type*} [Field K] (n : K) [(RH.FreyStitch.freyAB n 2).IsElliptic] :
    (type_of% (RH.InversionPath.frey_is_sheet_quotient (A := n) (B := (2 : K)))) ∧
    (RH.FreyStitch.freyAB 2 n).Δ = (RH.FreyStitch.freyAB n 2).Δ ∧ (RH.FreyStitch.freyAB 2 n).c₄ = (RH.FreyStitch.freyAB n 2).c₄ :=
  ⟨RH.InversionPath.frey_is_sheet_quotient, (RH.InversionPath.frey_swap n 2).1, (RH.InversionPath.frey_swap n 2).2⟩

/-- **Two Fricke signs at the twin level**: for odd `n` with `N = n(n + 2)` squarefree, `N` is the twin level `(n + 1)² − 1`, its vacuum's Fricke
sign is `μ(N) = μ(n) μ(n + 2)`, and the product of the twin Frey curve's local multiplicative signs is `μ(N) χ₈(n) χ₈′(n + 2)`. -/
theorem two_fricke_signs {n : ℕ} (hn : Odd n) (hs : Squarefree (n * (n + 2))) :
    ArithmeticFunction.moebius (n * (n + 2)) = ArithmeticFunction.moebius ((n + 1) ^ 2 - 1) ∧
    (ArithmeticFunction.moebius (n * (n + 2)) : ℤ) = ArithmeticFunction.moebius n * ArithmeticFunction.moebius (n + 2) ∧
    (∏ p ∈ n.primeFactors, -jacobiSym 2 p) * (∏ p ∈ (n + 2).primeFactors, -jacobiSym (-2) p) =
      ArithmeticFunction.moebius (n * (n + 2)) * (ZMod.χ₈ (n : ZMod 8) * ZMod.χ₈' ((n + 2 : ℕ) : ZMod 8)) := by
  have hlev : n * (n + 2) = (n + 1) ^ 2 - 1 := (twinFrey_bad_primes n Nat.prime_three (by norm_num)).2
  have hmul : (ArithmeticFunction.moebius (n * (n + 2)) : ℤ) =
      ArithmeticFunction.moebius n * ArithmeticFunction.moebius (n + 2) := by
    rw [hlev, ← twin_parity_level hn]
  refine ⟨by rw [hlev], hmul, ?_⟩
  have hn2 : Odd (n + 2) := hn.add_even even_two
  have g1 : (2 : ℤ).gcd n = 1 := by
    show Int.gcd ((2 : ℕ) : ℤ) (n : ℤ) = 1
    rw [Int.gcd_natCast_natCast]; exact Nat.coprime_two_left.2 hn
  have g2 : (-2 : ℤ).gcd (n + 2 : ℕ) = 1 := by
    rw [Int.neg_gcd]
    show Int.gcd ((2 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast]; exact Nat.coprime_two_left.2 hn2
  have h := twin_frey_parity hn hs
  rw [hmul]
  rw [← jacobiSym.at_two hn, ← jacobiSym.at_neg_two hn2] at h ⊢
  rcases jacobiSym.eq_one_or_neg_one g1 with h1 | h1 <;> rcases jacobiSym.eq_one_or_neg_one g2 with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> linarith

/-- **At a good prime the twin Frey curve is a hole inside the edge**: `a_p² < 4p`, and its horizons are swapped by the inversion
(`RH.InversionPath.frey_hole_inversion` at `A = n`, `B = 2`). -/
theorem twinFrey_good_hole {p : ℕ} [Fact p.Prime] (n : ℤ) [(RH.FreyStitch.freyAB (n : ZMod p) ((2 : ℤ) : ZMod p)).IsElliptic] :
    (RH.FreyStitch.freyAB n 2).apOfModel p ^ 2 < 4 * (p : ℤ) ∧
      ((Real.sqrt p : ℂ) / 2) ^ 2 / RH.InversionPath.matterRp ((RH.FreyStitch.freyAB n 2).apOfModel p) p =
        RH.InversionPath.matterRm ((RH.FreyStitch.freyAB n 2).apOfModel p) p :=
  ⟨(RH.InversionPath.frey_hole_inversion n 2).1, (RH.InversionPath.frey_hole_inversion n 2).2.1⟩

/-- **The twin pair itself is past the edge**: read as a hole at its level, `n, n + 2` have horizons `n/2` and `(n + 2)/2` and a real horizon
(`pair_hole_horizons`, `pair_past_edge`). -/
theorem twin_pair_past_edge {n : ℝ} (hn : 0 ≤ n) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((n + (n + 2)) / 4) (√(n * (n + 2)) / 2) r = 0 ↔ r = n / 2 ∨ r = (n + 2) / 2) ∧
      ¬ (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((n + (n + 2)) / 4) (√(n * (n + 2)) / 2) r ≠ 0) :=
  ⟨fun r => (RH.TwinLink.pair_hole_horizons hn (by linarith) r).1,
    (RH.TwinLink.pair_past_edge hn (by linarith) (by intro h; linarith)).1⟩

/-- **The twin Frey curve, start to finish.** Its right side is `x(x − n)(x + 2)` and `Δ = 64 (n(n + 2))²`; its odd bad primes are those of the
twin level `(n + 1)² − 1`; it is the sheet-swap quotient at `−2/n`; at the twin level the product of its local multiplicative signs is the
vacuum's Fricke sign `μ(n(n + 2))` times `χ₈(n) χ₈′(n + 2)`; at good primes it is a hole inside the edge; and the twin pair itself is a hole past
the edge. -/
theorem twin_frey_chain :
    (∀ n x : ℤ, x ^ 3 + (twinFrey n).a₂ * x ^ 2 + (twinFrey n).a₄ * x + (twinFrey n).a₆ = x * (x - n) * (x + 2)) ∧
    (∀ n : ℤ, (twinFrey n).Δ = 64 * (n * (n + 2)) ^ 2) ∧
    (∀ (n p : ℕ), p.Prime → p ≠ 2 → ((p : ℤ) ∣ (twinFrey (n : ℤ)).Δ ↔ p ∣ n * (n + 2)) ∧ n * (n + 2) = (n + 1) ^ 2 - 1) ∧
    (∀ n : ℕ, Odd n → Squarefree (n * (n + 2)) →
      (∏ p ∈ n.primeFactors, -jacobiSym 2 p) * (∏ p ∈ (n + 2).primeFactors, -jacobiSym (-2) p) =
        ArithmeticFunction.moebius (n * (n + 2)) * (ZMod.χ₈ (n : ZMod 8) * ZMod.χ₈' ((n + 2 : ℕ) : ZMod 8))) ∧
    (∀ n : ℝ, 0 ≤ n → ¬ (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((n + (n + 2)) / 4) (√(n * (n + 2)) / 2) r ≠ 0)) :=
  ⟨twinFrey_cubic, twinFrey_Δ, fun n _ hp hp2 => twinFrey_bad_primes n hp hp2, fun _ hn hs => (two_fricke_signs hn hs).2.2,
    fun _ hn => (twin_pair_past_edge hn).2⟩

end RH.TwinPrime
