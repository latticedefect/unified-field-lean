import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits

/-!
# Thesis chapter 6 (September text), §6.4.6: the rows of `A` are characters of `ℤ/12`, and the rational Satake phases

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Items 112, 113, 118 (in part), 120–122 of
`dag/plans/2026-12-31_thesis_ch6_lean_todo.md`.

* **The two corners (§6.4.6, receipt 98).** `SL₂(ℤ)^ab ≅ ℤ/12` with `T ↦ 1`, `S ↦ 9`, `ST ↦ 10`, `(ST)² ↦ 8`, `−1 ↦ 6`.
  Here: these images satisfy the relations of `⟨S, T | S⁴, S² = (ST)³⟩` in `ZMod 12` (`corner_images`), so the map is
  well defined on the presentation; the characters `χ_m(x) = ζ₁₂^{mx}` trivial on `Stab(i) = ⟨S⟩` are `m ∈ {0, 4, 8}`, a
  `ℤ/3` and not a `ℤ/6` because `−1 = S²` is already in the time corner (`trivial_on_S`); those trivial on the `ρ`-rotation
  `(ST)²` are `m ∈ {0, 3, 6, 9}` (`trivial_on_rho`). The isomorphism `SL₂(ℤ)^ab ≅ ℤ/12` itself (Serre, *Trees* I.4.2) is
  **not** in the tree or Mathlib and is not proved here.
* **The rows as characters.** With `ω` a primitive cube root of unity, the two mod-3 rows of the tree's `A`
  (`RH.AlphaDigits.mod3`) are the character sums `⅓Σ_j ω^{−jr} Σ_k c_k ω^{jk}` (`mod3_is_character_sum`): the colour rows
  are the characters `m ∈ {0, 4, 8}`. The time-corner rows `g(±1)`, `g(i)` are `χ₀`, `χ₆`, `χ₃` by `ζ₁₂⁶ = −1`, `ζ₁₂³ = i`
  (the tree evaluates them in `ℤ[i]`, `RH.AlphaDigits.corner`). The digit reflection `c_k ↦ (−1)^k c_k` is `m ↦ m + 6` and
  the Wick map `c_k ↦ i^k c_k` is `m ↦ m + 3`, so the reflection is the Wick map squared (`reflection_is_wick_sq`).
* **Rational Satake phases (§6.4.6).** If `θ/π ∈ ℚ` and `(2 cos θ)² ∈ ℚ` then `(2 cos θ)² ∈ {0, 1, 2, 3, 4}`
  (`rational_satake`, from Mathlib's Niven theorem `niven` applied to `cos 2θ`). For a Hecke eigenvalue,
  `(2 cos θ_p)² = a_p²/p`, and at a prime `p` the values `1` and `4` are impossible while `2` forces `(p, |a_p|) = (2, 2)`
  and `3` forces `(3, 3)` (`satake_prime`): so a rational phase is `π/2` (`a_p = 0`) or occurs at `p = 2, 3` only.

**Physics logic (the chapter's; speculative reading, beyond the derivation).** The eight rows are the characters of the group the two corner stabilisers generate:
the photon and the gauge scalar on the time corner, colour on the space corner, the Pythagorean pair on what they share.
The primon-gas reading fixes the evaluation points `−1, −i` from `p = 2` and the texture zeros.
-/

set_option autoImplicit false

namespace RH.ThesisCh6.Characters

/-! ## 1. The corner images in `ℤ/12` -/

/-- The images `T ↦ 1`, `S ↦ 9` satisfy `S⁴ = 1` and `S² = (ST)³` (written additively), with `ST ↦ 10`,
`(ST)² ↦ 8`, `−1 = S² ↦ 6`. -/
theorem corner_images :
    (4 • (9 : ZMod 12) = 0) ∧ (2 • (9 : ZMod 12) = 3 • ((9 : ZMod 12) + 1)) ∧ ((9 : ZMod 12) + 1 = 10) ∧
      (2 • (10 : ZMod 12) = 8) ∧ (2 • (9 : ZMod 12) = 6) := by decide

/-- **The characters trivial on `Stab(i) = ⟨S⟩`** are `m ∈ {0, 4, 8}`: a `ℤ/3`. -/
theorem trivial_on_S (m : ZMod 12) : m * 9 = 0 ↔ m ∈ ({0, 4, 8} : Finset (ZMod 12)) := by
  revert m; decide

/-- **The characters trivial on the `ρ`-rotation `(ST)²`** are `m ∈ {0, 3, 6, 9}`. -/
theorem trivial_on_rho (m : ZMod 12) : m * 8 = 0 ↔ m ∈ ({0, 3, 6, 9} : Finset (ZMod 12)) := by
  revert m; decide

/-- The characters trivial on the centre `−1 ↦ 6` are the even `m`; `S`-trivial characters form `ℤ/3`, not `ℤ/6`,
because `6 = 2·9` already lies in the image of `S`. -/
theorem centre_in_time_corner : (6 : ZMod 12) = 2 * 9 ∧ ∀ m : ZMod 12, m * 9 = 0 → m * 6 = 0 := by
  refine ⟨by decide, ?_⟩; decide

/-! ## 2. The rows as characters -/

section Rows

variable {K : Type*} [Field K] (ω : K)

/-- The character sum `Σ_k c_k ω^{jk}` over the slots `k = 1, …, 8`. -/
def chi (c : Fin 8 → K) (j : ℕ) : K := ∑ k : Fin 8, c k * ω ^ (j * (k.val + 1))

/-- **The mod-3 rows are character sums**: `3·mod3₁ = χ₀ + ω²χ₁ + ωχ₂` and `3·mod3₂ = χ₀ + ωχ₁ + ω²χ₂`, for `ω³ = 1`,
`1 + ω + ω² = 0`. -/
theorem mod3_is_character_sum (h3 : ω ^ 3 = 1) (h : 1 + ω + ω ^ 2 = 0) (c : Fin 8 → K) :
    3 * RH.AlphaDigits.mod3 c 1 = chi ω c 0 + ω ^ 2 * chi ω c 1 + ω * chi ω c 2 ∧
      3 * RH.AlphaDigits.mod3 c 2 = chi ω c 0 + ω * chi ω c 1 + ω ^ 2 * chi ω c 2 := by
  have hp : ∀ n : ℕ, ω ^ n = ω ^ (n % 3) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, h3, one_pow, one_mul]
  simp only [RH.AlphaDigits.mod3, chi, Fin.sum_univ_eight]
  norm_num
  constructor
  · ring_nf
    simp only [hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hp 10, hp 11, hp 12, hp 13, hp 14, hp 15, hp 16, hp 17, hp 18, pow_zero, pow_one]
    norm_num
    linear_combination -(c 1 + c 2 + c 4 + c 5 + c 7) * h
  · ring_nf
    simp only [hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hp 10, hp 11, hp 12, hp 13, hp 14, hp 15, hp 16, hp 17, hp 18, pow_zero, pow_one]
    norm_num
    linear_combination -(c 0 + c 2 + c 3 + c 5 + c 6) * h

end Rows

/-- **The digit reflection is the Wick map squared**: `(i^k)² = (−1)^k`, i.e. `m ↦ m + 3` twice is `m ↦ m + 6`. -/
theorem reflection_is_wick_sq (k : ℕ) (m : ZMod 12) :
    (Complex.I ^ k) ^ 2 = (-1) ^ k ∧ m + 3 + 3 = m + 6 := by
  refine ⟨?_, by ring⟩
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]

/-! ## 3. Rational Satake phases -/

open Real in
/-- **Rational Satake phases**: if `θ/π ∈ ℚ` and `(2 cos θ)² = q ∈ ℚ`, then `q ∈ {0, 1, 2, 3, 4}` (Niven on `cos 2θ`). -/
theorem rational_satake {θ : ℝ} {q : ℚ} (hθ : ∃ r : ℚ, θ = r * π) (hq : (2 * cos θ) ^ 2 = q) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  obtain ⟨r, rfl⟩ := hθ
  have h2 : cos (2 * (r * π)) = (q : ℝ) / 2 - 1 := by
    rw [cos_two_mul]; nlinarith [hq]
  have hn := niven (θ := 2 * (r * π)) ⟨2 * r, by push_cast; ring⟩ ⟨q / 2 - 1, by rw [h2]; push_cast; ring⟩
  rw [h2] at hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with h | h | h | h | h
  · left; exact_mod_cast (show (q : ℝ) = 0 by linarith)
  · right; left; exact_mod_cast (show (q : ℝ) = 1 by linarith)
  · right; right; left; exact_mod_cast (show (q : ℝ) = 2 by linarith)
  · right; right; right; left; exact_mod_cast (show (q : ℝ) = 3 by linarith)
  · right; right; right; right; exact_mod_cast (show (q : ℝ) = 4 by linarith)

/-- **At a prime** `a² = p` and `a² = 4p` are impossible, `a² = 2p` forces `(p, a) = (2, 2)` and `a² = 3p` forces
`(3, 3)`. -/
theorem satake_prime {a p : ℕ} (hp : p.Prime) :
    a ^ 2 ≠ p ∧ a ^ 2 ≠ 4 * p ∧ (a ^ 2 = 2 * p → p = 2 ∧ a = 2) ∧ (a ^ 2 = 3 * p → p = 3 ∧ a = 3) := by
  have key : ∀ b : ℕ, b ^ 2 ≠ p := by
    intro b hb
    have hd : b ∣ p := ⟨b, by rw [← hb]; ring⟩
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · subst h; exact hp.one_lt.ne' (by simpa using hb.symm)
    · subst h; have := hp.one_lt; nlinarith
  refine ⟨key a, ?_, ?_, ?_⟩
  · intro h
    have h2 : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a ^ 2 from ⟨2 * p, by rw [h]; ring⟩)
    obtain ⟨b, rfl⟩ := h2
    exact key b (by nlinarith)
  · intro h
    have h2 : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a ^ 2 from ⟨p, by rw [h]⟩)
    obtain ⟨b, rfl⟩ := h2
    have hpb : p = 2 * b ^ 2 := by nlinarith
    have : 2 ∣ p := ⟨b ^ 2, hpb⟩
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this).symm
    refine ⟨hp2, ?_⟩
    have : b ^ 2 = 1 := by omega
    have : b = 1 := by nlinarith [Nat.zero_le b]
    omega
  · intro h
    have h3 : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ a ^ 2 from ⟨p, by rw [h]⟩)
    obtain ⟨b, rfl⟩ := h3
    have hpb : p = 3 * b ^ 2 := by nlinarith
    have : 3 ∣ p := ⟨b ^ 2, hpb⟩
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this).symm
    refine ⟨hp3, ?_⟩
    have : b ^ 2 = 1 := by omega
    have : b = 1 := by nlinarith [Nat.zero_le b]
    omega

end RH.ThesisCh6.Characters
