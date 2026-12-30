import Mathlib.NumberTheory.Niven
import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke

/-!
# Thesis chapter 9: the crystallographic restriction, and the two primes where tiling and AdS meet

Tom, 2026-12-30: "find the insights, hypothesis make the join", "try and prove from the lean the fundamental math".

`thesis_final` ch. 9 §9.2.2 rests the glueball assignment on "the 3D crystallographic restriction theorem (formalized in
`CrystallographicRestriction3D.lean`)"; that file proves only that a list `[1, 2, 3, 4, 6]` does not contain 5, by `decide`.
§9.1.2c then sets "strong (`q = 3`) tiles, weak (`q = 5`) cannot tile" with the Chebyshev values `2cos(π/6) = √3`,
`2cos(π/5) = φ`. The addendum to §9.3.7 separately says the black-hole reading of the gap ladder works at `q = 2` (AdS₅) and
`q = 3` (AdS₄) and "the rungs `q = 5` and `q = 7` would need boundary dimensions 5/2 and 7/3 and have no such reading".

**Theorems here.**
* `two_cos_int_iff` (Niven, Mathlib): `2cos(2π/n) ∈ ℤ` exactly for `n ∈ {1, 2, 3, 4, 6}`.
* `crystallographic_restriction`: an integer matrix (a symmetry of a lattice of rank 3, in a lattice basis) conjugate over
  `ℝ` to the rotation by `2π/n` about an axis has `n ∈ {1, 2, 3, 4, 6}`. The theorem the thesis cites.
* `chord_sq_int_iff`: the squared side ratio `4cos²(π/n)` of the regular `n`-gon's short diagonal is an integer exactly at the
  same orders.
* `tiling_iff_ads`: for a prime `q`, the Hecke degree `q` is such a squared chord (`q = 4cos²(π/n)`, i.e. the Ramanujan
  half-edge `√q` is the chord `2cos(π/n)` of a lattice polygon) **iff** `q` is the Hecke degree of an AdS horizon with integer
  boundary dimension (`q(d − 2) = d`, `RH.HorizonHecke.degree_int`) **iff** `q ∈ {2, 3}`; with `n = 4, d = 4` at `q = 2` and
  `n = 6, d = 3` at `q = 3` (`chord_two`, `chord_three`).

**What it teaches.** The chapter's tiling reading and its black-hole reading select the same two primes, for one reason:
both need `q ≤ 3`. And the pairing "weak force ↔ pentagon" mixes two indices: the pentagon's `φ = 2cos(π/5)` is the chord
of `n = 5`, while at the Hecke degree `q = 5` the half-edge `√5 > 2` is the chord of no polygon at all. What is a theorem
is the restriction itself (Niven) and the coincidence of the two selections; which force sits at which prime is a reading.

**Triviality check.** `crystallographic_restriction` and `two_cos_int_iff` carry Niven's theorem. On primes,
`tiling_iff_ads` reduces to `q ≤ 3` (a chord is at most 2; `degree_int`), which the docstring says plainly.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

open Real

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  have : 2 * π / 3 = π - π / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

/-- **Niven's restriction on the rotation orders**: `2cos(2π/n)` is an integer exactly for `n ∈ {1, 2, 3, 4, 6}`. -/
theorem two_cos_int_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℤ, 2 * cos (2 * π / n) = k) ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · left; omega
    right
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hθ : ∃ r : ℚ, 2 * π / n = r * π := ⟨2 / n, by push_cast; ring⟩
    have hc : ∃ q : ℚ, cos (2 * π / n) = q := ⟨k / 2, by push_cast; linarith⟩
    have hmem := niven hθ hc
    have hθ0 : 0 ≤ 2 * π / n := by positivity
    have hθπ : 2 * π / n ≤ π := by
      rw [div_le_iff₀ hn0]
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      nlinarith [pi_pos]
    have hI : 2 * π / n ∈ Set.Icc 0 π := ⟨hθ0, hθπ⟩
    have solve : ∀ {a : ℝ}, a ∈ Set.Icc 0 π → cos (2 * π / n) = cos a → 2 * π / n = a :=
      fun ha h => Real.injOn_cos hI ha h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hnpi : ∀ r : ℝ, 0 < r → 2 * π / n = π / r → (n : ℝ) = 2 * r := fun r hr h => by
      field_simp at h
      nlinarith [pi_pos]
    rcases hmem with h | h | h | h | h
    · have e := solve ⟨pi_pos.le, le_rfl⟩ (h.trans Real.cos_pi.symm)
      have := hnpi 1 one_pos (by rw [e]; ring)
      left; exact_mod_cast (show (n : ℝ) = 2 by linarith)
    · have e := solve ⟨by positivity, by linarith [pi_pos]⟩ (h.trans cos_two_pi_div_three.symm)
      have := hnpi (3 / 2) (by norm_num) (by rw [e]; ring)
      right; left; exact_mod_cast (show (n : ℝ) = 3 by linarith)
    · have e := solve ⟨by positivity, by linarith [pi_pos]⟩ (h.trans Real.cos_pi_div_two.symm)
      have := hnpi 2 two_pos e
      right; right; left; exact_mod_cast (show (n : ℝ) = 4 by linarith)
    · have e := solve ⟨by positivity, by linarith [pi_pos]⟩ (h.trans Real.cos_pi_div_three.symm)
      have := hnpi 3 (by norm_num) e
      right; right; right; exact_mod_cast (show (n : ℝ) = 6 by linarith)
    · have e := solve ⟨le_rfl, pi_pos.le⟩ (h.trans Real.cos_zero.symm)
      exfalso
      have : 0 < 2 * π / n := by positivity
      linarith
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨2, by norm_num⟩
    · exact ⟨-2, by norm_num [Real.cos_pi]⟩
    · exact ⟨-1, by push_cast; rw [cos_two_pi_div_three]; norm_num⟩
    · exact ⟨0, by push_cast; rw [show 2 * π / 4 = π / 2 by ring, Real.cos_pi_div_two]; norm_num⟩
    · exact ⟨1, by push_cast; rw [show 2 * π / 6 = π / 3 by ring, Real.cos_pi_div_three]; norm_num⟩

/-- The rotation by `θ` about the third axis. -/
def rot (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1]

theorem trace_rot (θ : ℝ) : (rot θ).trace = 2 * cos θ + 1 := by
  simp [rot, Matrix.trace, Fin.sum_univ_three]; ring

/-- **The crystallographic restriction**: if a lattice symmetry of rank 3 (an integer matrix in a lattice basis) is,
in some real basis, the rotation by `2π/n`, then `n ∈ {1, 2, 3, 4, 6}`. -/
theorem crystallographic_restriction {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : IsUnit P.det) (h : P * A.map (Int.cast : ℤ → ℝ) * P⁻¹ = rot (2 * π / n)) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  refine (two_cos_int_iff hn).1 ⟨A.trace - 1, ?_⟩
  have ht : (P * A.map (Int.cast : ℤ → ℝ) * P⁻¹).trace = ((A.trace : ℤ) : ℝ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
    simp [Matrix.trace, Fin.sum_univ_three]
  rw [h, trace_rot] at ht
  push_cast
  linarith

/-- **The squared chord of the regular `n`-gon** `4cos²(π/n) = 2 + 2cos(2π/n)` is an integer exactly at the crystallographic
orders. -/
theorem chord_sq_int_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℤ, 4 * cos (π / n) ^ 2 = k) ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  have e : 4 * cos (π / n) ^ 2 = 2 + 2 * cos (2 * π / n) := by
    rw [show 2 * π / n = 2 * (π / n) by ring, Real.cos_two_mul]; ring
  rw [e, ← two_cos_int_iff hn]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k - 2, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k + 2, by push_cast; linarith⟩

/-- `q = 2` is the squared chord of the square: `4cos²(π/4) = 2`. -/
theorem chord_two : (2 : ℝ) = 4 * cos (π / (4 : ℕ)) ^ 2 := by
  push_cast; rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `q = 3` is the squared chord of the hexagon: `4cos²(π/6) = 3`. -/
theorem chord_three : (3 : ℝ) = 4 * cos (π / (6 : ℕ)) ^ 2 := by
  push_cast; rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **The two selections are one**: for a prime `q`, the Hecke degree `q` is a squared lattice chord `4cos²(π/n)` iff it is
the Hecke degree `d/(d − 2)` of an AdS horizon with integer boundary dimension `d`, iff `q ∈ {2, 3}`. -/
theorem tiling_iff_ads {q : ℕ} (hq : q.Prime) :
    ((∃ n : ℕ, 1 ≤ n ∧ (q : ℝ) = 4 * cos (π / n) ^ 2) ↔ (∃ d : ℤ, 2 < d ∧ (q : ℤ) * (d - 2) = d)) ∧
      ((∃ d : ℤ, 2 < d ∧ (q : ℤ) * (d - 2) = d) ↔ q = 2 ∨ q = 3) := by
  have hads : (∃ d : ℤ, 2 < d ∧ (q : ℤ) * (d - 2) = d) ↔ q = 2 ∨ q = 3 := by
    constructor
    · rintro ⟨d, hd, hqd⟩
      rcases RH.HorizonHecke.degree_int hd hqd with ⟨-, h⟩ | ⟨-, h⟩
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    · rintro (rfl | rfl)
      · exact ⟨4, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num⟩
  refine ⟨?_, hads⟩
  rw [hads]
  constructor
  · rintro ⟨n, -, hn⟩
    have hle : (q : ℝ) ≤ 4 := by rw [hn]; nlinarith [Real.cos_sq_le_one (π / n)]
    have hq4 : q ≤ 4 := by exact_mod_cast hle
    have h2 := hq.two_le
    interval_cases q
    · left; rfl
    · right; rfl
    · exact absurd hq (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨4, by norm_num, by exact_mod_cast chord_two⟩
    · exact ⟨6, by norm_num, by exact_mod_cast chord_three⟩

end RH.ThesisCh9
