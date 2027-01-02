import Mathlib

/-!
# The moments of an `n`-fold star: below the order `n` it is a circle, an even star never tells ahead from behind, and an odd one first does at the order `n`

Tom, 2027-01-01: "its cubic, hexagon pentagoal.. we see this taylor expansion from crystalogy that how I clocked it", "Prove it". The derivation chain's §3.1.7.1b expands a hop to the neighbours in powers of the step, `Σ_j ψ(x + a s_j) = 12ψ + a²∇²ψ + O(a⁴)`. The even powers are the Laplacian and its powers; an odd power would tell the step from its opposite. `Diode.lean` and `SpinCrystal.lean` showed that the cubic crystal never has one. Which symmetry does?

The `n`-fold star is the `n` unit steps at the angles `2πj/n`. Its `k`-th moment in the direction `θ`, `mom n k θ = Σ_j cos(θ + 2πj/n)^k`, is the coefficient of `a^k/k!` in the Taylor expansion along that direction.

* **`mom_eq`**, the whole answer: `Σ_j cos(θ + 2πj/n)^k = n 2^{−k} Σ_{r ≤ k, n ∣ 2r − k} C(k, r) e^{i(2r − k)θ}`. From `cos_pow` (the binomial expansion of `cos^k` in exponentials) and `roots_sum` (the `m`-th powers of the `n`-th roots of unity add to `n` or `0`).
* **`even_circle`**: below its order a star is a circle, with each even moment `k < n` equal to `n C(k, k/2)/2^k` in every direction.
* **`odd_vanish`**: every odd moment of an even star is zero, at every order; and no star has an odd moment below its order `n`.
* **`odd_first`**: an odd star's first odd moment is at its own order, `Σ_j cos(θ + 2πj/n)^n = n cos(nθ)/2^{n−1}`.
* **`square_hexagon`**: the square (cubic) and the hexagon never tell ahead from behind. **`pentagon`**: the pentagon's moments `1` to `4` are a circle's, `0, 5/2, 0, 15/8`, and the fifth is `(5/16) cos 5θ`; `pentagon_fifth`: it is `5/16` along a vertex. **`pentagon_sides`**: along a vertex it has three steps ahead and two behind.

**What it teaches.** Of the three symmetries of the crystal chain, cubic, hexagonal and pentagonal, only the pentagonal one can tell a step from its opposite: it is the only one without the inversion `s ↦ −s`. It cannot be seen in the terms of order below five, which are the same as for a circle, and first shows at the fifth, `(5/16) cos 5θ`. The 5-fold symmetry that cannot tile space (the crystallographic restriction) is the one that can give a direction.

**Triviality check.** The sums of the roots of unity and the binomial theorem; the result is classical in the theory of isotropic lattice Laplacians (a regular `n`-gon is isotropic to order `n − 1`). New in the tree: the statement, and its reading against the chain's diode.

**What it is not.** A diode of the crystal: the chain's lattice is cubic and has none (`no_diode`). A reason the pentagon's direction should be the time axis, or what its size is in the chain's numbers. The stars here are in the plane; the icosahedron, the 5-fold shape in space, is symmetric under `s ↦ −s`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Star

open Complex Finset

/-- **The `k`-th moment of the `n`-fold star** in the direction `θ`: `Σ_{j<n} cos(θ + 2πj/n)^k`, the sum over the `n` unit steps `s_j` of `(s_j · u)^k`. It is the coefficient of `a^k/k!` in the Taylor expansion of `Σ_j f(x + a s_j)` along `u`. -/
def mom (n k : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ range n, Real.cos (θ + 2 * Real.pi * j / n) ^ k

/-- The sum of the `m`-th powers of the `n`-th roots of unity: `n` if `n ∣ m`, else `0`. -/
theorem roots_sum {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ j ∈ range n, Complex.exp (2 * Real.pi * I * m * j / n) = if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set w := Complex.exp (2 * Real.pi * I * m / n)
  have hw : ∀ j : ℕ, Complex.exp (2 * Real.pi * I * m * j / n) = w ^ j := fun j => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp only [hw]
  have hwn : w ^ n = 1 := by
    rw [← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * I * m / n) = m * (2 * Real.pi * I) by field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I m
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : w = 1 := by
      show Complex.exp (2 * Real.pi * I * ((n * c : ℤ) : ℂ) / n) = 1
      rw [show (2 * Real.pi * I * ((n * c : ℤ) : ℂ) / n) = c * (2 * Real.pi * I) by push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I c
    simp [this]
  · have h1 : w ≠ 1 := by
      intro h1
      obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.1 h1
      apply h
      refine ⟨t, ?_⟩
      have e : (m : ℂ) = n * t := by
        have := ht; field_simp at this; exact this
      exact_mod_cast e
    rw [geom_sum_eq h1, hwn, sub_self, zero_div]

/-- `cos x^k = 2^{−k} Σ_r C(k, r) e^{i(2r − k)x}`. -/
theorem cos_pow (x : ℝ) (k : ℕ) :
    ((Real.cos x ^ k : ℝ) : ℂ) = (2⁻¹ : ℂ) ^ k * ∑ r ∈ range (k + 1), (k.choose r : ℂ) * Complex.exp (I * ((2 * r - k : ℤ) : ℂ) * x) := by
  have hc : Complex.cos (x : ℂ) = (Complex.exp (x * I) + Complex.exp (-(x * I))) / 2 := by
    rw [Complex.cos, neg_mul]
  push_cast
  rw [hc, div_pow, add_pow, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hr)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub hrk, inv_pow]
  have e : (r : ℂ) * (x * I) + ((k : ℂ) - r) * -(x * I) = I * (2 * r - k) * x := by ring
  rw [e]; ring

/-- **The moments in one formula**: `Σ_j cos(θ + 2πj/n)^k = n 2^{−k} Σ_{r ≤ k, n ∣ 2r − k} C(k, r) e^{i(2r − k)θ}`. -/
theorem mom_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (θ : ℝ) :
    (mom n k θ : ℂ) = (n : ℂ) * (2⁻¹ : ℂ) ^ k *
      ∑ r ∈ range (k + 1), if (n : ℤ) ∣ (2 * r - k) then (k.choose r : ℂ) * Complex.exp (I * ((2 * r - k : ℤ) : ℂ) * θ) else 0 := by
  rw [mom, Complex.ofReal_sum]
  simp only [cos_pow]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, mul_comm (n : ℂ), mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  have e : ∀ j ∈ range n, (k.choose r : ℂ) * Complex.exp (I * ((2 * r - k : ℤ) : ℂ) * ((θ + 2 * Real.pi * j / n : ℝ) : ℂ)) =
      (k.choose r : ℂ) * Complex.exp (I * ((2 * r - k : ℤ) : ℂ) * θ) * Complex.exp (2 * Real.pi * I * ((2 * r - k : ℤ) : ℂ) * j / n) := fun j _ => by
    rw [mul_assoc (k.choose r : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring
  rw [sum_congr rfl e, ← Finset.mul_sum, roots_sum hn]
  split_ifs <;> ring

/-! ## What the formula says -/

theorem not_dvd_small {n k r : ℕ} (hrk : r ≤ k) (hlt : k < n) (h0 : (2 * r : ℤ) - k ≠ 0) : ¬ (n : ℤ) ∣ (2 * r - k) := by
  intro hd
  exact h0 (Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩))

/-- **An odd moment vanishes for an even star, and for every star below its order.** So the square and the hexagon never tell ahead from behind at any order, and no star does below the order `n`. -/
theorem odd_vanish {n k : ℕ} (hn : 0 < n) (hk : Odd k) (h : Even n ∨ k < n) (θ : ℝ) : mom n k θ = 0 := by
  have key : (mom n k θ : ℂ) = 0 := by
    rw [mom_eq hn]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun r hr => if_neg ?_)
    obtain ⟨m, hm⟩ := hk
    rcases h with he | hlt
    · intro hd
      obtain ⟨c, hc⟩ := (show (2 : ℤ) ∣ n by exact_mod_cast even_iff_two_dvd.1 he).trans hd
      omega
    · exact not_dvd_small (Nat.lt_succ_iff.1 (mem_range.1 hr)) hlt (by omega)
  exact_mod_cast key

/-- **Below its order a star is a circle**: the even moment `k < n` is `n C(k, k/2)/2^k`, the same in every direction. -/
theorem even_circle {n k : ℕ} (hn : 0 < n) (hk : Even k) (hlt : k < n) (θ : ℝ) : mom n k θ = n * k.choose (k / 2) / 2 ^ k := by
  obtain ⟨m, rfl⟩ := hk
  have hm : (m + m) / 2 = m := by omega
  have key : (mom n (m + m) θ : ℂ) = ((n * (m + m).choose ((m + m) / 2) / 2 ^ (m + m) : ℝ) : ℂ) := by
    rw [mom_eq hn, sum_eq_single m]
    · rw [if_pos ⟨0, by push_cast; ring⟩, show ((2 * (m : ℤ) - ((m + m : ℕ) : ℤ) : ℤ) : ℂ) = 0 by push_cast; ring, hm]
      push_cast; simp; ring
    · intro r hr hne
      exact if_neg (not_dvd_small (Nat.lt_succ_iff.1 (mem_range.1 hr)) hlt (by omega))
    · intro h; exact absurd (mem_range.2 (by omega)) h
  exact_mod_cast key

/-- **An odd star first tells ahead from behind at its own order**: `Σ_j cos(θ + 2πj/n)^n = n cos(nθ)/2^{n−1}` for odd `n`. -/
theorem odd_first {n : ℕ} (hn : Odd n) (θ : ℝ) : mom n n θ = n / 2 ^ (n - 1) * Real.cos (n * θ) := by
  have hn0 : 0 < n := hn.pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (mom (m + 1) (m + 1) θ : ℂ) = (((m + 1 : ℕ) / 2 ^ (m + 1 - 1) * Real.cos ((m + 1 : ℕ) * θ) : ℝ) : ℂ) := by
    rw [mom_eq hn0, sum_eq_add 0 (m + 1) (by omega)]
    · rw [if_pos ⟨-1, by push_cast; ring⟩, if_pos ⟨1, by push_cast; ring⟩]
      push_cast
      rw [Complex.cos]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
      rw [show I * (0 - ((m : ℂ) + 1)) * θ = -((m + 1) * θ) * I by ring, show I * (2 * ((m : ℂ) + 1) - (m + 1)) * θ = (m + 1) * θ * I by ring,
        pow_succ, show ((2 : ℂ)⁻¹) ^ m = 1 / 2 ^ m by rw [inv_pow, one_div]]
      field_simp; ring
    · intro c hc hne
      refine if_neg (fun hd => ?_)
      have hc1 : c ≤ m + 1 := Nat.lt_succ_iff.1 (mem_range.1 hc)
      have hz := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
      obtain ⟨t, ht⟩ := hn
      omega
    · intro h; exact absurd (mem_range.2 (by omega)) h
    · intro h; exact absurd (mem_range.2 (by omega)) h
  exact_mod_cast key

/-! ## The square, the hexagon and the pentagon -/

/-- **The square and the hexagon never tell ahead from behind**: every odd moment is zero, in every direction. -/
theorem square_hexagon (k : ℕ) (hk : Odd k) (θ : ℝ) : mom 4 k θ = 0 ∧ mom 6 k θ = 0 :=
  ⟨odd_vanish (by norm_num) hk (Or.inl (by decide)) θ, odd_vanish (by norm_num) hk (Or.inl (by decide)) θ⟩

/-- **The pentagon**: its moments `1, 2, 3, 4` are those of a circle, `0, 5/2, 0, 15/8`, and its fifth is `(5/16) cos 5θ`, not zero: the first term of the Taylor expansion that tells ahead from behind. -/
theorem pentagon (θ : ℝ) : mom 5 1 θ = 0 ∧ mom 5 2 θ = 5 / 2 ∧ mom 5 3 θ = 0 ∧ mom 5 4 θ = 15 / 8 ∧ mom 5 5 θ = 5 / 16 * Real.cos (5 * θ) := by
  refine ⟨odd_vanish (by norm_num) (by decide) (Or.inr (by norm_num)) θ, ?_, odd_vanish (by norm_num) (by decide) (Or.inr (by norm_num)) θ, ?_, ?_⟩
  · rw [even_circle (by norm_num) (by decide) (by norm_num)]; norm_num [Nat.choose]
  · rw [even_circle (by norm_num) (by decide) (by norm_num)]; norm_num [Nat.choose]
  · rw [odd_first (by decide)]; norm_num

theorem pentagon_fifth : mom 5 5 0 = 5 / 16 := by rw [(pentagon 0).2.2.2.2]; simp

/-- **Along a vertex the pentagon has three ahead and two behind.** -/
theorem pentagon_sides : 0 < Real.cos 0 ∧ 0 < Real.cos (2 * Real.pi / 5) ∧ Real.cos (4 * Real.pi / 5) < 0 ∧ Real.cos (6 * Real.pi / 5) < 0 ∧
    0 < Real.cos (8 * Real.pi / 5) := by
  have hp := Real.pi_pos
  have h1 : 0 < Real.cos (2 * Real.pi / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨by simp, h1, Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith),
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith), ?_⟩
  rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]; exact h1

end RH.PrimeSpeeds.Star
