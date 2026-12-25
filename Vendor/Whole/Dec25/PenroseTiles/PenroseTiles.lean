import Vendor.Whole.Dec19.HeckeDimension.GoldenJoin
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Dec25.SpinCharacters.OneFunction

/-!
# Penrose's tilings and Penrose's spin networks meet at `φ²`

Tom, 2026-12-25: "yeah lets see if we can prove some of his speculative stuff".

**Penrose, twice.** (1) His two tiles inflate by the matrix `(2 1; 1 1)`: each thick tile makes two thick and one thin, each thin tile one
of each. (2) His spin networks give a closed line of spin `n/2` a number, built from the number `d` of one loop by
`Δ_{n+1} = d Δ_n − Δ_{n−1}`; his own value is `d = −2` (L. Kauffman, *Spin networks and the bracket polynomial*).

**What the tree had.** `RH.SpinCharacters.symTr` (the recursion, under eight names, among them the Hecke eigenvalues at the powers of a
prime), `ladderS 5 = 4 cos²(π/5) = φ²` (`RH.HeckeDimension.ladderS_five_eq`), and the rung whose hole has surface gravities in the ratio
`φ²` (`RH.KerrComplexTime.foldKerr_golden`).

* `inflate_eigen`, **`inflation_is_ladder`**: the tiles inflate by `φ² = ladderS 5 = 4 cos²(π/5)`, the fifth of the numbers
  `4 cos²(π/n)` below `4`. `no_periodic`: no pair of whole numbers is kept in proportion by the inflation, so no periodic tiling is.
* `loop_penrose`: at `d = −2` a line of spin `n/2` counts `(−1)^n (n + 1)`, its states with a sign.
  **`loop_golden`**: at `d = φ`, whose square is the tiles' inflation, the line of spin `2` counts `0`, and the values repeat with a change
  of sign after five steps (`loop_golden_period`): four spins `0, ½, 1, 3/2` are left, with values `1, φ, φ, 1`.
* **`golden_prime`**: if a number `λ` of `ℚ(√5)` has `λ² = p φ²` for a prime `p`, then `p = 5`. So a Hecke eigenvalue of `ℚ(√5)` can carry
  the tiles' angle `π/5` only at the prime `5`. There `λ² − 5λ + 5 = 0` up to sign (`goldenLam`), and the Frobenius roots have
  `α^10 = 5^5` (`golden_supersingular`).
* **`golden_hole`**: the hole of rung `D = goldenLam` has surface gravities in the ratio `φ²`. One number, `(5 + √5)/2 = √5 φ`, is the
  rotation by `π/5` at `p = 5` (`√5 · 2cos(π/5)`) and the photon's boost at `q = φ²` (`q + 1`, `goldenLam_two_ways`).

**Triviality check.** `inflation_is_ladder` is `ladderS_five_eq` on the inflation matrix. `golden_hole` and `goldenLam_two_ways` rest on
the identity `φ + φ⁻¹ = √5`; no reason beyond it is claimed. `golden_prime` is the irrationality of `√p` and `√(5p)`.

What is not here: a tiling as a set of tiles in the plane (`no_periodic` is about the counts of the two tiles in a period), and the
operator algebra of A. Connes and V. Jones, in which `φ²` is the index of the tilings' inclusion; that reading is from the literature.
Computed, not proved: such eigenvalues occur, first at level `394` (LMFDB `394.2.a.d`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseTiles

open Real RH.SpinCharacters

/-! ## 1. The tiles -/

/-- The inflation of the counts of thick and thin tiles. -/
def inflate {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![2, 1; 1, 1]

/-- It is the square of Fibonacci's matrix. -/
theorem inflate_eq_sq {R : Type*} [CommRing R] : (inflate : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 1, 0] ^ 2 := by
  rw [pow_two, Matrix.mul_fin_two, inflate]
  congr 1
  norm_num

/-- **The tiles inflate by `φ²`**, at `φ` thick to one thin. -/
theorem inflate_eigen : (inflate : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![goldenRatio, 1] = goldenRatio ^ 2 • ![goldenRatio, 1] := by
  have h := goldenRatio_sq
  funext i
  fin_cases i <;> simp [inflate, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination -h

/-- **The inflation is the fifth rung of the ladder** `4 cos²(π/n)`. -/
theorem inflation_is_ladder :
    (inflate : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![goldenRatio, 1] = RH.HornWick.Cusp.ladderS 5 • ![goldenRatio, 1] := by
  rw [RH.HeckeDimension.ladderS_five_eq, inflate_eigen]

/-- `5 n² = m²` has only the zero solution in whole numbers. -/
theorem five_sq {m n : ℤ} (h : m ^ 2 = 5 * n ^ 2) : n = 0 := by
  by_contra hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h' : ((m : ℝ) / n) ^ 2 = 5 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn')]; exact_mod_cast h
  have h5 : √5 = |(m : ℝ) / n| := by rw [← h', Real.sqrt_sq_eq_abs]
  have hi : Irrational √5 := by simpa using Nat.prime_five.irrational_sqrt
  exact hi ⟨|(m : ℚ) / n|, by rw [h5]; push_cast; rfl⟩

/-- **No periodic tiling is kept by the inflation**: whole numbers `a`, `b` of thick and thin tiles in a period, kept in proportion, are
both `0`. -/
theorem no_periodic {a b : ℤ} {c : ℝ} (h1 : 2 * (a : ℝ) + b = c * a) (h2 : (a : ℝ) + b = c * b) : a = 0 ∧ b = 0 := by
  have h : ((2 * a - b) ^ 2 : ℤ) = 5 * b ^ 2 := by
    have : ((2 * (a : ℝ) - b) ^ 2) = 5 * (b : ℝ) ^ 2 := by linear_combination (-4 * (b : ℝ)) * h1 + (4 * (a : ℝ)) * h2
    exact_mod_cast this
  have hb := five_sq h
  subst hb
  refine ⟨?_, rfl⟩
  have : (2 * a) ^ 2 = 0 := by linear_combination h
  have := pow_eq_zero_iff two_ne_zero |>.1 this
  omega

/-! ## 2. The loops -/

/-- The value of a closed line of spin `n/2` when one loop counts `d`. -/
def loop (d : ℝ) (n : ℕ) : ℝ := symTr n d 1

theorem loop_succ_succ (d : ℝ) (n : ℕ) : loop d (n + 2) = d * loop d (n + 1) - loop d n := by
  simp [loop, symTr]

/-- **Penrose's own value**: at `d = −2` the line of spin `n/2` counts its `n + 1` states, with the sign `(−1)^n`. -/
theorem loop_penrose (n : ℕ) : loop (-2) n = (-1) ^ n * (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [loop, symTr]
  | one => simp [loop, symTr]; norm_num
  | more n h1 h2 => rw [loop_succ_succ, h1, h2]; push_cast; ring

/-- **At the tiles' loop `d = φ`** the values are `1, φ, φ, 1`, and the line of spin `2` counts `0`. -/
theorem loop_golden : loop goldenRatio 0 = 1 ∧ loop goldenRatio 1 = goldenRatio ∧ loop goldenRatio 2 = goldenRatio ∧
    loop goldenRatio 3 = 1 ∧ loop goldenRatio 4 = 0 := by
  have h := goldenRatio_sq
  have h2 : loop goldenRatio 2 = goldenRatio := by simp only [loop, symTr]; linear_combination h
  have h3 : loop goldenRatio 3 = 1 := by
    rw [loop_succ_succ, h2]; simp only [loop, symTr]; linear_combination h
  refine ⟨rfl, rfl, h2, h3, ?_⟩
  rw [loop_succ_succ, h2, h3]; ring

/-- After five steps the values repeat with a change of sign. -/
theorem loop_golden_period (n : ℕ) : loop goldenRatio (n + 5) = -loop goldenRatio n := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := loop_golden
  have h5 : loop goldenRatio 5 = -1 := by rw [loop_succ_succ, h4, h3]; ring
  have h6 : loop goldenRatio 6 = -goldenRatio := by rw [loop_succ_succ, h5, h4]; ring
  induction n using Nat.twoStepInduction with
  | zero => rw [h0]; exact h5
  | one => rw [h1]; exact h6
  | more n e1 e2 =>
    have e3 : loop goldenRatio (n + 2 + 5) = goldenRatio * loop goldenRatio (n + 1 + 5) - loop goldenRatio (n + 5) :=
      loop_succ_succ goldenRatio (n + 5)
    rw [e3, e1, e2, loop_succ_succ]; ring

/-! ## 3. The prime of the tiles -/

/-- `(5 + √5)/2`. -/
def goldenLam : ℝ := (5 + √5) / 2

theorem sqrt_five_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `λ² = 5 φ²` and `λ² − 5λ + 5 = 0`. -/
theorem goldenLam_sq : goldenLam ^ 2 = 5 * goldenRatio ^ 2 ∧ goldenLam ^ 2 - 5 * goldenLam + 5 = 0 := by
  have h := sqrt_five_sq
  unfold goldenLam goldenRatio
  constructor
  · linear_combination -h
  · linear_combination (1 / 4) * h

/-- **One number, two readings**: the rotation by `π/5` at the prime `5`, `√5 · 2cos(π/5)`, and the photon `q + 1` at `q = φ²`. -/
theorem goldenLam_two_ways : goldenLam = √5 * (2 * cos (π / 5)) ∧ goldenLam = goldenRatio ^ 2 + 1 := by
  have h := sqrt_five_sq
  constructor
  · rw [cos_pi_div_five, goldenLam]; linear_combination (-1 / 2) * h
  · unfold goldenLam goldenRatio; linear_combination (-1 / 4) * h

/-- **Only the prime `5` carries the tiles' number**: `λ² = p φ²` with `λ = r + s√5`, `r`, `s` rational, forces `p = 5`. -/
theorem golden_prime {p : ℕ} (hp : p.Prime) (r s : ℚ) (h : ((r : ℝ) + s * √5) ^ 2 = p * goldenRatio ^ 2) : p = 5 := by
  have h5 := sqrt_five_sq
  have hi : Irrational √5 := by simpa using Nat.prime_five.irrational_sqrt
  -- `λ/φ = u + v√5` has square `p`
  obtain ⟨u, v, hu, hv⟩ : ∃ u v : ℚ, u = (5 * s - r) / 2 ∧ v = (r - s) / 2 := ⟨_, _, rfl, rfl⟩
  have hφ : (goldenRatio : ℝ) * ((√5 - 1) / 2) = 1 := by unfold goldenRatio; linear_combination (1 / 4) * h5
  have huv : ((u : ℝ) + v * √5) ^ 2 = p := by
    have e : (u : ℝ) + v * √5 = (r + s * √5) * ((√5 - 1) / 2) := by
      rw [hu, hv]; push_cast; linear_combination (-(s : ℝ) / 2) * h5
    rw [e, mul_pow, h]
    linear_combination (p : ℝ) * (goldenRatio * ((√5 - 1) / 2) + 1) * hφ
  have hmix : u * v = 0 := by
    by_contra hne
    refine hi ⟨(p - u ^ 2 - 5 * v ^ 2) / (2 * (u * v)), ?_⟩
    have hne' : (2 * ((u : ℝ) * v)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hne
    push_cast
    rw [div_eq_iff hne']
    linear_combination -huv + (v : ℝ) ^ 2 * h5
  rcases mul_eq_zero.1 hmix with h0 | h0
  · -- `5 v² = p`, so `(5v)² = 5p`
    rw [h0] at huv
    have hq : (5 * v) ^ 2 = ((5 * p : ℕ) : ℚ) := by
      have : ((5 * (v : ℝ)) ^ 2) = 5 * p := by push_cast at huv; linear_combination 5 * huv - 5 * (v : ℝ) ^ 2 * h5
      have h' : (((5 * v) ^ 2 : ℚ) : ℝ) = (((5 * p : ℕ) : ℚ) : ℝ) := by push_cast; exact this
      exact_mod_cast h'
    have hsq : IsSquare (5 * p : ℕ) := Rat.isSquare_natCast_iff.1 ⟨5 * v, by rw [← hq]; ring⟩
    obtain ⟨m, hm⟩ := hsq
    have h5m : 5 ∣ m := by
      have : 5 ∣ m * m := ⟨p, hm.symm⟩
      exact (Nat.prime_five.dvd_mul.1 this).elim id id
    obtain ⟨k, rfl⟩ := h5m
    have : p = 5 * (k * k) := by
      have h7 : 5 * p = 5 * (5 * (k * k)) := by rw [hm]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h7
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 ⟨_, this⟩).symm
  · -- `u² = p`
    exfalso
    rw [h0] at huv
    have hq : u ^ 2 = ((p : ℕ) : ℚ) := by
      have : (((u ^ 2 : ℚ)) : ℝ) = (((p : ℕ) : ℚ) : ℝ) := by push_cast at huv ⊢; linear_combination huv
      exact_mod_cast this
    have hsq : IsSquare p := Rat.isSquare_natCast_iff.1 ⟨u, by rw [← hq]; ring⟩
    exact Irreducible.not_isSquare hp hsq

/-- **At `5` the tiles' Frobenius is a root of unity**: `α² − λα + 5 = 0` with `λ = (5 + √5)/2` gives `α^10 = 5^5`. -/
theorem golden_supersingular {α : ℂ} (h : α ^ 2 - (goldenLam : ℂ) * α + 5 = 0) : α ^ 10 = 5 ^ 5 := by
  have hl : (goldenLam : ℂ) ^ 2 - 5 * goldenLam + 5 = 0 := by exact_mod_cast goldenLam_sq.2
  generalize (goldenLam : ℂ) = l at *
  have hg : α ^ 4 - 5 * α ^ 3 + 15 * α ^ 2 - 25 * α + 25 = 0 := by
    linear_combination (α ^ 2 + 5 + l * α - 5 * α) * h + α ^ 2 * hl
  linear_combination (α ^ 2 - 5) * (α ^ 4 + 5 * α ^ 3 + 15 * α ^ 2 + 25 * α + 25) * hg

/-- **The hole of the tiles**: the hole of rung `D = (5 + √5)/2` has surface gravities in the ratio `φ²`, the tiles' inflation. -/
theorem golden_hole : RH.KerrComplexTime.km (goldenLam / 4) (√(goldenLam - 1) / 2) /
    RH.KerrComplexTime.kp (goldenLam / 4) (√(goldenLam - 1) / 2) = goldenRatio ^ 2 := by
  refine (RH.KerrComplexTime.foldKerr_golden ?_).2 goldenLam_sq.2
  have : 0 ≤ √5 := Real.sqrt_nonneg 5
  unfold goldenLam
  linarith

end RH.PenroseTiles

#print axioms RH.PenroseTiles.inflation_is_ladder
#print axioms RH.PenroseTiles.no_periodic
#print axioms RH.PenroseTiles.loop_penrose
#print axioms RH.PenroseTiles.loop_golden
#print axioms RH.PenroseTiles.loop_golden_period
#print axioms RH.PenroseTiles.golden_prime
#print axioms RH.PenroseTiles.golden_supersingular
#print axioms RH.PenroseTiles.golden_hole
