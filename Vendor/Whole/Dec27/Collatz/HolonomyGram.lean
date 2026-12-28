import Vendor.Whole.Dec27.Collatz.Holonomy

/-!
# The Gram of a loop: the holonomy is a similitude of the form of its two fixed points

Tom, 2026-12-28: "did you check out the gram as well".

**What was there.** The holonomy of a word, `H = (3^m S; 0 2^k)` (`holo_eq`); every trace of it sees only the counts
(`holo_trace_eq_of_count`); a cycle is `H` scalar mod its gap (`cycle_iff_holo_scalar`). The tree's Grams: lattice Grams
(`RH.GrossLattice.grossGram`, `RH.BrandtTower.gramForm`, the Niemeier classes), the invariant Gram of the symmetric powers
(`RH.EichlerHurwitz.gram`), Weil's positivity Gram (`RH.ConnectWeil.gram`), reduced binary forms of discriminants `−3`, `−4`
(`Thermo47.redForms_neg3`, `redForms_neg4`); the Frey discriminant `16 (3^m G 2^k)²` (`freyWord_up`).

**The loop's form.** The Möbius map of `H` fixes `∞` and the loop point `S/G`, `G = 2^k − 3^m`. The binary form with those two
roots, `Q_w = G xy − S y²`, has the Gram `B_w = (0 G; G −2S)` (`loopGram`) of determinant `−G²` (`loopGram_det`): the gap part of
the Frey discriminant.

* **`holo_similitude`**: `Hᵀ B_w H = 3^m 2^k · B_w`. The holonomy of every word is a similitude of the Gram of its own loop, with
  multiplier `det H = 3^m 2^k`, the abelian part.
* **`shift_gram`**: under the unipotent change `u_t = (1 t; 0 1)`, `u_tᵀ B_w u_t = (0 G; G 2(Gt − S))`.
* **`cycle_iff_gram`**: a pattern with `3^m < 2^K` carries a whole-number cycle exactly when some shift makes `B_w` equal to `G`
  times the hyperbolic plane `(0 1; 1 0)`; the shift is then by the cycle's own start, `t = S/G`.

**What it teaches.** The corner `S` is the Gram's one off-hyperbolic entry. Its determinant `−G²` and the multiplier
`3^m 2^k` are abelian, the counts again; whether the Gram is `G` times the hyperbolic plane is the order. A cycle is a loop whose
form splits over `ℤ` as `G` times the hyperbolic plane, the lattice `ℤ²` with the form of the loop's fixed points being `G`
times the split unimodular plane.

**Triviality check.** `holo_similitude` is a `2 × 2` product (`G − 2^k = −3^m`); `shift_gram` is one product; `cycle_iff_gram` is
`pattern_cycle_iff` with `t = S/G`. **Not here:** the genus or class of `Q_w` beyond this split test.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-- The gap `G = 2^k − 3^m` of the first `k` letters, in `ℤ`. -/
def gapZ (ε : ℕ → Bool) (k : ℕ) : ℤ := 2 ^ k - 3 ^ patOdd ε k

/-- **The Gram of the loop's form** `Q_w = G xy − S y²`, the form whose roots are the two fixed points `∞` and `S/G`. -/
def loopGram (ε : ℕ → Bool) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, gapZ ε k; gapZ ε k, -2 * (patGap ε k : ℤ)]

/-- **Its determinant is `−G²`**, the gap part of the Frey discriminant. -/
theorem loopGram_det (ε : ℕ → Bool) (k : ℕ) : (loopGram ε k).det = -(gapZ ε k) ^ 2 := by
  rw [loopGram]
  convert Matrix.det_fin_two_of (0 : ℤ) (gapZ ε k) (gapZ ε k) (-2 * (patGap ε k : ℤ)) using 2
  ring

/-- **The holonomy is a similitude of the Gram of its own loop**, with multiplier `det H = 3^m 2^k`. -/
theorem holo_similitude (ε : ℕ → Bool) (k : ℕ) :
    (holo ε k).transpose * loopGram ε k * holo ε k = ((3 : ℤ) ^ patOdd ε k * 2 ^ k) • loopGram ε k := by
  rw [holo_eq, loopGram, gapZ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **The unipotent shift** `u_t = (1 t; 0 1)`: `u_tᵀ B_w u_t = (0 G; G 2(Gt − S))`. -/
theorem shift_gram (ε : ℕ → Bool) (k : ℕ) (t : ℤ) :
    (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * loopGram ε k * !![1, t; 0, 1] =
      !![0, gapZ ε k; gapZ ε k, 2 * (gapZ ε k * t - patGap ε k)] := by
  rw [loopGram]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **A pattern carries a whole-number cycle exactly when a shift makes the loop's Gram `G` times the hyperbolic plane.** -/
theorem cycle_iff_gram (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ∃ t : ℤ, (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * loopGram ε K * !![1, t; 0, 1] =
        gapZ ε K • !![0, 1; 1, 0] := by
  rw [pattern_cycle_iff ε hlt]
  simp_rw [shift_gram]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gapZ] <;> linear_combination -ht
  · rintro ⟨t, ht⟩
    have h := congrFun (congrFun ht 1) 1
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, mul_zero] at h
    unfold gapZ at h
    exact ⟨t, by linarith⟩

end RH.Collatz
