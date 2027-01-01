import Vendor.Whole.Dec31.PrimePlaquette.PrimePlaquette

/-!
# The prime's two readings: not the Weil group alone, and not the network

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*: paper III (*Local Weil groups and
ramification*), §1.4 and Corollary 2.2, and the guide, §1.3, "Detecting the SU(2) factor". At a prime `p` the curve
`y² + xy = x³ + p` (a split node) gives the first two averaged return traces `p^(−1/2)` and `p^(−1)`. If only the Weil
group acted, they would be `tr B` and `tr B²` for one `B ∈ SL₂(ℂ)`, and Cayley–Hamilton forces `tr B² = (tr B)² − 2`.
The first reading, not zero, says the doublet is seen at all.

Proved here, with no hypothesis:

* **`trace_sq_two`**: `tr B² = (tr B)² − 2 det B` for `2 × 2` matrices.
* **`no_weil_matrix`**: no `B` of determinant one has `tr B = x` and `tr B² = x²`, for any `x`.
* **`doublet_reading`**: on the tree's prime plaquette (`RH.PrimePlaquette.returnLaw`), the `j`-th return's trace on the
  doublet is `q^(−j/2)` (`2 · ratio 1`, from `returnLaw_ratio`).
* **`prime_is_not_weil`**: those readings at `j = 1, 2` are `x`, `x²`, so no single `SL₂` matrix gives them.
* **`prime_not_network`**: the prime's doublet reading is not zero; the network's (`RH.WilsonLoops.heckeLaw`, the
  Kesten–McKay law, the prime with the centre forgotten, `network_is_even_half`) is zero at every area.

**What it teaches.** The prime's own symmetry is `SU(2)` with its centre: the first reading excludes the quotient
`SO(3)` that the network of degree `q + 1` sees, and the second excludes the Weil group alone. OpenAI's paper X.A proves
that no factor of the global kernel loses its centre; here is the one-prime version on the tree's own laws.

**Not proved here.** That the curve `y² + xy = x³ + p` gives these readings on OpenAI's curve (their Proposition 2.1 with
modularity). The readings here are the tree's plaquette at `r = q^(−j/2)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeLegs

open Real RH.PrimePlaquette RH.WilsonLoops

/-- **Cayley–Hamilton in rank two.** -/
theorem trace_sq_two (B : Matrix (Fin 2) (Fin 2) ℂ) : (B ^ 2).trace = B.trace ^ 2 - 2 * B.det := by
  rw [Matrix.det_fin_two]
  simp [pow_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **No `SL₂` matrix has power traces `x`, `x²`.** -/
theorem no_weil_matrix (x : ℂ) :
    ¬∃ B : Matrix (Fin 2) (Fin 2) ℂ, B.det = 1 ∧ B.trace = x ∧ (B ^ 2).trace = x ^ 2 := by
  rintro ⟨B, h1, h2, h3⟩
  rw [trace_sq_two, h1, h2] at h3
  have : (2 : ℂ) = 0 := by linear_combination -h3
  norm_num at this

theorem rad_pow_lt {q : ℝ} (hq : 1 < q) {j : ℕ} (hj : 1 ≤ j) : |rad q ^ j| < 1 := by
  rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (rad_lt hq) (by omega)

/-- **The `j`-th reading on the doublet is `q^(−j/2)`.** -/
theorem doublet_reading {q : ℝ} (hq : 1 < q) {j : ℕ} (hj : 1 ≤ j) :
    2 * (returnLaw (rad q ^ j)).ratio 1 = rad q ^ j := by
  rw [returnLaw_ratio (rad_pow_lt hq hj)]
  push_cast; ring

/-- **The prime is not the Weil group alone**: its first two readings are not the power traces of any `SL₂` matrix. -/
theorem prime_is_not_weil {q : ℝ} (hq : 1 < q) :
    ¬∃ B : Matrix (Fin 2) (Fin 2) ℂ, B.det = 1 ∧ B.trace = ((2 * (returnLaw (rad q ^ 1)).ratio 1 : ℝ) : ℂ) ∧
      (B ^ 2).trace = ((2 * (returnLaw (rad q ^ 2)).ratio 1 : ℝ) : ℂ) := by
  rw [doublet_reading hq le_rfl, doublet_reading hq (by norm_num)]
  have : ((rad q ^ 2 : ℝ) : ℂ) = ((rad q ^ 1 : ℝ) : ℂ) ^ 2 := by push_cast; ring
  rw [this]
  exact no_weil_matrix _

/-- **The prime is not the network**: the prime sees the doublet, the network (`heckeLaw`) does not, at any area. -/
theorem prime_not_network {q : ℝ} (hq : 1 < q) :
    (returnLaw (rad q)).ratio 1 ≠ 0 ∧ ∀ n : ℕ, ((heckeLaw q).pow n).ratio 1 = 0 := by
  refine ⟨?_, fun n => hecke_fundamental_loop hq n⟩
  rw [returnLaw_ratio (rad_lt hq)]
  have : 0 < rad q := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  positivity

end RH.HeckeLegs

#print axioms RH.HeckeLegs.trace_sq_two
#print axioms RH.HeckeLegs.no_weil_matrix
#print axioms RH.HeckeLegs.doublet_reading
#print axioms RH.HeckeLegs.prime_is_not_weil
#print axioms RH.HeckeLegs.prime_not_network
