import Vendor.Whole.Dec21.FrontierDeSitter.WallLattice
import Vendor.Whole.Dec18.TurokCmHartnollMp.FriedmannBilliard
import Vendor.Whole.Dec18.TurokCmHartnollMp.TurokRecent

/-!
# Hartnoll–Yang's three walls are the simple roots of AE₃, in the pairing of the E₁₀ walls

`pairD d` is the pairing of two walls on `d` logarithmic scale factors, `∑ wᵢw′ᵢ − (∑ w)(∑ w′)/(d − 1)` (the inverse DeWitt
form). `RH.WallLattice.pair`, the pairing of the M-theory energy walls, is `pairD 10` (`pair_eq_pairD`).

* `ae3_gram`: at `d = 3` the walls `2β₁` (curvature), `β₂ − β₁`, `β₃ − β₂` of Hartnoll–Yang's table have Gram matrix the
  Cartan matrix of AE₃ = A₁⁺⁺, `[[2, −2, 0], [−2, 2, −1], [0, −1, 2]]`.
* `reflect_curv`, `reflect_half`, `reflect_unit`: the reflection of the scale factors `(β₁, β₂, β₃)` of `RH.Vesica` in
  each wall is the reflection of the point `x + iy` of the half plane in `x = 0`, in `x = ½`, and in `|z| = 1`.
* `dewitt_reflect`, `reflect_hyperboloid`: the three reflections keep `β₁β₂ + β₂β₃ + β₃β₁`, the hyperboloid
  `RH.TurokRecent.beta_dewitt` on which the exponents lie.
* `turok_walls`, `turok_chamber`: at Boyle–Turok's universe `(λ, κ, r)` (`RH.FriedmannBilliard.pt`) the walls are
  proportional to `6κ`, `2λ − 6κ`, `2r − 2λ`; the Weyl chamber is `0 ≤ 3κ ≤ λ ≤ r`, the table of `RH.FriedmannBilliard`.

Why it is here: it puts Hartnoll–Yang's billiard (the `ℝ` rung, `RH.BilliardBound`, `PGL₂(ℤ)`) and the walls of the M-theory
vacuum (the `𝕆` rung, `RH.WallLattice`, `E₁₀`) on one pairing, the first and last rungs of `RH.SelbergHalf.ladder_axes`.
-/

set_option autoImplicit false

namespace RH.WallLattice

open RH.Vesica (β₁ β₂ β₃)
open RH.FriedmannBilliard (pt)

/-! ## 1. One pairing for every number of scale factors -/

/-- The pairing of two walls on `d` logarithmic scale factors: `∑ wᵢw′ᵢ − (∑ w)(∑ w′)/(d − 1)`. -/
def pairD (d : ℕ) (a b : Fin d → ℚ) : ℚ := ∑ i, a i * b i - (∑ i, a i) * (∑ i, b i) / ((d : ℚ) - 1)

/-- **The pairing of the M-theory energy walls is the ten-scale-factor case.** -/
theorem pair_eq_pairD : pair = pairD 10 := by
  funext a b
  unfold pair pairD
  norm_num

/-! ## 2. The walls of Hartnoll–Yang's table -/

/-- Hartnoll–Yang's three walls as linear forms in `(β₁, β₂, β₃)`: the curvature wall `2β₁` and the symmetry walls
`β₂ − β₁`, `β₃ − β₂`. -/
def wall3 : Fin 3 → Fin 3 → ℚ := ![![2, 0, 0], ![-1, 1, 0], ![0, -1, 1]]

/-- The Cartan matrix of AE₃ = A₁⁺⁺. -/
def cartanAE3 : Fin 3 → Fin 3 → ℚ := ![![2, -2, 0], ![-2, 2, -1], ![0, -1, 2]]

/-- **The walls are the simple roots of AE₃**: their Gram matrix in the three-scale-factor pairing is AE₃'s Cartan
matrix (all three have norm 2, so Gram and Cartan agree). -/
theorem ae3_gram : ∀ i j, pairD 3 (wall3 i) (wall3 j) = cartanAE3 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pairD, wall3, cartanAE3, Fin.sum_univ_three] <;> norm_num

/-- Each wall has norm 2. -/
theorem wall3_norm (i : Fin 3) : pairD 3 (wall3 i) (wall3 i) = 2 := by
  rw [ae3_gram]
  fin_cases i <;> simp [cartanAE3]

/-! ## 3. The reflections -/

/-- The value of a wall on the scale factors. -/
noncomputable def on3 (w : Fin 3 → ℚ) (b : Fin 3 → ℝ) : ℝ := ∑ i, (w i : ℝ) * b i

/-- The reflection of the scale factors in the wall `w`: `b − (2w(b)/⟨w, w⟩) w♯`, where `w♯ = w − (∑ w)/2 · (1, 1, 1)` is the
vector the DeWitt form makes of `w`. -/
noncomputable def reflect3 (w : Fin 3 → ℚ) (b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => b i - 2 * on3 w b / (pairD 3 w w : ℝ) * ((w i : ℝ) - (∑ j, (w j : ℝ)) / 2)

/-- Hartnoll–Yang's exponents at the point `x + iy` (`RH.Vesica`). -/
noncomputable def betaVec (s x y : ℝ) : Fin 3 → ℝ := ![β₁ s x y, β₂ s x y, β₃ s x y]

/-- **The reflection in the curvature wall is `x ↦ −x`**: `(β₁, β₂, β₃) ↦ (−β₁, β₂ + 2β₁, β₃ + 2β₁)`. -/
theorem reflect_curv (s x y : ℝ) : reflect3 (wall3 0) (betaVec s x y) = betaVec s (-x) y := by
  have hn : (pairD 3 (wall3 0) (wall3 0) : ℝ) = 2 := by rw [wall3_norm]; norm_num
  funext i
  unfold reflect3
  rw [hn]
  fin_cases i <;>
    simp [on3, betaVec, wall3, Fin.sum_univ_three, β₁, β₂, β₃] <;> ring

/-- **The reflection in `β₂ − β₁` is `x ↦ 1 − x`** (`RH.Vesica.reflect_half`): it exchanges `β₁` and `β₂`. -/
theorem reflect_half (s x y : ℝ) : reflect3 (wall3 1) (betaVec s x y) = betaVec s (1 - x) y := by
  have hn : (pairD 3 (wall3 1) (wall3 1) : ℝ) = 2 := by rw [wall3_norm]; norm_num
  obtain ⟨h1, h2, h3⟩ := RH.Vesica.reflect_half s x y
  funext i
  unfold reflect3
  rw [hn]
  fin_cases i <;> simp [on3, betaVec, wall3, Fin.sum_univ_three, h1, h2, h3] <;> ring

/-- **The reflection in `β₃ − β₂` is `z ↦ z/|z|²`** (`RH.Vesica.reflect_unit`): it exchanges `β₂` and `β₃`. -/
theorem reflect_unit (s x y : ℝ) (hy : y ≠ 0) :
    reflect3 (wall3 2) (betaVec s x y) = betaVec s (x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) := by
  have hn : (pairD 3 (wall3 2) (wall3 2) : ℝ) = 2 := by rw [wall3_norm]; norm_num
  obtain ⟨h1, h2, h3⟩ := RH.Vesica.reflect_unit s x y hy
  funext i
  unfold reflect3
  rw [hn]
  fin_cases i <;> simp [on3, betaVec, wall3, Fin.sum_univ_three, h1, h2, h3] <;> ring

/-- The quadratic `β₁β₂ + β₂β₃ + β₃β₁`, minus half the DeWitt norm of the scale factors. -/
def dewitt (b : Fin 3 → ℝ) : ℝ := b 0 * b 1 + b 1 * b 2 + b 2 * b 0

/-- **The reflections keep the DeWitt form.** -/
theorem dewitt_reflect (i : Fin 3) (b : Fin 3 → ℝ) : dewitt (reflect3 (wall3 i) b) = dewitt b := by
  have hn : (pairD 3 (wall3 i) (wall3 i) : ℝ) = 2 := by rw [wall3_norm]; norm_num
  unfold dewitt reflect3
  rw [hn]
  fin_cases i <;> simp [on3, wall3, Fin.sum_univ_three] <;> ring

/-- **The hyperboloid of the exponents is kept**: `β₁β₂ + β₂β₃ + β₃β₁ = s²` (`RH.TurokRecent.beta_dewitt`) holds after each
reflection. -/
theorem reflect_hyperboloid (i : Fin 3) {s x y : ℝ} (hy : y ≠ 0) :
    dewitt (reflect3 (wall3 i) (betaVec s x y)) = s ^ 2 := by
  rw [dewitt_reflect]
  have := RH.TurokRecent.beta_dewitt (s := s) (x := x) hy
  simpa [dewitt, betaVec] using this

/-! ## 4. Turok's universes -/

/-- **The walls at a universe `(λ, κ, r)`** (`RH.FriedmannBilliard.beta_pt`): with `c = s/(2λ Im pt)`, the curvature wall
is `c·6κ`, the wall `β₂ − β₁` is `c(2λ − 6κ)`, the wall `β₃ − β₂` is `c(2r − 2λ)`. -/
theorem turok_walls {lam κ r : ℝ} (s : ℝ) (hl : 0 < lam) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    on3 (wall3 0) (betaVec s (pt lam κ r).re (pt lam κ r).im) = s / (2 * lam * (pt lam κ r).im) * (6 * κ) ∧
      on3 (wall3 1) (betaVec s (pt lam κ r).re (pt lam κ r).im) =
        s / (2 * lam * (pt lam κ r).im) * (2 * lam - 6 * κ) ∧
      on3 (wall3 2) (betaVec s (pt lam κ r).re (pt lam κ r).im) =
        s / (2 * lam * (pt lam κ r).im) * (2 * r - 2 * lam) := by
  obtain ⟨h1, h2, h3⟩ := RH.FriedmannBilliard.beta_pt s hl hcf
  refine ⟨?_, ?_, ?_⟩ <;> simp [on3, betaVec, wall3, Fin.sum_univ_three, h1, h2, h3] <;> ring

/-- **The Weyl chamber is Turok's table**: for `s > 0` a close-to-flat universe has all three walls nonnegative exactly
when `0 ≤ 3κ ≤ λ ≤ r`. -/
theorem turok_chamber {lam κ r s : ℝ} (hs : 0 < s) (hl : 0 < lam) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    (∀ i, 0 ≤ on3 (wall3 i) (betaVec s (pt lam κ r).re (pt lam κ r).im)) ↔ 0 ≤ 3 * κ ∧ 3 * κ ≤ lam ∧ lam ≤ r := by
  obtain ⟨e0, e1, e2⟩ := turok_walls s hl hcf
  have hc : 0 < s / (2 * lam * (pt lam κ r).im) := by
    have := RH.FriedmannBilliard.pt_im_pos hl hcf
    positivity
  constructor
  · intro h
    have a0 := h 0
    have a1 := h 1
    have a2 := h 2
    rw [e0] at a0
    rw [e1] at a1
    rw [e2] at a2
    have b0 := (mul_nonneg_iff_of_pos_left hc).1 a0
    have b1 := (mul_nonneg_iff_of_pos_left hc).1 a1
    have b2 := (mul_nonneg_iff_of_pos_left hc).1 a2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · show 0 ≤ on3 (wall3 0) _
      rw [e0]; exact mul_nonneg hc.le (by linarith)
    · show 0 ≤ on3 (wall3 1) _
      rw [e1]; exact mul_nonneg hc.le (by linarith)
    · show 0 ≤ on3 (wall3 2) _
      rw [e2]; exact mul_nonneg hc.le (by linarith)

/-- **The two ends of the billiard ladder on one pairing**: the M-theory walls' pairing is the ten-scale-factor case, and at
three scale factors Hartnoll–Yang's walls are AE₃'s simple roots, whose reflections are the table's. -/
theorem ae3_walls :
    pair = pairD 10 ∧ (∀ i j, pairD 3 (wall3 i) (wall3 j) = cartanAE3 i j) ∧
      (∀ s x y : ℝ, reflect3 (wall3 0) (betaVec s x y) = betaVec s (-x) y ∧
        reflect3 (wall3 1) (betaVec s x y) = betaVec s (1 - x) y ∧
        (y ≠ 0 → reflect3 (wall3 2) (betaVec s x y) = betaVec s (x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)))) :=
  ⟨pair_eq_pairD, ae3_gram, fun s x y => ⟨reflect_curv s x y, reflect_half s x y, reflect_unit s x y⟩⟩

end RH.WallLattice
