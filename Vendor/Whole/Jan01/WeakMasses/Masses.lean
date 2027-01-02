import Vendor.Whole.Dec30.ThesisCh8.Generations

/-!
# Light has no mass exactly if empty space has no charge

**In plain words.** Four fields carry the weak force and light: three of `SU(2)`, with the strength `g`, and one of hypercharge, with the strength `g'`. Empty space may be filled with Higgs fields, each a pair of numbers. To turn such a pair costs something, and that cost is a mass. One mixture of the four turns a pair only by its electric charge. So it costs nothing exactly if what fills empty space has no charge: that mixture is light. Then the other three are heavy, and two of their masses are tied.

* `turn`: what the four fields do to a pair with the hypercharge `Y`. `cost`: the sum of the squares over any number of pairs.
* **`light_cost`**: the mixture `(0, 0, g'A, gA)` costs `(g g' A)² Σ ‖Q φ‖²`, `Q = T₃ + Y`. **`light_free_iff`**: nothing exactly if every pair is neutral.
* **`masses`**: then the cost is `m_W² (W₁² + W₂²) + m_Z² Z²` with `m_W² = g² v²/4`, `m_Z² = (g² + g'²) v²/4`, `Z = (g W₃ − g' B)/√(g² + g'²)`, `v² = Σ ‖φ‖²`, for any number of pairs. **`only_light`**: no other mixture is free.
* **`ratio`**: `m_W² = m_Z² cos²θ`. **`ratio_one_coupling`**: where the couplings are one, `3 g² = 5 g'²` (`sin²θ = 3/8`, `RH.ThesisCh8.charges_cancel`), `m_W² = ⅝ m_Z²`.
* **`e8_neutral`**: of the ten of `E₈` that are not matter exactly two have no charge, one in each Higgs pair, with `Y = ∓½`. So `E₈`'s own Higgs fields can fill empty space and leave light free.

**What it is not.** That empty space is filled, and how much, is put in; `g`, `g'` and `v` stay free. The costs are those of the classical action, for fields that are the same everywhere. Measured is `m_W²/m_Z² = 0.777`, at the couplings of that scale; `⅝` is for the scale where they are one, and no running is computed here. Glashow, Weinberg and Salam, 1961 to 1968.

Lead: `ElectroweakMass` of github.com/emad-ii/physics, pull request 10, for one pair.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakMasses

open Matrix Complex

/-- What the fields `W₁, W₂, W₃` and `B` do to a pair with the hypercharge `Y`. -/
def turn (g g' Y W₁ W₂ W₃ B : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((g * W₃ / 2 + g' * B * Y : ℝ) : ℂ), ((g * W₁ / 2 : ℝ) : ℂ) - ((g * W₂ / 2 : ℝ) : ℂ) * I; ((g * W₁ / 2 : ℝ) : ℂ) + ((g * W₂ / 2 : ℝ) : ℂ) * I, ((-(g * W₃ / 2) + g' * B * Y : ℝ) : ℂ)]

/-- The size of a pair. -/
def size (φ : Fin 2 → ℂ) : ℝ := ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2

/-- The electric charge `Q = T₃ + Y` on a pair. -/
def charged (Y : ℝ) (φ : Fin 2 → ℂ) : Fin 2 → ℂ := ![((1 / 2 + Y : ℝ) : ℂ) * φ 0, ((-(1 / 2) + Y : ℝ) : ℂ) * φ 1]

variable {ι : Type*} [Fintype ι] (Y : ι → ℝ) (φ : ι → Fin 2 → ℂ) (g g' : ℝ)

/-- **What the four fields cost** in a space filled with the pairs `φ`. -/
def cost (W₁ W₂ W₃ B : ℝ) : ℝ := ∑ i, size (turn g g' (Y i) W₁ W₂ W₃ B *ᵥ φ i)

theorem size_eq_zero {φ : Fin 2 → ℂ} : size φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    have h0 : ‖φ 0‖ ^ 2 = 0 := by unfold size at h; nlinarith [sq_nonneg ‖φ 0‖, sq_nonneg ‖φ 1‖]
    have h1 : ‖φ 1‖ ^ 2 = 0 := by unfold size at h; nlinarith [sq_nonneg ‖φ 0‖, sq_nonneg ‖φ 1‖]
    funext i; fin_cases i
    · simpa using h0
    · simpa using h1
  · rintro rfl; simp [size]

theorem size_nonneg (φ : Fin 2 → ℂ) : 0 ≤ size φ := by unfold size; positivity

/-- **Light turns a pair by its charge.** -/
theorem light_cost (A : ℝ) : cost Y φ g g' 0 0 (g' * A) (g * A) = (g * g' * A) ^ 2 * ∑ i, size (charged (Y i) (φ i)) := by
  rw [cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : (turn g g' (Y i) 0 0 (g' * A) (g * A) *ᵥ φ i) 0 = ((g * g' * A : ℝ) : ℂ) * charged (Y i) (φ i) 0 := by
    simp [turn, charged, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have e1 : (turn g g' (Y i) 0 0 (g' * A) (g * A) *ᵥ φ i) 1 = ((g * g' * A : ℝ) : ℂ) * charged (Y i) (φ i) 1 := by
    simp [turn, charged, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [size, e0, e1, norm_mul, norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, size]; ring

/-- **Light has no mass exactly if what fills empty space has no charge.** -/
theorem light_free_iff (hg : g ≠ 0) (hg' : g' ≠ 0) : (∀ A, cost Y φ g g' 0 0 (g' * A) (g * A) = 0) ↔ ∀ i, charged (Y i) (φ i) = 0 := by
  constructor
  · intro h i
    have h1 := h 1
    rw [light_cost] at h1
    have s := (mul_eq_zero.1 h1).resolve_left (by positivity)
    exact size_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => size_nonneg _).1 s i (Finset.mem_univ i))
  · intro h A
    rw [light_cost, Finset.sum_eq_zero fun i _ => size_eq_zero.2 (h i), mul_zero]

/-- The squared mass of the `W`. -/
def mW2 (v2 : ℝ) : ℝ := g ^ 2 * v2 / 4
/-- The squared mass of the `Z`. -/
def mZ2 (v2 : ℝ) : ℝ := (g ^ 2 + g' ^ 2) * v2 / 4

/-- **The masses**: for any number of pairs with the hypercharge `±½` and no charge. -/
theorem masses (hg : g ≠ 0) (hY : ∀ i, Y i = 1 / 2 ∨ Y i = -(1 / 2)) (h0 : ∀ i, charged (Y i) (φ i) = 0) (W₁ W₂ W₃ B : ℝ) :
    cost Y φ g g' W₁ W₂ W₃ B = mW2 g (∑ i, size (φ i)) * (W₁ ^ 2 + W₂ ^ 2) + mZ2 g g' (∑ i, size (φ i)) * ((g * W₃ - g' * B) / √(g ^ 2 + g' ^ 2)) ^ 2 := by
  have hp : 0 < g ^ 2 + g' ^ 2 := by positivity
  have one : ∀ i, size (turn g g' (Y i) W₁ W₂ W₃ B *ᵥ φ i) = (g ^ 2 / 4 * (W₁ ^ 2 + W₂ ^ 2) + (g * W₃ - g' * B) ^ 2 / 4) * size (φ i) := fun i => by
    have c0 := congrFun (h0 i) 0
    have c1 := congrFun (h0 i) 1
    have n1 : ‖((g * W₁ / 2 : ℝ) : ℂ) - ((g * W₂ / 2 : ℝ) : ℂ) * I‖ ^ 2 = g ^ 2 / 4 * (W₁ ^ 2 + W₂ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, show ((g * W₁ / 2 : ℝ) : ℂ) - ((g * W₂ / 2 : ℝ) : ℂ) * I = ((g * W₁ / 2 : ℝ) : ℂ) + ((-(g * W₂ / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.normSq_add_mul_I]; ring
    have n2 : ‖((g * W₁ / 2 : ℝ) : ℂ) + ((g * W₂ / 2 : ℝ) : ℂ) * I‖ ^ 2 = g ^ 2 / 4 * (W₁ ^ 2 + W₂ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; ring
    have e0 : (turn g g' (Y i) W₁ W₂ W₃ B *ᵥ φ i) 0 = ((g * W₃ / 2 + g' * B * Y i : ℝ) : ℂ) * φ i 0 + (((g * W₁ / 2 : ℝ) : ℂ) - ((g * W₂ / 2 : ℝ) : ℂ) * I) * φ i 1 := by
      simp [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e1 : (turn g g' (Y i) W₁ W₂ W₃ B *ᵥ φ i) 1 = (((g * W₁ / 2 : ℝ) : ℂ) + ((g * W₂ / 2 : ℝ) : ℂ) * I) * φ i 0 + ((-(g * W₃ / 2) + g' * B * Y i : ℝ) : ℂ) * φ i 1 := by
      simp [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [size, e0, e1]
    rcases hY i with h | h
    · have z : φ i 0 = 0 := by rw [h] at c0; simpa [charged] using c0
      rw [z, mul_zero, mul_zero, zero_add, zero_add, norm_mul, norm_mul, mul_pow, mul_pow, n1, Complex.norm_real, Real.norm_eq_abs, sq_abs, size, z, h]; simp; ring
    · have z : φ i 1 = 0 := by
        rw [h] at c1
        have : ((-(1 / 2) + -(1 / 2) : ℝ) : ℂ) * φ i 1 = 0 := c1
        exact (mul_eq_zero.1 this).resolve_left (by norm_num)
      rw [z, mul_zero, mul_zero, add_zero, add_zero, norm_mul, norm_mul, mul_pow, mul_pow, n2, Complex.norm_real, Real.norm_eq_abs, sq_abs, size, z, h]; simp; ring
  rw [cost, Finset.sum_congr rfl fun i _ => one i, ← Finset.mul_sum, mW2, mZ2, div_pow, Real.sq_sqrt hp.le]
  field_simp

/-- **Only light is free**: in a filled space a mixture that costs nothing is a multiple of light. -/
theorem only_light (hg : g ≠ 0) (hY : ∀ i, Y i = 1 / 2 ∨ Y i = -(1 / 2)) (h0 : ∀ i, charged (Y i) (φ i) = 0) (full : ∃ i, φ i ≠ 0) (W₁ W₂ W₃ B : ℝ) :
    cost Y φ g g' W₁ W₂ W₃ B = 0 ↔ W₁ = 0 ∧ W₂ = 0 ∧ ∃ A, W₃ = g' * A ∧ B = g * A := by
  have hp : 0 < g ^ 2 + g' ^ 2 := by positivity
  have hv : 0 < ∑ i, size (φ i) := by
    obtain ⟨i, hi⟩ := full
    exact Finset.sum_pos' (fun i _ => size_nonneg _) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (size_nonneg _) fun e => hi (size_eq_zero.1 e.symm)⟩
  have hg2 : 0 < g ^ 2 := by positivity
  rw [masses Y φ g g' hg hY h0, mW2, mZ2, div_pow, Real.sq_sqrt hp.le]
  constructor
  · intro h
    have a1 : 0 ≤ g ^ 2 * (∑ i, size (φ i)) / 4 * (W₁ ^ 2 + W₂ ^ 2) := by positivity
    have a2 : 0 ≤ (g ^ 2 + g' ^ 2) * (∑ i, size (φ i)) / 4 * ((g * W₃ - g' * B) ^ 2 / (g ^ 2 + g' ^ 2)) := by positivity
    have b1 : W₁ ^ 2 + W₂ ^ 2 = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) a1)).resolve_left (by positivity)
    have b2 : (g * W₃ - g' * B) ^ 2 / (g ^ 2 + g' ^ 2) = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) a2)).resolve_left (by positivity)
    have b3 : g * W₃ - g' * B = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 b2).resolve_right hp.ne')
    refine ⟨by nlinarith [sq_nonneg W₁, sq_nonneg W₂], by nlinarith [sq_nonneg W₁, sq_nonneg W₂], B / g, ?_, by field_simp⟩
    field_simp; linarith
  · rintro ⟨rfl, rfl, A, rfl, rfl⟩
    rw [show g * (g' * A) - g' * (g * A) = 0 by ring]; simp

/-- **The two masses are tied** by the angle of the mixture, `cos²θ = g²/(g² + g'²)`. -/
theorem ratio (hg : g ≠ 0) (v2 : ℝ) : mW2 g v2 = mZ2 g g' v2 * (g ^ 2 / (g ^ 2 + g' ^ 2)) := by
  have hp : g ^ 2 + g' ^ 2 ≠ 0 := by positivity
  rw [mW2, mZ2]; field_simp

/-- **Where the couplings are one**: `sin²θ = 3/8` and `m_W² = ⅝ m_Z²`. -/
theorem ratio_one_coupling (hg : g ≠ 0) (one : 3 * g ^ 2 = 5 * g' ^ 2) (v2 : ℝ) : g' ^ 2 / (g ^ 2 + g' ^ 2) = 3 / 8 ∧ mW2 g v2 = 5 / 8 * mZ2 g g' v2 := by
  have h2 : 0 < g ^ 2 := by positivity
  have e : g' ^ 2 = 3 / 5 * g ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [e]; field_simp; norm_num
  · rw [mW2, mZ2, e]; ring

/-- **Of `E₈`'s ten exactly two have no charge**, one in each Higgs pair: `T₃ = ½, Y = −½` and `T₃ = −½, Y = ½`. -/
theorem e8_neutral : ((RH.ThesisCh8.gen10.filter fun y => 3 * RH.ThesisCh8.t3 y + RH.ThesisCh8.hyp y = 0).card = 2) ∧
    (RH.ThesisCh8.gen10.filter fun y => 3 * RH.ThesisCh8.t3 y + RH.ThesisCh8.hyp y = 0).image (fun y => (RH.ThesisCh8.t3 y, RH.ThesisCh8.hyp y)) = {(2, -6), (-2, 6)} := by decide

end RH.WeakMasses
