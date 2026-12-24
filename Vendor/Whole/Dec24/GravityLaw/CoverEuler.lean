import Vendor.Whole.Dec24.GravityLaw.KerrTorus
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan

/-!
# The Euler factor at `p` is the sum over the covers of `p`-power degree, and its poles are the horizons

`coverSum p k ψ z` (`RH.GravityLaw.HoleLattice`) is the sum of `ψ` over the shapes of all covers of degree `pᵏ` of the symmetry
torus. Weight the covers of degree `pᵏ` by `xᵏ` and sum over `k`:

* `hasSum_complete_homogeneous`: `Σ_k (Σ_{j ≤ k} αʲ β^{k−j}) xᵏ = 1/((1 − αx)(1 − βx))` for `|αx|, |βx| < 1` (the product of two
  geometric series).
* **`cover_euler`**: for an odd Hecke wave and `α + β = λ_p`, `α β = p`:
  `Σ_k coverSum p k ψ z · xᵏ = ψ z / (1 − λ_p x + p x²)`.
* **`cover_euler_wave`**: with no hypothesis on the wave, for `Re u > 1` and the weight `x = p^(−u)/√p` (a cover of degree `n = pᵏ`
  weighs `n^(−u)/√n`): the sum over the covers is `ψ z` times `(1 − b(p) p^(−u) + p^(−2u))⁻¹`, `b(p) = λ_p/√p`, the factor at `p`
  of the wave's `L`-function in `RH.BilliardBound.HeckeWave.euler_one`.
* `cover_count_hasSum`: for the constant the same sum counts the covers: `Σ_k (1 + p + ⋯ + pᵏ) xᵏ = 1/((1 − x)(1 − p x))`.
* **`euler_denominator_horizon`**, **`euler_pole_iff_horizon`**: for real `λ` and `x ≠ 0` the denominator `1 − λx + px²` is
  `4x²` times the horizon function `Δ` of the hole `M = λ/4`, `a = √p/2` at the radius `r = 1/(2x)`. So the sum over the covers has a
  pole at `x` exactly when `1/(2x)` is a horizon of the wave's hole; for the constant the poles are `x = 1/p` and `x = 1`, the
  horizons `p/2` and `1/2` (`vacuum_poles`).

On the proof path: with `RH.GravityLaw.HoleLattice.wave_coverSum` it puts the `L`-function's factor at `p`, the covers of the
symmetry torus and the horizons of the hole in one identity. What is not here: the product over the primes as one sum over the
covers of every degree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Finset RH.BilliardBound RH.LucasDiophantine RH.HeckeHoles RH.GravityLaw.WaveRamanujan

/-! ## 1. The product of two geometric series -/

/-- `Σ_k (Σ_{j ≤ k} αʲ β^{k−j}) xᵏ = 1/((1 − αx)(1 − βx))`. -/
theorem hasSum_complete_homogeneous {α β x : ℂ} (hα : ‖α * x‖ < 1) (hβ : ‖β * x‖ < 1) :
    HasSum (fun k : ℕ => (∑ j ∈ range (k + 1), α ^ j * β ^ (k - j)) * x ^ k) (1 / ((1 - α * x) * (1 - β * x))) := by
  have hf := hasSum_geometric_of_norm_lt_one hα
  have hg := hasSum_geometric_of_norm_lt_one hβ
  have hfn : Summable fun n : ℕ => ‖(α * x) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hα
  have hgn : Summable fun n : ℕ => ‖(β * x) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hβ
  have hsum := summable_sum_mul_range_of_summable_norm' hfn hf.summable hgn hg.summable
  have hts := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at hts
  have hterm : ∀ k : ℕ, ∑ j ∈ range (k + 1), (α * x) ^ j * (β * x) ^ (k - j) =
      (∑ j ∈ range (k + 1), α ^ j * β ^ (k - j)) * x ^ k := by
    intro k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hx : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
    rw [mul_pow, mul_pow, hx]
    ring
  have h1 : HasSum (fun k : ℕ => ∑ j ∈ range (k + 1), (α * x) ^ j * (β * x) ^ (k - j))
      ((1 - α * x)⁻¹ * (1 - β * x)⁻¹) := by
    rw [hts]
    exact hsum.hasSum
  rw [funext hterm] at h1
  convert h1 using 1
  rw [one_div, mul_inv]

/-! ## 2. The sum over the covers -/

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The sum over the covers of `p`-power degree is the Euler factor.** For an odd Hecke wave and `α + β = λ_p`, `α β = p`:
`Σ_k coverSum p k ψ z · xᵏ = ψ z / (1 − λ_p x + p x²)`. -/
theorem cover_euler (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {α β : ℂ} (hs : α + β = lam p) (hm : α * β = (p : ℂ))
    {x : ℂ} (hα : ‖α * x‖ < 1) (hβ : ‖β * x‖ < 1) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℕ => coverSum p k ψ z * x ^ k) (ψ z / (1 - lam p * x + (p : ℂ) * x ^ 2)) := by
  have h1 := (hasSum_complete_homogeneous hα hβ).mul_right (ψ z)
  have e : (fun k : ℕ => (∑ j ∈ range (k + 1), α ^ j * β ^ (k - j)) * x ^ k * ψ z) =
      fun k : ℕ => coverSum p k ψ z * x ^ k := by
    funext k
    rw [wave_coverSum_horizons h hp hs hm k hz]
    ring
  rw [e] at h1
  have hden : (1 - α * x) * (1 - β * x) = 1 - lam p * x + (p : ℂ) * x ^ 2 := by
    rw [← hs, ← hm]
    ring
  convert h1 using 1
  rw [← hden]
  ring

/-- **The factor at `p` of the wave's `L`-function is the sum over the covers of `p`-power degree.** For `Re u > 1`, a cover of
degree `pᵏ` weighing `(p^(−u)/√p)ᵏ`: the sum of the wave over the covers is the wave times `(1 − b(p) p^(−u) + p^(−2u))⁻¹`,
`b(p) = λ_p/√p`, the factor of `RH.BilliardBound.HeckeWave.euler_one`. -/
theorem cover_euler_wave (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 1 < u.re) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℕ => coverSum p k ψ z * ((p : ℂ) ^ (-u) / (√(p : ℝ) : ℂ)) ^ k)
      (ψ z * (1 - lam p / (√(p : ℝ) : ℂ) * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsq : (0 : ℝ) < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hsqc : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  have hss : ((√(p : ℝ) : ℝ) : ℂ) * ((√(p : ℝ) : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
    simp
  obtain ⟨α, β, hs, hm⟩ := exists_satake ((lam p).re / √(p : ℝ))
  have hlr : lam p = ((lam p).re : ℂ) := Complex.ext rfl (by simp [h.lam_real hp])
  have habs : |(lam p).re| ≤ p + 1 := (Complex.abs_re_le_norm _).trans (h.lam_le hp)
  have hT := symTrivial_one p hs hm habs
  have hα : ‖α‖ ≤ √(p : ℝ) := by simpa using hT 0 (Nat.zero_le _)
  have hβ : ‖β‖ ≤ √(p : ℝ) := by simpa using hT 1 le_rfl
  set q : ℂ := (p : ℂ) ^ (-u) with hqdef
  have hq : ‖q‖ = (p : ℝ) ^ (-u.re) := by
    rw [hqdef, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hkey := sqrt_mul_rpow_neg_lt_one hp hu
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg _
  have hsA : (√(p : ℝ) : ℂ) * α + (√(p : ℝ) : ℂ) * β = lam p := by
    calc (√(p : ℝ) : ℂ) * α + (√(p : ℝ) : ℂ) * β = (√(p : ℝ) : ℂ) * (((lam p).re / √(p : ℝ) : ℝ) : ℂ) := by
          rw [← mul_add, hs]
      _ = ((lam p).re : ℂ) := by
          push_cast
          field_simp
      _ = lam p := hlr.symm
  have hmA : (√(p : ℝ) : ℂ) * α * ((√(p : ℝ) : ℂ) * β) = (p : ℂ) := by
    linear_combination (√(p : ℝ) : ℂ) * (√(p : ℝ) : ℂ) * hm + hss
  have ex : ∀ γ : ℂ, (√(p : ℝ) : ℂ) * γ * (q / (√(p : ℝ) : ℂ)) = γ * q := by
    intro γ
    field_simp
  have hnA : ‖(√(p : ℝ) : ℂ) * α * (q / (√(p : ℝ) : ℂ))‖ < 1 := by
    rw [ex, norm_mul, hq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα (by rw [← hq]; exact hq0)) hkey
  have hnB : ‖(√(p : ℝ) : ℂ) * β * (q / (√(p : ℝ) : ℂ))‖ < 1 := by
    rw [ex, norm_mul, hq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hβ (by rw [← hq]; exact hq0)) hkey
  have hmain := cover_euler h hp hsA hmA hnA hnB hz
  convert hmain using 1
  have e1 : lam p * (q / (√(p : ℝ) : ℂ)) = lam p / (√(p : ℝ) : ℂ) * q := by ring
  have e2 : (p : ℂ) * (q / (√(p : ℝ) : ℂ)) ^ 2 = q ^ 2 := by
    rw [← hss]
    field_simp
  rw [e1, e2]
  exact (div_eq_mul_inv _ _).symm

/-- The number of covers: `Σ_k (1 + p + ⋯ + pᵏ) xᵏ = 1/((1 − x)(1 − p x))`. -/
theorem cover_count_hasSum (p : ℕ) {x : ℂ} (hpx : ‖(p : ℂ) * x‖ < 1) (hx : ‖x‖ < 1) (z : ℂ) :
    HasSum (fun k : ℕ => coverSum p k (fun _ => 1) z * x ^ k) (1 / ((1 - x) * (1 - (p : ℂ) * x))) := by
  have h1 := hasSum_complete_homogeneous (α := (p : ℂ)) (β := 1) hpx (by simpa using hx)
  have e : (fun k : ℕ => (∑ j ∈ range (k + 1), (p : ℂ) ^ j * (1 : ℂ) ^ (k - j)) * x ^ k) =
      fun k : ℕ => coverSum p k (fun _ => 1) z * x ^ k := by
    funext k
    rw [cover_count]
    simp
  rw [e] at h1
  convert h1 using 1
  rw [one_mul, mul_comm]

/-! ## 3. The poles are the horizons -/

/-- **The denominator of the Euler factor is the horizon function**: `1 − λx + px² = 4x² Δ(1/(2x))` for the hole `M = λ/4`,
`a = √p/2`. -/
theorem euler_denominator_horizon {p : ℝ} (hp : 0 ≤ p) (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    1 - lam * x + p * x ^ 2 = 4 * x ^ 2 * kerrDelta (lam / 4) (√p / 2) (1 / (2 * x)) := by
  rw [kerrDelta_hole hp]
  field_simp

/-- **The sum over the covers has a pole exactly at a horizon**: `1 − λx + px² = 0` iff `1/(2x)` is a horizon of the hole
`M = λ/4`, `a = √p/2`. -/
theorem euler_pole_iff_horizon {p : ℝ} (hp : 0 ≤ p) (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    1 - lam * x + p * x ^ 2 = 0 ↔ kerrDelta (lam / 4) (√p / 2) (1 / (2 * x)) = 0 := by
  rw [euler_denominator_horizon hp lam hx]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h0 | h0
    · exact absurd h0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx))
    · exact h0
  · intro h
    rw [h, mul_zero]

/-- **For the constant the poles are the two horizons `p/2` and `1/2`**: the denominator `1 − (p + 1)x + px²` vanishes exactly at
`x = 1/p` and `x = 1`. -/
theorem vacuum_poles {p : ℝ} (hp : 0 < p) (x : ℝ) :
    1 - (p + 1) * x + p * x ^ 2 = 0 ↔ x = 1 / p ∨ x = 1 := by
  have e : 1 - (p + 1) * x + p * x ^ 2 = (1 - x) * (1 - p * x) := by ring
  rw [e, mul_eq_zero]
  constructor
  · rintro (h | h)
    · right; linarith
    · left
      rw [eq_div_iff hp.ne']
      linarith
  · rintro (h | h)
    · right
      rw [h]
      field_simp
      ring
    · left; linarith

end RH.GravityLaw.HoleLattice
