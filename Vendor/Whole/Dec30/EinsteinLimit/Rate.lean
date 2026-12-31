import Vendor.Whole.Dec30.EinsteinLimit.Limit
import Vendor.Whole.Dec30.EinsteinLimit.StepRate
import Vendor.Whole.Dec30.EinsteinLimit.RiccatiBound
import Vendor.Whole.Dec30.EinsteinLimit.ClassicalStable

/-!
# The relative error of the packet as a power of the number of points

* `relE_poly`: the relative error is at most a constant times `ħ (n + 1)⁴⁸`; `relE_small` puts in the constants of a solution.
* `dataBound_of`: the bounds of the classical lattice and of the width that the step asks for.
* `small_conditions`: the conditions on `ħ` and `n` that `RateLimit.fol_rate` uses.

The power `48` is what these estimates give and has no meaning: `18` from the constant of the remainder, twice, and `12` from the width of the packet. What matters is that it is a power.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open scoped Topology InnerProductSpace

universe u

/-- The relative error with the powers of the number of points put together. -/
theorem relE_poly {CK C : ℝ} (hCK : 0 ≤ CK) (hC : 1 ≤ C) {n : ℕ} {K ħ : ℝ} (hħ : 0 ≤ ħ) (hK0 : 0 ≤ K) (hK : K ≤ CK * ((n : ℝ) + 1) ^ 18) :
    relE (n + 1) K (4 * C * ((n : ℝ) + 1) ^ 3)⁻¹ ħ ≤ 4 * Real.exp 1 ^ 2 * CK ^ 2 * (3072 * C ^ 3 + 8 * C) * (ħ * ((n : ℝ) + 1) ^ 48) := by
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hC0 : 0 < C := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have h1 : 6 * (m + 1) ^ 3 / ((4 * C * m ^ 3)⁻¹) ^ 3 + (m + 1) / (4 * C * m ^ 3)⁻¹ ≤ (3072 * C ^ 3 + 8 * C) * m ^ 12 := by
    have a1 : (m + 1) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have a2 : m ^ 4 ≤ m ^ 12 := pow_le_pow_right₀ hm1 (by norm_num)
    calc _ = 6 * (m + 1) ^ 3 * (4 * C * m ^ 3) ^ 3 + (m + 1) * (4 * C * m ^ 3) := by rw [inv_pow, div_inv_eq_mul, div_inv_eq_mul]
      _ ≤ 6 * (2 * m) ^ 3 * (4 * C * m ^ 3) ^ 3 + (2 * m) * (4 * C * m ^ 3) := by gcongr; linarith
      _ = 3072 * C ^ 3 * m ^ 12 + 8 * C * m ^ 4 := by ring
      _ ≤ 3072 * C ^ 3 * m ^ 12 + 8 * C * m ^ 12 := by gcongr
      _ = _ := by ring
  rw [relE, e0]
  calc _ ≤ 4 * Real.exp 1 ^ 2 * (CK * m ^ 18) ^ 2 * ħ * ((3072 * C ^ 3 + 8 * C) * m ^ 12) := by gcongr
    _ = _ := by ring

/-- The heights of the points of the table. -/
theorem im_tileC {w : ℂ} (h : w ∈ tileC) : 3 / 4 ≤ w.im := by
  obtain ⟨x1, x2, x3, x4⟩ := h
  rw [Complex.normSq_apply] at x3
  nlinarith

/-- **The bounds of the data of the packet along a lattice wave map**, at one time: `m = n + 1` points in a compact part `K₁` of the table, velocities at most `C`. -/
theorem dataBound_of {n : ℕ} {L C A₀ A₁ C₃ r r₁ m w₀ : ℝ} (hL : 0 < L) (hC : 1 ≤ C) (hA₀ : 0 ≤ A₀) (hm : m = (n : ℝ) + 1) (hm1 : 1 ≤ m) (hA₁ : A₁ = 1 + A₀ + 2 * C * L + 2 * (A₀ * C) + 4 * C)
    {K₁ : Set ℂ} (hK₁ : K₁ ⊆ tileC) (hA₀b : ∀ w ∈ K₁, ‖w‖ ≤ A₀) (hrem : ∀ (N : ℕ) (q : Fin N → ℂ), (∀ i, q i ∈ K₁) → ∀ ξ : Fin N → ℂ, ‖ξ‖ ≤ r₁ → |rem3 q ξ| ≤ C₃ * N * ‖ξ‖ ^ 3)
    (hr₁ : r ≤ r₁) {z : Fin (n + 1) → ℍ} {p q : Fin (n + 1) → ℝ} (hz : ∀ j, ∀ w : ℂ, ‖w - z j‖ ≤ r → w ∈ K₁) (hr0 : 0 ≤ r) (hvel : ∀ j, |p j| ≤ C ∧ |q j| ≤ C)
    {M : Matrix (Fin (n + 1) × Bool) (Fin (n + 1) × Bool) ℂ} (bM : ∀ i j, ‖M i j‖ ≤ 4 * C * m ^ 3)
    (posM : ∀ v : Fin (n + 1) × Bool → ℝ, ∑ j, v j ^ 2 ≤ (4 * C * m ^ 3) * ∑ i, ∑ j, v i * (M i j).im * v j) {u u' : Data (n + 1)}
    (hr' : Ray (((n : ℝ) + 1) / (2 * L)) w₀ u.2.2.2.2 u'.2.2.2.2 u.2.2.1 u'.2.2.1 u.2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1)
    (d1 : u.1.im = 0) (d2 : u.2.2.1 = momW (((n : ℝ) + 1) / (2 * L)) z p q) (d3 : u.2.2.2.1 = M) (d4 : u.2.2.2.2 = cz z) :
    DataBound (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ r (C₃ * m) u u' := by
  have hC0 : 0 < C := by linarith
  have m3 : 1 ≤ m ^ 3 := one_le_pow₀ hm1
  have hp1 : 0 ≤ 2 * C * L := by positivity
  have hp2 : 0 ≤ 2 * (A₀ * C) := by positivity
  have hAA : A₁ ≤ A₁ * m ^ 3 := le_mul_of_one_le_right (by linarith) m3
  have hzK : ∀ j, (z j : ℂ) ∈ K₁ := fun j => hz j _ (by rw [sub_self, norm_zero]; exact hr0)
  have hy : ∀ j, 3 / 4 ≤ (z j).im := fun j => im_tileC (hK₁ (hzK j))
  have hyA : ∀ j, (z j).im ≤ A₀ := fun j => (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hA₀b _ (hzK j)))
  have hvj : ∀ j : Fin (n + 1) × Bool, |if j.2 then p j.1 else q j.1| ≤ C := fun j => by
    split_ifs
    · exact (hvel j.1).1
    · exact (hvel j.1).2
  have hpj : ∀ j, |u.2.2.1 j| ≤ 2 * C * L := fun j => by
    have hyj := (z j.1).im_pos
    have h1 : 0 < 2 * (((n : ℝ) + 1) / (2 * L)) * (z j.1).im := by positivity
    rw [d2, momW, abs_div, abs_of_pos h1, div_le_iff₀ h1]
    have h2 : 2 * C * L * (2 * (((n : ℝ) + 1) / (2 * L)) * (z j.1).im) = C * (2 * m * (z j.1).im) := by rw [← hm]; field_simp
    rw [h2]
    have h3 : 1 ≤ 2 * m * (z j.1).im := by nlinarith [hy j.1]
    exact (hvj j).trans (le_mul_of_one_le_right hC0.le h3)
  have hq' : ‖u'.2.2.2.2‖ ≤ 2 * (A₀ * C) := norm_le_crd (by positivity) fun j => by
    have hyj := (z j.1).im_pos
    rw [hr'.centre j, d4, d2, momW]
    have h2 : 2 * (((n : ℝ) + 1) / (2 * L)) * (cz z j.1).im ^ 2 * ((if j.2 then p j.1 else q j.1) / (2 * (((n : ℝ) + 1) / (2 * L)) * (z j.1).im)) = (z j.1).im * (if j.2 then p j.1 else q j.1) := by
      show 2 * (((n : ℝ) + 1) / (2 * L)) * (z j.1).im ^ 2 * _ = _
      field_simp
    rw [h2, abs_mul, abs_of_pos hyj]
    exact mul_le_mul (hyA j.1) (hvj j) (abs_nonneg _) hA₀
  refine ⟨?_, by linarith, fun j => (hpj j).trans (by linarith), fun j k => ?_, fun v => ?_, d1, ?_, fun ξ hξ => ?_⟩
  · rw [d4]
    have : ‖cz z‖ ≤ A₀ := (pi_norm_le_iff_of_nonneg hA₀).2 fun j => hA₀b _ (hzK j)
    linarith
  · rw [d3]
    exact (bM j k).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rw [d3, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have := posM v
    linarith
  · rw [d4]
    intro ζ hζ j
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    exact hK₁ (hz j _ ((norm_le_pi_norm (ζ - cz z) j).trans hζ))
  · rw [d4]
    have h1 := hrem (n + 1) (cz z) hzK ξ (hξ.trans hr₁)
    have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
    rwa [e0] at h1

/-- The smallness conditions of `follow_rayPath_rel`, from `ħ m⁴⁸` small. -/
theorem small_conditions {C ρ₁ CE δe m ħ : ℝ} (hC : 0 < C) (hρ₁ : 0 < ρ₁) (hρ₁1 : ρ₁ ≤ 1 / 8) (hCE : 0 ≤ CE) (hm1 : 1 ≤ m) (hħ : 0 < ħ)
    (hs : ħ * m ^ 48 ≤ min 1 (min (δe ^ 2 / (CE + 1)) (ρ₁ ^ 2 / (64 * Real.exp 1 * C)))) :
    ħ ≤ 1 ∧ CE * (ħ * m ^ 48) ≤ δe ^ 2 ∧ 8 * m * (ρ₁ / m) ≤ 1 ∧ 8 * Real.exp 1 * (m + 1) * ħ ≤ (4 * C * m ^ 3)⁻¹ * (ρ₁ / m) ^ 2 := by
  have hm0 : 0 < m := by linarith
  have pw : ∀ k : ℕ, k ≤ 48 → ħ * m ^ k ≤ ħ * m ^ 48 := fun k hk => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 hk) hħ.le
  have hs1 : ħ * m ^ 48 ≤ δe ^ 2 / (CE + 1) := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs2 : ħ * m ^ 48 ≤ ρ₁ ^ 2 / (64 * Real.exp 1 * C) := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := pw 0 (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans (hs.trans (min_le_left _ _))
  · rw [le_div_iff₀ (by positivity)] at hs1
    have : 0 ≤ ħ * m ^ 48 := by positivity
    linarith
  · have : 8 * m * (ρ₁ / m) = 8 * ρ₁ := by field_simp
    rw [this]; linarith
  · have h1 := (pw 6 (by norm_num)).trans hs2
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (4 * C * m ^ 3)⁻¹ * (ρ₁ / m) ^ 2 = ρ₁ ^ 2 / (4 * C * m ^ 5) := by field_simp
    rw [h2, le_div_iff₀ (by positivity)]
    calc 8 * Real.exp 1 * (m + 1) * ħ * (4 * C * m ^ 5) ≤ 8 * Real.exp 1 * (2 * m) * ħ * (4 * C * m ^ 5) := by gcongr; linarith
      _ = ħ * m ^ 6 * (64 * Real.exp 1 * C) := by ring
      _ ≤ _ := h1

/-- The bound of `relE` with all the constants of the packet. -/
theorem relE_small {n : ℕ} {L C A₁ W₀ C₃ b₁ m ħ δe CK : ℝ} (hL : 0 < L) (hC : 1 ≤ C) (hA₁ : 0 ≤ A₁) (hW : 0 ≤ W₀) (hC₃ : 0 ≤ C₃) (hb₁ : 0 ≤ b₁) (hm : m = (n : ℝ) + 1) (hm1 : 1 ≤ m) (hħ : 0 < ħ)
    (hCK : CK = b₁ * A₁ + 2 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ + 12 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ * A₁ + 2 * (1 / (2 * L)) * (8 * A₁ ^ 3 + 8 * A₁ ^ 2) + (1 / (2 * L)) * W₀ * C₃ +
      2 * (1 / (2 * L)) * (2 * A₁ + 1) * A₁)
    (hs : 4 * Real.exp 1 ^ 2 * CK ^ 2 * (3072 * C ^ 3 + 8 * C) * (ħ * m ^ 48) ≤ δe ^ 2) :
    relE (n + 1) (resK ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) (((n : ℝ) + 1) / (2 * L)) (A₁ * m ^ 3) W₀ (C₃ * m) (b₁ * m ^ 6)) (4 * C * m ^ 3)⁻¹ ħ ≤ δe ^ 2 := by
  have hcard : ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; rw [hm]; ring
  have hc₀ : ((n : ℝ) + 1) / (2 * L) = 1 / (2 * L) * m := by rw [← hm]; ring
  have hm0 : 0 < m := by linarith
  have hKb := resK_poly (α₀ := 1 / (2 * L)) (by positivity) hA₁ hW hC₃ hb₁ hm1
  rw [← hCK] at hKb
  have hK0 : 0 ≤ resK (2 * m) (1 / (2 * L) * m) (A₁ * m ^ 3) W₀ (C₃ * m) (b₁ * m ^ 6) := resK_nonneg (by positivity) (by positivity) (by positivity) hW (by positivity) (by positivity)
  have hCK0 : 0 ≤ CK := by rw [hCK]; positivity
  rw [hcard, hc₀]
  rw [hm] at hKb hK0 hs ⊢
  exact (relE_poly hCK0 hC hħ.le hK0 hKb).trans hs

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.dataBound_of
#print axioms RH.GravityLaw.EinsteinLimit.small_conditions
#print axioms RH.GravityLaw.EinsteinLimit.relE_small
