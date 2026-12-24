import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Count

/-!
# Weyl's law on Hartnoll–Yang's table

For a Hilbert basis `b` of `H = L²(tile)` made of Hecke waves `ψ j` of parameter `s j`, and `N(T)` the number of `j` with
`|Im s_j| ≤ T`:

* `finite_waves`: `N(T)` counts a finite set, for every `T`.
* `weyl_remainder`: `|N(T) − T²/24| ≤ 23 T^{5/3}` for every `T ≥ 1`.
* `weyl_bounds`: `T²/48 ≤ N(T) ≤ T²/16` for every `T ≥ 1104³`.
* `weyl_law`: `N(T)/T² → 1/24`; `weyl_law_area`: `1/24` is the hyperbolic area `π/6` of the tile (`area_tile`) over `4π`.

The two halves compare the waves with the modes of a grid of squares of side `1/(2M)` laid on the table: at most the free
modes of the squares that meet it (`card_le_upper`, with the part high in the cusp carrying none, `cusp_ineq`), at least the
walled modes of the squares inside it (`lower_le_card`).

On the proof path: near a spacelike singularity Einstein's equations at a point of space are the motion on this table, and
its Wheeler–DeWitt waves are these. The number of quantum states up to `T` is the volume of the classical phase space over
`(2π)²`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set Filter RH.BilliardBound

open scoped Real

/-- `N(T)`: the number of indices `j` with `|Im s_j| ≤ T`. -/
noncomputable def waveCount {ι : Type*} (s : ι → ℂ) (T : ℝ) : ℕ := {j | |(s j).im| ≤ T}.ncard

theorem ev_lt {s : ℂ} {T : ℝ} (h : |s.im| ≤ T) : ev s < T ^ 2 + 1 := by
  have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  unfold ev; linarith

theorem im_le_of_ev {s : ℂ} {T : ℝ} (hT : 0 ≤ T) (h : ev s < T ^ 2) : |s.im| ≤ T := by
  refine abs_le_of_sq_le_sq ?_ hT
  unfold ev at h; linarith

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℂ H) {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
  (hw : ∀ i, HeckeWave (ψ i) (s i) (lam i))
  (hb : ∀ i, (b i : UpperHalfPlane → ℂ) =ᵐ[volume.restrict tile] fun z => ψ i z)

include hw hb

/-- **Finitely many waves up to `T`.** -/
theorem finite_waves (T : ℝ) : {j | |(s j).im| ≤ T}.Finite := by
  by_contra hinf
  have hΛ : 0 ≤ T ^ 2 + 1 := by positivity
  let J := ⌈T ^ 2 + 1⌉₊
  have hJ0 : (T ^ 2 + 1) ≤ J := Nat.le_ceil _
  have hJ1 : (1 : ℝ) ≤ J := by nlinarith [sq_nonneg T]
  have hJ : 0 < J := by exact_mod_cast (lt_of_lt_of_le one_pos hJ1)
  have hMJ : ((1 : ℕ) : ℝ) ^ 2 * (T ^ 2 + 1) ≤ π ^ 2 * (J : ℝ) ^ 2 := by
    have h1 : (J : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
    have h2 : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    push_cast
    nlinarith
  obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (upCount 1 J (T ^ 2 + 1) + 1)
  have := card_le_upper b hw hb one_pos hJ hMJ F fun i hi => ev_lt (hF hi)
  omega

/-- `N(T)` is at most the number of free modes of the grid at `Λ = T² + 1`. -/
theorem waveCount_le {M J : ℕ} (hM : 0 < M) (hJ : 0 < J) {T : ℝ} (hMJ : M ^ 2 * (T ^ 2 + 1) ≤ π ^ 2 * J ^ 2) :
    waveCount s T ≤ upCount M J (T ^ 2 + 1) := by
  have hf := finite_waves b hw hb T
  rw [waveCount, Set.ncard_eq_toFinset_card _ hf]
  exact card_le_upper b hw hb hM hJ hMJ _ fun i hi => ev_lt (hf.mem_toFinset.1 hi)

/-- `N(T)` is at least the number of walled modes of the grid at `Λ = T²`. -/
theorem le_waveCount {M : ℕ} (hM : 0 < M) (J : ℕ) {T : ℝ} (hT : 0 ≤ T) : loCount M J (T ^ 2) ≤ waveCount s T := by
  have hf := finite_waves b hw hb T
  rw [waveCount, Set.ncard_eq_toFinset_card _ hf]
  exact lower_le_card b hw hb hM J _ _ fun i hi => hf.mem_toFinset.2 (im_le_of_ev hT hi)

theorem upper_u {u : ℝ} (hu : 1 ≤ u) : (waveCount s (u ^ 3) : ℝ) ≤ (u ^ 3) ^ 2 / 24 + 23 * u ^ 5 := by
  have hπ3 := Real.pi_gt_three
  have hπ := Real.pi_pos
  set T := u ^ 3 with hT
  have hT1 : 1 ≤ T := one_le_pow₀ hu
  set M := ⌈u⌉₊ with hMdef
  have hMu : u ≤ M := Nat.le_ceil _
  have hMu2 : (M : ℝ) ≤ 2 * u := by have := Nat.ceil_lt_add_one (a := u) (by linarith); linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hM : 0 < M := by exact_mod_cast hM0
  have hΛ : 0 < T ^ 2 + 1 := by positivity
  have hs : √(T ^ 2 + 1) ≤ 3 / 2 * T := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hs0 : 0 < √(T ^ 2 + 1) := Real.sqrt_pos.2 hΛ
  have hsπ : √(T ^ 2 + 1) / π ≤ T / 2 := by rw [div_le_iff₀ hπ]; nlinarith
  set J := ⌈M * (√(T ^ 2 + 1) / π)⌉₊ with hJdef
  have hJle : M * (√(T ^ 2 + 1) / π) ≤ J := Nat.le_ceil _
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJle
  have hJ : 0 < J := by exact_mod_cast hJ0
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have hJ2 : (J : ℝ) ≤ 2 * u ^ 4 := by
    have h1 := (Nat.ceil_lt_add_one (a := M * (√(T ^ 2 + 1) / π)) (by positivity)).le
    have h2 : M * (√(T ^ 2 + 1) / π) ≤ 2 * u * (T / 2) := by gcongr
    have h3 : 2 * u * (T / 2) = u ^ 4 := by rw [hT]; ring
    linarith
  have hMJ : (M : ℝ) ^ 2 * (T ^ 2 + 1) ≤ π ^ 2 * J ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hJle 2
    have h2 : (M * (√(T ^ 2 + 1) / π)) ^ 2 = M ^ 2 * (T ^ 2 + 1) / π ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hΛ.le]; ring
    rw [h2, div_le_iff₀ (by positivity)] at h1
    linarith
  have hlog : 1 + Real.log J ≤ 4 * u := by
    have h1 : Real.log J ≤ Real.log (2 * u ^ 4) := Real.log_le_log hJ0 hJ2
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    have h3 := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    push_cast at h1
    linarith
  have key : (waveCount s T : ℝ) ≤ _ := le_trans (by exact_mod_cast waveCount_le b hw hb hM hJ hMJ) (upCount_le hM J hΛ)
  refine key.trans ?_
  have hlog0 : 0 ≤ 1 + Real.log J := by
    have : 0 ≤ Real.log J := Real.log_natCast_nonneg J
    linarith
  have e1 : (T ^ 2 + 1) / (4 * π) * (π / 6 + 5 / M) = (T ^ 2 + 1) / 24 + (T ^ 2 + 1) / (4 * π) * (5 / M) := by
    field_simp; ring
  have b1 : (T ^ 2 + 1) / (4 * π) * (5 / M) ≤ (2 * T ^ 2) / (4 * 3) * (5 / u) := by gcongr; nlinarith
  have b2 : (2 * T ^ 2) / (4 * 3) * (5 / u) = 5 / 6 * u ^ 5 := by
    rw [hT]; have : u ≠ 0 := by linarith
    field_simp; ring
  have b3 : (M : ℝ) * (2 * (√(T ^ 2 + 1) / π) * (1 + Real.log J) + 2 * J) ≤
      2 * u * (2 * (T / 2) * (4 * u) + 2 * (2 * u ^ 4)) := by gcongr
  have b4 : 2 * u * (2 * (T / 2) * (4 * u) + 2 * (2 * u ^ 4)) = 16 * u ^ 5 := by rw [hT]; ring
  have hu5 : 1 ≤ u ^ 5 := one_le_pow₀ hu
  rw [e1]
  linarith

theorem lower_u {u : ℝ} (hu : 1 ≤ u) : (u ^ 3) ^ 2 / 24 - 23 * u ^ 5 ≤ (waveCount s (u ^ 3) : ℝ) := by
  have hπ3 := Real.pi_gt_three
  have hπ := Real.pi_pos
  set T := u ^ 3 with hT
  have hT1 : 1 ≤ T := one_le_pow₀ hu
  set M := ⌈u⌉₊ with hMdef
  have hMu : u ≤ M := Nat.le_ceil _
  have hMu2 : (M : ℝ) ≤ 2 * u := by have := Nat.ceil_lt_add_one (a := u) (by linarith); linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hM : 0 < M := by exact_mod_cast hM0
  have hΛ : 0 < T ^ 2 := by positivity
  have key := (le_loCount hM (M ^ 2) hΛ).trans (Nat.cast_le.2 (le_waveCount b hw hb hM (M ^ 2) (by linarith : 0 ≤ T)))
  refine le_trans ?_ key
  rw [Real.sqrt_sq (by linarith)]
  push_cast
  have hlog : 1 + Real.log ((M : ℝ) ^ 2) ≤ 3 * u := by
    have h1 : Real.log M ≤ Real.log (2 * u) := Real.log_le_log hM0 hMu2
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    have h2 := Real.log_two_lt_d9
    have h3 := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    rw [Real.log_pow]; push_cast
    linarith
  have hlog0 : 0 ≤ 1 + Real.log ((M : ℝ) ^ 2) := by
    have h1 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
    rw [Real.log_pow]; push_cast; linarith
  have c1 : (M : ℝ) / ((M : ℝ) ^ 2 + 1) ≤ 1 / M := by
    rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith
  have c2 : T ^ 2 / (4 * π) * (π / 6 - 3 / M) ≤ T ^ 2 / (4 * π) * (π / 6 - 2 / M - M / ((M : ℝ) ^ 2 + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (3 : ℝ) / M = 2 / M + 1 / M := by ring
    linarith
  have e1 : T ^ 2 / (4 * π) * (π / 6 - 3 / M) = T ^ 2 / 24 - T ^ 2 / (4 * π) * (3 / M) := by field_simp; ring
  have b1 : T ^ 2 / (4 * π) * (3 / M) ≤ T ^ 2 / (4 * 3) * (3 / u) := by gcongr
  have b2 : T ^ 2 / (4 * 3) * (3 / u) = 1 / 4 * u ^ 5 := by
    rw [hT]; have : u ≠ 0 := by linarith
    field_simp
  have b0 : T / π ≤ T / 3 := by gcongr
  have b3 : (M : ℝ) * (2 * (T / π) * (1 + Real.log ((M : ℝ) ^ 2)) + 2 * (M : ℝ) ^ 2) ≤
      2 * u * (2 * (T / 3) * (3 * u) + 2 * (2 * u) ^ 2) := by gcongr
  have b4 : 2 * u * (2 * (T / 3) * (3 * u) + 2 * (2 * u) ^ 2) = 4 * u ^ 5 + 16 * u ^ 3 := by rw [hT]; ring
  have b5 : u ^ 3 ≤ u ^ 5 := pow_le_pow_right₀ hu (by norm_num)
  have hu5 : 1 ≤ u ^ 5 := one_le_pow₀ hu
  linarith

/-- **Weyl's law with a remainder**: `|N(T) − T²/24| ≤ 23 T^{5/3}` for every `T ≥ 1`. -/
theorem weyl_remainder {T : ℝ} (hT : 1 ≤ T) : |(waveCount s T : ℝ) - T ^ 2 / 24| ≤ 23 * T ^ (5 / 3 : ℝ) := by
  have hT0 : 0 ≤ T := by linarith
  have hu : 1 ≤ T ^ (1 / 3 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have h3 : (T ^ (1 / 3 : ℝ)) ^ 3 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  have h5 : (T ^ (1 / 3 : ℝ)) ^ 5 = T ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  have h1 := upper_u b hw hb hu
  have h2 := lower_u b hw hb hu
  rw [h3, h5] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem weyl_ratio {T : ℝ} (hT : 1 ≤ T) : |(waveCount s T : ℝ) / T ^ 2 - 1 / 24| ≤ 23 * T ^ (-(1 / 3) : ℝ) := by
  have hT0 : 0 < T := by linarith
  have h := weyl_remainder b hw hb hT
  have e1 : (waveCount s T : ℝ) / T ^ 2 - 1 / 24 = ((waveCount s T : ℝ) - T ^ 2 / 24) / T ^ 2 := by field_simp
  have e2 : T ^ (5 / 3 : ℝ) = T ^ (-(1 / 3) : ℝ) * T ^ 2 := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT0]; norm_num
  rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < T ^ 2), div_le_iff₀ (by positivity), mul_assoc, ← e2]
  exact h

/-- **Two-sided bounds with explicit constants**: `T²/48 ≤ N(T) ≤ T²/16` for every `T ≥ 1104³`. -/
theorem weyl_bounds {T : ℝ} (hT : 1104 ^ 3 ≤ T) :
    T ^ 2 / 48 ≤ (waveCount s T : ℝ) ∧ (waveCount s T : ℝ) ≤ T ^ 2 / 16 := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have h := weyl_ratio b hw hb (T := T) (le_trans (by norm_num) hT)
  have h1 : T ^ (-(1 / 3) : ℝ) ≤ 1 / 1104 := by
    have h2 : (1104 : ℝ) ≤ T ^ (1 / 3 : ℝ) := by
      have h3 := Real.rpow_le_rpow (by norm_num) hT (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at h3
    rw [Real.rpow_neg hT0.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have h4 := abs_le.1 (h.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
  have hT2 : 0 < T ^ 2 := by positivity
  have h5 : 1 / 48 ≤ (waveCount s T : ℝ) / T ^ 2 := by linarith [h4.1]
  have h6 : (waveCount s T : ℝ) / T ^ 2 ≤ 1 / 16 := by linarith [h4.2]
  rw [le_div_iff₀ hT2] at h5
  rw [div_le_iff₀ hT2] at h6
  constructor <;> linarith

/-- **Weyl's law**: `N(T)/T² → 1/24`. -/
theorem weyl_law : Tendsto (fun T : ℝ => (waveCount s T : ℝ) / T ^ 2) atTop (nhds (1 / 24)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun T : ℝ => 23 * T ^ (-(1 / 3) : ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 23
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact weyl_ratio b hw hb hT

/-- **Weyl's law in terms of the area**: `N(T)/T² → area/(4π)`, the area the hyperbolic area of the tile. -/
theorem weyl_law_area : Tendsto (fun T : ℝ => (waveCount s T : ℝ) / T ^ 2) atTop
    (nhds ((volume : Measure UpperHalfPlane).real tile / (4 * π))) := by
  have e : (volume : Measure UpperHalfPlane).real tile / (4 * π) = 1 / 24 := by
    rw [area_tile_real]; have := Real.pi_pos; field_simp; norm_num
  rw [e]
  exact weyl_law b hw hb

end Basis

end RH.GravityLaw.WeylLaw
