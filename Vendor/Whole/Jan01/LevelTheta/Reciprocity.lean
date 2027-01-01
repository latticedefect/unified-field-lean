import Vendor.Whole.Jan01.LevelTheta.Asymptotic
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Reciprocity for lattice Gauss sums: the modulus moves from `c` to `a`

Tom, 2027-01-01: "Go on to step 4" (the phase of `G_c(a, 0)`, `dag/plans/2027-01-01_level_N_theta_plan.md`, 4b).

For `n = 2k`, `L` even and integral, `ad − bc = 1` with `a, c > 0`, and `M` an even integral lattice with
`Θ_{L*}(w) = Θ_M(w/c)` (`M = √c L*` at level `N ∣ c`, `Scaled.lean`):

**`gauss_reciprocity`**: `G^L_c(a, 0) = covol(M)⁻¹ (ic²/a)^k G^M_a(−1, 0)`.

The proof compares two expansions of `Θ_L` at `z = a/c + i/(c²y)`, `y → ∞`. One is `theta_cusp_tendsto`:
`covol(L) Θ_L(z) / y^k → G^L_c(a, 0)`. The other is the `S`-law (`thetaSeries_transform_S`), `τ = −1/z`, then `Θ_{L*}(τ) =
Θ_M(τ/c)` and `theta_gamma` for `M` with `γ'' = (−1 0; a −1)` at `τ₂ = icy`, since `τ/c = γ''τ₂`. Their ratio is exactly
`(τ/i)((icy − 1/a)/i)/y = ic²/a`, with no limit, and the series for `M` tends to `G^M_a(−1, 0)` (`gauss_series_shift`).
-/

set_option autoImplicit false

open Complex MeasureTheory Module Filter Topology
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- The leading term with a real shift: `∑_{m ∈ L*} e^{πi(iy + r)|m|²} G_c(a, m) → G_c(a, 0)` as `y → ∞`. -/
theorem gauss_series_shift (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L] (c : ℕ) (a : ℤ) (r : ℝ) :
    Tendsto (fun y : ℝ => ∑' m : DualLattice L,
        cexp ((Real.pi : ℂ) * I * (I * y + r) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) * gaussSumL L c a m)
      atTop (𝓝 (gaussSumL L c a 0)) := by
  haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
  haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
  set B : ℝ := (c : ℝ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ L)
  have hs := (summable_thetaTerm (DualLattice L) (τ := I) (by simp)).norm.mul_left B
  have hre : ∀ (y : ℝ) (m : DualLattice L),
      ‖cexp ((Real.pi : ℂ) * I * (I * y + r) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ))‖ =
        Real.exp (-(Real.pi * y * ‖(m : ℝⁿ)‖ ^ 2)) := fun y m => by
    rw [Complex.norm_exp]; congr 1
    generalize ‖(m : ℝⁿ)‖ ^ 2 = t
    simp [Complex.mul_re, Complex.add_re, Complex.mul_im]
  have hth : ∀ m : DualLattice L, ‖thetaTerm (DualLattice L) I m‖ = Real.exp (-(Real.pi * ‖(m : ℝⁿ)‖ ^ 2)) := by
    intro m
    rw [thetaTerm, Complex.norm_exp]; congr 1
    generalize ‖(m : ℝⁿ)‖ ^ 2 = t
    simp [Complex.mul_re, Complex.mul_im]
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hs
    (g := fun m : DualLattice L => if m = 0 then gaussSumL L c a 0 else 0)
    (f := fun (y : ℝ) (m : DualLattice L) =>
      cexp ((Real.pi : ℂ) * I * (I * y + r) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) * gaussSumL L c a m)
    (fun m => by
      by_cases hm : m = 0
      · subst hm; simpa using tendsto_const_nhds
      · simp only [hm, if_false]
        have hpos : 0 < ‖(m : ℝⁿ)‖ ^ 2 := by
          have : (m : ℝⁿ) ≠ 0 := fun h => hm (Subtype.ext h)
          positivity
        rw [← zero_mul (gaussSumL L c a m)]
        refine Tendsto.mul_const _ ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [hre]
        refine Real.tendsto_exp_atBot.comp ?_
        refine tendsto_neg_atTop_atBot.comp ?_
        have : Tendsto (fun y : ℝ => y * (Real.pi * ‖(m : ℝⁿ)‖ ^ 2)) atTop atTop :=
          tendsto_id.atTop_mul_const (by positivity)
        refine this.congr fun y => by ring)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy m
      rw [norm_mul, hre, hth, mul_comm]
      refine mul_le_mul (norm_gaussSumL_le L c a m) ?_ (by positivity) (by positivity)
      apply Real.exp_le_exp.2
      have : 0 ≤ Real.pi * ‖(m : ℝⁿ)‖ ^ 2 := by positivity
      nlinarith)
  simpa [tsum_ite_eq] using hlim

theorem cpow_half (k : ℕ) (hn : n = 2 * k) (x : ℂ) : x ^ ((n : ℂ) / 2) = x ^ k := by
  rw [show (n : ℂ) / 2 = (k : ℂ) by rw [hn]; push_cast; ring, Complex.cpow_natCast]

/-- **Reciprocity**: `G^L_c(a, 0) = covol(M)⁻¹ (ic²/a)^k G^M_a(−1, 0)`. -/
theorem gauss_reciprocity (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (k : ℕ) (hn : n = 2 * k) (a c : ℕ) [NeZero a] [NeZero c] (b d : ℤ) (hdet : (a : ℤ) * d - b * c = 1)
    (M : Submodule ℤ ℝⁿ) [DiscreteTopology M] [IsZLattice ℝ M]
    (hintM : ∀ x y : M, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hevM : ∀ x : M, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (hM : ∀ w : ℂ, 0 < w.im → thetaSeries (DualLattice L) w = thetaSeries M (w / c)) :
    gaussSumL L c a 0 =
      (ZLattice.covolume M volume : ℂ)⁻¹ * (I * (c : ℂ) ^ 2 / a) ^ k * gaussSumL M a (-1) 0 := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hA := theta_cusp_tendsto L hint hev (a : ℤ) b d c hdet
  have hB := (gauss_series_shift M a (-1) (-1 / (a : ℝ))).comp (tendsto_id.const_mul_atTop hcR)
  set C : ℂ := (ZLattice.covolume M volume : ℂ)⁻¹ * (I * (c : ℂ) ^ 2 / a) ^ k
  refine tendsto_nhds_unique hA ((hB.const_mul C).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hcovL : (ZLattice.covolume L volume : ℂ) ≠ 0 := by exact_mod_cast (ZLattice.covolume_pos L volume).ne'
  set z : ℂ := ((a : ℤ) : ℂ) / c + I / ((c : ℂ) ^ 2 * y) with hz
  have hzim : 0 < z.im := by
    have : z = (((a : ℝ) / c : ℝ) : ℂ) + ((1 / ((c : ℝ) ^ 2 * y) : ℝ) : ℂ) * I := by
      rw [hz]; push_cast; field_simp
    have hpos : 0 < 1 / ((c : ℝ) ^ 2 * y) := div_pos one_pos (mul_pos (pow_pos hcR 2) hy)
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]; exact hpos
  have hz0 : z ≠ 0 := by rintro h; rw [h] at hzim; simp at hzim
  set τ : ℂ := -1 / z with hτ
  have hτim : 0 < τ.im := neg_one_div_im_pos hzim
  have hzτ : z = -1 / τ := by rw [hτ]; field_simp
  -- `τ/c = γ''(icy)` with `γ'' = (−1 0; a −1)`.
  set τ₂ : ℂ := I * (c * y) with hτ₂
  have hτ₂im : 0 < τ₂.im := by
    have : (0 : ℝ) < c * y := mul_pos hcR hy
    simpa [hτ₂] using this
  have hden : (a : ℂ) * τ₂ + (-1 : ℤ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hτ₂] at this
  have hγ : (((-1 : ℤ) : ℂ) * τ₂ + ((0 : ℤ) : ℂ)) / ((a : ℂ) * τ₂ + ((-1 : ℤ) : ℂ)) = τ / c := by
    rw [hτ, hz, hτ₂]
    push_cast
    have hI : I ^ 2 = -1 := I_sq
    have h1 : (a : ℂ) * (I * (c * y)) + -1 ≠ 0 := by simpa [hτ₂] using hden
    have h2 : ((a : ℂ) / c + I / ((c : ℂ) ^ 2 * y)) ≠ 0 := by simpa [hz] using hz0
    rw [div_div, div_eq_div_iff h1 (mul_ne_zero h2 hc)]
    field_simp
    linear_combination (-(c : ℂ) * y) * hI
  have hMθ := theta_gamma M hintM hevM (-1) 0 (-1) a (by ring) τ₂ hτ₂im
  rw [hγ] at hMθ
  have hS := thetaSeries_transform_S L hτim
  rw [← hzτ, hM τ hτim, hMθ] at hS
  simp only [Function.comp, id]
  rw [hS, cpow_half k hn, cpow_half k hn, cpow_half k hn]
  have hshift : τ₂ + ((-1 : ℤ) : ℂ) / (a : ℂ) = I * ((c * y : ℝ) : ℂ) + ((-1 / (a : ℝ) : ℝ) : ℂ) := by
    rw [hτ₂]; push_cast; ring
  rw [hshift]
  have hratio : (τ / I) * ((I * ((c * y : ℝ) : ℂ) + ((-1 / (a : ℝ) : ℝ) : ℂ)) / I) = (I * (c : ℂ) ^ 2 / a) * y := by
    rw [hτ, hz]
    push_cast
    have hI : I ^ 2 = -1 := I_sq
    have h3 : (a : ℂ) * c * y + I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have h4 : (a : ℂ) * (c * y) + I ≠ 0 := by rw [← mul_assoc]; exact h3
    field_simp
    linear_combination (1 - (a : ℂ) * c * I * y - I ^ 2) * hI
  have hpow : (τ / I) ^ k * ((I * ((c * y : ℝ) : ℂ) + ((-1 / (a : ℝ) : ℝ) : ℂ)) / I) ^ k =
      (I * (c : ℂ) ^ 2 / a) ^ k * (y : ℂ) ^ k := by
    rw [← mul_pow, hratio, mul_pow]
  have hyk : (y : ℂ) ^ k ≠ 0 := pow_ne_zero _ hy0
  simp only [C]
  generalize (∑' m : DualLattice M,
      cexp ((Real.pi : ℂ) * I * (I * ((c * y : ℝ) : ℂ) + ((-1 / (a : ℝ) : ℝ) : ℂ)) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
        gaussSumL M a (-1) m) = S
  generalize (I * ((c * y : ℝ) : ℂ) + ((-1 / (a : ℝ) : ℝ) : ℂ)) = X at hpow ⊢
  rw [eq_div_iff hyk]
  have hcovM : (ZLattice.covolume M volume : ℂ) ≠ 0 := by exact_mod_cast (ZLattice.covolume_pos M volume).ne'
  generalize (τ / I) ^ k = A at hpow ⊢
  generalize (X / I) ^ k = B' at hpow ⊢
  generalize (ZLattice.covolume L volume : ℂ) = vL at hcovL ⊢
  generalize (ZLattice.covolume M volume : ℂ) = vM at hcovM ⊢
  field_simp
  linear_combination (-S) * hpow

end RH.LevelTheta
