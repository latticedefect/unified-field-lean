import Vendor.Whole.Jan01.LevelTheta.Modulus
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The leading term of `Θ_L` at a cusp

Tom, 2027-01-01: "Go on to step 4" (the phase of `G_c(a, 0)`, `dag/plans/2027-01-01_level_N_theta_plan.md`, 4a).

* **`norm_gaussSumL_le`**: `|G_c(a, m)| ≤ c^r`.
* **`gauss_series_tendsto`**: `∑_{m ∈ L*} e^{−πy|m|²} G_c(a, m) → G_c(a, 0)` as `y → ∞` (dominated convergence, with the
  terms at `y = 1` as the bound).
* **`theta_cusp_tendsto`**: so, by `theta_cosets`' form `theta_gamma`, `covol(L) y^{−n/2} Θ_L(a/c + i/(c²y)) → G_c(a, 0)`:
  the Gauss sum is the leading coefficient of `Θ_L` at the cusp `a/c`. This is what reciprocity (4b) compares at two cusps.
-/

set_option autoImplicit false

open Complex MeasureTheory Module Filter Topology
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

theorem norm_cexp_pi_I_real (r : ℝ) : ‖cexp ((Real.pi : ℂ) * I * (r : ℂ))‖ = 1 := by
  rw [show (Real.pi : ℂ) * I * (r : ℂ) = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `|G_c(a, m)| ≤ c^r`. -/
theorem norm_gaussSumL_le (L : Submodule ℤ ℝⁿ) [Module.Free ℤ L] [Module.Finite ℤ L] (c : ℕ) (a : ℤ) (m : ℝⁿ) :
    ‖gaussSumL L c a m‖ ≤ (c : ℝ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ L) := by
  unfold gaussSumL
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k : Module.Free.ChooseBasisIndex ℤ L → Fin c,
      ‖cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
        cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) m)‖ = 1 := fun k => by
    rw [norm_mul]
    have e1 : ‖cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ))‖ = 1 := by
      rw [show (Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * I * (((a : ℝ) / c * ‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact norm_cexp_pi_I_real _
    have e2 : ‖cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) m)‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * I * ((inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) m : ℝ) : ℂ) =
        (Real.pi : ℂ) * I * ((2 * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) m : ℝ) : ℂ) by push_cast; ring]
      exact norm_cexp_pi_I_real _
    rw [e1, e2, one_mul]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; rfl

/-- **The leading term**: `∑_{m ∈ L*} e^{−πy|m|²} G_c(a, m) → G_c(a, 0)` as `y → ∞`. -/
theorem gauss_series_tendsto (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L] (c : ℕ) (a : ℤ) :
    Tendsto (fun y : ℝ => ∑' m : DualLattice L,
        cexp ((Real.pi : ℂ) * I * (I * y) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) * gaussSumL L c a m)
      atTop (𝓝 (gaussSumL L c a 0)) := by
  haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
  haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
  set B : ℝ := (c : ℝ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ L)
  have hs := (summable_thetaTerm (DualLattice L) (τ := I) (by simp)).norm.mul_left B
  have hre : ∀ (y : ℝ) (m : DualLattice L),
      ‖cexp ((Real.pi : ℂ) * I * (I * y) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ))‖ = Real.exp (-(Real.pi * y * ‖(m : ℝⁿ)‖ ^ 2)) :=
    fun y m => by
      rw [Complex.norm_exp]; congr 1
      rw [show (Real.pi : ℂ) * I * (I * y) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) =
        ((-(Real.pi * y * ‖(m : ℝⁿ)‖ ^ 2) : ℝ) : ℂ) by push_cast; ring_nf; rw [I_sq]; ring]
      exact Complex.ofReal_re _
  have hth : ∀ m : DualLattice L, ‖thetaTerm (DualLattice L) I m‖ = Real.exp (-(Real.pi * ‖(m : ℝⁿ)‖ ^ 2)) := by
    intro m
    have := hre 1 m
    simp only [Complex.ofReal_one, mul_one] at this
    rw [thetaTerm, show (Real.pi : ℂ) * I * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) * I =
      (Real.pi : ℂ) * I * I * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) by ring, this]
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hs
    (g := fun m : DualLattice L => if m = 0 then gaussSumL L c a 0 else 0)
    (f := fun (y : ℝ) (m : DualLattice L) =>
      cexp ((Real.pi : ℂ) * I * (I * y) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) * gaussSumL L c a m)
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

/-- **The Gauss sum is the leading coefficient of `Θ_L` at the cusp `a/c`**:
`covol(L) Θ_L(a/c + i/(c²y)) / y^{n/2} → G_c(a, 0)` as `y → ∞`, for `L` even and integral and `a` prime to `c`. -/
theorem theta_cusp_tendsto (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1) :
    Tendsto (fun y : ℝ => (ZLattice.covolume L volume : ℂ) *
        thetaSeries L ((a : ℂ) / c + I / ((c : ℂ) ^ 2 * y)) / (y : ℂ) ^ ((n : ℂ) / 2))
      atTop (𝓝 (gaussSumL L c a 0)) := by
  refine (gauss_series_tendsto L c a).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hcov : (ZLattice.covolume L volume : ℂ) ≠ 0 := by
    have := ZLattice.covolume_pos L volume
    exact_mod_cast this.ne'
  set τ : ℂ := I * y - d / c with hτ
  have hτim : 0 < τ.im := by simp [hτ, hy]
  have hτ' : τ + d / c = I * y := by rw [hτ]; ring
  have hγ : (a * τ + b) / (c * τ + d) = (a : ℂ) / c + I / ((c : ℂ) ^ 2 * y) := by
    have hd : ((a : ℂ) * d - b * c) = 1 := by exact_mod_cast hdet
    have hden : (c : ℂ) * τ + d = c * (I * y) := by rw [hτ]; field_simp; ring
    rw [hden]
    rw [hτ]
    field_simp
    have hI : I ^ 2 = -1 := I_sq
    linear_combination (-1 : ℂ) * hd - hI
  have h := theta_gamma L hint hev a b d c hdet τ hτim
  rw [hγ, hτ'] at h
  have hpow : ((I * y) / I) ^ ((n : ℂ) / 2) = (y : ℂ) ^ ((n : ℂ) / 2) := by
    rw [mul_div_cancel_left₀ _ I_ne_zero]
  rw [hpow] at h
  have hypow : (y : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hy0 h.1
  rw [h]
  field_simp

end RH.LevelTheta
