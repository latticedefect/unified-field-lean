import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.ThetaTransform
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Theta series with characteristics: the `S`- and `T`-laws, in every rank

Tom, 2027-01-01: "Start it" (the level-`N` theta build, `dag/plans/2027-01-01_level_N_theta_plan.md`, steps 1–2), for
chapter 8's weight-3 and weight-4 spaces at level 167.

**Used by name.** The tree's Poisson summation on a lattice with a shift, `SPPort.SchwartzMap.poissonSummation_lattice`
(`Vendor/Whole/Dec14/LeechLattice/SP/CohnElkies/PoissonSummationGeneral.lean`), the Gaussian kernel `thetaKernel`,
`thetaKernel_apply`, `neg_one_div_im_pos`, `DualLattice` (`Dec24/WittSixteen/RankEight/SPn`), and Mathlib's
`fourier_gaussian_innerProductSpace`. The proof is the tree's `thetaSeries_transform_S` with the shift `v` kept.

**What is proved here.** For a lattice `L ⊂ ℝⁿ` and `v ∈ ℝⁿ`, `θ_{L,v}(τ) = ∑_{ℓ ∈ L} e^{πiτ|v+ℓ|²}` (`thetaChar`):
* **`thetaChar_S`**: `θ_{L,v}(−1/τ) = covol(L)⁻¹ (τ/i)^{n/2} ∑_{m ∈ L*} e^{πiτ|m|²} e^{2πi⟨v, m⟩}`;
* **`thetaChar_T`**: if `⟨v, ℓ⟩ ∈ ℤ` and `|ℓ|² ∈ 2ℤ` for all `ℓ ∈ L` (for instance `L` even and `v ∈ L*`),
  `θ_{L,v}(τ + 1) = e^{πi|v|²} θ_{L,v}(τ)`;
* `fourier_kernel`: the Fourier transform of `x ↦ e^{πi(−1/τ)|x|²}` is `(τ/i)^{n/2} e^{πiτ|m|²}`.

For `v = 0` the `S`-law is the tree's `thetaSeries_transform_S`. With `v` running over `L*/L` the two laws give the Weil
representation of `SL₂(ℤ)` on the theta series with characteristics (plan step 3): the input of Schoeneberg's `Γ₀(N)` law.
-/

set_option autoImplicit false

open scoped SchwartzMap FourierTransform
open Complex MeasureTheory
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **The theta series with characteristic `v`**: `θ_{L,v}(τ) = ∑_{ℓ ∈ L} e^{πiτ|v+ℓ|²}`. -/
noncomputable def thetaChar (L : Submodule ℤ ℝⁿ) (v : ℝⁿ) (τ : ℂ) : ℂ :=
  ∑' ℓ : L, cexp ((Real.pi : ℂ) * I * τ * ((‖v + (ℓ : ℝⁿ)‖ ^ 2 : ℝ) : ℂ))

/-- The Fourier transform of the Gaussian kernel at `−1/τ`. -/
theorem fourier_kernel {τ : ℂ} (hτ : 0 < τ.im) (m : ℝⁿ) :
    𝓕 (fun x : ℝⁿ => thetaKernel (-1 / τ) (neg_one_div_im_pos hτ) x) m =
      (τ / I) ^ ((n : ℂ) / 2) * cexp ((Real.pi : ℂ) * I * τ * ((‖m‖ ^ 2 : ℝ) : ℂ)) := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  set b : ℂ := (Real.pi : ℂ) * (I / τ) with hbdef
  have hb : 0 < b.re := by
    have h1 := neg_one_div_im_pos hτ
    have : b.re = Real.pi * (-1 / τ).im := by
      simp [b, div_eq_mul_inv, Complex.inv_re, Complex.inv_im, Complex.mul_re, Complex.mul_im]
    rw [this]; exact mul_pos Real.pi_pos h1
  have hf : (fun x : ℝⁿ => thetaKernel (-1 / τ) (neg_one_div_im_pos hτ) x) = fun x => cexp (-b * ‖x‖ ^ 2) := by
    funext x; rw [thetaKernel_apply]; congr 1; simp [b]; field_simp
  rw [hf]
  have hg := fourier_gaussian_innerProductSpace (V := ℝⁿ) hb m
  rw [hg, finrank_euclideanSpace_fin]
  have h1 : (Real.pi : ℂ) / b = τ / I := by
    simp only [b]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : -(Real.pi : ℂ) ^ 2 * ((‖m‖ : ℂ) ^ 2) / b = (Real.pi : ℂ) * I * τ * ((‖m‖ ^ 2 : ℝ) : ℂ) := by
    simp only [b]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; push_cast; ring_nf; simp [Complex.I_sq]
  rw [h1]
  congr 1
  convert congrArg cexp h2 using 2

/-- The Poisson phase is the Euclidean inner product. -/
theorem phase (v m : ℝⁿ) : ⟪v.ofLp, m.ofLp⟫_[ℝ] = inner ℝ v m := by
  simp [RCLike.wInner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, star_trivial]

/-- **The `S`-law for theta with characteristics.** -/
theorem thetaChar_S (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L] (v : ℝⁿ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar L v (-1 / τ) = (1 / ZLattice.covolume L volume) * (τ / I) ^ ((n : ℂ) / 2) *
      ∑' m : DualLattice L, cexp ((Real.pi : ℂ) * I * τ * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
        cexp (2 * Real.pi * I * inner ℝ v (m : ℝⁿ)) := by
  let f : 𝓢(ℝⁿ, ℂ) := thetaKernel (-1 / τ) (neg_one_div_im_pos hτ)
  have hps := SPPort.SchwartzMap.poissonSummation_lattice (d := n) (L := L) (f := f) (v := v)
  have hlhs : (∑' ℓ : L, f (v + (ℓ : ℝⁿ))) = thetaChar L v (-1 / τ) := by
    simp [thetaChar, f, thetaKernel_apply]
  rw [← hlhs, hps]
  simp only [f, fourier_kernel hτ, phase, mul_assoc, tsum_mul_left]

/-- **The `T`-law for theta with characteristics.** -/
theorem thetaChar_T (L : Submodule ℤ ℝⁿ) (v : ℝⁿ) (τ : ℂ)
    (hint : ∀ ℓ : L, ∃ k : ℤ, inner ℝ v (ℓ : ℝⁿ) = k) (hev : ∀ ℓ : L, ∃ k : ℤ, ‖(ℓ : ℝⁿ)‖ ^ 2 = 2 * k) :
    thetaChar L v (τ + 1) = cexp ((Real.pi : ℂ) * I * ((‖v‖ ^ 2 : ℝ) : ℂ)) * thetaChar L v τ := by
  unfold thetaChar
  rw [← tsum_mul_left]
  congr 1; funext ℓ
  obtain ⟨a, ha⟩ := hint ℓ
  obtain ⟨b, hb⟩ := hev ℓ
  have hn : ‖v + (ℓ : ℝⁿ)‖ ^ 2 = ‖v‖ ^ 2 + 2 * a + 2 * b := by
    rw [norm_add_sq_real, ha, hb]
  rw [← Complex.exp_add]
  have : (Real.pi : ℂ) * I * (τ + 1) * ((‖v + (ℓ : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi : ℂ) * I * ((‖v‖ ^ 2 : ℝ) : ℂ) + (Real.pi : ℂ) * I * τ * ((‖v + (ℓ : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) +
        ((a + b : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    rw [hn]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end RH.LevelTheta
