import Vendor.Whole.Dec25.LimitsAreArea.VagueLimits
import Vendor.Whole.Dec25.LimitsAreArea.EisensteinPart

/-!
# `LimitsAreArea` from the Weyl criterion of the even spectrum

The weak limits of `|ψ_j|² dA` are identified by their integrals against a family of test functions that is uniformly dense
on the closed table. Because `|ψ_j|²` is even and `SL₂(ℤ)`-invariant, the family is that of the even spectrum: the constant,
the incomplete Eisenstein series `E(·|h)` (`EisensteinPart.lean`), and the even Hecke–Maaß cusp forms (`EvenWave`).

Used by name: `limitsAreArea_iff_test`, `limit_compl_closure`, `tendsto_integral_of_tendsto`, `exists_bcf`
(`VagueLimits.lean`); `incEis`, `TestProfile`, `EisensteinPart` (`EisensteinPart.lean`); `integral_sq`, `integrableOn_sq`
(`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean`); `WeylLaw.area_tile_real`.

New:
* `EvenWave u r mu`: an even Hecke–Maaß cusp form of the modular group (`u(−z̄) = u(z)`, zero constant term), the even
  counterpart of the tree's `HeckeWave`.
* `IsTest`: the three kinds of test function, as functions on the table.
* `EvenWeylDensity` (named Prop): every continuous `f` of compact support is, on the closed table, within `ε` of a finite real
  combination of bounded continuous functions each equal on the table to a test function.
* `EisensteinPartR`, `CuspPart` (named Props): `∫_tile t |ψ_j|² → (area)⁻¹ ∫_tile t` for the Eisenstein and the cusp tests.
* `tendsto_isTest`: the constant is proved; `limitsAreArea_of_weyl`: **`EvenWeylDensity ∧ EisensteinPartR ∧ CuspPart →
  LimitsAreArea`**, the ε-argument with the portmanteau theorem and the Riesz uniqueness of `limitsAreArea_iff_test`.

What the three Props are in the literature. `EvenWeylDensity` is the density of incomplete Eisenstein series and Maaß cusp
forms in `C₀` of the modular surface (a finite measure annihilating them, smoothed by a point-pair kernel, is an `L²` function
orthogonal to the whole even spectrum). `EisensteinPartR` is, by `eisensteinPart_iff_coeff` and Mellin inversion, a bound on
`ζ(w) L(w, Sym² ψ_j)` on `Re w = ½`. `CuspPart` is, by Watson's triple product formula, the statement
`L(½, u × ψ_j × ψ_j) / (L(1, Sym² ψ_j)² L(1, Sym² u)) · (archimedean factor ≍ t_j^{−1}) → 0`; the tree has no triple-product
`L`-function, so the formula is not stated as a Lean identity here.

Triviality: none of the three Props mentions `LimitsAreArea` or a weak limit; `CuspPart` and `EisensteinPartR` are about
single sequences of numbers `∫_tile t |ψ_j|²`, and `EvenWeylDensity` is about functions only, with no wave in it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open scoped Topology ENNReal NNReal BoundedContinuousFunction MatrixGroups
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis RH.GravityLaw.ClassicalLimit

/-- **An even Hecke–Maaß cusp form** of `SL₂(ℤ)`: smooth, invariant, even under `z ↦ −z̄`, not zero, an eigenfunction of the
Laplacian and of every Hecke operator, with zero constant term on every horizontal line. -/
structure EvenWave (u : ℂ → ℂ) (r : ℂ) (mu : ℕ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiffOn ℝ n u upper
  ne : ∃ z : ℍ, u z ≠ 0
  inv : ∀ (γ : SL(2, ℤ)) (z : ℍ), u (γ • z : ℍ) = u z
  even : ∀ z : ℍ, u (-(starRingEnd ℂ) (z : ℂ)) = u z
  lap : ∀ z : ℍ, RH.Paths.Scattering.hypLap u z = RH.SelbergHalf.lap 2 r * u z
  hecke : ∀ p : ℕ, p.Prime → ∀ z : ℍ, u (p * z) + ∑ j ∈ Finset.range p, u ((z + j) / p) = mu p * u z
  cusp : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, u ((x : ℂ) + (y : ℂ) * Complex.I) = 0

/-- The mean over the table. -/
def mean (t : ℍ → ℝ) : ℝ := ((volume : Measure ℍ).real tile)⁻¹ * ∫ z in tile, t z

/-- **The test functions of the even spectrum**, on the table. -/
inductive IsTest : (ℍ → ℝ) → Prop
  | const (c : ℝ) : IsTest fun _ => c
  | eis (h : ℝ → ℝ) (hh : TestProfile h) : IsTest fun z => (incEis (fun y => ENNReal.ofReal (h y)) z).toReal
  | cusp (u : ℂ → ℂ) (r : ℂ) (mu : ℕ → ℂ) (hu : EvenWave u r mu) : IsTest fun z => (u z).re

/-- **The Weyl density of the even spectrum** (named Prop): every continuous `f` of compact support is, on the closed table,
uniformly within `ε` of a finite real combination of bounded continuous functions, each of which is a test function on the
table. -/
def EvenWeylDensity : Prop :=
  ∀ f : ℍ → ℝ, Continuous f → HasCompactSupport f → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (g : Fin n → ℍ →ᵇ ℝ) (a : Fin n → ℝ), (∀ i, ∃ t, IsTest t ∧ ∀ z ∈ tile, g i z = t z) ∧
      ∀ z ∈ closure tile, |f z - ∑ i, a i * g i z| ≤ ε

/-- **The Eisenstein part**, in real numbers (named Prop). -/
def EisensteinPartR : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ h : ℝ → ℝ, TestProfile h →
      Tendsto (fun j => ∫ z in tile, (incEis (fun y => ENNReal.ofReal (h y)) z).toReal * ‖ψ j z‖ ^ 2) atTop
        (𝓝 (mean fun z => (incEis (fun y => ENNReal.ofReal (h y)) z).toReal))

/-- **The cusp part** (named Prop): for every even Hecke–Maaß cusp form `u`, `∫_tile Re u |ψ_j|² → mean of Re u`. -/
def CuspPart : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ (u : ℂ → ℂ) (r : ℂ) (mu : ℕ → ℂ), EvenWave u r mu →
      Tendsto (fun j => ∫ z in tile, (u z).re * ‖ψ j z‖ ^ 2) atTop (𝓝 (mean fun z => (u z).re))

variable {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}

theorem volume_real_tile_ne_zero : (volume : Measure ℍ).real tile ≠ 0 := by
  rw [WeylLaw.area_tile_real]
  positivity

/-- The constant test function: `∫_tile c |ψ_j|² = c`, which is its mean. -/
theorem tendsto_const_test (hb : IsWaveBasis b ψ s lam) (c : ℝ) :
    Tendsto (fun j => ∫ z in tile, c * ‖ψ j z‖ ^ 2) atTop (𝓝 (mean fun _ => c)) := by
  have e1 : ∀ j, ∫ z in tile, c * ‖ψ j z‖ ^ 2 = c := fun j => by
    rw [integral_const_mul, integral_sq hb j, mul_one]
  have e2 : mean (fun _ => c) = c := by
    rw [mean, setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ volume_real_tile_ne_zero, one_mul]
  simp only [e1, e2]
  exact tendsto_const_nhds

/-- **Every test function has the mean as its limit**, given the two named parts. -/
theorem tendsto_isTest (hE : EisensteinPartR) (hC : CuspPart) (hb : IsWaveBasis b ψ s lam) {t : ℍ → ℝ}
    (ht : IsTest t) : Tendsto (fun j => ∫ z in tile, t z * ‖ψ j z‖ ^ 2) atTop (𝓝 (mean t)) := by
  cases ht with
  | const c => exact tendsto_const_test hb c
  | eis h hh => exact hE b ψ s lam hb h hh
  | cusp u r mu hu => exact hC b ψ s lam hb u r mu hu

theorem integrableOn_bcf_mul_sq (hb : IsWaveBasis b ψ s lam) (F : ℍ →ᵇ ℝ) (j : ℕ) :
    IntegrableOn (fun z => F z * ‖ψ j z‖ ^ 2) tile :=
  (integrableOn_sq hb j).bdd_mul F.continuous.aestronglyMeasurable (ae_of_all _ fun z => F.norm_coe_le_norm z)

theorem integrableOn_bcf (F : ℍ →ᵇ ℝ) : IntegrableOn (fun z => F z) tile :=
  F.integrable (volume.restrict tile)

/-- A finite combination of bounded continuous functions. -/
def comb {n : ℕ} (g : Fin n → ℍ →ᵇ ℝ) (a : Fin n → ℝ) : ℍ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => ∑ i, a i * g i z)
    (continuous_finsetSum _ fun i _ => continuous_const.mul (g i).continuous) (∑ i, |a i| * ‖g i‖) fun z => by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((g i).norm_coe_le_norm z) (abs_nonneg _)

theorem comb_apply {n : ℕ} (g : Fin n → ℍ →ᵇ ℝ) (a : Fin n → ℝ) (z : ℍ) : comb g a z = ∑ i, a i * g i z := rfl

/-- **A combination of test functions has the mean as its limit.** -/
theorem tendsto_comb (hE : EisensteinPartR) (hC : CuspPart) (hb : IsWaveBasis b ψ s lam) {n : ℕ}
    (g : Fin n → ℍ →ᵇ ℝ) (a : Fin n → ℝ) (hg : ∀ i, ∃ t, IsTest t ∧ ∀ z ∈ tile, g i z = t z) :
    Tendsto (fun j => ∫ z in tile, comb g a z * ‖ψ j z‖ ^ 2) atTop (𝓝 (mean (comb g a))) := by
  have hone : ∀ i, Tendsto (fun j => ∫ z in tile, g i z * ‖ψ j z‖ ^ 2) atTop (𝓝 (mean (g i))) := fun i => by
    obtain ⟨t, ht, hgt⟩ := hg i
    have e1 : ∀ j, ∫ z in tile, g i z * ‖ψ j z‖ ^ 2 = ∫ z in tile, t z * ‖ψ j z‖ ^ 2 := fun j =>
      setIntegral_congr_fun measurableSet_tile fun z hz => by simp only [hgt z hz]
    have e2 : mean (g i) = mean t := by
      rw [mean, mean, setIntegral_congr_fun measurableSet_tile fun z hz => hgt z hz]
    simp only [e1, e2]
    exact tendsto_isTest hE hC hb ht
  have e1 : ∀ j, ∫ z in tile, comb g a z * ‖ψ j z‖ ^ 2 = ∑ i, a i * ∫ z in tile, g i z * ‖ψ j z‖ ^ 2 := fun j => by
    simp only [comb_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      ring
    · have := (integrableOn_bcf_mul_sq hb (g i) j).const_mul (a i)
      refine this.congr (ae_of_all _ fun z => ?_)
      simp only
      ring
  have e2 : mean (comb g a) = ∑ i, a i * mean (g i) := by
    simp only [mean, comb_apply]
    rw [integral_finsetSum _ fun i _ => (integrableOn_bcf (g i)).const_mul (a i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring
  simp only [e1, e2]
  exact tendsto_finsetSum _ fun i _ => (hone i).const_mul (a i)

/-- **`LimitsAreArea` from the Weyl criterion**: the density of the even test functions and the two parts give it. -/
theorem limitsAreArea_of_weyl (hD : EvenWeylDensity) (hE : EisensteinPartR) (hC : CuspPart) : LimitsAreArea := by
  rw [limitsAreArea_iff_test]
  intro b ψ s lam hb φ hφ ν hν f hf hfc
  obtain ⟨Ff, hFf⟩ := exists_bcf hf hfc
  have hae : ∀ᵐ z ∂(ν : Measure ℍ), z ∈ closure tile := mem_ae_iff.2 (limit_compl_closure hb hν)
  have haeT : ∀ᵐ z ∂((volume : Measure ℍ).restrict tile), z ∈ closure tile :=
    (ae_restrict_mem measurableSet_tile).mono fun z hz => subset_closure hz
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, g, a, hg, hfg⟩ := hD f hf hfc (ε / 2) (by positivity)
  set G := comb g a with hGdef
  -- the limit of the combination is its mean
  have hG1 : ∫ z, G z ∂(ν : Measure ℍ) = mean G := by
    have h1 := tendsto_integral_of_tendsto hb hν G
    have h2 := (tendsto_comb hE hC hb g a hg).comp hφ
    exact tendsto_nhds_unique h1 h2
  -- `f` and `G` against `ν`
  have hG2 : |∫ z, f z ∂(ν : Measure ℍ) - ∫ z, G z ∂(ν : Measure ℍ)| ≤ ε / 2 := by
    have hi1 : Integrable (fun z => f z) (ν : Measure ℍ) := by
      rw [← hFf]; exact Ff.integrable _
    rw [← integral_sub hi1 (G.integrable _)]
    have h := norm_integral_le_of_norm_le_const (μ := (ν : Measure ℍ)) (f := fun z => f z - G z) (C := ε / 2)
      (hae.mono fun z hz => by rw [Real.norm_eq_abs, hGdef, comb_apply]; exact hfg z hz)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h
  -- `f` and `G` against the area
  have hG3 : |mean G - mean f| ≤ ε / 2 := by
    have hi1 : IntegrableOn (fun z => f z) tile := by
      rw [← hFf]; exact integrableOn_bcf Ff
    have e : mean G - mean f = ((volume : Measure ℍ).real tile)⁻¹ * ∫ z in tile, (G z - f z) := by
      rw [mean, mean, ← mul_sub, integral_sub (integrableOn_bcf G) hi1]
    have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure ℍ).restrict tile) (f := fun z => G z - f z)
      (C := ε / 2) (haeT.mono fun z hz => by
        rw [Real.norm_eq_abs, abs_sub_comm, hGdef, comb_apply]; exact hfg z hz)
    rw [Real.norm_eq_abs, measureReal_restrict_apply_univ] at h
    have hpos : 0 < (volume : Measure ℍ).real tile := by rw [WeylLaw.area_tile_real]; positivity
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hpos)]
    calc ((volume : Measure ℍ).real tile)⁻¹ * |∫ z in tile, (G z - f z)|
        ≤ ((volume : Measure ℍ).real tile)⁻¹ * (ε / 2 * (volume : Measure ℍ).real tile) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hpos.le)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  have e : ∫ z, f z ∂(ν : Measure ℍ) - ((volume : Measure ℍ).real tile)⁻¹ * ∫ z in tile, f z =
      (∫ z, f z ∂(ν : Measure ℍ) - ∫ z, G z ∂(ν : Measure ℍ)) + (mean G - mean f) := by
    rw [hG1]; simp only [mean]; ring
  rw [e]
  calc |(∫ z, f z ∂(ν : Measure ℍ) - ∫ z, G z ∂(ν : Measure ℍ)) + (mean G - mean f)|
      ≤ |∫ z, f z ∂(ν : Measure ℍ) - ∫ z, G z ∂(ν : Measure ℍ)| + |mean G - mean f| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hG2 hG3
    _ = ε := by ring

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_of_weyl
#print axioms RH.GravityLaw.LimitsAreAreaProof.tendsto_comb
#print axioms RH.GravityLaw.LimitsAreAreaProof.tendsto_isTest
#print axioms RH.GravityLaw.LimitsAreAreaProof.tendsto_const_test
