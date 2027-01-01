import Vendor.Whole.Jan01.GasCharge.Curve
import Vendor.Whole.Dec24.DensityFunctional.HohenbergKohn
import Vendor.Whole.Jan01.DeepCentre.CentreJoin

/-!
# The density functional right of the critical line

Tom, 2027-01-01: "now do the density functional right of the line".

The tree's density functional (`RH.DensityFunctional`, Hohenberg–Kohn, 24 December) is `∏_p ρ_p(0)`, the product over the primes of
their densities, Poisson's kernel of radius `p^{−σ}` at the Satake angle. It was proved for `σ > 1` only (`wave_functional`,
`RH.DensityFabric.hasProd_density`), where the product converges in any order; below `1` it does not (`HohenbergKohn.lean`: "Not
here: `σ ≤ 1`, where the product does not converge"). Taken in the order of the primes it does, down to the critical line: each
density is the pair of squares `1 − p^{−2σ}` times the factor of the charged gas (`density_eq`), and both products converge for
`σ > ½` (`pairs_tendsto`, `RH.GasCharge.wave_gas`, `curve_gas`).

* **`wave_density_right`**: for a wave with Ramanujan's bound and its zeros on the line, at every `σ > ½`,
  `∏_{p ≤ x} ρ_p(0) → L(ψ, σ)/ζ(2σ)`; **`every_wave_density_right`**: for every wave of the billiard, on constantterm/gln.
* **`curve_density_right`**: for every elliptic curve over `ℚ`, at every `σ > ½`, the product of its densities at the angle `0`
  (`curveDensity`, with the centre's coefficients `c_p = a_p/√p`, `RH.DeepCentre.cE`) tends to
  `L(E, σ + ½)/ζ(2σ)` times a correction at the finitely many bad primes, and the limit is not zero. No hypothesis.
* **`curveDensity_centre`**: at `σ = ½` the same product is the tree's `RH.DensityFabric.densityCentreProduct`, which falls like
  `(log x)^{−(rank + 1)}` under the deep form at the centre (`density_centre_asymptotic_deep`).

**What it teaches.** The density functional has a value at every `σ` right of the line, and it is the charged gas divided by the
pair of squares: `L(σ)/ζ(2σ)`. For the curve it stays finite and nonzero up to the centre and then falls at the centre like
`(log x)^{−(rank + 1)}`: the `+1` is the pole of `ζ(2σ)` at `σ = ½`, the rank is the zero of `L(E, s)` at `s = 1`. The two
readings of `densityL`'s order `rank + 1` (`RH.DensityFabric.curve_density_product`) are the two limits of one product.

**Triviality.** Each density factors by an identity; the content is the two gases' convergence (`wave_gas`, `curve_gas`).

**Not here.** Unconditional convergence for `σ ≤ 1` (false). The product at the centre itself (`RH.DeepCentre`). Which families of
densities come from a wave.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology MeasureTheory Set

namespace RH.GasCharge

open RH.Hammer.WeilCohnElkies (poissonK)
open RH.DensityFunctional (density angle cos_angle density_zero)
open RH.CurveExplicit (pairN pairN_cases curveC curveF)
open RH.BilliardBound (HeckeWave)

/-! ## 1. The pair of squares -/

theorem ofReal_rpow_neg {p : ℕ} (σ : ℝ) : (((p : ℝ) ^ (-σ) : ℝ) : ℂ) = (p : ℂ) ^ (-(σ : ℂ)) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) p), Complex.ofReal_natCast, Complex.ofReal_neg]

/-- **The pairs of the squares**: `∏_{p ≤ x} (1 − p^{−2σ}) → 1/ζ(2σ)` for `σ > ½`. -/
theorem pairs_tendsto {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), (1 - ((p : ℂ) ^ (-(σ : ℂ))) ^ 2)) atTop
      (𝓝 (riemannZeta (2 * σ))⁻¹) := by
  have h2 : 1 < (2 * (σ : ℂ)).re := by
    rw [show (2 * (σ : ℂ)).re = 2 * σ by simp]; linarith
  have hζ := riemannZeta_ne_zero_of_one_lt_re h2
  refine (((riemannZeta_eulerProduct h2).inv₀ hζ).comp (tendsto_add_atTop_nat 1)).congr fun x => ?_
  simp only [Function.comp_apply, Finset.prod_inv_distrib, inv_inv]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [show -(2 * (σ : ℂ)) = ((2 : ℕ) : ℂ) * (-(σ : ℂ)) by push_cast; ring, Complex.cpow_nat_mul]

/-! ## 2. The wave's densities -/

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **A prime's density at the angle `0` is the pair of squares times the wave's factor**:
`ρ_p(0) = (1 − p^{−2σ})(1 − b(p) p^{−σ} + p^{−2σ})^{−1}`. -/
theorem density_eq (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {p : ℕ} (hp : p.Prime)
    (σ : ℝ) : ((density lam σ p 0 : ℝ) : ℂ) = (1 - ((p : ℂ) ^ (-(σ : ℂ))) ^ 2) *
      (1 - heckeB lam p * (p : ℂ) ^ (-(σ : ℂ)) + ((p : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹ := by
  rw [density_zero, ← ofReal_rpow_neg σ, heckeB_eq h hp]
  unfold poissonK
  rw [cos_angle hp.pos (hR p hp)]
  push_cast
  rw [div_eq_mul_inv]
  congr 2
  ring

/-- **The density functional right of the line**: for a wave with Ramanujan's bound and its zeros on the line, at every `σ > ½`
the product of the primes' densities at the angle `0`, in the order of the primes, tends to `L(ψ, σ)/ζ(2σ)`. -/
theorem wave_density_right (h : HeckeWave ψ s lam) (hR : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p)
    (hz : RH.WaveExplicit.OnLine ψ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), ((density lam σ p 0 : ℝ) : ℂ)) atTop
      (𝓝 (RH.WaveExplicit.Lw h σ / riemannZeta (2 * σ))) := by
  have hu : 1 / 2 < (σ : ℂ).re := by rwa [Complex.ofReal_re]
  have h1 := (pairs_tendsto hσ).mul (wave_gas h hR hz hu)
  rw [inv_mul_eq_div] at h1
  refine h1.congr fun x => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => (density_eq h hR (Nat.prime_of_mem_primesBelow hp) σ).symm

/-- **For every wave of the billiard**, on constantterm/gln's two statements. -/
theorem every_wave_density_right (hE : RH.GLnWaves.EigenformSource) (hC : RH.GLnWaves.MaassCoefficients)
    (h : HeckeWave ψ s lam) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), ((density lam σ p 0 : ℝ) : ℂ)) atTop
      (𝓝 (RH.WaveExplicit.Lw h σ / riemannZeta (2 * σ))) :=
  wave_density_right h (RH.GLnWaves.ramanujan_of_gln hE hC ψ s lam h) (RH.GLnWaves.waveZerosOnLine_of_gln hE ψ s lam h) hσ

/-! ## 3. The curve's densities -/

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The centre's coefficient is `t_p/√p` at every prime. -/
theorem cE_eq {p : ℕ} (hp : p.Prime) : RH.DeepCentre.cE E p = ((pairN E p).1 : ℝ) / √(p : ℝ) := by
  have hl : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hw := primeWt_curve E hp
  rw [primeWt, if_pos hp, (curve_charges E hp).1] at hw
  rw [RH.DeepCentre.cE, ← hw, ← Complex.ofReal_mul, Complex.ofReal_re, mul_div_assoc, div_self hl, mul_one]

theorem abs_cE_le {p : ℕ} (hp : p.Prime) : |RH.DeepCentre.cE E p| ≤ 2 := by
  rw [cE_eq E hp]
  rcases pairN_cases E hp with ⟨-, ht⟩ | ⟨-, ht⟩
  · exact RH.PrimeLayer.coeff_le_two (by exact_mod_cast hp.pos) (by exact_mod_cast ht)
  · have hs1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hp.one_lt.le)
    have h1 : |((pairN E p).1 : ℝ)| ≤ 1 := by exact_mod_cast ht
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hp.pos : (0 : ℝ) < p)), div_le_iff₀ (by linarith)]
    linarith

/-- **The curve's density at a prime**: Poisson's kernel of radius `p^{−σ}` at the curve's angle, `2 cos θ_p = c_p = a_p/√p`. -/
def curveDensity (σ : ℝ) (p : ℕ) : ℝ := poissonK ((p : ℝ) ^ (-σ)) (Real.arccos (RH.DeepCentre.cE E p / 2))

/-- **At the centre it is the tree's product of the densities**, `RH.DensityFabric.densityCentreProduct`. -/
theorem curveDensity_centre (x : ℕ) :
    ∏ p ∈ Nat.primesBelow (x + 1), curveDensity E (1 / 2) p = RH.DensityFabric.densityCentreProduct (RH.DeepCentre.cE E) x := by
  unfold RH.DensityFabric.densityCentreProduct
  refine Finset.prod_congr ?_ fun p _ => rfl
  ext p
  simp [RH.DensityFabric.primesUpTo, Nat.mem_primesBelow, Nat.lt_succ_iff]

theorem curveDensity_eq {p : ℕ} (hp : p.Prime) (σ : ℝ) :
    ((curveDensity E σ p : ℝ) : ℂ) = (1 - ((p : ℂ) ^ (-(σ : ℂ))) ^ 2) *
      (1 - ((RH.DeepCentre.cE E p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ)) + ((p : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_cE_le E hp)
  rw [← ofReal_rpow_neg σ]
  unfold curveDensity poissonK
  rw [Real.cos_arccos (by linarith) (by linarith)]
  push_cast
  rw [div_eq_mul_inv]
  congr 2
  ring

/-- The product of the two charges' factors, in the centre's coefficient. -/
theorem gasFactor_eq {p : ℕ} (hp : p.Prime) (X : ℂ) :
    (1 - curveSatA E p * X) * (1 - curveSatB E p * X) =
      1 - ((RH.DeepCentre.cE E p : ℝ) : ℂ) * X + ((((pairN E p).2 : ℝ) / p : ℝ) : ℂ) * X ^ 2 := by
  obtain ⟨hs, hm, -, -⟩ := curve_charges E hp
  rw [cE_eq E hp]
  linear_combination (-X) * hs + X ^ 2 * hm

theorem gasFactor_ne {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 / 2 < σ) :
    (1 - curveSatA E p * (p : ℂ) ^ (-(σ : ℂ))) * (1 - curveSatB E p * (p : ℂ) ^ (-(σ : ℂ))) ≠ 0 := by
  have hre : 1 / 2 ≤ (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ.le
  have hA := (norm_mul_cpow_le (fun n hn => (curve_charges E hn).2.2.1) hp hre).trans
    (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le le_rfl)
  have hB := (norm_mul_cpow_le (fun n hn => (curve_charges E hn).2.2.2) hp hre).trans
    (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le le_rfl)
  exact mul_ne_zero (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hA))
    (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hB))

/-- The correction at a prime: the curve's own factor over the density's. It is `1` at every good prime. -/
def curveRatio (σ : ℝ) (p : ℕ) : ℂ :=
  (1 - curveSatA E p * (p : ℂ) ^ (-(σ : ℂ))) * (1 - curveSatB E p * (p : ℂ) ^ (-(σ : ℂ))) *
    (1 - ((RH.DeepCentre.cE E p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ)) + ((p : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹

theorem denom_ne {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    1 - ((RH.DeepCentre.cE E p : ℝ) : ℂ) * (p : ℂ) ^ (-(σ : ℂ)) + ((p : ℂ) ^ (-(σ : ℂ))) ^ 2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_cE_le E hp)
  set r : ℝ := (p : ℝ) ^ (-σ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hpos : 0 < 1 - RH.DeepCentre.cE E p * r + r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hr0, pow_pos (sub_pos.2 hr1) 2]
  rw [← ofReal_rpow_neg σ, ← hr]
  exact_mod_cast hpos.ne'

theorem curveRatio_good {p : ℕ} (hp : p.Prime) (hg : (pairN E p).2 = p) {σ : ℝ} (hσ : 0 < σ) :
    curveRatio E σ p = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd : ((((pairN E p).2 : ℝ) / p : ℝ) : ℂ) = 1 := by
    rw [show ((pairN E p).2 : ℝ) = p by exact_mod_cast hg, div_self hp0, Complex.ofReal_one]
  rw [curveRatio, gasFactor_eq E hp, hd, one_mul, mul_inv_cancel₀]
  exact denom_ne E hp hσ

theorem curveDensity_split {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ((curveDensity E σ p : ℝ) : ℂ) = (1 - ((p : ℂ) ^ (-(σ : ℂ))) ^ 2) *
      ((1 - curveSatA E p * (p : ℂ) ^ (-(σ : ℂ))) * (1 - curveSatB E p * (p : ℂ) ^ (-(σ : ℂ))))⁻¹ * curveRatio E σ p := by
  have hg := gasFactor_ne E hp hσ
  rw [curveDensity_eq E hp, curveRatio]
  set g := (1 - curveSatA E p * (p : ℂ) ^ (-(σ : ℂ))) * (1 - curveSatB E p * (p : ℂ) ^ (-(σ : ℂ))) with hgdef
  rw [show ∀ a b : ℂ, a * g⁻¹ * (g * b) = a * (g⁻¹ * g) * b from fun a b => by ring, inv_mul_cancel₀ hg, mul_one]

/-- **The curve's density functional right of the centre**: for every elliptic curve over `ℚ`, at every `σ > ½`, the product of its
densities at the angle `0`, in the order of the primes, tends to `L(E, σ + ½)/ζ(2σ)` times the correction at the bad primes
(all below `P`), and the limit is not zero. No hypothesis. -/
theorem curve_density_right {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ P : ℕ, (∀ p : ℕ, p.Prime → P < p → (pairN E p).2 = p) ∧
      Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), ((curveDensity E σ p : ℝ) : ℂ)) atTop
        (𝓝 (curveF E σ / riemannZeta (2 * σ) * ∏ p ∈ Nat.primesBelow (P + 1), curveRatio E σ p)) ∧
      curveF E σ / riemannZeta (2 * σ) * ∏ p ∈ Nat.primesBelow (P + 1), curveRatio E σ p ≠ 0 := by
  obtain ⟨P, hP⟩ := RH.DeepCentre.Centre.eventually_good E
  refine ⟨P, hP, ?_, ?_⟩
  · have hu : 1 / 2 < (σ : ℂ).re := by rwa [Complex.ofReal_re]
    have hR : Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), curveRatio E σ p) atTop
        (𝓝 (∏ p ∈ Nat.primesBelow (P + 1), curveRatio E σ p)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop P] with x hx
      refine Finset.prod_subset (fun p hp => ?_) (fun p hp hp' => ?_)
      · rw [Nat.mem_primesBelow] at hp ⊢
        exact ⟨by omega, hp.2⟩
      · rw [Nat.mem_primesBelow] at hp hp'
        have hpP : P < p := by
          by_contra hc
          exact hp' ⟨by omega, hp.2⟩
        exact curveRatio_good E hp.2 (hP p hp.2 hpP) (by linarith)
    have h1 := ((pairs_tendsto hσ).mul (curve_gas E hu)).mul hR
    have e : (riemannZeta (2 * σ))⁻¹ * curveF E σ * ∏ p ∈ Nat.primesBelow (P + 1), curveRatio E σ p =
        curveF E σ / riemannZeta (2 * σ) * ∏ p ∈ Nat.primesBelow (P + 1), curveRatio E σ p := by ring
    rw [e] at h1
    refine h1.congr fun x => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => (curveDensity_split E (Nat.prime_of_mem_primesBelow hp) hσ).symm
  · have hF : curveF E σ ≠ 0 := fun h0 => by
      have := RH.CurveExplicit.curveF_zero_re E (ρ := (σ : ℂ)) (by rw [Complex.ofReal_re]; linarith) h0
      rw [Complex.ofReal_re] at this
      linarith
    have h2 : 1 < (2 * (σ : ℂ)).re := by
      rw [show (2 * (σ : ℂ)).re = 2 * σ by simp]; linarith
    refine mul_ne_zero (div_ne_zero hF (riemannZeta_ne_zero_of_one_lt_re h2)) ?_
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have hp' := Nat.prime_of_mem_primesBelow hp
    exact mul_ne_zero (gasFactor_ne E hp' hσ) (inv_ne_zero (denom_ne E hp' (by linarith)))

end RH.GasCharge
