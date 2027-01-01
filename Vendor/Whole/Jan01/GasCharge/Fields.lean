import Vendor.Whole.Jan01.GasCharge.NumberField
import Vendor.Whole.Jan01.GasCharge.Corners
import Vendor.Whole.Jan01.GasCharge.WarmCharge
import Vendor.Whole.Dec16.ShtukaRH.ShtukaRH
import Vendor.Whole.Dec22.YangMillsTheta.EisensteinCount
import Vendor.Whole.Dec25.TwinObjects.IdealCounts
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The hole, the crystal and the `ℤ²` shtuka rung are number-field gases

Tom, 2027-01-01: "Build 1–3" (of `dag/plans/2027-01-01_gas_charge_number_field_latches_todo.md`).

**1. The charge is `χ`.** The places of degree one over a prime `p` are the ideals of norm `p` (`d1_eq_idealCount`). So when
`ζ_K = ζ · L(χ)` right of `1`, the coefficients of the two `L`-series (Mathlib's `LSeries.eq_of_LSeries_eventually_eq`) give
`d₁(p) = 1 + χ(p)`: the field's charge at every prime is `χ(p)` (`charge_eq_char`). Then the field's charged quotient tends to
`L(χ, u)` at every `Re u > ½`, the renormalised gas to `bare(u)/u · L(χ, u)`, and the class number formula reads
`Res_{s=1} ζ_K = L(1, χ)` (`field_charge_char`, `field_gas_char`).

**2. The corners.** The tree has three such fields: `ℚ(i)` with `χ₄` (`RH.ShtukaRH.dedekindZeta_eq_gaussLFun`), `ℚ(ω)` with `χ₋₃`
(`RH.EisensteinCount.dedekindZeta_eq_leta0`) and `ℚ(√5)` with `χ₅` (`RH.GoldenResidue.dedekindZeta_eq`).
* **`hole_is_gaussian_field`**, **`mass_is_gaussian_field`**: the Kerr hole's mass, `2E*(i, s)`, and over all its times between the
  walls, is `4π^{−s}Γ(s) s/(s − 1)` times the gas of `ℚ(i)`.
* **`crystal_is_eisenstein_field`**, **`crystal_over_time_field`**: the crystal at `ρ` is the gas of `ℚ(ω)`; at the photon's point
  that gas tends to `π/(3√3)` (`crystal_at_one`, with `RH.TwinObjects.residue_three`), so `L(1, χ₋₃) = π/(3√3)`
  (`LFunction_chiNeg3_one`), and six times it is the mean number of points on the hexagonal shells, `2π/√3`
  (`hexagonal_shells_are_the_crystal_gas`, with `RH.TwinObjects.hex_mean`).
* **`golden_charge_is_chi5`**, **`golden_gas_is_warm_charge`**: the golden field's charge is `χ₅`, and its gas at `s = 1` tends to the
  rate at which the warm golden charge dies (`RH.GasCharge.golden_charge`).

**3. The `ℤ²` shtuka rung.** For `ℚ(i)`, `d₁(p) = 1 + χ₄(p)` is `gaussCount p` (`d1_gauss`), the trace of Frobenius on the rung
`1 ⊕ χ₄` (`d1_is_frobenius_trace`, with `RH.GaussianShtuka.trace_gaussRep`): the field's charge is the rung's trace less its trivial
part. The rungs `⊕ⱼ ε^{e j}`, with Frobenius determinant `∏ⱼ (1 − p^{e j} X)` (`RH.ShtukaRH.charpolyRev_diagCyc_frob`), are shifted
neutral gases, one counterterm for each shift (`rung_gas`), with limit `cycL e s · ∏ⱼ (s − e j − 1)/(s − e j)` right of the poles
(`rung_gas_value`).

**Triviality.** The coefficient comparison and the identity theorem; the content is in the field gas (join 906), the three
factorisations of `ζ_K`, and the corners' gases (join 878).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology NumberField
open scoped Real LSeries.notation
open OAI.NumberTheory.Transcendence.Arith (pPlaces mem_pPlaces)

namespace RH.GasCharge

/-- OpenAI's finite places, `HeightOneSpectrum (𝓞 K)`. -/
local notation "𝔓" => OAI.NumberTheory.Transcendence.Arith.FinPlace

variable (K : Type) [Field K] [NumberField K]

/-! ## 1. The degree-one places are the ideals of prime norm, and the charge is `χ` -/

/-- The place of an ideal of prime norm. -/
def placeOf {p : ℕ} (hp : p.Prime) (I : {I : Ideal (𝓞 K) // Ideal.absNorm I = p}) : 𝔓 K :=
  ⟨I.1, Ideal.isPrime_of_irreducible_absNorm (by rw [I.2]; exact hp),
    fun h => hp.ne_zero (by rw [← I.2, h, Ideal.absNorm_bot])⟩

theorem placeOf_mem {p : ℕ} (hp : p.Prime) (I : {I : Ideal (𝓞 K) // Ideal.absNorm I = p}) :
    placeOf K hp I ∈ (pPlaces K p).filter fun v => v.f = 1 := by
  have hN : Ideal.absNorm I.1 = (placeOf K hp I).resPrime.val ^ (placeOf K hp I).f := (placeOf K hp I).absNorm_eq
  obtain ⟨h1, h2⟩ := (Nat.Prime.pow_eq_iff hp).1 (hN.symm.trans I.2)
  exact Finset.mem_filter.2 ⟨mem_pPlaces.2 h1, h2⟩

/-- **The places of degree one over `p` are the ideals of norm `p`.** -/
theorem d1_eq_idealCount {p : ℕ} (hp : p.Prime) :
    d1 K p = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} := by
  let e : {v : 𝔓 K // v ∈ (pPlaces K p).filter fun v => v.f = 1} ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = p} :=
    { toFun := fun v => ⟨v.1.asIdeal, by
        obtain ⟨hv, hf⟩ := Finset.mem_filter.1 v.2
        rw [absNorm_of_mem K hv, hf, pow_one]⟩
      invFun := fun I => ⟨placeOf K hp I, placeOf_mem K hp I⟩
      left_inv := fun v => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext rfl)
      right_inv := fun I => Subtype.ext rfl }
  rw [d1, ← Nat.card_eq_finsetCard, Nat.card_congr e]

/-- If `ζ_K = ζ · L(χ)` right of `1`, the ideal counts are `1 ⋆ χ`. -/
theorem idealCount_eq_convolution {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hZ : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction χ s)
    {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) = ((1 : ℕ → ℂ) ⍟ fun m => χ m) n := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have s1 := LSeriesSummable_one_iff.mpr h2
  have s2 := DirichletCharacter.LSeriesSummable_of_one_lt_re χ h2
  refine LSeries.eq_of_LSeries_eventually_eq (f := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ))
    ((RH.NFZeta.LSeriesSummable_idealCount K h2).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    ((LSeriesSummable.convolution s1 s2).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) ?_ hn
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [LSeries_convolution' (LSeriesSummable_one_iff.mpr hx') (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hx'),
    ← DirichletCharacter.LFunction_eq_LSeries χ hx', LSeries_one_eq_riemannZeta hx', ← hZ x hx']
  rfl

theorem convolution_one_prime {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    ((1 : ℕ → ℂ) ⍟ fun m => χ m) p = 1 + χ p := by
  rw [LSeries.convolution_def]
  show ∑ q ∈ p.divisorsAntidiagonal, (1 : ℕ → ℂ) q.1 * χ q.2 = 1 + χ p
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (1 : ℕ → ℂ) a * χ b), Nat.Prime.sum_divisors hp]
  simp [Nat.div_self hp.pos]

/-- **The field's charge is `χ`**: if `ζ_K = ζ · L(χ)` right of `1`, then `d₁(p) − 1 = χ(p)` at every prime. -/
theorem charge_eq_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hZ : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction χ s)
    {p : ℕ} (hp : p.Prime) : chargeK K p = χ p := by
  have h := idealCount_eq_convolution K χ hZ hp.ne_zero
  rw [convolution_one_prime χ hp, ← d1_eq_idealCount K hp] at h
  rw [chargeK, h]
  ring

/-- The field's gas is the neutral gas times its charged quotient. -/
theorem gas_split {u : ℂ} (hu : 1 / 2 < u.re) (x : ℕ) :
    (∏ p ∈ Nat.primesBelow (x + 1), localK K p u) * Complex.exp (-RH.DeepRH.EN (x + 1) u) =
      neutral x u * ∏ p ∈ Nat.primesBelow (x + 1), localK K p u * (1 - (p : ℂ) ^ (-u)) := by
  have hne : ∀ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-u)) ≠ 0 := fun p hp =>
    Complex.slitPlane_ne_zero (one_sub_mem_slitPlane ((norm_natCpow_le (Nat.prime_of_mem_primesBelow hp).one_lt.le
      hu.le).trans (RH.DRHDoors.rpow_neg_le_three_quarters (Nat.prime_of_mem_primesBelow hp).two_le le_rfl)))
  have h1 : (∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-u))⁻¹) *
      ∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-u)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => inv_mul_cancel₀ (hne p hp)
  rw [neutral, Finset.prod_mul_distrib]
  linear_combination (-(∏ p ∈ Nat.primesBelow (x + 1), localK K p u) * Complex.exp (-RH.DeepRH.EN (x + 1) u)) * h1

/-- **A field with `ζ_K = ζ · L(χ)` is the neutral gas and the gas charged by `χ`.** Its charged quotient tends to `L(χ, u)` at
every `Re u > ½`, and `Res_{s=1} ζ_K = L(1, χ)`. -/
theorem field_charge_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hZ : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction χ s) :
    (∀ u : ℂ, 1 / 2 < u.re → Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      localK K p u * (1 - (p : ℂ) ^ (-u))) atTop (𝓝 (DirichletCharacter.LFunction χ u))) ∧
    ((dedekindZeta_residue K : ℝ) : ℂ) = DirichletCharacter.LFunction χ 1 := by
  obtain ⟨H, hHd, -, hT, hval, h1⟩ := field_charge K
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hUdef
  have hU : IsOpen U := RH.DRHDoors.isOpen_re_gt_half
  have key : ∀ z : ℂ, 1 < z.re → H z = DirichletCharacter.LFunction χ z := fun z hz => by
    rw [hval z hz, hZ z hz, mul_div_cancel_left₀ _ (riemannZeta_ne_zero_of_one_lt_re hz)]
  have hA : AnalyticOnNhd ℂ H U := hHd.analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have h2U : (2 : ℂ) ∈ U := by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num
  have hev : H =ᶠ[𝓝 2] DirichletCharacter.LFunction χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  have heq := hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt (1 / 2)).isPreconnected h2U hev
  have h1U : (1 : ℂ) ∈ U := by show (1 : ℝ) / 2 < (1 : ℂ).re; norm_num
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [← heq (show u ∈ U from hu)]
    exact hT u hu
  · rw [← h1]
    exact heq h1U

/-- The renormalised gas of such a field tends to `bare(u)/u · L(χ, u)`. -/
theorem field_gas_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hZ : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction χ s)
    {u : ℂ} (hu : 1 / 2 < u.re) :
    Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), localK K p u) * Complex.exp (-RH.DeepRH.EN (x + 1) u)) atTop
      (𝓝 (bare u / u * DirichletCharacter.LFunction χ u)) :=
  ((neutral_tendsto hu).mul ((field_charge_char K χ hχ hZ).1 u hu)).congr fun x => (gas_split K hu x).symm

/-! ## 2. The corners -/

section Gauss

variable [IsCyclotomicExtension {4} ℚ K]

/-- The tree's two `χ₄` are one character. -/
theorem chiC_same : RH.Plans.DedekindGaussian.chiC = RH.DLadder.Low.chiC := rfl

theorem gauss_zeta (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction RH.DLadder.Low.chiC s :=
  RH.ShtukaRH.dedekindZeta_eq_gaussLFun (K := K) hs

/-- The charge of `ℚ(i)` is `χ₄`. -/
theorem gauss_charge {p : ℕ} (hp : p.Prime) : chargeK K p = RH.DLadder.Low.chiC p :=
  charge_eq_char K _ (gauss_zeta K) hp

/-- **The Kerr hole's mass is the gas of `ℚ(i)`**: `4π^{−u}Γ(u) u/(u − 1)` times the renormalised gas of the Gaussian field tends
to `2E*(i, u)` at every `Re u > ½`, `u ≠ 1`. -/
theorem hole_is_gaussian_field {u : ℂ} (hu : 1 / 2 < u.re) (h1 : u ≠ 1) :
    Tendsto (fun x : ℕ => 4 * (π : ℂ) ^ (-u) * Gamma u * (u / (u - 1) *
      ((∏ p ∈ Nat.primesBelow (x + 1), localK K p u) * Complex.exp (-RH.DeepRH.EN (x + 1) u)))) atTop
      (𝓝 (2 * RH.Paths.Scattering.eisStar UpperHalfPlane.I u)) := by
  have hu0 : u ≠ 0 := fun k => by rw [k, Complex.zero_re] at hu; linarith
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.2 h1
  have h := ((field_gas_char K RH.DLadder.Low.chiC RH.DLadder.Low.chiC_ne_one (gauss_zeta K) hu).const_mul
    (u / (u - 1))).const_mul (4 * (π : ℂ) ^ (-u) * Gamma u)
  have e : 4 * (π : ℂ) ^ (-u) * Gamma u * (u / (u - 1) *
      (bare u / u * DirichletCharacter.LFunction RH.DLadder.Low.chiC u)) =
      2 * RH.Paths.Scattering.eisStar UpperHalfPlane.I u := by
    rw [wave_at_flat (by linarith) h1, bare_of_ne h1]
    field_simp
  rwa [e] at h

/-- **Over all the hole's times, between the walls, its mass is the gas of `ℚ(i)`.** -/
theorem mass_is_gaussian_field {u : ℂ} (hu : 1 / 2 < u.re) (h1 : u.re < 1) :
    Tendsto (fun x : ℕ => 4 * (π : ℂ) ^ (-u) * Gamma u * (u / (u - 1) *
      ((∏ p ∈ Nat.primesBelow (x + 1), localK K p u) * Complex.exp (-RH.DeepRH.EN (x + 1) u)))) atTop
      (𝓝 (mellin (fun y : ℝ => ((RH.HoleComplexTime.mY y : ℝ) : ℂ) - 1 - ((1 / y : ℝ) : ℂ)) u)) := by
  have hne : u ≠ 1 := fun k => by rw [k, Complex.one_re] at h1; exact lt_irrefl _ h1
  rw [tendsto_nhds_unique (mass_over_time hu h1) (hole_mass_gases hu hne)]
  exact hole_is_gaussian_field K hu hne

end Gauss

section Eis

variable [IsCyclotomicExtension {3} ℚ K]

theorem eis_zeta (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction RH.PhotonSector.chiNeg3 s := by
  rw [RH.EisensteinCount.dedekindZeta_eq_leta0 (K := K) hs, RH.PhotonSector.Leta0]

/-- The charge of `ℚ(ω)` is `χ₋₃`. -/
theorem eis_charge {p : ℕ} (hp : p.Prime) : chargeK K p = RH.PhotonSector.chiNeg3 p :=
  charge_eq_char K _ (eis_zeta K) hp

/-- **The crystal is the gas of `ℚ(ω)`**: `6 (√3/2π)^u Γ(u) u/(u − 1)` times the renormalised gas of the Eisenstein field tends to
the crystal's wave at `ρ`, at every `Re u > ½`, `u ≠ 1`. -/
theorem crystal_is_eisenstein_field {u : ℂ} (hu : 1 / 2 < u.re) (h1 : u ≠ 1) :
    Tendsto (fun x : ℕ => 6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ u * Gamma u * (u / (u - 1) *
      ((∏ p ∈ Nat.primesBelow (x + 1), localK K p u) * Complex.exp (-RH.DeepRH.EN (x + 1) u)))) atTop
      (𝓝 (RH.HolePrimon.pair.Λ u)) := by
  have hu0 : u ≠ 0 := fun k => by rw [k, Complex.zero_re] at hu; linarith
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.2 h1
  have hv := tendsto_nhds_unique (crystal_gases hu h1)
    ((two_gases _ RH.PhotonSector.chiNeg3_ne_one hu h1).const_mul (6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ u * Gamma u))
  have h := ((field_gas_char K RH.PhotonSector.chiNeg3 RH.PhotonSector.chiNeg3_ne_one (eis_zeta K) hu).const_mul
    (u / (u - 1))).const_mul (6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ u * Gamma u)
  have e : 6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ u * Gamma u * (u / (u - 1) *
      (bare u / u * DirichletCharacter.LFunction RH.PhotonSector.chiNeg3 u)) = RH.HolePrimon.pair.Λ u := by
    rw [hv, bare_of_ne h1]
    field_simp
  rwa [e] at h

/-- **Over all the crystal's times, between the walls, it is the gas of `ℚ(ω)`.** -/
theorem crystal_over_time_field {u : ℂ} (hu : 1 / 2 < u.re) (h1 : u.re < 1) :
    Tendsto (fun x : ℕ => 6 * ((√3 / (2 * π) : ℝ) : ℂ) ^ u * Gamma u * (u / (u - 1) *
      ((∏ p ∈ Nat.primesBelow (x + 1), localK K p u) * Complex.exp (-RH.DeepRH.EN (x + 1) u)))) atTop
      (𝓝 (mellin (fun t : ℝ => ((RH.HolePrimon.bright t : ℝ) : ℂ) - 1 - ((t⁻¹ : ℝ) : ℂ)) u)) := by
  have hne : u ≠ 1 := fun k => by rw [k, Complex.one_re] at h1; exact lt_irrefl _ h1
  rw [tendsto_nhds_unique (crystal_over_time hu h1) (crystal_gases hu hne)]
  exact crystal_is_eisenstein_field K hu hne

/-- **At the photon's point the crystal's gas tends to `π/(3√3)`**, the residue of `ζ_{ℚ(ω)}`. -/
theorem crystal_at_one : Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), localK K p 1) *
    Complex.exp (-RH.DeepRH.EN (x + 1) 1)) atTop (𝓝 ((Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ)) := by
  have h := field_gas_at_one K
  rwa [RH.TwinObjects.residue_three K] at h

end Eis

/-- **`L(1, χ₋₃) = π/(3√3)`**, the value of the crystal's charged gas at the photon's point. -/
theorem LFunction_chiNeg3_one :
    DirichletCharacter.LFunction RH.PhotonSector.chiNeg3 1 = ((Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) := by
  rw [← (field_charge_char (CyclotomicField 3 ℚ) RH.PhotonSector.chiNeg3 RH.PhotonSector.chiNeg3_ne_one
    (eis_zeta (CyclotomicField 3 ℚ))).2, RH.TwinObjects.residue_three]

/-- **Six times the crystal's gas at the photon's point is the mean number of points on the hexagonal shells**: both tend to
`2π/√3`, four times the density `π/(2√3)` of the hexagonal packing. -/
theorem hexagonal_shells_are_the_crystal_gas :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, ((RH.TwinObjects.hex k).card : ℝ)) / n) atTop
        (𝓝 (2 * Real.pi / Real.sqrt 3)) ∧
      Tendsto (fun x : ℕ => 6 * ((∏ p ∈ Nat.primesBelow (x + 1), localK (CyclotomicField 3 ℚ) p 1) *
        Complex.exp (-RH.DeepRH.EN (x + 1) 1))) atTop (𝓝 ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ)) := by
  refine ⟨RH.TwinObjects.hex_mean, ?_⟩
  have h := (crystal_at_one (CyclotomicField 3 ℚ)).const_mul 6
  have e : (6 : ℂ) * ((Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) = ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rwa [e] at h

/-- The golden field's charge is `χ₅`. -/
theorem golden_charge_is_chi5 {p : ℕ} (hp : p.Prime) : chargeK RH.GoldenResidue.K p = RH.Golden.chi5 p :=
  charge_eq_char _ _ (fun s hs => RH.GoldenResidue.dedekindZeta_eq s hs) hp

/-- **The golden field's charged quotient is the gas charged by `χ₅`**, at every `Re u > ½`. -/
theorem golden_quotient {u : ℂ} (hu : 1 / 2 < u.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), localK RH.GoldenResidue.K p u * (1 - (p : ℂ) ^ (-u))) atTop
      (𝓝 (DirichletCharacter.LFunction RH.Golden.chi5 u)) :=
  (field_charge_char _ _ RH.GoldenResidue.chi5_ne_one (fun s hs => RH.GoldenResidue.dedekindZeta_eq s hs)).1 u hu

/-- **The golden field's gas at the photon's point is the rate at which the warm golden charge dies**: both tend to `2 log φ/√5`. -/
theorem golden_gas_is_warm_charge :
    Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), localK RH.GoldenResidue.K p 1) *
        Complex.exp (-RH.DeepRH.EN (x + 1) 1)) atTop (𝓝 ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ)) ∧
      Tendsto (fun β : ℝ => DirichletCharacter.LFunction RH.Golden.chi5 β / riemannZeta β / ((β : ℂ) - 1)) (𝓝[>] 1)
        (𝓝 ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ)) :=
  ⟨golden_field_gas, golden_charge⟩

/-! ## 3. The `ℤ²` shtuka rung -/

section Rung

variable [IsCyclotomicExtension {4} ℚ K]

/-- **`d₁(p) = 1 + χ₄(p)`** for `ℚ(i)`: the rung's count `gaussCount`. -/
theorem d1_gauss {p : ℕ} (hp : p.Prime) : d1 K p = RH.GaussianShtuka.gaussCount p := by
  have h := gauss_charge K hp
  rw [chargeK] at h
  have hc : ((RH.GaussianShtuka.gaussCount p : ℕ) : ℂ) = 1 + RH.DLadder.Low.chiC p := by
    rw [← Int.cast_natCast (R := ℂ), RH.GaussianShtuka.gaussCount_cast, RH.DLadder.Low.chiC_nat]
    push_cast
    rfl
  have hd : ((d1 K p : ℕ) : ℂ) = ((RH.GaussianShtuka.gaussCount p : ℕ) : ℂ) := by
    rw [hc, ← h]
    ring
  exact_mod_cast hd

/-- **The degree-one places of `ℚ(i)` over `p` are counted by the trace of Frobenius on the `ℤ²` rung `1 ⊕ χ₄`.** -/
theorem d1_is_frobenius_trace {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : RH.GluedGenus.IsFrobeniusAt σ p) :
    Matrix.trace (RH.GaussianShtuka.gaussRep σ) = (d1 K p : PadicAlgCl 2) := by
  rw [RH.GaussianShtuka.trace_gaussRep, RH.GaussianShtuka.chi4Gal_frob hp hp2 hσ, d1_gauss K hp,
    ← Int.cast_natCast (R := PadicAlgCl 2), RH.GaussianShtuka.gaussCount_cast]
  push_cast
  rfl

end Rung

/-- **The rung `⊕ⱼ ε^{e j}` is a gas of shifted neutral gases**: its Frobenius Euler product over the primes up to `x`, with one
counterterm `e^{−E(s − e j)}` for each shift, tends to `∏ⱼ bare(s − e j)/(s − e j)` at every `s` right of all the shifted lines. -/
theorem rung_gas {n : ℕ} (e : Fin n → ℕ) {s : ℂ} (hs : ∀ j, (e j : ℝ) + 1 / 2 < s.re) :
    Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1),
      (((RH.ShtukaRH.cycEulerPoly e p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹) *
        ∏ j, Complex.exp (-RH.DeepRH.EN (x + 1) (s - e j))) atTop (𝓝 (∏ j, bare (s - e j) / (s - e j))) := by
  have hj : ∀ j, 1 / 2 < (s - e j).re := fun j => by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith [hs j]
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin n)) fun j _ => neutral_tendsto (hj j)
  refine h.congr fun x => ?_
  simp only [neutral]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [RH.ShtukaRH.eval_cycEulerPoly e (Nat.prime_of_mem_primesBelow hp).ne_zero, Finset.prod_inv_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  rw [neg_sub]

/-- Right of the poles the rung's gas is its `L`-function `cycL e s = ∏ⱼ ζ(s − e j)`, times `∏ⱼ (s − e j − 1)/(s − e j)`. -/
theorem rung_gas_value {n : ℕ} (e : Fin n → ℕ) {s : ℂ} (hs : ∀ j, (e j : ℝ) + 1 < s.re) :
    ∏ j, bare (s - e j) / (s - e j) = RH.ShtukaRH.cycL e s * ∏ j, (s - e j - 1) / (s - e j) := by
  rw [RH.ShtukaRH.cycL, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hre : 1 < (s - e j).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith [hs j]
  have h1 : s - e j ≠ 1 := fun k => by rw [k, Complex.one_re] at hre; exact lt_irrefl _ hre
  rw [bare_of_ne h1]
  ring

end RH.GasCharge
