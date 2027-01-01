import Vendor.Whole.Jan01.LevelTheta.Multiplier
import Vendor.Whole.Dec25.EichlerTheta.IsoFourier
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Harmonic theta series on `Γ₀(N)`: weight `k + ν`

Tom, 2027-01-01: "Weight-3 thetas" (`dag/plans/2027-01-01_level_N_theta_plan.md`, step 7).

For `P` in the tree's span of isotropic powers `ℓ_a(v)^ν` (`Dec25/EichlerTheta/IsoFourier.isoSpan`, the harmonic
polynomials of degree `ν`) with `|P(v)| ≤ K(1 + |v|²)`, and `Θ_{L,P}(τ) = ∑_{v ∈ L} P(v) e^{πiτ|v|²}` (the tree's
`ThetaEveryRank.wSeries`):

* **`thetaCharP_S`**: the `S`-law with characteristic, one Poisson summation of `exists_isoSchwartz`:
  `∑_ℓ P(v + ℓ) e^{πi(−1/τ)|v+ℓ|²} = covol⁻¹ (τ/i)^{n/2}(−τ)^ν ∑_{m ∈ L*} P(m) e^{πiτ|m|²} e^{2πi⟨v, m⟩}`.
* **`theta_gammaP`, `theta_levelP`**: the coset split of `theta_gamma` with `P(x + cμ) = c^ν P(x/c + μ)`, and the collapse of
  `theta_level`. The Gauss sums are those of `Θ_L`; `P` only rides along.
* **`theta_multiplierP`**: for `L` even and integral of rank `2k` at level `N ∣ c` and `p ≡ a (mod c)` an odd prime,
  `Θ_{L,P}(γτ) = (−1)^ν ((−1)^k |L*/L| / p) (cτ + d)^{k+ν} Θ_{L,P}(τ)`: weight `k + ν` on `Γ₀(N)` with the character of
  `Θ_L` (`gauss_level_value`).
-/

set_option autoImplicit false

open Complex MeasureTheory Module
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify
open RH.ThetaEveryRank RH.EichlerTheta
open scoped SchwartzMap FourierTransform

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Homogeneity**: `P(t v) = t^ν P(v)` on the span of isotropic powers. -/
theorem isoSpan_homog {ν : ℕ} {P : ℝⁿ → ℂ} (hP : P ∈ isoSpan n ν) (t : ℝ) (v : ℝⁿ) :
    P (t • v) = (t : ℂ) ^ ν * P v := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, -, rfl⟩ := hP
    have h : isoForm a (t • v) = (t : ℂ) * isoForm a v := by
      simp only [isoForm, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    show isoForm a (t • v) ^ ν = (t : ℂ) ^ ν * isoForm a v ^ ν
    rw [h, mul_pow]
  | zero => simp
  | add P Q _ _ hP hQ => simp only [Pi.add_apply, hP, hQ]; ring
  | smul c P _ hP => simp only [Pi.smul_apply, smul_eq_mul, hP]; ring

/-- The harmonic theta series with characteristic `v`. -/
noncomputable def thetaCharP (L : Submodule ℤ ℝⁿ) (P : ℝⁿ → ℂ) (v : ℝⁿ) (τ : ℂ) : ℂ :=
  ∑' ℓ : L, P (v + (ℓ : ℝⁿ)) * cexp ((Real.pi : ℂ) * I * τ * ((‖v + (ℓ : ℝⁿ)‖ ^ 2 : ℝ) : ℂ))

/-- **The `S`-law with characteristic, weighted.** -/
theorem thetaCharP_S (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L] {ν : ℕ} {P : ℝⁿ → ℂ}
    (hP : P ∈ isoSpan n ν) (v : ℝⁿ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaCharP L P v (-1 / τ) = (1 / ZLattice.covolume L volume) * ((τ / I) ^ ((n : ℂ) / 2) * (-τ) ^ ν) *
      ∑' m : DualLattice L, P (m : ℝⁿ) * cexp ((Real.pi : ℂ) * I * τ * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
        cexp (2 * Real.pi * I * inner ℝ v (m : ℝⁿ)) := by
  obtain ⟨f, hf1, hf2⟩ := exists_isoSchwartz hP hτ
  have hps := SPPort.SchwartzMap.poissonSummation_lattice (d := n) (L := L) (f := f) (v := v)
  have hlhs : (∑' ℓ : L, f (v + (ℓ : ℝⁿ))) = thetaCharP L P v (-1 / τ) := by
    unfold thetaCharP
    refine tsum_congr fun ℓ => ?_
    rw [hf1]
  have hm : ∀ ξ : ℝⁿ, 𝓕 (fun x : ℝⁿ => f x) ξ = (𝓕 f : 𝓢(ℝⁿ, ℂ)) ξ := fun ξ => rfl
  rw [← hlhs, hps]
  simp only [hm, hf2, phase]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun m => by ring

/-- **Splitting into cosets, weighted**: `Θ_{L,P}(a/c − 1/(c²τ')) = ∑_x e^{πi(a/c)|x|²} c^ν θ_{L,P,x/c}(−1/τ')`. -/
theorem theta_cosetsP (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    {ν : ℕ} {P : ℝⁿ → ℂ} (hP : P ∈ isoSpan n ν) (K : ℝ) (hK : ∀ v, ‖P v‖ ≤ K * (1 + ‖v‖ ^ 2))
    (a : ℤ) (c : ℕ) [NeZero c] (τ' : ℂ) (hτ' : 0 < τ'.im) :
    wSeries L P ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2) =
      ∑ k : Module.Free.ChooseBasisIndex ℤ L → Fin c,
        cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
          ((c : ℂ) ^ ν * thetaCharP L P ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (-1 / τ')) := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hτ0 : τ' ≠ 0 := by rintro rfl; simp at hτ'
  have hs := summable_wTerm L hK (im_gamma_pos a c τ' hτ' hc)
  unfold wSeries
  rw [← (cosetEquiv L c).tsum_eq]
  have hs2 : Summable ((wTerm L P ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2)) ∘ (cosetEquiv L c)) :=
    (Equiv.summable_iff (cosetEquiv L c)).2 hs
  rw [show (∑' q, wTerm L P ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2) (cosetEquiv L c q)) =
      ∑' q, ((wTerm L P ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2)) ∘ (cosetEquiv L c)) q from rfl,
    hs2.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold thetaCharP
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun μ => ?_
  obtain ⟨k1, h1⟩ := hint (rep L c k) μ
  obtain ⟨k2, h2⟩ := hev μ
  have e := coset_exponent ((rep L c k : L) : ℝⁿ) (μ : ℝⁿ) a c hc τ' hτ0 k1 k2 h1 h2
  have hsm : ((c : ℤ) • (μ : ℝⁿ)) = ((c : ℝ) • (μ : ℝⁿ)) := by
    rw [← Int.cast_smul_eq_zsmul ℝ]; simp
  have hPh : P (((rep L c k : L) : ℝⁿ) + (c : ℝ) • (μ : ℝⁿ)) =
      (c : ℂ) ^ ν * P ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ) + (μ : ℝⁿ)) := by
    rw [show ((rep L c k : L) : ℝⁿ) + (c : ℝ) • (μ : ℝⁿ) =
      (c : ℝ) • ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ) + (μ : ℝⁿ)) by
        rw [smul_add, smul_smul, mul_one_div_cancel hc, one_smul], isoSpan_homog hP]
    push_cast; rfl
  have hpt : ((cosetEquiv L c (k, μ) : L) : ℝⁿ) = ((rep L c k : L) : ℝⁿ) + (c : ℝ) • (μ : ℝⁿ) := by
    simp only [cosetEquiv, Equiv.coe_fn_mk, Submodule.coe_add, Submodule.coe_smul_of_tower, hsm]
  simp only [Function.comp_apply, wTerm, thetaTerm]
  rw [hpt, hPh]
  rw [show (Real.pi : ℂ) * I * ((‖((rep L c k : L) : ℝⁿ) + (c : ℝ) • (μ : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) *
      ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2) = (Real.pi : ℂ) * I *
      ((‖((rep L c k : L) : ℝⁿ) + (c : ℝ) • (μ : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2) from rfl, e]
  ring

/-- **The weighted analytic half**: `Θ_{L,P}(γτ) = covol⁻¹ c^ν (τ'/i)^{n/2}(−τ')^ν ∑_{m ∈ L*} P(m) e^{πiτ'|m|²} G_c(a, m)`. -/
theorem theta_gammaP (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    {ν : ℕ} {P : ℝⁿ → ℂ} (hP : P ∈ isoSpan n ν) (K : ℝ) (hK : ∀ v, ‖P v‖ ≤ K * (1 + ‖v‖ ^ 2))
    (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1) (τ : ℂ) (hτ : 0 < τ.im) :
    wSeries L P ((a * τ + b) / (c * τ + d)) =
      (1 / ZLattice.covolume L volume) * (c : ℂ) ^ ν * (((τ + d / c) / I) ^ ((n : ℂ) / 2) * (-(τ + d / c)) ^ ν) *
        ∑' m : DualLattice L, P (m : ℝⁿ) * cexp ((Real.pi : ℂ) * I * (τ + d / c) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
          gaussSumL L c a m := by
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  set τ' := τ + (d : ℂ) / c with hτ'
  have hτ'im : 0 < τ'.im := by
    have : τ' = τ + (((d : ℝ) / c : ℝ) : ℂ) := by rw [hτ']; push_cast; ring
    rw [this, Complex.add_im, Complex.ofReal_im, add_zero]; exact hτ
  have hτ'0 : τ' ≠ 0 := by rintro h; rw [h] at hτ'im; simp at hτ'im
  have hden : (c : ℂ) * τ + d ≠ 0 := by
    intro h
    have : τ' = 0 := by rw [hτ']; field_simp; linear_combination h
    exact hτ'0 this
  have hγ : (a * τ + b) / (c * τ + d) = (a : ℂ) / c + (-1 / τ') / (c : ℂ) ^ 2 := by
    rw [hτ']
    have hd : ((a : ℂ) * d - b * c) = 1 := by exact_mod_cast hdet
    have h2 : τ + (d : ℂ) / c = (c * τ + d) / c := by field_simp
    have hden' : τ * c + d ≠ 0 := by rw [mul_comm]; exact hden
    rw [h2]
    field_simp
    linear_combination (-1 : ℂ) * hd
  rw [hγ, theta_cosetsP L hint hev hP K hK a c τ' hτ'im]
  haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
  haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
  have hsd := summable_wTerm (DualLattice L) hK hτ'im
  simp only [thetaCharP_S L hP _ hτ'im, gaussSumL]
  have hsum : ∀ k : Module.Free.ChooseBasisIndex ℤ L → Fin (c : ℕ), Summable fun m : DualLattice L =>
      P (m : ℝⁿ) * cexp ((Real.pi : ℂ) * I * τ' * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
        cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (m : ℝⁿ)) := by
    intro k
    refine Summable.of_norm_bounded hsd.norm fun m => ?_
    rw [norm_mul, Complex.norm_exp (2 * Real.pi * I * _)]
    have : (2 * (Real.pi : ℂ) * I * ((inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (m : ℝⁿ) : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [this, Real.exp_zero, mul_one, wTerm, thetaTerm]
    apply le_of_eq
    congr 2
    ring
  have e1 : ∀ k : Module.Free.ChooseBasisIndex ℤ L → Fin (c : ℕ),
      cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
        ((c : ℂ) ^ ν * (1 / (ZLattice.covolume L volume : ℂ) * ((τ' / I) ^ ((n : ℂ) / 2) * (-τ') ^ ν) *
          ∑' m : DualLattice L, P (m : ℝⁿ) * cexp ((Real.pi : ℂ) * I * τ' * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
            cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (m : ℝⁿ)))) =
      1 / (ZLattice.covolume L volume : ℂ) * (c : ℂ) ^ ν * ((τ' / I) ^ ((n : ℂ) / 2) * (-τ') ^ ν) *
        ∑' m : DualLattice L, cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖((rep L c k : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
          (P (m : ℝⁿ) * cexp ((Real.pi : ℂ) * I * τ' * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
            cexp (2 * Real.pi * I * inner ℝ ((1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ)) (m : ℝⁿ))) := by
    intro k; rw [tsum_mul_left]; ring
  simp only [e1]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun k _ => (hsum k).mul_left _]
  congr 1
  refine tsum_congr fun m => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The weighted collapse**: `Θ_{L,P}(γτ) = covol⁻¹ c^ν (τ'/i)^{n/2}(−τ')^ν G_c(a, 0) Θ_{L,P}(τ)` at level `N ∣ c`. -/
theorem theta_levelP (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    {ν : ℕ} {P : ℝⁿ → ℂ} (hP : P ∈ isoSpan n ν) (K : ℝ) (hK : ∀ v, ‖P v‖ ≤ K * (1 + ‖v‖ ^ 2))
    (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    (τ : ℂ) (hτ : 0 < τ.im) :
    wSeries L P ((a * τ + b) / (c * τ + d)) =
      (1 / ZLattice.covolume L volume) * (c : ℂ) ^ ν * (((τ + d / c) / I) ^ ((n : ℂ) / 2) * (-(τ + d / c)) ^ ν) *
        (gaussSumL L c a 0 * wSeries L P τ) := by
  rw [theta_gammaP L hint hev hP K hK a b d c hdet τ hτ]
  congr 1
  have hLD : ∀ ℓ ∈ L, ℓ ∈ DualLattice L := fun ℓ hℓ => (mem_dual_iff L ℓ).2 fun y hy =>
    hint ⟨ℓ, hℓ⟩ ⟨y, hy⟩
  let g : L → DualLattice L := fun ℓ => ⟨ℓ, hLD ℓ ℓ.2⟩
  have hg : Function.Injective g := fun x y h => Subtype.ext (congrArg (fun z : DualLattice L => (z : ℝⁿ)) h)
  set f : DualLattice L → ℂ := fun m =>
    P (m : ℝⁿ) * cexp ((Real.pi : ℂ) * I * (τ + d / c) * ((‖(m : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) * gaussSumL L c a m with hf
  have hsupp : Function.support f ⊆ Set.range g := by
    intro m hm
    by_cases hmL : (m : ℝⁿ) ∈ L
    · exact ⟨⟨m, hmL⟩, rfl⟩
    · exfalso; apply hm
      simp only [hf, gauss_zero_off L hint hev c a hlev m m.2 hmL, mul_zero]
  rw [← hg.tsum_eq hsupp, wSeries, ← tsum_mul_left]
  refine tsum_congr fun ℓ => ?_
  simp only [hf, g]
  rw [gauss_square L hint hev c a b d hdet ℓ, wTerm, thetaTerm]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have : cexp ((Real.pi : ℂ) * I * (τ + d / c) * ((‖((ℓ : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ)) *
      cexp (-((Real.pi : ℂ) * I * ((d : ℂ) / c) * ((‖((ℓ : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ))) =
      cexp ((Real.pi : ℂ) * I * ((‖((ℓ : L) : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) * τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination (P ((ℓ : L) : ℝⁿ) * gaussSumL L c a 0) * this

/-- `Θ_{L,P}(τ + m) = Θ_{L,P}(τ)` for `L` even. -/
theorem wSeries_add_int (L : Submodule ℤ ℝⁿ) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k) (P : ℝⁿ → ℂ)
    (τ : ℂ) (m : ℤ) : wSeries L P (τ + m) = wSeries L P τ := by
  unfold wSeries
  refine tsum_congr fun z => ?_
  obtain ⟨j, hj⟩ := hev z
  simp only [wTerm, thetaTerm]
  rw [show (Real.pi : ℂ) * I * ((‖(z : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) * (τ + m) =
      (Real.pi : ℂ) * I * ((‖(z : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) * τ + 2 * Real.pi * I * ((j * m : ℤ) : ℂ) by
    rw [hj]; push_cast; ring, Complex.exp_add, exp_two_pi_int, mul_one]

/-- **Harmonic theta series on `Γ₀(N)`**: `Θ_{L,P}(γτ) = (−1)^ν ((−1)^k |L*/L| / p)(cτ + d)^{k+ν} Θ_{L,P}(τ)`. -/
theorem theta_multiplierP (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    {ν : ℕ} {P : ℝⁿ → ℂ} (hP : P ∈ isoSpan n ν) (K : ℝ) (hK : ∀ v, ‖P v‖ ≤ K * (1 + ‖v‖ ^ 2))
    (k : ℕ) (hn : n = 2 * k) (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpc : ¬ p ∣ c) (m : ℤ) (hpa : (p : ℤ) = a + m * c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    wSeries L P ((a * τ + b) / (c * τ + d)) =
      (-1) ^ ν * chiC (ZMod p) ((-1) ^ k * (Nat.card (DiscriminantGroup L) : ZMod p)) *
        ((c : ℂ) * τ + d) ^ (k + ν) * wSeries L P τ := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hcR.ne'
  set b' : ℤ := b + m * d
  have hdet' : (p : ℤ) * d - b' * c = 1 := by rw [hpa]; simp only [b']; linear_combination hdet
  have hden : (c : ℂ) * τ + d ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rcases this with h | h
    · exact hcR.ne' (by exact_mod_cast h)
    · exact hτ.ne' h
  have hT : wSeries L P ((a * τ + b) / (c * τ + d)) = wSeries L P (((p : ℤ) * τ + b') / (c * τ + d)) := by
    rw [← wSeries_add_int L hev P ((a * τ + b) / (c * τ + d)) m]
    congr 1
    rw [hpa]; simp only [b']; push_cast
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    ring
  rw [hT, theta_levelP L hint hev hP K hK (p : ℤ) b' d c hdet' hlev τ hτ, cpow_half k hn]
  have hv := gauss_level_value L hint hev k hn c hlev p hp2 hpc b' d hdet' τ
  have hcτ : (c : ℂ) ^ ν * (-(τ + d / c)) ^ ν = (-1) ^ ν * ((c : ℂ) * τ + d) ^ ν := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp
  rw [pow_add]
  linear_combination ((c : ℂ) ^ ν * (-(τ + d / c)) ^ ν * wSeries L P τ) * hv +
    (chiC (ZMod p) ((-1) ^ k * (Nat.card (DiscriminantGroup L) : ZMod p)) * ((c : ℂ) * τ + d) ^ k *
      wSeries L P τ) * hcτ

end RH.LevelTheta
