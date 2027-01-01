import Vendor.Whole.Jan01.GasCharge.Density
import Vendor.Whole.Dec28.DensityFabric.PhotonRank

/-!
# The photon's `+1` is the primon gas's counterterm

Tom, 2027-01-01: "now do the photon's +1".

The product of a curve's densities vanishes at the centre to order `rank + 1`, and the `+1` is the photon condensing
(`RH.DensityFabric.rank_plus_one_photon`): the simple pole of `ζ(2s − 1)` at `s = 1`, the neutral condensate `∏_p (1 − 1/p)` emptying
at the photon's point (`PhotonCondensate.lean`), with the photon's `L`-function `ζ(s) ζ(s − 1)` carrying the same pole
(`photonL_order`). The primon gas has one counterterm, the density of its species `E_N(s) = ∫₁ᴺ t^{−s}(1 − 1/t)/log t dt`
(`RH.GasCharge.neutral_gas`). Here the two are one.

* **`photon_is_counterterm`**: `∏_{p ≤ x}(1 − 1/p) · e^{E_{x+1}(1)} → 1`: the condensate at the photon's point is the counterterm.
  **`mertens_is_counterterm`**: the same for the tree's Mertens product `RH.DensityFabric.mertensProduct`.
* **`counterterm_order`**, **`counterterm_is_photon_pole`**: the counterterm summed to infinity is `s/(s − 1)` (`counterterm_closed`), with a
  simple pole at `s = 1`, the photon's pole and the neutral channel's (`photonL_order`, `zetaShift_order`);
  **`counterterm_over_zeta`**: `(s/(s − 1))/ζ(s) → 1` as `s → 1`.
* **`centre_is_photon_over_bsd`**: for every elliptic curve over `ℚ`, with no hypothesis, the product of its densities at the centre is
  the counterterm over Birch and Swinnerton-Dyer's product: `∏ρ_p(½) · ∏ N_p/p · e^{E_{x+1}(1)} → 1`.
* **`rank_and_photon`**: under the deep form at the centre, `∏ N_p/p ~ C (log x)^r`, `∏ρ_p(½) · (log x)^r · e^{E_{x+1}(1)} → 1/C`: the
  `(log x)^{−r}` is the rank, from the curve's product; the last `(log x)^{−1}` is the counterterm, `e^{−E(1)} ~ e^{−γ}/log x`
  (`counterterm_at_one`).

**What it teaches.** The photon's `+1` is the Hagedorn counterterm of the primon gas read at `s = 1`: the density of the species,
`log log x + γ` at the last temperature. The neutral gas's one divergence and the photon's condensation are one divergence, and it is
the extra zero of the product of the densities at the centre. What is left is the curve's own product, whose power of `log x` is the
rank.

**Triviality.** Each statement is a product of limits: `neutral_at_one`, `densityCentreProduct_eq`, `DeepRHCentre`. New is that the
photon's `+1` and the gas's counterterm are the same function.

**Not here.** The centre's asymptotic itself, Conrad's condition for the curve (`RH.CurveSatoTate.deepRHCentre_iff_conrad`).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Set Function

namespace RH.GasCharge

/-! ## 1. The condensate at the photon's point -/

/-- **The condensate at the photon's point is the counterterm**: `∏_{p ≤ x}(1 − 1/p) · e^{E_{x+1}(1)} → 1`. -/
theorem photon_is_counterterm :
    Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-(1 : ℂ)))) *
      Complex.exp (RH.DeepRH.EN (x + 1) 1)) atTop (𝓝 1) := by
  have h := (neutral_at_one.comp (tendsto_add_atTop_nat 1)).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply]
  rw [mul_inv, Finset.prod_inv_distrib, inv_inv, Complex.exp_neg, inv_inv]

/-- The tree's Mertens product is the condensate at the photon's point. -/
theorem mertensProduct_eq (x : ℕ) :
    ((RH.DensityFabric.mertensProduct x : ℝ) : ℂ) = ∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-(1 : ℂ))) := by
  have hs : RH.DensityFabric.primesUpTo x = Nat.primesBelow (x + 1) := by
    ext p
    simp [RH.DensityFabric.primesUpTo, Nat.mem_primesBelow, Nat.lt_succ_iff]
  rw [RH.DensityFabric.mertensProduct, hs, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Complex.cpow_neg_one]
  push_cast
  rw [one_div]

/-- **Mertens' product is the counterterm**: `mertensProduct x · e^{E_{x+1}(1)} → 1`. -/
theorem mertens_is_counterterm :
    Tendsto (fun x : ℕ => ((RH.DensityFabric.mertensProduct x : ℝ) : ℂ) * Complex.exp (RH.DeepRH.EN (x + 1) 1)) atTop
      (𝓝 1) :=
  photon_is_counterterm.congr fun x => by rw [mertensProduct_eq]

/-! ## 2. The counterterm's pole is the photon's -/

/-- **The counterterm summed to infinity, `s/(s − 1)`, has a simple pole at `s = 1`.** -/
theorem counterterm_order : MeromorphicAt (fun s : ℂ => s / (s - 1)) 1 ∧
    meromorphicOrderAt (fun s : ℂ => s / (s - 1)) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have hrep : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z / (z - 1) = (z - 1) ^ (-1 : ℤ) • z := eventually_nhdsWithin_of_forall fun z hz => by
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hz
    rw [smul_eq_mul, zpow_neg, zpow_one]
    field_simp
  have hm1 : MeromorphicAt (fun z : ℂ => (z - 1) ^ (-1 : ℤ) • z) 1 :=
    (((MeromorphicAt.id (1 : ℂ)).sub (MeromorphicAt.const (1 : ℂ) (1 : ℂ))).zpow (-1)).smul (MeromorphicAt.id (1 : ℂ))
  have hm : MeromorphicAt (fun s : ℂ => s / (s - 1)) 1 := hm1.congr (hrep.mono fun z hz => hz.symm)
  refine ⟨hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨fun z => z, analyticAt_id, one_ne_zero, hrep⟩⟩

/-- **The counterterm's pole is the photon's pole**, and the neutral channel's. -/
theorem counterterm_is_photon_pole :
    meromorphicOrderAt (fun s : ℂ => s / (s - 1)) 1 = meromorphicOrderAt RH.DensityFabric.photonL 1 ∧
      meromorphicOrderAt (fun s : ℂ => s / (s - 1)) 1 = meromorphicOrderAt RH.DensityFabric.zetaShift 1 := by
  rw [counterterm_order.2, RH.DensityFabric.photonL_order.2, RH.DensityFabric.zetaShift_order.2]
  exact ⟨rfl, rfl⟩

/-- **The counterterm and `ζ` have the same pole, with the same residue**: `(s/(s − 1))/ζ(s) → 1` as `s → 1`. -/
theorem counterterm_over_zeta : Tendsto (fun s : ℂ => s / (s - 1) / riemannZeta s) (𝓝[≠] 1) (𝓝 1) := by
  have hb : Tendsto bare (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    have := (bare_differentiable.continuous.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
    rwa [bare_one] at this
  have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] (1 : ℂ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := hid.div hb one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  simp only [Pi.div_apply]
  rw [bare_of_ne hs, div_div, mul_comm (s - 1)]

/-! ## 3. At the centre of every curve -/

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The centre's coefficient has size at most `2` at every `n`, not only at the primes. -/
theorem abs_cE_le_all (n : ℕ) : |RH.DeepCentre.cE E n| ≤ 2 := by
  unfold RH.DeepCentre.cE
  by_cases hl : Real.log n = 0
  · rw [hl, div_zero, abs_zero]; norm_num
  · have hl0 : 0 < Real.log n := lt_of_le_of_ne (Real.log_natCast_nonneg n) (Ne.symm hl)
    rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    calc |(RH.CurveExplicit.curveC E n).re| ≤ ‖RH.CurveExplicit.curveC E n‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * ArithmeticFunction.vonMangoldt n := norm_curveC_le_vm E n
      _ ≤ 2 * Real.log n := by gcongr; exact ArithmeticFunction.vonMangoldt_le_log

theorem centreProduct_pos (x : ℕ) : 0 < RH.DensityFabric.centreProduct (RH.DeepCentre.cE E) x :=
  Finset.prod_pos fun p hp => RH.DeepCentre.Centre.eulerInvCentre_pos (abs_cE_le_all E p) (Finset.mem_filter.1 hp).2.two_le

/-- **At the centre the product of the densities is the counterterm over Birch and Swinnerton-Dyer's product**: for every elliptic
curve over `ℚ`, `∏ρ_p(½) · ∏ N_p/p · e^{E_{x+1}(1)} → 1`, with no hypothesis. -/
theorem centre_is_photon_over_bsd :
    Tendsto (fun x : ℕ => ((RH.DensityFabric.densityCentreProduct (RH.DeepCentre.cE E) x *
      RH.DensityFabric.centreProduct (RH.DeepCentre.cE E) x : ℝ) : ℂ) * Complex.exp (RH.DeepRH.EN (x + 1) 1)) atTop (𝓝 1) := by
  refine mertens_is_counterterm.congr fun x => ?_
  rw [RH.DensityFabric.densityCentreProduct_eq (abs_cE_le_all E) x, div_mul_cancel₀ _ (centreProduct_pos E x).ne']

/-- **The rank and the photon**: under the deep form at the centre, `∏ N_p/p ~ C (log x)^r`, the product of the densities at the
centre satisfies `∏ρ_p(½) · (log x)^r · e^{E_{x+1}(1)} → 1/C`: the rank's `(log x)^{−r}` from the curve's product, and the last
`(log x)^{−1}` from the counterterm. -/
theorem rank_and_photon {r : ℕ} {C : ℝ} (hD : RH.DensityFabric.DeepRHCentre (RH.DeepCentre.cE E) r C) :
    Tendsto (fun x : ℕ => ((RH.DensityFabric.densityCentreProduct (RH.DeepCentre.cE E) x * Real.log x ^ r : ℝ) : ℂ) *
      Complex.exp (RH.DeepRH.EN (x + 1) 1)) atTop (𝓝 ((C : ℂ)⁻¹)) := by
  obtain ⟨hC, hT⟩ := hD
  have h1 : Tendsto (fun x : ℕ => ((Real.log x ^ r / RH.DensityFabric.centreProduct (RH.DeepCentre.cE E) x : ℝ) : ℂ)) atTop
      (𝓝 ((C : ℂ)⁻¹)) := by
    have h' := (Complex.continuous_ofReal.tendsto _).comp (hT.inv₀ hC.ne')
    rw [Complex.ofReal_inv] at h'
    refine h'.congr fun x => ?_
    simp only [Function.comp_apply, inv_div]
  have h2 := (centre_is_photon_over_bsd E).mul h1
  rw [one_mul] at h2
  refine h2.congr fun x => ?_
  have hc' : ((RH.DensityFabric.centreProduct (RH.DeepCentre.cE E) x : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (centreProduct_pos E x).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div]
  field_simp

end RH.GasCharge
