import Mathlib
import Vendor.Whole.Dec30.EnergyLP.Energy
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.CE.GlobalRigidity
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.Niemeier.DualSelf
import Vendor.Whole.Dec30.HermiteJoin.Genus

/-!
# Universal optimality of the Leech lattice among periodic configurations, from CKMRV's Lemma 6.2

Tom, 2026-12-30: "M1 + M2: Energy LP bound, then universal optimality from Lemma 6.2 as a named statement, with
twinZ and Epstein" (scope: `dag/plans/2026-12-30_fourier_interpolation_scope.md`).

**The one input.** `CKMRVLemma62` is Lemma 6.2 of Cohn–Kumar–Miller–Radchenko–Viazovska (Ann. of Math. 196 (2022),
arXiv 1902.05438) at `d = 24`, with its equality conditions from Prop. 6.1: for every `α > 0` there is a Schwartz `f`
on `ℝ²⁴`, with `𝓕f` real, such that `Re f(x) ≤ e^{−α‖x‖²}` for `x ≠ 0` and `Re 𝓕f ≥ 0`, with equality in either
(for `x ≠ 0`) exactly when `‖x‖² = 2k`, `k ≥ 2`. It is a published theorem, entered here as a named statement (its
proof is the scope's M3–M5: the kernel, the Fourier identity, the positivity). Everything below is proved from it.

**What follows from it.** With `gauss α r = e^{−α r²}`:
* **`leech_energy_le`**: among periodic configurations of density 1 in `ℝ²⁴`, Leech has the least Gaussian energy, for
  every `α > 0`; **`leech_energy_mixture_le`**: the same for every Gaussian mixture `∫ e^{−α r²} dμ(α)`;
  **`leech_energy_riesz_le`**: the same for every inverse power `r^{−2s}` (it is the mixture with density
  `α^{s−1}/Γ(s)`, **`riesz_eq_mixture`**, so no Bernstein theorem is needed);
* **`leech_energy_unique`**: a periodic configuration of density 1 with Leech's Gaussian energy for one `α` is Leech,
  up to isometry. The equality case of the bound forces every distance to be `√(2k)`, `k ≥ 2`, which is Math Inc's
  `HasLeechDistanceSpectrum`, and their `isometric_leechPacking_of_CE` (the Cohn–Elkies route) finishes;
* **`twinZ_leech_le`**: `Ẑ_Leech(β) ≤ Ẑ_L(β)` for **every** lattice `L` of covolume 1 in `ℝ²⁴` and every `β > 0`, and
  **`twinZ_eq_leech_iff`**: equality at one `β` exactly when `L` is Leech. Given `CKMRVLemma62`, this extends join 480
  (`RH.HermiteJoin` `Genus.lean`, which has the genus with no input) to every lattice of covolume 1;
* **`leech_epstein_le`**: the Epstein series `Σ_{v ≠ 0} ‖v‖^{−2s}` is least at Leech among lattices of covolume 1. It
  is stated for every `s > 0` as a sum in `[0, ∞]`; its content is `s > 12`, where both sides are finite (for `s ≤ 12`
  both are `∞`). Leech's shells are `r(m) = (65520/691)(σ₁₁(m) − τ(m))` (`RH.PlaneJoins.lattice_count` with `r(1) = 0`,
  i.e. the coefficients `RH.LeechLock.leech_coeff`), so Leech's side is `(65520/691)·2^{−s}·(ζ(s)ζ(s−11) − L(Δ, s))`
  for `s > 12` (classical; the shell sum is not rewritten here).

**What is not here.** Configurations that are not periodic (CKMRV's Thm. 1.4 is over all configurations; the LP bound
for them is Cohn–de Courcy-Ireland's Prop. 2.2). Uniqueness for mixtures and inverse powers (it is proved for Gaussians).
The analytically continued Epstein zeta function on `(0, 12)` (CKMRV Cor. 1.5). E8, which needs the dimension-8
lemma (its self-duality in `ℝ⁸` is now `RH.KissingSlope.e8_dual`). The converse half of the lattice equality case on the dual side.

**General form.** The lattice part is stated for any dimension: a lattice `Λ₀` on which a Schwartz `f` is LP-sharp for
a potential `p > 0` (`Re f = p` on `Λ₀ ∖ 0`, `Re 𝓕f = 0` on `Λ₀* ∖ 0`) has energy `Re 𝓕f(0)/covol − Re f(0)`
(`latEnergy_eq_of_sharp`); when `f` also satisfies `Re f ≤ p` off zero and `Re 𝓕f ≥ 0` (and `𝓕f` real, for periodic
configurations), `latEnergy_ge` and `energy_ge` show every lattice of the same covolume and every periodic configuration
of the same density has at least that energy.

**Used by name.** `RH.EnergyLP.energy_ge`, `pair_eq_of_energy_eq`, `energy_lattice`, `energy_congr` (`Energy.lean`);
`SPPort.SchwartzMap.PoissonSummation_Lattices`, `SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate`;
`SPPort.SpherePacking.Dim24.leech_evenNormSq`, `leech_rootless`, `leech_unimodular`, `integral_of_evenNormSq`,
`leech_covolume`, `LeechPacking`, `LeechPacking_numReps`, `LeechPacking_separation`, `LeechPacking_lattice`,
`HasLeechDistanceSpectrum`; `…RigidityClassify.dualLattice_eq_of_integral_unimodular`,
`…RigidityClassify.CE.isometric_leechPacking_of_CE`; `SPPort.PeriodicSpherePacking.density_eq'`;
`RH.HermiteJoin.twinZ`, `twinZ_eq`, `summable_gauss`, `twinZ_eq_of_isometric`, `twinZ_eq_leech_iff_isometric`.
-/

set_option autoImplicit false

noncomputable section

open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace
open MeasureTheory Bornology

namespace RH.EnergyLP

open SPPort

/-! ## 1. Lattices, in any dimension -/

section Lattice

variable {d : ℕ}

/-- **Energy per point of a lattice** under the pair potential `q`: `Σ_{v ∈ L, v ≠ 0} q(‖v‖)`. -/
def latEnergy (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (q : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' v : L, if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else q ‖(v : EuclideanSpace ℝ (Fin d))‖

variable (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Poisson summation at the origin, real parts: `Σ_{v ∈ L} Re f(v) = (1/covol) Σ_{m ∈ L*} Re 𝓕f(m)`. -/
theorem tsum_re_eq_dual (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑' v : L, (f v).re =
      (1 / ZLattice.covolume L volume) * ∑' m : SchwartzMap.dualLattice (d := d) L, (𝓕 f m).re := by
  have hP : ∑' v : L, f v = (1 / (ZLattice.covolume L volume : ℂ)) *
      ∑' m : SchwartzMap.dualLattice (d := d) L, (𝓕 f) m := by
    have h0 := SPPort.SchwartzMap.PoissonSummation_Lattices L f 0
    simp only [← SchwartzMap.fourier_coe] at h0
    simpa using h0
  have hs : Summable fun v : L => f v := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate L f 0
  have hsF : Summable fun m : SchwartzMap.dualLattice (d := d) L => (𝓕 f) m := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate
      (SchwartzMap.dualLattice (d := d) L) (𝓕 f) 0
  have h1 := congrArg Complex.re hP
  rw [Complex.re_tsum hs] at h1
  rw [h1]
  have hc : (1 / (ZLattice.covolume L volume : ℂ)) = ((1 / ZLattice.covolume L volume : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.re_tsum hsF]

/-- The lattice chain: `ofReal (Re 𝓕f(0)/covol − Re f(0))` sits below the lattice sum of `ofReal (Re f)` off zero. -/
theorem ofReal_le_latSum (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hF : ∀ x, 0 ≤ (𝓕 f x).re) :
    ENNReal.ofReal ((𝓕 f 0).re / ZLattice.covolume L volume - (f 0).re) ≤
      ∑' v : L, ENNReal.ofReal (if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else (f v).re) := by
  classical
  have hs : Summable fun v : L => (f v).re := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate_re L f 0
  have hsF : Summable fun m : SchwartzMap.dualLattice (d := d) L => (𝓕 f m).re := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate_re
      (SchwartzMap.dualLattice (d := d) L) (𝓕 f) 0
  have hsb : Summable fun v : L => if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else (f v).re :=
    Summable.of_norm_bounded (g := fun v : L => ‖(f v).re‖) hs.norm fun v => by split_ifs <;> simp
  have hsplit : ∑' v : L, (if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else (f v).re) =
      ∑' v : L, (f v).re - (f 0).re := by
    rw [hs.tsum_eq_add_tsum_ite (0 : L)]
    simp only [Submodule.coe_eq_zero, ZeroMemClass.coe_zero]
    ring
  have hcov : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have h0 : (𝓕 f 0).re ≤ ∑' m : SchwartzMap.dualLattice (d := d) L, (𝓕 f m).re :=
    hsF.le_tsum 0 fun m _ => hF m
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ofReal_tsum_le hsb)
  rw [hsplit, tsum_re_eq_dual L f, div_eq_mul_inv, mul_comm, one_div]
  have := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hcov.le)
  linarith

/-- **The LP bound for lattices**: `latEnergy L p ≥ Re 𝓕f(0)/covol − Re f(0)` whenever `Re f ≤ p` off zero and
`Re 𝓕f ≥ 0`. -/
theorem latEnergy_ge (p : ℝ → ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hfp : ∀ x, x ≠ 0 → (f x).re ≤ p ‖x‖) (hF : ∀ x, 0 ≤ (𝓕 f x).re) :
    ENNReal.ofReal ((𝓕 f 0).re / ZLattice.covolume L volume - (f 0).re) ≤
      latEnergy L (fun r => ENNReal.ofReal (p r)) := by
  refine (ofReal_le_latSum L f hF).trans (ENNReal.tsum_le_tsum fun v => ?_)
  by_cases hv : (v : EuclideanSpace ℝ (Fin d)) = 0
  · simp [hv]
  · rw [if_neg hv, if_neg hv]
    exact ENNReal.ofReal_le_ofReal (hfp _ hv)

/-- **A lattice on which `f` is sharp has energy exactly the bound.** -/
theorem latEnergy_eq_of_sharp (p : ℝ → ℝ) (hp : ∀ r, 0 < r → 0 < p r) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (heq : ∀ v ∈ L, v ≠ 0 → (f v).re = p ‖v‖)
    (hFz : ∀ m ∈ SchwartzMap.dualLattice (d := d) L, m ≠ 0 → (𝓕 f m).re = 0) :
    latEnergy L (fun r => ENNReal.ofReal (p r)) =
      ENNReal.ofReal ((𝓕 f 0).re / ZLattice.covolume L volume - (f 0).re) := by
  classical
  have hs : Summable fun v : L => (f v).re := by
    simpa using SPPort.SpherePacking.CohnElkies.LPBoundSummability.summable_lattice_translate_re L f 0
  have hsb : Summable fun v : L => if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else (f v).re :=
    Summable.of_norm_bounded (g := fun v : L => ‖(f v).re‖) hs.norm fun v => by split_ifs <;> simp
  have hterm : ∀ v : L, (if (v : EuclideanSpace ℝ (Fin d)) = 0 then (0 : ℝ≥0∞)
      else ENNReal.ofReal (p ‖(v : EuclideanSpace ℝ (Fin d))‖)) =
      ENNReal.ofReal (if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else (f v).re) := by
    intro v
    by_cases hv : (v : EuclideanSpace ℝ (Fin d)) = 0
    · simp [hv]
    · rw [if_neg hv, if_neg hv, heq v v.2 hv]
  have hnn : ∀ v : L, 0 ≤ (if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else (f v).re) := by
    intro v
    by_cases hv : (v : EuclideanSpace ℝ (Fin d)) = 0
    · simp [hv]
    · rw [if_neg hv, heq v v.2 hv]; exact (hp _ (norm_pos_iff.2 hv)).le
  unfold latEnergy
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsb]
  congr 1
  have hsplit : ∑' v : L, (if (v : EuclideanSpace ℝ (Fin d)) = 0 then 0 else (f v).re) =
      ∑' v : L, (f v).re - (f 0).re := by
    rw [hs.tsum_eq_add_tsum_ite (0 : L)]
    simp only [Submodule.coe_eq_zero, ZeroMemClass.coe_zero]
    ring
  rw [hsplit, tsum_re_eq_dual L f, tsum_eq_single 0 fun (m : SchwartzMap.dualLattice (d := d) L) hm =>
    hFz (m : EuclideanSpace ℝ (Fin d)) (SetLike.coe_mem m) (by simpa using hm)]
  simp only [ZeroMemClass.coe_zero]
  ring

/-- **The lattice equality case**: if the bound is attained for `p > 0`, then `Re f = p` on `L ∖ 0`. -/
theorem lat_pair_eq (p : ℝ → ℝ) (hp : ∀ r, 0 < r → 0 < p r) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hfp : ∀ x, x ≠ 0 → (f x).re ≤ p ‖x‖) (hF : ∀ x, 0 ≤ (𝓕 f x).re)
    (heq : latEnergy L (fun r => ENNReal.ofReal (p r)) =
      ENNReal.ofReal ((𝓕 f 0).re / ZLattice.covolume L volume - (f 0).re))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ L) (hv0 : v ≠ 0) : (f v).re = p ‖v‖ := by
  classical
  let A : L → ℝ≥0∞ := fun w => if (w : EuclideanSpace ℝ (Fin d)) = 0 then 0
    else ENNReal.ofReal (p ‖(w : EuclideanSpace ℝ (Fin d))‖)
  let F : L → ℝ≥0∞ := fun w => ENNReal.ofReal (if (w : EuclideanSpace ℝ (Fin d)) = 0 then 0 else (f w).re)
  have hle : ∀ w, F w ≤ A w := by
    intro w
    by_cases hw : (w : EuclideanSpace ℝ (Fin d)) = 0
    · simp only [F, A, if_pos hw, ENNReal.ofReal_zero]; exact le_rfl
    · simp only [F, A, if_neg hw]
      exact ENNReal.ofReal_le_ofReal (hfp _ hw)
  have hA : latEnergy L (fun r => ENNReal.ofReal (p r)) = ∑' w, A w := rfl
  have hlow := ofReal_le_latSum L f hF
  have hS : ∑' w, F w = ∑' w, A w :=
    le_antisymm (ENNReal.tsum_le_tsum hle) (by rw [← hA, heq]; exact hlow)
  have hfin : ∑' w, A w ≠ ∞ := by rw [← hA, heq]; exact ENNReal.ofReal_ne_top
  have key := eq_of_tsum_eq hle hfin hS ⟨v, hv⟩
  simp only [F, A, if_neg hv0] at key
  have hpv : 0 < p ‖v‖ := hp _ (norm_pos_iff.2 hv0)
  have hpos : 0 < (f v).re := by
    have h' : 0 < ENNReal.ofReal (f v).re := by rw [key]; exact ENNReal.ofReal_pos.2 hpv
    exact ENNReal.ofReal_pos.1 h'
  exact (ENNReal.ofReal_eq_ofReal_iff hpos.le hpv.le).1 key

end Lattice

/-! ## 2. Gaussians, mixtures, inverse powers -/

/-- The Gaussian pair potential `r ↦ e^{−α r²}`. -/
def gauss (α : ℝ) : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-α * r ^ 2))

theorem measurable_gauss (r : ℝ) : Measurable fun α => gauss α r := by
  unfold gauss
  fun_prop

/-- A **Gaussian mixture** `r ↦ ∫_{α > 0} e^{−α r²} dμ(α)`. By Bernstein's theorem the finite ones are exactly the
completely monotone functions `g(r²)` with `g(∞) = 0` (an atom of `μ` at `0` would add a constant); here the mixture is the
definition. -/
def mixture (μ : Measure ℝ) : ℝ → ℝ≥0∞ := fun r => ∫⁻ α in Set.Ioi 0, gauss α r ∂μ

/-- The inverse power (Riesz) potential `r ↦ r^{−2s}`. -/
def riesz (s : ℝ) : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (-(2 * s)))

/-- The mixing measure of the inverse power `r^{−2s}`: density `α^{s−1}/Γ(s)`. -/
def rieszMeasure (s : ℝ) : Measure ℝ := volume.withDensity fun α => ENNReal.ofReal (α ^ (s - 1) / Real.Gamma s)

/-- **An inverse power is a Gaussian mixture**: `r^{−2s} = (1/Γ(s)) ∫₀^∞ α^{s−1} e^{−α r²} dα` for `r, s > 0`. -/
theorem riesz_eq_mixture {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) : riesz s r = mixture (rieszMeasure s) r := by
  have hb : 0 < r ^ 2 := by positivity
  have hΓ : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  unfold mixture rieszMeasure riesz
  rw [restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_gauss r)]
  have hcongr : ∫⁻ α in Set.Ioi 0, ((fun α => ENNReal.ofReal (α ^ (s - 1) / Real.Gamma s)) * fun α => gauss α r) α =
      ∫⁻ α in Set.Ioi 0, ENNReal.ofReal (α ^ (s - 1) / Real.Gamma s * Real.exp (-(r ^ 2) * α ^ (1 : ℝ))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
    simp only [Pi.mul_apply, gauss, Real.rpow_one]
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (le_of_lt hα) _) hΓ.le)]
    congr 2
    ring_nf
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    have hI := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s - 1) (b := r ^ 2) one_pos (by linarith) hb
    have hfac : ∫ α in Set.Ioi (0 : ℝ), α ^ (s - 1) / Real.Gamma s * Real.exp (-(r ^ 2) * α ^ (1 : ℝ)) =
        (Real.Gamma s)⁻¹ * ∫ α in Set.Ioi (0 : ℝ), α ^ (s - 1) * Real.exp (-(r ^ 2) * α ^ (1 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun α _ => ?_
      ring
    rw [hfac, hI]
    simp only [sub_add_cancel, div_one, mul_one]
    have hr2 : (r ^ 2) ^ (-s) = r ^ (-(2 * s)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 1
      push_cast
      ring
    rw [hr2]
    field_simp
  · have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (b := r ^ 2) (by linarith) one_pos hb
    exact IntegrableOn.congr_fun (Integrable.const_mul hint (Real.Gamma s)⁻¹) (fun α _ => by ring)
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun α hα => ?_)
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt hα) _) hΓ.le) (Real.exp_pos _).le

section Mixture

variable {d : ℕ}

/-- The centers of a periodic configuration are countable (discrete in a separable space). -/
theorem countable_centers (P : SPPort.PeriodicSpherePacking d) : Countable P.centers :=
  (TopologicalSpace.separableSpace_iff_countable (α := P.centers)).1 inferInstance

/-- A discrete lattice is countable. -/
theorem countable_lattice (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] : Countable L :=
  (TopologicalSpace.separableSpace_iff_countable (α := L)).1 inferInstance

/-- The energy under a Gaussian mixture is the mixture of the Gaussian energies. -/
theorem energy_mixture (P : SPPort.PeriodicSpherePacking d) (μ : Measure ℝ) :
    energy P (mixture μ) = ∫⁻ α in Set.Ioi 0, energy P (gauss α) ∂μ := by
  have := countable_centers P
  have hpair : ∀ y : EuclideanSpace ℝ (Fin d),
      pairSum P (mixture μ) y = ∫⁻ α in Set.Ioi 0, pairSum P (gauss α) y ∂μ := by
    intro y
    unfold pairSum mixture
    rw [lintegral_tsum fun x => (by
      by_cases hx : (x : EuclideanSpace ℝ (Fin d)) = y
      · simp only [hx, if_true]; exact aemeasurable_const
      · simp only [hx, if_false]; exact (measurable_gauss _).aemeasurable)]
    refine tsum_congr fun x => ?_
    by_cases hx : (x : EuclideanSpace ℝ (Fin d)) = y
    · simp [hx]
    · simp [hx]
  have hmeas : ∀ y : EuclideanSpace ℝ (Fin d), Measurable fun α => pairSum P (gauss α) y := by
    intro y
    unfold pairSum
    refine Measurable.tsum fun x => ?_
    by_cases hx : (x : EuclideanSpace ℝ (Fin d)) = y
    · simp only [hx, if_true]; exact measurable_const
    · simp only [hx, if_false]; exact measurable_gauss _
  unfold energy
  simp_rw [hpair]
  rw [← lintegral_finsetSum _ fun c _ => hmeas _, ← lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => hmeas _)]

theorem latEnergy_mixture (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] (μ : Measure ℝ) :
    latEnergy L (mixture μ) = ∫⁻ α in Set.Ioi 0, latEnergy L (gauss α) ∂μ := by
  have := countable_lattice L
  unfold latEnergy mixture
  rw [lintegral_tsum fun v => (by
    by_cases hv : (v : EuclideanSpace ℝ (Fin d)) = 0
    · simp only [hv, if_true]; exact aemeasurable_const
    · simp only [hv, if_false]; exact (measurable_gauss _).aemeasurable)]
  refine tsum_congr fun v => ?_
  by_cases hv : (v : EuclideanSpace ℝ (Fin d)) = 0
  · simp [hv]
  · simp [hv]

theorem latEnergy_congr (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) {q q' : ℝ → ℝ≥0∞}
    (h : ∀ r, 0 < r → q r = q' r) : latEnergy L q = latEnergy L q' := by
  unfold latEnergy
  refine tsum_congr fun v => ?_
  split_ifs with hv
  · rfl
  · exact h _ (norm_pos_iff.2 hv)

end Mixture

/-! ## 3. Leech, from CKMRV's Lemma 6.2 -/

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

open SPPort.SpherePacking.Dim24

/-- **CKMRV Lemma 6.2 at `d = 24`** (with the equality conditions of Prop. 6.1), as a named statement: for every
`α > 0` there is a Schwartz function `f` on `ℝ²⁴` with `𝓕f` real, `Re f(x) ≤ e^{−α‖x‖²}` for `x ≠ 0`,
`Re 𝓕f ≥ 0`, and, for `x ≠ 0`, equality in each exactly when `‖x‖² = 2k` with `k ≥ 2`. (CKMRV's `f` is
`F(iα/π, ·)`, real and radial.) -/
def CKMRVLemma62 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ f : 𝓢(ℝ²⁴, ℂ),
    (∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x) ∧
    (∀ x, x ≠ 0 → (f x).re ≤ Real.exp (-α * ‖x‖ ^ 2)) ∧
    (∀ x, 0 ≤ (𝓕 f x).re) ∧
    (∀ x, x ≠ 0 → ((f x).re = Real.exp (-α * ‖x‖ ^ 2) ↔ ∃ k : ℕ, 2 ≤ k ∧ ‖x‖ ^ 2 = 2 * k)) ∧
    (∀ x, x ≠ 0 → ((𝓕 f x).re = 0 ↔ ∃ k : ℕ, 2 ≤ k ∧ ‖x‖ ^ 2 = 2 * k))

/-- The nonzero Leech vectors have `‖v‖² = 2k` with `k ≥ 2`. -/
theorem leech_norm_sq {v : ℝ²⁴} (hv : v ∈ LeechLattice) (hv0 : v ≠ 0) :
    ∃ k : ℕ, 2 ≤ k ∧ ‖v‖ ^ 2 = 2 * k := by
  obtain ⟨n, hn⟩ := leech_evenNormSq v hv
  refine ⟨n, ?_, hn⟩
  have h0 : n ≠ 0 := by
    rintro rfl
    simp only [CharP.cast_eq_zero, mul_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hn
    exact hv0 hn
  have h1 : n ≠ 1 := by
    rintro rfl
    exact leech_rootless v hv hv0 (by simpa using hn)
  omega

/-- Leech is its own dual. -/
theorem leech_dual : SchwartzMap.dualLattice (d := 24) LeechLattice = LeechLattice :=
  SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.dualLattice_eq_of_integral_unimodular LeechLattice
    (integral_of_evenNormSq _ leech_evenNormSq) leech_unimodular

/-- **Leech's Gaussian energy** is the bound `Re 𝓕f(0) − Re f(0)` of any `f` from Lemma 6.2. -/
theorem leech_latEnergy {α : ℝ} {f : 𝓢(ℝ²⁴, ℂ)}
    (hfeq : ∀ x, x ≠ 0 → ((f x).re = Real.exp (-α * ‖x‖ ^ 2) ↔ ∃ k : ℕ, 2 ≤ k ∧ ‖x‖ ^ 2 = 2 * k))
    (hFeq : ∀ x, x ≠ 0 → ((𝓕 f x).re = 0 ↔ ∃ k : ℕ, 2 ≤ k ∧ ‖x‖ ^ 2 = 2 * k)) :
    latEnergy LeechLattice (gauss α) = ENNReal.ofReal ((𝓕 f 0).re - (f 0).re) := by
  have h := latEnergy_eq_of_sharp LeechLattice (fun r => Real.exp (-α * r ^ 2)) (fun r _ => Real.exp_pos _) f
    (fun v hv hv0 => (hfeq v hv0).2 (leech_norm_sq hv hv0))
    (fun m hm hm0 => (hFeq m hm0).2 (leech_norm_sq (by rw [← leech_dual]; exact hm) hm0))
  rw [leech_covolume, div_one] at h
  exact h

/-- The Leech packing's energy is the lattice sum. -/
theorem energy_leechPacking (q : ℝ → ℝ≥0∞) : energy LeechPacking q = latEnergy LeechLattice q :=
  energy_lattice LeechPacking rfl q

/-- Density 1 (as many orbits as covolume) gives `ρ = 1`. -/
theorem rho_eq_one {d : ℕ} (P : SPPort.PeriodicSpherePacking d)
    (hρ : (P.numReps : ℝ) = ZLattice.covolume P.lattice volume) :
    (P.numReps : ℝ) / ZLattice.covolume P.lattice volume = 1 := by
  rw [hρ, div_self (ZLattice.covolume_pos P.lattice volume).ne']

/-- A configuration of density 1 has a center. -/
theorem nonempty_of_rho {d : ℕ} (P : SPPort.PeriodicSpherePacking d)
    (hρ : (P.numReps : ℝ) = ZLattice.covolume P.lattice volume) : Nonempty P.centers := by
  have hN : P.numReps ≠ 0 := by
    intro h0
    have := ZLattice.covolume_pos P.lattice volume
    rw [← hρ, h0, Nat.cast_zero] at this
    exact lt_irrefl _ this
  have : Nonempty (Quotient P.addAction.orbitRel) := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hN)
  exact nonempty_quotient_iff _ |>.1 this

variable (h : CKMRVLemma62)
include h

/-- **Leech has the least Gaussian energy** among periodic configurations of density 1 in `ℝ²⁴` (CKMRV Thm. 1.4 for
Gaussians, periodic case). -/
theorem leech_energy_le (P : SPPort.PeriodicSpherePacking 24)
    (hρ : (P.numReps : ℝ) = ZLattice.covolume P.lattice volume) {α : ℝ} (hα : 0 < α) :
    energy LeechPacking (gauss α) ≤ energy P (gauss α) := by
  have := nonempty_of_rho P hρ
  obtain ⟨f, hRF, hle, hF, hfeq, hFeq⟩ := h α hα
  rw [energy_leechPacking, leech_latEnergy hfeq hFeq]
  have := energy_ge P (by norm_num) (fun r => Real.exp (-α * r ^ 2)) f hRF hle hF
  rw [rho_eq_one P hρ, one_mul] at this
  exact this

/-- **Uniqueness**: a periodic configuration of density 1 with Leech's Gaussian energy for one `α > 0` is the Leech
lattice, up to an isometry of `ℝ²⁴`. -/
theorem leech_energy_unique (P : SPPort.PeriodicSpherePacking 24)
    (hρ : (P.numReps : ℝ) = ZLattice.covolume P.lattice volume) {α : ℝ} (hα : 0 < α)
    (heq : energy P (gauss α) = energy LeechPacking (gauss α)) :
    ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' P.centers = (LeechLattice : Set ℝ²⁴) := by
  have := nonempty_of_rho P hρ
  obtain ⟨f, hRF, hle, hF, hfeq, hFeq⟩ := h α hα
  rw [energy_leechPacking, leech_latEnergy hfeq hFeq, ← one_mul (𝓕 f 0).re, ← rho_eq_one P hρ] at heq
  have hpair := fun {u w : ℝ²⁴} (hu : u ∈ P.centers) (hw : w ∈ P.centers) (huw : u ≠ w) =>
    pair_eq_of_energy_eq P (by norm_num) (fun r => Real.exp (-α * r ^ 2)) (fun r _ => Real.exp_pos _) f hRF hle hF heq
      hu hw huw
  have hspec : ∀ u ∈ P.centers, ∀ w ∈ P.centers, u ≠ w → ∃ k : ℕ, 2 ≤ k ∧ ‖u - w‖ ^ 2 = 2 * k :=
    fun u hu w hw huw => (hfeq _ (sub_ne_zero.2 huw)).1 (hpair hu hw huw)
  -- the same configuration, with separation `2`
  let S : SPPort.PeriodicSpherePacking 24 :=
    { centers := P.centers
      separation := 2
      separation_pos := by norm_num
      centers_dist := by
        intro x y hxy
        obtain ⟨k, hk, hk'⟩ := hspec x x.2 y y.2 (fun h' => hxy (Subtype.ext h'))
        rw [Subtype.dist_eq, dist_eq_norm]
        have h4 : (2 : ℝ) ^ 2 ≤ ‖(x : ℝ²⁴) - y‖ ^ 2 := by
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
          rw [hk']; linarith
        exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 h4
      lattice := P.lattice
      lattice_action := P.lattice_action }
  have hSpec : HasLeechDistanceSpectrum S := fun x y hxy =>
    hspec x x.2 y y.2 (fun h' => hxy (Subtype.ext h'))
  have hd : (0 : ℕ) < 24 := by norm_num
  have hnum : S.numReps = P.numReps := rfl
  have hcovN : (Real.toNNReal (ZLattice.covolume P.lattice volume) : ℝ≥0∞) = (P.numReps : ℝ≥0∞) := by
    rw [← hρ]; simp
  have hN0 : (P.numReps : ℝ≥0∞) ≠ 0 := by exact_mod_cast numReps_ne_zero P
  have hLeech : LeechPacking.density = volume (Metric.ball (0 : ℝ²⁴) 1) := by
    simp [SPPort.PeriodicSpherePacking.density_eq' (S := LeechPacking) (d := 24) hd, LeechPacking_numReps,
      LeechPacking_separation, LeechPacking_lattice, leech_covolume]
  have hDens : S.density = LeechPacking.density := by
    rw [hLeech, SPPort.PeriodicSpherePacking.density_eq' (S := S) hd, hnum]
    show (ENat.toENNReal (P.numReps : ENat)) * volume (Metric.ball (0 : ℝ²⁴) (2 / 2)) /
      Real.toNNReal (ZLattice.covolume P.lattice volume) = _
    rw [hcovN, ENat.toENNReal_coe, show (2 : ℝ) / 2 = 1 by norm_num, mul_comm,
      ENNReal.mul_div_cancel_right hN0 (ENNReal.natCast_ne_top _)]
  obtain ⟨-, e, he⟩ :=
    SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.CE.isometric_leechPacking_of_CE S rfl hSpec hDens
  exact ⟨e, he⟩

/-- **Leech has the least energy for every Gaussian mixture** among periodic configurations of density 1. -/
theorem leech_energy_mixture_le (P : SPPort.PeriodicSpherePacking 24)
    (hρ : (P.numReps : ℝ) = ZLattice.covolume P.lattice volume) (μ : Measure ℝ) :
    energy LeechPacking (mixture μ) ≤ energy P (mixture μ) := by
  rw [energy_mixture, energy_mixture]
  exact setLIntegral_mono' measurableSet_Ioi fun α hα => leech_energy_le h P hρ hα

/-- **Leech has the least energy for every inverse power `r^{−2s}`** among periodic configurations of density 1. Stated
for every `s > 0` in `[0, ∞]`; it has content for `s > 12`, where Leech's energy is finite (for `s ≤ 12` every
configuration of density 1 has energy `∞`). -/
theorem leech_energy_riesz_le (P : SPPort.PeriodicSpherePacking 24)
    (hρ : (P.numReps : ℝ) = ZLattice.covolume P.lattice volume) {s : ℝ} (hs : 0 < s) :
    energy LeechPacking (riesz s) ≤ energy P (riesz s) := by
  rw [energy_congr LeechPacking fun r hr => riesz_eq_mixture hs hr,
    energy_congr P fun r hr => riesz_eq_mixture hs hr]
  exact leech_energy_mixture_le h P hρ _

/-- **Leech has the least Gaussian energy among all lattices of covolume 1.** -/
theorem leech_latEnergy_le (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.covolume L volume = 1) {α : ℝ} (hα : 0 < α) :
    latEnergy LeechLattice (gauss α) ≤ latEnergy L (gauss α) := by
  obtain ⟨f, hRF, hle, hF, hfeq, hFeq⟩ := h α hα
  rw [leech_latEnergy hfeq hFeq]
  have := latEnergy_ge L (fun r => Real.exp (-α * r ^ 2)) f hle hF
  rw [hL, div_one] at this
  exact this

/-- **The Epstein zeta function** `Σ_{v ∈ L, v ≠ 0} ‖v‖^{−2s}`, as a sum in `[0, ∞]`. -/
def epstein (L : Submodule ℤ ℝ²⁴) (s : ℝ) : ℝ≥0∞ := latEnergy L (riesz s)

/-- **Leech minimises the Epstein series** `Σ_{v ≠ 0} ‖v‖^{−2s}` among lattices of covolume 1 in `ℝ²⁴`. Stated for every
`s > 0` as sums in `[0, ∞]`; the content is `s > 12`, where both sides are finite (for `s ≤ 12` both are `∞`). The
analytically continued zeta function on `(0, 12)` (CKMRV Cor. 1.5) is not covered. -/
theorem leech_epstein_le (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.covolume L volume = 1) {s : ℝ} (hs : 0 < s) :
    epstein LeechLattice s ≤ epstein L s := by
  unfold epstein
  rw [latEnergy_congr LeechLattice fun r hr => riesz_eq_mixture hs hr,
    latEnergy_congr L fun r hr => riesz_eq_mixture hs hr, latEnergy_mixture, latEnergy_mixture]
  exact setLIntegral_mono' measurableSet_Ioi fun α hα => leech_latEnergy_le h L hL hα

omit h in
/-- The Gaussian energy of a lattice is its twin partition function minus one: `latEnergy L (gauss πβ) = Ẑ_L(β) − 1`. -/
theorem latEnergy_gauss_eq_twinZ {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    [IsZLattice ℝ L] {β : ℝ} (hβ : 0 < β) :
    latEnergy L (gauss (Real.pi * β)) = ENNReal.ofReal (RH.HermiteJoin.twinZ L β - 1) ∧
      0 ≤ RH.HermiteJoin.twinZ L β - 1 := by
  classical
  have hs := RH.HermiteJoin.summable_gauss L (a := Real.pi * β) (by positivity)
  have hsb : Summable fun v : L => if (v : EuclideanSpace ℝ (Fin n)) = 0 then 0
      else Real.exp (-(Real.pi * β) * ‖(v : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
    hs.of_nonneg_of_le (fun v => by split_ifs <;> positivity) (fun v => by split_ifs <;> simp [(Real.exp_pos _).le])
  have hsplit : RH.HermiteJoin.twinZ L β - 1 = ∑' v : L, if (v : EuclideanSpace ℝ (Fin n)) = 0 then 0
      else Real.exp (-(Real.pi * β) * ‖(v : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    rw [RH.HermiteJoin.twinZ_eq, hs.tsum_eq_add_tsum_ite (0 : L)]
    simp only [ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.exp_zero, Submodule.coe_eq_zero]
    ring
  have hnn : ∀ v : L, 0 ≤ (if (v : EuclideanSpace ℝ (Fin n)) = 0 then 0
      else Real.exp (-(Real.pi * β) * ‖(v : EuclideanSpace ℝ (Fin n))‖ ^ 2)) :=
    fun v => by split_ifs <;> positivity
  refine ⟨?_, by rw [hsplit]; exact tsum_nonneg hnn⟩
  rw [hsplit, ENNReal.ofReal_tsum_of_nonneg hnn hsb]
  unfold latEnergy gauss
  refine tsum_congr fun v => ?_
  split_ifs <;> simp

/-- **`Ẑ_Leech(β) ≤ Ẑ_L(β)` for every lattice of covolume 1 in `ℝ²⁴` and every `β > 0`.** -/
theorem twinZ_leech_le (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.covolume L volume = 1) {β : ℝ} (hβ : 0 < β) :
    RH.HermiteJoin.twinZ LeechLattice β ≤ RH.HermiteJoin.twinZ L β := by
  have h1 := leech_latEnergy_le h L hL (α := Real.pi * β) (by positivity)
  rw [(latEnergy_gauss_eq_twinZ LeechLattice hβ).1, (latEnergy_gauss_eq_twinZ L hβ).1,
    ENNReal.ofReal_le_ofReal_iff (latEnergy_gauss_eq_twinZ L hβ).2] at h1
  linarith

/-- **Equality at one temperature exactly when `L` is Leech**, for every lattice of covolume 1 in `ℝ²⁴`. -/
theorem twinZ_eq_leech_iff (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.covolume L volume = 1) {β : ℝ} (hβ : 0 < β) :
    RH.HermiteJoin.twinZ L β = RH.HermiteJoin.twinZ LeechLattice β ↔
      ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' (L : Set ℝ²⁴) = (LeechLattice : Set ℝ²⁴) := by
  constructor
  · intro heq
    obtain ⟨f, hRF, hle, hF, hfeq, hFeq⟩ := h (Real.pi * β) (by positivity)
    have hE : latEnergy L (gauss (Real.pi * β)) =
        ENNReal.ofReal ((𝓕 f 0).re / ZLattice.covolume L volume - (f 0).re) := by
      rw [(latEnergy_gauss_eq_twinZ L hβ).1, heq, ← (latEnergy_gauss_eq_twinZ LeechLattice hβ).1,
        leech_latEnergy hfeq hFeq, hL, div_one]
    have hpair := fun {v : ℝ²⁴} (hv : v ∈ L) (hv0 : v ≠ 0) =>
      lat_pair_eq L (fun r => Real.exp (-(Real.pi * β) * r ^ 2)) (fun r _ => Real.exp_pos _) f hle hF hE hv hv0
    have hEven : EvenNormSq L := by
      intro v hv
      by_cases hv0 : v = 0
      · exact ⟨0, by simp [hv0]⟩
      · obtain ⟨k, -, hk⟩ := (hfeq v hv0).1 (hpair hv hv0)
        exact ⟨k, hk⟩
    exact (RH.HermiteJoin.twinZ_eq_leech_iff_isometric hEven hL hβ).1 heq
  · rintro ⟨e, he⟩
    exact RH.HermiteJoin.twinZ_eq_of_isometric L _ e he β

/-- **Strictly below every other lattice of covolume 1**, at every temperature. -/
theorem twinZ_leech_lt (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.covolume L volume = 1) (hne : ¬ ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' (L : Set ℝ²⁴) = (LeechLattice : Set ℝ²⁴))
    {β : ℝ} (hβ : 0 < β) :
    RH.HermiteJoin.twinZ LeechLattice β < RH.HermiteJoin.twinZ L β :=
  lt_of_le_of_ne (twinZ_leech_le h L hL hβ) fun h' => hne ((twinZ_eq_leech_iff h L hL hβ).1 h'.symm)

end RH.EnergyLP
