import Vendor.Whole.Dec30.WaveSystem.TrackD1.Unfold
import Vendor.Whole.Dec21.BilliardBound.Hecke

/-!
# Layer 2c, Track D1: the constant and the Eisenstein series against a pseudo-Eisenstein series

Step 2 of "2c: the Eisenstein transform" (`dag/plans/2026-12-30_wave_system.md`):
* **`inner_one_pseis`**: `⟪1, Ψ_P⟫ = ½ ĥ(1)`;
* **`integral_tile_Es_pseis`**: `∫_tile conj E(z, s) Ψ_P(z) = ½ (ĥ(1 − s̄) + conj φ(s) ĥ(s̄))` for every `s ∉ {0, ½, 1}` with
  `Λ(2s) ≠ 0` (in particular `Re s > 1`, and `Re s = ½`, `s ≠ ½`);
* **`inner_Es_pseis`**: on the critical line, `∫_tile conj E(z, ½ + it) Ψ_P(z) = ½ eisT P t` for `t ≠ 0`. This is the
  reason `eisT` is the Eisenstein transform.

**Tree hits used by name.**
* `RH.WaveSystem.TrackC2.wave_Es` (`TrackC2/EisWave.lean`): for `s ∉ {0, ½, 1}` with `Λ(2s) ≠ 0`, `E(·, s)` is continuous on
  `ℍ`, symmetric, with constant term `ctE s y = y^s + φ(s) y^{1−s}` (from Track A's `integral_eisStar_div_eq`).
* `RH.WaveSystem.TrackC2.integral_half`, `sym_Es`, `Es`, `Es_coe`, `eisStar_S`, `eisStar_T`, `eisStar_J`
  (`TrackC2/Symmetry.lean`); `ioo_half` (`TrackC2/CuspTerms.lean`).
* `RH.BilliardBound.invariant_of_ST` (`Vendor/Whole/Dec21/BilliardBound/Hecke.lean`): invariance under `S`, `T` gives
  invariance under `SL₂(ℤ)`; `W_cases` (`ReflectionGroup.lean`); `continuousOn_pt` (`Table.lean`); `inner_eq` (`Operator.lean`).
* `RH.WaveSystem.lambda_line_ne`, `completedZeta_ne_zero_of_one_le_re` (`EisensteinLine.lean`);
  `RH.Paths.Scattering.phi_conj_vendored` (`Vendor/Nov01/Scattering.lean`): `φ(s̄) = conj φ(s)`.
* `integral_tile_pseis_coord`, `cpt`, `coe_cpt`, `lintegral_halfStrip_coord'` (`TrackD1/Unfold.lean`); `enorm_window`
  (`TrackD1/Pseis.lean`).
* Mathlib: `integral_image_eq_integral_abs_deriv_smul`, `integrableOn_image_iff_integrableOn_abs_deriv_smul` (`y = e^u`).

**Here.** `integral_Ioi_comp_exp`, `integrableOn_Ioi_comp_exp` (the substitution `y = e^u` on all of `ℝ`);
**`integral_h_cpow`**: `∫_{y>0} y⁻² h(y) y^w dy = ĥ(1 − w)`; `lintegral_strip_ne_top_of_tile`,
`lintegral_strip_cont_ne_top` (the hypothesis of the unfolding for `F ∈ L¹(tile)` and for `F` continuous on `ℍ`); `oneH`;
`eisStar_W`, `even_Es` (`E(·, s)` is `W`-invariant); `integral_half_Es`.

**What is not here.** `⟪Ψ_g, Ψ_h⟫` (`InnerLine.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (W tile H halfStrip measurableSet_halfStrip halfStripR measurableSet_halfStripR measurableSet_tile
  upper inner_eq)
open RH.GravityLaw.LimitsAreAreaProof (incEis lintegral_tile_incEis)
open RH.WaveSystem (Profile hhat eisT)
open RH.WaveSystem.TrackC2 (Es ctE)
open RH.Paths.Scattering (eisStar phi)
open scoped ENNReal Topology ComplexConjugate MatrixGroups Real

/-! ## 1. The substitution `y = e^u` -/

theorem integral_Ioi_comp_exp (g : ℝ → ℂ) :
    ∫ y in Ioi (0 : ℝ), g y = ∫ u : ℝ, Real.exp u • g (Real.exp u) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  simp only [abs_of_pos (Real.exp_pos _)]

theorem integrableOn_Ioi_comp_exp (g : ℝ → ℂ) :
    IntegrableOn g (Ioi (0 : ℝ)) ↔ Integrable fun u : ℝ => Real.exp u • g (Real.exp u) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp] at h
  rw [h, IntegrableOn, Measure.restrict_univ]
  simp only [abs_of_pos (Real.exp_pos _)]

/-- `e^u · e^{−2u} · e^{wu} = e^{−(1 − w)u}`, the integrand of `ĥ(1 − w)`. -/
theorem integrand_exp (P : Profile) (w : ℂ) (u : ℝ) :
    Real.exp u • (((Real.exp u ^ 2)⁻¹ : ℝ) • (P.h (Real.exp u) * ((Real.exp u : ℝ) : ℂ) ^ w)) =
      P.k u * cexp (-((1 - w) * u)) := by
  have hc : ((Real.exp u : ℝ) : ℂ) ^ w = cexp (u * w) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'), ← Complex.ofReal_log (Real.exp_pos u).le,
      Real.log_exp]
  have hk : P.h (Real.exp u) = P.k u := by rw [Profile.h, Real.log_exp]
  rw [hc, hk, smul_smul]
  have hr : Real.exp u * (Real.exp u ^ 2)⁻¹ = Real.exp (-u) := by
    rw [Real.exp_neg, sq]; field_simp
  rw [hr, Complex.real_smul, Complex.ofReal_exp, ← mul_assoc, mul_comm (cexp _) (P.k u), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The Mellin transform of a profile against `y^w`**: `∫_{y>0} y⁻² h(y) y^w dy = ĥ(1 − w)`. -/
theorem integral_h_cpow (P : Profile) (w : ℂ) :
    ∫ y in Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) • (P.h y * (y : ℂ) ^ w) = hhat P (1 - w) := by
  rw [integral_Ioi_comp_exp, hhat]
  exact integral_congr_ae (ae_of_all _ fun u => integrand_exp P w u)

theorem continuous_hhat_integrand (P : Profile) (s : ℂ) : Continuous fun u : ℝ => P.k u * cexp (-(s * u)) :=
  P.smooth.continuous.mul (by fun_prop)

theorem integrable_hhat_integrand (P : Profile) (s : ℂ) : Integrable fun u : ℝ => P.k u * cexp (-(s * u)) :=
  (continuous_hhat_integrand P s).integrable_of_hasCompactSupport (P.compact.mul_right)

theorem integrableOn_h_cpow (P : Profile) (w : ℂ) :
    IntegrableOn (fun y : ℝ => ((y ^ 2)⁻¹ : ℝ) • (P.h y * (y : ℂ) ^ w)) (Ioi 0) := by
  rw [integrableOn_Ioi_comp_exp]
  simp only [integrand_exp]
  exact integrable_hhat_integrand P (1 - w)

/-! ## 2. The hypothesis of the unfolding -/

/-- For `F ∈ L¹(tile)`, `W`-invariant, `∫⁻_{strip} |F| |h(Im)| < ∞`. -/
theorem lintegral_strip_ne_top_of_tile {F : ℍ → ℂ} (hFm : Measurable F) (hF : ∀ (g : W) (z : ℍ), F (g • z) = F z)
    (hL1 : ∫⁻ z in tile, ‖F z‖ₑ ≠ ⊤) (P : Profile) : ∫⁻ w in halfStrip, ‖F w‖ₑ * ‖P.h w.im‖ₑ ≠ ⊤ := by
  obtain ⟨R, M, -, -, hlow, hhigh, hM, -⟩ := enorm_window P
  obtain ⟨C, hC, hle⟩ := incEis_le_tile (Real.exp_pos (-R)) hlow hhigh hM ENNReal.ofReal_ne_top
  rw [← lintegral_tile_enorm_pseis hFm hF P]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hL1 hC) ?_
  calc ∫⁻ z in tile, ‖F z‖ₑ * incEis (fun y => ‖P.h y‖ₑ) z
      ≤ ∫⁻ z in tile, ‖F z‖ₑ * C := setLIntegral_mono' measurableSet_tile fun z hz => by gcongr; exact hle z hz
    _ = (∫⁻ z in tile, ‖F z‖ₑ) * C := lintegral_mul_const' _ _ hC

/-- For `G` continuous on `ℍ`, `∫⁻_{strip} |G| |h(Im)| < ∞`: the profile confines the integral to a compact set. -/
theorem lintegral_strip_cont_ne_top {G : ℂ → ℂ} (hG : ContinuousOn G upper) (P : Profile) :
    ∫⁻ w in halfStrip, ‖G w‖ₑ * ‖P.h w.im‖ₑ ≠ ⊤ := by
  obtain ⟨R, M, -, hM0, hlow, hhigh, hM, -⟩ := enorm_window P
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 2) ×ˢ Icc (Real.exp (-R)) (Real.exp R) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKu : K ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => lt_of_lt_of_le (Real.exp_pos _) hp.2.1
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((RH.BilliardBound.continuousOn_pt hG).mono hKu)
  have hGc : Continuous fun z : ℍ => G z := by
    rw [← continuousOn_univ]
    exact hG.comp UpperHalfPlane.continuous_coe.continuousOn fun z _ => z.im_pos
  have hmeas : Measurable fun w : ℍ => ‖G w‖ₑ * ‖P.h w.im‖ₑ :=
    hGc.measurable.enorm.mul ((measurable_h P).comp UpperHalfPlane.continuous_im.measurable).enorm
  rw [lintegral_halfStrip_coord' _ hmeas]
  set c : ℝ≥0∞ := ENNReal.ofReal ((Real.exp (-R) ^ 2)⁻¹) * (ENNReal.ofReal C * ENNReal.ofReal M) with hc
  have hle : ∀ p ∈ halfStripR, ENNReal.ofReal (p.2 ^ 2)⁻¹ * (‖G (cpt p.1 p.2)‖ₑ * ‖P.h (cpt p.1 p.2).im‖ₑ) ≤
      K.indicator (fun _ => c) p := by
    intro p hp
    have hp2 : 0 < p.2 := hp.2.2
    rw [cpt_im hp2, coe_cpt hp2]
    by_cases hpK : p ∈ K
    · rw [indicator_of_mem hpK]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul' ?_ (hM _))
      · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hpK.2.1 2)
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC p hpK)
    · have hy : p.2 < Real.exp (-R) ∨ Real.exp R < p.2 := by
        by_contra hcon
        push Not at hcon
        exact hpK ⟨⟨hp.1.le, hp.2.1.le⟩, hcon.1, hcon.2⟩
      rcases hy with hy | hy
      · rw [hlow _ hp2 hy]; simp
      · rw [hhigh _ hy]; simp
  refine ne_top_of_le_ne_top ?_ ((setLIntegral_mono' measurableSet_halfStripR hle).trans
    (setLIntegral_le_lintegral _ _))
  rw [lintegral_indicator_const (hKc.isClosed.measurableSet)]
  exact ENNReal.mul_ne_top (by finiteness) hKc.measure_lt_top.ne

/-! ## 3. The constant -/

/-- The constant `1` in `L²(tile)`. -/
def oneH : H := (memLp_const (1 : ℂ)).toLp _

theorem oneH_ae : (oneH : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] fun _ => (1 : ℂ) :=
  (memLp_const (1 : ℂ)).coeFn_toLp

/-- **`⟪1, Ψ_P⟫ = ½ ĥ(1)`**: the mean of a pseudo-Eisenstein series. -/
theorem inner_one_pseis (P : Profile) : inner ℂ oneH (pseisH P) = (1 / 2) * hhat P 1 := by
  rw [inner_eq _ _ oneH_ae (pseisH_ae P)]
  have hint := lintegral_strip_ne_top_of_tile (F := fun _ => (1 : ℂ)) measurable_const (fun _ _ => rfl)
    (by simp [RH.WaveSystem.TrackC2.volume_tile_ne_top]) P
  have h := integral_tile_pseis_coord (F := fun _ => (1 : ℂ)) measurable_const (fun _ _ => rfl) P hint
  simp only [map_one, one_mul] at h
  rw [show (∫ z in tile, pseis P z * conj (1 : ℂ)) = ∫ z in tile, pseis P z by simp, h]
  have e : ∀ y : ℝ, ((y ^ 2)⁻¹ : ℝ) • ((∫ x in Ioo (0 : ℝ) (1 / 2), (1 : ℂ)) * P.h y) =
      (1 / 2 : ℂ) * (((y ^ 2)⁻¹ : ℝ) • (P.h y * (y : ℂ) ^ (0 : ℂ))) := by
    intro y
    rw [setIntegral_const, Real.volume_real_Ioo, Complex.cpow_zero]
    simp only [sub_zero, Complex.real_smul]
    rw [max_eq_left (by norm_num)]
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_h_cpow, sub_zero]

/-! ## 4. The Eisenstein series -/

/-- **`E*(·, s)` is invariant under the reflection group `W`.** -/
theorem eisStar_W (s : ℂ) (g : W) (z : ℍ) : eisStar (g • z) s = eisStar z s := by
  have hSL : ∀ (γ : SL(2, ℤ)) (z : ℍ), eisStar (γ • z) s = eisStar z s :=
    RH.BilliardBound.invariant_of_ST (G := fun z => eisStar z s) (fun z => RH.WaveSystem.TrackC2.eisStar_S z s)
      (fun z => RH.WaveSystem.TrackC2.eisStar_T z s)
  obtain ⟨γ, h⟩ := RH.BilliardBound.W_cases g
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h, hSL]
  · rw [h, RH.WaveSystem.TrackC2.eisStar_J, hSL]

theorem even_Es (s : ℂ) : RH.WaveSystem.TrackC2.EvenF fun z : ℍ => Es s z := by
  intro g z
  simp only [RH.WaveSystem.TrackC2.Es_coe, RH.WaveSystem.eisCont, eisStar_W]

/-- Half the constant term: `∫₀^{½} conj E(x + iy, s) dx = ½ conj(y^s + φ(s) y^{1−s})`. -/
theorem integral_half_Es {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1)
    (hΛ : completedRiemannZeta (2 * s) ≠ 0) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioo (0 : ℝ) (1 / 2), conj (Es s (cpt x y)) = (1 / 2) * conj (ctE s y) := by
  have hw := RH.WaveSystem.TrackC2.wave_Es h0 h12 h1 hΛ
  have e : ∀ x : ℝ, Es s (cpt x y) = Es s ((x : ℂ) + (y : ℂ) * I) := fun x => by rw [coe_cpt hy]
  simp_rw [e]
  rw [integral_conj, RH.WaveSystem.TrackC2.ioo_half,
    RH.WaveSystem.TrackC2.integral_half (RH.WaveSystem.TrackC2.sym_Es s) hw.cont hy, hw.ct y hy, map_mul]
  congr 1
  simp only [one_div, map_inv₀]
  congr 1
  exact Complex.conj_ofNat 2

/-- `conj(y^s) = y^{s̄}` for `y > 0`. -/
theorem conj_ofReal_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) : conj ((y : ℂ) ^ s) = (y : ℂ) ^ conj s := by
  have harg : (y : ℂ).arg ≠ π := by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

/-- **The Eisenstein series against a pseudo-Eisenstein series**: for `s ∉ {0, ½, 1}` with `Λ(2s) ≠ 0`,
`∫_tile conj E(z, s) Ψ_P(z) = ½ (ĥ(1 − s̄) + conj φ(s) ĥ(s̄))`. -/
theorem integral_tile_Es_pseis {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1)
    (hΛ : completedRiemannZeta (2 * s) ≠ 0) (P : Profile) :
    ∫ z in tile, conj (Es s z) * pseis P z = (1 / 2) * (hhat P (1 - conj s) + conj (phi s) * hhat P (conj s)) := by
  have hw := RH.WaveSystem.TrackC2.wave_Es h0 h12 h1 hΛ
  have hGc : Continuous fun z : ℍ => Es s z := by
    rw [← continuousOn_univ]
    exact hw.cont.comp UpperHalfPlane.continuous_coe.continuousOn fun z _ => z.im_pos
  rw [integral_tile_pseis_coord hGc.measurable (even_Es s) P (lintegral_strip_cont_ne_top hw.cont P)]
  have e : ∀ y ∈ Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) • ((∫ x in Ioo (0 : ℝ) (1 / 2), conj (Es s (cpt x y))) * P.h y) =
      (1 / 2 : ℂ) * (((y ^ 2)⁻¹ : ℝ) • (P.h y * (y : ℂ) ^ conj s) +
        conj (phi s) * (((y ^ 2)⁻¹ : ℝ) • (P.h y * (y : ℂ) ^ (1 - conj s)))) := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [integral_half_Es h0 h12 h1 hΛ hy0, ctE, map_add, map_mul, conj_ofReal_cpow hy0, conj_ofReal_cpow hy0,
      map_sub, map_one]
    simp only [Complex.real_smul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_add (integrableOn_h_cpow P _) ((integrableOn_h_cpow P _).const_mul _), integral_const_mul,
    integral_h_cpow, integral_h_cpow, sub_sub_cancel]

/-- **The Eisenstein transform**: on the critical line, `∫_tile conj E(z, ½ + it) Ψ_P(z) = ½ eisT P t` for `t ≠ 0`. -/
theorem inner_Es_pseis (P : Profile) {t : ℝ} (ht : t ≠ 0) :
    ∫ z in tile, conj (Es (1 / 2 + t * I) z) * pseis P z = (1 / 2) * eisT P t := by
  have him : (1 / 2 + (t : ℂ) * I).im = t := by simp
  have h0 : (1 / 2 + (t : ℂ) * I) ≠ 0 := fun h => ht (by rw [← him, h, Complex.zero_im])
  have h12 : (1 / 2 + (t : ℂ) * I) ≠ 1 / 2 := fun h => ht (by
    rw [← him, h]; norm_num)
  have h1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := fun h => ht (by rw [← him, h, Complex.one_im])
  rw [integral_tile_Es_pseis h0 h12 h1 (RH.WaveSystem.lambda_line_ne t) P, eisT,
    ← RH.Paths.Scattering.phi_conj_vendored]
  have e1 : (1 : ℂ) - conj (1 / 2 + (t : ℂ) * I) = 1 / 2 + t * I := by
    apply Complex.ext <;> norm_num
  have e2 : conj (1 / 2 + (t : ℂ) * I) = 1 / 2 - t * I := by
    apply Complex.ext <;> simp
  rw [e1, e2]

/-- The case `Re s > 1`, used for `⟪Ψ_g, Ψ_h⟫`. -/
theorem integral_tile_Es_pseis_of_one_lt {s : ℂ} (hs : 1 < s.re) (P : Profile) :
    ∫ z in tile, conj (Es s z) * pseis P z = (1 / 2) * (hhat P (1 - conj s) + conj (phi s) * hhat P (conj s)) := by
  have h0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  have h12 : s ≠ 1 / 2 := fun h => by rw [h] at hs; norm_num at hs
  have h1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; linarith
  have hΛ : completedRiemannZeta (2 * s) ≠ 0 := RH.WaveSystem.completedZeta_ne_zero_of_one_le_re (by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith)
  exact integral_tile_Es_pseis h0 h12 h1 hΛ P

end RH.WaveSystem.TrackD1
