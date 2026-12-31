import Vendor.Whole.Dec31.GLnSatoTate.MaxCompact

/-!
# The primes of a Galois representation of rank `N` sample Wilson's plaquette law of `SU(N)`

Tom, 2026-12-31: "GLN is right mine it", "its the same system just in a different light".

`RH.GLnGalois.wilson_of_wave` has this for `SU(2)`, from the waves of the billiard, and `principal_of_wave` only a principal `SU(2)` inside `SU(N)`. Here it is for `SU(N)` itself and every `N`, on constantterm/gln's Sato–Tate theorem (`Law`, `Statement.lean`).

* **`classes_of_law`**: let `ρ` be a representation of `Gal(F̄/F)` of rank `N` whose algebraic group is `SL(N)`. Then each prime `𝔭` of `F` has a matrix `U_𝔭` in `SU(N)`, conjugate to the unitary part of its Frobenius, and the `U_𝔭` are equidistributed for Haar measure.
* **`wilson_of_law`**: so at every coupling `β ≥ 0` the average of `f(U_𝔭)` over the primes, weighted by Wilson's `e^{−β(1 − Re tr U_𝔭/N)}`, tends to the mean of `f` in the one-plaquette law of the `SU(N)` lattice theory. The weight is the tree's own (`RH.HurwitzGauge.wilson N`), the one whose
  four-dimensional lattice has a gap, the same in every large volume, for `β < N²/40` (`RH.CurvatureGap.gap_ranges`).
* `energy_of_law`: the plaquette energy at `β` as a limit over the primes.

**What it settles.** `RH.LoefflerSU3.SatoTateSU3` was recorded as proved nowhere. Its content, equidistribution for a form whose group is `SU(3)`, is a case of their theorem, over all primes of the field. (`SatoTateSU3` takes one of the two primes above each split `p`; over both primes no choice enters.)
What is left for Loeffler's form is that its representation is geometric with group `SL(3)`.

**What it does not say.** It is about one plaquette. Nothing here is about the gap or about more than one link.

**Triviality check.** `Law` does not mention Wilson's weight or `SU(N)`: it speaks of any maximal compact subgroup of the algebraic group. That `SU(N)` is one is `isMaximalCompact_su`, proved here.
-/

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Filter Topology MeasureTheory Matrix StatementsV3 RH.TransferOperator RH.HurwitzGauge

namespace RH.GLnSatoTate

variable {F : Type} [Field F] [NumberField F] {N : ℕ}

/-! ## Averages over the primes -/

theorem finite_primesUpTo (X : ℕ) : (primesUpTo F X).Finite := by
  have h : {I : Ideal (𝓞 F) | Ideal.absNorm I ≤ X}.Finite := Ideal.finite_setOfPred_absNorm_le X
  exact h.preimage (f := fun 𝔭 : HeightOneSpectrum (𝓞 F) => 𝔭.asIdeal) fun 𝔭 _ 𝔮 _ e => HeightOneSpectrum.ext e

/-- The classes `U_𝔭` are equidistributed: the mean over the primes of every continuous class function is its integral. -/
def Equi (U : HeightOneSpectrum (𝓞 F) → SUN N) : Prop :=
  ∀ f : SUN N → ℂ, Continuous f → (∀ g h, f (g * h * g⁻¹) = f h) → HasNaturalMean (fun 𝔭 => f (U 𝔭)) (∫ g, f g ∂sunHaar N)

/-- The average of `f(U_𝔭)` over the primes of norm at most `X`, weighted by `w(U_𝔭)`. -/
def primeMean (U : HeightOneSpectrum (𝓞 F) → SUN N) (w f : SUN N → ℝ) (X : ℕ) : ℝ :=
  (∑ᶠ 𝔭 ∈ primesUpTo F X, f (U 𝔭) * w (U 𝔭)) / ∑ᶠ 𝔭 ∈ primesUpTo F X, w (U 𝔭)

theorem cast_sum (a : HeightOneSpectrum (𝓞 F) → ℝ) (X : ℕ) : ∑ᶠ 𝔭 ∈ primesUpTo F X, ((a 𝔭 : ℝ) : ℂ) = ((∑ᶠ 𝔭 ∈ primesUpTo F X, a 𝔭 : ℝ) : ℂ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_primesUpTo X), finsum_mem_eq_finite_toFinset_sum _ (finite_primesUpTo X)]
  push_cast; rfl

/-- **Weighted averages over the primes converge to the weighted law.** -/
theorem primeMean_tendsto {U : HeightOneSpectrum (𝓞 F) → SUN N} (hU : Equi U) {w f : SUN N → ℝ} (hw : Continuous w) (hwc : ∀ g h, w (g * h * g⁻¹) = w h) (hf : Continuous f)
    (hfc : ∀ g h, f (g * h * g⁻¹) = f h) (h0 : (∫ g, w g ∂sunHaar N) ≠ 0) : Tendsto (primeMean U w f) atTop (𝓝 ((∫ g, f g * w g ∂sunHaar N) / ∫ g, w g ∂sunHaar N)) := by
  have h1 := hU (fun g => ((f g * w g : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (hf.mul hw)) fun g h => by rw [hfc, hwc]
  have h2 := hU (fun g => ((w g : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hw) fun g h => by rw [hwc]
  have h3 := hU (fun _ => 1) continuous_const fun _ _ => rfl
  rw [integral_complex_ofReal] at h1 h2
  rw [integral_const, probReal_univ, one_smul] at h3
  have h4 : ∀ᶠ X in atTop, ((primesUpTo F X).ncard : ℂ) ≠ 0 := by
    filter_upwards [h3.eventually_ne (one_ne_zero)] with X hX h5
    exact hX (by rw [h5, div_zero])
  have h5 : Tendsto (fun X => ((primeMean U w f X : ℝ) : ℂ)) atTop (𝓝 (((∫ g, f g * w g ∂sunHaar N) / ∫ g, w g ∂sunHaar N : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div]
    refine (h1.div h2 (Complex.ofReal_ne_zero.2 h0)).congr' ?_
    filter_upwards [h4] with X hX
    show (∑ᶠ 𝔭 ∈ primesUpTo F X, ((f (U 𝔭) * w (U 𝔭) : ℝ) : ℂ)) / _ / ((∑ᶠ 𝔭 ∈ primesUpTo F X, ((w (U 𝔭) : ℝ) : ℂ)) / _) = _
    rw [div_div_div_cancel_right₀ hX, cast_sum, cast_sum, primeMean, Complex.ofReal_div]
  exact Complex.continuous_re.continuousAt.tendsto.comp h5

/-! ## From their theorem to `SU(N)` -/

/-- `SU(N)` and its image in `GL(N, ℂ)`. -/
def suEquiv (N : ℕ) : SUN N ≃ₜ* suGL N where
  toFun U := ⟨toGL N U, toGL_mem U⟩
  invFun g := ⟨g.1.val, mem_suGL.1 g.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' U V := Subtype.ext (map_mul (toGL N) U V)
  continuous_toFun := (continuous_toGL N).subtype_mk _
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

theorem equi_of {x : HeightOneSpectrum (𝓞 F) → suGL N} (hx : IsEquidistributed x) : Equi fun 𝔭 => (suEquiv N).symm (x 𝔭) := by
  let : MeasurableSpace (suGL N) := borel (suGL N)
  have : BorelSpace (suGL N) := ⟨rfl⟩
  obtain ⟨μ, hH, hP, hμ⟩ := hx
  have hc : Continuous (suEquiv N).symm := (suEquiv N).symm.continuous
  have h1 : (μ.map (suEquiv N).symm).IsHaarMeasure := (suEquiv N).symm.isHaarMeasure_map μ
  have h2 : IsProbabilityMeasure (μ.map (suEquiv N).symm) := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  have h3 : μ.map (suEquiv N).symm = sunHaar N := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  intro f hf hfc
  have h4 := hμ (fun k => f ((suEquiv N).symm k)) (hf.comp hc) fun g k => by rw [map_mul, map_mul, map_inv]; exact hfc _ _
  rwa [← integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable, h3] at h4

variable {Ω : Type} [Field Ω] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ →+* ℂ} {ρ : Gal(Ω/F) →* GL (Fin N) (PadicAlgCl ℓ)}

/-- **The Frobenius classes of a full representation of rank `N` are plaquettes of `SU(N)`, equidistributed for Haar measure**, on constantterm/gln's Sato–Tate theorem. -/
theorem classes_of_law (hL : Law ι ρ) (hG : algebraicGroup ι ρ = {g | g.val.det = 1}) : ∃ U : HeightOneSpectrum (𝓞 F) → SUN N, Equi U ∧
    ∀ 𝔭, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → IsUnramified ρ 𝔭 → ∀ φ, IsFrobenius 𝔭 φ → ∃ g : GL (Fin N) ℂ, IsUnitaryPart ((ρ φ).val.map ι) (g * toGL N (U 𝔭) * g⁻¹).val := by
  have hK : IsMaximalCompact (algebraicGroup ι ρ) (suGL N) := by rw [hG]; exact isMaximalCompact_su N
  obtain ⟨x, h1, h2⟩ := hL.equidistributed _ hK
  refine ⟨fun 𝔭 => (suEquiv N).symm (x 𝔭), equi_of h2, fun 𝔭 h3 h4 φ h5 => ?_⟩
  obtain ⟨g, _, hg⟩ := (h1 𝔭 h3 h4 φ h5 (x 𝔭)).2 (IsConj.refl _)
  have e : toGL N ((suEquiv N).symm (x 𝔭)) = (x 𝔭 : GL (Fin N) ℂ) := Units.ext rfl
  exact ⟨g, by rw [e]; exact hg⟩

/-! ## Wilson's weight -/

theorem wilson_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < ∫ g, (wilson N hβ).w g ∂sunHaar N :=
  (wilson N hβ).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun g => ((wilson N hβ).w_pos g).le) (x := 1) ((wilson N hβ).w_pos 1).ne'

/-- **The primes sample Wilson's one-plaquette law of `SU(N)` at every coupling.** -/
theorem wilson_of_law (hL : Law ι ρ) (hG : algebraicGroup ι ρ = {g | g.val.det = 1}) : ∃ U : HeightOneSpectrum (𝓞 F) → SUN N,
    (∀ 𝔭, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → IsUnramified ρ 𝔭 → ∀ φ, IsFrobenius 𝔭 φ → ∃ g : GL (Fin N) ℂ, IsUnitaryPart ((ρ φ).val.map ι) (g * toGL N (U 𝔭) * g⁻¹).val) ∧
    ∀ {β : ℝ} (hβ : 0 ≤ β) {f : SUN N → ℝ}, Continuous f → (∀ g h, f (g * h * g⁻¹) = f h) →
      Tendsto (primeMean U (wilson N hβ).w f) atTop (𝓝 ((∫ g, f g * (wilson N hβ).w g ∂sunHaar N) / ∫ g, (wilson N hβ).w g ∂sunHaar N)) := by
  obtain ⟨U, h1, h2⟩ := classes_of_law hL hG
  exact ⟨U, h2, fun {β} hβ {f} hf hfc => primeMean_tendsto h1 (wilson N hβ).cont (wilson N hβ).conj hf hfc (wilson_pos hβ).ne'⟩

/-- **The plaquette energy of the `SU(N)` theory as a limit over the primes**, at every coupling, for one set of classes. -/
theorem energy_of_law (hL : Law ι ρ) (hG : algebraicGroup ι ρ = {g | g.val.det = 1}) : ∃ U : HeightOneSpectrum (𝓞 F) → SUN N, ∀ {β : ℝ}, 0 ≤ β →
    Tendsto (fun X => (∑ᶠ 𝔭 ∈ primesUpTo F X, plaq N (U 𝔭) * Real.exp (-(β * plaq N (U 𝔭)))) / ∑ᶠ 𝔭 ∈ primesUpTo F X, Real.exp (-(β * plaq N (U 𝔭)))) atTop
      (𝓝 ((∫ g, plaq N g * Real.exp (-(β * plaq N g)) ∂sunHaar N) / ∫ g, Real.exp (-(β * plaq N g)) ∂sunHaar N)) := by
  obtain ⟨U, _, h⟩ := wilson_of_law hL hG
  exact ⟨U, fun {β} hβ => h hβ (continuous_plaq N) (plaq_conj N)⟩

end RH.GLnSatoTate

end

#print axioms RH.GLnSatoTate.classes_of_law
#print axioms RH.GLnSatoTate.wilson_of_law
#print axioms RH.GLnSatoTate.energy_of_law
