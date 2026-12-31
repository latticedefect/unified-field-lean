import Vendor.Whole.Dec31.DistinctWaves.Group
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.MultOneFull

/-!
# Different waves are independent plaquettes

Tom, 2026-12-31: "Start the waves".

`RH.GLnGalois.waves_independent`, `waves_wilson` and `waves_area_law` ask that the waves be pairwise `Apart`: that `|a_p|` differ at infinitely many primes. Here that is proved, for any two waves that are not multiples of each other.

* `generic_wave`: the image of a wave's representation meets the matrices of trace `0` in measure `0`, by the tree's Sato–Tate law. So no finite set of translates of them covers it.
* **`apart_of_ne`**: two waves whose eigenvalues differ at one prime are `Apart`. If `|a_p| = |b_p|` at almost every prime, then `t₁² = t₂²` on the whole group (`sq_lift`, `chi_congr`); so `t₁ = χ t₂` with `χ` of order two (`exists_sign`); `χ` is ramified nowhere, because the waves are not; so it is trivial (`oneDim_rat`), and `a_p = b_p` at every prime.
* **`apart_of_not_proportional`**: with the tree's multiplicity one (`RH.GravityLaw.WaveRamanujan.multiplicityOne`).
* **`distinct_waves_independent`**, `distinct_waves_wilson`, **`distinct_waves_area_law`**: the theorems on several waves with that hypothesis only.
* **`area_law_from_the_billiard`**: the tree's orthogonal sequence of waves is such a family. So there is one sequence of waves of the billiard whose first `n + 1` give, over the primes, the area law round `n + 1` plaquettes, for every `n`, every coupling and every spin.

Hypotheses: `LanglandsLine` (constantterm/gln: `LanglandsTate` and `LineClause`, on one group), `Functoriality`, `EigenformRepresentation`, `RepresentationRamanujan`, all accepted.

It is the theory in two dimensions. In four a prime gives each wave a conjugacy class and not a matrix; nothing here is about the gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DistinctWaves

open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Group (Normalised IsFrobenius)
open RH.GLnGalois.GeneralLinearForms.MainStatements₂.Sato2 (HasMean Apart)
open RH.SU3Form RH.BilliardBound RH.PrimeLayer
open RH.HeckeAngleLaw (haar)
open StatementsV3 (SUN sunHaar)
open YMCentre.Compactified (halfReTr)
open YMCentre.Toy2D (plaqWeight Zβ)

/-- **`LanglandsTate` with the central line**, on one group. -/
def LanglandsLine : Prop := ∃ L : Langlands, CharacterClauses L ∧ LineClause L ∧ ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar), ReciprocityClauses L K ε ∧ SpectralClauses L K ε

theorem LanglandsLine.reciprocity (h : LanglandsLine) : Reciprocity := h.imp fun _ hL K _ _ ε => (hL.2.2 K ε).1

variable {L : Langlands} {ε : ℚ →+* Qbar} {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. The matrices of trace zero -/

theorem sin_pow_tendsto : Tendsto (fun k : ℕ => ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ ^ 2) ^ (2 * k) * haar θ) atTop (𝓝 0) := by
  suffices h : Tendsto (fun k : ℕ => ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ ^ 2) ^ (2 * k) * haar θ) atTop (𝓝 (∫ θ in (0 : ℝ)..Real.pi, (0 : ℝ))) by simpa using h
  have hle : ∀ θ : ℝ, 0 ≤ 1 - Real.cos θ ^ 2 ∧ 1 - Real.cos θ ^ 2 ≤ 1 := fun θ => ⟨by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)], by nlinarith [sq_nonneg (Real.cos θ)]⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun θ => |haar θ|) (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_) ?_ ?_
  · exact (((continuous_const.sub (Real.continuous_cos.pow 2)).pow _).mul continuous_haar).aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hle θ).1 _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hle θ).1 (hle θ).2)
  · exact (continuous_haar.abs).intervalIntegrable _ _
  · have hne : ∀ᵐ θ : ℝ, θ ≠ Real.pi / 2 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with θ hθ hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    have hc : Real.cos θ ≠ 0 := fun h => hθ (Real.injOn_cos ⟨hmem.1.le, hmem.2⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ (by rw [h, Real.cos_pi_div_two]))
    have h1 : 1 - Real.cos θ ^ 2 < 1 := by have := sq_pos_of_ne_zero hc; linarith
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (hle θ).1 h1).comp (tendsto_id.const_mul_atTop' (r := 2) (by norm_num))
    simpa using h2.mul_const (haar θ)

/-- **No finite set of translates of the matrices of trace `0` covers the image of a wave's representation.** -/
theorem generic_wave (hS : SpectralClauses L ℚ ε) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) {σ : CuspidalRep ℚ} (hσ : σ.roots = wavePhases lam) {ρ : UnitaryRep (L.sub ε) 2} (hP : L.IsParameter ε {σ} ρ)
    (hN : Normalised σ) : Generic fun z => (ρ z).val.trace := by
  classical
  obtain ⟨hcomp, hlaw⟩ := hS.law σ 2 ρ hP hN
  let : MeasurableSpace (img ρ) := borel _
  have : BorelSpace (img ρ) := ⟨rfl⟩
  let μ : Measure (img ρ) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (G := img ρ) (K₀ := ⊤)⟩
  have ht : Continuous fun g : img ρ => g.val.val.trace := (continuous_subtype_val.comp continuous_subtype_val).matrix_trace
  let f : ℕ → img ρ → ℝ := fun k g => (1 - ‖g.val.val.trace‖ ^ 2 / 4) ^ (2 * k)
  have hf : ∀ k, Continuous (f k) := fun k => (continuous_const.sub ((ht.norm.pow 2).div_const 4)).pow _
  have hmean : ∀ k, (∫ g, f k g ∂μ) = ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ ^ 2) ^ (2 * k) * haar θ := fun k => by
    have h1 := hlaw μ (fun m => (((1 - ‖m.sum‖ ^ 2 / 4) ^ (2 * k) : ℝ) : ℂ)) (by
      have e : (fun α : Fin 2 → ℂ => (((1 - ‖(Finset.univ.val.map α).sum‖ ^ 2 / 4) ^ (2 * k) : ℝ) : ℂ)) = fun α => (((1 - ‖∑ i, α i‖ ^ 2 / 4) ^ (2 * k) : ℝ) : ℂ) := rfl
      rw [e]; fun_prop)
    have e1 : ∀ g : img ρ, (((1 - ‖(unitaryMatrixEigenvalues g.val).sum‖ ^ 2 / 4) ^ (2 * k) : ℝ) : ℂ) = (f k g : ℂ) := fun g => by
      show _ = (((1 - ‖g.val.val.trace‖ ^ 2 / 4) ^ (2 * k) : ℝ) : ℂ)
      rw [Matrix.trace_eq_sum_roots_charpoly]; rfl
    simp only [e1] at h1
    rw [integral_complex_ofReal] at h1
    have e2 : ∀ v, ((1 - ‖(σ.roots v).sum‖ ^ 2 / 4) ^ (2 * k) : ℝ) = (1 - waveCos lam v ^ 2) ^ (2 * k) := fun v => by
      rw [hσ, wave_norm, sq_abs]; congr 1; ring
    have h2 : HasMean (fun v => (((1 - waveCos lam v ^ 2) ^ (2 * k) : ℝ) : ℂ)) ((∫ g, f k g ∂μ : ℝ) : ℂ) := by
      simp only [e2] at h1; exact h1
    have hb : ∀ v, |(1 - waveCos lam v ^ 2) ^ (2 * k)| ≤ 1 := fun v => by
      have h3 := abs_le.1 (abs_waveCos_le lam v)
      have h4 : 0 ≤ 1 - waveCos lam v ^ 2 := by nlinarith [h3.1, h3.2]
      rw [abs_of_nonneg (pow_nonneg h4 _)]
      exact pow_le_one₀ h4 (by nlinarith [sq_nonneg (waveCos lam v)])
    have h5 := dirichlet_of_mean hb h2
    have h6 := satoTate_of_gln hR hT h (fun θ => (1 - Real.cos θ ^ 2) ^ (2 * k)) (by fun_prop)
    refine tendsto_nhds_unique h5 (h6.congr fun σ' => ?_)
    rw [angleMean, ← weight_tsum (fun p => (1 - Real.cos (satakeAngle lam p) ^ 2) ^ (2 * k)) σ']
    have h7 := weight_tsum (fun _ => 1) σ'
    simp only [one_mul] at h7
    rw [← h7]; rfl
  let Z : Set (img ρ) := {g | g.val.val.trace = 0}
  have hZm : MeasurableSet Z := (isClosed_singleton.preimage ht).measurableSet
  have hZ : μ Z = 0 := by
    have h1 : ∀ k, μ.real Z ≤ ∫ g, f k g ∂μ := fun k => by
      rw [← integral_indicator_one hZm]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hZm) ((hf k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun g => ?_
      by_cases hg : g ∈ Z
      · rw [Set.indicator_of_mem hg]
        have hg' : g.val.val.trace = 0 := hg
        show (1 : ℝ) ≤ (1 - ‖g.val.val.trace‖ ^ 2 / 4) ^ (2 * k)
        rw [hg']; simp
      · rw [Set.indicator_of_notMem hg]
        show 0 ≤ (1 - ‖g.val.val.trace‖ ^ 2 / 4) ^ (2 * k)
        rw [pow_mul]; positivity
    have h2 : μ.real Z ≤ 0 := ge_of_tendsto' (sin_pow_tendsto.congr fun k => (hmean k).symm) h1
    exact (measureReal_eq_zero_iff).1 (le_antisymm h2 measureReal_nonneg)
  intro S
  by_contra hcon
  push Not at hcon
  let i : L.sub ε → img ρ := fun z => ⟨ρ z, z, rfl⟩
  have hcov : (Set.univ : Set (img ρ)) ⊆ ⋃ g ∈ S, (fun x => i g * x) ⁻¹' Z := fun x _ => by
    obtain ⟨u, hu⟩ := x.2
    obtain ⟨g, hg, h0⟩ := hcon u
    refine Set.mem_biUnion hg ?_
    show ((ρ g) * x.val).val.trace = 0
    rw [← hu]
    rw [map_mul] at h0; exact h0
  have h3 : μ (⋃ g ∈ S, (fun x => i g * x) ⁻¹' Z) = 0 := (measure_biUnion_null_iff S.countable_toSet).2 fun g _ => by rw [measure_preimage_mul, hZ]
  have h4 := measure_mono_null hcov h3
  rw [measure_univ] at h4
  exact one_ne_zero h4

/-! ## 2. Two waves -/

/-- The representation of a wave. -/
theorem wave_rep (hF : Functoriality) (hl : LineClause L) (hL : ReciprocityClauses L ℚ ε) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) :
    ∃ (σ : CuspidalRep ℚ) (ρ : UnitaryRep (L.sub ε) 2), σ.n = 2 ∧ σ.roots = wavePhases lam ∧ (∀ v, σ.conductor v = 0) ∧ L.IsParameter ε {σ} ρ ∧ (∀ z, (ρ z).val.det = 1) ∧ Normalised σ := by
  obtain ⟨σ, h1, h2, h3⟩ := wave_cuspidal hR hT h
  have hex := hL.bijection.parameter {σ}
  rw [show Isobaric.rank ({σ} : Isobaric ℚ) = 2 by simp [Isobaric.rank, h1]] at hex
  obtain ⟨ρ, hP⟩ := hex
  have hs : Simple fun z => (ρ z).val := (hL.bijection.cuspidal {σ} 2 ρ hP).1 (Multiset.card_singleton _)
  have hdet := det_one hF hL h1 hP fun v _ => by rw [h2, wavePhases_prod]
  exact ⟨σ, ρ, h1, h2, h3, hP, hdet, normalised_of_det hl h1 hP hs hdet⟩

theorem wave_powerSum (lam : ℕ → ℂ) (v : Pl ℚ) (j : ℕ) : powerSum j (wavePhases lam v) = 2 * Complex.cos (j * satakeAngle lam (placePrime v)) := by
  rw [Complex.two_cos, powerSum, wavePhases]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, ← Complex.exp_nat_mul]
  congr 2 <;> ring

/-- `|cos θ| = |cos θ'|` gives `cos² jθ = cos² jθ'`. -/
theorem cos_mul_sq {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) Real.pi) (hb : b ∈ Set.Icc (0 : ℝ) Real.pi) (h : |Real.cos a| = |Real.cos b|) (j : ℕ) : Complex.cos (j * a) ^ 2 = Complex.cos (j * b) ^ 2 := by
  have h1 : a = b ∨ a = Real.pi - b := by
    rcases abs_eq_abs.1 h with h | h
    · exact .inl (Real.injOn_cos ha hb h)
    · exact .inr (Real.injOn_cos ha ⟨by linarith [hb.2], by linarith [hb.1]⟩ (by rw [h, Real.cos_pi_sub]))
  rcases h1 with rfl | rfl
  · rfl
  · have e : Real.cos (j * (Real.pi - b)) = (-1) ^ j * Real.cos (j * b) := by
      rw [mul_sub, Real.cos_nat_mul_pi_sub]
    have e' : Complex.cos (j * ((Real.pi - b : ℝ) : ℂ)) = (-1) ^ j * Complex.cos (j * (b : ℂ)) := by exact_mod_cast congrArg (Complex.ofReal) e
    rw [e', mul_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul]

variable {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ}

/-- **Two waves with the same `|a_p|` at almost every prime have the same `a_p` at every prime.** -/
theorem eq_of_not_apart (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂) (hA : ¬Apart (wavePhases lam₁) (wavePhases lam₂)) {p : ℕ} (hp : p.Prime) :
    lam₁ p = lam₂ p := by
  obtain ⟨L, hC, hl, hL⟩ := hG
  let ε : ℚ →+* Qbar := algebraMap ℚ Qbar
  have hRec : ∀ ε : ℚ →+* Qbar, ReciprocityClauses L ℚ ε := fun ε => (hL ℚ ε).1
  obtain ⟨σ₁, ρ₁, n1, r1, c1, P1, d1, N1⟩ := wave_rep hF hl (hRec ε) hR hT h₁
  obtain ⟨σ₂, ρ₂, n2, r2, c2, P2, d2, N2⟩ := wave_rep hF hl (hRec ε) hR hT h₂
  -- the squares of the traces agree
  obtain ⟨Q₁, q1, w1⟩ := sq_lift hF (hRec ε) n1 P1
  obtain ⟨Q₂, q2, w2⟩ := sq_lift hF (hRec ε) n2 P2
  have hA' : ∀ᶠ v in cofinite, ‖(wavePhases lam₁ v).sum‖ = ‖(wavePhases lam₂ v).sum‖ := by
    have := not_frequently.1 hA
    simpa only [not_not] using this
  have hQ : Q₁.roots =ᶠ[cofinite] Q₂.roots := by
    filter_upwards [hA'] with v hv
    refine eq_of_powerSum fun j => ?_
    rw [w1 v (c1 v) ⟨link (satakeAngle lam₁ (placePrime v)), by rw [link_eigenvalues, r1]; rfl⟩ j, w2 v (c2 v) ⟨link (satakeAngle lam₂ (placePrime v)), by rw [link_eigenvalues, r2]; rfl⟩ j, r1, r2, wave_powerSum, wave_powerSum, mul_pow, mul_pow]
    rw [wave_norm, wave_norm, abs_mul, abs_mul] at hv
    rw [cos_mul_sq (satakeAngle_mem _ _) (satakeAngle_mem _ _) (mul_left_cancel₀ (by norm_num) hv) j]
  have hsq : ∀ z : L.sub ε, (ρ₁ z).val.trace ^ 2 = (ρ₂ z).val.trace ^ 2 := fun z => by rw [← q1, ← q2, chi_congr (hRec ε) hQ z.2]
  -- the sign
  obtain ⟨χ, hχc, hχ2, hχ, hχ1⟩ := exists_sign (continuous_trace ρ₁) (continuous_trace ρ₂) (traceId d1) (traceId d2) hsq (generic_wave (hL ℚ ε).2 hR hT h₁ r1 P1 N1)
  let η : UnitaryRep (L.sub ε) 1 :=
    { toFun := fun z => ⟨!![χ z], by
        have hn : ‖χ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hχ2 z) two_ne_zero
        rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.star_apply, Matrix.one_apply_eq]
        show χ z * star (χ z) = 1
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num⟩
      map_one' := Subtype.ext (Matrix.ext fun i j => by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        show χ 1 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        rw [map_one, Matrix.one_apply_eq])
      map_mul' := fun z w => Subtype.ext (Matrix.ext fun i j => by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        show χ (z * w) = (!![χ z] * !![χ w] : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        rw [map_mul]; simp [Matrix.mul_apply])
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        exact hχc }
  have htr : ∀ z, tr1 η z = χ z := fun z => by
    show (!![χ z] : Matrix (Fin 1) (Fin 1) ℂ).trace = _
    simp [Matrix.trace]
  have hur : ∀ v, UnramifiedAt η v := fun v p _ x g z hp hd hx => one_ext (by
    rw [trace_one_one]
    refine (htr z).trans (hχ1 z fun w => ?_)
    have e1 : ρ₁ z = 1 := unramified hRec P1 (c1 v) p x g z hp hd hx
    have e2 : ρ₂ z = 1 := unramified hRec P2 (c2 v) p x g z hp hd hx
    constructor
    · rw [map_mul, e1, one_mul]
    · rw [map_mul, e2, one_mul])
  have hone : ∀ z, χ z = 1 := fun z => by
    have h1 := oneDim_rat hC hRec η (m := 2) two_pos (fun z => by rw [htr]; exact hχ2 z) hur z
    rw [← htr z]
    show (η z).val.trace = 1
    rw [h1, trace_one_one]
  -- the primes
  obtain ⟨v, hv⟩ := placePrime_surjective ⟨p, hp⟩
  obtain ⟨z, hz⟩ := hC.frobenius ℚ ε v
  have h3 := hχ z
  rw [hone, one_mul, trace_frobenius hRec P1 (c1 v) hz, trace_frobenius hRec P2 (c2 v) hz, r1, r2, wave_sum, wave_sum, waveCos, waveCos, hv] at h3
  have h4 : coneCoeff lam₁ ⟨p, hp⟩ = coneCoeff lam₂ ⟨p, hp⟩ := (coneCoeff_eq_two_cos (ramanujanPetersson_of_representation hR hT ψ₁ s₁ lam₁ h₁) _).trans
    ((Complex.ofReal_injective h3).trans (coneCoeff_eq_two_cos (ramanujanPetersson_of_representation hR hT ψ₂ s₂ lam₂ h₂) _).symm)
  change (lam₁ p).re / √((p : ℕ) : ℝ) = (lam₂ p).re / √((p : ℕ) : ℝ) at h4
  have hq : √((p : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
  exact Complex.ext ((div_left_inj' hq).1 h4) (by rw [h₁.lam_real hp, h₂.lam_real hp])

/-- **Two waves whose eigenvalues differ at one prime have different `|a_p|` at infinitely many.** -/
theorem apart_of_ne (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂) (hne : ∃ p : ℕ, p.Prime ∧ lam₁ p ≠ lam₂ p) :
    Apart (wavePhases lam₁) (wavePhases lam₂) := by
  by_contra hA
  obtain ⟨p, hp, h⟩ := hne
  exact h (eq_of_not_apart hG hF hR hT h₁ h₂ hA hp)

/-- **Two waves that are not multiples of each other are apart.** -/
theorem apart_of_not_proportional (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂) (hnp : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z) :
    Apart (wavePhases lam₁) (wavePhases lam₂) :=
  apart_of_ne hG hF hR hT h₁ h₂ (RH.GravityLaw.WaveRamanujan.exists_lam_ne_full h₁ h₂ hnp)

/-! ## 3. Several waves -/

/-- Waves no two of which are multiples of each other. -/
def Distinct {J : Type} (ψ : J → ℂ → ℂ) : Prop := Pairwise fun i j => ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ j z = c * ψ i z

variable {J : Type} [Fintype J] {Ψ : J → ℂ → ℂ} {S : J → ℂ} {Λ : J → ℕ → ℂ}

/-- **Different waves are independent plaquettes.** -/
theorem distinct_waves_independent (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : ∀ i, HeckeWave (Ψ i) (S i) (Λ i)) (hd : Distinct Ψ) {F : (J → ℝ) → ℝ} (hc : Continuous F) :
    HasMean (fun v => (F (fun i => waveCos (Λ i) v) : ℂ)) ((∫ U : J → SUN 2, F (fun i => halfReTr (U i)) ∂Measure.pi fun _ => sunHaar 2 : ℝ) : ℂ) :=
  waves_independent hG.reciprocity hR hT h (fun i j hij => apart_of_not_proportional hG hF hR hT (h i) (h j) (hd hij)) hc

/-- **Different waves sample the `SU(2)` lattice theory in two dimensions**, one plaquette each, at every coupling. -/
theorem distinct_waves_wilson (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : ∀ i, HeckeWave (Ψ i) (S i) (Λ i)) (hd : Distinct Ψ) (β : ℝ) {f : (J → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (wilsonMean Λ β f) atTop (𝓝 ((∫ U : J → SUN 2, f (fun i => halfReTr (U i)) * ∏ i, plaqWeight (2 * β) (U i) ∂Measure.pi fun _ => sunHaar 2) / Zβ (2 * β) ^ Fintype.card J)) :=
  waves_wilson hG.reciprocity hR hT h (fun i j hij => apart_of_not_proportional hG hF hR hT (h i) (h j) (hd hij)) β hf

open RH.WilsonHecke RH.WilsonEdgeODE RH.WilsonBessel RH.WilsonLoops RH.ClassGaugeBridge in
/-- **The area law from the primes, for any different waves.** -/
theorem distinct_waves_area_law (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {n : ℕ} {ψ : Fin (n + 1) → ℂ → ℂ} {z : Fin (n + 1) → ℂ} {lam : Fin (n + 1) → ℕ → ℂ} (h : ∀ i, HeckeWave (ψ i) (z i) (lam i))
    (hd : Distinct ψ) (β : ℝ) (k : ℕ) : Tendsto (wilsonMean lam β fun y => ∏ i, cu k (y i) / ((k : ℝ) + 1)) atTop (𝓝 (((wilsonLaw β).pow n).ratio k)) :=
  waves_area_law hG.reciprocity hR hT h (fun i j hij => apart_of_not_proportional hG hF hR hT (h i) (h j) (hd hij)) β k

open RH.WilsonHecke RH.WilsonEdgeODE RH.WilsonBessel RH.WilsonLoops RH.ClassGaugeBridge in
/-- **One sequence of waves of the billiard gives the area law for every area**, at every coupling and every spin. -/
theorem area_law_from_the_billiard (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) :
    ∃ (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), (∀ j, HeckeWave (ψ j) (s j) (lam j)) ∧ ∀ (n : ℕ) (β : ℝ) (k : ℕ),
      Tendsto (wilsonMean (fun i : Fin (n + 1) => lam i) β fun y => ∏ i, cu k (y i) / ((k : ℝ) + 1)) atTop (𝓝 (((wilsonLaw β).pow n).ratio k)) := by
  obtain ⟨ψ, s, lam, h, hne⟩ := RH.GravityLaw.WaveRamanujan.exists_lam_ne_basis
  exact ⟨ψ, s, lam, h, fun n β k => waves_area_law hG.reciprocity hR hT (ψ := fun i : Fin (n + 1) => ψ i) (z := fun i => s i) (fun i => h i) (fun i j hij => apart_of_ne hG hF hR hT (h i) (h j) (hne i j fun e => hij (Fin.ext e))) β k⟩

end RH.DistinctWaves

end

#print axioms RH.DistinctWaves.generic_wave
#print axioms RH.DistinctWaves.apart_of_not_proportional
#print axioms RH.DistinctWaves.distinct_waves_independent
#print axioms RH.DistinctWaves.distinct_waves_area_law
#print axioms RH.DistinctWaves.area_law_from_the_billiard
