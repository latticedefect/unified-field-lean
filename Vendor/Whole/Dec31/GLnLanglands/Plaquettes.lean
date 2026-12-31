import Vendor.Whole.Dec31.GLnLanglands.Mean
import Vendor.Whole.Dec29.TrappedLight.PairPrimes

/-!
# Several waves are several plaquettes: the primes sample the area law

Tom, 2026-12-31: "but also to prove our physics", "Cite and connect them".

`RH.GLnGalois.wilson_of_wave` and `RH.GLnSatoTate.wilson_of_law` have one plaquette. constantterm/gln's law (`Sato2.Law`, a clause of `Reciprocity`) is for several forms at once: if no two of them have the same `|a_p|` at almost every prime (`Apart`), their Frobenius classes are independent. So a family of waves is a family of
independent `SU(2)` plaquettes, one for each wave, and a prime is a configuration of all of them.

* `wave_moment`, `wave_spread` (their conditions on each wave, proved): the fourth moment of `a_p` over the primes up to `x` is `2`, from the tree's Sato–Tate law through `dirichlet_of_mean`; and `|a_p|` takes infinitely many values.
* **`waves_independent`**: for waves `ψ_i`, `i ∈ J`, pairwise `Apart`, and any continuous `F`, the mean of `F(cos θ_i(p))` over the primes is its mean over `SU(2)^J` with Haar measure, `F(½ Re tr U_i)`.
* **`waves_wilson`**: weighted by Wilson's `∏_i e^{β tr U_i}` it is the mean in the law of `|J|` independent plaquettes, at every coupling `β`: the lattice gauge theory in two dimensions, with a free boundary, read on its plaquettes.
* **`waves_area_law`**: the spin-`k/2` loop round `n + 1` plaquettes, `W_k(β)^{n+1}` (`RH.WilsonLoops.wilson_area_law`), is the limit over the primes of the weighted mean of `∏_i χ_k(θ_i(p))/(k + 1)`: one factor for each wave, the area is the number of waves. The tree's `area_law_of_wave` had the `(n + 1)`-th power of one wave's mean, no joint law.

**What it does not say.** In two dimensions the plaquettes are independent. In four they are tied by Bianchi's identity, and a prime gives a conjugacy class for each wave, not a matrix, so it has no product round a cube. Nothing here is about the gap at weak coupling.
`Apart` is a condition on the waves, not proved for a given pair here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open NumberField Filter Topology MeasureTheory Matrix
open RamanujanSelberg GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Params
open GeneralLinearForms.MainStatements₂.Sato2 (HasMean Moment Spread Apart FiniteDet Law twist)
open RH.BilliardBound RH.PrimeLayer
open RH.HeckeAngleLaw (haar)
open RH.WilsonHecke RH.WilsonEdgeODE RH.WilsonBessel RH.WilsonLoops RH.ClassGaugeBridge
open StatementsV3 (SUN sunHaar)
open YMCentre.Compactified (halfReTr)
open YMCentre.Toy2D (plaqWeight Zβ)

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. Their conditions on one wave -/

/-- `cos θ_p` at a place. -/
def waveCos (lam : ℕ → ℂ) (v : Pl ℚ) : ℝ := Real.cos (satakeAngle lam (placePrime v))

theorem abs_waveCos_le (lam : ℕ → ℂ) (v : Pl ℚ) : |waveCos lam v| ≤ 1 := Real.abs_cos_le_one _

theorem wave_sum (lam : ℕ → ℂ) (v : Pl ℚ) : (wavePhases lam v).sum = ((2 * waveCos lam v : ℝ) : ℂ) := wavePhases_sum lam v

theorem wave_norm (lam : ℕ → ℂ) (v : Pl ℚ) : ‖(wavePhases lam v).sum‖ = |2 * waveCos lam v| := by
  rw [wave_sum, Complex.norm_real, Real.norm_eq_abs]

theorem wave_finiteDet (lam : ℕ → ℂ) : FiniteDet (wavePhases lam) := ⟨1, one_pos, Eventually.of_forall fun v => by rw [wavePhases_prod, one_pow]⟩

theorem twist_zero (a : Pl ℚ → Multiset ℂ) : twist a 0 = a := by
  funext v
  simp [twist, expImaginaryMul₂]

theorem wave_simple {L : Langlands} {ε : ℚ →+* Qbar} (hL : ReciprocityClauses L ℚ ε) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) : IsSimple L ε 2 (wavePhases lam) := by
  obtain ⟨σ, h1, h2, -⟩ := wave_cuspidal hR hT h
  have h3 := hL.group.cuspidal σ h1.le
  rwa [h1, h2] at h3

theorem mean_exists {L : Langlands} {ε : ℚ →+* Qbar} (hL : ReciprocityClauses L ℚ ε) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) :
    ∃ m : ℂ, HasMean (fun v => (((2 * waveCos lam v) ^ 4 : ℝ) : ℂ)) m := by
  obtain ⟨t, Γ, ht, ⟨hΓ, g, hg, hE, -⟩, -⟩ := hL.law Unit (fun _ => 2) (fun _ => wavePhases lam) fun _ => wave_simple hL hR hT h
  let : MeasurableSpace Γ := borel Γ
  have : BorelSpace Γ := ⟨rfl⟩
  let μ : Measure Γ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (G := Γ) (K₀ := ⊤)⟩
  let f : Γ → ℂ := fun x => ((x.val ()).val.trace) ^ 4
  have hf : Continuous f := ((continuous_subtype_val.comp ((continuous_apply ()).comp continuous_subtype_val)).matrix_trace).pow 4
  have hc : ∀ x y, f (x * y * x⁻¹) = f y := fun x y => by
    show (((x.val () * y.val () * (x.val ())⁻¹ : ComplexUnitaryGroup₂ 2)).val.trace) ^ 4 = ((y.val ()).val.trace) ^ 4
    have e : ((x.val () * y.val () * (x.val ())⁻¹ : ComplexUnitaryGroup₂ 2)).val = (x.val ()).val * (y.val ()).val * ((x.val ())⁻¹ : ComplexUnitaryGroup₂ 2).val := rfl
    have e2 : ((x.val ())⁻¹ : ComplexUnitaryGroup₂ 2).val * (x.val ()).val = 1 := congrArg Subtype.val (inv_mul_cancel (x.val ()))
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  refine ⟨_, HasMean.congr (hE μ f hf hc) ?_⟩
  filter_upwards [hg] with v hv
  have h1 := hv ()
  rw [ht () (wave_finiteDet lam), twist_zero] at h1
  show (((g v).val ()).val.trace) ^ 4 = _
  rw [Matrix.trace_eq_sum_roots_charpoly, show (((g v).val ()).val.charpoly).roots = wavePhases lam v from h1, wave_sum]
  push_cast; rfl

/-- **The fourth moment of a wave over the primes up to `x` is `2`**, as for `SU(2)`. -/
theorem wave_moment {L : Langlands} {ε : ℚ →+* Qbar} (hL : ReciprocityClauses L ℚ ε) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) : Moment (wavePhases lam) 4 2 := by
  obtain ⟨m, hm⟩ := mean_exists hL hR hT h
  have hre : m = (m.re : ℂ) := by
    rw [hasMean_iff] at hm
    have h1 := (Complex.continuous_im.tendsto _).comp hm
    have h2 : m.im = 0 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun x => by
      simp only [Function.comp_apply]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im])
    exact Complex.ext rfl (by simp [h2])
  have hb : ∀ v, |(2 * waveCos lam v) ^ 4| ≤ 16 := fun v => by
    rw [abs_pow, abs_mul, abs_two]
    calc (2 * |waveCos lam v|) ^ 4 ≤ (2 * 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith [abs_waveCos_le lam v]) 4
      _ = 16 := by norm_num
  have h1 := dirichlet_of_mean hb (hre ▸ hm)
  have h2 := satoTate_of_gln hR hT h (fun θ => (2 * Real.cos θ) ^ 4) (by fun_prop)
  rw [RH.TrappedLight.trace_four] at h2
  have h3 : m.re = 2 := by
    refine tendsto_nhds_unique h1 (h2.congr fun σ => ?_)
    rw [angleMean, ← weight_tsum (fun p => (2 * Real.cos (satakeAngle lam p)) ^ 4) σ]
    have h4 := weight_tsum (fun _ => 1) σ
    simp only [one_mul] at h4
    rw [← h4]; rfl
  rw [hre, h3] at hm
  refine HasMean.congr (show HasMean _ (2 : ℂ) by simpa using hm) (Eventually.of_forall fun v => ?_)
  rw [wave_norm]
  rw [← Complex.ofReal_pow, ← abs_pow, abs_of_nonneg (by positivity)]
  push_cast; ring

/-- `|a_p|` takes infinitely many values. -/
theorem wave_spread (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) : Spread (wavePhases lam) := by
  intro hfin
  set S := hfin.toFinset with hS
  let g : ℝ → ℝ := fun θ => ∏ c ∈ S, (|2 * Real.cos θ| - c) ^ 2
  have hg : Continuous g := by fun_prop
  have h1 := satoTate_of_gln hR hT h g hg
  have h0 : ∀ p : Nat.Primes, g (satakeAngle lam p) = 0 := fun p => by
    obtain ⟨v, rfl⟩ := placePrime_surjective p
    refine Finset.prod_eq_zero (i := ‖(wavePhases lam v).sum‖) (hfin.mem_toFinset.2 ⟨v, rfl⟩) ?_
    rw [wave_norm, waveCos, sub_self]; norm_num
  have h2 : (∫ θ in (0 : ℝ)..Real.pi, g θ * haar θ) = 0 := by
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun σ => ?_)
    simp [angleMean, h0]
  have h3 : ∃ x ∈ Set.Ioo (0 : ℝ) 1, 2 * x ∉ (S : Set ℝ) := by
    by_contra hcon
    push Not at hcon
    refine Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num) ((S.finite_toSet.preimage (f := fun x : ℝ => 2 * x) fun x _ y _ e => ?_).subset hcon)
    simpa using e
  obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := h3
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos (by linarith) hx1.le
  have hhaar : ∀ θ, haar θ = 2 / Real.pi * Real.sin θ ^ 2 := fun θ => by simp only [haar]
  have hnn : ∀ θ, 0 ≤ g θ * haar θ := fun θ => by
    rw [hhaar]; exact mul_nonneg (Finset.prod_nonneg fun c _ => sq_nonneg _) (mul_nonneg (div_nonneg two_pos.le Real.pi_pos.le) (sq_nonneg _))
  have hpos : 0 < ∫ θ in (0 : ℝ)..Real.pi, g θ * haar θ := by
    refine intervalIntegral.integral_pos Real.pi_pos (hg.mul continuous_haar).continuousOn (fun θ _ => hnn θ) ⟨Real.arccos x, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    rw [hhaar]
    refine mul_pos (Finset.prod_pos fun c hc => ?_) (mul_pos (div_pos two_pos Real.pi_pos) (pow_pos ?_ 2))
    · rw [hcos, abs_of_pos (by linarith)]
      exact sq_pos_of_ne_zero (sub_ne_zero.2 fun e => hx (e ▸ hc))
    · rw [Real.sin_arccos]; exact Real.sqrt_pos.2 (by nlinarith)
  linarith

/-! ## 2. Independence -/

variable {J : Type} [Fintype J]

/-- **Waves that are pairwise apart are independent plaquettes**: the mean over the primes of a continuous function of all their angles is its mean over `SU(2)^J`. -/
theorem waves_independent (hG : Reciprocity) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {ψ : J → ℂ → ℂ} {z : J → ℂ} {lam : J → ℕ → ℂ} (h : ∀ i, HeckeWave (ψ i) (z i) (lam i))
    (hA : Pairwise fun i j => Apart (wavePhases (lam i)) (wavePhases (lam j))) {F : (J → ℝ) → ℝ} (hF : Continuous F) :
    HasMean (fun v => (F (fun i => waveCos (lam i) v) : ℂ)) ((∫ U : J → SUN 2, F (fun i => halfReTr (U i)) ∂Measure.pi fun _ => sunHaar 2 : ℝ) : ℂ) := by
  obtain ⟨L, hL⟩ := hG
  have hL := hL ℚ (algebraMap ℚ Qbar)
  obtain ⟨t, Γ, ht, -, hlaw⟩ := hL.law J (fun _ => 2) (fun i => wavePhases (lam i)) fun i => wave_simple hL hR hT (h i)
  have h1 := (hlaw (fun i => ⟨wave_moment hL hR hT (h i), wave_spread hR hT (h i)⟩) hA).2
  have ht' : (fun i => twist (wavePhases (lam i)) (t i)) = fun i => wavePhases (lam i) := funext fun i => by rw [ht i (wave_finiteDet _), twist_zero]
  rw [ht'] at h1
  refine hasMean_of_sub ?_
  let ν : Measure (J → SUN 2) := Measure.pi fun _ : J => sunHaar 2
  have h2 := h1 ν (fun m => ((F fun i => (m i).sum.re / 2 : ℝ) : ℂ)) ?_ (fun _ _ => 1) (Eventually.of_forall fun v i => by rw [one_pow, wavePhases_prod])
  · refine HasMean.congr h2 (Eventually.of_forall fun v => ?_)
    have e1 : (fun i => ((wavePhases (lam i) v).sum).re / 2) = fun i => waveCos (lam i) v := funext fun i => by rw [wave_sum, Complex.ofReal_re]; ring
    have e2 : ∀ U : J → SUN 2, (fun i => ((((U i).val.charpoly.roots).map ((1 : ℂ) * ·)).sum).re / 2) = fun i => halfReTr (U i) := fun U => funext fun i => by
      simp only [one_mul, Multiset.map_id']
      rw [← Matrix.trace_eq_sum_roots_charpoly]; rfl
    simp only [e1]
    rw [← integral_complex_ofReal]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun U => by simp only [e2 U])
  · refine Complex.continuous_ofReal.comp (hF.comp (continuous_pi fun i => ?_))
    have e : (fun x : ∀ _ : J, Fin 2 → ℂ => ((Finset.univ.val.map (x i)).sum).re / 2) = fun x => (∑ j, x i j).re / 2 := rfl
    exact e ▸ by fun_prop

/-! ## 3. Wilson's weight -/

/-- The mean of `f` over the primes up to `x`, weighted by Wilson's weight of every plaquette. -/
def wilsonMean (lam : J → ℕ → ℂ) (β : ℝ) (f : (J → ℝ) → ℝ) (x : ℝ) : ℝ :=
  (∑ v ∈ upto x, f (fun i => waveCos (lam i) v) * ∏ i, Real.exp (2 * β * waveCos (lam i) v)) / ∑ v ∈ upto x, ∏ i, Real.exp (2 * β * waveCos (lam i) v)

theorem continuous_plaq (β : ℝ) : Continuous (plaqWeight β) := by
  unfold plaqWeight
  exact Real.continuous_exp.comp (continuous_const.mul YMCentre.Toy2D.continuous_halfReTr)

theorem plaq_pos (β : ℝ) (U : SUN 2) : 0 < plaqWeight β U := Real.exp_pos _

theorem partition_eq (β : ℝ) : (∫ U : J → SUN 2, ∏ i, plaqWeight (2 * β) (U i) ∂Measure.pi fun _ => sunHaar 2) = Zβ (2 * β) ^ Fintype.card J := by
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ : J => plaqWeight (2 * β)), Finset.prod_const, Finset.card_univ]
  rfl

theorem partition_pos (β : ℝ) : 0 < Zβ (2 * β) := by
  unfold Zβ
  exact (continuous_plaq (2 * β)).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun U => (plaq_pos _ U).le) (x := 1) (plaq_pos _ 1).ne'

/-- **The primes sample `|J|` plaquettes of the `SU(2)` lattice theory in two dimensions**, at every coupling. -/
theorem waves_wilson (hG : Reciprocity) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {ψ : J → ℂ → ℂ} {z : J → ℂ} {lam : J → ℕ → ℂ} (h : ∀ i, HeckeWave (ψ i) (z i) (lam i))
    (hA : Pairwise fun i j => Apart (wavePhases (lam i)) (wavePhases (lam j))) (β : ℝ) {f : (J → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (wilsonMean lam β f) atTop (𝓝 ((∫ U : J → SUN 2, f (fun i => halfReTr (U i)) * ∏ i, plaqWeight (2 * β) (U i) ∂Measure.pi fun _ => sunHaar 2) / Zβ (2 * β) ^ Fintype.card J)) := by
  have key : ∀ {F : (J → ℝ) → ℝ}, Continuous F → Tendsto (fun x => (∑ v ∈ upto x, F fun i => waveCos (lam i) v) / ((upto x).card : ℝ)) atTop (𝓝 (∫ U : J → SUN 2, F (fun i => halfReTr (U i)) ∂Measure.pi fun _ => sunHaar 2)) := fun hF => by
    have h1 := (Complex.continuous_re.tendsto _).comp (hasMean_iff.1 (waves_independent hG hR hT h hA hF))
    rw [Complex.ofReal_re] at h1
    refine h1.congr fun x => ?_
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hw : Continuous fun y : J → ℝ => ∏ i, Real.exp (2 * β * y i) := by fun_prop
  have h1 := key (hf.mul hw)
  have h2 := key hw
  have e2 : (∫ U : J → SUN 2, ∏ i, Real.exp (2 * β * halfReTr (U i)) ∂Measure.pi fun _ => sunHaar 2) = Zβ (2 * β) ^ Fintype.card J := partition_eq β
  rw [e2] at h2
  refine (h1.div h2 (pow_ne_zero _ (partition_pos β).ne')).congr' ?_
  filter_upwards [card_tendsto.eventually_gt_atTop 0] with x hx
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hx.ne']
  rfl

/-- **The area law from the primes**: with `n + 1` waves, pairwise apart, the weighted mean over the primes of `∏_i χ_k(θ_i(p))/(k + 1)` tends to the tree's spin-`k/2` loop round `n + 1` plaquettes, `W_k(β)^{n+1}`. -/
theorem waves_area_law (hG : Reciprocity) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {n : ℕ} {ψ : Fin (n + 1) → ℂ → ℂ} {z : Fin (n + 1) → ℂ} {lam : Fin (n + 1) → ℕ → ℂ} (h : ∀ i, HeckeWave (ψ i) (z i) (lam i))
    (hA : Pairwise fun i j => Apart (wavePhases (lam i)) (wavePhases (lam j))) (β : ℝ) (k : ℕ) :
    Tendsto (wilsonMean lam β fun y => ∏ i, cu k (y i) / ((k : ℝ) + 1)) atTop (𝓝 (((wilsonLaw β).pow n).ratio k)) := by
  have hc : Continuous fun y : Fin (n + 1) → ℝ => ∏ i, cu k (y i) / ((k : ℝ) + 1) :=
    continuous_finsetProd _ fun i _ => ((continuous_cu k).comp (continuous_apply i)).div_const _
  have h1 := waves_wilson hG hR hT h hA β hc
  have e1 : ((∫ U : Fin (n + 1) → SUN 2, (∏ i, cu k (halfReTr (U i)) / ((k : ℝ) + 1)) * ∏ i, plaqWeight (2 * β) (U i) ∂Measure.pi fun _ => sunHaar 2) / Zβ (2 * β) ^ Fintype.card (Fin (n + 1))) = ((wilsonLaw β).pow n).ratio k := by
    simp only [← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ : Fin (n + 1) => fun U : SUN 2 => cu k (halfReTr U) / ((k : ℝ) + 1) * plaqWeight (2 * β) U), Finset.prod_const, Finset.card_univ, ← div_pow,
      ← RH.MigdalJoin.wilsonLaw_eq_haar β (fun x => cu k x / ((k : ℝ) + 1)) ((continuous_cu k).div_const _), wilson_area_law, Fintype.card_fin, ← wilsonLaw_E_char]
    simp only [su2Char_eq_cu]
  rwa [e1] at h1

end RH.GLnGalois

end

#print axioms RH.GLnGalois.wave_moment
#print axioms RH.GLnGalois.wave_spread
#print axioms RH.GLnGalois.waves_independent
#print axioms RH.GLnGalois.waves_wilson
#print axioms RH.GLnGalois.waves_area_law
