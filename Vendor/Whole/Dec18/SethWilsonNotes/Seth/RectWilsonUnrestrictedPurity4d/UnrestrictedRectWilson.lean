import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.UnrestrictedRectWilsonBase
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Cyclic Slice-Integral Factorization for Unrestricted Rectangular 4D `SU(2)` Wilson
Proves `uRectWilson_slice_integral` and `uRectWilsonZ_eq_cyclic_trace` directly from
`UnrestrictedRectWilsonBase` (ZERO `YMCentre.Toy2D`, ZERO character expansion). -/
noncomputable section
namespace YMCentre.Unrestricted
open StatementsV3 MeasureTheory

private def zmodRingEquiv' {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by subst h; exact RingEquiv.refl (ZMod a)
private def uSiteEquiv (Lsp : Fin 3 → ℕ) (n : ℕ) : ZMod n × USpatialSite Lsp ≃ URectSite (Fin.snoc Lsp n) :=
  ((zmodRingEquiv' (by rw [Fin.snoc_last] : n = (Fin.snoc Lsp n : Fin 4 → ℕ) (Fin.last 3))).toEquiv.prodCongr
    (Equiv.piCongrRight fun i => (zmodRingEquiv' (by rw [Fin.snoc_castSucc] : Lsp i = (Fin.snoc Lsp n : Fin 4 → ℕ) i.castSucc)).toEquiv)).trans
    (Fin.snocEquiv fun μ : Fin 4 => ZMod ((Fin.snoc Lsp n : Fin 4 → ℕ) μ))

def uRectSliceAt {Lsp : Fin 3 → ℕ} {n : ℕ} (U : URectConfig (Fin.snoc Lsp n)) (t : ZMod n) : USliceConfig Lsp :=
  fun x j => U (uSiteEquiv Lsp n (t, x)) j.castSucc

theorem continuous_uRectSliceAt {Lsp : Fin 3 → ℕ} {n : ℕ} (t : ZMod n) :
    Continuous fun U : URectConfig (Fin.snoc Lsp n) => uRectSliceAt U t :=
  continuous_pi fun x => continuous_pi fun j => (continuous_apply j.castSucc).comp (continuous_apply (uSiteEquiv Lsp n (t, x)))

private lemma uSiteEquiv_last {Lsp : Fin 3 → ℕ} {n : ℕ} (t : ZMod n) (x : USpatialSite Lsp) :
    uSiteEquiv Lsp n (t, x) (Fin.last 3) = zmodRingEquiv' (by rw [Fin.snoc_last] : n = (Fin.snoc Lsp n : Fin 4 → ℕ) (Fin.last 3)) t := by
  simp only [uSiteEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Fin.snocEquiv, Equiv.coe_fn_mk]; exact Fin.snoc_last _ _
private lemma uSiteEquiv_castSucc {Lsp : Fin 3 → ℕ} {n : ℕ} (t : ZMod n) (x : USpatialSite Lsp) (i : Fin 3) :
    uSiteEquiv Lsp n (t, x) i.castSucc = zmodRingEquiv' (by rw [Fin.snoc_castSucc] : Lsp i = (Fin.snoc Lsp n : Fin 4 → ℕ) i.castSucc) (x i) := by
  simp only [uSiteEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Fin.snocEquiv, Equiv.coe_fn_mk]; exact (Fin.snoc_castSucc _ _ i).trans (by rfl)
private lemma uSiteEquiv_shift_castSucc {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] {n : ℕ} [NeZero n] (t : ZMod n) (x : USpatialSite Lsp) (j : Fin 3) :
    uRectShift (uSiteEquiv Lsp n (t, x)) j.castSucc = uSiteEquiv Lsp n (t, uSpatialShift x j) := by
  funext ρ; refine Fin.lastCases ?_ (fun i => ?_) ρ
  · rw [uRectShift, dif_neg (Fin.castSucc_ne_last j).symm, uSiteEquiv_last, uSiteEquiv_last]
  · by_cases h : i = j
    · subst h; rw [uRectShift, dif_pos rfl, uSiteEquiv_castSucc, uSiteEquiv_castSucc, uSpatialShift, dif_pos rfl, map_add, map_one]
    · rw [uRectShift, dif_neg ((Fin.castSucc_injective 3).ne h), uSiteEquiv_castSucc, uSiteEquiv_castSucc, uSpatialShift, dif_neg h]
private lemma uSiteEquiv_shift_last {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] {n : ℕ} [NeZero n] (t : ZMod n) (x : USpatialSite Lsp) :
    uRectShift (uSiteEquiv Lsp n (t, x)) (Fin.last 3) = uSiteEquiv Lsp n (t + 1, x) := by
  funext ρ; refine Fin.lastCases ?_ (fun i => ?_) ρ
  · rw [uRectShift, dif_pos rfl, uSiteEquiv_last, uSiteEquiv_last, map_add, map_one]
  · rw [uRectShift, dif_neg (Fin.castSucc_ne_last i), uSiteEquiv_castSucc, uSiteEquiv_castSucc]
private def uCurryMeasEquiv (A B X : Type*) [MeasurableSpace X] : (A × B → X) ≃ᵐ (A → B → X) where
  toEquiv := Equiv.curry A B X; measurable_toFun := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => measurable_pi_apply (a, b)
  measurable_invFun := measurable_pi_iff.2 fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
private lemma uMeasurePreserving_curry (A B X : Type*) [Fintype A] [Fintype B] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (uCurryMeasEquiv A B X).symm (Measure.pi fun _ : A => Measure.pi fun _ : B => μ) (Measure.pi fun _ : A × B => μ) := by
  refine ⟨(uCurryMeasEquiv A B X).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [(uCurryMeasEquiv A B X).symm.map_apply, show (uCurryMeasEquiv A B X).symm ⁻¹' Set.univ.pi s = Set.univ.pi fun a => Set.univ.pi fun b => s (a, b) by ext f; simp only [Set.mem_preimage, Set.mem_univ_pi]; exact ⟨fun h a b => h (a, b), fun h ⟨a, b⟩ => h a b⟩, Measure.pi_pi]
  simp_rw [Measure.pi_pi]; exact (Fintype.prod_prod_type fun p : A × B => μ (s p)).symm
private def uRectSplitEquiv (Lsp : Fin 3 → ℕ) (n : ℕ) : ((ZMod n → UGaugeSlice Lsp) × (ZMod n → USliceConfig Lsp)) ≃ᵐ URectConfig (Fin.snoc Lsp n) :=
  (((uCurryMeasEquiv (ZMod n) (USpatialSite Lsp) (SUN 2)).symm.prodCongr (uCurryMeasEquiv (ZMod n) (USpatialSite Lsp) (Fin 3 → SUN 2)).symm).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (SUN 2) (Fin 3 → SUN 2) (ZMod n × USpatialSite Lsp)).symm).trans
    (MeasurableEquiv.arrowCongr' (uSiteEquiv Lsp n) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SUN 2) (Fin.last 3)).symm)
private lemma uRectSplitEquiv_apply {Lsp : Fin 3 → ℕ} {n : ℕ} (W : ZMod n → UGaugeSlice Lsp) (s : ZMod n → USliceConfig Lsp) (t : ZMod n) (x : USpatialSite Lsp) :
    uRectSplitEquiv Lsp n (W, s) (uSiteEquiv Lsp n (t, x)) = Fin.snoc (s t x) (W t x) := by
  change Fin.insertNth (α := fun _ : Fin 4 => SUN 2) (Fin.last 3) (W ((uSiteEquiv Lsp n).symm (uSiteEquiv Lsp n (t, x))).1 ((uSiteEquiv Lsp n).symm (uSiteEquiv Lsp n (t, x))).2) (s ((uSiteEquiv Lsp n).symm (uSiteEquiv Lsp n (t, x))).1 ((uSiteEquiv Lsp n).symm (uSiteEquiv Lsp n (t, x))).2) = _
  rw [Equiv.symm_apply_apply, Fin.insertNth_last']
private lemma uMeasurePreserving_rectSplit (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (n : ℕ) [NeZero n] :
    MeasurePreserving (uRectSplitEquiv Lsp n) ((Measure.pi fun _ : ZMod n => uGaugeHaar Lsp).prod (Measure.pi fun _ : ZMod n => uSliceHaar Lsp)) (uRectHaar (Fin.snoc Lsp n)) :=
  (measurePreserving_arrowCongr' (fun _ : ZMod n × USpatialSite Lsp => (sunHaar 2).prod (Measure.pi fun _ : Fin 3 => sunHaar 2)) (fun _ : URectSite (Fin.snoc Lsp n) => Measure.pi fun _ : Fin 4 => sunHaar 2) (uSiteEquiv Lsp n) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SUN 2) (Fin.last 3)).symm (fun _ => (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => sunHaar 2) (Fin.last 3)).symm)).comp
    ((measurePreserving_arrowProdEquivProdArrow (SUN 2) (Fin 3 → SUN 2) (ZMod n × USpatialSite Lsp) (fun _ => sunHaar 2) (fun _ => Measure.pi fun _ : Fin 3 => sunHaar 2)).symm.comp
      ((uMeasurePreserving_curry (ZMod n) (USpatialSite Lsp) (SUN 2) (sunHaar 2)).prod (uMeasurePreserving_curry (ZMod n) (USpatialSite Lsp) (Fin 3 → SUN 2) (Measure.pi fun _ : Fin 3 => sunHaar 2))))
private lemma sum_lt_fin4_split' (f : Fin 4 → Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), f μ ν =
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), f i.castSucc j.castSucc) + ∑ j : Fin 3, f j.castSucc (Fin.last 3) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  rw [show Finset.univ.filter (fun ν : Fin 4 => (0 : Fin 4) < ν) = {1, 2, 3} by decide, show Finset.univ.filter (fun ν : Fin 4 => (1 : Fin 4) < ν) = {2, 3} by decide, show Finset.univ.filter (fun ν : Fin 4 => (2 : Fin 4) < ν) = {3} by decide, show Finset.univ.filter (fun ν : Fin 4 => (3 : Fin 4) < ν) = ∅ by decide, show Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} by decide, show Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j) = {2} by decide, show Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j) = ∅ by decide]
  simp only [Finset.sum_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide), Finset.sum_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide), Finset.sum_insert (show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide), Finset.sum_singleton, Finset.sum_empty]
  rw [show (0 : Fin 3).castSucc = (0 : Fin 4) by decide, show (1 : Fin 3).castSucc = (1 : Fin 4) by decide, show (2 : Fin 3).castSucc = (2 : Fin 4) by decide, show Fin.last 3 = (3 : Fin 4) by decide]; ring

theorem uRectWilson_slice_integral (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (n : ℕ) [NeZero n]
    (F : (ZMod n → USliceConfig Lsp) → ℝ) (hF : Continuous F) :
    ∫ U, F (uRectSliceAt U) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp n) U) ∂(uRectHaar (Fin.snoc Lsp n)) =
      ∫ s : ZMod n → USliceConfig Lsp, F s * ∏ t : ZMod n, uWilsonTransferKernel β Lsp (s t, s (t + 1)) ∂(Measure.pi fun _ : ZMod n => uSliceHaar Lsp) := by
  let G : (ZMod n → UGaugeSlice Lsp) × (ZMod n → USliceConfig Lsp) → ℝ := fun p =>
    (F p.2 * ∏ t : ZMod n, uSpatialHalfWeight β Lsp (p.2 t) * uSpatialHalfWeight β Lsp (p.2 (t + 1))) *
      ∏ t : ZMod n, ∏ x : USpatialSite Lsp, ∏ j : Fin 3, uNormPlaqWeight β (uTempPlaq (p.2 t) (p.2 (t + 1)) (p.1 t) x j)
  have hG_cont : Continuous G := ((hF.comp continuous_snd).mul (continuous_finsetProd _ fun t _ =>
    ((continuous_uSpatialHalfWeight β Lsp).comp ((continuous_apply t).comp continuous_snd)).mul ((continuous_uSpatialHalfWeight β Lsp).comp ((continuous_apply (t + 1)).comp continuous_snd)))).mul
    (continuous_finsetProd _ fun t _ => continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ =>
      (continuous_uNormPlaqWeight β).comp (cont_uTempPlaq_of ((continuous_apply t).comp continuous_snd) ((continuous_apply (t + 1)).comp continuous_snd) ((continuous_apply t).comp continuous_fst) x j))
  have hexp : ∀ p, F (uRectSliceAt (uRectSplitEquiv Lsp n p)) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp n) (uRectSplitEquiv Lsp n p)) = G p := fun ⟨W, s⟩ => by
    set U := uRectSplitEquiv Lsp n (W, s)
    have hslice : uRectSliceAt U = s := funext fun t => funext fun x => funext fun j => by simp only [uRectSliceAt, U, uRectSplitEquiv_apply, Fin.snoc_castSucc]
    have hsp : ∀ t x i j, uRectPlaq U (uSiteEquiv Lsp n (t, x)) i.castSucc j.castSucc = uSpatialPlaq (s t) x i j := fun t x i j => by simp only [uRectPlaq, uSpatialPlaq, U, uSiteEquiv_shift_castSucc, uRectSplitEquiv_apply, Fin.snoc_castSucc]
    have htp : ∀ t x j, uRectPlaq U (uSiteEquiv Lsp n (t, x)) j.castSucc (Fin.last 3) = uTempPlaq (s t) (s (t + 1)) (W t) x j := fun t x j => by simp only [uRectPlaq, uTempPlaq, U, uSiteEquiv_shift_castSucc, uSiteEquiv_shift_last, uRectSplitEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
    have hact : -uRectWilsonAction β (Fin.snoc Lsp n) U = (∑ t : ZMod n, -β * ∑ x : USpatialSite Lsp, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (1 - uHalfReTr (uSpatialPlaq (s t) x i j))) + ∑ t : ZMod n, ∑ x : USpatialSite Lsp, ∑ j : Fin 3, (-β * (1 - uHalfReTr (uTempPlaq (s t) (s (t + 1)) (W t) x j))) := by
      rw [uRectWilsonAction, ← Equiv.sum_comp (uSiteEquiv Lsp n), Fintype.sum_prod_type]; simp_rw [uRectLocalDensity, sum_lt_fin4_split', hsp, htp, Finset.sum_add_distrib]
      rw [← neg_mul, mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun t _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    rw [hslice, hact, Real.exp_add, Real.exp_sum, Real.exp_sum]; dsimp only [G]; rw [← mul_assoc (F s)]
    refine congrArg₂ (· * ·) (congrArg (F s * ·) ?_) ?_
    · have hsq : ∀ u : USliceConfig Lsp, Real.exp (-β * ∑ x : USpatialSite Lsp, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (1 - uHalfReTr (uSpatialPlaq u x i j))) = uSpatialHalfWeight β Lsp u * uSpatialHalfWeight β Lsp u := fun u => by rw [uSpatialHalfWeight, ← Real.exp_add]; congr 1; ring
      simp_rw [hsq, Finset.prod_mul_distrib]
      exact congrArg ((∏ t : ZMod n, uSpatialHalfWeight β Lsp (s t)) * ·) (Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) fun t => uSpatialHalfWeight β Lsp (s t)).symm
    · refine Finset.prod_congr rfl fun t _ => ?_; rw [Real.exp_sum]; refine Finset.prod_congr rfl fun x _ => ?_; rw [Real.exp_sum]; rfl
  have : SecondCountableTopology (USliceConfig Lsp) := inferInstance; have : SecondCountableTopology (UGaugeSlice Lsp) := inferInstance
  have : SecondCountableTopology (ZMod n → USliceConfig Lsp) := inferInstance; have : SecondCountableTopology (ZMod n → UGaugeSlice Lsp) := inferInstance
  have : BorelSpace (USliceConfig Lsp) := inferInstance; have : BorelSpace (UGaugeSlice Lsp) := inferInstance
  have : BorelSpace (ZMod n → USliceConfig Lsp) := inferInstance; have : BorelSpace (ZMod n → UGaugeSlice Lsp) := inferInstance
  rw [← (uMeasurePreserving_rectSplit Lsp n).integral_comp', show (fun p => F (uRectSliceAt (uRectSplitEquiv Lsp n p)) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp n) (uRectSplitEquiv Lsp n p))) = G from funext hexp, integral_prod_symm G (uCont_integrable hG_cont)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_); dsimp only [G]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ : ZMod n => UGaugeSlice Lsp) (f := fun t W => ∏ x, ∏ j, uNormPlaqWeight β (uTempPlaq (s t) (s (t + 1)) W x j)), mul_assoc, ← Finset.prod_mul_distrib]; rfl

theorem uRectWilsonZ_eq_cyclic_trace (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (n : ℕ) [NeZero n] :
    uRectWilsonZ β (Fin.snoc Lsp n) =
      ∫ s : ZMod n → USliceConfig Lsp, ∏ t : ZMod n, uWilsonTransferKernel β Lsp (s t, s (t + 1)) ∂(Measure.pi fun _ : ZMod n => uSliceHaar Lsp) := by
  simpa [uRectWilsonZ] using uRectWilson_slice_integral β Lsp n (fun _ => 1) continuous_const
end YMCentre.Unrestricted
