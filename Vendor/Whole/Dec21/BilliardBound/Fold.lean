import Vendor.Whole.Dec21.BilliardBound.ReflectionGroup

/-!
# Folding the half plane onto the table

* `ext f`: the odd automorphic function on `ℍ` that is `f` on the tile, `ext f (g z) = χ(g) ext f z`.
* `domain_left`, `domain_right`, `fold_lintegral`, `fold_integral`: for a function of two points invariant under the
  diagonal action of `W`, integrating the first point over the tile and the second over `ℍ` is the same as the reverse.
* `schur`: for a symmetric invariant kernel `B ≥ 0` with `∫ B(z, w) dμ(w) ≤ C`, the operator of kernel `B` is bounded by
  `C` on the square-integrable invariant functions of the tile.
* `local_sq`: on a compact set the integral of an invariant function is at most a finite multiple of its integral over the
  tile.

On the proof path: these make the smoothing operator of a point-pair kernel a bounded symmetric operator on the table; used
in `RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane

open scoped ENNReal

/-! ## 1. The odd automorphic extension -/

open Classical in
/-- The odd automorphic function that is `f` on the tile. -/
noncomputable def ext (f : ℍ → ℂ) (w : ℍ) : ℂ :=
  if h : ∃ g : W, g • w ∈ tile then (chi (Classical.choose h) : ℂ) * f (Classical.choose h • w) else 0

theorem ext_of_mem {f : ℍ → ℂ} {w : ℍ} {g : W} (h : g • w ∈ tile) : ext f w = (chi g : ℂ) * f (g • w) := by
  have he : ∃ g : W, g • w ∈ tile := ⟨g, h⟩
  have hc : Classical.choose he • w ∈ tile := Classical.choose_spec he
  have h1 : g * (Classical.choose he)⁻¹ = 1 := by
    refine eq_one_of_mem_tile hc ?_
    rw [smul_smul, inv_mul_cancel_right]
    exact h
  have h2 : Classical.choose he = g := (mul_inv_eq_one.1 h1).symm
  unfold ext
  rw [dif_pos he, h2]

theorem ext_of_mem_tile {f : ℍ → ℂ} {w : ℍ} (h : w ∈ tile) : ext f w = f w := by
  rw [ext_of_mem (g := 1) (by rwa [one_smul]), chi_one, one_smul]
  simp

theorem ext_of_not {f : ℍ → ℂ} {w : ℍ} (h : ¬∃ g : W, g • w ∈ tile) : ext f w = 0 := by
  unfold ext; rw [dif_neg h]

/-- `F(g z) = χ(g) F(z)` for every element of `W`. -/
def Odd (F : ℍ → ℂ) : Prop := ∀ (g : W) (z : ℍ), F (g • z) = (chi g : ℂ) * F z

theorem chi_sq' (g : W) : (chi g : ℂ) * (chi g : ℂ) = 1 := by exact_mod_cast chi_sq g

theorem norm_chi (g : W) : ‖(chi g : ℂ)‖ = 1 := by
  obtain ⟨s, h | h⟩ := W_cases g <;> rw [h.1] <;> simp

theorem ext_odd (f : ℍ → ℂ) : Odd (ext f) := by
  intro g z
  by_cases h : ∃ a : W, a • z ∈ tile
  · obtain ⟨a, ha⟩ := h
    have h1 : (a * g⁻¹) • g • z ∈ tile := by rwa [smul_smul, inv_mul_cancel_right]
    rw [ext_of_mem ha, ext_of_mem h1, smul_smul, inv_mul_cancel_right]
    have h2 : (chi a : ℂ) = chi (a * g⁻¹) * chi g := by
      rw [← Complex.ofReal_mul, ← chi_mul, inv_mul_cancel_right]
    rw [h2]
    linear_combination (-(chi (a * g⁻¹) : ℂ) * f (a • z)) * chi_sq' g
  · have h1 : ¬∃ a : W, a • g • z ∈ tile := by
      rintro ⟨a, ha⟩
      exact h ⟨a * g, by rwa [mul_smul]⟩
    rw [ext_of_not h, ext_of_not h1, mul_zero]

theorem Odd.norm {F : ℍ → ℂ} (h : Odd F) (g : W) (z : ℍ) : ‖F (g • z)‖ = ‖F z‖ := by
  rw [h, norm_mul, norm_chi, one_mul]

theorem Odd.enorm {F : ℍ → ℂ} (h : Odd F) (g : W) (z : ℍ) : ‖F (g • z)‖ₑ = ‖F z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, h.norm]

theorem measurable_ext {f : ℍ → ℂ} (hf : Measurable f) : Measurable (ext f) := by
  intro S hS
  have hg : ∀ g : W, MeasurableSet ((fun w : ℍ => g • w) ⁻¹' tile) := fun g =>
    (measurable_const_smul g) measurableSet_tile
  have e : ext f ⁻¹' S = (⋃ g : W, (fun w : ℍ => g • w) ⁻¹' tile ∩ (fun w => (chi g : ℂ) * f (g • w)) ⁻¹' S) ∪
      ((⋃ g : W, (fun w : ℍ => g • w) ⁻¹' tile)ᶜ ∩ {_w | (0 : ℂ) ∈ S}) := by
    ext1 w
    by_cases h : ∃ g : W, g • w ∈ tile
    · obtain ⟨g, hw⟩ := h
      constructor
      · intro h1
        refine Or.inl (mem_iUnion.2 ⟨g, hw, ?_⟩)
        rwa [mem_preimage, ← ext_of_mem hw]
      · rintro (h1 | h1)
        · obtain ⟨a, ha, hb⟩ := mem_iUnion.1 h1
          rwa [mem_preimage, ext_of_mem ha]
        · exact absurd (mem_iUnion.2 ⟨g, hw⟩) h1.1
    · constructor
      · intro h1
        refine Or.inr ⟨fun h2 => h (mem_iUnion.1 h2), ?_⟩
        rwa [mem_preimage, ext_of_not h] at h1
      · rintro (h1 | h1)
        · obtain ⟨a, ha, -⟩ := mem_iUnion.1 h1
          exact absurd ⟨a, ha⟩ h
        · rw [mem_preimage, ext_of_not h]
          exact h1.2
  rw [e]
  refine (MeasurableSet.iUnion fun g => (hg g).inter ?_).union
    ((MeasurableSet.iUnion hg).compl.inter (MeasurableSet.const _))
  exact ((hf.comp (measurable_const_smul g)).const_mul _) hS

/-- Two odd functions that agree almost everywhere on the tile agree almost everywhere. -/
theorem Odd.ae_eq {F G : ℍ → ℂ} (hF : Odd F) (hG : Odd G) (h : F =ᵐ[volume.restrict tile] G) : F =ᵐ[volume] G := by
  have hz : volume {z | ¬F z = G z} = 0 := by
    refine isFundamentalDomain_tile.measure_zero_of_invariant _ (fun g => ?_) ?_
    · ext1 z
      rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq, hF, hG, not_iff_not]
      have : (chi g⁻¹ : ℂ) ≠ 0 := by
        intro h0
        have := norm_chi g⁻¹
        rw [h0] at this
        norm_num at this
      exact mul_right_inj' this
    · have h1 := ae_iff.1 h
      rwa [Measure.restrict_apply' measurableSet_tile] at h1
  exact ae_iff.2 hz

/-! ## 2. Folding -/

theorem measurePreserving_diag (g : W) :
    MeasurePreserving (fun p : ℍ × ℍ => g • p) (volume.prod volume) (volume.prod volume) :=
  (measurePreserving_smul g (volume : Measure ℍ)).prod (measurePreserving_smul g (volume : Measure ℍ))

instance : SMulInvariantMeasure W (ℍ × ℍ) ((volume : Measure ℍ).prod volume) :=
  ⟨fun g _ hs => (measurePreserving_diag g).measure_preimage hs.nullMeasurableSet⟩

/-- `tile × ℍ` is a fundamental domain of the diagonal action. -/
theorem domain_left : IsFundamentalDomain W (tile ×ˢ (univ : Set ℍ)) ((volume : Measure ℍ).prod volume) := by
  refine IsFundamentalDomain.mk'' (measurableSet_tile.prod MeasurableSet.univ).nullMeasurableSet ?_ (fun g hg => ?_)
    fun g => (measurePreserving_diag g).quasiMeasurePreserving
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae isFundamentalDomain_tile.ae_covers] with p hp
    obtain ⟨g, h⟩ := hp
    exact ⟨g, h, trivial⟩
  · refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ h
    exact hg (eq_one_of_mem_tile hz.1 h.1)

/-- `ℍ × tile` is a fundamental domain of the diagonal action. -/
theorem domain_right : IsFundamentalDomain W ((univ : Set ℍ) ×ˢ tile) ((volume : Measure ℍ).prod volume) := by
  refine IsFundamentalDomain.mk'' (MeasurableSet.univ.prod measurableSet_tile).nullMeasurableSet ?_ (fun g hg => ?_)
    fun g => (measurePreserving_diag g).quasiMeasurePreserving
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae isFundamentalDomain_tile.ae_covers] with p hp
    obtain ⟨g, h⟩ := hp
    exact ⟨g, trivial, h⟩
  · refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ h
    exact hg (eq_one_of_mem_tile hz.2 h.2)

/-- **Folding, for nonnegative functions.** -/
theorem fold_lintegral {Φ : ℍ × ℍ → ℝ≥0∞} (hm : Measurable Φ) (hi : ∀ (g : W) p, Φ (g • p) = Φ p) :
    ∫⁻ z in tile, ∫⁻ w, Φ (z, w) = ∫⁻ z in tile, ∫⁻ w, Φ (w, z) := by
  have h1 : ∫⁻ p in tile ×ˢ (univ : Set ℍ), Φ p ∂(volume.prod volume) = ∫⁻ z in tile, ∫⁻ w, Φ (z, w) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hm.aemeasurable]
  have h2 : ∫⁻ p in (univ : Set ℍ) ×ˢ tile, Φ p ∂(volume.prod volume) = ∫⁻ z in tile, ∫⁻ w, Φ (w, z) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hm.aemeasurable]
  rw [← h1, ← h2]
  exact domain_left.setLIntegral_eq domain_right Φ hi

/-- **Folding**, for a function that is integrable over `tile × ℍ`. -/
theorem fold_integral {Φ : ℍ × ℍ → ℂ} (hi : ∀ (g : W) p, Φ (g • p) = Φ p)
    (hΦ : IntegrableOn Φ (tile ×ˢ (univ : Set ℍ)) (volume.prod volume)) :
    ∫ z in tile, ∫ w, Φ (z, w) = ∫ z in tile, ∫ w, Φ (w, z) := by
  have hΦ' : IntegrableOn Φ ((univ : Set ℍ) ×ˢ tile) (volume.prod volume) :=
    (domain_left.integrableOn_iff domain_right hi).1 hΦ
  have h1 : ∫ p in tile ×ˢ (univ : Set ℍ), Φ p ∂(volume.prod volume) = ∫ z in tile, ∫ w, Φ (z, w) := by
    unfold IntegrableOn at hΦ
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hΦ ⊢
    exact integral_prod _ hΦ
  have h2 : ∫ p in (univ : Set ℍ) ×ˢ tile, Φ p ∂(volume.prod volume) = ∫ z in tile, ∫ w, Φ (w, z) := by
    unfold IntegrableOn at hΦ'
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hΦ' ⊢
    exact integral_prod_symm _ hΦ'
  rw [← h1, ← h2]
  exact domain_left.setIntegral_eq domain_right hi

/-! ## 3. Schur's bound -/

theorem sq_lintegral_le {B G : ℍ → ℝ≥0∞} (hB : Measurable B) (hG : Measurable G) :
    (∫⁻ w, B w * G w) ^ 2 ≤ (∫⁻ w, B w) * ∫⁻ w, B w * G w ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ((volume : Measure ℍ).withDensity B) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := G) aemeasurable_const hG.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hB hG,
    lintegral_withDensity_eq_lintegral_mul _ hB (hG.pow_const _), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  calc (∫⁻ w, B w * G w) ^ 2 ≤ ((∫⁻ w, B w) ^ (1 / 2 : ℝ) * (∫⁻ w, B w * G w ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        simpa using h
    _ = (∫⁻ w, B w) * ∫⁻ w, B w * G w ^ 2 := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- **Schur's bound on the tile.** -/
theorem schur {B : ℍ × ℍ → ℝ≥0∞} (hB : Measurable B) (hinv : ∀ (g : W) p, B (g • p) = B p)
    (hsymm : ∀ z w, B (z, w) = B (w, z)) {C : ℝ≥0∞} (hC : ∀ z, ∫⁻ w, B (z, w) ≤ C) {G : ℍ → ℝ≥0∞}
    (hG : Measurable G) (hGi : ∀ (g : W) z, G (g • z) = G z) :
    ∫⁻ z in tile, (∫⁻ w, B (z, w) * G w) ^ 2 ≤ C ^ 2 * ∫⁻ z in tile, G z ^ 2 := by
  calc ∫⁻ z in tile, (∫⁻ w, B (z, w) * G w) ^ 2
      ≤ ∫⁻ z in tile, C * ∫⁻ w, B (z, w) * G w ^ 2 := by
        refine lintegral_mono fun z => ?_
        refine (sq_lintegral_le (B := fun w => B (z, w)) (hB.comp measurable_prodMk_left) hG).trans ?_
        gcongr
        exact hC z
    _ = C * ∫⁻ z in tile, ∫⁻ w, B (z, w) * G w ^ 2 := by
        rw [lintegral_const_mul]
        exact ((hB.mul ((hG.comp measurable_snd).pow_const 2))).lintegral_prod_right'
    _ = C * ∫⁻ z in tile, ∫⁻ w, B (w, z) * G z ^ 2 := by
        congr 1
        refine fold_lintegral (Φ := fun p => B p * G p.2 ^ 2) (hB.mul ((hG.comp measurable_snd).pow_const 2)) ?_
        intro g p
        rw [hinv]
        congr 2
        exact hGi g p.2
    _ ≤ C * ∫⁻ z in tile, C * G z ^ 2 := by
        gcongr with z
        rw [lintegral_mul_const (f := fun w => B (w, z)) _ (hB.comp measurable_prodMk_right)]
        gcongr
        simp only [fun w => hsymm w z]
        exact hC z
    _ = C ^ 2 * ∫⁻ z in tile, G z ^ 2 := by
        rw [lintegral_const_mul _ (hG.pow_const 2), ← mul_assoc, sq]

/-! ## 4. Local bounds -/

/-- The integral of an invariant function over a compact set is at most a finite multiple of its integral over the
tile. -/
theorem local_sq {K : Set ℍ} (hK : IsCompact K) : ∃ N : ℕ, ∀ G : ℍ → ℝ≥0∞, Measurable G →
    (∀ (g : W) z, G (g • z) = G z) → ∫⁻ z in K, G z ≤ N * ∫⁻ z in tile, G z := by
  classical
  have hfin := finite_meet hK hK
  refine ⟨hfin.toFinset.card, fun G hG hGi => ?_⟩
  have hKm := hK.measurableSet
  calc ∫⁻ z in K, G z = ∑' g : W, ∫⁻ z in tile, (K.indicator 1 (g⁻¹ • z)) * G z := by
        rw [← lintegral_indicator hKm, isFundamentalDomain_tile.lintegral_eq_tsum']
        refine tsum_congr fun g => lintegral_congr fun z => ?_
        by_cases h : g⁻¹ • z ∈ K
        · rw [indicator_of_mem h, indicator_of_mem h, hGi]; simp
        · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    _ = ∫⁻ z in tile, ∑' g : W, (K.indicator 1 (g⁻¹ • z)) * G z := by
        rw [lintegral_tsum]
        intro g
        exact (((measurable_one.indicator hKm).comp (measurable_const_smul g⁻¹)).mul hG).aemeasurable
    _ ≤ ∫⁻ z in tile, hfin.toFinset.card * G z := by
        refine lintegral_mono fun z => ?_
        rw [ENNReal.tsum_mul_right]
        gcongr
        by_cases h : ∃ a : W, a⁻¹ • z ∈ K
        · obtain ⟨a, ha⟩ := h
          have hs : ∀ g : W, g ∉ hfin.toFinset.image (fun b => a * b⁻¹) →
              K.indicator (1 : ℍ → ℝ≥0∞) (g⁻¹ • z) = 0 := by
            intro g hg
            refine indicator_of_notMem (fun hgK => hg ?_) _
            refine Finset.mem_image.2 ⟨g⁻¹ * a, ?_, by group⟩
            rw [Set.Finite.mem_toFinset]
            exact ⟨a⁻¹ • z, ha, by rwa [smul_smul, mul_assoc, mul_inv_cancel, mul_one]⟩
          rw [tsum_eq_sum (s := hfin.toFinset.image fun b => a * b⁻¹) fun g hg => hs g hg]
          calc ∑ g ∈ hfin.toFinset.image (fun b => a * b⁻¹), K.indicator (1 : ℍ → ℝ≥0∞) (g⁻¹ • z)
              ≤ ∑ g ∈ hfin.toFinset.image (fun b => a * b⁻¹), 1 := by
                refine Finset.sum_le_sum fun g _ => ?_
                exact indicator_le_self' (fun _ _ => zero_le_one) _
            _ ≤ hfin.toFinset.card := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast Finset.card_image_le
        · push Not at h
          simp only [indicator_of_notMem (h _), tsum_zero]
          exact bot_le
    _ = hfin.toFinset.card * ∫⁻ z in tile, G z := lintegral_const_mul _ hG

end RH.BilliardBound
