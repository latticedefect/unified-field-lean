import Vendor.Whole.Dec21.BilliardBound.HeckeReindex
import Vendor.Whole.Dec21.BilliardBound.HeckeOperator

/-!
# The Hecke operators are symmetric on the table

* `heckeOp_symm`: `∫_tile (T_p F) Ḡ dμ = ∫_tile F (T_p G)‾ dμ` for odd `F`, `G` square-integrable on the tile.
  Each term `∫_tile F(α_k z) Ḡ(z)` is, after `w = α_k z`, an integral over `ℍ` (`setIntegral_eq_psiK`). Unfolded over the
  copies `g · tile` it is `∫_tile F(u) ∑_g χ(g) Ḡ(α_k⁻¹ g u)` over the `g` with `α_k⁻¹ g u` in the tile, and summed over
  `k` that is `∫_tile F(u) ∑_{k'} Ḡ(α_{k'} u)` at almost every `u` (`coset_sum`).
* `Hop_symm`, `Hop_isSymmetric`: so `T_p` is a symmetric operator on `L²(tile)`.

On the proof path: the Hecke eigenvalues of `RH.BilliardBound.exists_hecke_wave` are real.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Filter

open scoped ENNReal ComplexConjugate MatrixGroups

variable (p : ℕ) [hp : Fact p.Prime]

/-- `α_k` in `GL₂(ℝ)`. -/
noncomputable def agk (k : ℕ) : GL (Fin 2) ℝ := ngl (rmat p k) (rmat_det_ne p k)

theorem agk_smul {k : ℕ} (hk : k ∈ Finset.range (p + 1)) (z : ℍ) : agk p k • z = rgen p k z := by
  rw [agk, ← nact_eq, nact_rmat p hk]

theorem continuous_rgen {k : ℕ} (hk : k ∈ Finset.range (p + 1)) : Continuous (rgen p k) := by
  have e : rgen p k = fun z => agk p k • z := funext fun z => (agk_smul p hk z).symm
  rw [e]; exact continuous_const_smul _

/-- `α_k⁻¹` is the adjugate. -/
theorem adj_act {k : ℕ} (w : ℍ) : nact (rmat p k).adjugate w = (agk p k)⁻¹ • w := by
  have h := nact_adj (rmat_det_ne p k) w
  rw [nact_eq (rmat_det_ne p k)] at h
  rw [eq_inv_smul_iff]
  exact h

theorem sq_rgen_le {F : ℍ → ℂ} (hF : Odd F) (hFm : Measurable F) {k : ℕ} (hk : k ∈ Finset.range (p + 1)) :
    ∫⁻ z in tile, ‖F (rgen p k z)‖ₑ ^ 2 ≤ ((p ^ 4 : ℕ) : ℝ≥0∞) * ∫⁻ z in tile, ‖F z‖ₑ ^ 2 := by
  have h := lintegral_comp_le (rmat p k) hp.out.pos (rmat_det p k) (agk p k) (ngl_val _ _)
    (G := fun z => ‖F z‖ₑ ^ 2) (hFm.enorm.pow_const 2) fun g z => by rw [hF.enorm]
  simpa only [agk_smul p hk] using h

theorem lintegral_mul_le_sq {f g : ℍ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict tile)) :
    ∫⁻ z in tile, ‖f z‖ₑ * ‖g z‖ₑ ≤ (∫⁻ z in tile, ‖f z‖ₑ ^ 2) + ∫⁻ z in tile, ‖g z‖ₑ ^ 2 := by
  calc ∫⁻ z in tile, ‖f z‖ₑ * ‖g z‖ₑ ≤ ∫⁻ z in tile, (‖f z‖ₑ ^ 2 + ‖g z‖ₑ ^ 2) :=
        lintegral_mono fun z => mul_le_sq_add _ _
    _ = _ := lintegral_add_left' (hf.enorm.pow_const 2) _

theorem integrableOn_mul_sq {f g : ℍ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict tile))
    (hg : AEStronglyMeasurable g (volume.restrict tile)) (hf2 : ∫⁻ z in tile, ‖f z‖ₑ ^ 2 ≠ ⊤)
    (hg2 : ∫⁻ z in tile, ‖g z‖ₑ ^ 2 ≠ ⊤) : IntegrableOn (fun z => f z * g z) tile volume := by
  refine ⟨hf.mul hg, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [enorm_mul]
  exact (lintegral_mul_le_sq hf).trans_lt (ENNReal.add_lt_top.2 ⟨hf2.lt_top, hg2.lt_top⟩)

/-! ## 1. One coset -/

/-- The integrand on `ℍ` of `∫_tile F(α_k z) Ḡ(z)` after `w = α_k z`. -/
noncomputable def psiK (F G : ℍ → ℂ) (k : ℕ) (w : ℍ) : ℂ :=
  {w : ℍ | nact (rmat p k).adjugate w ∈ tile}.indicator
    (fun w => F w * conj (G (nact (rmat p k).adjugate w))) w

theorem measurableSet_adj (k : ℕ) : MeasurableSet {w : ℍ | nact (rmat p k).adjugate w ∈ tile} :=
  (continuous_nact _).measurable measurableSet_tile

theorem measurable_psiK {F G : ℍ → ℂ} (hFm : Measurable F) (hGm : Measurable G) (k : ℕ) :
    Measurable (psiK p F G k) :=
  (hFm.mul (Complex.continuous_conj.measurable.comp (hGm.comp (continuous_nact _).measurable))).indicator
    (measurableSet_adj p k)

theorem preimage_adj {k : ℕ} (hk : k ∈ Finset.range (p + 1)) :
    (fun z : ℍ => agk p k • z) ⁻¹' {w : ℍ | nact (rmat p k).adjugate w ∈ tile} = tile := by
  ext z
  simp only [mem_preimage, mem_ofPred_eq]
  rw [agk_smul p hk, ← nact_rmat p hk, nact_adj' (rmat_det_ne p k)]

/-- **After `w = α_k z`.** -/
theorem setIntegral_eq_psiK (F G : ℍ → ℂ) {k : ℕ} (hk : k ∈ Finset.range (p + 1)) :
    ∫ z in tile, F (rgen p k z) * conj (G z) = ∫ w, psiK p F G k w := by
  have hmp := measurePreserving_smul (agk p k) (volume : Measure ℍ)
  have hemb : MeasurableEmbedding fun z : ℍ => agk p k • z := (MeasurableEquiv.smul (agk p k)).measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb (fun w => F w * conj (G (nact (rmat p k).adjugate w)))
    {w : ℍ | nact (rmat p k).adjugate w ∈ tile}
  rw [preimage_adj p hk] at h
  unfold psiK
  rw [integral_indicator (measurableSet_adj p k), ← h]
  refine setIntegral_congr_fun measurableSet_tile fun z _ => ?_
  simp only [agk_smul p hk, ← nact_rmat p hk, nact_adj' (rmat_det_ne p k)]

theorem lintegral_psiK (F G : ℍ → ℂ) {k : ℕ} (hk : k ∈ Finset.range (p + 1)) :
    ∫⁻ w, ‖psiK p F G k w‖ₑ = ∫⁻ z in tile, ‖F (rgen p k z)‖ₑ * ‖G z‖ₑ := by
  have hmp := measurePreserving_smul (agk p k) (volume : Measure ℍ)
  have hemb : MeasurableEmbedding fun z : ℍ => agk p k • z := (MeasurableEquiv.smul (agk p k)).measurableEmbedding
  have h := hmp.setLIntegral_comp_preimage_emb hemb (fun w => ‖F w‖ₑ * ‖G (nact (rmat p k).adjugate w)‖ₑ)
    {w : ℍ | nact (rmat p k).adjugate w ∈ tile}
  rw [preimage_adj p hk] at h
  unfold psiK
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator (measurableSet_adj p k)]
  simp_rw [enorm_mul, RCLike.enorm_conj]
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_tile fun z _ => ?_
  simp only [agk_smul p hk, ← nact_rmat p hk, nact_adj' (rmat_det_ne p k)]

/-! ## 2. The symmetry -/

/-- **`T_p` is symmetric**: `∫_tile (T_p F) Ḡ dμ = ∫_tile F (T_p G)‾ dμ` for odd square-integrable `F`, `G`. -/
theorem heckeOp_symm {F G : ℍ → ℂ} (hF : Odd F) (hG : Odd G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : ∫⁻ z in tile, ‖F z‖ₑ ^ 2 ≠ ⊤) (hG2 : ∫⁻ z in tile, ‖G z‖ₑ ^ 2 ≠ ⊤) :
    ∫ z in tile, heckeOp p F z * conj (G z) = ∫ z in tile, F z * conj (heckeOp p G z) := by
  classical
  set R := Finset.range (p + 1) with hR
  have hFk : ∀ k ∈ R, ∫⁻ z in tile, ‖F (rgen p k z)‖ₑ ^ 2 ≠ ⊤ := fun k hk =>
    ne_top_of_le_ne_top (by finiteness) (sq_rgen_le p hF hFm hk)
  have hmFk : ∀ k ∈ R, AEStronglyMeasurable (fun z => F (rgen p k z)) (volume.restrict tile) := fun k hk =>
    (hFm.comp (continuous_rgen p hk).measurable).aestronglyMeasurable
  have hmG : AEStronglyMeasurable (fun z => conj (G z)) (volume.restrict tile) :=
    (Complex.continuous_conj.measurable.comp hGm).aestronglyMeasurable
  have hG2' : ∫⁻ z in tile, ‖conj (G z)‖ₑ ^ 2 ≠ ⊤ := by simpa only [RCLike.enorm_conj] using hG2
  have hlhs : ∀ k ∈ R, IntegrableOn (fun z => F (rgen p k z) * conj (G z)) tile volume := fun k hk =>
    integrableOn_mul_sq (hmFk k hk) hmG (hFk k hk) hG2'
  have hint : ∀ k ∈ R, Integrable (psiK p F G k) volume := by
    intro k hk
    refine ⟨(measurable_psiK p hFm hGm k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_psiK p F G hk]
    exact (lintegral_mul_le_sq (hmFk k hk)).trans_lt (ENNReal.add_lt_top.2 ⟨(hFk k hk).lt_top, hG2.lt_top⟩)
  set Ψ : ℍ → ℂ := fun w => ∑ k ∈ R, psiK p F G k w with hΨdef
  have hΨ : Integrable Ψ volume := integrable_finset_sum _ hint
  have hΨm : Measurable Ψ := Finset.measurable_sum _ fun k _ => measurable_psiK p hFm hGm k
  -- the left side is one integral over `ℍ`
  have e1 : ∫ z in tile, heckeOp p F z * conj (G z) = ∫ w, Ψ w := by
    simp_rw [heckeOp_eq_sum, Finset.sum_mul]
    rw [integral_finset_sum _ hlhs, hΨdef, integral_finset_sum _ hint]
    exact Finset.sum_congr rfl fun k hk => setIntegral_eq_psiK p F G hk
  -- unfolded over the copies of the tile
  have e2 : ∫ w, Ψ w = ∑' g : W, ∫ u in tile, Ψ (g • u) := by
    rw [isFundamentalDomain_tile.integral_eq_tsum' Ψ hΨ]
    exact (Equiv.inv W).tsum_eq (fun g => ∫ u in tile, Ψ (g • u))
  have e3 : ∑' g : W, ∫ u in tile, Ψ (g • u) = ∫ u in tile, ∑' g : W, Ψ (g • u) := by
    refine (integral_tsum (fun g => (hΨm.comp (measurable_const_smul g)).aestronglyMeasurable) ?_).symm
    have h := isFundamentalDomain_tile.lintegral_eq_tsum'' (fun w => ‖Ψ w‖ₑ)
    show ∑' g : W, ∫⁻ u in tile, ‖Ψ (g • u)‖ₑ ≠ ⊤
    rw [← h]
    exact (hasFiniteIntegral_iff_enorm.1 hΨ.2).ne
  -- almost every point of the tile sees every coset
  have hcov : ∀ k ∈ R, ∀ᵐ u ∂(volume : Measure ℍ), ∃ h : W, h • rgen p k u ∈ tile := by
    intro k hk
    have h := (measurePreserving_smul (agk p k) (volume : Measure ℍ)).quasiMeasurePreserving.ae
      isFundamentalDomain_tile.ae_covers
    filter_upwards [h] with u hu
    simpa only [agk_smul p hk] using hu
  have hcov' : ∀ᵐ u ∂(volume : Measure ℍ), ∀ k ∈ R, ∃ h : W, h • rgen p k u ∈ tile := by
    have := ae_all_iff.2 fun k : ℕ => (show ∀ᵐ u ∂(volume : Measure ℍ), k ∈ R → ∃ h : W, h • rgen p k u ∈ tile by
      by_cases hk : k ∈ R
      · filter_upwards [hcov k hk] with u hu using fun _ => hu
      · exact ae_of_all _ fun u h => absurd h hk)
    filter_upwards [this] with u hu k hk using hu k hk
  have e4 : ∀ᵐ u ∂(volume.restrict tile), ∑' g : W, Ψ (g • u) = F u * conj (heckeOp p G u) := by
    filter_upwards [ae_restrict_of_ae hcov', ae_restrict_mem measurableSet_tile] with u hu hut
    -- the finite sets of `g` with `α_k⁻¹ g u` in the tile
    have hfin : ∀ k ∈ R, ∃ s : Finset W, ∀ g : W, nact (rmat p k).adjugate (g • u) ∈ tile → g ∈ s := by
      intro k hk
      obtain ⟨s, -, hs⟩ := card_meet (rmat p k) hp.out.pos (rmat_det p k) (agk p k) (ngl_val _ _) u
      refine ⟨s.image (·⁻¹), fun g hg => Finset.mem_image.2 ⟨g⁻¹, hs _ ?_, inv_inv g⟩⟩
      rw [inv_inv, ← adj_act]
      exact hg
    choose! s hs using hfin
    set S : ℕ → Finset W := fun k => (s k).filter fun g => nact (rmat p k).adjugate (g • u) ∈ tile with hSdef
    have hS : ∀ k ∈ R, ∀ g : W, g ∈ S k ↔ nact (rmat p k).adjugate (g • u) ∈ tile := fun k hk g =>
      ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hs k hk g h, h⟩⟩
    have hval : ∀ k ∈ R, ∀ g : W, psiK p F G k (g • u) =
        if g ∈ S k then (chi g : ℂ) * F u * conj (G (nact (rmat p k).adjugate (g • u))) else 0 := by
      intro k hk g
      unfold psiK
      by_cases h : g ∈ S k
      · rw [if_pos h, indicator_of_mem (show g • u ∈ {w : ℍ | nact (rmat p k).adjugate w ∈ tile} from
          (hS k hk g).1 h), hF]
      · rw [if_neg h, indicator_of_notMem (show g • u ∉ {w : ℍ | nact (rmat p k).adjugate w ∈ tile} from
          fun h' => h ((hS k hk g).2 h'))]
    set T : Finset W := R.biUnion S with hT
    have hsupp : ∀ g ∉ T, Ψ (g • u) = 0 := by
      intro g hg
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hval k hk g, if_neg fun h => hg (Finset.mem_biUnion.2 ⟨k, hk, h⟩)]
    rw [tsum_eq_sum (s := T) hsupp, hΨdef]
    simp only
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ R, ∑ g ∈ T, psiK p F G k (g • u) =
        F u * ∑ g ∈ S k, (chi g : ℂ) * conj (G (nact (rmat p k).adjugate (g • u))) := by
      intro k hk
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_biUnion_of_mem S hk)]
      · refine Finset.sum_congr rfl fun g hg => ?_
        rw [hval k hk g, if_pos hg]
        ring
      · intro g _ hg
        rw [hval k hk g, if_neg hg]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, coset_sum p hG hu S hS, heckeOp_eq_sum, map_sum]
  rw [e1, e2, e3]
  exact integral_congr_ae e4

/-- **`T_p` is a symmetric operator on the square-integrable functions of the table.** -/
theorem Hop_symm (f g : H) : inner ℂ (Hop p f) g = inner ℂ f (Hop p g) := by
  rw [inner_eq _ _ (Hop_ae p f) (coe_ae_E g), inner_eq _ _ (coe_ae_E f) (Hop_ae p g)]
  exact (heckeOp_symm p (odd_E g) (odd_E f) (measurable_E g) (measurable_E f)
    (by rw [sq_E]; finiteness) (by rw [sq_E]; finiteness)).symm

theorem Hop_isSymmetric : (Hop p : H →ₗ[ℂ] H).IsSymmetric := fun f g => Hop_symm p f g

end RH.BilliardBound
