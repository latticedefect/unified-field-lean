import Vendor.Whole.Dec21.BilliardBound.HeckeWave
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The Hecke tower of Hartnoll–Yang's wave is bounded by the vacuum's

* `card_cosets`: at almost every point `u`, the pairs `(k, g)` with `α_k⁻¹ g u` in the tile number exactly `p + 1` (the
  bijection of `RH.BilliardBound.coset_sum`, counted).
* `lintegral_hecke_inv`: for `G ≥ 0` invariant under `W`, `∑_k ∫_tile G(α_k z) dμ = (p + 1) ∫_tile G dμ`: the `p + 1` cosets
  cover the table `p + 1` times.
* `lintegral_hecke_sq_le`, `norm_Hop_le`: so `‖T_p F‖ ≤ (p + 1)‖F‖` on the square-integrable odd functions of the table
  (Cauchy–Schwarz over the `p + 1` cosets), the sharp norm of `T_p`.
* `exists_hecke_wave_bound`: the Hecke wave of `exists_hecke_wave` has `|λ_p| ≤ p + 1` at every prime (Hecke's trivial
  bound, `|α_p| ≤ √p` for the Satake parameters).
* `abs_heckePow_le_vacuum`: if `|λ| ≤ q + 1`, then Hecke's recursion `a_k = RH.BoostRotation.heckePow q λ k` obeys
  `|a_k| ≤ 1 + q + ⋯ + q^k`, the vacuum's tower `√q^k B_k(η)` at the rapidity `η = ½ log q`: below `2√q` the tower is the
  rotation `√q^k χ_k(θ)`, above it the boost `√q^k B_k(η')` with `η' ≤ η`.
* `wave_tower_le_vacuum`: so the wave's Hecke tower at every prime is at most the vacuum's: `|a_k| ≤ 1 + p + ⋯ + p^k`.

On the proof path: `RH.Glue.wave_adelic` and `RH.BilliardBound.unterberger84_iff` need the wave's tower at `p` to be a
rotation, `|a_k| ≤ (k + 1)√p^k`. This bounds it unconditionally by the vacuum, `|a_k| ≤ (k + 1)p^k`: the wave never outruns
the vacuum.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Filter

open scoped ENNReal MatrixGroups

/-! ## 1. Each point sees `p + 1` cosets -/

section Count

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The coset count at a point**: the pairs `(k, g)`, `k ≤ p`, with `α_k⁻¹ g u` in the tile number `p + 1`. -/
theorem card_cosets {u : ℍ} (hu : ∀ k ∈ Finset.range (p + 1), ∃ h : W, h • rgen p k u ∈ tile)
    (S : ℕ → Finset W)
    (hS : ∀ k ∈ Finset.range (p + 1), ∀ g : W, g ∈ S k ↔ nact (rmat p k).adjugate (g • u) ∈ tile) :
    ∑ k ∈ Finset.range (p + 1), (S k).card = p + 1 := by
  have key : ((Finset.range (p + 1)).sigma S).card = (Finset.range (p + 1)).card := by
    refine Finset.card_bij (fun x _ => cidx p x.1 x.2) (fun x _ => cidx_mem p x.1 x.2) ?_ ?_
    · -- injective
      rintro ⟨k1, g1⟩ hx ⟨k2, g2⟩ hy hxy
      obtain ⟨hk1, hg1⟩ := Finset.mem_sigma.1 hx
      obtain ⟨hk2, hg2⟩ := Finset.mem_sigma.1 hy
      simp only at hxy hk1 hk2 hg1 hg2
      have h1 := (hS k1 hk1 g1).1 hg1
      have h2 := (hS k2 hk2 g2).1 hg2
      rw [cmat_act] at h1 h2
      rw [← hxy] at h2
      have hw : wel (cB p k2 g2) = wel (cB p k1 g1) := by
        have := eq_one_of_mem_tile h1 (g := wel (cB p k2 g2) * (wel (cB p k1 g1))⁻¹)
          (by rwa [mul_smul, inv_smul_smul])
        exact mul_inv_eq_one.1 this
      have hB := rho_eq_rho (congrArg Subtype.val hw).symm
      have hc : cmat p k2 g2 = cmat p k1 g1 ∨ cmat p k2 g2 = -cmat p k1 g1 := by
        rw [cmat_eq p k2 g2, cmat_eq p k1 g1, ← hxy]
        rcases hB with h | h <;> rw [h] <;> simp
      have hadj : (adjU (rep g2)).val * rmat p k2 = (adjU (rep g1)).val * rmat p k1 ∨
          (adjU (rep g2)).val * rmat p k2 = (-adjU (rep g1)).val * rmat p k1 := by
        rw [← adj_cmat, ← adj_cmat]
        rcases hc with h | h
        · left; rw [h]
        · right; rw [h, adj_neg, adj_cmat, Units.val_neg, neg_mul]
      have hk : k2 = k1 ∧ (adjU (rep g2) = adjU (rep g1) ∨ adjU (rep g2) = -adjU (rep g1)) := by
        rcases hadj with h | h
        · obtain ⟨a, b⟩ := hnf_unique p hk2 hk1 h; exact ⟨a, Or.inl b⟩
        · obtain ⟨a, b⟩ := hnf_unique p hk2 hk1 h; exact ⟨a, Or.inr b⟩
      have hrep : rep g2 = rep g1 ∨ rep g2 = -rep g1 := by
        rcases hk.2 with h | h
        · left
          apply Units.ext
          have := congrArg (fun A : GL (Fin 2) ℤ => A.val.adjugate) h
          simpa only [adjU_val, adj_adj] using this
        · right
          apply Units.ext
          have := congrArg (fun A : GL (Fin 2) ℤ => A.val.adjugate) h
          simpa only [adjU_val, adj_adj, Units.val_neg, adj_neg] using this
      have hg : g2 = g1 := eq_of_rep hrep
      subst hg
      rw [hk.1]
    · -- onto
      intro k' hk'
      obtain ⟨h, hh⟩ := hu k' hk'
      set M : Matrix (Fin 2) (Fin 2) ℤ := (rep h).val * rmat p k' with hM
      have hMdet : M.adjugate.det = p ∨ M.adjugate.det = -p := by
        rw [det_adj, hM, Matrix.det_mul, rmat_det]
        rcases det_cases (rep h) with e | e <;> rw [e] <;> simp
      obtain ⟨C, k, hk, hC⟩ := hnf_exists p _ hMdet
      have hM2 : M = (rmat p k).adjugate * (adjU C).val := by
        rw [← adj_adj M, hC, Matrix.adjugate_mul_distrib, adjU_val]
      set g : W := wel (adjU C) with hg
      have hmem : nact (rmat p k).adjugate (g • u) ∈ tile := by
        rw [hg, wel_smul, ← nact_unit, ← nact_mul (adj_rmat_det_ne p k) (unit_det_ne _), ← hM2, hM,
          nact_mul (unit_det_ne _) (rmat_det_ne p k'), nact_rmat p hk', nact_unit, rep_smul]
        exact hh
      refine ⟨⟨k, g⟩, Finset.mem_sigma.2 ⟨hk, (hS k hk g).2 hmem⟩, ?_⟩
      simp only
      have hrg : rep g = adjU C ∨ rep g = -adjU C := rho_eq_rho (by rw [rho_rep]; rfl)
      have hcm : cmat p k g = (rep h).val * rmat p k' ∨ cmat p k g = (-rep h).val * rmat p k' := by
        rw [cmat]
        rcases hrg with e | e
        · left; rw [e, ← hM2]
        · right; rw [e, Units.val_neg, Matrix.mul_neg, ← hM2, hM, Units.val_neg, neg_mul]
      rcases hcm with e | e
      · rw [cmat_eq] at e; exact (hnf_unique p (cidx_mem p k g) hk' e).1
      · rw [cmat_eq] at e; exact (hnf_unique p (cidx_mem p k g) hk' e).1
  rw [Finset.card_sigma, Finset.card_range] at key
  exact key

/-! ## 2. The cosets cover the table `p + 1` times -/

/-- **`∑_k ∫_tile G(α_k z) dμ = (p + 1) ∫_tile G dμ`** for `G ≥ 0` measurable and invariant under `W`. -/
theorem lintegral_hecke_inv {G : ℍ → ℝ≥0∞} (hGm : Measurable G) (hG : ∀ (g : W) (z : ℍ), G (g • z) = G z) :
    ∑ k ∈ Finset.range (p + 1), ∫⁻ z in tile, G (rgen p k z) = ((p + 1 : ℕ) : ℝ≥0∞) * ∫⁻ z in tile, G z := by
  classical
  set R := Finset.range (p + 1) with hR
  set A : ℕ → Set ℍ := fun k => {w : ℍ | nact (rmat p k).adjugate w ∈ tile} with hA
  -- one coset: after `w = α_k z`
  have e1 : ∀ k ∈ R, ∫⁻ z in tile, G (rgen p k z) = ∫⁻ w, (A k).indicator G w := by
    intro k hk
    have hmp := measurePreserving_smul (agk p k) (volume : Measure ℍ)
    have hemb : MeasurableEmbedding fun z : ℍ => agk p k • z :=
      (MeasurableEquiv.smul (agk p k)).measurableEmbedding
    have h := hmp.setLIntegral_comp_preimage_emb hemb G (A k)
    rw [preimage_adj p hk] at h
    rw [lintegral_indicator (measurableSet_adj p k), ← h]
    exact setLIntegral_congr_fun measurableSet_tile fun z _ => by rw [agk_smul p hk]
  set Φ : ℍ → ℝ≥0∞ := fun w => ∑ k ∈ R, (A k).indicator G w with hΦ
  have hΦm : Measurable Φ := Finset.measurable_sum _ fun k _ => hGm.indicator (measurableSet_adj p k)
  have e2 : ∑ k ∈ R, ∫⁻ z in tile, G (rgen p k z) = ∫⁻ w, Φ w := by
    rw [Finset.sum_congr rfl e1, hΦ, lintegral_finsetSum _ fun k _ => hGm.indicator (measurableSet_adj p k)]
  -- unfolded over the copies of the tile
  have e3 : ∫⁻ w, Φ w = ∫⁻ u in tile, ∑' g : W, Φ (g • u) := by
    rw [isFundamentalDomain_tile.lintegral_eq_tsum'' Φ]
    exact (lintegral_tsum (f := fun (g : W) (u : ℍ) => Φ (g • u)) fun g =>
      (hΦm.comp (measurable_const_smul g)).aemeasurable).symm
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
  have e4 : ∀ᵐ u ∂(volume.restrict tile), ∑' g : W, Φ (g • u) = ((p + 1 : ℕ) : ℝ≥0∞) * G u := by
    filter_upwards [ae_restrict_of_ae hcov'] with u hu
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
    have hval : ∀ g : W, Φ (g • u) = ∑ k ∈ R, if g ∈ S k then G u else 0 := by
      intro g
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases h : g ∈ S k
      · rw [if_pos h, indicator_of_mem (show g • u ∈ A k from (hS k hk g).1 h), hG]
      · rw [if_neg h, indicator_of_notMem (show g • u ∉ A k from fun h' => h ((hS k hk g).2 h'))]
    set T : Finset W := R.biUnion S with hT
    have hsupp : ∀ g ∉ T, Φ (g • u) = 0 := by
      intro g hg
      rw [hval g]
      exact Finset.sum_eq_zero fun k hk => if_neg fun h => hg (Finset.mem_biUnion.2 ⟨k, hk, h⟩)
    rw [tsum_eq_sum (s := T) hsupp]
    simp_rw [hval]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ R, ∑ g ∈ T, (if g ∈ S k then G u else 0) = ((S k).card : ℝ≥0∞) * G u := by
      intro k hk
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem S hk), Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Nat.cast_sum, card_cosets p hu S hS]
  rw [e2, e3, lintegral_congr_ae e4, lintegral_const_mul _ hGm]

/-! ## 3. The sharp norm of `T_p` -/

/-- **Cauchy–Schwarz over the cosets**: `∫_tile |T_p F|² ≤ (p + 1)² ∫_tile |F|²` for odd measurable `F`. -/
theorem lintegral_hecke_sq_le {F : ℍ → ℂ} (hF : Odd F) (hFm : Measurable F) :
    ∫⁻ z in tile, ‖heckeOp p F z‖ₑ ^ 2 ≤ ((p + 1 : ℕ) : ℝ≥0∞) ^ 2 * ∫⁻ z in tile, ‖F z‖ₑ ^ 2 := by
  set R := Finset.range (p + 1)
  have hpt : ∀ z, ‖heckeOp p F z‖ₑ ^ 2 ≤ ((p + 1 : ℕ) : ℝ≥0∞) * ∑ k ∈ R, ‖F (rgen p k z)‖ₑ ^ 2 := by
    intro z
    rw [heckeOp_eq_sum]
    have h1 : ‖∑ k ∈ R, F (rgen p k z)‖ ^ 2 ≤ (R.card : ℝ) * ∑ k ∈ R, ‖F (rgen p k z)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq)
    rw [Finset.card_range] at h1
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)] at h2
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact h2
  have hinv := lintegral_hecke_inv p (G := fun z => ‖F z‖ₑ ^ 2) (hFm.enorm.pow_const 2)
    (fun g z => by simp only [hF.enorm])
  calc ∫⁻ z in tile, ‖heckeOp p F z‖ₑ ^ 2
      ≤ ∫⁻ z in tile, ((p + 1 : ℕ) : ℝ≥0∞) * ∑ k ∈ R, ‖F (rgen p k z)‖ₑ ^ 2 := lintegral_mono hpt
    _ = ((p + 1 : ℕ) : ℝ≥0∞) * ∑ k ∈ R, ∫⁻ z in tile, ‖F (rgen p k z)‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum' (f := fun k z => ‖F (rgen p k z)‖ₑ ^ 2) _
          fun k hk => ((hFm.comp (continuous_rgen p hk).measurable).enorm.pow_const 2).aemeasurable]
    _ = ((p + 1 : ℕ) : ℝ≥0∞) ^ 2 * ∫⁻ z in tile, ‖F z‖ₑ ^ 2 := by
        rw [hinv, ← mul_assoc, sq]

/-- **`‖T_p‖ ≤ p + 1`** on the square-integrable functions of the table. -/
theorem norm_Hop_le (f : H) : ‖Hop p f‖ ≤ (p + 1) * ‖f‖ := by
  have h0 : ‖Hop p f‖ₑ ^ 2 ≤ (((p + 1 : ℕ) : ℝ≥0∞) * ‖f‖ₑ) ^ 2 := by
    have e : ‖Hop p f‖ₑ ^ 2 = ∫⁻ z in tile, ‖heckeOp p (E f) z‖ₑ ^ 2 := by
      rw [Lp.enorm_def, eLpNorm_sq]
      exact lintegral_congr_ae ((Hop_ae p f).mono fun z hz => by simp only [hz])
    rw [e, mul_pow, ← sq_E f]
    exact lintegral_hecke_sq_le p (odd_E f) (measurable_E f)
  have h1 : ‖Hop p f‖ₑ ≤ ((p + 1 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h0
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [toReal_enorm, ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_natCast] at h2
  push_cast at h2
  exact h2

end Count

/-! ## 4. The wave's eigenvalues -/

/-- **A Hecke eigenfunction with eigenvalues at most `p + 1`**: `exists_hecke_eigenfunction` with the norm of `T_p`. -/
theorem exists_hecke_eigenfunction_bound : ∃ (g : H) (ν : ℂ) (lam : ℕ → ℂ), (∃ z ∈ tile, psi g z ≠ 0) ∧
    (∀ z : ℍ, Lh (psi g) z = ν * psi g z) ∧
    (∀ (p : ℕ) [Fact p.Prime] (z : ℍ), heckeOp p (fun w : ℍ => psi g w) z = lam p * psi g z) ∧
    (∀ (p : ℕ) [Fact p.Prime], (lam p).im = 0) ∧ ∀ (p : ℕ) [Fact p.Prime], ‖lam p‖ ≤ p + 1 := by
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ : ℂ, Module.End.HasEigenvalue (Pop : Module.End ℂ H) μ ∧ μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact Pop_ne_zero ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero Pop_compact Pop_symm).1 hc)
  let V := Module.End.eigenspace (Pop : Module.End ℂ H) μ
  have hfd : FiniteDimensional ℂ V := ContinuousLinearMap.finite_dimensional_eigenspace Pop_compact μ hμ0
  have hnt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hμ
  have hV : ∀ v : H, v ∈ V ↔ Kop (Kop v) = μ • v := fun v => Module.End.mem_eigenspace_iff
  let T : H →ₗ[ℂ] H := μ⁻¹ • (Lop ∘ₗ (Kop : H →ₗ[ℂ] H))
  have hT : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    rw [hV] at hv ⊢
    show Kop (Kop (μ⁻¹ • Lop (Kop v))) = μ • (μ⁻¹ • Lop (Kop v))
    rw [map_smul, map_smul, Kop_Lop, Kop_Lop, hv, map_smul, map_smul, smul_comm]
  have hH : ∀ (p : {p : ℕ // p.Prime}), ∀ v ∈ V, (HopP p : H →ₗ[ℂ] H) v ∈ V := by
    intro p v hv
    have : Fact p.1.Prime := ⟨p.2⟩
    rw [hV] at hv ⊢
    show Kop (Kop (Hop p.1 v)) = μ • Hop p.1 v
    rw [Kop_Hop, Kop_Hop, hv, map_smul]
  have cTH : ∀ (p : {p : ℕ // p.Prime}) (v : H), T ((HopP p : H →ₗ[ℂ] H) v) = (HopP p : H →ₗ[ℂ] H) (T v) := by
    intro p v
    have : Fact p.1.Prime := ⟨p.2⟩
    show μ⁻¹ • Lop (Kop (Hop p.1 v)) = Hop p.1 (μ⁻¹ • Lop (Kop v))
    rw [Kop_Hop, Lop_Hop, map_smul]
  have cHH : ∀ (p q : {p : ℕ // p.Prime}) (v : H),
      (HopP p : H →ₗ[ℂ] H) ((HopP q : H →ₗ[ℂ] H) v) = (HopP q : H →ₗ[ℂ] H) ((HopP p : H →ₗ[ℂ] H) v) := by
    intro p q v
    have : Fact p.1.Prime := ⟨p.2⟩
    have : Fact q.1.Prime := ⟨q.2⟩
    exact Hop_comm p.1 q.1 v
  let B : Option {p : ℕ // p.Prime} → Module.End ℂ V
    | none => T.restrict hT
    | some p => (HopP p : H →ₗ[ℂ] H).restrict (hH p)
  have hc : ∀ i j, B i ∘ₗ B j = B j ∘ₗ B i := by
    rintro (_ | p) (_ | q)
    · rfl
    · exact restrict_comm _ _ fun v => (cTH q v)
    · exact restrict_comm _ _ fun v => (cTH p v).symm
    · exact restrict_comm _ _ fun v => cHH p q v
  obtain ⟨v, hv0, hcv⟩ := exists_common_eigenvector B hc
  have hv0' : (v : H) ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨ν, hν⟩ := hcv none
  have hLv : μ⁻¹ • Lop (Kop (v : H)) = ν • (v : H) := by
    have h := congrArg Subtype.val hν
    simp only [B, LinearMap.coe_restrict_apply, Submodule.coe_smul] at h
    exact h
  have hKv : Kop (Kop (v : H)) = μ • (v : H) := (hV v).1 v.2
  obtain ⟨-, hrep, hne, hL⟩ := eigen_of_vector hμ0 hv0' hKv hLv
  set g : H := Kop (μ⁻¹ • (v : H)) with hg
  let lam : ℕ → ℂ := fun p => if hp : p.Prime then Classical.choose (hcv (some ⟨p, hp⟩)) else 0
  have hc1 : ∀ (p : ℕ) [Fact p.Prime], Hop p (v : H) = lam p • (v : H) := by
    intro p _
    have hp : p.Prime := Fact.out
    have h := Classical.choose_spec (hcv (some ⟨p, hp⟩))
    have h2 := congrArg Subtype.val h
    simp only [B, LinearMap.coe_restrict_apply, Submodule.coe_smul] at h2
    simp only [lam, dif_pos hp]
    exact h2
  have hreal : ∀ (p : ℕ) [Fact p.Prime], (lam p).im = 0 := by
    intro p _
    have hev : Module.End.HasEigenvalue (Hop p : Module.End ℂ H) (lam p) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (hc1 p), hv0'⟩
    exact Complex.conj_eq_iff_im.1 ((Hop_isSymmetric p).conj_eigenvalue_eq_self hev)
  have hbound : ∀ (p : ℕ) [Fact p.Prime], ‖lam p‖ ≤ p + 1 := by
    intro p _
    have h := norm_Hop_le p (v : H)
    rw [hc1 p, norm_smul] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.2 hv0')
  refine ⟨g, ν, lam, hne, hL, fun p _ z => ?_, hreal, hbound⟩
  have hEv : E (v : H) =ᵐ[volume] fun z : ℍ => psi g z := E_ae (psi_odd g) hrep
  have h1 : heckeOp p (fun w : ℍ => psi g w) =ᵐ[volume.restrict tile] fun z : ℍ => lam p * psi g z := by
    filter_upwards [ae_restrict_of_ae (heckeOp_ae p hEv), Hop_ae p (v : H), Lp.coeFn_smul (lam p) (v : H), hrep]
      with z a b d e
    rw [← a, ← b, hc1 p, d, Pi.smul_apply, e, smul_eq_mul]
  have hodd : Odd fun z : ℍ => lam p * psi g z := fun a z => by
    have h := psi_odd g a z
    simp only at h
    show lam p * psi g (a • z : ℍ) = chi a * (lam p * psi g z)
    rw [h]; ring
  have h2 := (heckeOp_odd (psi_odd g)).ae_eq hodd h1
  exact congrFun (eq_of_ae (continuous_heckeOp p (psi_continuous g)) (continuous_const.mul (psi_continuous g)) h2) z

/-- **Hecke's trivial bound on Hartnoll–Yang's wave**: the wave of `exists_hecke_wave` can be taken with
`|λ_p| ≤ p + 1` at every prime. -/
theorem exists_hecke_wave_bound : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ Walls ψ ∧ IntegrableOn (energy ψ) table ∧
    (∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z) ∧ (∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) ∧
    (∀ z : ℍ, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    s.re = 1 / 2 ∧ 4 * Real.pi ^ 2 - 1 / 4 ≤ s.im ^ 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : ℍ, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧ ∀ p : ℕ, p.Prime → ‖lam p‖ ≤ p + 1 := by
  obtain ⟨g, ν, lam, hne, hL, hH, hreal, hbd⟩ := exists_hecke_eigenfunction_bound
  obtain ⟨s, h⟩ := wave_of_eigen g ν hne hL
  have hprime : ∀ p : ℕ, p.Prime → ∀ z : ℍ,
      psi g (p * z) + ∑ j ∈ Finset.range p, psi g ((z + j) / p) = lam p * psi g z := by
    intro p hp z
    have : Fact p.Prime := ⟨hp⟩
    have h1 := hH p z
    simp only [heckeOp, RH.HeckeTau.coe_up, RH.HeckeTau.coe_down, Int.cast_natCast] at h1
    exact h1
  exact ⟨psi g, s, lam, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, hprime, fun p hp => by have : Fact p.Prime := ⟨hp⟩; exact hreal p,
    fun p hp => by have : Fact p.Prime := ⟨hp⟩; exact hbd p⟩

/-! ## 5. The tower against the vacuum -/

open RH.BoostRotation in
/-- Hecke's recursion is odd or even in `λ` with `k`: `a_k(−λ) = (−1)^k a_k(λ)`. -/
theorem heckePow_neg (q lam : ℝ) (k : ℕ) : heckePow q (-lam) k = (-1) ^ k * heckePow q lam k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckePow]
    | 1, _ => simp [heckePow]
    | k + 2, ih =>
      simp only [heckePow]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

open RH.BoostRotation in
/-- The boost's harmonic grows with the rapidity. -/
theorem boostChar_mono (k : ℕ) {η η' : ℝ} (h0 : 0 ≤ η) (h : η ≤ η') : boostChar k η ≤ boostChar k η' := by
  unfold boostChar
  refine Finset.sum_le_sum fun j _ => Real.cosh_le_cosh.2 ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (h0.trans h)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

open RH.BoostRotation in
/-- Every harmonic of the boost is at least the dimension: `k + 1 ≤ B_k(η)`. -/
theorem succ_le_boostChar (k : ℕ) (η : ℝ) : (k : ℝ) + 1 ≤ boostChar k η := by
  unfold boostChar
  calc (k : ℝ) + 1 = ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => Real.one_le_cosh _

open RH.BoostRotation in
/-- **Below the vacuum, the tower is below the vacuum's**: if `|λ| ≤ q + 1` with `q ≥ 1`, then
`|a_k| ≤ 1 + q + ⋯ + q^k`. -/
theorem abs_heckePow_le_vacuum {q lam : ℝ} (hq : 1 ≤ q) (h : |lam| ≤ q + 1) (k : ℕ) :
    |heckePow q lam k| ≤ ∑ j ∈ Finset.range (k + 1), q ^ j := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hsk : 0 ≤ √q ^ k := pow_nonneg hs.le k
  have hη0 : 0 ≤ rapidity q := by
    unfold rapidity
    exact div_nonneg (Real.log_nonneg hq) (by norm_num)
  rw [vacuum_eq_boostChar hq0]
  rcases le_or_gt |lam| (2 * √q) with hR | hR
  · -- a rotation
    obtain ⟨θ, hθ⟩ := angle_of_ramanujan hq0 hR
    rw [hθ, heckePow_rotation hq0.le, abs_mul, abs_of_nonneg hsk]
    exact mul_le_mul_of_nonneg_left ((abs_su2Char_le k θ).trans (succ_le_boostChar k _)) hsk
  · -- a boost, slower than the vacuum's
    have hx : 1 ≤ |lam| / (2 * √q) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    set η := Real.arcosh (|lam| / (2 * √q)) with hη
    have hη0' : 0 ≤ η := Real.arcosh_nonneg hx
    have hcosh : Real.cosh η = |lam| / (2 * √q) := Real.cosh_arcosh hx
    have habs : |lam| = 2 * √q * Real.cosh η := by rw [hcosh]; field_simp
    have hle : η ≤ rapidity q := by
      have hc : Real.cosh η ≤ Real.cosh (rapidity q) := by
        rw [hcosh, cosh_rapidity hq0, div_le_div_iff_of_pos_right (by positivity)]
        exact h
      rw [Real.cosh_le_cosh, abs_of_nonneg hη0', abs_of_nonneg hη0] at hc
      exact hc
    have hpos : |heckePow q |lam| k| = √q ^ k * boostChar k η := by
      rw [habs, heckePow_boost hq0.le, abs_mul, abs_of_nonneg hsk,
        abs_of_nonneg ((by positivity : (0 : ℝ) ≤ k + 1).trans (succ_le_boostChar k η))]
    have heq : |heckePow q lam k| = |heckePow q |lam| k| := by
      rcases le_or_gt 0 lam with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, heckePow_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [heq, hpos]
    exact mul_le_mul_of_nonneg_left (boostChar_mono k hη0' hle) hsk

/-- **The wave never outruns the vacuum**: Hartnoll–Yang's wave has, at every prime `p` and range `k`, Hecke tower
`|a_k| ≤ 1 + p + ⋯ + p^k`, with `a_k = RH.BoostRotation.heckePow p λ_p k`. -/
theorem wave_tower_le_vacuum : ∃ (ψ : ℂ → ℂ) (lam : ℕ → ℂ),
    (∀ p : ℕ, p.Prime → ∀ z : ℍ, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |RH.BoostRotation.heckePow p (lam p).re k| ≤ ∑ j ∈ Finset.range (k + 1), (p : ℝ) ^ j := by
  obtain ⟨ψ, -, lam, -, -, -, -, -, -, -, -, -, hp, hreal, hbd⟩ := exists_hecke_wave_bound
  refine ⟨ψ, lam, hp, hreal, fun p hpr k => ?_⟩
  have h1 : |(lam p).re| ≤ (p : ℝ) + 1 := (Complex.abs_re_le_norm _).trans (hbd p hpr)
  exact abs_heckePow_le_vacuum (by exact_mod_cast hpr.one_lt.le) h1 k

end RH.BilliardBound
