import Vendor.Whole.Dec30.WaveSystem.TrackL2.Packet
import Vendor.Whole.Dec30.WaveSystem.TrackD1.Inner

/-!
# Track L2 (L6b), module 2: pairing a wave packet with a function of bounded height (Fubini)

The found table for Track L2 is in `TrackL2/Packet.lean`. Used here by name: module 1 (`LineTest`, `eL`, `Es_eq_eL`, `pk`,
`pkH`, `pkH_ae`, `continuous_gE`, `continuousOn_eL`, `continuousOn_ofComplex_pt`, `ofComplex_re_im`, `tile_box`,
`integrable_gmul`); `TrackD1.inner_Es_pseis`, `pseis`, `pseisH`, `pseisH_ae`, `measurable_pseis`, `norm_pseis_le_tile`,
`exists_pseis_eq_zero`; `RH.BilliardBound.inner_eq`; Mathlib `integral_integral_swap`, `integral_conj`,
`Measure.quasiMeasurePreserving_fst`, `Integrable.mul_prod`, `continuousAt_of_dominated`.

## Here

* **`pairF f t = ∫_tile conj E(z, ½ + it) f(z) dμ`**, the pairing of `f` with the Eisenstein series on the line (the tree's
  `eisCoeff` for a general `f`); `pairF_pseis`: for `Ψ_P` it is `½ eisT P t` (`t ≠ 0`).
* `Bdd f C Y`: `f` is a.e.-strongly measurable on the tile, bounded there by `C`, and zero on the tile above height `Y`.
* `bound_gE`, `bound_eL`: `g(t) E(z, ½ + it)` and `E(z, ½ + it)` bounded on boxes of the tile (for `t` near a `t₀ ≠ 0`).
* **`integral_mul_conj_pk`**: `∫_tile f conj W_g = ∫ g(t) pairF f t dt` (Fubini).
* **`inner_pkH`**: `⟪W_g, [f]⟫_H = ∫ g(t) pairF f t dt`; **`inner_pkH_pseis`**: `⟪W_g, Ψ_P⟫ = ∫ g(t) ½ eisT P t dt`.
* **`continuousOn_pairF`**: `t ↦ pairF f t` is continuous off `0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate Real ContDiff ENNReal
open RH.BilliardBound (tile table measurableSet_tile H inner_eq)
open RH.WaveSystem (Profile eisT)
open RH.WaveSystem.TrackD1 (pseis pseisH)
open RH.Paths.Scattering (eisStar)

/-- **The pairing of `f` with the Eisenstein series on the critical line**: `∫_tile conj E(z, ½ + it) f(z) dμ(z)`. -/
def pairF (f : ℍ → ℂ) (t : ℝ) : ℂ := ∫ z in tile, conj (RH.WaveSystem.TrackC2.Es (1 / 2 + t * I) z) * f z

theorem pairF_eq (f : ℍ → ℂ) (t : ℝ) : pairF f t = ∫ z in tile, conj (eL z t) * f z := by
  simp only [pairF, Es_eq_eL]

/-- **For a pseudo-Eisenstein series the pairing is half the transform**: `pairF Ψ_P t = ½ eisT P t`, `t ≠ 0`. -/
theorem pairF_pseis (P : Profile) {t : ℝ} (ht : t ≠ 0) : pairF (pseis P) t = (1 / 2) * eisT P t :=
  RH.WaveSystem.TrackD1.inner_Es_pseis P ht

/-- `f` is measurable on the tile, bounded there by `C`, and zero on the tile above height `Y`. -/
structure Bdd (f : ℍ → ℂ) (C Y : ℝ) : Prop where
  meas : AEStronglyMeasurable f ((volume : Measure ℍ).restrict tile)
  bound : ∀ z ∈ tile, ‖f z‖ ≤ C
  high : ∀ z ∈ tile, Y < z.im → f z = 0

theorem bdd_pseis (P : Profile) : ∃ C Y : ℝ, Bdd (pseis P) C Y := by
  obtain ⟨C, -, hC⟩ := RH.WaveSystem.TrackD1.norm_pseis_le_tile P
  obtain ⟨Y, hY⟩ := RH.WaveSystem.TrackD1.exists_pseis_eq_zero P
  exact ⟨C, Y, (RH.WaveSystem.TrackD1.measurable_pseis P).aestronglyMeasurable, hC, fun z _ hz => hY z hz⟩

theorem Bdd.C_nonneg {f : ℍ → ℂ} {C Y : ℝ} (hf : Bdd f C Y) : 0 ≤ C := by
  have h : (⟨(1 / 4 : ℂ) + 2 * I, by simp⟩ : ℍ) ∈ tile := by
    refine ⟨by simp, by norm_num [UpperHalfPlane.re], ?_⟩
    simp only [Complex.normSq_apply]
    norm_num
  exact (norm_nonneg _).trans (hf.bound _ h)

/-! ## 1. Bounds on boxes -/

/-- `z ↦ E(z, ½ + it)` is continuous on `ℍ` for every `t` (`½ + it ∉ {0, 1}`). -/
theorem continuous_eL_left (t : ℝ) : Continuous fun z : ℍ => eL z t := by
  have h : Continuous fun z : ℍ => eisStar z (1 / 2 + t * I) := by
    rw [← continuousOn_univ]
    refine RH.WaveSystem.continuousOn_eisStar_all.comp (f := fun z : ℍ => (z, (1 / 2 : ℂ) + t * I))
      (Continuous.continuousOn (by fun_prop)) fun z _ => ⟨trivial, ?_⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨line_ne_zero t, line_ne_one t⟩
  exact h.div_const _

/-- **`g(t) E(z, ½ + it)` is bounded on `|x| ≤ ½`, `½ ≤ y ≤ Y`, uniformly in `t`.** -/
theorem bound_gE (T : LineTest) (Y : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ, |z.re| ≤ 1 / 2 → 1 / 2 ≤ z.im → z.im ≤ Y → ∀ t : ℝ, ‖(T.g t : ℂ) * eL z t‖ ≤ B := by
  have hK : IsCompact ((Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) ×ˢ tsupport T.g) :=
    (isCompact_Icc.prod isCompact_Icc).prod T.compact
  have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (T.g q.2 : ℂ) * eL (ofComplex ((q.1.1 : ℂ) + q.1.2 * I)) q.2)
      ((Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) ×ˢ tsupport T.g) := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (ofComplex ((q.1.1 : ℂ) + q.1.2 * I), q.2))
        ((Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) ×ˢ tsupport T.g) := by
      refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
      refine continuousOn_ofComplex_pt.comp continuous_fst.continuousOn fun q hq => ?_
      show 0 < q.1.2
      have := hq.1.2.1
      linarith
    exact (continuous_gE T).comp_continuousOn h1
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, fun z h1 h2 h3 t => ?_⟩
  by_cases ht : t ∈ tsupport T.g
  · have h := hB ((z.re, z.im), t) ⟨⟨abs_le.1 h1, h2, h3⟩, ht⟩
    rw [ofComplex_re_im] at h
    exact h.trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport ht]
    simp

/-- **`E(z, ½ + it)` is bounded on `|x| ≤ ½`, `½ ≤ y ≤ Y`, `t` in a compact set off `0`.** -/
theorem bound_eL {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ {t : ℝ | t ≠ 0}) (Y : ℝ) :
    ∃ B : ℝ, ∀ z : ℍ, |z.re| ≤ 1 / 2 → 1 / 2 ≤ z.im → z.im ≤ Y → ∀ t ∈ K, ‖eL z t‖ ≤ B := by
  have hK' : IsCompact ((Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) ×ˢ K) :=
    (isCompact_Icc.prod isCompact_Icc).prod hK
  have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => eL (ofComplex ((q.1.1 : ℂ) + q.1.2 * I)) q.2)
      ((Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) ×ˢ K) := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (ofComplex ((q.1.1 : ℂ) + q.1.2 * I), q.2))
        ((Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) ×ˢ K) := by
      refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
      refine continuousOn_ofComplex_pt.comp continuous_fst.continuousOn fun q hq => ?_
      show 0 < q.1.2
      have := hq.1.2.1
      linarith
    exact ContinuousOn.comp (g := fun q : ℍ × ℝ => eL q.1 q.2)
      (f := fun q : (ℝ × ℝ) × ℝ => (ofComplex ((q.1.1 : ℂ) + q.1.2 * I), q.2)) continuousOn_eL h1
      (fun q hq => show (ofComplex ((q.1.1 : ℂ) + q.1.2 * I), q.2) ∈ univ ×ˢ {t : ℝ | t ≠ 0} from
        ⟨mem_univ _, hK0 hq.2⟩)
  obtain ⟨B, hB⟩ := hK'.exists_bound_of_continuousOn hc
  refine ⟨B, fun z h1 h2 h3 t ht => ?_⟩
  have h := hB ((z.re, z.im), t) ⟨⟨abs_le.1 h1, h2, h3⟩, ht⟩
  rwa [ofComplex_re_im] at h

/-! ## 2. Fubini -/

theorem ae_fst_tile : ∀ᵐ q ∂(((volume : Measure ℍ).restrict tile).prod (volume : Measure ℝ)), q.1 ∈ tile :=
  (Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_tile)

theorem integrable_pk_integrand (T : LineTest) {f : ℍ → ℂ} {C Y : ℝ} (hf : Bdd f C Y) :
    Integrable (fun q : ℍ × ℝ => f q.1 * ((T.g q.2 : ℂ) * conj (eL q.1 q.2)))
      (((volume : Measure ℍ).restrict tile).prod (volume : Measure ℝ)) := by
  obtain ⟨B, hB0, hB⟩ := bound_gE T Y
  have hInd : Integrable ((tsupport T.g).indicator fun _ => (C * B : ℝ)) (volume : Measure ℝ) :=
    (integrable_indicator_iff (isClosed_tsupport _).measurableSet).2
      (integrableOn_const T.compact.measure_lt_top.ne)
  have hD : Integrable (fun q : ℍ × ℝ => (1 : ℝ) * (tsupport T.g).indicator (fun _ => (C * B : ℝ)) q.2)
      (((volume : Measure ℍ).restrict tile).prod (volume : Measure ℝ)) :=
    (integrable_const (1 : ℝ)).mul_prod hInd
  refine hD.mono' ?_ ?_
  · have h2 : Continuous fun q : ℍ × ℝ => (T.g q.2 : ℂ) * conj (eL q.1 q.2) :=
      (Complex.continuous_conj.comp (continuous_gE T)).congr fun q => by
        simp only [Function.comp_apply, map_mul, Complex.conj_ofReal]
    exact hf.meas.comp_fst.mul h2.aestronglyMeasurable
  · filter_upwards [ae_fst_tile] with q hq
    obtain ⟨hb1, hb2⟩ := tile_box hq
    rw [one_mul]
    by_cases hY : Y < q.1.im
    · rw [hf.high q.1 hq hY, zero_mul, norm_zero]
      by_cases ht : q.2 ∈ tsupport T.g
      · rw [indicator_of_mem ht]
        exact mul_nonneg hf.C_nonneg hB0
      · rw [indicator_of_notMem ht]
    · by_cases ht : q.2 ∈ tsupport T.g
      · rw [indicator_of_mem ht]
        have h3 := hB q.1 hb1 hb2 (le_of_not_gt hY) q.2
        have e : ‖(T.g q.2 : ℂ) * conj (eL q.1 q.2)‖ = ‖(T.g q.2 : ℂ) * eL q.1 q.2‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
        rw [norm_mul, e]
        exact mul_le_mul (hf.bound q.1 hq) h3 (norm_nonneg _) hf.C_nonneg
      · rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht]
        simp

/-- **Fubini for a packet**: `∫_tile f conj W_g = ∫ g(t) pairF f t dt`. -/
theorem integral_mul_conj_pk (T : LineTest) {f : ℍ → ℂ} {C Y : ℝ} (hf : Bdd f C Y) :
    ∫ z in tile, f z * conj (pk T z) = ∫ t, (T.g t : ℂ) * pairF f t := by
  have hint := integrable_pk_integrand T hf
  have h1 : ∀ z, f z * conj (pk T z) = ∫ t, f z * ((T.g t : ℂ) * conj (eL z t)) := by
    intro z
    rw [pk, ← integral_conj, ← integral_const_mul]
    congr 1
    funext t
    rw [map_mul, Complex.conj_ofReal]
  have h2 : ∀ t, (T.g t : ℂ) * pairF f t = ∫ z in tile, f z * ((T.g t : ℂ) * conj (eL z t)) := by
    intro t
    rw [pairF_eq, ← integral_const_mul]
    congr 1
    funext z
    ring
  simp_rw [h1, h2]
  exact integral_integral_swap hint

/-- **The inner product of a packet with a function of bounded height**: `⟪W_g, [f]⟫ = ∫ g(t) pairF f t dt`. -/
theorem inner_pkH (T : LineTest) {x : H} {f : ℍ → ℂ} (hx : (x : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] f)
    {C Y : ℝ} (hf : Bdd f C Y) : inner ℂ (pkH T) x = ∫ t, (T.g t : ℂ) * pairF f t := by
  rw [inner_eq _ _ (pkH_ae T) hx, integral_mul_conj_pk T hf]

/-- **A packet against a pseudo-Eisenstein series**: `⟪W_g, Ψ_P⟫ = ∫ g(t) ½ eisT P t dt`. -/
theorem inner_pkH_pseis (T : LineTest) (P : Profile) :
    inner ℂ (pkH T) (pseisH P) = ∫ t, (T.g t : ℂ) * ((1 / 2) * eisT P t) := by
  obtain ⟨C, Y, hf⟩ := bdd_pseis P
  rw [inner_pkH T (RH.WaveSystem.TrackD1.pseisH_ae P) hf]
  congr 1
  funext t
  by_cases hg : T.g t = 0
  · simp [hg]
  · rw [pairF_pseis P (T.ne_zero_of_g_ne hg)]

/-! ## 3. Continuity of the pairing off `t = 0` -/

/-- **`t ↦ pairF f t` is continuous off `0`** for `f` of bounded height. -/
theorem continuousOn_pairF {f : ℍ → ℂ} {C Y : ℝ} (hf : Bdd f C Y) : ContinuousOn (pairF f) {t : ℝ | t ≠ 0} := by
  intro t₀ ht₀
  have ht₀' : t₀ ≠ 0 := ht₀
  set δ := |t₀| / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hK : IsCompact (Icc (t₀ - δ) (t₀ + δ)) := isCompact_Icc
  have hK0 : Icc (t₀ - δ) (t₀ + δ) ⊆ {t : ℝ | t ≠ 0} := by
    intro t ht h0
    have h0' : t = 0 := by simpa using h0
    subst h0'
    rcases lt_or_gt_of_ne ht₀' with h | h
    · rw [abs_of_neg h] at hδ
      linarith [ht.2]
    · rw [abs_of_pos h] at hδ
      linarith [ht.1]
  obtain ⟨B, hB⟩ := bound_eL hK hK0 Y
  have hcont : ContinuousAt (fun t => ∫ z in tile, conj (eL z t) * f z) t₀ := by
    refine continuousAt_of_dominated (bound := fun _ => |B| * |C|) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun t => ?_
      have hm : AEStronglyMeasurable (fun z : ℍ => conj (eL z t)) ((volume : Measure ℍ).restrict tile) :=
        (Complex.continuous_conj.comp (continuous_eL_left t)).aestronglyMeasurable
      exact hm.mul hf.meas
    · have hn : Icc (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
      filter_upwards [hn] with t ht
      filter_upwards [ae_restrict_mem measurableSet_tile] with z hz
      obtain ⟨hb1, hb2⟩ := tile_box hz
      rw [norm_mul, Complex.norm_conj]
      by_cases hY : Y < z.im
      · rw [hf.high z hz hY, norm_zero, mul_zero]
        positivity
      · exact mul_le_mul ((hB z hb1 hb2 (le_of_not_gt hY) t ht).trans (le_abs_self B))
          ((hf.bound z hz).trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg _)
    · refine ae_of_all _ fun z => ?_
      exact (Complex.continuous_conj.continuousAt.comp
        ((continuousOn_eL_left z).continuousAt (isOpen_compl_singleton.mem_nhds ht₀'))).mul continuousAt_const
  have e : pairF f = fun t => ∫ z in tile, conj (eL z t) * f z := funext (pairF_eq f)
  rw [e]
  exact hcont.continuousWithinAt

end RH.WaveSystem.TrackL2
