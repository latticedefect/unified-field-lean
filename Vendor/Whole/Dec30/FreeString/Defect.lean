import Vendor.Whole.Dec30.FreeString.Bond
import Vendor.Whole.Dec25.RootIILimit.ConeBond

/-!
# The vacuum of the circle of tables is annihilated by the lowering operators of the string

* `tile_dy`, `tile_dx`: integration by parts on one table along the heights (the density `dx dy/y²` gives one term) and across it (no term: `F` is zero on the walls).
* `core_dy`, `core_dx`: the same for `N` tables, against `(K log y)_j` and against the field across `acr j`.
* `defect_core`, `defect_form`: `∑_j ‖a_j q‖² + 2 tr K ‖q‖² ≤ g² E(q) + C (∑_i ‖d_i q‖ ‖q‖ + ∑_i ‖d_i q‖²)` on the form domain, `a_j = g y_j ∂_{y_j} + g⁻¹ (K log y)_j`.
* `spread_of_upper`, `defectSmall_of_upper`: with the upper bound of the energy, the heights of the vacuum differ by `O(g)` and `∑_j ‖a_j Ω‖² → 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.FreeString.Bond

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real ENNReal

/-! ## 1. One table -/

theorem ftc_one {a b : ℝ} (hab : a ≤ b) {h h' : ℝ → ℂ} (hd : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x) (hc : ContinuousOn h' (Icc a b)) :
    ∫ x in Ioo a b, h' x = h b - h a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (by rwa [uIcc_of_le hab] at hx)) (by rw [← uIcc_of_le hab] at hc; exact hc.intervalIntegrable)

/-- The two ends of a horizontal slice of the table are on the walls. -/
theorem slice_x {ρ : ℂ → ℂ} {D : ℝ × ℝ → ℂ} (hD : ContinuousOn D {p | 0 < p.2}) (hd : ∀ y : ℝ, 0 < y → ∀ x : ℝ, HasDerivAt (fun t : ℝ => ρ (t + y * Complex.I)) (D (x, y)) x)
    (hw : Walls ρ) {y : ℝ} (hy0 : 0 < y) : ∫ x in Ioo (√(1 - y ^ 2)) (1 / 2), D (x, y) = 0 := by
  rcases lt_or_ge (√(1 - y ^ 2)) (1 / 2) with hlt | hge
  · have h0 := Real.sqrt_nonneg (1 - y ^ 2)
    have hge1 : 1 ≤ √(1 - y ^ 2) ^ 2 + y ^ 2 := by
      rcases le_or_gt (1 - y ^ 2) 0 with h2 | h2
      · nlinarith
      · rw [Real.sq_sqrt h2.le]; linarith
    have hl : ρ ((√(1 - y ^ 2) : ℝ) + y * Complex.I) = 0 := by
      refine hw _ y h0 hlt.le hy0 hge1 ?_
      rcases le_or_gt (1 - y ^ 2) 0 with h2 | h2
      · exact Or.inl (Real.sqrt_eq_zero_of_nonpos h2)
      · exact Or.inr (Or.inr (by rw [Real.sq_sqrt h2.le]; ring))
    have hr : ρ (((1 / 2 : ℝ) : ℂ) + y * Complex.I) = 0 := hw (1 / 2) y (by norm_num) le_rfl hy0 (by nlinarith) (Or.inr (Or.inl rfl))
    rw [ftc_one hlt.le (h := fun t : ℝ => ρ (t + y * Complex.I)) (fun x _ => hd y hy0 x) (hD.comp (by fun_prop) fun x _ => hy0), hl, hr, sub_zero]
  · rw [Ioo_eq_empty_of_le hge]
    simp

theorem monotone_trunc : Monotone trunc := fun _ _ hab _ hp => ⟨hp.1, lt_of_lt_of_le hp.2 hab⟩

theorem tendsto_trunc {D : ℝ × ℝ → ℂ} (hD : IntegrableOn D table) : Tendsto (fun Y => ∫ p in trunc Y, D p) atTop (𝓝 (∫ p in table, D p)) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := D) measurableSet_trunc monotone_trunc (by rw [iUnion_trunc]; exact hD)
  rwa [iUnion_trunc] at h

theorem continuousOn_dens : ContinuousOn (fun p : ℝ × ℝ => (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) {p | 0 < p.2} :=
  Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop) fun p hp => (pow_pos hp 2).ne')

/-- The integral over the tile in the coordinates of the table. -/
theorem tile_eq {G : ℝ × ℝ → ℂ} (hG : ContinuousOn G {p | 0 < p.2}) : ∫ z : ℍ, G (z.re, z.im) ∂muT = ∫ p in table, G p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) :=
  WeylLaw.integral_tile (((hG.mono table_subset_upper).aestronglyMeasurable measurableSet_table).mono_ac WeylLaw.hypA_ac)

/-- **Integration by parts across one table**: no regularity in the height is asked. -/
theorem tile_dx {ρ : ℂ → ℂ} {D : ℝ × ℝ → ℂ} (hD : ContinuousOn D {p | 0 < p.2}) (hd : ∀ y : ℝ, 0 < y → ∀ x : ℝ, HasDerivAt (fun t : ℝ => ρ (t + y * Complex.I)) (D (x, y)) x)
    (hw : Walls ρ) (hI : Integrable (fun z : ℍ => (z.im : ℂ) * D (z.re, z.im)) muT) : ∫ z : ℍ, (z.im : ℂ) * D (z.re, z.im) ∂muT = 0 := by
  have cG : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) * D p) {p | 0 < p.2} := (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 : ℂ)).continuousOn.mul hD
  have hI' := (integrable_tile_iff cG).1 hI
  rw [tile_eq cG]
  refine tendsto_nhds_unique (tendsto_trunc hI') (tendsto_const_nhds.congr fun Y => ?_)
  have hh : IntegrableOn (fun p : ℝ × ℝ => (p.2 : ℂ) * D p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) (trunc Y) := integrableOn_trunc (cG.mul continuousOn_dens) Y
  rw [integral_trunc_x hh]
  refine (setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_).symm
  have hy0 : 0 < y := hy.1
  have e : ∀ x : ℝ, (y : ℂ) * D (x, y) * (((y ^ 2)⁻¹ : ℝ) : ℂ) = ((y : ℂ) * (((y ^ 2)⁻¹ : ℝ) : ℂ)) * D (x, y) := fun x => by ring
  simp only [e]
  rw [integral_const_mul, slice_x hD hd hw hy0, mul_zero]

/-- **Integration by parts along the heights of one table**: `∫ y ∂_y ρ dμ = ∫ ρ dμ`, `dμ = dx dy/y²`. -/
theorem tile_dy {ρ : ℂ → ℂ} (hρ : ContDiffOn ℝ 1 ρ upper) (hw : Walls ρ) (h0 : Integrable (fun z : ℍ => ρ z) muT) (h1 : Integrable (fun z : ℍ => (z.im : ℂ) * ρ z) muT)
    (h2 : Integrable (fun z : ℍ => (z.im : ℂ) * py ρ (z.re, z.im)) muT) : ∫ z : ℍ, (z.im : ℂ) * py ρ (z.re, z.im) ∂muT = ∫ z : ℍ, ρ z ∂muT := by
  have cy : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) := by fun_prop
  have c0 : ContinuousOn (fun p : ℝ × ℝ => ρ (p.1 + p.2 * Complex.I)) {p | 0 < p.2} := continuousOn_pt hρ.continuousOn
  have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) * ρ (p.1 + p.2 * Complex.I)) {p | 0 < p.2} := cy.continuousOn.mul c0
  have c2 : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) * py ρ p) {p | 0 < p.2} := cy.continuousOn.mul (continuousOn_py hρ)
  have e0 : (fun z : ℍ => ρ z) = fun z : ℍ => (fun p : ℝ × ℝ => ρ (p.1 + p.2 * Complex.I)) (z.re, z.im) := by funext z; simp only [coe_xy]
  have e1 : (fun z : ℍ => (z.im : ℂ) * ρ z) = fun z : ℍ => (fun p : ℝ × ℝ => (p.2 : ℂ) * ρ (p.1 + p.2 * Complex.I)) (z.re, z.im) := by funext z; simp only [coe_xy]
  rw [e0] at h0 ⊢
  rw [e1] at h1
  have i0 := (integrable_tile_iff c0).1 h0
  have i1 := (integrable_tile_iff c1).1 h1
  have i2 := (integrable_tile_iff c2).1 h2
  rw [tile_eq c0, tile_eq c2, ← sub_eq_zero, ← integral_sub i2 i0]
  -- below the height `Y`
  have ht : ∀ Y : ℝ, 1 ≤ Y → ∫ p in trunc Y, ((p.2 : ℂ) * py ρ p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) - ρ (p.1 + p.2 * Complex.I) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) =
      ∫ x in Ioo (0 : ℝ) (1 / 2), (Y : ℂ) * ρ (x + Y * Complex.I) * (((Y ^ 2)⁻¹ : ℝ) : ℂ) := fun Y hY => by
    have hh : IntegrableOn (fun p : ℝ × ℝ => (p.2 : ℂ) * py ρ p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) - ρ (p.1 + p.2 * Complex.I) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) (trunc Y) :=
      integrableOn_trunc ((c2.mul continuousOn_dens).sub (c0.mul continuousOn_dens)) Y
    rw [integral_trunc_y hh]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 / 2 := hx.2
    have hpos : 0 < 1 - x ^ 2 := by nlinarith
    have ha : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hpos
    have hs := Real.sq_sqrt hpos.le
    have hle : √(1 - x ^ 2) ≤ Y := by
      refine le_trans (Real.sqrt_le_one.2 ?_) hY
      nlinarith
    have hl : ρ (x + (√(1 - x ^ 2) : ℝ) * Complex.I) = 0 := hw x _ hx0.le hx1.le ha (by rw [hs]; linarith) (Or.inr (Or.inr (by rw [hs]; ring)))
    have hy0 : ∀ y ∈ Icc (√(1 - x ^ 2)) Y, 0 < y := fun y hy => lt_of_lt_of_le ha hy.1
    have hd : ∀ y ∈ Icc (√(1 - x ^ 2)) Y, HasDerivAt (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ) * ρ (x + y * Complex.I))
        ((y : ℂ) * py ρ (x, y) * (((y ^ 2)⁻¹ : ℝ) : ℂ) - ρ (x + y * Complex.I) * (((y ^ 2)⁻¹ : ℝ) : ℂ)) y := fun y hy => by
      have hy1 := (hy0 y hy).ne'
      have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy1
      refine ((hasDerivAt_inv hy1).ofReal_comp.mul (hasDerivAt_py hρ (hy0 y hy) x)).congr_deriv ?_
      push_cast
      field_simp
      ring
    have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Y ≠ 0)
    refine (ftc_one hle hd (((c2.mul continuousOn_dens).sub (c0.mul continuousOn_dens)).comp (f := fun y : ℝ => (x, y)) (by fun_prop) hy0)).trans ?_
    rw [hl, mul_zero, sub_zero]
    push_cast
    field_simp
  have hlim := (tendsto_trunc (i2.sub i0)).congr' (by filter_upwards [eventually_ge_atTop 1] with Y hY using ht Y hY)
  have hB : IntegrableOn (fun Y : ℝ => ∫ x in Ioo (0 : ℝ) (1 / 2), (Y : ℂ) * ρ (x + Y * Complex.I) * (((Y ^ 2)⁻¹ : ℝ) : ℂ)) (Ioi 1) := by
    have hs := i1.mono_set strip_subset
    unfold IntegrableOn at hs
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hs
    exact hs.integral_prod_right
  refine IntegrableAtFilter.eq_zero_of_tendsto ⟨Ioi 1, Ioi_mem_atTop 1, hB⟩ (fun s hs => ?_) hlim
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
  rw [← top_le_iff, ← Real.volume_Ici (a := b)]
  exact measure_mono hb

/-! ## 2. `N` tables -/

variable {N : ℕ}

theorem act_update (x : Fin N → ℝ) (j : Fin N) (t : ℝ) : act id (Function.update x j t) j = act id x j + circ N id 0 * (t - x j) := by
  have h : act id (Function.update x j t) j - act id x j = circ N id 0 * (t - x j) := by
    unfold act
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · rw [Function.update_self, sub_self]; ring
    · intro k _ hk; rw [Function.update_of_ne hk, sub_self]
    · exact fun h => absurd (Finset.mem_univ j) h
  linarith

theorem lgV_update (z : Fin N → ℍ) (j : Fin N) (w : ℍ) : lgV (Function.update z j w) = Function.update (lgV z) j (Real.log w.im) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [lgV]
  · simp [lgV, Function.update_of_ne hk]

theorem reV_update (z : Fin N → ℍ) (j : Fin N) (w : ℍ) : reV (Function.update z j w) = Function.update (reV z) j w.re := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [reV]
  · simp [reV, Function.update_of_ne hk]

theorem imV_update (z : Fin N → ℍ) (j : Fin N) (w : ℍ) : imV (Function.update z j w) = Function.update (imV z) j w.im := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [imV]
  · simp [imV, Function.update_of_ne hk]

theorem continuous_reV : Continuous (reV : (Fin N → ℍ) → Fin N → ℝ) := continuous_pi fun k => continuous_re.comp (continuous_apply k)

theorem continuous_imV : Continuous (imV : (Fin N → ℍ) → Fin N → ℝ) := continuous_pi fun k => continuous_im.comp (continuous_apply k)

theorem continuous_lgV : Continuous (lgV : (Fin N → ℍ) → Fin N → ℝ) :=
  continuous_pi fun k => (continuous_im.comp (continuous_apply k)).log fun z => (z k).im_pos.ne'

theorem continuous_act (f : ℝ → ℝ) (j : Fin N) : Continuous fun x : Fin N → ℝ => act f x j := by unfold act; fun_prop

theorem continuous_qx : Continuous (qx : (Fin N → ℝ) → ℝ) := by unfold qx; fun_prop

theorem continuous_qxD (j : Fin N) : Continuous (qxD j) := by unfold qxD; fun_prop

theorem continuousOn_acr [NeZero N] {α : Type*} [TopologicalSpace α] {X Y : α → Fin N → ℝ} (hX : Continuous X) (hY : Continuous Y) {s : Set α} (hs : ∀ a ∈ s, 0 < topy (Y a))
    (j : Fin N) : ContinuousOn (fun a => acr j (X a) (Y a)) s ∧ ContinuousOn (fun a => acrD j (X a) (Y a)) s := by
  have cM := continuous_topy.comp hY
  have cQ := continuous_qx.comp hX
  have cA := (continuous_act id j).comp hX
  have cD := (continuous_qxD j).comp hX
  have h0 : ∀ a ∈ s, topy (Y a) ^ 2 + qx (X a) ≠ 0 := fun a ha => by have := hs a ha; have := qx_nonneg (X a); positivity
  constructor
  · exact (cM.mul cA).continuousOn.div ((cM.pow 2).add cQ).continuousOn h0
  · exact (cM.mul ((continuous_const.mul ((cM.pow 2).add cQ)).sub (cA.mul cD))).continuousOn.div (((cM.pow 2).add cQ).pow 2).continuousOn fun a ha => pow_ne_zero 2 (h0 a ha)

/-- `(K log y)_j`. -/
def kl (j : Fin N) (z : Fin N → ℍ) : ℝ := act id (lgV z) j

theorem continuous_kl (j : Fin N) : Continuous (kl j) := (continuous_act id j).comp continuous_lgV

theorem abs_kl_le [NeZero N] (j : Fin N) (z : Fin N → ℍ) : |kl j z| ≤ ∑ i, gap i z := (abs_act_id_le (lgV z) j).trans (Finset.sum_le_sum fun i _ => step_le_gap z i)

/-! ### Multiplication by a function below the sum of the distances -/

theorem memLp_mult {φ : (Fin N → ℍ) → ℝ} (hc : Continuous φ) (hb : ∀ z, |φ z| ≤ ∑ i, gap i z) (u : QN N) : MemLp (fun z => (φ z : ℂ) * embN N u z) 2 (muN N) := by
  have h1 : MemLp (fun z => ∑ i, ‖((gap i z : ℝ) : ℂ) * embN N u z‖) 2 (muN N) := memLp_finsetSum _ fun i _ => (memLp_couple u i).norm
  refine h1.mono ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun z => ?_)
  refine le_trans ?_ (le_abs_self _)
  simp only [norm_mul, Complex.norm_real, ← Finset.sum_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((hb z).trans (Finset.sum_le_sum fun i _ => le_abs_self _)) (norm_nonneg _)

theorem exists_mult {φ : (Fin N → ℍ) → ℝ} (hc : Continuous φ) (hb : ∀ z, |φ z| ≤ ∑ i, gap i z) :
    ∃ M : QN N →L[ℂ] HN N, (∀ u, (M u : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (φ z : ℂ) * embN N u z) ∧ ∀ u, ‖M u‖ ≤ ∑ i, ‖couple i u‖ := by
  let L : QN N →ₗ[ℂ] HN N :=
    { toFun := fun u => (memLp_mult hc hb u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_add]
        filter_upwards [Lp.coeFn_add (embN N u) (embN N v)] with z h
        rw [h]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul c (embN N u)] with z h
        rw [h]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  have hL : ∀ u, (L u : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (φ z : ℂ) * embN N u z := fun u => (memLp_mult hc hb u).coeFn_toLp
  have hn : ∀ u, ‖L u‖ ≤ ∑ i, ‖couple i u‖ := fun u => by
    have h1 : ‖L u‖ ≤ ‖∑ i, absV (couple i u)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      have h2 : ∀ᵐ z ∂muN N, ∀ i, absV (couple i u) z = ((gap i z * ‖embN N u z‖ : ℝ) : ℂ) := ae_all_iff.2 fun i => by
        filter_upwards [absV_ae (couple i u), couple_ae u i] with z a b
        rw [a, b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gap_nonneg i z)]
      filter_upwards [hL u, h2, Lp.coeFn_finsetSum (Finset.univ : Finset (Fin N)) fun i => absV (couple i u)] with z a b c
      rw [a, c, Finset.sum_apply]
      simp only [b]
      rw [← Complex.ofReal_sum, ← Finset.sum_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)).trans (le_abs_self _)
    refine h1.trans ((norm_sum_le _ _).trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun i _ => norm_absV _
  refine ⟨L.mkContinuous (∑ i : Fin N, ‖(couple i : QN N →L[ℂ] HN N)‖) fun u => (hn u).trans ?_, hL, hn⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (couple i).le_opNorm u

/-- Multiplication by `(K log y)_j`. -/
def klOp [NeZero N] (j : Fin N) : QN N →L[ℂ] HN N := (exists_mult (continuous_kl j) (abs_kl_le j)).choose

theorem klOp_ae [NeZero N] (j : Fin N) (u : QN N) : (klOp j u : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (kl j z : ℂ) * embN N u z :=
  (exists_mult (continuous_kl j) (abs_kl_le j)).choose_spec.1 u

/-! ### Integration by parts on the core -/

theorem int_re {a b : (Fin N → ℍ) → ℂ} (ha : MemLp a 2 (muN N)) (hb : MemLp b 2 (muN N)) : Integrable (fun z => (conj (a z) * b z).re) (muN N) := (ha.star.integrable_mul hb).re

section core

variable [NeZero N] (F : Core N)

theorem kl_core_ae (j : Fin N) : (klOp j (toQ F) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (kl j z : ℂ) * F.1 (cz z) := by
  filter_upwards [klOp_ae j (toQ F), cv_ae none F] with z a b
  have b : embN N (toQ F) z = F.1 (cz z) := b
  rw [a, b]

theorem memLp_kl (j : Fin N) : MemLp (fun z => (kl j z : ℂ) * F.1 (cz z)) 2 (muN N) := (Lp.memLp _).ae_eq (kl_core_ae F j)

theorem int_P : Integrable (fun z => ‖F.1 (cz z)‖ ^ 2) (muN N) := (IsCore.mem F.2).integrable_norm_pow two_ne_zero

theorem int_kl (j : Fin N) : Integrable (fun z => kl j z * ‖F.1 (cz z)‖ ^ 2) (muN N) := by
  refine (int_re (IsCore.mem F.2) (memLp_kl F j)).congr (ae_of_all _ fun z => ?_)
  show (conj (F.1 (cz z)) * ((kl j z : ℂ) * F.1 (cz z))).re = _
  rw [mul_left_comm, Complex.re_ofReal_mul, Complex.conj_mul']; norm_cast

theorem int_kl_dy (j : Fin N) : Integrable (fun z => kl j z * (2 * (conj (F.1 (cz z)) * Dy j F.1 z).re)) (muN N) := by
  refine ((int_re (memLp_kl F j) (IsCore.memy F.2 j)).const_mul 2).congr (ae_of_all _ fun z => ?_)
  show 2 * (conj ((kl j z : ℂ) * F.1 (cz z)) * Dy j F.1 z).re = _
  rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]; ring

/-- **Along the heights**: `∫ (K log y)_j · 2 Re (F̄ y_j ∂_{y_j} F) + K_jj |F|² = ∫ (K log y)_j |F|²`. -/
theorem core_dy (j : Fin N) : ∫ z, (kl j z * (2 * (conj (F.1 (cz z)) * Dy j F.1 z).re) + circ N id 0 * ‖F.1 (cz z)‖ ^ 2) ∂muN N = ∫ z, kl j z * ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
  have hc : IsCore F.1 := F.2
  have iA : Integrable (fun z => ((kl j z * (2 * (conj (F.1 (cz z)) * Dy j F.1 z).re) + circ N id 0 * ‖F.1 (cz z)‖ ^ 2 : ℝ) : ℂ)) (muN N) :=
    ((int_kl_dy F j).add ((int_P F).const_mul _)).ofReal
  have iB : Integrable (fun z => ((kl j z * ‖F.1 (cz z)‖ ^ 2 : ℝ) : ℂ)) (muN N) := (int_kl F j).ofReal
  have iC : Integrable (fun z => (((z j).im * (kl j z * ‖F.1 (cz z)‖ ^ 2) : ℝ) : ℂ)) (muN N) := by
    refine Integrable.ofReal ((int_re (memLp_height N hc j) (memLp_kl F j)).congr (ae_of_all _ fun z => ?_))
    show (conj ((((z j).im : ℝ) : ℂ) * F.1 (cz z)) * ((kl j z : ℂ) * F.1 (cz z))).re = _
    rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_left_comm (conj _), Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_mul']; norm_cast
  suffices key : ∫ z, ((kl j z * (2 * (conj (F.1 (cz z)) * Dy j F.1 z).re) + circ N id 0 * ‖F.1 (cz z)‖ ^ 2 : ℝ) : ℂ) ∂muN N = ∫ z, ((kl j z * ‖F.1 (cz z)‖ ^ 2 : ℝ) : ℂ) ∂muN N by
    rw [integral_complex_ofReal, integral_complex_ofReal] at key
    exact_mod_cast key
  refine integral_slice_eq' iA iB iC iB j fun z hz h1 h2 h3 _ => ?_
  set ψ := sl F.1 (cz z) j with hψ
  have cψ : ContDiffOn ℝ 1 ψ upper := sl_contDiffOn hc.c1 (cz_mem z) j
  let ρ : ℂ → ℂ := fun ζ => (((kl j z + circ N id 0 * (logIm ζ - Real.log (z j).im)) * ‖ψ ζ‖ ^ 2 : ℝ) : ℂ)
  have cρ : ContDiffOn ℝ 1 ρ upper := Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_const.add (contDiffOn_const.mul (logIm_contDiffOn.sub contDiffOn_const))).mul (cψ.norm_sq ℝ))
  have wρ : Walls ρ := fun x y k1 k2 k3 k4 k5 => by
    show (((_ : ℝ) * ‖ψ _‖ ^ 2 : ℝ) : ℂ) = 0
    have h0 : ψ (x + y * Complex.I) = 0 := hc.walls j z hz x y k1 k2 k3 k4 k5
    rw [h0]; simp
  have hkl : ∀ w : ℍ, kl j (Function.update z j w) = kl j z + circ N id 0 * (Real.log w.im - Real.log (z j).im) := fun w => by
    rw [kl, lgV_update, act_update]; rfl
  have hf : ∀ w : ℍ, F.1 (cz (Function.update z j w)) = ψ w := fun w => F_update F.1 z j w
  have hD : ∀ w : ℍ, Dy j F.1 (Function.update z j w) = (w.im : ℂ) * py ψ (w.re, w.im) := fun w => by
    rw [Dy, sl_update, Function.update_self]
  have e1 : ∀ w : ℍ, ((kl j (Function.update z j w) * ‖F.1 (cz (Function.update z j w))‖ ^ 2 : ℝ) : ℂ) = ρ w := fun w => by rw [hkl, hf]; rfl
  have hpy : ∀ w : ℍ, py ρ (w.re, w.im) = ((circ N id 0 * w.im⁻¹ * ‖ψ w‖ ^ 2 +
      (kl j z + circ N id 0 * (Real.log w.im - Real.log (z j).im)) * (2 * (conj (ψ w) * py ψ (w.re, w.im)).re) : ℝ) : ℂ) := fun w => by
    have d1 := (hasDerivAt_py cψ w.im_pos w.re).norm_sq
    have d2 := (((Real.hasDerivAt_log w.im_pos.ne').sub_const (Real.log (z j).im)).const_mul (circ N id 0)).const_add (kl j z)
    have d3 := (d2.mul d1).ofReal_comp
    have e : (fun y : ℝ => ρ (w.re + y * Complex.I)) = fun y : ℝ => (((kl j z + circ N id 0 * (Real.log y - Real.log (z j).im)) * ‖ψ (w.re + y * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      funext y; simp only [ρ, logIm]; simp
    rw [py, e]
    refine d3.deriv.trans ?_
    rw [Complex.inner, coe_xy, mul_comm (py ψ (w.re, w.im))]
  have e2 : ∀ w : ℍ, ((kl j (Function.update z j w) * (2 * (conj (F.1 (cz (Function.update z j w))) * Dy j F.1 (Function.update z j w)).re) +
      circ N id 0 * ‖F.1 (cz (Function.update z j w))‖ ^ 2 : ℝ) : ℂ) = (w.im : ℂ) * py ρ (w.re, w.im) := fun w => by
    have hw := w.im_pos.ne'
    rw [hkl, hf, hD, hpy, mul_left_comm (conj _), Complex.re_ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
    ring
  have e3 : ∀ w : ℍ, (((Function.update z j w j).im * (kl j (Function.update z j w) * ‖F.1 (cz (Function.update z j w))‖ ^ 2) : ℝ) : ℂ) = (w.im : ℂ) * ρ w := fun w => by
    rw [Complex.ofReal_mul, e1, Function.update_self]
  refine (integral_congr_ae (ae_of_all _ e2)).trans ((tile_dy cρ wρ (h2.congr (ae_of_all _ e1)) (h3.congr (ae_of_all _ e3)) (h1.congr (ae_of_all _ e2))).trans
    (integral_congr_ae (ae_of_all _ fun w => (e1 w).symm)))

/-- The field across at a configuration, and its divergence at the point `j`. -/
def yj (j : Fin N) (z : Fin N → ℍ) : ℝ := acr j (reV z) (imV z)

/-- `y_j ∂_{x_j}` of the field across. -/
def yjD (j : Fin N) (z : Fin N → ℍ) : ℝ := (z j).im * acrD j (reV z) (imV z)

theorem continuous_yj (j : Fin N) : Continuous (yj j) := continuousOn_univ.1 (continuousOn_acr continuous_reV continuous_imV (fun z _ => topy_pos z) j).1

theorem continuous_yjD (j : Fin N) : Continuous (yjD j) :=
  (continuous_im.comp (continuous_apply j)).mul (continuousOn_univ.1 (continuousOn_acr continuous_reV continuous_imV (fun z _ => topy_pos z) j).2)

theorem abs_yj_le (j : Fin N) (z : Fin N → ℍ) : |yj j z| ≤ 1 := abs_acr_le (topy_pos z) _ j

theorem abs_yjD_le (j : Fin N) (z : Fin N → ℍ) : |yjD j z| ≤ circ N id 0 + (N + 1) := (acrD_bounds (y := imV z) (fun k => (z k).im_pos) (reV z) j).1

theorem memLp_yj (j : Fin N) : MemLp (fun z => (yj j z : ℂ) * F.1 (cz z)) 2 (muN N) := by
  refine (IsCore.mem F.2).mono ((Complex.continuous_ofReal.comp (continuous_yj j)).mul (continuous_core F)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_yj_le j z)

theorem int_yj_dx (j : Fin N) : Integrable (fun z => yj j z * (2 * (conj (F.1 (cz z)) * Dx j F.1 z).re)) (muN N) := by
  refine ((int_re (memLp_yj F j) (IsCore.memx F.2 j)).const_mul 2).congr (ae_of_all _ fun z => ?_)
  show 2 * (conj ((yj j z : ℂ) * F.1 (cz z)) * Dx j F.1 z).re = _
  rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]; ring

theorem int_yjD (j : Fin N) : Integrable (fun z => yjD j z * ‖F.1 (cz z)‖ ^ 2) (muN N) :=
  (int_P F).bdd_mul (continuous_yjD j).aestronglyMeasurable (ae_of_all _ (abs_yjD_le j))

/-- **Across**: `∫ Y_j · 2 Re (F̄ y_j ∂_{x_j} F) + (y_j ∂_{x_j} Y_j) |F|² = 0`. -/
theorem core_dx (j : Fin N) : ∫ z, (yj j z * (2 * (conj (F.1 (cz z)) * Dx j F.1 z).re) + yjD j z * ‖F.1 (cz z)‖ ^ 2) ∂muN N = 0 := by
  have hc : IsCore F.1 := F.2
  have iA : Integrable (fun z => ((yj j z * (2 * (conj (F.1 (cz z)) * Dx j F.1 z).re) + yjD j z * ‖F.1 (cz z)‖ ^ 2 : ℝ) : ℂ)) (muN N) :=
    ((int_yj_dx F j).add (int_yjD F j)).ofReal
  suffices key : ∫ z, ((yj j z * (2 * (conj (F.1 (cz z)) * Dx j F.1 z).re) + yjD j z * ‖F.1 (cz z)‖ ^ 2 : ℝ) : ℂ) ∂muN N = ∫ _z, (0 : ℂ) ∂muN N by
    rw [integral_complex_ofReal, integral_zero] at key
    exact_mod_cast key
  refine integral_slice_eq iA (integrable_zero _ _ _) j fun z hz h1 _ => ?_
  rw [integral_zero]
  set ψ := sl F.1 (cz z) j with hψ
  have cψ : ContDiffOn ℝ 1 ψ upper := sl_contDiffOn hc.c1 (cz_mem z) j
  let X : ℝ → Fin N → ℝ := fun x => Function.update (reV z) j x
  let Y : ℝ → Fin N → ℝ := fun y => Function.update (imV z) j y
  have hY : ∀ y : ℝ, 0 < y → 0 < topy (Y y) := fun y hy => lt_of_lt_of_le (by simpa only [Y, Function.update_self] using hy) (le_topy (Y y) j)
  let ρ : ℂ → ℂ := fun ζ => ((acr j (X ζ.re) (Y ζ.im) * ‖ψ ζ‖ ^ 2 : ℝ) : ℂ)
  let D : ℝ × ℝ → ℂ := fun p => ((acrD j (X p.1) (Y p.2) * ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 +
    acr j (X p.1) (Y p.2) * (2 * (conj (ψ (p.1 + p.2 * Complex.I)) * px ψ p).re) : ℝ) : ℂ)
  have cX : Continuous fun p : ℝ × ℝ => X p.1 := continuous_const.update j continuous_fst
  have cY : Continuous fun p : ℝ × ℝ => Y p.2 := continuous_const.update j continuous_snd
  have cc := continuousOn_acr cX cY (s := {p : ℝ × ℝ | 0 < p.2}) (fun p hp => hY p.2 hp) j
  have cp : ContinuousOn (fun p : ℝ × ℝ => ψ (p.1 + p.2 * Complex.I)) {p | 0 < p.2} := continuousOn_pt cψ.continuousOn
  have cD : ContinuousOn D {p | 0 < p.2} := Complex.continuous_ofReal.comp_continuousOn
    ((cc.2.mul (cp.norm.pow 2)).add (cc.1.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn cp).mul (continuousOn_px cψ))))))
  have dD : ∀ y : ℝ, 0 < y → ∀ x : ℝ, HasDerivAt (fun t : ℝ => ρ (t + y * Complex.I)) (D (x, y)) x := fun y hy x => by
    have d1 := (hasDerivAt_px cψ hy x).norm_sq
    have d2 := hasDerivAt_acr (hY y hy) (reV z) j x
    have d3 := (d2.mul d1).ofReal_comp
    have e : (fun t : ℝ => ρ (t + y * Complex.I)) = fun t : ℝ => ((acr j (X t) (Y y) * ‖ψ (t + y * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      funext t; simp only [ρ]; simp
    rw [e]
    refine d3.congr_deriv ?_
    rw [Complex.inner, mul_comm (px ψ (x, y))]
  have wρ : Walls ρ := fun x y k1 k2 k3 k4 k5 => by
    show (((_ : ℝ) * ‖ψ _‖ ^ 2 : ℝ) : ℂ) = 0
    have h0 : ψ (x + y * Complex.I) = 0 := hc.walls j z hz x y k1 k2 k3 k4 k5
    rw [h0]; simp
  have e2 : ∀ w : ℍ, ((yj j (Function.update z j w) * (2 * (conj (F.1 (cz (Function.update z j w))) * Dx j F.1 (Function.update z j w)).re) +
      yjD j (Function.update z j w) * ‖F.1 (cz (Function.update z j w))‖ ^ 2 : ℝ) : ℂ) = (w.im : ℂ) * D (w.re, w.im) := fun w => by
    have hf : F.1 (cz (Function.update z j w)) = ψ w := F_update F.1 z j w
    have hD : Dx j F.1 (Function.update z j w) = (w.im : ℂ) * px ψ (w.re, w.im) := by rw [Dx, sl_update, Function.update_self]
    simp only [D, yj, yjD, reV_update, imV_update, hf, hD, coe_xy, Function.update_self, X, Y]
    rw [mul_left_comm (conj _), Complex.re_ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    ring
  have h1' : Integrable (fun w : ℍ => (w.im : ℂ) * D (w.re, w.im)) muT := h1.congr (ae_of_all _ fun w => e2 w)
  exact (integral_congr_ae (ae_of_all _ fun w => e2 w)).trans (tile_dx cD dD wρ h1')

end core

/-! ## 3. The inequality on the form domain -/

theorem norm_sq_comb {g : ℝ} (hg : g ≠ 0) (φ : ℝ) (f d : ℂ) :
    ‖(g : ℂ) * d + ((g⁻¹ : ℝ) : ℂ) * ((φ : ℂ) * f)‖ ^ 2 = g ^ 2 * ‖d‖ ^ 2 + φ * (2 * (conj f * d).re) + g⁻¹ ^ 2 * (φ ^ 2 * ‖f‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

theorem int_comb {a b c : (Fin N → ℍ) → ℝ} (ia : Integrable a (muN N)) (ib : Integrable b (muN N)) (ic : Integrable c (muN N)) (r s : ℝ) :
    ∫ z, (r * a z + b z + s * c z) ∂muN N = r * ∫ z, a z ∂muN N + ∫ z, b z ∂muN N + s * ∫ z, c z ∂muN N := by
  have h1 : ∫ z, (r * a z + b z) ∂muN N = r * ∫ z, a z ∂muN N + ∫ z, b z ∂muN N := (integral_add (ia.const_mul r) ib).trans (by rw [integral_const_mul])
  rw [← h1]
  exact (integral_add ((ia.const_mul r).add ib) (ic.const_mul s)).trans (by rw [integral_const_mul]; rfl)

section core

variable [NeZero N] (F : Core N)

/-- **The inequality on the core.** -/
theorem defect_core {g : ℝ} (hg : 0 < g) :
    ∑ j, ‖(g : ℂ) • cv (some (j, false)) F + ((g⁻¹ : ℝ) : ℂ) • klOp j (toQ F)‖ ^ 2 + 2 * (N * circ N id 0) * ‖cv none F‖ ^ 2 ≤
      g ^ 2 * ∑ i, (‖cv (some (i, true)) F‖ ^ 2 + ‖cv (some (i, false)) F‖ ^ 2) + g⁻¹ ^ 2 * ∑ i, ‖couple i (toQ F)‖ ^ 2 +
        N * circ N id 0 * ∑ i, ‖couple i (toQ F)‖ * ‖cv none F‖ + 4 * N * (circ N id 0 + (N + 1)) * ∑ i, ‖couple i (toQ F)‖ ^ 2 := by
  have hc : IsCore F.1 := F.2
  set κ := circ N id 0 with hκ
  let P : (Fin N → ℍ) → ℝ := fun z => ‖F.1 (cz z)‖ ^ 2
  have hP0 : ∀ z, 0 ≤ P z := fun z => sq_nonneg _
  have iP : Integrable P (muN N) := int_P F
  have nP : ‖cv none F‖ ^ 2 = ∫ z, P z ∂muN N := (norm_sq_int (cv_ae none F)).1
  -- the products with the squares
  have k2 : ∀ j, Integrable (fun z => kl j z ^ 2 * P z) (muN N) := fun j =>
    (norm_sq_int (kl_core_ae F j)).2.congr (ae_of_all _ fun z => by simp only [P]; rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs])
  have y2 : ∀ j, Integrable (fun z => yj j z ^ 2 * P z) (muN N) := fun j =>
    ((memLp_yj F j).integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun z => by simp only [P]; rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs])
  have g2 : ∀ i, ‖couple i (toQ F)‖ ^ 2 = ∫ z, gap i z ^ 2 * P z ∂muN N ∧ Integrable (fun z => gap i z ^ 2 * P z) (muN N) := fun i => by
    obtain ⟨a, b⟩ := norm_sq_int (gv_ae F i)
    have e : ∀ z, ‖((gap i z : ℝ) : ℂ) * F.1 (cz z)‖ ^ 2 = gap i z ^ 2 * P z := fun z => by
      simp only [P]; rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [e] at a b
    exact ⟨a, b⟩
  have g1 : ∀ i, Integrable (fun z => gap i z * P z) (muN N) ∧ ∫ z, gap i z * P z ∂muN N ≤ ‖couple i (toQ F)‖ * ‖cv none F‖ := fun i => by
    have hm : MemLp (fun z => ((gap i z : ℝ) : ℂ) * F.1 (cz z)) 2 (muN N) := (Lp.memLp (couple i (toQ F))).ae_eq (gv_ae F i)
    have e : ∀ z, (conj (F.1 (cz z)) * (((gap i z : ℝ) : ℂ) * F.1 (cz z))).re = gap i z * P z := fun z => by
      rw [mul_left_comm, Complex.re_ofReal_mul, Complex.conj_mul']; norm_cast
    have h1 := int_re hc.mem hm
    simp only [e] at h1
    refine ⟨h1, ?_⟩
    have h2 : (⟪cv none F, couple i (toQ F)⟫_ℂ).re = ∫ z, gap i z * P z ∂muN N := by
      rw [L2.inner_def]
      have h3 : ∫ z, ⟪cv none F z, couple i (toQ F) z⟫_ℂ ∂muN N = ∫ z, conj (F.1 (cz z)) * (((gap i z : ℝ) : ℂ) * F.1 (cz z)) ∂muN N := by
        refine integral_congr_ae ?_
        filter_upwards [cv_ae none F, gv_ae F i] with z a b
        rw [a, b, RCLike.inner_apply, mul_comm]; rfl
      rw [h3]
      refine (integral_re (hc.mem.star.integrable_mul hm)).symm.trans ?_
      exact integral_congr_ae (ae_of_all _ e)
    rw [← h2, mul_comm]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  -- one point
  let S : Fin N → (Fin N → ℍ) → ℝ := fun j z => kl j z * P z - κ * P z + g⁻¹ ^ 2 * (kl j z ^ 2 * P z) - yjD j z * P z + g⁻¹ ^ 2 * (yj j z ^ 2 * P z)
  have iS : ∀ j, Integrable (S j) (muN N) := fun j => ((((int_kl F j).sub (iP.const_mul κ)).add ((k2 j).const_mul _)).sub (int_yjD F j)).add ((y2 j).const_mul _)
  have hj : ∀ j, ‖(g : ℂ) • cv (some (j, false)) F + ((g⁻¹ : ℝ) : ℂ) • klOp j (toQ F)‖ ^ 2 ≤
      g ^ 2 * (‖cv (some (j, true)) F‖ ^ 2 + ‖cv (some (j, false)) F‖ ^ 2) + ∫ z, S j z ∂muN N := fun j => by
    obtain ⟨nx, ix⟩ := norm_sq_int (cv_ae (some (j, true)) F)
    obtain ⟨ny, iy⟩ := norm_sq_int (cv_ae (some (j, false)) F)
    have ea : ((g : ℂ) • cv (some (j, false)) F + ((g⁻¹ : ℝ) : ℂ) • klOp j (toQ F) : HN N) =ᵐ[muN N] fun z => (g : ℂ) * Dy j F.1 z + ((g⁻¹ : ℝ) : ℂ) * ((kl j z : ℂ) * F.1 (cz z)) := by
      filter_upwards [Lp.coeFn_add ((g : ℂ) • cv (some (j, false)) F) (((g⁻¹ : ℝ) : ℂ) • klOp j (toQ F)), Lp.coeFn_smul (g : ℂ) (cv (some (j, false)) F),
        Lp.coeFn_smul ((g⁻¹ : ℝ) : ℂ) (klOp j (toQ F)), cv_ae (some (j, false)) F, kl_core_ae F j] with z a b c d e
      rw [a, Pi.add_apply, b, c, Pi.smul_apply, Pi.smul_apply, d, e, smul_eq_mul, smul_eq_mul]
      rfl
    have hy : ‖(g : ℂ) • cv (some (j, false)) F + ((g⁻¹ : ℝ) : ℂ) • klOp j (toQ F)‖ ^ 2 =
        g ^ 2 * ‖cv (some (j, false)) F‖ ^ 2 + (∫ z, kl j z * P z ∂muN N - κ * ∫ z, P z ∂muN N) + g⁻¹ ^ 2 * ∫ z, kl j z ^ 2 * P z ∂muN N := by
      have e1 := core_dy F j
      rw [integral_add (int_kl_dy F j) (iP.const_mul _), integral_const_mul] at e1
      rw [(norm_sq_int ea).1, integral_congr_ae (ae_of_all _ fun z => norm_sq_comb hg.ne' (kl j z) (F.1 (cz z)) (Dy j F.1 z)), ny]
      refine (int_comb iy (int_kl_dy F j) (k2 j) (g ^ 2) (g⁻¹ ^ 2)).trans ?_
      have e2 : ∫ z, kl j z * (2 * (conj (F.1 (cz z)) * Dy j F.1 z).re) ∂muN N = ∫ z, kl j z * P z ∂muN N - κ * ∫ z, P z ∂muN N := by linarith
      rw [e2]
    have hx : 0 ≤ g ^ 2 * ‖cv (some (j, true)) F‖ ^ 2 - ∫ z, yjD j z * P z ∂muN N + g⁻¹ ^ 2 * ∫ z, yj j z ^ 2 * P z ∂muN N := by
      have e1 := core_dx F j
      rw [integral_add (int_yj_dx F j) (int_yjD F j)] at e1
      have h0 : 0 ≤ ∫ z, ‖(g : ℂ) * Dx j F.1 z + ((g⁻¹ : ℝ) : ℂ) * ((yj j z : ℂ) * F.1 (cz z))‖ ^ 2 ∂muN N := integral_nonneg fun z => sq_nonneg _
      rw [integral_congr_ae (ae_of_all _ fun z => norm_sq_comb hg.ne' (yj j z) (F.1 (cz z)) (Dx j F.1 z))] at h0
      replace h0 := h0.trans (le_of_eq (int_comb ix (int_yj_dx F j) (y2 j) (g ^ 2) (g⁻¹ ^ 2)))
      have e2 : ∫ z, yj j z * (2 * (conj (F.1 (cz z)) * Dx j F.1 z).re) ∂muN N = -∫ z, yjD j z * P z ∂muN N := by linarith
      rw [e2, ← nx, ← sub_eq_add_neg] at h0
      exact h0
    have hS : ∫ z, S j z ∂muN N = ∫ z, kl j z * P z ∂muN N - κ * ∫ z, P z ∂muN N + g⁻¹ ^ 2 * ∫ z, kl j z ^ 2 * P z ∂muN N - ∫ z, yjD j z * P z ∂muN N +
        g⁻¹ ^ 2 * ∫ z, yj j z ^ 2 * P z ∂muN N := by
      have i1 := (int_kl F j).sub (iP.const_mul κ)
      have i2 := i1.add ((k2 j).const_mul (g⁻¹ ^ 2))
      have i3 := i2.sub (int_yjD F j)
      refine (integral_add i3 ((y2 j).const_mul (g⁻¹ ^ 2))).trans ?_
      rw [integral_const_mul]
      congr 1
      refine (integral_sub i2 (int_yjD F j)).trans ?_
      congr 1
      refine (integral_add i1 ((k2 j).const_mul (g⁻¹ ^ 2))).trans ?_
      rw [integral_const_mul]
      congr 1
      refine (integral_sub (int_kl F j) (iP.const_mul κ)).trans ?_
      rw [integral_const_mul]
    rw [hy, hS]
    linarith
  -- all points
  let U : (Fin N → ℍ) → ℝ := fun z => -(2 * (N * κ)) * P z + (∑ i, N * κ * (gap i z * P z) + ∑ i, (g⁻¹ ^ 2 + 4 * N * (κ + (N + 1))) * (gap i z ^ 2 * P z))
  have iU1 : Integrable (fun z => ∑ i, N * κ * (gap i z * P z)) (muN N) := integrable_finsetSum _ fun i _ => (g1 i).1.const_mul _
  have iU2 : Integrable (fun z => ∑ i, (g⁻¹ ^ 2 + 4 * N * (κ + (N + 1))) * (gap i z ^ 2 * P z)) (muN N) := integrable_finsetSum _ fun i _ => (g2 i).2.const_mul _
  have iU : Integrable U (muN N) := (iP.const_mul _).add (iU1.add iU2)
  have hSU : ∫ z, ∑ j, S j z ∂muN N ≤ ∫ z, U z ∂muN N := by
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => iS j) iU ?_
    filter_upwards [ae_mem_tile N] with z hz
    have a1 : ∑ j, kl j z = 0 := sum_act_id (lgV z)
    have a2 : ∑ j, kl j z ^ 2 = ∑ i, (lgV z i - lgV z (finRotate N i)) ^ 2 := sum_act_id_sq (lgV z)
    have a3 : ∑ j, yj j z ^ 2 ≤ _ := sum_acr_sq z
    have a4 : _ ≤ ∑ j, yjD j z := sum_acrD hz
    rw [Finset.sum_sub_distrib, ← a2] at a3
    rw [← hκ, coupling] at a4
    have e1 : ∑ j, S j z = (∑ j, kl j z - N * κ + g⁻¹ ^ 2 * ∑ j, kl j z ^ 2 - ∑ j, yjD j z + g⁻¹ ^ 2 * ∑ j, yj j z ^ 2) * P z := by
      simp only [S]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have e2 : U z = (-(2 * (N * κ)) + N * κ * ∑ i, gap i z + (g⁻¹ ^ 2 + 4 * N * (κ + (N + 1))) * ∑ i, gap i z ^ 2) * P z := by
      simp only [U]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
      ring
    show ∑ j, S j z ≤ U z
    rw [e1, e2, a1]
    refine mul_le_mul_of_nonneg_right ?_ (hP0 z)
    have a5 := mul_le_mul_of_nonneg_left a3 (sq_nonneg g⁻¹)
    linarith
  have hU : ∫ z, U z ∂muN N = -(2 * (N * κ)) * ∫ z, P z ∂muN N + (∑ i, N * κ * ∫ z, gap i z * P z ∂muN N + ∑ i, (g⁻¹ ^ 2 + 4 * N * (κ + (N + 1))) * ∫ z, gap i z ^ 2 * P z ∂muN N) := by
    refine (integral_add (iP.const_mul _) (iU1.add iU2)).trans ?_
    rw [integral_const_mul]
    congr 1
    refine (integral_add iU1 iU2).trans ?_
    rw [integral_finsetSum _ fun i _ => (g1 i).1.const_mul _, integral_finsetSum _ fun i _ => (g2 i).2.const_mul _]
    simp only [integral_const_mul]
  have hκ0 : 0 ≤ κ := circ_zero_nonneg
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hj j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← integral_finsetSum _ fun j _ => iS j] at h1
  have h2 : ∑ i, N * κ * ∫ z, gap i z * P z ∂muN N ≤ N * κ * ∑ i, ‖couple i (toQ F)‖ * ‖cv none F‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (g1 i).2 (by positivity)
  have h3 : ∑ i, (g⁻¹ ^ 2 + 4 * N * (κ + (N + 1))) * ∫ z, gap i z ^ 2 * P z ∂muN N = (g⁻¹ ^ 2 + 4 * N * (κ + (N + 1))) * ∑ i, ‖couple i (toQ F)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(g2 i).1]
  rw [hU, h3, ← nP] at hSU
  linarith

end core

/-- `a_j = g y_j ∂_{y_j} + g⁻¹ (K log y)_j` on the form domain. -/
def aj [NeZero N] (g : ℝ) (q : QN N) (j : Fin N) : HN N := (g : ℂ) • (q : GS N) (some (j, false)) + ((g⁻¹ : ℝ) : ℂ) • klOp j q

theorem aj_ae [NeZero N] (g : ℝ) (q : QN N) (j : Fin N) : (aj g q j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (g : ℂ) * (q : GS N) (some (j, false)) z +
    ((g⁻¹ * act id (fun k => Real.log (z k).im) j : ℝ) : ℂ) * embN N q z := by
  filter_upwards [Lp.coeFn_add ((g : ℂ) • (q : GS N) (some (j, false))) (((g⁻¹ : ℝ) : ℂ) • klOp j q), Lp.coeFn_smul (g : ℂ) ((q : GS N) (some (j, false))),
    Lp.coeFn_smul ((g⁻¹ : ℝ) : ℂ) (klOp j q), klOp_ae j q] with z a b c d
  rw [aj, a, Pi.add_apply, b, c, Pi.smul_apply, Pi.smul_apply, d, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rfl

/-- **The defect of a state is at most its energy minus the zero-point energy of the string**, up to the distances of the neighbours. -/
theorem defect_form [NeZero N] {g : ℝ} (hg : 0 < g) (q : QN N) :
    ∑ j, ‖aj g q j‖ ^ 2 + 2 * (N * circ N id 0) * ‖embN N q‖ ^ 2 ≤
      g ^ 2 * ∑ i, (‖(q : GS N) (some (i, true))‖ ^ 2 + ‖(q : GS N) (some (i, false))‖ ^ 2) + g⁻¹ ^ 2 * ∑ i, ‖couple i q‖ ^ 2 +
        N * circ N id 0 * ∑ i, ‖couple i q‖ * ‖embN N q‖ + 4 * N * (circ N id 0 + (N + 1)) * ∑ i, ‖couple i q‖ ^ 2 := by
  have hc : ∀ k : Comp N, Continuous fun u : QN N => (u : GS N) k := continuous_compQ
  refine (dense_toQ (N := N)).induction_on (p := fun q => ∑ j, ‖aj g q j‖ ^ 2 + 2 * (N * circ N id 0) * ‖embN N q‖ ^ 2 ≤
      g ^ 2 * ∑ i, (‖(q : GS N) (some (i, true))‖ ^ 2 + ‖(q : GS N) (some (i, false))‖ ^ 2) + g⁻¹ ^ 2 * ∑ i, ‖couple i q‖ ^ 2 +
        N * circ N id 0 * ∑ i, ‖couple i q‖ * ‖embN N q‖ + 4 * N * (circ N id 0 + (N + 1)) * ∑ i, ‖couple i q‖ ^ 2) q ?_ fun F => defect_core F hg
  refine isClosed_le ?_ ?_
  · unfold aj; fun_prop
  · fun_prop

/-! ## 4. The vacuum -/

section vacuum

variable {κ : Type*} (T : WaveSystem κ) (N) [NeZero N]

/-- The energy of the vacuum in the units of the string. -/
theorem vac_energy {g : ℝ} (hg : 0 < g) : ∃ q : QN N, embN N q = vac T N (cpl_nonneg g) ∧ g ^ 2 * lamN T N 0 (g ^ 4)⁻¹ =
    g ^ 2 * ∑ i, (‖(q : GS N) (some (i, true))‖ ^ 2 + ‖(q : GS N) (some (i, false))‖ ^ 2) + g⁻¹ ^ 2 * ∑ i, ‖couple i q‖ ^ 2 := by
  obtain ⟨u, h1, h2⟩ := isGround_vac T N (cpl_nonneg g)
  refine ⟨u, h1, ?_⟩
  have h3 := IsGround.energy h1 h2
  have h4 : ‖embN N u‖ = 1 := by rw [h1, norm_vac]
  have h5 : (⟪u, coupOp N u⟫_ℂ).re = ∑ i, ‖couple i u‖ ^ 2 := by
    rw [inner_coupOp_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [re_inner_pert, norm_QN', h4, h5] at h3
  have h6 : lamN T N 0 (g ^ 4)⁻¹ = ∑ i, (‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (i, false))‖ ^ 2) + (g ^ 4)⁻¹ * ∑ i, ‖couple i u‖ ^ 2 := by linarith
  rw [h6]
  field_simp

/-- With the upper bound the neighbours of the vacuum are within `O(g)`. -/
theorem vac_close {g B : ℝ} (hg : 0 < g) {q : QN N} (hB : g ^ 2 * lamN T N 0 (g ^ 4)⁻¹ ≤ B) (hq : g ^ 2 * lamN T N 0 (g ^ 4)⁻¹ =
    g ^ 2 * ∑ i, (‖(q : GS N) (some (i, true))‖ ^ 2 + ‖(q : GS N) (some (i, false))‖ ^ 2) + g⁻¹ ^ 2 * ∑ i, ‖couple i q‖ ^ 2) :
    0 ≤ B ∧ ∑ i, ‖couple i q‖ ^ 2 ≤ g ^ 2 * B ∧ ∀ i, ‖couple i q‖ ≤ g * √B := by
  have h1 : 0 ≤ ∑ i, (‖(q : GS N) (some (i, true))‖ ^ 2 + ‖(q : GS N) (some (i, false))‖ ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ i, ‖couple i q‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : g⁻¹ ^ 2 * ∑ i, ‖couple i q‖ ^ 2 ≤ B := by nlinarith [mul_nonneg (sq_nonneg g) h1]
  have hB0 : 0 ≤ B := le_trans (by positivity) h3
  have h4 : ∑ i, ‖couple i q‖ ^ 2 ≤ g ^ 2 * B := by
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg g)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hg.ne', one_pow, one_mul] at this
  refine ⟨hB0, h4, fun i => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, Real.sq_sqrt hB0]
  exact (Finset.single_le_sum (f := fun i => ‖couple i q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h4

end vacuum

end RH.GravityLaw.FreeString.Bond

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime Bond

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-- **In the vacuum the heights of two tables differ by `O(g)`**, given the upper bound of the energy. -/
theorem spread_of_upper {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] (h : GroundUpper T N) : Spread T N := by
  obtain ⟨g₀, hg0, H⟩ := h 1 one_pos
  set B := 2 * ∑ k ∈ Finset.range N, nu N k + 1 with hB
  refine ⟨N * √B, g₀, by positivity, hg0, fun g hg hgg i j => ?_⟩
  obtain ⟨q, h1, h2⟩ := vac_energy N T hg
  obtain ⟨-, -, h3⟩ := vac_close N T hg (H g hg hgg) h2
  have hc : Continuous fun z : Fin N → ℍ => lgV z i - lgV z j := ((continuous_apply i).comp continuous_lgV).sub ((continuous_apply j).comp continuous_lgV)
  obtain ⟨M, hM, hn⟩ := exists_mult hc fun z => (chain (lgV z) i j).trans (Finset.sum_le_sum fun k _ => step_le_gap z k)
  refine ⟨((g⁻¹ : ℝ) : ℂ) • M q, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul ((g⁻¹ : ℝ) : ℂ) (M q), hM q] with z a b
    rw [a, Pi.smul_apply, b, smul_eq_mul, h1, ← mul_assoc, ← Complex.ofReal_mul, div_eq_inv_mul]
    rfl
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hg]
    refine (hn q).trans ((Finset.sum_le_sum fun k _ => h3 k).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **The lowering operators of the string annihilate the vacuum in the limit**, given the upper bound of the energy. -/
theorem defectSmall_of_upper {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] (h : GroundUpper T N) : DefectSmall T N := fun δ hδ => by
  obtain ⟨g₁, hg1, H⟩ := h (min (δ / 2) 1) (by positivity)
  set τ := ∑ k ∈ Finset.range N, nu N k with hτ
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun k hk => nu_nonneg (Finset.mem_range.1 hk)
  set B := 2 * τ + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  set C := 4 * N * (circ N id 0 + (N + 1)) with hC
  have hC0 : 0 ≤ C := by have := circ_zero_nonneg (N := N); positivity
  set D := τ * (N * √B) + C * B + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min g₁ (min 1 (δ / (2 * D))), by positivity, fun g hg hgg => ?_⟩
  have a1 : g < g₁ := hgg.trans_le (min_le_left _ _)
  have a2 : g < 1 := hgg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : g < δ / (2 * D) := hgg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hE := H g hg a1
  obtain ⟨q, h1, h2⟩ := vac_energy N T hg
  obtain ⟨-, h4, h3⟩ := vac_close N T (B := B) hg (hE.trans (by linarith [min_le_right (δ / 2) 1])) h2
  refine ⟨q, h1, aj g q, aj_ae g q, ?_⟩
  have h5 := defect_form hg q
  have h6 : ‖embN N q‖ = 1 := by rw [h1, norm_vac]
  rw [h6, ← h2, trace_eq, ← hC, ← hτ, one_pow, mul_one] at h5
  simp only [mul_one] at h5
  have h7 : ∑ i, ‖couple i q‖ ≤ N * (g * √B) := by
    refine (Finset.sum_le_sum fun k _ => h3 k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h8 := mul_le_mul_of_nonneg_left h7 hτ0
  have h9 := mul_le_mul_of_nonneg_left h4 hC0
  have h10 : C * (g ^ 2 * B) ≤ C * (g * B) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB0) hC0
    nlinarith
  have h11 : g * D ≤ δ / 2 := by
    rw [lt_div_iff₀ (by positivity)] at a3
    linarith
  have h12 : g * D = τ * (N * (g * √B)) + C * (g * B) + g := by rw [hD]; ring
  have h13 := min_le_left (δ / 2) 1
  linarith

end RH.GravityLaw.FreeString
