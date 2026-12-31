import Vendor.Whole.Dec30.FreeString.Circ

/-!
# The kicks of the vacuum evolve as those of a free string

The proof is section 3 of `NOTES.md`. `u_j = log y_j`, `K = act id`, `ψ_c = e^{i ∑ c_j u_j/g} Ω`.

* `ibp`: one integration by parts in the height of a table, `⟪y ∂_y u, v⟫ + ⟪u, y ∂_y v⟫ = ⟪u, v⟫` on the form domain. The right side comes from the density
  `dx dy/y²`; the walls and the cusp give nothing.
* `weak_kick`: the energy form on a kicked state of lowest energy, exactly. The coupling and the lowest energy drop out.
* `duhamel`: if the coefficients of `x` obey `ẋ_m = −E_m x_m + R_m` with `‖R‖ ≤ K`, then `x(s)` is within `K s` of `e^{−sE} x(0)`.
* `hasDerivAt_kick`: the derivative of a kick that moves without total momentum. `drift_eq`: it is the height term of `weak_kick`, up to the lowering operators.
* `heat_kick_le`: `‖e^{−sh} ψ_c − e^{−D(s)} ψ_{c(s)}‖ ≤ (g |∑ c_j| + 2 |c| (∑ ‖a_j‖²)^{1/2}) s`, for every `g > 0`.
* **`oneStep_of`**: `DefectSmall` and `Spread` give `OneStep`. **`nearRest_of`**: `Spread` gives `NearRest`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. One integration by parts in the height -/

section table

variable {g f : ℂ → ℂ}

/-- The derivative of `ḡ f / y` in the height. -/
def hden (g f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ)⁻¹ * (conj (py g p) * f (p.1 + p.2 * Complex.I) + conj (g (p.1 + p.2 * Complex.I)) * py f p) -
    ((p.2 : ℂ) ^ 2)⁻¹ * (conj (g (p.1 + p.2 * Complex.I)) * f (p.1 + p.2 * Complex.I))

variable (hg : ContDiffOn ℝ 1 g upper) (hf : ContDiffOn ℝ 1 f upper)
include hg hf

theorem cont_pt {h : ℂ → ℂ} (hh : ContDiffOn ℝ 1 h upper) : ContinuousOn (fun p : ℝ × ℝ => h (p.1 + p.2 * Complex.I)) {p | 0 < p.2} :=
  hh.continuousOn.comp continuous_pt.continuousOn mapsTo_pt

theorem cont_inv : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ)⁻¹) {p | 0 < p.2} :=
  (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 : ℂ)).continuousOn.inv₀ fun p hp => by
    have hp : 0 < p.2 := hp
    exact_mod_cast hp.ne'

theorem cont_hden : ContinuousOn (hden g f) {p | 0 < p.2} := by
  have i1 := cont_inv hg hf
  have i2 : ContinuousOn (fun p : ℝ × ℝ => ((p.2 : ℂ) ^ 2)⁻¹) {p | 0 < p.2} := (i1.pow 2).congr fun p _ => (inv_pow _ _).symm
  have cg := Complex.continuous_conj.comp_continuousOn (cont_pt hg hf hg)
  have cg' := Complex.continuous_conj.comp_continuousOn (continuousOn_py hg)
  exact (i1.mul ((cg'.mul (cont_pt hg hf hf)).add (cg.mul (continuousOn_py hf)))).sub (i2.mul (cg.mul (cont_pt hg hf hf)))

theorem integral_hden (hw : Walls g) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, hden g f p = ∫ x in Ioo (0 : ℝ) (1 / 2), (Y : ℂ)⁻¹ * (conj (g (x + Y * Complex.I)) * f (x + Y * Complex.I)) := by
  rw [integral_trunc_y (integrableOn_trunc (cont_hden hg hf) Y)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 / 2 := hx.2
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  have ha : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hpos
  have hs := Real.sq_sqrt hpos.le
  have hle : √(1 - x ^ 2) ≤ Y := by
    refine le_trans (Real.sqrt_le_one.2 ?_) hY
    nlinarith
  have hl : g (x + (√(1 - x ^ 2) : ℝ) * Complex.I) = 0 :=
    hw x _ hx0.le hx1.le ha (by rw [hs]; linarith) (Or.inr (Or.inr (by rw [hs]; ring)))
  have hy0 : ∀ y ∈ Icc (√(1 - x ^ 2)) Y, 0 < y := fun y hy => lt_of_lt_of_le ha hy.1
  have hIcc : uIcc (√(1 - x ^ 2)) Y = Icc (√(1 - x ^ 2)) Y := uIcc_of_le hle
  have hd : ∀ y ∈ uIcc (√(1 - x ^ 2)) Y,
      HasDerivAt (fun y : ℝ => (y : ℂ)⁻¹ * (conj (g (x + y * Complex.I)) * f (x + y * Complex.I))) (hden g f (x, y)) y := by
    intro y hy
    rw [hIcc] at hy
    have h0 : (y : ℂ) ≠ 0 := by exact_mod_cast (hy0 y hy).ne'
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)⁻¹) (-((y : ℂ) ^ 2)⁻¹) y := by
      have k : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := HasDerivAt.ofReal_comp (hasDerivAt_id y)
      exact (HasDerivAt.fun_inv k h0).congr_deriv (by rw [neg_div, one_div])
    have h2 : HasDerivAt (fun y : ℝ => conj (g (x + y * Complex.I))) (conj (py g (x, y))) y := (hasDerivAt_py hg (hy0 y hy) x).star
    refine (HasDerivAt.fun_mul h1 (HasDerivAt.fun_mul h2 (hasDerivAt_py hf (hy0 y hy) x))).congr_deriv ?_
    simp only [hden]
    ring
  have hc : ContinuousOn (fun y : ℝ => hden g f (x, y)) (Icc (√(1 - x ^ 2)) Y) :=
    (cont_hden hg hf).comp (by fun_prop) fun y hy => hy0 y hy
  show ∫ y in Ioo (√(1 - x ^ 2)) Y, hden g f (x, y) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hIcc ▸ hc).intervalIntegrable, hl]
  simp

/-- **`ḡ f / y` has no flux**: the integral of its derivative in the height over the table is `0`, for `g` that vanishes on the walls. -/
theorem integral_hden_table (hw : Walls g) (hMg : IntegrableOn (fun p : ℝ × ℝ => ‖g (p.1 + p.2 * Complex.I)‖ ^ 2) table)
    (hMf : IntegrableOn (fun p : ℝ × ℝ => ‖f (p.1 + p.2 * Complex.I)‖ ^ 2) table) (hD : IntegrableOn (hden g f) table) :
    ∫ p in table, hden g f p = 0 := by
  have hmono : Monotone trunc := fun a b hab p hp => ⟨hp.1, lt_of_lt_of_le hp.2 hab⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := hden g f) measurableSet_trunc hmono
    (by rw [iUnion_trunc]; exact hD)
  rw [iUnion_trunc] at hlim
  have hlim' : Tendsto (fun Y : ℝ => ∫ x in Ioo (0 : ℝ) (1 / 2), (Y : ℂ)⁻¹ * (conj (g (x + Y * Complex.I)) * f (x + Y * Complex.I))) atTop
      (𝓝 (∫ p in table, hden g f p)) :=
    hlim.congr' (by filter_upwards [eventually_ge_atTop 1] with Y hY using integral_hden hg hf hw hY)
  have hflux : IntegrableOn (fun p : ℝ × ℝ => (p.2 : ℂ)⁻¹ * (conj (g (p.1 + p.2 * Complex.I)) * f (p.1 + p.2 * Complex.I))) table := by
    refine Integrable.mono' (hMg.add hMf) (((cont_inv hg hf).mul ((Complex.continuous_conj.comp_continuousOn (cont_pt hg hf hg)).mul (cont_pt hg hf hf))).mono
      table_subset_upper |>.aestronglyMeasurable measurableSet_table) ?_
    filter_upwards [ae_restrict_mem measurableSet_table] with p hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have h5 : 1 / 2 < p.2 := by nlinarith
    have h6 : p.2⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h3 (by norm_num)]; linarith
    simp only [norm_mul, norm_inv, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg h3.le, Pi.add_apply]
    have h7 := mul_nonneg (norm_nonneg (g (p.1 + p.2 * Complex.I))) (norm_nonneg (f (p.1 + p.2 * Complex.I)))
    calc _ ≤ 2 * (‖g (p.1 + p.2 * Complex.I)‖ * ‖f (p.1 + p.2 * Complex.I)‖) := mul_le_mul_of_nonneg_right h6 h7
      _ ≤ _ := by nlinarith [sq_nonneg (‖g (p.1 + p.2 * Complex.I)‖ - ‖f (p.1 + p.2 * Complex.I)‖)]
  have hB : IntegrableOn (fun Y : ℝ => ∫ x in Ioo (0 : ℝ) (1 / 2), (Y : ℂ)⁻¹ * (conj (g (x + Y * Complex.I)) * f (x + Y * Complex.I))) (Ioi 1) := by
    have hs := hflux.mono_set strip_subset
    unfold IntegrableOn at hs
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hs
    exact hs.integral_prod_right
  refine IntegrableAtFilter.eq_zero_of_tendsto ⟨Ioi 1, Ioi_mem_atTop 1, hB⟩ (fun s hs => ?_) hlim'
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
  rw [← top_le_iff, ← Real.volume_Ici (a := b)]
  exact measure_mono hb

/-- **One integration by parts in the height on the tile**: `∫ (y ∂_y ḡ · f + ḡ · y ∂_y f) = ∫ ḡ f` for the hyperbolic area. -/
theorem ibp_tile (hw : Walls g) (hwf : Walls f) (hEg : Integrable (fun z : ℍ => ((eden g z : ℝ) : ℂ)) muT)
    (hEf : Integrable (fun z : ℍ => ((eden f z : ℝ) : ℂ)) muT)
    (h1 : Integrable (fun z : ℍ => (z.im : ℂ) * (conj (py g (z.re, z.im)) * f z + conj (g z) * py f (z.re, z.im))) muT)
    (h2 : Integrable (fun z : ℍ => conj (g z) * f z) muT) :
    ∫ z : ℍ, (z.im : ℂ) * (conj (py g (z.re, z.im)) * f z + conj (g z) * py f (z.re, z.im)) ∂muT = ∫ z : ℍ, conj (g z) * f z ∂muT := by
  let H : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) * (conj (py g p) * f (p.1 + p.2 * Complex.I) + conj (g (p.1 + p.2 * Complex.I)) * py f p) -
    conj (g (p.1 + p.2 * Complex.I)) * f (p.1 + p.2 * Complex.I)
  have cg := Complex.continuous_conj.comp_continuousOn (cont_pt hg hf hg)
  have cg' := Complex.continuous_conj.comp_continuousOn (continuousOn_py hg)
  have cH : ContinuousOn H {p | 0 < p.2} :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 : ℂ)).continuousOn.mul ((cg'.mul (cont_pt hg hf hf)).add (cg.mul (continuousOn_py hf)))).sub
      (cg.mul (cont_pt hg hf hf))
  have eH : (fun z : ℍ => (z.im : ℂ) * (conj (py g (z.re, z.im)) * f z + conj (g z) * py f (z.re, z.im)) - conj (g z) * f z) =
      fun z : ℍ => H (z.re, z.im) := by
    funext z
    simp only [H, coe_xy]
  have kH : ∀ p ∈ table, H p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = hden g f p := fun p hp => by
    have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (table_subset_upper hp).ne'
    simp only [H, hden]
    push_cast
    field_simp
  have iH := h1.sub h2
  have iH' : Integrable (fun z : ℍ => H (z.re, z.im)) muT := by rw [← eH]; exact iH
  rw [integrable_tile_iff cH] at iH'
  have iD := (integrableOn_congr_fun kH measurableSet_table).1 iH'
  have mH : AEStronglyMeasurable H (volume.restrict table) := (cH.mono table_subset_upper).aestronglyMeasurable measurableSet_table
  have e1 : ∫ z : ℍ, H (z.re, z.im) ∂muT = ∫ p in table, H p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) := WeylLaw.integral_tile (mH.mono_ac WeylLaw.hypA_ac)
  rw [setIntegral_congr_fun measurableSet_table kH, integral_hden_table hg hf hw (integrableOn_mass hg hw (energy_of_eden (f := fun _ => 0) hg contDiffOn_const hg hEg))
    (integrableOn_mass hf hwf (energy_of_eden (f := fun _ => 0) hf contDiffOn_const hf hEf)) iD, ← eH] at e1
  rw [← sub_eq_zero, ← integral_sub h1 h2]
  exact e1

end table

variable {N : ℕ}

/-- On the core: `⟪y_i ∂_{y_i} F, K⟫ + ⟪F, y_i ∂_{y_i} K⟫ = ⟪F, K⟫`. -/
theorem ibp_core (i : Fin N) (F K : Core N) :
    ⟪cv (some (i, false)) F, cv none K⟫_ℂ + ⟪cv none F, cv (some (i, false)) K⟫_ℂ = ⟪cv none F, cv none K⟫_ℂ := by
  have hF : IsCore F.1 := F.2
  have hK : IsCore K.1 := K.2
  have i1 : Integrable (fun z => conj (Dy i F.1 z) * K.1 (cz z)) (muN N) := (hF.memy i).star.integrable_mul hK.mem
  have i2 : Integrable (fun z => conj (F.1 (cz z)) * Dy i K.1 z) (muN N) := hF.mem.star.integrable_mul (hK.memy i)
  have i3 : Integrable (fun z => conj (F.1 (cz z)) * K.1 (cz z)) (muN N) := hF.mem.star.integrable_mul hK.mem
  have hE : ∀ {h : (Fin N → ℂ) → ℂ}, IsCore h → Integrable (fun z => ((eden (sl h (cz z) i) (z i) : ℝ) : ℂ)) (muN N) := by
    intro h hh
    have jx : Integrable (fun z => conj (Dx i h z) * Dx i h z) (muN N) := (hh.memx i).star.integrable_mul (hh.memx i)
    have jy : Integrable (fun z => conj (Dy i h z) * Dy i h z) (muN N) := (hh.memy i).star.integrable_mul (hh.memy i)
    refine (jx.add jy).congr (ae_of_all _ fun z => ?_)
    show conj (Dx i h z) * Dx i h z + conj (Dy i h z) * Dy i h z = _
    rw [Complex.conj_mul', Complex.conj_mul']
    simp only [eden, Dx, Dy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (z i).im_pos]
    push_cast
    ring
  have hP : ∀ z : Fin N → ℍ, conj (Dy i F.1 z) * K.1 (cz z) + conj (F.1 (cz z)) * Dy i K.1 z =
      ((z i).im : ℂ) * (conj (py (sl F.1 (cz z) i) ((z i).re, (z i).im)) * sl K.1 (cz z) i (z i) +
        conj (sl F.1 (cz z) i (z i)) * py (sl K.1 (cz z) i) ((z i).re, (z i).im)) := fun z => by
    rw [sl_self, sl_self]
    simp only [Dy, map_mul, Complex.conj_ofReal]
    ring
  have key : ∫ z, (conj (Dy i F.1 z) * K.1 (cz z) + conj (F.1 (cz z)) * Dy i K.1 z) ∂muN N = ∫ z, conj (F.1 (cz z)) * K.1 (cz z) ∂muN N := by
    have i4 := (i1.add i2).congr (ae_of_all _ hP)
    rw [integral_congr_ae (ae_of_all _ hP)]
    refine integral_slice_eq' i4 i3 (hE hF) (hE hK) i fun z hz h1 h2 h3 h4 => ?_
    simp only [F_update, sl_update, Function.update_self] at h1 h2 h3 h4 ⊢
    exact ibp_tile (sl_contDiffOn hF.c1 (cz_mem z) i) (sl_contDiffOn hK.c1 (cz_mem z) i) (hF.walls i z hz) (hK.walls i z hz) h3 h4 h1 h2
  have hD : ∀ c c', ⟪cv c F, cv c' K⟫_ℂ = ∫ z, conj (comp F.1 c z) * comp K.1 c' z ∂muN N := fun c c' => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cv_ae c F, cv_ae c' K] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hD, hD, hD]
  exact (integral_add i1 i2).symm.trans key

/-- **One integration by parts in the height of a table**, on the whole form domain: the density `dx dy/y²` gives the right side. -/
theorem ibp (i : Fin N) (u v : QN N) :
    ⟪(u : GS N) (some (i, false)), embN N v⟫_ℂ + ⟪embN N u, (v : GS N) (some (i, false))⟫_ℂ = ⟪embN N u, embN N v⟫_ℂ := by
  have hc : ∀ k, Continuous fun u : QN N => (u : GS N) k := fun k => continuous_compQ k
  refine (dense_toQ (N := N)).induction_on (p := fun u => ⟪(u : GS N) (some (i, false)), embN N v⟫_ℂ + ⟪embN N u, (v : GS N) (some (i, false))⟫_ℂ =
    ⟪embN N u, embN N v⟫_ℂ) u ?_ fun F => ?_
  · exact isClosed_eq (((hc _).inner continuous_const).add ((hc none).inner continuous_const)) ((hc none).inner continuous_const)
  refine (dense_toQ (N := N)).induction_on (p := fun v => ⟪(toQ F : GS N) (some (i, false)), embN N v⟫_ℂ + ⟪embN N (toQ F), (v : GS N) (some (i, false))⟫_ℂ =
    ⟪embN N (toQ F), embN N v⟫_ℂ) v ?_ fun K => ibp_core i F K
  exact isClosed_eq ((continuous_const.inner (hc none)).add (continuous_const.inner (hc _))) (continuous_const.inner (hc none))

/-! ## 2. The energy form on a kicked state -/

section weak

variable (c : Fin N → ℝ)

/-- The phase `∑_j c_j log y_j`. -/
abbrev hPhase : C(Fin N → ℍ, ℝ) := phiC logIm_contDiffOn c

theorem hPhase_apply (z : Fin N → ℍ) : hPhase c z = ∑ j, c j * Real.log (z j).im := rfl

theorem gradM_across (j : Fin N) (F : HN N) : gradM logIm_contDiffOn logIm_slope c (some (j, true)) F = 0 := by
  refine Lp.ext ?_
  filter_upwards [gradM_ae logIm_contDiffOn logIm_slope c (some (j, true)) F, Lp.coeFn_zero ℂ 2 (muN N)] with z h1 h2
  have h3 : (z j).im * fderiv ℝ logIm (z j) 1 = 0 := (fderiv_logIm (z j) 1).trans Complex.one_im
  rw [h1, h2]
  simp only [gphi, h3]
  simp

theorem gradM_up (j : Fin N) (F : HN N) : gradM logIm_contDiffOn logIm_slope c (some (j, false)) F = (c j : ℂ) • F := by
  refine Lp.ext ?_
  filter_upwards [gradM_ae logIm_contDiffOn logIm_slope c (some (j, false)) F, Lp.coeFn_smul (c j : ℂ) F] with z h1 h2
  have h3 : (z j).im * fderiv ℝ logIm (z j) Complex.I = 1 := (fderiv_logIm (z j) Complex.I).trans Complex.I_im
  rw [h1, h2]
  simp only [gphi, h3, mul_one]
  rfl

variable {κ : Type*} (T : WaveSystem κ)
include T

theorem exists_kick (q : QN N) : ∃ p : QN N, embN N p = phaseOp (hPhase c) (embN N q) := by
  obtain ⟨m, -, hm, -, -⟩ := exp_form T logIm_contDiffOn logIm_slope c (hPhase c) (ae_of_all _ fun _ => rfl)
  exact ⟨m q, hm q⟩

/-- **The energy form on a kicked state of lowest energy.** With `ψ = e^{is} Ω`, `s = ∑ c_j log y_j`:
`⟪b, M ψ⟫ − (1 + λ_0) ⟪b, ψ⟫ = ⟪b, e^{is} (∑ c_j² Ω + i ∑ c_j Ω − 2i ∑ c_j y_j ∂_{y_j} Ω)⟫`. -/
theorem weak_kick {ε l : ℝ} {q p : QN N} (hq : ∀ w : QN N, ⟪w, formM N ε q⟫_ℂ = (l : ℂ) * ⟪embN N w, embN N q⟫_ℂ)
    (hp : embN N p = phaseOp (hPhase c) (embN N q)) (b : QN N) :
    ⟪b, formM N ε p⟫_ℂ - (l : ℂ) * ⟪embN N b, embN N p⟫_ℂ = ⟪embN N b, phaseOp (hPhase c) ((((∑ j, c j ^ 2 : ℝ) : ℂ) + Complex.I * ((∑ j, c j : ℝ) : ℂ)) • embN N q -
      (2 * Complex.I) • ∑ j, (c j : ℂ) • (q : GS N) (some (j, false)))⟫_ℂ := by
  have hs : ∀ᵐ z ∂muN N, hPhase c z = phi logIm c (cz z) := ae_of_all _ fun _ => rfl
  obtain ⟨b', hb'⟩ : ∃ b' : QN N, embN N b' = phaseOp (-hPhase c) (embN N b) := by
    obtain ⟨b', h⟩ := exists_kick (fun j => -c j) T b
    exact ⟨b', h.trans (congrArg (fun s => phaseOp s (embN N b)) (phiC_neg logIm_contDiffOn c))⟩
  have h1 := comm_exact logIm_contDiffOn logIm_slope T c (hPhase c) hs ε (p := b) (q := q) (p' := b') (q' := p) hb' hp
  have adj : ∀ F : HN N, ⟪embN N b', F⟫_ℂ = ⟪embN N b, phaseOp (hPhase c) F⟫_ℂ := fun F => by rw [hb', phaseOp_adjoint, neg_neg]
  have h2 : ∀ j, (p : GS N) (some (j, false)) = phaseOp (hPhase c) ((q : GS N) (some (j, false)) + Complex.I • (c j : ℂ) • embN N q) := fun j => by
    rw [phase_comp T logIm_contDiffOn logIm_slope c (hPhase c) hs hp, gradM_up]
  rw [hq, adj, ← hp] at h1
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, gradM_none, gradM_across, gradM_up, adj, map_zero, map_smul, inner_zero_left, inner_zero_right, sub_zero, zero_add,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  have h3 : ∀ j, ⟪(b : GS N) (some (j, false)), embN N p⟫_ℂ = ⟪embN N b, embN N p⟫_ℂ - ⟪embN N b, phaseOp (hPhase c) ((q : GS N) (some (j, false)))⟫_ℂ -
      Complex.I * c j * ⟪embN N b, embN N p⟫_ℂ := fun j => by
    have h4 := ibp j b p
    rw [h2, map_add, map_smul, map_smul, ← hp, inner_add_right, inner_smul_right, inner_smul_right] at h4
    linear_combination h4
  simp only [h3] at h1
  have h5 : ∑ j, ((c j : ℂ) * ⟪embN N b, phaseOp (hPhase c) ((q : GS N) (some (j, false)))⟫_ℂ - (c j : ℂ) * (⟪embN N b, embN N p⟫_ℂ -
      ⟪embN N b, phaseOp (hPhase c) ((q : GS N) (some (j, false)))⟫_ℂ - Complex.I * c j * ⟪embN N b, embN N p⟫_ℂ)) =
      2 * ∑ j, (c j : ℂ) * ⟪embN N b, phaseOp (hPhase c) ((q : GS N) (some (j, false)))⟫_ℂ - (∑ j, (c j : ℂ)) * ⟪embN N b, embN N p⟫_ℂ +
        Complex.I * (∑ j, (c j : ℂ) ^ 2) * ⟪embN N b, embN N p⟫_ℂ := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h5] at h1
  rw [map_sub, map_smul, map_smul, map_sum, inner_sub_right, inner_smul_right, inner_smul_right, inner_sum, ← hp]
  simp only [map_smul, inner_smul_right]
  push_cast
  linear_combination -h1 - (∑ j, (c j : ℂ) ^ 2) * ⟪embN N b, embN N p⟫_ℂ * Complex.I_sq

/-- The eigenvectors of the Hamiltonian in the form domain. -/
theorem eig_weak [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) : ∃ b : QN N, embN N b = eigB T N hε m ∧
    ∀ p : QN N, ⟪b, formM N ε p⟫_ℂ = (1 + lamN T N m ε : ℂ) * ⟪eigB T N hε m, embN N p⟫_ℂ := by
  have h := (mem_op_iff (formE T N) (one_le_formM N hε) (eigB T N hε m) ((lamN T N m ε : ℂ) • eigB T N hε m)).1 (eigB_eigen T N hε m)
  obtain ⟨u, h1, h2⟩ := h
  refine ⟨u, h1, fun p => ?_⟩
  have h3 := h2 p
  rw [show (formE T N).emb = embN N from rfl] at h3 h1
  rw [h1] at h3
  rw [← symm_of_one_le (one_le_formM N hε), ← inner_conj_symm (formM N ε u) p, eq_add_of_sub_eq h3, inner_smul_right, map_add, map_mul, inner_conj_symm, Complex.conj_ofReal]
  ring

end weak

/-! ## 3. The evolution from its generator, up to an error -/

/-- **Duhamel's bound.** If the coefficients of `x` obey `ẋ_m = −E_m x_m + R_m` with `‖R‖ ≤ K`, then `x(s)` is within `K s` of `e^{−sE} x(0)`. -/
theorem duhamel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) {E : ℕ → ℝ} (hE : ∀ m, 0 ≤ E m)
    {x R : ℝ → H} {K s : ℝ} (hs : 0 ≤ s) (hR : ∀ r ∈ Icc 0 s, ‖R r‖ ≤ K)
    (hx : ∀ m, ∀ r ∈ Icc 0 s, HasDerivAt (fun r => ⟪e m, x r⟫_ℂ) (-(E m : ℂ) * ⟪e m, x r⟫_ℂ + ⟪e m, R r⟫_ℂ) r)
    {y : H} (hy : ∀ m, ⟪e m, y⟫_ℂ = ((Real.exp (-(s * E m)) : ℝ) : ℂ) * ⟪e m, x 0⟫_ℂ) : ‖y - x s‖ ≤ K * s := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hR 0 ⟨le_rfl, hs⟩)
  set d : H := x s - y with hd
  set a : ℕ → ℂ := fun m => ⟪e m, d⟫_ℂ with ha
  have key : ∀ F : Finset ℕ, ∑ m ∈ F, ‖a m‖ ^ 2 ≤ (K * s) ^ 2 := by
    intro F
    set S : ℝ := ∑ m ∈ F, ‖a m‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let f : ℝ → ℂ := fun r => ∑ m ∈ F, conj (a m) * (((Real.exp (-((s - r) * E m)) : ℝ) : ℂ) * ⟪e m, x r⟫_ℂ)
    let f' : ℝ → ℂ := fun r => ∑ m ∈ F, conj (a m) * (((Real.exp (-((s - r) * E m)) : ℝ) : ℂ) * ⟪e m, R r⟫_ℂ)
    have hf : ∀ r ∈ Icc 0 s, HasDerivWithinAt f (f' r) (Icc 0 s) r := fun r hr => by
      refine HasDerivAt.hasDerivWithinAt (HasDerivAt.fun_sum fun m _ => ?_)
      have h1 : HasDerivAt (fun r : ℝ => -((s - r) * E m)) (E m) r := by
        have := (((hasDerivAt_id r).const_sub s).mul_const (E m)).neg
        refine this.congr_deriv (by ring)
      refine ((h1.exp.ofReal_comp.fun_mul (hx m r hr)).const_mul _).congr_deriv ?_
      push_cast
      ring
    have hb : ∀ r ∈ Ico 0 s, ‖f' r‖ ≤ √S * K := fun r hr => by
      have hr' : r ∈ Icc 0 s := ⟨hr.1, hr.2.le⟩
      have h1 : ‖f' r‖ ≤ ∑ m ∈ F, ‖a m‖ * ‖⟪e m, R r⟫_ℂ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (sub_nonneg.2 hr.2.le) (hE m)
      refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)))
      exact (Real.sqrt_le_sqrt (e.orthonormal.sum_inner_products_le (R r))).trans ((Real.sqrt_sq (norm_nonneg _)).le.trans (hR r hr'))
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment' hf hb s ⟨hs, le_rfl⟩
    have h3 : f s - f 0 = ((S : ℝ) : ℂ) := by
      simp only [f, hS]
      rw [← Finset.sum_sub_distrib, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h4 : a m = ⟪e m, x s⟫_ℂ - ((Real.exp (-(s * E m)) : ℝ) : ℂ) * ⟪e m, x 0⟫_ℂ := by
        show ⟪e m, d⟫_ℂ = _
        rw [← hy, hd, inner_sub_right]
      rw [sub_self, sub_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, ← mul_sub, ← h4, Complex.conj_mul']
      push_cast
      rfl
    rw [h3, Complex.norm_real, Real.norm_of_nonneg hS0, sub_zero] at h2
    have h5 : √S ≤ K * s := by
      rcases (Real.sqrt_nonneg S).eq_or_lt with h | h
      · rw [← h]; positivity
      · refine le_of_mul_le_mul_left ?_ h
        calc √S * √S = S := Real.mul_self_sqrt hS0
          _ ≤ √S * K * s := h2
          _ = _ := by ring
    calc S = √S ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
  have h6 : HasSum (fun m => ‖a m‖ ^ 2) (‖d‖ ^ 2) := by
    have h := Complex.hasSum_re (e.hasSum_inner_mul_inner d d)
    have h7 : (⟪d, d⟫_ℂ).re = ‖d‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) d
    rw [h7] at h
    refine h.congr_fun fun m => ?_
    rw [← inner_conj_symm d (e m), Complex.conj_mul']
    norm_cast
  have h8 : ‖d‖ ^ 2 ≤ (K * s) ^ 2 := hasSum_le_of_sum_le h6 key
  rw [norm_sub_rev]
  exact le_of_sq_le_sq h8 (by positivity)

/-! ## 4. A phase that moves -/

theorem pair_phase (θ : C(Fin N → ℍ, ℝ)) (b X : HN N) : Integrable (fun z => Complex.exp ((θ z : ℂ) * Complex.I) * X z * conj (b z)) (muN N) ∧
    ⟪b, phaseOp θ X⟫_ℂ = ∫ z, Complex.exp ((θ z : ℂ) * Complex.I) * X z * conj (b z) ∂muN N := by
  have h : (fun z => ⟪b z, phaseOp θ X z⟫_ℂ) =ᵐ[muN N] fun z => Complex.exp ((θ z : ℂ) * Complex.I) * X z * conj (b z) := by
    filter_upwards [phaseOp_ae θ X] with z hz
    rw [hz, RCLike.inner_apply]
  exact ⟨(L2.integrable_inner b (phaseOp θ X)).congr h, (L2.inner_def b _).trans (integral_congr_ae h)⟩

/-- **The derivative of a kick that moves without total momentum**: `d/dr e^{i ∑ γ_j u_j/g} Ω = e^{i ∑ γ_j u_j/g} ∑ i γ̇_j ((u_j − u_0)/g) Ω`, `u = log y`, paired with any state. -/
theorem hasDerivAt_kick [NeZero N] (g : ℝ) {γ γ' : ℝ → Fin N → ℝ} (h1 : ∀ r j, HasDerivAt (fun r => γ r j) (γ' r j) r) (h2 : ∀ j, Continuous fun r => γ' r j)
    (h0 : ∀ r, ∑ j, γ' r j = 0) (b Ω : HN N) {w : Fin N → HN N}
    (hw : ∀ j, (w j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (((Real.log (z j).im - Real.log (z 0).im) / g : ℝ) : ℂ) * Ω z) (s : ℝ) :
    HasDerivAt (fun r => ⟪b, phaseOp (strPhase g (γ r)) Ω⟫_ℂ) ⟪b, phaseOp (strPhase g (γ s)) (∑ j, (Complex.I * (γ' s j : ℂ)) • w j)⟫_ℂ s := by
  choose B hB using fun j => (isCompact_closedBall s 1).exists_bound_of_continuousOn (h2 j).continuousOn
  let F' : ℝ → (Fin N → ℍ) → ℂ := fun r z => Complex.exp ((strPhase g (γ r) z : ℂ) * Complex.I) * (∑ j, (Complex.I * (γ' r j : ℂ)) * w j z) * conj (b z)
  have hF' : ∀ r, (fun z => Complex.exp ((strPhase g (γ r) z : ℂ) * Complex.I) * (∑ j, (Complex.I * (γ' r j : ℂ)) • w j : HN N) z * conj (b z)) =ᵐ[muN N] F' r := fun r => by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j => (Complex.I * (γ' r j : ℂ)) • w j,
      ae_all_iff.2 fun j => Lp.coeFn_smul (Complex.I * (γ' r j : ℂ)) (w j)] with z k1 k2
    rw [k1]
    simp only [k2, F', Pi.smul_apply, smul_eq_mul]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := muN N)
    (F := fun r z => Complex.exp ((strPhase g (γ r) z : ℂ) * Complex.I) * Ω z * conj (b z)) (F' := F')
    (bound := fun z => ∑ j, B j * (‖w j z‖ * ‖b z‖)) (Metric.closedBall_mem_nhds s one_pos)
    (Eventually.of_forall fun r => (pair_phase (strPhase g (γ r)) b Ω).1.aestronglyMeasurable) (pair_phase (strPhase g (γ s)) b Ω).1
    (((pair_phase (strPhase g (γ s)) b _).1.congr (hF' s)).aestronglyMeasurable)
    (ae_of_all _ fun z r hr => by
      simp only [F']
      rw [norm_mul, norm_mul, norm_phase, one_mul, RCLike.norm_conj]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB j r hr) (by positivity))
    (integrable_finsetSum _ fun j _ => ((Lp.memLp (w j)).norm.integrable_mul (Lp.memLp b).norm).const_mul (B j))
    (by
      filter_upwards [ae_all_iff.2 hw] with z hz r _
      have k1 : HasDerivAt (fun r => strPhase g (γ r) z) (∑ j, γ' r j / g * Real.log (z j).im) r := by
        simp only [strPhase_apply]
        exact HasDerivAt.fun_sum fun j _ => ((h1 r j).div_const g).mul_const _
      have k2 : ∑ j, γ' r j / g * Real.log (z j).im = ∑ j, γ' r j * ((Real.log (z j).im - Real.log (z 0).im) / g) := by
        have k3 : ∑ j, γ' r j * (Real.log (z 0).im / g) = 0 := by rw [← Finset.sum_mul, h0, zero_mul]
        rw [← sub_zero (∑ j, γ' r j / g * Real.log (z j).im), ← k3, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [k2] at k1
      refine (((k1.ofReal_comp.mul_const Complex.I).cexp.mul_const (Ω z)).mul_const (conj (b z))).congr_deriv ?_
      simp only [F', hz]
      push_cast
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring)
  have e1 : (fun r => ⟪b, phaseOp (strPhase g (γ r)) Ω⟫_ℂ) = fun r => ∫ z, Complex.exp ((strPhase g (γ r) z : ℂ) * Complex.I) * Ω z * conj (b z) ∂muN N :=
    funext fun r => (pair_phase _ b Ω).2
  rw [e1, (pair_phase _ b _).2, integral_congr_ae (hF' s)]
  exact key.2

/-! ## 5. The kicks evolve as those of a string -/

section evolve

variable {κ : Type*} (T : WaveSystem κ) [NeZero N]

theorem costF_nonneg_aux {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν) : 0 ≤ costF s ν := by
  unfold costF
  split_ifs with h
  · exact hs
  · refine div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) (by positivity)
    have : 0 ≤ 4 * s * ν := by positivity
    linarith

theorem dampF_zero (s : ℝ) : dampF s 0 = 1 := by simp [dampF]

/-- What the kick gains from the heights is what the lowering operators leave. -/
theorem drift_eq {g : ℝ} (c : Fin N → ℝ) {Ω : HN N} {q a w : Fin N → HN N}
    (ha : ∀ j, (a j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (g : ℂ) * q j z + ((g⁻¹ * act id (fun k => Real.log (z k).im) j : ℝ) : ℂ) * Ω z)
    (hw : ∀ j, (w j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (((Real.log (z j).im - Real.log (z 0).im) / g : ℝ) : ℂ) * Ω z) :
    ∑ j, (Complex.I * ((-(2 * act id c j) : ℝ) : ℂ)) • w j = (2 * Complex.I * g) • (∑ j, (c j : ℂ) • q j) - (2 * Complex.I) • ∑ j, (c j : ℂ) • a j := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j => (Complex.I * ((-(2 * act id c j) : ℝ) : ℂ)) • w j,
    ae_all_iff.2 fun j => Lp.coeFn_smul (Complex.I * ((-(2 * act id c j) : ℝ) : ℂ)) (w j),
    Lp.coeFn_sub ((2 * Complex.I * g) • (∑ j, (c j : ℂ) • q j)) ((2 * Complex.I) • ∑ j, (c j : ℂ) • a j),
    Lp.coeFn_smul (2 * Complex.I * g) (∑ j, (c j : ℂ) • q j), Lp.coeFn_smul (2 * Complex.I) (∑ j, (c j : ℂ) • a j),
    Lp.coeFn_fun_finsetSum Finset.univ fun j => (c j : ℂ) • q j, Lp.coeFn_fun_finsetSum Finset.univ fun j => (c j : ℂ) • a j,
    ae_all_iff.2 fun j => Lp.coeFn_smul (c j : ℂ) (q j), ae_all_iff.2 fun j => Lp.coeFn_smul (c j : ℂ) (a j), ae_all_iff.2 ha, ae_all_iff.2 hw]
    with z k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
  rw [k1, k3, Pi.sub_apply, k4, k5, Pi.smul_apply, Pi.smul_apply, k6, k7]
  simp only [k2, k8, k9, Pi.smul_apply, k10, k11, smul_eq_mul]
  set u : Fin N → ℝ := fun k => Real.log (z k).im with hu
  have e1 : ∑ j, act id c j * u j = ∑ j, c j * act id u j := sum_act_mul id c u
  have e2 : ∑ j, act id c j = 0 := by rw [sum_act]; simp
  have e3 : ∑ j, act id c j * ((u j - u 0) / g) = ∑ j, c j * (g⁻¹ * act id u j) := by
    have e4 : ∑ j, act id c j * (u 0 / g) = 0 := by rw [← Finset.sum_mul, e2, zero_mul]
    calc _ = g⁻¹ * ∑ j, act id c j * u j - ∑ j, act id c j * (u 0 / g) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [e4, e1, sub_zero, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e5 : ∑ j, (act id c j : ℂ) * (((u j - u 0) / g : ℝ) : ℂ) = ∑ j, (c j : ℂ) * ((g⁻¹ * act id u j : ℝ) : ℂ) := by exact_mod_cast e3
  have l1 : ∑ j, Complex.I * ((-(2 * act id c j) : ℝ) : ℂ) * ((((u j - u 0) / g : ℝ) : ℂ) * Ω z) =
      -(2 * Complex.I) * (∑ j, (act id c j : ℂ) * (((u j - u 0) / g : ℝ) : ℂ)) * Ω z := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have l2 : ∑ j, (c j : ℂ) * ((g : ℂ) * q j z + ((g⁻¹ * act id u j : ℝ) : ℂ) * Ω z) =
      g * ∑ j, (c j : ℂ) * q j z + (∑ j, (c j : ℂ) * ((g⁻¹ * act id u j : ℝ) : ℂ)) * Ω z := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [l1, l2, e5]
  ring

theorem continuous_act_damp (c : Fin N → ℝ) (j : Fin N) : Continuous fun r => act (dampF r) c j :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_act_damp c j r).continuousAt

/-- **One evolution of a kick, with its error**: the lowering operators applied to the vacuum, and the total momentum times `g`. -/
theorem heat_kick_le {g : ℝ} (hg : 0 < g) (c : Fin N → ℝ) {q : QN N} (hq : embN N q = vac T N (cpl_nonneg g)) {a w : Fin N → HN N}
    (ha : ∀ j, (a j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (g : ℂ) * (q : GS N) (some (j, false)) z +
      ((g⁻¹ * act id (fun k => Real.log (z k).im) j : ℝ) : ℂ) * embN N q z)
    (hw : ∀ j, (w j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (((Real.log (z j).im - Real.log (z 0).im) / g : ℝ) : ℂ) * vac T N (cpl_nonneg g) z) (s : ℝ≥0) :
    ‖heat T N (cpl_nonneg g) (Real.toNNReal (g ^ 2)) s (kick T N g c) - ((Real.exp (-quad (costF s) c c) : ℝ) : ℂ) • kick T N g (act (dampF s) c)‖ ≤
      (g * |∑ j, c j| + 2 * (√(∑ j, c j ^ 2) * √(∑ j, ‖a j‖ ^ 2))) * s := by
  set Ω := vac T N (cpl_nonneg g) with hΩ
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  let C : ℝ → Fin N → ℝ := fun r => act (dampF r) c
  let D : ℝ → ℝ := fun r => quad (costF r) c c
  let E : ℕ → ℝ := fun m => g ^ 2 * (lamN T N m (g ^ 4)⁻¹ - lamN T N 0 (g ^ 4)⁻¹)
  let P : ℝ → HN N := fun r => phaseOp (strPhase g (C r)) ((Complex.I * g * ((∑ j, C r j : ℝ) : ℂ)) • Ω - (2 * Complex.I) • ∑ j, (C r j : ℂ) • a j)
  have hE : ∀ m, 0 ≤ E m := fun m => mul_nonneg (sq_nonneg g) (sub_nonneg.2 (lamN_mono T N (cpl_nonneg g) (Nat.zero_le m)))
  have hground : ∀ v : QN N, ⟪v, formM N (g ^ 4)⁻¹ q⟫_ℂ = ((1 + lamN T N 0 (g ^ 4)⁻¹ : ℝ) : ℂ) * ⟪embN N v, embN N q⟫_ℂ := by
    obtain ⟨u, h1, h2⟩ := isGround_vac T N (cpl_nonneg g)
    obtain rfl : u = q := embN_injective (h1.trans hq.symm)
    intro v
    rw [h2, hq]
    push_cast
    rfl
  have hsumC : ∀ r, ∑ j, C r j = ∑ j, c j := fun r => by
    show ∑ j, act (dampF r) c j = _
    rw [sum_act, dampF_zero, one_mul]
  have hR : ∀ r ∈ Icc (0 : ℝ) s, ‖((Real.exp (-D r) : ℝ) : ℂ) • P r‖ ≤ g * |∑ j, c j| + 2 * (√(∑ j, c j ^ 2) * √(∑ j, ‖a j‖ ^ 2)) := by
    intro r hr
    have hD : 0 ≤ D r := quad_nonneg (fun k hk => costF_nonneg_aux hr.1 (nu_nonneg hk)) c
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans ((norm_phaseOp_le _ _).trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
    · rw [norm_smul, hΩ, norm_vac, mul_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, hsumC, Real.norm_of_nonneg hg.le,
        Real.norm_eq_abs]
    · rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) two_pos.le
      have k1 : ∀ j, ‖(C r j : ℂ) • a j‖ = |C r j| * ‖a j‖ := fun j => by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      simp only [k1]
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
      simp only [sq_abs]
      exact sum_sq_act_damp_le hr.1 c
  have hx : ∀ m, ∀ r ∈ Icc (0 : ℝ) s, HasDerivAt (fun r => ⟪eigB T N (cpl_nonneg g) m, ((Real.exp (-D r) : ℝ) : ℂ) • kick T N g (C r)⟫_ℂ)
      (-(E m : ℂ) * ⟪eigB T N (cpl_nonneg g) m, ((Real.exp (-D r) : ℝ) : ℂ) • kick T N g (C r)⟫_ℂ +
        ⟪eigB T N (cpl_nonneg g) m, ((Real.exp (-D r) : ℝ) : ℂ) • P r⟫_ℂ) r := by
    intro m r _
    set e := eigB T N (cpl_nonneg g) m with he
    have d1 : HasDerivAt (fun r => ⟪e, kick T N g (C r)⟫_ℂ) _ r := hasDerivAt_kick (N := N) g (γ := C) (γ' := fun r j => -(2 * act id (C r) j))
      (fun r j => hasDerivAt_act_damp c j r) (fun j => by
        unfold act
        exact ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_act_damp c i)).const_mul 2).neg)
      (fun r => by rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sum_act]; simp) e Ω hw r
    have d2 : HasDerivAt (fun r => ((Real.exp (-D r) : ℝ) : ℂ)) ((Real.exp (-D r) * -(∑ j, C r j ^ 2) : ℝ) : ℂ) r := ((hasDerivAt_quad_cost c r).neg.exp).ofReal_comp
    have hdr := drift_eq (C r) (Ω := Ω) (q := fun j => (q : GS N) (some (j, false))) (a := a) (w := w) (fun j => by rw [← hq]; exact ha j) hw
    have d3 := d2.fun_mul d1
    simp only [inner_smul_right]
    refine d3.congr_deriv ?_
    rw [hdr]
    obtain ⟨b, hb1, hb2⟩ := eig_weak (N := N) T (cpl_nonneg g) m
    obtain ⟨p, hp⟩ := exists_kick (fun j => C r j / g) T q
    have h1 := weak_kick (fun j => C r j / g) T hground hp b
    have hpk : embN N p = kick T N g (C r) := by rw [hp, hq]; rfl
    rw [hb2, hb1, hpk] at h1
    have h2 : ∑ j, ((C r j / g : ℝ) : ℂ) • (q : GS N) (some (j, false)) = (g : ℂ)⁻¹ • ∑ j, (C r j : ℂ) • (q : GS N) (some (j, false)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      push_cast
      ring
    rw [h2, show hPhase (fun j => C r j / g) = strPhase g (C r) from rfl] at h1
    have h3 : ∑ j, (C r j / g) ^ 2 = (g ^ 2)⁻¹ * ∑ j, C r j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [div_pow]; ring
    have h4 : ∑ j, C r j / g = g⁻¹ * ∑ j, C r j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3, h4] at h1
    simp only [P, map_sub, map_smul, inner_sub_right, inner_smul_right, hq] at h1 ⊢
    have h5 : kick T N g (C r) = phaseOp (strPhase g (C r)) Ω := rfl
    rw [h5] at h1 ⊢
    set X := ⟪e, phaseOp (strPhase g (C r)) Ω⟫_ℂ
    set Y := ⟪e, phaseOp (strPhase g (C r)) (∑ j, (C r j : ℂ) • (q : GS N) (some (j, false)))⟫_ℂ
    set Z := ⟪e, phaseOp (strPhase g (C r)) (∑ j, (C r j : ℂ) • a j)⟫_ℂ
    have h6 : (E m : ℂ) * X = ((∑ j, C r j ^ 2 : ℝ) : ℂ) * X + Complex.I * g * ((∑ j, C r j : ℝ) : ℂ) * X - 2 * Complex.I * g * Y := by
      have h7 : (E m : ℂ) * X = (g : ℂ) ^ 2 * ((1 + lamN T N m (g ^ 4)⁻¹ : ℂ) * X - ((1 + lamN T N 0 (g ^ 4)⁻¹ : ℝ) : ℂ) * X) := by
        simp only [E]; push_cast; ring
      rw [h7, h1]
      push_cast
      field_simp
    push_cast at h6 ⊢
    linear_combination Complex.exp (-(D r : ℂ)) * h6
  have h0 : ((Real.exp (-D 0) : ℝ) : ℂ) • kick T N g (C 0) = kick T N g c := by
    show ((Real.exp (-quad (costF 0) c c) : ℝ) : ℂ) • kick T N g (act (dampF 0) c) = _
    rw [act_damp_zero, quad_cost_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
  refine duhamel (eigB T N (cpl_nonneg g)) hE s.2 hR hx fun m => ?_
  rw [h0]
  have h := Evolution.repr_diag (eigB T N (cpl_nonneg g)) (norm_decay_le T N (cpl_nonneg g) (Real.toNNReal (g ^ 2)) s) (kick T N g c) m
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply] at h
  refine h.trans ?_
  rw [decay, Real.coe_toNNReal _ (sq_nonneg g), mul_assoc]
  rfl

/-- **The kicks of the vacuum evolve as those of a free string.** -/
theorem oneStep_of (N : ℕ) [NeZero N] (h1 : DefectSmall T N) (h2 : Spread T N) : OneStep T N := by
  intro R δ hδ
  obtain ⟨_, g₂, _, hg₂, h2⟩ := h2
  set A : ℝ := √(N * R ^ 2) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  set η : ℝ := δ / (4 * (A * |R| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨g₁, hg₁, h1⟩ := h1 (η ^ 2) (by positivity)
  refine ⟨min (min g₁ g₂) (δ / (2 * (N * R ^ 2 + 1))), by positivity, fun g hg hlt c hc s hs => ?_⟩
  have l1 : g < g₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : g < g₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : g < δ / (2 * (N * R ^ 2 + 1)) := hlt.trans_le (min_le_right _ _)
  obtain ⟨q, hq, a, ha, ha2⟩ := h1 g hg l1
  choose w hw _ using fun j : Fin N => h2 g hg l2 j 0
  refine (heat_kick_le T hg c hq ha hw s).trans ?_
  have hR0 : 0 ≤ R := s.2.trans hs
  have k1 : |∑ j, c j| ≤ N * R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hc j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have k2 : √(∑ j, c j ^ 2) ≤ A := by
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun j _ => sq_le_sq' (by linarith [neg_abs_le (c j), hc j]) ((le_abs_self _).trans (hc j))).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have k3 : √(∑ j, ‖a j‖ ^ 2) ≤ η := (Real.sqrt_le_sqrt ha2).trans (Real.sqrt_sq hη0.le).le
  have k4 : g * (N * R ^ 2) ≤ δ / 2 := by
    rw [lt_div_iff₀ (by positivity)] at l3
    nlinarith
  have k5 : 2 * (A * η) * R ≤ δ / 2 := by
    rw [abs_of_nonneg hR0] at hη
    have : η * (4 * (A * R + 1)) = δ := by rw [hη]; field_simp
    nlinarith
  calc (g * |∑ j, c j| + 2 * (√(∑ j, c j ^ 2) * √(∑ j, ‖a j‖ ^ 2))) * (s : ℝ) ≤ (g * (N * R) + 2 * (A * η)) * R := by gcongr
    _ = g * (N * R ^ 2) + 2 * (A * η) * R := by ring
    _ ≤ δ := by linarith

/-- **A small kick without total momentum does little**: `|e^{ix} − 1| ≤ |x|`, and the heights differ by `O(g)`. -/
theorem nearRest_of (N : ℕ) [NeZero N] (h : Spread T N) : NearRest T N := by
  obtain ⟨C, g₀, hC, hg₀, h⟩ := h
  refine ⟨C, g₀, hC, hg₀, fun g hg hlt c hc => ?_⟩
  choose w hw hwC using fun j : Fin N => h g hg hlt j 0
  set Ω := vac T N (cpl_nonneg g) with hΩ
  have h1 : ‖kick T N g c - Ω‖ ≤ ‖∑ j, (c j : ℂ) • w j‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (kick T N g c) Ω, phaseOp_ae (strPhase g c) Ω, Lp.coeFn_fun_finsetSum Finset.univ fun j => (c j : ℂ) • w j,
      ae_all_iff.2 fun j => Lp.coeFn_smul (c j : ℂ) (w j), ae_all_iff.2 hw] with z k1 k2 k3 k4 k5
    have k6 : (kick T N g c : (Fin N → ℍ) → ℂ) z = Complex.exp ((strPhase g c z : ℂ) * Complex.I) * Ω z := k2
    rw [k1, Pi.sub_apply, k6, k3]
    simp only [k4, k5, Pi.smul_apply, smul_eq_mul]
    have k7 : strPhase g c z = ∑ j, c j * ((Real.log (z j).im - Real.log (z 0).im) / g) := by
      have k8 : ∑ j, c j * (Real.log (z 0).im / g) = 0 := by rw [← Finset.sum_mul, hc, zero_mul]
      rw [strPhase_apply, ← sub_zero (∑ j, c j / g * Real.log (z j).im), ← k8, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have k9 : ∑ j, (c j : ℂ) * ((((Real.log (z j).im - Real.log (z 0).im) / g : ℝ) : ℂ) * Ω z) = ((strPhase g c z : ℝ) : ℂ) * Ω z := by
      rw [k7]
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [k9, ← sub_one_mul, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_comm, Complex.norm_real]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine h1.trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hwC j) (abs_nonneg _)

end evolve

end RH.GravityLaw.FreeString
