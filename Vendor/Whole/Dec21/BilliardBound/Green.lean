import Vendor.Whole.Dec21.BilliardBound.Table

/-!
# Green's identity on Hartnoll–Yang's table

* `ftc_slice`: on an interval where `f̄ f′` vanishes at the left end, `∫ (f̄ f″ + |f′|²)` is `f̄ f′` at the right end.
* `green_trunc`: on the table cut at height `Y ≥ 1`, for a `C²` function that vanishes on the walls,
  `∫ (ψ̄ (ψ_xx + ψ_yy) + |ψ_x|² + |ψ_y|²) = ∫₀^{1/2} (ψ̄ ψ_y)(x, Y) dx`. The `x` part is integrated along the horizontal
  slices and the `y` part along the vertical ones, so the curved wall needs no divergence theorem.
* `green`: on the whole table, `∫ ψ̄ (ψ_xx + ψ_yy) = −∫ (|ψ_x|² + |ψ_y|²)`, when `|ψ|²`, the energy and `ψ̄ (ψ_xx + ψ_yy)`
  are integrable. The term at height `Y` has a limit and is integrable in `Y`, so the limit is `0`: the wave needs no
  decay hypothesis at the cusp.

On the proof path: the symmetry of the Wheeler–DeWitt operator on the table, which makes the eigenvalue of a wave its
energy over its norm in `RH.BilliardBound.wave_on_half_line`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set Filter Topology

open scoped ComplexConjugate

variable {ψ : ℂ → ℂ}

/-! ## 1. Along one slice -/

theorem ftc_slice {a b : ℝ} (hab : a ≤ b) {f f' f'' : ℝ → ℂ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x) (hc : ContinuousOn f'' (Icc a b)) (ha : f a = 0) :
    ∫ x in Ioo a b, (conj (f x) * f'' x + ((‖f' x‖ ^ 2 : ℝ) : ℂ)) = conj (f b) * f' b := by
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have c0 : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have c1 : ContinuousOn f' (Icc a b) := fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => conj (f x) * f' x)
      (conj (f x) * f'' x + ((‖f' x‖ ^ 2 : ℝ) : ℂ)) x := by
    intro x hx
    rw [hIcc] at hx
    refine ((hf x hx).star.mul (hf' x hx)).congr_deriv ?_
    have : star (f' x) * f' x = ((‖f' x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Complex.conj_mul' _
    rw [this, add_comm]
    rfl
  have hci : ContinuousOn (fun x => conj (f x) * f'' x + ((‖f' x‖ ^ 2 : ℝ) : ℂ)) (Icc a b) :=
    ((Complex.continuous_conj.comp_continuousOn c0).mul hc).add
      (Complex.continuous_ofReal.comp_continuousOn (c1.norm.pow 2))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hIcc ▸ hci).intervalIntegrable, ha]
  simp

/-! ## 2. The table cut at height `Y` -/

/-- The table below height `Y`. -/
def trunc (Y : ℝ) : Set (ℝ × ℝ) := table ∩ {p | p.2 < Y}

theorem measurableSet_trunc (Y : ℝ) : MeasurableSet (trunc Y) :=
  measurableSet_table.inter (measurableSet_lt measurable_snd measurable_const)

theorem trunc_subset_box (Y : ℝ) : trunc Y ⊆ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y := by
  rintro ⟨x, y⟩ ⟨hp, hY⟩
  have hh := table_height hp
  obtain ⟨h1, h2, h3, -⟩ := hp
  refine ⟨⟨h1.le, h2.le⟩, ?_, le_of_lt hY⟩
  simp only at h3 hh ⊢
  nlinarith

theorem integrableOn_trunc {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F {p | 0 < p.2}) (Y : ℝ) :
    IntegrableOn F (trunc Y) := by
  have hK : IsCompact (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y) := isCompact_Icc.prod isCompact_Icc
  refine ((hF.mono ?_).integrableOn_compact hK).mono_set (trunc_subset_box Y)
  rintro ⟨x, y⟩ ⟨-, hy⟩
  have : (1 / 2 : ℝ) ≤ y := hy.1
  show 0 < y
  linarith

theorem integral_trunc_x {F : ℝ × ℝ → ℂ} {Y : ℝ} (hF : IntegrableOn F (trunc Y)) :
    ∫ p in trunc Y, F p = ∫ y in Ioo 0 Y, ∫ x in Ioo (√(1 - y ^ 2)) (1 / 2), F (x, y) := by
  have hi := (integrable_indicator_iff (measurableSet_trunc Y)).2 hF
  rw [Measure.volume_eq_prod] at hi
  rw [← integral_indicator (measurableSet_trunc Y), Measure.volume_eq_prod, integral_prod_symm _ hi,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext y
  by_cases hy : y ∈ Ioo 0 Y
  · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext x
    by_cases hx : x ∈ Ioo (√(1 - y ^ 2)) (1 / 2)
    · rw [indicator_of_mem hx, indicator_of_mem (show (x, y) ∈ trunc Y from ⟨mem_table_x.2 ⟨hy.1, hx⟩, hy.2⟩)]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (mem_table_x.1 h.1).2]
  · rw [indicator_of_notMem hy]
    have : ∀ x : ℝ, (trunc Y).indicator F (x, y) = 0 := fun x =>
      indicator_of_notMem (fun h => hy ⟨(mem_table_x.1 h.1).1, h.2⟩) _
    simp only [this, integral_zero]

theorem integral_trunc_y {F : ℝ × ℝ → ℂ} {Y : ℝ} (hF : IntegrableOn F (trunc Y)) :
    ∫ p in trunc Y, F p = ∫ x in Ioo (0 : ℝ) (1 / 2), ∫ y in Ioo (√(1 - x ^ 2)) Y, F (x, y) := by
  have hi := (integrable_indicator_iff (measurableSet_trunc Y)).2 hF
  rw [Measure.volume_eq_prod] at hi
  rw [← integral_indicator (measurableSet_trunc Y), Measure.volume_eq_prod, integral_prod _ hi,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 2)
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext y
    by_cases hy : y ∈ Ioo (√(1 - x ^ 2)) Y
    · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈ trunc Y from ⟨mem_table_y.2 ⟨hx, hy.1⟩, hy.2⟩)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy ⟨(mem_table_y.1 h.1).2, h.2⟩]
  · rw [indicator_of_notMem hx]
    have : ∀ y : ℝ, (trunc Y).indicator F (x, y) = 0 := fun y =>
      indicator_of_notMem (fun h => hx (mem_table_y.1 h.1).1) _
    simp only [this, integral_zero]

/-- The horizontal part of the density in Green's identity. -/
noncomputable def greenX (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  conj (ψ (p.1 + p.2 * Complex.I)) * pxx ψ p + ((‖px ψ p‖ ^ 2 : ℝ) : ℂ)

/-- The vertical part of the density in Green's identity. -/
noncomputable def greenY (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  conj (ψ (p.1 + p.2 * Complex.I)) * pyy ψ p + ((‖py ψ p‖ ^ 2 : ℝ) : ℂ)

/-- The flux `ψ̄ ψ_y`. -/
noncomputable def flux (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := conj (ψ (p.1 + p.2 * Complex.I)) * py ψ p

theorem continuousOn_conj (h : ContDiffOn ℝ 2 ψ upper) :
    ContinuousOn (fun p : ℝ × ℝ => conj (ψ (p.1 + p.2 * Complex.I))) {p | 0 < p.2} :=
  Complex.continuous_conj.comp_continuousOn (continuousOn_pt h.continuousOn)

theorem continuousOn_greenX (h : ContDiffOn ℝ 2 ψ upper) : ContinuousOn (greenX ψ) {p | 0 < p.2} :=
  ((continuousOn_conj h).mul (continuousOn_pxx h)).add
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_px (h.of_le (by norm_num))).norm.pow 2))

theorem continuousOn_greenY (h : ContDiffOn ℝ 2 ψ upper) : ContinuousOn (greenY ψ) {p | 0 < p.2} :=
  ((continuousOn_conj h).mul (continuousOn_pyy h)).add
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_py (h.of_le (by norm_num))).norm.pow 2))

theorem continuousOn_flux (h : ContDiffOn ℝ 2 ψ upper) : ContinuousOn (flux ψ) {p | 0 < p.2} :=
  (continuousOn_conj h).mul (continuousOn_py (h.of_le (by norm_num)))

/-- The horizontal part integrates to `0`: both ends of every horizontal slice are walls. -/
theorem integral_greenX (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ) (Y : ℝ) : ∫ p in trunc Y, greenX ψ p = 0 := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  rw [integral_trunc_x (integrableOn_trunc (continuousOn_greenX h) Y)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hy0 : 0 < y := hy.1
  rcases lt_or_ge (√(1 - y ^ 2)) (1 / 2) with hlt | hge
  · have h0 := Real.sqrt_nonneg (1 - y ^ 2)
    have hge1 : 1 ≤ √(1 - y ^ 2) ^ 2 + y ^ 2 := by
      rcases le_or_gt (1 - y ^ 2) 0 with h2 | h2
      · nlinarith
      · rw [Real.sq_sqrt h2.le]; linarith
    have hl : ψ ((√(1 - y ^ 2) : ℝ) + y * Complex.I) = 0 := by
      refine hw _ y h0 hlt.le hy0 hge1 ?_
      rcases le_or_gt (1 - y ^ 2) 0 with h2 | h2
      · exact Or.inl (Real.sqrt_eq_zero_of_nonpos h2)
      · exact Or.inr (Or.inr (by rw [Real.sq_sqrt h2.le]; ring))
    have hr : ψ (((1 / 2 : ℝ) : ℂ) + y * Complex.I) = 0 :=
      hw (1 / 2) y (by norm_num) le_rfl hy0 (by nlinarith) (Or.inr (Or.inl rfl))
    have := ftc_slice hlt.le (f := fun x : ℝ => ψ (x + y * Complex.I)) (f' := fun x => px ψ (x, y))
      (f'' := fun x => pxx ψ (x, y)) (fun x _ => hasDerivAt_px h1 hy0 x) (fun x _ => hasDerivAt_pxx h hy0 x)
      ((continuousOn_pxx h).comp (by fun_prop) fun x _ => hy0) hl
    simp only [greenX]
    rw [this, hr]
    simp
  · rw [Ioo_eq_empty_of_le hge]
    simp

/-- The vertical part integrates to the flux through height `Y`: the lower end of every vertical slice is the round
wall. -/
theorem integral_greenY (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, greenY ψ p = ∫ x in Ioo (0 : ℝ) (1 / 2), flux ψ (x, Y) := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  rw [integral_trunc_y (integrableOn_trunc (continuousOn_greenY h) Y)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 / 2 := hx.2
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  have ha : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hpos
  have hs := Real.sq_sqrt hpos.le
  have hle : √(1 - x ^ 2) ≤ Y := by
    refine le_trans (Real.sqrt_le_one.2 ?_) hY
    nlinarith
  have hl : ψ (x + (√(1 - x ^ 2) : ℝ) * Complex.I) = 0 :=
    hw x _ hx0.le hx1.le ha (by rw [hs]; linarith) (Or.inr (Or.inr (by rw [hs]; ring)))
  have hy0 : ∀ y ∈ Icc (√(1 - x ^ 2)) Y, 0 < y := fun y hy => lt_of_lt_of_le ha hy.1
  have := ftc_slice hle (f := fun y : ℝ => ψ (x + y * Complex.I)) (f' := fun y => py ψ (x, y))
    (f'' := fun y => pyy ψ (x, y)) (fun y hy => hasDerivAt_py h1 (hy0 y hy) x)
    (fun y hy => hasDerivAt_pyy h (hy0 y hy) x)
    ((continuousOn_pyy h).comp (by fun_prop) fun y hy => hy0 y hy) hl
  simpa only [greenY, flux] using this

/-- The density of Green's identity: `ψ̄ (ψ_xx + ψ_yy) + |ψ_x|² + |ψ_y|²`. -/
noncomputable def greenD (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  conj (ψ (p.1 + p.2 * Complex.I)) * (pxx ψ p + pyy ψ p) + ((‖px ψ p‖ ^ 2 + ‖py ψ p‖ ^ 2 : ℝ) : ℂ)

/-- **Green's identity below height `Y ≥ 1`.** -/
theorem green_trunc (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, greenD ψ p = ∫ x in Ioo (0 : ℝ) (1 / 2), flux ψ (x, Y) := by
  have e : greenD ψ = fun p => greenX ψ p + greenY ψ p := by
    funext p
    simp only [greenD, greenX, greenY]
    push_cast
    ring
  rw [e, integral_add (integrableOn_trunc (continuousOn_greenX h) Y) (integrableOn_trunc (continuousOn_greenY h) Y),
    integral_greenX h hw, integral_greenY h hw hY, zero_add]

/-! ## 3. The whole table -/

theorem iUnion_trunc : ⋃ Y : ℝ, trunc Y = table := by
  ext p
  simp only [mem_iUnion, trunc, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨p.2 + 1, h, by linarith⟩⟩

theorem strip_subset : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi (1 : ℝ) ⊆ table := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hx0 : 0 < x := hx.1
  have hy1 : 1 < y := hy
  exact ⟨hx0, hx.2, by simp only; linarith, by simp only; nlinarith [sq_nonneg x]⟩

theorem integrableOn_flux (h : ContDiffOn ℝ 2 ψ upper)
    (hM : IntegrableOn (fun p : ℝ × ℝ => ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2) table)
    (hE : IntegrableOn (fun p => ‖px ψ p‖ ^ 2 + ‖py ψ p‖ ^ 2) table) : IntegrableOn (flux ψ) table := by
  refine (hM.add hE).mono' (((continuousOn_flux h).mono table_subset_upper).aestronglyMeasurable measurableSet_table)
    (ae_of_all _ fun p => ?_)
  simp only [flux, norm_mul, RCLike.norm_conj, Pi.add_apply]
  nlinarith [sq_nonneg (‖ψ (p.1 + p.2 * Complex.I)‖ - ‖py ψ p‖), sq_nonneg ‖px ψ p‖,
    sq_nonneg ‖ψ (p.1 + p.2 * Complex.I)‖, sq_nonneg ‖py ψ p‖]

/-- **Green's identity on the table**: `∫ ψ̄ (ψ_xx + ψ_yy) = −∫ (|ψ_x|² + |ψ_y|²)` for a `C²` function that vanishes on
the walls, with `|ψ|²`, the energy and `ψ̄ (ψ_xx + ψ_yy)` integrable. -/
theorem green (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ)
    (hM : IntegrableOn (fun p : ℝ × ℝ => ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2) table)
    (hE : IntegrableOn (fun p => ‖px ψ p‖ ^ 2 + ‖py ψ p‖ ^ 2) table)
    (hL : IntegrableOn (fun p : ℝ × ℝ => conj (ψ (p.1 + p.2 * Complex.I)) * (pxx ψ p + pyy ψ p)) table) :
    ∫ p in table, conj (ψ (p.1 + p.2 * Complex.I)) * (pxx ψ p + pyy ψ p) =
      -((∫ p in table, (‖px ψ p‖ ^ 2 + ‖py ψ p‖ ^ 2) : ℝ) : ℂ) := by
  have hEc : IntegrableOn (fun p => ((‖px ψ p‖ ^ 2 + ‖py ψ p‖ ^ 2 : ℝ) : ℂ)) table := hE.ofReal
  have hD : IntegrableOn (greenD ψ) table := hL.add hEc
  have hmono : Monotone trunc := fun a b hab p hp => ⟨hp.1, lt_of_lt_of_le hp.2 hab⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := greenD ψ) measurableSet_trunc hmono
    (by rw [iUnion_trunc]; exact hD)
  rw [iUnion_trunc] at hlim
  have hlim' : Tendsto (fun Y => ∫ x in Ioo (0 : ℝ) (1 / 2), flux ψ (x, Y)) atTop (𝓝 (∫ p in table, greenD ψ p)) :=
    hlim.congr' (by filter_upwards [eventually_ge_atTop 1] with Y hY using green_trunc h hw hY)
  have hB : IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) (1 / 2), flux ψ (x, Y)) (Ioi 1) := by
    have hs := (integrableOn_flux h hM hE).mono_set strip_subset
    unfold IntegrableOn at hs
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hs
    exact hs.integral_prod_right
  have hzero : ∫ p in table, greenD ψ p = 0 := by
    refine IntegrableAtFilter.eq_zero_of_tendsto ⟨Ioi 1, Ioi_mem_atTop 1, hB⟩ (fun s hs => ?_) hlim'
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb
  have hsum : ∫ p in table, greenD ψ p =
      (∫ p in table, conj (ψ (p.1 + p.2 * Complex.I)) * (pxx ψ p + pyy ψ p)) +
        ((∫ p in table, (‖px ψ p‖ ^ 2 + ‖py ψ p‖ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_add hL hEc
  rw [hsum] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end RH.BilliardBound
