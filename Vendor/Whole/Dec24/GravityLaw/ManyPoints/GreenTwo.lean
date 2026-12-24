import Vendor.Whole.Dec24.GravityLaw.ManyPoints.WaveProducts

/-!
# Green's identity for two functions

`RH.BilliardBound.green` is Green's identity `∫ ψ̄ Δψ = −∫ |∇ψ|²` on the table. Here the two factors are different: `g` is of
class `C¹` and vanishes on the walls, `f` is of class `C²`, and `∫ ḡ Δf = −∫ ∇ḡ · ∇f`.

* `green_two`: on the table; `green_two_tile`: with the hyperbolic area.
* `green_two_core`: for `N` points, `⟪g, −y_i²Δ_i f⟫ = ⟪∇_i g, ∇_i f⟫`.
* `mem_form_of_weak`: a square-integrable function with a square-integrable gradient in this weak sense, tested on the
  products of waves, is in the form domain, with form norm at most the norm of the pair.

On the proof path: it puts the modulus of a state in the form domain, which makes the lowest state of the coupled points
unique.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace

/-! ## 1. On the table -/

theorem ftc_two {a b : ℝ} (hab : a ≤ b) {g g' f' f'' : ℝ → ℂ} (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x) (hc' : ContinuousOn g' (Icc a b)) (hc : ContinuousOn f'' (Icc a b))
    (ha : g a = 0) : ∫ x in Ioo a b, (conj (g x) * f'' x + conj (g' x) * f' x) = conj (g b) * f' b := by
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have c0 : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have c1 : ContinuousOn f' (Icc a b) := fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => conj (g x) * f' x) (conj (g x) * f'' x + conj (g' x) * f' x) x := by
    intro x hx
    rw [hIcc] at hx
    refine ((hg x hx).star.mul (hf' x hx)).congr_deriv ?_
    rw [add_comm]
    rfl
  have hci : ContinuousOn (fun x => conj (g x) * f'' x + conj (g' x) * f' x) (Icc a b) :=
    ((Complex.continuous_conj.comp_continuousOn c0).mul hc).add ((Complex.continuous_conj.comp_continuousOn hc').mul c1)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hIcc ▸ hci).intervalIntegrable, ha]
  simp

section two

variable {g f : ℂ → ℂ}

/-- The horizontal part of the density. -/
def twoX (g f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := conj (g (p.1 + p.2 * Complex.I)) * pxx f p + conj (px g p) * px f p

/-- The vertical part of the density. -/
def twoY (g f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := conj (g (p.1 + p.2 * Complex.I)) * pyy f p + conj (py g p) * py f p

variable (hg : ContDiffOn ℝ 1 g upper) (hf : ContDiffOn ℝ 2 f upper)
include hg hf

theorem cont_conj : ContinuousOn (fun p : ℝ × ℝ => conj (g (p.1 + p.2 * Complex.I))) {p | 0 < p.2} :=
  Complex.continuous_conj.comp_continuousOn (continuousOn_pt hg.continuousOn)

theorem continuousOn_twoX : ContinuousOn (twoX g f) {p | 0 < p.2} :=
  ((cont_conj hg hf).mul (continuousOn_pxx hf)).add
    ((Complex.continuous_conj.comp_continuousOn (continuousOn_px hg)).mul (continuousOn_px (hf.of_le (by norm_num))))

theorem continuousOn_twoY : ContinuousOn (twoY g f) {p | 0 < p.2} :=
  ((cont_conj hg hf).mul (continuousOn_pyy hf)).add
    ((Complex.continuous_conj.comp_continuousOn (continuousOn_py hg)).mul (continuousOn_py (hf.of_le (by norm_num))))

theorem integral_twoX (hw : Walls g) (Y : ℝ) : ∫ p in trunc Y, twoX g f p = 0 := by
  have h1 : ContDiffOn ℝ 1 f upper := hf.of_le (by norm_num)
  rw [integral_trunc_x (integrableOn_trunc (continuousOn_twoX hg hf) Y)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hy0 : 0 < y := hy.1
  rcases lt_or_ge (√(1 - y ^ 2)) (1 / 2) with hlt | hge
  · have h0 := Real.sqrt_nonneg (1 - y ^ 2)
    have hge1 : 1 ≤ √(1 - y ^ 2) ^ 2 + y ^ 2 := by
      rcases le_or_gt (1 - y ^ 2) 0 with h2 | h2
      · nlinarith
      · rw [Real.sq_sqrt h2.le]; linarith
    have hl : g ((√(1 - y ^ 2) : ℝ) + y * Complex.I) = 0 := by
      refine hw _ y h0 hlt.le hy0 hge1 ?_
      rcases le_or_gt (1 - y ^ 2) 0 with h2 | h2
      · exact Or.inl (Real.sqrt_eq_zero_of_nonpos h2)
      · exact Or.inr (Or.inr (by rw [Real.sq_sqrt h2.le]; ring))
    have hr : g (((1 / 2 : ℝ) : ℂ) + y * Complex.I) = 0 :=
      hw (1 / 2) y (by norm_num) le_rfl hy0 (by nlinarith) (Or.inr (Or.inl rfl))
    have := ftc_two hlt.le (g := fun x : ℝ => g (x + y * Complex.I)) (g' := fun x => px g (x, y))
      (f' := fun x => px f (x, y)) (f'' := fun x => pxx f (x, y)) (fun x _ => hasDerivAt_px hg hy0 x)
      (fun x _ => hasDerivAt_pxx hf hy0 x) ((continuousOn_px hg).comp (by fun_prop) fun x _ => hy0)
      ((continuousOn_pxx hf).comp (by fun_prop) fun x _ => hy0) hl
    simp only [twoX]
    rw [this, hr]
    simp
  · rw [Ioo_eq_empty_of_le hge]
    simp

theorem integral_twoY (hw : Walls g) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, twoY g f p = ∫ x in Ioo (0 : ℝ) (1 / 2), conj (g (x + Y * Complex.I)) * py f (x, Y) := by
  rw [integral_trunc_y (integrableOn_trunc (continuousOn_twoY hg hf) Y)]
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
  have := ftc_two hle (g := fun y : ℝ => g (x + y * Complex.I)) (g' := fun y => py g (x, y))
    (f' := fun y => py f (x, y)) (f'' := fun y => pyy f (x, y)) (fun y hy => hasDerivAt_py hg (hy0 y hy) x)
    (fun y hy => hasDerivAt_pyy hf (hy0 y hy) x) ((continuousOn_py hg).comp (by fun_prop) fun y hy => hy0 y hy)
    ((continuousOn_pyy hf).comp (by fun_prop) fun y hy => hy0 y hy) hl
  simpa only [twoY] using this

/-- **Green's identity on the table for two functions**: `∫ ḡ (f_xx + f_yy) = −∫ (ḡ_x f_x + ḡ_y f_y)`, for `g` of class `C¹`
that vanishes on the walls and `f` of class `C²`, when `|g|²`, the energy of `f` and both integrands are integrable. -/
theorem green_two (hw : Walls g) (hM : IntegrableOn (fun p : ℝ × ℝ => ‖g (p.1 + p.2 * Complex.I)‖ ^ 2) table)
    (hE : IntegrableOn (energy f) table)
    (hL : IntegrableOn (fun p : ℝ × ℝ => conj (g (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p)) table)
    (hX : IntegrableOn (fun p => conj (px g p) * px f p + conj (py g p) * py f p) table) :
    ∫ p in table, conj (g (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p) =
      -∫ p in table, (conj (px g p) * px f p + conj (py g p) * py f p) := by
  let D : ℝ × ℝ → ℂ := fun p => conj (g (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p) +
    (conj (px g p) * px f p + conj (py g p) * py f p)
  have hD : IntegrableOn D table := hL.add hX
  have hmono : Monotone trunc := fun a b hab p hp => ⟨hp.1, lt_of_lt_of_le hp.2 hab⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := D) measurableSet_trunc hmono
    (by rw [iUnion_trunc]; exact hD)
  rw [iUnion_trunc] at hlim
  have ht : ∀ Y, 1 ≤ Y → ∫ p in trunc Y, D p = ∫ x in Ioo (0 : ℝ) (1 / 2), conj (g (x + Y * Complex.I)) * py f (x, Y) := by
    intro Y hY
    have e : D = fun p => twoX g f p + twoY g f p := by
      funext p
      simp only [D, twoX, twoY]
      ring
    rw [e, integral_add (integrableOn_trunc (continuousOn_twoX hg hf) Y)
      (integrableOn_trunc (continuousOn_twoY hg hf) Y), integral_twoX hg hf hw, integral_twoY hg hf hw hY, zero_add]
  have hlim' : Tendsto (fun Y : ℝ => ∫ x in Ioo (0 : ℝ) (1 / 2), conj (g (x + Y * Complex.I)) * py f (x, Y)) atTop
      (𝓝 (∫ p in table, D p)) := hlim.congr' (by filter_upwards [eventually_ge_atTop 1] with Y hY using ht Y hY)
  have hflux : IntegrableOn (fun p : ℝ × ℝ => conj (g (p.1 + p.2 * Complex.I)) * py f p) table := by
    refine (hM.add hE).mono' ((((cont_conj hg hf).mul (continuousOn_py (hf.of_le (by norm_num)))).mono
      table_subset_upper).aestronglyMeasurable measurableSet_table) (ae_of_all _ fun p => ?_)
    simp only [norm_mul, RCLike.norm_conj, Pi.add_apply, energy]
    nlinarith [sq_nonneg (‖g (p.1 + p.2 * Complex.I)‖ - ‖py f p‖), sq_nonneg ‖px f p‖,
      sq_nonneg ‖g (p.1 + p.2 * Complex.I)‖, sq_nonneg ‖py f p‖]
  have hB : IntegrableOn (fun Y : ℝ => ∫ x in Ioo (0 : ℝ) (1 / 2), conj (g (x + Y * Complex.I)) * py f (x, Y)) (Ioi 1) := by
    have hs := hflux.mono_set strip_subset
    unfold IntegrableOn at hs
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hs
    exact hs.integral_prod_right
  have hzero : ∫ p in table, D p = 0 := by
    refine IntegrableAtFilter.eq_zero_of_tendsto ⟨Ioi 1, Ioi_mem_atTop 1, hB⟩ (fun s hs => ?_) hlim'
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb
  have hsum := integral_add hL hX
  exact eq_neg_of_add_eq_zero_left (hsum.symm.trans hzero)

/-! ## 2. With the hyperbolic area -/

/-- The product of the gradients for the hyperbolic area. -/
def cden (g f : ℂ → ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) ^ 2 * (conj (px g (z.re, z.im)) * px f (z.re, z.im) + conj (py g (z.re, z.im)) * py f (z.re, z.im))

theorem energy_of_eden {h : ℂ → ℂ} (hh : ContDiffOn ℝ 1 h upper)
    (hE : Integrable (fun z : ℍ => ((eden h z : ℝ) : ℂ)) muT) : IntegrableOn (energy h) table := by
  let gE : ℝ × ℝ → ℂ := fun p => ((p.2 ^ 2 * energy h p : ℝ) : ℂ)
  have cE : ContinuousOn gE {p | 0 < p.2} := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 ^ 2).continuousOn.mul
      (((continuousOn_px hh).norm.pow 2).add ((continuousOn_py hh).norm.pow 2))
  have eE : (fun z : ℍ => ((eden h z : ℝ) : ℂ)) = fun z : ℍ => gE (z.re, z.im) := rfl
  rw [eE, integrable_tile_iff cE] at hE
  have kE : ∀ p ∈ table, gE p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = ((energy h p : ℝ) : ℂ) := fun p hp => by
    have hy : p.2 ≠ 0 := (table_subset_upper hp).ne'
    simp only [gE]
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have h2 := ((integrableOn_congr_fun kE measurableSet_table).1 hE).re
  simpa [IntegrableOn] using h2

/-- **Green's identity on the tile for two functions.** -/
theorem green_two_tile (hw : Walls g) (hEg : Integrable (fun z : ℍ => ((eden g z : ℝ) : ℂ)) muT)
    (hEf : Integrable (fun z : ℍ => ((eden f z : ℝ) : ℂ)) muT)
    (hL : Integrable (fun z : ℍ => conj (g z) * RH.Paths.Scattering.hypLap f z) muT)
    (hX : Integrable (cden g f) muT) :
    ∫ z : ℍ, conj (g z) * RH.Paths.Scattering.hypLap f z ∂muT = ∫ z : ℍ, cden g f z ∂muT := by
  have hf1 : ContDiffOn ℝ 1 f upper := hf.of_le (by norm_num)
  let gE : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) ^ 2 * (conj (px g p) * px f p + conj (py g p) * py f p)
  let gL : ℝ × ℝ → ℂ := fun p => conj (g (p.1 + p.2 * Complex.I)) * (-((p.2 : ℂ) ^ 2) * (pxx f p + pyy f p))
  have cE : ContinuousOn gE {p | 0 < p.2} :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) ^ 2).continuousOn.mul
      (((Complex.continuous_conj.comp_continuousOn (continuousOn_px hg)).mul (continuousOn_px hf1)).add
        ((Complex.continuous_conj.comp_continuousOn (continuousOn_py hg)).mul (continuousOn_py hf1)))
  have cL : ContinuousOn gL {p | 0 < p.2} := by
    refine (cont_conj hg hf).mul (ContinuousOn.mul ?_ ((continuousOn_pxx hf).add (continuousOn_pyy hf)))
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => -((p.2 : ℂ) ^ 2)).continuousOn
  have eE : cden g f = fun z : ℍ => gE (z.re, z.im) := rfl
  have eL : (fun z : ℍ => conj (g z) * RH.Paths.Scattering.hypLap f z) = fun z : ℍ => gL (z.re, z.im) := by
    funext z
    have := hypLap_eq f (z.re, z.im)
    simp only [coe_xy] at this
    simp only [gL, coe_xy, this]
  rw [eE] at hX ⊢
  rw [eL] at hL ⊢
  rw [integrable_tile_iff cE] at hX
  rw [integrable_tile_iff cL] at hL
  have mE : AEStronglyMeasurable gE (volume.restrict table) :=
    (cE.mono table_subset_upper).aestronglyMeasurable measurableSet_table
  have mL : AEStronglyMeasurable gL (volume.restrict table) :=
    (cL.mono table_subset_upper).aestronglyMeasurable measurableSet_table
  have kE : ∀ p ∈ table, gE p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = conj (px g p) * px f p + conj (py g p) * py f p :=
    fun p hp => by
      have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (table_subset_upper hp).ne'
      simp only [gE]
      push_cast
      field_simp
  have kL : ∀ p ∈ table, gL p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) =
      -(conj (g (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p)) := fun p hp => by
    have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (table_subset_upper hp).ne'
    simp only [gL]
    push_cast
    field_simp
  have iX := (integrableOn_congr_fun kE measurableSet_table).1 hX
  have iL : IntegrableOn (fun p : ℝ × ℝ => conj (g (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p)) table := by
    have h2 := ((integrableOn_congr_fun kL measurableSet_table).1 hL).neg
    refine h2.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.neg_apply, neg_neg]
  have hG := green_two hg hf hw (integrableOn_mass hg hw (energy_of_eden hg hf hg hEg)) (energy_of_eden hg hf hf1 hEf)
    iL iX
  have e1 := WeylLaw.integral_tile (mE.mono_ac WeylLaw.hypA_ac)
  have e2 := WeylLaw.integral_tile (mL.mono_ac WeylLaw.hypA_ac)
  refine e2.trans (Eq.trans ?_ e1.symm)
  rw [setIntegral_congr_fun measurableSet_table kE, setIntegral_congr_fun measurableSet_table kL, integral_neg, hG,
    neg_neg]

end two

/-! ## 3. `N` points -/

variable {N : ℕ}

/-- `integral_slice_eq` with the slices of two further integrable functions. -/
theorem integral_slice_eq' {F G P Q : (Fin N → ℍ) → ℂ} (hF : Integrable F (muN N)) (hG : Integrable G (muN N))
    (hP : Integrable P (muN N)) (hQ : Integrable Q (muN N)) (i : Fin N)
    (h : ∀ z : Fin N → ℍ, (∀ k, k ≠ i → z k ∈ tile) → Integrable (fun w => F (Function.update z i w)) muT →
      Integrable (fun w => G (Function.update z i w)) muT → Integrable (fun w => P (Function.update z i w)) muT →
      Integrable (fun w => Q (Function.update z i w)) muT →
      ∫ w, F (Function.update z i w) ∂muT = ∫ w, G (Function.update z i w) ∂muT) :
    ∫ z, F z ∂muN N = ∫ z, G z ∂muN N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℍ) i
  have hmp : MeasurePreserving e (muN (n + 1)) (muT.prod (muN n)) := measurePreserving_piFinSuccAbove (fun _ => muT) i
  have hsymm : MeasurePreserving e.symm (muT.prod (muN n)) (muN (n + 1)) := hmp.symm e
  have key : ∀ F : (Fin (n + 1) → ℍ) → ℂ, Integrable F (muN (n + 1)) →
      Integrable (fun p : ℍ × (Fin n → ℍ) => F (e.symm p)) (muT.prod (muN n)) ∧
      ∫ z, F z ∂muN (n + 1) = ∫ r, ∫ w, F (e.symm (w, r)) ∂muT ∂muN n := fun F hF => by
    have h1 : Integrable (fun p : ℍ × (Fin n → ℍ) => F (e.symm p)) (muT.prod (muN n)) :=
      (hsymm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
    refine ⟨h1, ?_⟩
    rw [← hsymm.integral_comp e.symm.measurableEmbedding F]
    exact integral_prod_symm _ h1
  obtain ⟨iF, eF⟩ := key F hF
  obtain ⟨iG, eG⟩ := key G hG
  obtain ⟨iP, -⟩ := key P hP
  obtain ⟨iQ, -⟩ := key Q hQ
  rw [eF, eG]
  refine integral_congr_ae ?_
  filter_upwards [iF.prod_left_ae, iG.prod_left_ae, iP.prod_left_ae, iQ.prod_left_ae, ae_mem_tile n]
    with r h1 h2 h4 h5 h3
  let z₀ : Fin (n + 1) → ℍ := Fin.insertNth i UpperHalfPlane.I r
  have hu : ∀ w, e.symm (w, r) = Function.update z₀ i w := fun w => by
    show (Fin.insertNth i w r : Fin (n + 1) → ℍ) = Function.update z₀ i w
    exact (Fin.update_insertNth (α := fun _ => ℍ) i UpperHalfPlane.I w r).symm
  simp only [hu] at h1 h2 h4 h5 ⊢
  refine h z₀ (fun k hk => ?_) h1 h2 h4 h5
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
  show (Fin.insertNth i UpperHalfPlane.I r : Fin (n + 1) → ℍ) (i.succAbove k') ∈ tile
  rw [Fin.insertNth_apply_succAbove]
  exact h3 k'

/-- A `C¹` function of `N` points that vanishes on the walls, square-integrable with its gradient. -/
structure IsForm (F : (Fin N → ℂ) → ℂ) : Prop where
  smooth : ContDiffOn ℝ 1 F (upN N)
  walls : ∀ (i : Fin N) (z : Fin N → ℍ), (∀ k, k ≠ i → z k ∈ tile) → Walls (sl F (cz z) i)
  memc : ∀ c, MemLp (comp F c) 2 (muN N)

theorem IsCore.isForm {F : (Fin N → ℂ) → ℂ} (h : IsCore F) : IsForm F := ⟨h.c1, h.walls, h.memc⟩

/-- **Green's identity for `N` points and two functions**: `⟪g, −y_i²Δ_i f⟫ = ⟪∇_i g, ∇_i f⟫`, `g` of class `C¹`. -/
theorem green_two_core (i : Fin N) {g : (Fin N → ℂ) → ℂ} (hg : IsForm g) (f : Core N) :
    ⟪(hg.memc none).toLp _, lv i f⟫_ℂ = ⟪(hg.memc (some (i, true))).toLp _, cv (some (i, true)) f⟫_ℂ +
      ⟪(hg.memc (some (i, false))).toLp _, cv (some (i, false)) f⟫_ℂ := by
  have hc : IsCore f.1 := f.2
  have ix : Integrable (fun z => conj (Dx i g z) * Dx i f.1 z) (muN N) :=
    (hg.memc (some (i, true))).star.integrable_mul (hc.memx i)
  have iy : Integrable (fun z => conj (Dy i g z) * Dy i f.1 z) (muN N) :=
    (hg.memc (some (i, false))).star.integrable_mul (hc.memy i)
  have il : Integrable (fun z => conj (g (cz z)) * lapAt i f.1 z) (muN N) :=
    (hg.memc none).star.integrable_mul (hc.meml i)
  have hE : ∀ {h : (Fin N → ℂ) → ℂ}, IsForm h → Integrable (fun z => ((eden (sl h (cz z) i) (z i) : ℝ) : ℂ)) (muN N) := by
    intro h hh
    have jx : Integrable (fun z => conj (Dx i h z) * Dx i h z) (muN N) :=
      (hh.memc (some (i, true))).star.integrable_mul (hh.memc (some (i, true)))
    have jy : Integrable (fun z => conj (Dy i h z) * Dy i h z) (muN N) :=
      (hh.memc (some (i, false))).star.integrable_mul (hh.memc (some (i, false)))
    refine (jx.add jy).congr (ae_of_all _ fun z => ?_)
    show conj (Dx i h z) * Dx i h z + conj (Dy i h z) * Dy i h z = _
    rw [Complex.conj_mul', Complex.conj_mul']
    simp only [eden, Dx, Dy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (z i).im_pos]
    push_cast
    ring
  have hcd : ∀ z : Fin N → ℍ, cden (sl g (cz z) i) (sl f.1 (cz z) i) (z i) =
      conj (Dx i g z) * Dx i f.1 z + conj (Dy i g z) * Dy i f.1 z := fun z => by
    simp only [cden, Dx, Dy, map_mul, Complex.conj_ofReal]
    ring
  have ic : Integrable (fun z : Fin N → ℍ => cden (sl g (cz z) i) (sl f.1 (cz z) i) (z i)) (muN N) :=
    (ix.add iy).congr (ae_of_all _ fun z => (hcd z).symm)
  have key : ∫ z, conj (g (cz z)) * lapAt i f.1 z ∂muN N =
      ∫ z, cden (sl g (cz z) i) (sl f.1 (cz z) i) (z i) ∂muN N := by
    refine integral_slice_eq' il ic (hE hg) (hE hc.isForm) i fun z hz h1 h2 h3 h4 => ?_
    simp only [F_update, lapAt, sl_update, Function.update_self] at h1 h2 h3 h4 ⊢
    exact green_two_tile (sl_contDiffOn hg.smooth (cz_mem z) i) (sl_contDiffOn hc.smooth (cz_mem z) i) (hg.walls i z hz)
      h3 h4 h1 h2
  have hL : ⟪(hg.memc none).toLp _, lv i f⟫_ℂ = ∫ z, conj (g (cz z)) * lapAt i f.1 z ∂muN N := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hg.memc none).coeFn_toLp, lv_ae i f] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    rfl
  have hD : ∀ c, ⟪(hg.memc c).toLp _, cv c f⟫_ℂ = ∫ z, conj (comp g c z) * comp f.1 c z ∂muN N := fun c => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hg.memc c).coeFn_toLp, cv_ae c f] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hL, key, hD, hD]
  refine Eq.trans ?_ (integral_add ix iy)
  exact integral_congr_ae (ae_of_all _ hcd)

/-- **A state with a weak gradient is in the form domain.** If Green's identity holds between the pair `X = (x, ∇x)` and
every product of waves, then `x` is in the form domain, with form norm at most `‖X‖`. -/
theorem mem_form_of_weak {κ : Type*} (T : WaveSystem κ) (X : GS N) (h : ∀ (J : Fin N → κ) i,
    ⟪X none, lv i (T.waveC J)⟫_ℂ = ⟪X (some (i, true)), cv (some (i, true)) (T.waveC J)⟫_ℂ +
      ⟪X (some (i, false)), cv (some (i, false)) (T.waveC J)⟫_ℂ) :
    ∃ u : QN N, embN N u = X none ∧ ‖u‖ ≤ ‖X‖ := by
  let u : QN N := (QN N).orthogonalProjectionOnto X
  refine ⟨u, ?_, (QN N).norm_orthogonalProjectionOnto_apply_le X⟩
  have h1 : ∀ J, ⟪embN N u, T.waveBasis N J⟫_ℂ = ⟪X none, T.waveBasis N J⟫_ℂ := fun J => by
    have hne : (1 + (T.evN J : ℝ) : ℂ) ≠ 0 := by
      have : 0 ≤ T.evN J := Finset.sum_nonneg fun i _ => (T.ev_pos _).le
      have h1 : (1 + T.evN J : ℝ) ≠ 0 := by positivity
      exact_mod_cast h1
    have h2 : ⟪u, toQ (T.waveC J)⟫_ℂ = ⟪X, gr (T.waveC J)⟫_ℂ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := QN N) (toQ (T.waveC J)) X
    have h3 : ⟪X, gr (T.waveC J)⟫_ℂ = (1 + (T.evN J : ℝ) : ℂ) * ⟪X none, T.waveBasis N J⟫_ℂ := by
      rw [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, gr_apply, ← h, T.lv_waveC, inner_smul_right, T.cv_waveC]
      rw [← Finset.sum_mul, WaveSystem.evN]
      push_cast
      ring
    rw [T.weak_eigen, h3] at h2
    exact mul_left_cancel₀ hne h2
  refine ext_prod (fun _ => T.b) fun J => ?_
  have := h1 J
  rw [WaveSystem.waveBasis, prodBasis_apply] at this
  rw [← inner_conj_symm, this, inner_conj_symm]

end RH.GravityLaw.ManyPoints
