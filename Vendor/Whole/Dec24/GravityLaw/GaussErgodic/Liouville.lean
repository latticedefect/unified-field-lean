import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Fold
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.PairMeasure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Liouville measure

* `liouvilleAll = (dx dy/y²) · 2 dp/(1 + p²)` on states: hyperbolic area times the angle of the direction
  (`angle_measure`: `2 dp/(1 + p²)` is the image of the angle `α ∈ (−π, π)` under `p = tan(α/2)`). `liouville` is its
  restriction to the table.
* `toB_mp`: in the endpoint coordinates it is `da db/(b − a)² · 2 dp/|p|`.
* `smul_mp`, `gfl_mp`: that measure is invariant under `GL(2, ℤ)` and under the free motion.
* `ae_good`: almost every pair of endpoints is generic.

On the path: it is the measure for which the billiard flow is shown to be invariant and ergodic.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound
open scoped ENNReal MatrixGroups

/-! ## 1. The measures -/

/-- The angular measure `2 dp/(1 + p²)` in the stereographic coordinate. -/
def angM : Measure ℝ := volume.withDensity fun p => ENNReal.ofReal (2 / (1 + p ^ 2))

/-- Liouville measure on all states: hyperbolic area `dx dy/y²` times the angle. -/
def liouvilleAll : Measure BState :=
  (volume.withDensity fun z : ℝ × ℝ => ENNReal.ofReal (1 / z.2 ^ 2)).prod angM

/-- **Liouville measure of the billiard**: the states over the table. -/
def liouville : Measure BState := liouvilleAll.restrict {s | s.1 ∈ table}

/-- **The angular measure is the angle**: `2 dp/(1 + p²)` is the image of Lebesgue measure on `(−π, π)` under
`α ↦ tan(α/2)`. -/
theorem angle_measure : (volume.restrict (Ioo (-Real.pi) Real.pi)).map (fun α => Real.tan (α / 2)) = angM := by
  have hd : ∀ p ∈ (univ : Set ℝ), HasDerivWithinAt (fun p => 2 * Real.arctan p) (2 / (1 + p ^ 2)) univ p := by
    intro p _
    have := ((Real.hasDerivAt_arctan p).const_mul 2)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    ring
  have hinj : InjOn (fun p => 2 * Real.arctan p) univ := fun p _ q _ h =>
    Real.arctan_injective (mul_left_cancel₀ two_ne_zero h)
  have him : (fun p => 2 * Real.arctan p) '' univ = Ioo (-Real.pi) Real.pi := by
    ext α
    constructor
    · rintro ⟨p, -, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan p
      have h2 := Real.arctan_lt_pi_div_two p
      constructor <;> show _ < _ <;> simp only <;> linarith
    · intro h
      refine ⟨Real.tan (α / 2), mem_univ _, ?_⟩
      show 2 * Real.arctan (Real.tan (α / 2)) = α
      rw [Real.arctan_tan (by linarith [h.1]) (by linarith [h.2])]
      ring
  have hm : Measurable fun α : ℝ => Real.tan (α / 2) := by
    have : (fun α : ℝ => Real.tan (α / 2)) = fun α => Real.sin (α / 2) / Real.cos (α / 2) :=
      funext fun α => Real.tan_eq_sin_div_cos _
    rw [this]
    fun_prop
  ext S hS
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), angM, withDensity_apply _ hS]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hinj
    (((fun α : ℝ => Real.tan (α / 2)) ⁻¹' S).indicator 1)
  rw [him, ← lintegral_indicator measurableSet_Ioo] at h
  have e : (Ioo (-Real.pi) Real.pi).indicator (((fun α : ℝ => Real.tan (α / 2)) ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞)) =
      ((fun α : ℝ => Real.tan (α / 2)) ⁻¹' S ∩ Ioo (-Real.pi) Real.pi).indicator 1 := by
    rw [indicator_indicator, inter_comm]
  rw [e, lintegral_indicator_one ((hm hS).inter measurableSet_Ioo)] at h
  rw [h, Measure.restrict_univ, ← lintegral_indicator hS]
  refine lintegral_congr fun p => ?_
  have ht : Real.tan (2 * Real.arctan p / 2) = p := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  have hp : p ∈ S ↔ 2 * Real.arctan p ∈ (fun α : ℝ => Real.tan (α / 2)) ⁻¹' S := by
    rw [mem_preimage, ht]
  rw [abs_of_nonneg (by positivity)]
  by_cases hpS : p ∈ S
  · rw [indicator_of_mem hpS, indicator_of_mem (hp.1 hpS)]; simp
  · rw [indicator_of_notMem hpS, indicator_of_notMem fun h => hpS (hp.2 h)]; simp

/-- The measure `2 dp/|p|`: twice the arc length along a geodesic. -/
def pr : Measure ℝ := volume.withDensity fun p => ENNReal.ofReal (2 / |p|)

instance : SFinite pr := by unfold pr; infer_instance

instance : SFinite angM := by unfold angM; infer_instance

/-- Liouville measure in the endpoint coordinates. -/
def kc : Measure ((ℝ × ℝ) × ℝ) := pm.prod pr

theorem measurable_prd : Measurable fun p : ℝ => ENNReal.ofReal (2 / |p|) := by fun_prop

theorem lintegral_mul_left {c : ℝ} (hc : c ≠ 0) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ENNReal.ofReal |c| * ∫⁻ p, G (c * p) = ∫⁻ p, G p := by
  conv_rhs => rw [← Real.smul_map_volume_mul_left hc]
  rw [lintegral_smul_measure, lintegral_map hG (measurable_const_mul c), smul_eq_mul]

theorem pr_mul {c : ℝ} (hc : c ≠ 0) : MeasurePreserving (fun p => c * p) pr pr := by
  refine mp_of_lintegral (measurable_const_mul c) fun F hF => ?_
  rw [pr, lwd measurable_prd hF, lwd measurable_prd (F := fun p => F (c * p)) (hF.comp (measurable_const_mul c)),
    ← lintegral_mul_left hc (G := fun p => ENNReal.ofReal (2 / |p|) * F p) (measurable_prd.mul hF), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  rw [abs_mul]
  have : |c| ≠ 0 := abs_ne_zero.2 hc
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have : |p| ≠ 0 := abs_ne_zero.2 hp
    field_simp

/-- The linear map from endpoints to the point, at a fixed direction coordinate. -/
theorem lintegral_point {p : ℝ} (hp : p ≠ 0) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z : ℝ × ℝ, G (toB (z, p)).1 = ENNReal.ofReal ((1 + p ^ 2) / |p|) * ∫⁻ z, G z := by
  have q := one_add_sq_pos p
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![p ^ 2 / (1 + p ^ 2), 1 / (1 + p ^ 2); -p / (1 + p ^ 2), p / (1 + p ^ 2)] with hA
  set f : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A with hf
  have hdet : LinearMap.det f = p / (1 + p ^ 2) := by
    rw [hf, LinearMap.det_toLin, hA, Matrix.det_fin_two_of]
    field_simp
    ring
  have hd0 : LinearMap.det f ≠ 0 := by rw [hdet]; positivity
  have hfz : ∀ z : ℝ × ℝ, (toB (z, p)).1 = f z := by
    intro z
    rw [hf, hA, Matrix.toLin_finTwoProd_apply]
    simp only [toB, Prod.mk.injEq]
    constructor <;> ring
  have hfm : Measurable f := f.continuous_of_finiteDimensional.measurable
  simp_rw [hfz]
  rw [← lintegral_map hG hfm, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd0, lintegral_smul_measure,
    smul_eq_mul, hdet, inv_div, abs_div, abs_of_pos q]

theorem measurable_toB : Measurable toB := by unfold toB; fun_prop

/-- **Liouville measure in the endpoint coordinates is `da db/(b − a)² · 2 dp/|p|`.** -/
theorem toB_mp : MeasurePreserving toB kc liouvilleAll := by
  refine mp_of_lintegral measurable_toB fun F hF => ?_
  have hz : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (1 / z.2 ^ 2) := by fun_prop
  have hang : Measurable fun p : ℝ => ENNReal.ofReal (2 / (1 + p ^ 2)) := by fun_prop
  have hFt : Measurable fun s => F (toB s) := hF.comp measurable_toB
  rw [kc, liouvilleAll, lintegral_prod_symm _ hFt.aemeasurable, lintegral_prod_symm _ hF.aemeasurable, pr, angM,
    lwd measurable_prd (F := fun p => ∫⁻ z, F (toB (z, p)) ∂pm) hFt.lintegral_prod_left',
    lwd hang (F := fun p => ∫⁻ z, F (z, p) ∂(volume.withDensity fun z : ℝ × ℝ => ENNReal.ofReal (1 / z.2 ^ 2)))
      hF.lintegral_prod_left']
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with p hp
  have q := one_add_sq_pos p
  have hp' : 0 < |p| := abs_pos.2 hp
  have hF1 : Measurable fun z : ℝ × ℝ => F (z, p) := hF.comp (measurable_id.prodMk measurable_const)
  have hF2 : Measurable fun z : ℝ × ℝ => F (toB (z, p)) := hFt.comp (measurable_id.prodMk measurable_const)
  rw [pm, lwd measurable_pd hF2, lwd hz hF1]
  have e : ∀ z : ℝ × ℝ, pd z * F (toB (z, p)) = ENNReal.ofReal (p ^ 2 / (1 + p ^ 2) ^ 2) *
      (ENNReal.ofReal (1 / (toB (z, p)).1.2 ^ 2) * F ((toB (z, p)).1, p)) := by
    intro z
    show ENNReal.ofReal (1 / (z.2 - z.1) ^ 2) * _ = _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp only [toB]
    rcases eq_or_ne z.2 z.1 with h | h
    · simp [h]
    · have := sub_ne_zero.2 h
      field_simp
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_point hp (G := fun z => ENNReal.ofReal (1 / z.2 ^ 2) *
    F (z, p)) (hz.mul hF1), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have : p ^ 2 = |p| * |p| := by rw [abs_mul_abs_self]; ring
  field_simp
  rw [this]
  ring

/-! ## 2. The invariances in the coordinates -/

theorem kc_r0 : MeasurePreserving (actC r0) kc kc := by
  have h := pm_neg.prod (pr_mul (c := -1) (by norm_num))
  have e : actC r0 = Prod.map (fun z : ℝ × ℝ => (-z.1, -z.2)) (fun p : ℝ => -1 * p) := by
    funext s; rw [act_r0]; simp [Prod.map]
  rw [e]; exact h

theorem kc_r1 : MeasurePreserving (actC r1) kc kc := by
  have h := ((pm_add 1).comp pm_neg).prod (pr_mul (c := -1) (by norm_num))
  have e : actC r1 = Prod.map ((fun z : ℝ × ℝ => (z.1 + 1, z.2 + 1)) ∘ fun z : ℝ × ℝ => (-z.1, -z.2))
      (fun p : ℝ => -1 * p) := by
    funext s; rw [act_r1]; simp [Prod.map, sub_eq_neg_add]
  rw [e]; exact h

theorem kc_r2 : MeasurePreserving (actC r2) kc kc := by
  have h := pm_inv.skew_product (μc := pr) (μd := pr) (g := fun z p => -(z.1 / z.2) * p) (by fun_prop) (by
    filter_upwards [pm_ac.ae_le ae_irr2] with z hz
    exact (pr_mul (neg_ne_zero.2 (div_ne_zero hz.1.ne_zero hz.2.ne_zero))).map_eq)
  have e : actC r2 = fun s : (ℝ × ℝ) × ℝ => ((s.1.1⁻¹, s.1.2⁻¹), -(s.1.1 / s.1.2) * s.2) := by
    funext s; rw [act_r2]; congr 1; ring
  rw [e]; exact h

theorem kc_flC (t : ℝ) : MeasurePreserving (flC t) kc kc := by
  have h := (MeasurePreserving.id pm).prod (pr_mul (Real.exp_pos (-t)).ne')
  exact h

/-! ## 3. Generic states carry the measure -/

instance : Countable G2 := by
  have : Function.Injective fun g : G2 => (fun i j => (g : Matrix (Fin 2) (Fin 2) ℤ) i j : Fin 2 → Fin 2 → ℤ) :=
    fun g h e => Units.ext e
  exact this.countable

theorem measurable_mob (g : G2) : Measurable (mob g) := by unfold mob den; fun_prop

theorem measurable_den (g : G2) : Measurable (den g) := by unfold den; fun_prop

theorem measurableSet_irrational : MeasurableSet {x : ℝ | Irrational x} :=
  (countable_range ((↑) : ℚ → ℝ)).measurableSet.compl

theorem measurableSet_noCorner (g : G2) :
    MeasurableSet {z : ℝ × ℝ | NoCorner (mob g z.1) (mob g z.2)} := by
  have h1 : Measurable fun z : ℝ × ℝ => mob g z.1 := (measurable_mob g).comp measurable_fst
  have h2 : Measurable fun z : ℝ × ℝ => mob g z.2 := (measurable_mob g).comp measurable_snd
  have m1 : Measurable fun z : ℝ × ℝ => mob g z.1 * mob g z.2 := h1.mul h2
  have m2 : Measurable fun z : ℝ × ℝ => 2 * mob g z.1 * mob g z.2 - mob g z.1 - mob g z.2 + 2 :=
    ((((h1.const_mul 2).mul h2).sub h1).sub h2).add_const 2
  exact ((measurableSet_eq_fun m1 measurable_const).compl).inter ((measurableSet_eq_fun m2 measurable_const).compl)

theorem measurableSet_goodPair : MeasurableSet {z : ℝ × ℝ | GoodPair z} := by
  have h1 : MeasurableSet {z : ℝ × ℝ | Irrational z.1} := measurable_fst measurableSet_irrational
  have h2 : MeasurableSet {z : ℝ × ℝ | Irrational z.2} := measurable_snd measurableSet_irrational
  have h3 : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have h4 : MeasurableSet {z : ℝ × ℝ | ∀ g : G2, NoCorner (mob g z.1) (mob g z.2)} := by
    have : {z : ℝ × ℝ | ∀ g : G2, NoCorner (mob g z.1) (mob g z.2)} =
        ⋂ g : G2, {z : ℝ × ℝ | NoCorner (mob g z.1) (mob g z.2)} := by ext z; simp
    rw [this]
    exact MeasurableSet.iInter measurableSet_noCorner
  exact h1.inter (h2.inter (h3.inter h4))

theorem measurableSet_goodSet : MeasurableSet goodSet := by
  have h1 : MeasurableSet {s : (ℝ × ℝ) × ℝ | GoodPair s.1} := measurable_fst measurableSet_goodPair
  have h2 : MeasurableSet {s : (ℝ × ℝ) × ℝ | 0 < s.2 * (s.1.2 - s.1.1)} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact h1.inter h2

theorem mob_inj {a a' : ℝ} (ha : Irrational a) (ha' : Irrational a') (g : G2) (h : mob g a = mob g a') : a = a' := by
  rw [← mob_one a, ← mob_one a', ← inv_mul_cancel g, mob_mul ha, mob_mul ha', h]

/-- **Almost every pair of endpoints is generic.** -/
theorem ae_good : ∀ᵐ z : ℝ × ℝ, GoodPair z := by
  have key : ∀ g : G2, ∀ᵐ z : ℝ × ℝ, NoCorner (mob g z.1) (mob g z.2) := by
    intro g
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_noCorner g)).2 ?_
    filter_upwards [ae_irrational] with a ha
    have hA := mob_irrational ha g
    set A := mob g a
    -- each condition excludes one value of `mob g b`
    have one : ∀ c : ℝ, ∀ᵐ b : ℝ, mob g b ≠ c := by
      intro c
      have hs : ({b : ℝ | Irrational b ∧ mob g b = c}).Subsingleton := fun b hb b' hb' =>
        mob_inj hb.1 hb'.1 g (hb.2.trans hb'.2.symm)
      filter_upwards [hs.countable.ae_notMem volume, ae_irrational] with b h1 h2 h3
      exact h1 ⟨h2, h3⟩
    filter_upwards [one (-1 / A), one ((A - 2) / (2 * A - 1))] with b h1 h2
    have hA0 : A ≠ 0 := hA.ne_zero
    have hA1 : 2 * A - 1 ≠ 0 := fun h => hA ⟨1 / 2, by push_cast; linarith⟩
    constructor
    · intro h; exact h1 (by rw [eq_div_iff hA0]; linarith)
    · intro h; exact h2 (by rw [eq_div_iff hA1]; linarith)
  filter_upwards [ae_irr2, ae_ne2, ae_all_iff.2 key] with z h1 h2 h3
  exact ⟨h1.1, h1.2, h2, h3⟩

/-- Liouville measure on the generic states. -/
def ka : Measure GState := kc.comap Subtype.val

theorem ka_apply (B : Set GState) : ka B = kc (Subtype.val '' B) := comap_subtype_coe_apply measurableSet_goodSet kc B

/-- A measure-preserving map of the coordinates that preserves the generic states and only they. -/
theorem sub_mp {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hR : MeasurePreserving R kc kc) {f : GState → GState}
    (hf : ∀ s, (f s).1 = R s.1) (hb : ∀ x, R x ∈ goodSet → x ∈ goodSet) : MeasurePreserving f ka ka := by
  have hfm : Measurable f := by
    have e : f = fun s => ⟨R s.1, by rw [← hf s]; exact (f s).2⟩ := funext fun s => Subtype.ext (hf s)
    rw [e]
    exact (hR.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hfm, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply hfm hB, ka_apply, ka_apply]
  have hB' : MeasurableSet (Subtype.val '' B) := measurableSet_goodSet.subtype_image hB
  rw [← hR.measure_preimage hB'.nullMeasurableSet]
  congr 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨f s, hs, hf s⟩
  · rintro ⟨u, hu, hux⟩
    have hx : x ∈ goodSet := hb x (hux ▸ u.2)
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    have : f ⟨x, hx⟩ = u := Subtype.ext ((hf _).trans hux.symm)
    show f ⟨x, hx⟩ ∈ B
    rw [this]; exact hu

end RH.GravityLaw.GaussErgodic
