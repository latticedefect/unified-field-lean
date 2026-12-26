import Vendor.Whole.Dec25.WeakCoupling.StarMoments
import Vendor.Whole.Dec25.WeakCoupling.RowDoublingU1

/-!
# Any number of plaquettes glued on one link, for U(1): the drop tends to zero in every dimension

The gluing of `StarGluing` with angles: the plaquettes on the link `u` are `p_j = a_j + u`, the weight is `e^{β ∑ cos p_j}` and the current `β ∑ t_j sin p_j`.

* **`starDrop_le`**: for `β > 0` and `∑ t_j = 0` the drop is at most `|t|² (64/k + 32)/β`. **`tendsto_starDrop`**: it tends to `0` as `β → ∞`, for any number
  `k` of plaquettes, so in every dimension. For SU(2) it tends to `2 |t|²/k`. The constants are not sharp.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink.U1

open MeasureTheory ProbabilityTheory RH.ScaleSplit Filter Topology Finset

lemma usin_neg (t : T1) : usin (-t) = -usin t := Real.Angle.sin_neg t
lemma ucos_neg (t : T1) : ucos (-t) = ucos t := Real.Angle.cos_neg t

lemma plaq_prob (β : ℝ) : IsProbabilityMeasure (plaqLaw β) := isProbabilityMeasure_tilted (integrable_circle (continuous_weight β))

/-- The mean of the cosine of one plaquette. -/
def mu (β : ℝ) : ℝ := ∫ t, ucos t ∂(plaqLaw β)

/-- The cosine of a plaquette, taken from its mean. -/
def dev (β : ℝ) (t : T1) : ℝ := mu β - ucos t

lemma continuous_dev (β : ℝ) : Continuous (dev β) := continuous_const.sub continuous_ucos

lemma plaq_int (β : ℝ) {f : T1 → ℝ} (hf : Continuous f) : Integrable f (plaqLaw β) := by
  have := plaq_prob β
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma plaq_odd (β : ℝ) {f : T1 → ℝ} (hf : Continuous f) (h : ∀ t, f (-t) = -f t) : ∫ t, f t ∂(plaqLaw β) = 0 := by
  have hi : MeasurePreserving (fun t : T1 => -t) (plaqLaw β) (plaqLaw β) :=
    tilted_preserving (Measure.measurePreserving_neg haar) (continuous_ucos.measurable.const_mul β) (fun t => by rw [ucos_neg])
  have e : ∫ t, f t ∂(plaqLaw β) = -∫ t, f t ∂(plaqLaw β) := by
    conv_lhs => rw [← hi.map_eq]
    rw [integral_map hi.measurable.aemeasurable hf.aestronglyMeasurable, ← integral_neg]
    congr 1; ext t; exact h t
  linarith

lemma sin_mean (β : ℝ) : ∫ t, usin t ∂(plaqLaw β) = 0 := plaq_odd β continuous_usin usin_neg

lemma dev_mean (β : ℝ) : ∫ t, dev β t ∂(plaqLaw β) = 0 := by
  have := plaq_prob β
  unfold dev
  rw [integral_sub (integrable_const _) (plaq_int β continuous_ucos), integral_const, ← mu]; simp

lemma sin_dev (β : ℝ) : ∫ t, usin t * dev β t ∂(plaqLaw β) = 0 := plaq_odd β (continuous_usin.mul (continuous_dev β)) fun t => by
  rw [usin_neg, dev, dev, ucos_neg]; ring

/-- `E[(1 - cos)²] = E[dev²] + (1 - mean)²`, and it is at most `16/β²`. -/
lemma dev_sq_add {β : ℝ} (hβ : 0 < β) : (∫ t, dev β t * dev β t ∂(plaqLaw β)) + (1 - mu β) ^ 2 ≤ 16 / β ^ 2 := by
  have := plaq_prob β
  have h1 : Integrable (fun t => dev β t * dev β t) (plaqLaw β) := plaq_int β ((continuous_dev β).mul (continuous_dev β))
  have h2 : Integrable (fun t => 2 * (1 - mu β) * dev β t) (plaqLaw β) := (plaq_int β (continuous_dev β)).const_mul _
  have h12 : Integrable (fun t => dev β t * dev β t + 2 * (1 - mu β) * dev β t) (plaqLaw β) := h1.add h2
  have e : ∫ t, (1 - ucos t) ^ 2 ∂(plaqLaw β) = (∫ t, dev β t * dev β t ∂(plaqLaw β)) + (1 - mu β) ^ 2 := by
    calc _ = ∫ t, ((dev β t * dev β t + 2 * (1 - mu β) * dev β t) + (1 - mu β) ^ 2) ∂(plaqLaw β) := by
          congr 1; ext t; rw [dev]; ring
      _ = _ := by rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const_mul, dev_mean, integral_const]; simp
  rw [← e]
  exact (plaq_small hβ).cos_sq

section Star

variable {O : Type*} [MeasurableSpace O] {k : ℕ}

/-- The plaquettes on the link `u`. -/
def star (A : O → Fin k → T1) (x : O × T1) : Fin k → T1 := fun j => A x.1 j + x.2

def starLaw (ρ : Measure O) (A : O → Fin k → T1) (β : ℝ) : Measure (O × T1) := (ρ.prod haar).tilted fun x => ∑ j, β * ucos (star A x j)

def starCurrent (A : O → Fin k → T1) (β : ℝ) (t : Fin k → ℝ) (x : O × T1) : ℝ := β * lf usin t (star A x)

/-- The part of the current's variance removed by integrating the shared link. -/
def starDrop (ρ : Measure O) (A : O → Fin k → T1) (β : ℝ) (t : Fin k → ℝ) : ℝ :=
  ∫ x, (Var[starCurrent A β t; starLaw ρ A β | MeasurableSpace.comap Prod.fst inferInstance]) x ∂(starLaw ρ A β)

/-- What the outer links know of the current. -/
def fitSum (t : Fin k → ℝ) (P : Fin k → T1) : ℝ := ∑ i, ∑ j, t j * usin (P j - P i)

lemma continuous_fitSum (t : Fin k → ℝ) : Continuous (fitSum t) := by
  unfold fitSum
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_usin.comp (by fun_prop))

lemma fit_identity (β : ℝ) {t : Fin k → ℝ} (ht : ∑ j, t j = 0) (P : Fin k → T1) :
    k * lf usin t P - fitSum t P = cross usin (dev β) t (fun _ => 1) P + k * (1 - mu β) * lf usin t P := by
  have h1 : ∀ r : T1, ∑ j, t j * usin (P j - r) = lf usin t P * ucos r - lf ucos t P * usin r := fun r => by
    simp only [lf, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [sub_eq_add_neg, usin_add, ucos_neg, usin_neg]; ring
  have h2 : fitSum t P = lf usin t P * lf ucos (fun _ => 1) P - lf ucos t P * lf usin (fun _ => 1) P := by
    simp only [fitSum, h1]
    simp only [lf, one_mul, mul_sum, ← sum_sub_distrib]
  have d1 : lf (dev β) (fun _ => 1) P = k * mu β - lf ucos (fun _ => 1) P := by
    simp only [lf, dev, one_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have d2 : lf (dev β) t P = -lf ucos t P := by
    simp only [lf, dev, mul_sub, sum_sub_distrib, ← sum_mul, ht, zero_mul, zero_sub]
  rw [h2, cross, d1, d2]; ring

lemma fit_star (A : O → Fin k → T1) (t : Fin k → ℝ) (x : O × T1) : fitSum t (star A x) = fitSum t (A x.1) := by
  unfold fitSum star
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 2; abel

variable {ρ : Measure O} [IsProbabilityMeasure ρ] {A : O → Fin k → T1}
variable (hA : MeasurePreserving A ρ (Measure.pi fun _ : Fin k => haar))
include hA

/-- **Gluing.** The plaquettes on a link are independent and Haar distributed. -/
theorem star_glue : MeasurePreserving (star A) (ρ.prod haar) (Measure.pi fun _ : Fin k => haar) := by
  have hm : Measurable (Function.uncurry fun (u : T1) (o : O) => fun j : Fin k => A o j + u) := by
    refine measurable_pi_lambda _ fun j => ?_
    exact ((measurable_pi_apply j).comp (hA.measurable.comp measurable_snd)).add measurable_fst
  have h2 := (MeasurePreserving.id haar).skew_product (μc := ρ) (μd := Measure.pi fun _ : Fin k => haar) hm
    (Eventually.of_forall fun u => ((measurePreserving_pi (fun _ : Fin k => haar) (fun _ => haar) fun _ => measurePreserving_add_right haar u).comp hA).map_eq)
  exact (measurePreserving_snd.comp h2).comp Measure.measurePreserving_swap

theorem star_preserving (β : ℝ) : MeasurePreserving (star A) (starLaw ρ A β) (Measure.pi fun _ : Fin k => plaqLaw β) := by
  have hE : Measurable fun P : Fin k → T1 => ∑ j, β * ucos (P j) :=
    Finset.measurable_sum _ fun j _ => (continuous_ucos.measurable.comp (measurable_pi_apply j)).const_mul β
  have h := tilted_map (star_glue hA) hE
  rw [pi_tilted haar (f := fun t => β * ucos t) (integrable_circle (continuous_weight β)) k] at h
  exact h

lemma star_prob (β : ℝ) : IsProbabilityMeasure (starLaw ρ A β) := by
  have := plaq_prob β
  have h := (star_preserving hA β).measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  exact ⟨by simpa using h⟩

lemma star_mean (β : ℝ) {F : (Fin k → T1) → ℝ} (hF : Continuous F) :
    ∫ x, F (star A x) ∂(starLaw ρ A β) = ∫ P, F P ∂(Measure.pi fun _ : Fin k => plaqLaw β) := by
  have h := star_preserving hA β
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

lemma star_memLp (β : ℝ) {F : (Fin k → T1) → ℝ} (hF : Continuous F) : MemLp (fun x => F (star A x)) 2 (starLaw ρ A β) := by
  have := star_prob hA β
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound (hF.measurable.comp (star_glue hA).measurable).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _ (Set.mem_univ _))

/-- **For U(1) the drop of a link with `k` plaquettes is at most `|t|² (64/k + 32)/β`.** -/
theorem starDrop_le {β : ℝ} (hβ : 0 < β) (hk : 0 < k) {t : Fin k → ℝ} (ht : ∑ j, t j = 0) :
    starDrop ρ A β t ≤ (∑ j, t j ^ 2) * ((64 / k + 32) / β) := by
  have := plaq_prob β
  have := star_prob hA β
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set T := ∑ j, t j ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  set q := ∫ s, usin s * usin s ∂(plaqLaw β) with hq
  have hq0 : 0 ≤ q := integral_nonneg fun _ => mul_self_nonneg _
  have hq1 : β * q ≤ 1 := by
    have h : q ≤ 1 / β := by
      have h := (plaq_small hβ).sin_sq
      simpa only [hq, sq] using h
    calc β * q ≤ β * (1 / β) := mul_le_mul_of_nonneg_left h hβ.le
      _ = 1 := by field_simp
  set V := ∫ s, dev β s * dev β s ∂(plaqLaw β) with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => mul_self_nonneg _
  have hs := dev_sq_add hβ
  rw [← hV] at hs
  have hb2 : (0 : ℝ) < β ^ 2 := by positivity
  have hVb : β ^ 2 * V ≤ 16 := by
    have h : V ≤ 16 / β ^ 2 := by linarith [sq_nonneg (1 - mu β)]
    rw [le_div_iff₀ hb2] at h; linarith
  have hMb : β ^ 2 * (1 - mu β) ^ 2 ≤ 16 := by
    have h : (1 - mu β) ^ 2 ≤ 16 / β ^ 2 := by linarith
    rw [le_div_iff₀ hb2] at h; linarith
  have cX := continuous_cross continuous_usin (continuous_dev β) t (fun _ : Fin k => (1 : ℝ))
  have cl := continuous_lf continuous_usin t
  set R : (Fin k → T1) → ℝ := fun P => cross usin (dev β) t (fun _ => 1) P + k * (1 - mu β) * lf usin t P with hR
  have cR : Continuous R := cX.add (continuous_const.mul cl)
  have hsum1 : ∑ _j : Fin k, (1 : ℝ) ^ 2 = k := by simp
  have eX : ∫ P, cross usin (dev β) t (fun _ => 1) P ^ 2 ∂(Measure.pi fun _ : Fin k => plaqLaw β) = 2 * q * V * (T * k) := by
    have h := mean_cross (ν := plaqLaw β) continuous_usin (continuous_dev β) (sin_mean β) (dev_mean β) (sin_dev β) k t (fun _ => 1)
    rw [hsum1] at h
    simp only [mul_one, ht] at h
    rw [h]; ring
  have eL : ∫ P, lf usin t P * lf usin t P ∂(Measure.pi fun _ : Fin k => plaqLaw β) = T * q := by
    rw [mean_lf_mul continuous_usin continuous_usin (sin_mean β) (sin_mean β)]
    congr 1; exact sum_congr rfl fun j _ => (sq (t j)).symm
  have eR : ∫ P, (β / k * R P) ^ 2 ∂(Measure.pi fun _ : Fin k => plaqLaw β) ≤
      (β / k) ^ 2 * (4 * q * V * (T * k) + 2 * (k * (1 - mu β)) ^ 2 * (T * q)) := by
    have i1 : Integrable (fun P => 2 * cross usin (dev β) t (fun _ => 1) P ^ 2) (Measure.pi fun _ : Fin k => plaqLaw β) := (pi_integrable (cX.pow 2)).const_mul 2
    have i2 : Integrable (fun P => (2 * (k * (1 - mu β)) ^ 2) * (lf usin t P * lf usin t P)) (Measure.pi fun _ : Fin k => plaqLaw β) :=
      (pi_integrable (cl.mul cl)).const_mul _
    have h : ∫ P, R P ^ 2 ∂(Measure.pi fun _ : Fin k => plaqLaw β) ≤ 4 * q * V * (T * k) + 2 * (k * (1 - mu β)) ^ 2 * (T * q) := by
      calc _ ≤ ∫ P, (2 * cross usin (dev β) t (fun _ => 1) P ^ 2 + (2 * (k * (1 - mu β)) ^ 2) * (lf usin t P * lf usin t P))
              ∂(Measure.pi fun _ : Fin k => plaqLaw β) :=
            integral_mono (pi_integrable (F := fun P => R P ^ 2) (cR.pow 2)) (i1.add i2) fun P => by
              have h := sq_nonneg (cross usin (dev β) t (fun _ => 1) P - k * (1 - mu β) * lf usin t P)
              simp only [hR]
              linarith [h]
        _ = _ := by rw [integral_add i1 i2, integral_const_mul, integral_const_mul, eX, eL]; ring
    simp only [mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_pow] using h) (sq_nonneg _)
  have hgm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : O × T1 → O) inferInstance] fun x : O × T1 => β / k * fitSum t (A x.1) :=
    ((((continuous_fitSum t).measurable.comp hA.measurable).const_mul (β / k)).comp (comap_measurable (Prod.fst : O × T1 → O))).stronglyMeasurable
  have hg : MemLp (fun x : O × T1 => β / k * fitSum t (A x.1)) 2 (starLaw ρ A β) := by
    have h := star_memLp hA β (F := fun P => β / k * fitSum t P) (continuous_const.mul (continuous_fitSum t))
    simpa only [fit_star] using h
  have hX : MemLp (starCurrent A β t) 2 (starLaw ρ A β) := star_memLp hA β (F := fun P => β * lf usin t P) (continuous_const.mul cl)
  have h := condVar_le_of_fit (measurable_fst : Measurable (Prod.fst : O × T1 → O)).comap_le hX hg hgm
  have e : ∀ x : O × T1, (starCurrent A β t x - β / k * fitSum t (A x.1)) ^ 2 = (fun P => (β / k * R P) ^ 2) (star A x) := fun x => by
    have hid := fit_identity β ht (star A x)
    simp only [hR]
    rw [← hid, fit_star, starCurrent]; congr 1; field_simp
  simp only [e] at h
  rw [star_mean hA β (F := fun P => (β / k * R P) ^ 2) ((continuous_const.mul cR).pow 2)] at h
  refine (h.trans eR).trans ?_
  have e1 : (β / k) ^ 2 * (4 * q * V * (T * k) + 2 * (k * (1 - mu β)) ^ 2 * (T * q)) =
      T * ((4 * (β * q) * (β ^ 2 * V) / k + 2 * (β * q) * (β ^ 2 * (1 - mu β) ^ 2)) / β) := by field_simp
  rw [e1]
  have hbq0 : 0 ≤ β * q := mul_nonneg hβ.le hq0
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add ?_ ?_) hβ.le) hT0
  · refine div_le_div_of_nonneg_right ?_ hkR.le
    nlinarith [mul_le_mul hq1 hVb (mul_nonneg hb2.le hV0) zero_le_one]
  · nlinarith [mul_le_mul hq1 hMb (mul_nonneg hb2.le (sq_nonneg (1 - mu β))) zero_le_one]

/-- **For U(1) the drop tends to zero, however many plaquettes meet at the link.** -/
theorem tendsto_starDrop (hk : 0 < k) {t : Fin k → ℝ} (ht : ∑ j, t j = 0) : Tendsto (fun β => starDrop ρ A β t) atTop (𝓝 0) := by
  have h : Tendsto (fun β : ℝ => (∑ j, t j ^ 2) * ((64 / k + 32) / β)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (64 / k + 32 : ℝ))).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    simpa using h.const_mul (∑ j, t j ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun β => condVar_integral_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ using starDrop_le hA hβ hk ht

end Star

end RH.SharedLink.U1

end
