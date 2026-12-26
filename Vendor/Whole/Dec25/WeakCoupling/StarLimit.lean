import Vendor.Whole.Dec25.WeakCoupling.StarGluing

/-!
# Any number of plaquettes glued on one link, for SU(2): the limit, `2/(d-1)` in `d` dimensions

* **`starDrop_le`**: when the twist adds up to zero on the link (`∑ t_j = 0`), the drop is at most `|t|² (2/k + (18/k + 9/2)/β)`.
* **`tendsto_starDrop`**: so it tends to `2 |t|² / k` as `β → ∞`.
* **`tendsto_starDrop_dim`**: a uniform twist in one plane of a `d`-dimensional lattice has `k = 2 (d - 1)` and `|t|² = 2`, and the drop tends to `2/(d - 1)`:
  `2` in a sheet, `1` in three dimensions, `2/3` in four.
* **`tendsto_linkDrop4`**, `half_le_linkDrop4`: the link of the four-dimensional lattice, with its six plaquettes and their eighteen other links written out.

One link of the lattice, no more. The outer links are Haar distributed: the plaquettes that do not contain `u` are left out of the weight.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.Compactified (halfReTr)

/-! ### Moments of one plaquette -/

section Moments

variable (β : ℝ)

lemma pm1 : ∫ U, c1 U ∂(plaqLaw β) = 0 := (plaq_mean β C1).trans (by rw [I_c1, zero_div])
lemma pm2 : ∫ U, c2 U ∂(plaqLaw β) = 0 := (plaq_mean β C2).trans (by rw [I_c2, zero_div])
lemma pm3 : ∫ U, c3 U ∂(plaqLaw β) = 0 := (plaq_mean β C3).trans (by rw [I_c3, zero_div])
lemma pm23 : ∫ U, c2 U * c3 U ∂(plaqLaw β) = 0 := (plaq_mean β (C2 * C3)).trans (by rw [I_23, zero_div])
lemma pm11 : ∫ U, c1 U * c1 U ∂(plaqLaw β) = N β / Zβ β := plaq_mean β (C1 * C1)
lemma pm22 : ∫ U, c2 U * c2 U ∂(plaqLaw β) = N β / Zβ β := (plaq_mean β (C2 * C2)).trans (by rw [I_22])
lemma pm33 : ∫ U, c3 U * c3 U ∂(plaqLaw β) = N β / Zβ β := (plaq_mean β (C3 * C3)).trans (by rw [I_33])

/-- The real part of a plaquette, taken from its mean. -/
def dev (U : SUN 2) : ℝ := meanPlaq β - c0 U

lemma continuous_dev : Continuous (dev β) := continuous_const.sub continuous_c0

lemma dev_mean : ∫ U, dev β U ∂(plaqLaw β) = 0 := by
  have h : ∫ U, dev β U ∂(plaqLaw β) = I β (meanPlaq β • 1 - C0) / Zβ β := by
    rw [← plaq_mean]; congr 1; ext U; simp [dev, C0_apply]
  rw [h, map_sub, map_smul, I_one, show I β C0 = K β from rfl, smul_eq_mul, meanPlaq, div_mul_cancel₀ _ (Zβ_pos β).ne', sub_self, zero_div]

lemma c1_dev : ∫ U, c1 U * dev β U ∂(plaqLaw β) = 0 := by
  have h : ∫ U, c1 U * dev β U ∂(plaqLaw β) = I β (C1 * (meanPlaq β • 1 - C0)) / Zβ β := by
    rw [← plaq_mean]; congr 1; ext U; simp [dev, C0_apply, C1_apply]
  rw [h, I_odd β fun U => by simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, C0_apply,
    C1_apply, c0_inv, c1_inv]; ring, zero_div]

lemma dev_sq : ∫ U, dev β U * dev β U ∂(plaqLaw β) = 2 * (1 - meanPlaq β) - 3 * (N β / Zβ β) - (1 - meanPlaq β) ^ 2 := by
  have hZ := (Zβ_pos β).ne'
  have h : ∫ U, dev β U * dev β U ∂(plaqLaw β) =
      I β ((1 - C0) * (1 - C0) - (2 * (1 - meanPlaq β)) • (1 - C0) + ((1 - meanPlaq β) ^ 2) • 1) / Zβ β := by
    rw [← plaq_mean]; congr 1; ext U
    simp only [dev, ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, C0_apply,
      smul_eq_mul]; ring
  have hK : K β = meanPlaq β * Zβ β := by rw [meanPlaq, div_mul_cancel₀ _ hZ]
  rw [h, map_add, map_sub, map_smul, map_smul, map_sub, I_one, show I β ((1 - C0) * (1 - C0)) = H β from rfl, H_eq, show I β C0 = K β from rfl, hK]
  simp only [smul_eq_mul]
  field_simp; ring

end Moments

/-! ### The fit by the outer links -/

/-- What the outer links know of the current: the mean over the plaquettes `i` of the twisted sum read from plaquette `i`. -/
def fitSum {k : ℕ} (t : Fin k → ℝ) (P : Fin k → SUN 2) : ℝ := ∑ i, ∑ j, t j * c1 (P j * (P i)⁻¹)

lemma fit_identity {k : ℕ} (β : ℝ) {t : Fin k → ℝ} (ht : ∑ j, t j = 0) (P : Fin k → SUN 2) :
    k * lf c1 t P - fitSum t P = cross c2 c3 (fun _ => 1) t P + (cross c1 (dev β) t (fun _ => 1) P + k * (1 - meanPlaq β) * lf c1 t P) := by
  have h1 : ∀ R : SUN 2, ∑ j, t j * c1 (P j * R) = lf c0 t P * c1 R + lf c1 t P * c0 R - lf c2 t P * c3 R + lf c3 t P * c2 R := fun R => by
    simp only [lf, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [c1_mul]; ring
  have h2 : fitSum t P = -(lf c0 t P * lf c1 (fun _ => 1) P) + lf c1 t P * lf c0 (fun _ => 1) P + lf c2 t P * lf c3 (fun _ => 1) P -
      lf c3 t P * lf c2 (fun _ => 1) P := by
    simp only [fitSum, h1, c0_inv, c1_inv, c2_inv, c3_inv]
    simp only [lf, one_mul, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have d1 : lf (dev β) (fun _ => 1) P = k * meanPlaq β - lf c0 (fun _ => 1) P := by
    simp only [lf, dev, one_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have d2 : lf (dev β) t P = -lf c0 t P := by
    simp only [lf, dev, mul_sub, sum_sub_distrib, ← sum_mul, ht, zero_mul, zero_sub]
  rw [h2, cross, cross, d1, d2]; ring

lemma continuous_fitSum {k : ℕ} (t : Fin k → ℝ) : Continuous (fitSum t) := by
  unfold fitSum
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_c1.comp (by fun_prop))

section Star

variable {O : Type*} [MeasurableSpace O] {k : ℕ} {ρ : Measure O} [IsProbabilityMeasure ρ] {A : O → Fin k → SUN 2}
variable (hA : MeasurePreserving A ρ (Measure.pi fun _ : Fin k => sunHaar 2))
include hA

omit hA in
lemma fit_star (t : Fin k → ℝ) (x : O × SUN 2) : fitSum t (star A x) = fitSum t (A x.1) := by
  unfold fitSum star
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 2; group

/-- **The drop from above**, for a twist that adds up to zero on the link. -/
theorem starDrop_le {β : ℝ} (hβ : 0 < β) (hk : 0 < k) {t : Fin k → ℝ} (ht : ∑ j, t j = 0) :
    starDrop ρ A β t ≤ (∑ j, t j ^ 2) * (2 / k + (18 / k + 9 / 2) / β) := by
  have := plaq_prob β
  have := star_prob hA β
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set T := ∑ j, t j ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  set m := meanPlaq β with hm
  set q := N β / Zβ β with hq
  have hqm : β * q = m := by rw [hq, hm, meanPlaq, ← beta_N, mul_div_assoc]
  have hq0 : 0 ≤ q := div_nonneg (N_nonneg β) (Zβ_pos β).le
  have hm1 : m ≤ 1 := meanPlaq_le_one β
  have hm0 : 0 ≤ m := meanPlaq_nonneg hβ.le
  have hgap : β * (1 - m) ≤ 3 / 2 := by
    have h := meanPlaq_ge hβ
    rw [← hm] at h
    have : 1 - m ≤ 3 / (2 * β) := by linarith
    calc β * (1 - m) ≤ β * (3 / (2 * β)) := mul_le_mul_of_nonneg_left this hβ.le
      _ = 3 / 2 := by field_simp
  set V := ∫ U, dev β U * dev β U ∂(plaqLaw β) with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => mul_self_nonneg _
  have hVb : β ^ 2 * V ≤ 9 / 2 := by
    rw [hV, dev_sq, ← hm, ← hq]
    have e : β ^ 2 * (2 * (1 - m) - 3 * q - (1 - m) ^ 2) = 2 * β * (β * (1 - m)) - 3 * β * (β * q) - (β * (1 - m)) ^ 2 := by ring
    rw [e, hqm]
    nlinarith [sq_nonneg (β * (1 - m)), mul_nonneg hβ.le (sub_nonneg.mpr hm1)]
  set C := cross c2 c3 (fun _ : Fin k => (1 : ℝ)) t with hC
  set R : (Fin k → SUN 2) → ℝ := fun P => cross c1 (dev β) t (fun _ => 1) P + k * (1 - m) * lf c1 t P with hR
  have cC : Continuous C := continuous_cross continuous_c2 continuous_c3 _ t
  have cX := continuous_cross continuous_c1 (continuous_dev β) t (fun _ : Fin k => (1 : ℝ))
  have cl := continuous_lf continuous_c1 t
  have cR : Continuous R := cX.add (continuous_const.mul cl)
  have hsum1 : ∑ _j : Fin k, (1 : ℝ) ^ 2 = k := by simp
  have eC : ∫ P, C P ^ 2 ∂(Measure.pi fun _ : Fin k => plaqLaw β) = 2 * q * q * (k * T) := by
    have h := mean_cross (ν := plaqLaw β) continuous_c2 continuous_c3 (pm2 β) (pm3 β) (pm23 β) k (fun _ => 1) t
    rw [pm22, pm33, hsum1] at h
    simp only [one_mul, ht] at h
    rw [hC, h]; ring
  have eX : ∫ P, cross c1 (dev β) t (fun _ => 1) P ^ 2 ∂(Measure.pi fun _ : Fin k => plaqLaw β) = 2 * q * V * (T * k) := by
    have h := mean_cross (ν := plaqLaw β) continuous_c1 (continuous_dev β) (pm1 β) (dev_mean β) (c1_dev β) k t (fun _ => 1)
    rw [pm11, hsum1] at h
    simp only [mul_one, ht] at h
    rw [h]; ring
  have eL : ∫ P, lf c1 t P * lf c1 t P ∂(Measure.pi fun _ : Fin k => plaqLaw β) = T * q := by
    rw [mean_lf_mul continuous_c1 continuous_c1 (pm1 β) (pm1 β), pm11]
    congr 1; exact sum_congr rfl fun j _ => (sq (t j)).symm
  have eR : ∫ P, R P ^ 2 ∂(Measure.pi fun _ : Fin k => plaqLaw β) ≤ 4 * q * V * (T * k) + 2 * (k * (1 - m)) ^ 2 * (T * q) := by
    have i1 : Integrable (fun P => 2 * cross c1 (dev β) t (fun _ => 1) P ^ 2) (Measure.pi fun _ : Fin k => plaqLaw β) := (pi_integrable (cX.pow 2)).const_mul 2
    have i2 : Integrable (fun P => (2 * (k * (1 - m)) ^ 2) * (lf c1 t P * lf c1 t P)) (Measure.pi fun _ : Fin k => plaqLaw β) :=
      (pi_integrable (cl.mul cl)).const_mul _
    calc _ ≤ ∫ P, (2 * cross c1 (dev β) t (fun _ => 1) P ^ 2 + (2 * (k * (1 - m)) ^ 2) * (lf c1 t P * lf c1 t P)) ∂(Measure.pi fun _ : Fin k => plaqLaw β) :=
          integral_mono (pi_integrable (F := fun P => R P ^ 2) (cR.pow 2)) (i1.add i2) fun P => by
            have h := sq_nonneg (cross c1 (dev β) t (fun _ => 1) P - k * (1 - m) * lf c1 t P)
            simp only [hR]
            linarith [h]
      _ = _ := by rw [integral_add i1 i2, integral_const_mul, integral_const_mul, eX, eL]; ring
  have eCR : ∫ P, C P * R P ∂(Measure.pi fun _ : Fin k => plaqLaw β) = 0 := pi_odd β (cC.mul cR) fun P => by
    have hd : ∀ s : Fin k → ℝ, lf (dev β) s (fun j => (P j)⁻¹) = lf (dev β) s P := fun s => by simp only [lf, dev, c0_inv]
    simp only [hC, hR, cross, lf_inv c1 c1_inv, lf_inv c2 c2_inv, lf_inv c3 c3_inv, hd]; ring
  have eT : ∫ P, (β / k * (C P + R P)) ^ 2 ∂(Measure.pi fun _ : Fin k => plaqLaw β) ≤
      (β / k) ^ 2 * (2 * q * q * (k * T) + (4 * q * V * (T * k) + 2 * (k * (1 - m)) ^ 2 * (T * q))) := by
    have i1 : Integrable (fun P => C P ^ 2) (Measure.pi fun _ : Fin k => plaqLaw β) := pi_integrable (cC.pow 2)
    have i2 : Integrable (fun P => 2 * (C P * R P)) (Measure.pi fun _ : Fin k => plaqLaw β) := (pi_integrable (cC.mul cR)).const_mul 2
    have i3 : Integrable (fun P => R P ^ 2) (Measure.pi fun _ : Fin k => plaqLaw β) := pi_integrable (cR.pow 2)
    have i12 : Integrable (fun P => C P ^ 2 + 2 * (C P * R P)) (Measure.pi fun _ : Fin k => plaqLaw β) := i1.add i2
    calc _ = (β / k) ^ 2 * ∫ P, ((C P ^ 2 + 2 * (C P * R P)) + R P ^ 2) ∂(Measure.pi fun _ : Fin k => plaqLaw β) := by
          rw [← integral_const_mul]; congr 1; ext P; ring
      _ = (β / k) ^ 2 * (2 * q * q * (k * T) + ∫ P, R P ^ 2 ∂(Measure.pi fun _ : Fin k => plaqLaw β)) := by
          rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, eCR, eC, mul_zero, add_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hgm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : O × SUN 2 → O) inferInstance] fun x : O × SUN 2 => β / k * fitSum t (A x.1) :=
    ((((continuous_fitSum t).measurable.comp hA.measurable).const_mul (β / k)).comp (comap_measurable (Prod.fst : O × SUN 2 → O))).stronglyMeasurable
  have hg : MemLp (fun x : O × SUN 2 => β / k * fitSum t (A x.1)) 2 (starLaw ρ A β) := by
    have h := star_memLp hA β (F := fun P => β / k * fitSum t P) (continuous_const.mul (continuous_fitSum t))
    simpa only [fit_star] using h
  have h := condVar_le_of_fit (measurable_fst : Measurable (Prod.fst : O × SUN 2 → O)).comap_le (current_memLp hA β t) hg hgm
  have e : ∀ x : O × SUN 2, (starCurrent A β t x - β / k * fitSum t (A x.1)) ^ 2 = (fun P => (β / k * (C P + R P)) ^ 2) (star A x) := fun x => by
    have hid := fit_identity β ht (star A x)
    simp only [hC, hR, hm]
    rw [← hid, fit_star, starCurrent]; congr 1; field_simp
  simp only [e] at h
  rw [star_mean hA β (F := fun P => (β / k * (C P + R P)) ^ 2) ((continuous_const.mul (cC.add cR)).pow 2)] at h
  refine (h.trans eT).trans ?_
  have e1 : (β / k) ^ 2 * (2 * q * q * (k * T) + (4 * q * V * (T * k) + 2 * (k * (1 - m)) ^ 2 * (T * q))) =
      T * (2 * (β * q) ^ 2 / k + (4 * (β * q) * (β ^ 2 * V) / k + 2 * (β * q) * (β * (1 - m)) ^ 2) / β) := by field_simp
  rw [e1, hqm]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hT0
  · have h1 : m ^ 2 ≤ 1 := pow_le_one₀ hm0 hm1
    exact div_le_div_of_nonneg_right (by linarith) hkR.le
  · refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hβ.le
    · refine div_le_div_of_nonneg_right ?_ hkR.le
      have h1 : m * (β ^ 2 * V) ≤ 1 * (9 / 2) := mul_le_mul hm1 hVb (mul_nonneg (sq_nonneg β) hV0) zero_le_one
      linarith
    · have hs : (β * (1 - m)) ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ (mul_nonneg hβ.le (sub_nonneg.mpr hm1)) hgap 2
      have h1 : m * (β * (1 - m)) ^ 2 ≤ 1 * (3 / 2) ^ 2 := mul_le_mul hm1 hs (sq_nonneg _) zero_le_one
      linarith

/-- **The drop of a link with `k` plaquettes tends to `2 |t|² / k`.** -/
theorem tendsto_starDrop (hk : 0 < k) {t : Fin k → ℝ} (ht : ∑ j, t j = 0) :
    Tendsto (fun β => starDrop ρ A β t) atTop (𝓝 (2 * (∑ j, t j ^ 2) / k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set T := ∑ j, t j ^ 2 with hT
  have hinv : ∀ c : ℝ, Tendsto (fun β : ℝ => c / β) atTop (𝓝 0) := fun c => tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Tendsto (fun β => 2 * T * meanPlaq β / (k * meanPlaq β + 2 / β)) atTop (𝓝 (2 * T / k)) := by
    have h := (tendsto_meanPlaq.const_mul (2 * T)).div ((tendsto_meanPlaq.const_mul (k : ℝ)).add (hinv 2)) (by simpa using hkR.ne')
    have e : 2 * T * 1 / (k * 1 + 0) = 2 * T / (k : ℝ) := by simp
    rw [e] at h
    exact h
  have hhi : Tendsto (fun β : ℝ => T * (2 / k + (18 / k + 9 / 2) / β)) atTop (𝓝 (2 * T / k)) := by
    have h := ((hinv (18 / k + 9 / 2)).const_add (2 / (k : ℝ))).const_mul T
    have e : T * (2 / (k : ℝ) + 0) = 2 * T / k := by ring
    rwa [e] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ using starDrop_ge hA hβ t
  · filter_upwards [eventually_gt_atTop 0] with β hβ using starDrop_le hA hβ hk ht

end Star

/-- **The drop in `d` dimensions tends to `2/(d - 1)`** for a uniform twist in one plane: `2 (d - 1)` plaquettes meet at the link, and the twist is `1` on one of
them, `-1` on the one across the link, and `0` on the others. -/
theorem tendsto_starDrop_dim {d : ℕ} (hd : 2 ≤ d) {O : Type*} [MeasurableSpace O] {ρ : Measure O} [IsProbabilityMeasure ρ]
    {A : O → Fin (2 * (d - 1)) → SUN 2} (hA : MeasurePreserving A ρ (Measure.pi fun _ => sunHaar 2)) {t : Fin (2 * (d - 1)) → ℝ}
    (ht : ∑ j, t j = 0) (ht2 : ∑ j, t j ^ 2 = 2) : Tendsto (fun β => starDrop ρ A β t) atTop (𝓝 (2 / ((d : ℝ) - 1))) := by
  have h := tendsto_starDrop hA (by omega) ht
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hpos : (0 : ℝ) < (d : ℝ) - 1 := by rw [← hd1]; exact_mod_cast (by omega : 0 < d - 1)
  rw [ht2, Nat.cast_mul, hd1] at h
  have e : 2 * 2 / (((2 : ℕ) : ℝ) * ((d : ℝ) - 1)) = 2 / ((d : ℝ) - 1) := by push_cast; field_simp
  rwa [e] at h

/-! ### The link of the four-dimensional lattice -/

/-- The uniform twist in one plane, on the six plaquettes at a link: the two in that plane see it with opposite signs. -/
def planeTwist : Fin 6 → ℝ := ![1, -1, 0, 0, 0, 0]

/-- The eighteen other links of the six plaquettes, three on each. -/
def outer4 (x : Fin 6 → SUN 2 × SUN 2 × SUN 2) (j : Fin 6) : SUN 2 := (x j).1 * ((x j).2.1 * (x j).2.2)

/-- The law of the eighteen links: Haar on each. -/
def outerLaw4 : Measure (Fin 6 → SUN 2 × SUN 2 × SUN 2) := Measure.pi fun _ => (sunHaar 2).prod ((sunHaar 2).prod (sunHaar 2))

instance : IsProbabilityMeasure outerLaw4 := by unfold outerLaw4; infer_instance

lemma outer4_preserving : MeasurePreserving outer4 outerLaw4 (Measure.pi fun _ => sunHaar 2) :=
  measurePreserving_pi (fun _ : Fin 6 => (sunHaar 2).prod ((sunHaar 2).prod (sunHaar 2))) (fun _ => sunHaar 2) fun _ => mul_three_preserving

/-- The drop of one link of the four-dimensional lattice, for a uniform twist in one plane. -/
def linkDrop4 (β : ℝ) : ℝ := starDrop outerLaw4 outer4 β planeTwist

/-- **In four dimensions the drop of one link tends to `2/3`.** -/
theorem tendsto_linkDrop4 : Tendsto linkDrop4 atTop (𝓝 (2 / 3)) := by
  have h := tendsto_starDrop outer4_preserving (by norm_num) (t := planeTwist) (by simp [planeTwist, Fin.sum_univ_six])
  have e : 2 * (∑ j, planeTwist j ^ 2) / ((6 : ℕ) : ℝ) = 2 / 3 := by simp [planeTwist, Fin.sum_univ_six]; norm_num
  rwa [e] at h

/-- **However weak the coupling, the drop of a four-dimensional link is at least `1/2`.** -/
theorem half_le_linkDrop4 {β : ℝ} (hβ : 3 ≤ β) : 1 / 2 ≤ linkDrop4 β := by
  have hβ0 : 0 < β := by linarith
  have h := starDrop_ge outer4_preserving hβ0 planeTwist
  have hT : ∑ j, planeTwist j ^ 2 = 2 := by simp [planeTwist, Fin.sum_univ_six]; norm_num
  rw [hT] at h
  refine le_trans ?_ h
  have h1 := meanPlaq_ge hβ0
  have h2 : 3 / (2 * β) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : 2 / β ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hβ
  have h4 : 0 < 2 / β := by positivity
  have hm : 1 / 2 ≤ meanPlaq β := by linarith
  rw [le_div_iff₀ (by push_cast; linarith)]
  push_cast; linarith

end RH.SharedLink

end
