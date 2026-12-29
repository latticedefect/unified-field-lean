import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gauge orbits: an integral of an invariant weight, from one that is fixed to a point

`S ≥ 0` is a function on a compact space `U` with a probability measure, unchanged by the maps `act g` of a compact family and by the finitely many maps `fl i`, all of which keep the measure. `G ≥ 0` is any function: it
fixes the gauge. With `N_β(u) = ∫ e^{−β G(g·u)} dg`:

* `fix_eq`: `∫ e^{−βS} N_β = ∫ e^{−β(S + G)}`, exactly. The right side has isolated minima.
* **`orbit_limit`**: if `ω(β) ∑ᵢ N_β(flᵢ u) → n` near every zero of `S` and `ω₂(β) ∫ e^{−β(S+G)} → i`, then `(ω₂/ω)(β) ∫ e^{−βS} → (number of maps fl) · i/n`.

Why it is here: the zeros of the twisted Wilson action are a few whole gauge orbits. This takes them out with no Jacobian and no choice of a slice: only the average `N_β` is needed, near one orbit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory Filter Topology Real

variable {U Γ : Type*} [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ] [SecondCountableTopology Γ]
  {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure Γ} [IsProbabilityMeasure ν]
  {S G : U → ℝ} {act : Γ → U → U}

/-- The average that fixes the gauge. -/
def gfix (ν : Measure Γ) (act : Γ → U → U) (G : U → ℝ) (β : ℝ) (u : U) : ℝ := ∫ g, exp (-(β * G (act g u))) ∂ν

theorem compact_integrable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {m : Measure Y} [IsFiniteMeasure m] {f : Y → ℝ}
    (hf : Continuous f) : Integrable f m := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem gfix_nonneg (β : ℝ) (u : U) : 0 ≤ gfix ν act G β u := integral_nonneg fun _ => (exp_pos _).le

omit [CompactSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] in
theorem gfix_le_one (hG : Continuous G) (hG0 : ∀ u, 0 ≤ G u) (ha : Continuous fun p : Γ × U => act p.1 p.2) {β : ℝ} (hβ : 0 ≤ β) (u : U) : gfix ν act G β u ≤ 1 := by
  have hc : Continuous fun g => exp (-(β * G (act g u))) := by
    have := hG.comp (ha.comp (Continuous.prodMk_left u)); fun_prop
  have h := integral_mono (compact_integrable (m := ν) hc) (integrable_const (1 : ℝ)) fun g => exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (hG0 _)))
  simpa [gfix] using h

theorem integrable_weight (hS : Continuous S) (hG : Continuous G) (ha : Continuous fun p : Γ × U => act p.1 p.2) (β : ℝ) :
    Integrable (fun p : U × Γ => exp (-(β * S p.1)) * exp (-(β * G (act p.2 p.1)))) (μ.prod ν) := by
  refine compact_integrable ?_
  have h1 : Continuous fun p : U × Γ => S p.1 := hS.comp continuous_fst
  have h2 : Continuous fun p : U × Γ => G (act p.2 p.1) := hG.comp (ha.comp (continuous_snd.prodMk continuous_fst))
  fun_prop

/-- **Averaging over the gauge group fixes the gauge**, exactly. -/
theorem fix_eq (hS : Continuous S) (hG : Continuous G) (ha : Continuous fun p : Γ × U => act p.1 p.2) (hmp : ∀ g, MeasurePreserving (act g) μ μ) (hinv : ∀ g u, S (act g u) = S u) (β : ℝ) :
    ∫ u, exp (-(β * S u)) * gfix ν act G β u ∂μ = ∫ u, exp (-(β * (S u + G u))) ∂μ := by
  have hi := integrable_weight (μ := μ) (ν := ν) hS hG ha β
  have h1 : ∫ u, exp (-(β * S u)) * gfix ν act G β u ∂μ = ∫ u, ∫ g, exp (-(β * S u)) * exp (-(β * G (act g u))) ∂ν ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [gfix]
    rw [integral_const_mul]
  rw [h1, integral_integral_swap hi]
  have h2 : ∀ g, ∫ u, exp (-(β * S u)) * exp (-(β * G (act g u))) ∂μ = ∫ u, exp (-(β * (S u + G u))) ∂μ := fun g => by
    have hc : Continuous fun u => exp (-(β * (S u + G u))) := by fun_prop
    have h := integral_map (hmp g).measurable.aemeasurable (f := fun u => exp (-(β * (S u + G u)))) (by rw [(hmp g).map_eq]; exact hc.aestronglyMeasurable)
    rw [(hmp g).map_eq] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show exp _ * exp _ = exp _
    rw [← exp_add, hinv]
    congr 1; ring
  simp only [h2]
  rw [integral_const, probReal_univ, one_smul]

/-- **The invariant integral from the fixed one.** -/
theorem orbit_limit {ι : Type*} [Fintype ι] {fl : ι → U → U} (hS : Continuous S) (hS0 : ∀ u, 0 ≤ S u) (hG : Continuous G) (hG0 : ∀ u, 0 ≤ G u)
    (ha : Continuous fun p : Γ × U => act p.1 p.2) (hmp : ∀ g, MeasurePreserving (act g) μ μ) (hinv : ∀ g u, S (act g u) = S u)
    (hfc : ∀ i, Continuous (fl i)) (hfm : ∀ i, MeasurePreserving (fl i) μ μ) (hfi : ∀ i u, S (fl i u) = S u) {ω ω₂ : ℝ → ℝ} {n i₀ : ℝ} (hn : 0 < n)
    (hω : ∀ β, 0 < β → 0 < ω β) (hω₂ : ∀ β, 0 < β → 0 < ω₂ β)
    (hN : ∀ u, S u = 0 → Tendsto (fun z : ℝ × U => ω z.1 * ∑ i, gfix ν act G z.1 (fl i z.2)) (atTop ×ˢ 𝓝 u) (𝓝 n))
    (hI : Tendsto (fun β => ω₂ β * ∫ u, exp (-(β * (S u + G u))) ∂μ) atTop (𝓝 i₀))
    (hd1 : ∀ c : ℝ, 0 < c → Tendsto (fun β => ω₂ β / ω β * exp (-(β * c))) atTop (𝓝 0)) (hd2 : ∀ c : ℝ, 0 < c → Tendsto (fun β => ω₂ β * exp (-(β * c))) atTop (𝓝 0)) :
    Tendsto (fun β => ω₂ β / ω β * ∫ u, exp (-(β * S u)) ∂μ) atTop (𝓝 (Fintype.card ι * i₀ / n)) := by
  classical
  set k : ℝ := (Fintype.card ι : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set M : ℝ → U → ℝ := fun β u => ∑ i, gfix ν act G β (fl i u) with hM
  set J : ℝ → ℝ := fun β => ∫ u, exp (-(β * (S u + G u))) ∂μ with hJ
  set Z : ℝ → ℝ := fun β => ∫ u, exp (-(β * S u)) ∂μ with hZ
  have hSi : ∀ β, Integrable (fun u => exp (-(β * S u))) μ := fun β => compact_integrable (by fun_prop)
  have hM0 : ∀ β u, 0 ≤ M β u := fun β u => Finset.sum_nonneg fun i _ => gfix_nonneg _ _
  have hMk : ∀ β u, 0 ≤ β → M β u ≤ k := fun β u hβ => by
    refine (Finset.sum_le_sum fun i _ => gfix_le_one hG hG0 ha hβ (fl i u)).trans (le_of_eq ?_)
    simp [hk]
  -- each `N ∘ flᵢ` with the weight is the fixed integral
  have hNi : ∀ β, Integrable (fun u => exp (-(β * S u)) * gfix ν act G β u) μ := fun β => by
    have h := (integrable_weight (μ := μ) (ν := ν) hS hG ha β).integral_prod_left
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp only [gfix]
    rw [integral_const_mul]
  have hNf : ∀ β i, Integrable (fun u => exp (-(β * S u)) * gfix ν act G β (fl i u)) μ := fun β i => by
    have h := (hfm i).integrable_comp_of_integrable (hNi β)
    refine h.congr (Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply, hfi]
  have hsum : ∀ β, ∫ u, exp (-(β * S u)) * M β u ∂μ = k * J β := fun β => by
    simp only [hM, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hNf β i]
    have h1 : ∀ i, ∫ u, exp (-(β * S u)) * gfix ν act G β (fl i u) ∂μ = J β := fun i => by
      have h := integral_map (hfm i).measurable.aemeasurable (f := fun u => exp (-(β * S u)) * gfix ν act G β u) (by rw [(hfm i).map_eq]; exact (hNi β).aestronglyMeasurable)
      rw [(hfm i).map_eq] at h
      show _ = ∫ u, exp (-(β * (S u + G u))) ∂μ
      rw [← fix_eq (ν := ν) hS hG ha hmp hinv β, h]
      simp only [hfi]
    simp only [h1]
    simp [hk]
  have hMi : ∀ β, Integrable (fun u => exp (-(β * S u)) * M β u) μ := fun β => by
    simp only [hM, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => hNf β i
  -- two bounds at a small error
  have key : ∀ ε : ℝ, 0 < ε → ε < n → ∀ᶠ β in atTop, (k * (ω₂ β * J β) - ε) / (n + ε) ≤ ω₂ β / ω β * Z β ∧ ω₂ β / ω β * Z β ≤ k * (ω₂ β * J β) / (n - ε) + ε := by
    intro ε hε hεn
    set K : Set U := {u | S u = 0} with hKd
    have hK : IsCompact K := (isClosed_eq hS continuous_const).isCompact
    have h1 : {z : ℝ × U | |ω z.1 * M z.1 z.2 - n| < ε} ∈ atTop ×ˢ 𝓝ˢ K := by
      refine hK.mem_prod_nhdsSet_of_forall fun u hu => ?_
      have := (hN u hu).eventually (Metric.ball_mem_nhds n hε)
      exact this.mono fun z hz => by simpa [Real.dist_eq] using hz
    obtain ⟨A, hA, W, hW, hAW⟩ := mem_prod_iff.1 h1
    obtain ⟨V, hVo, hKV, hVW⟩ := mem_nhdsSet_iff_exists.1 hW
    -- off `V` the action is bounded below
    obtain ⟨c, hc, hcV⟩ : ∃ c : ℝ, 0 < c ∧ ∀ u ∉ V, c ≤ S u := by
      by_cases hne : (Vᶜ).Nonempty
      · obtain ⟨u₀, hu₀, hmin⟩ := hVo.isClosed_compl.isCompact.exists_isMinOn hne hS.continuousOn
        exact ⟨S u₀, lt_of_le_of_ne (hS0 u₀) fun h => hu₀ (hKV h.symm), fun u hu => hmin hu⟩
      · exact ⟨1, one_pos, fun u hu => absurd ⟨u, hu⟩ hne⟩
    have hVm : MeasurableSet V := hVo.measurableSet
    have e1 := (hd1 c hc).eventually (gt_mem_nhds hε)
    have e2 := ((hd2 c hc).mul_const k).eventually (gt_mem_nhds (by simpa using hε : (0 : ℝ) * k < ε))
    filter_upwards [hA, eventually_gt_atTop 0, e1, e2] with β hβA hβ h3 h4
    have hωβ := hω β hβ
    have hω₂β := hω₂ β hβ
    have hin : ∀ u ∈ V, |ω β * M β u - n| < ε := fun u hu => hAW (Set.mk_mem_prod hβA (hVW hu))
    have hoff : ∀ u ∈ Vᶜ, exp (-(β * S u)) ≤ exp (-(β * c)) := fun u hu =>
      exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hcV u hu) hβ.le))
    have hZs : Z β = ∫ u in V, exp (-(β * S u)) ∂μ + ∫ u in Vᶜ, exp (-(β * S u)) ∂μ := (integral_add_compl hVm (hSi β)).symm
    have hJs : k * J β = ∫ u in V, exp (-(β * S u)) * M β u ∂μ + ∫ u in Vᶜ, exp (-(β * S u)) * M β u ∂μ := by
      rw [← hsum, integral_add_compl hVm (hMi β)]
    set a := ∫ u in V, exp (-(β * S u)) ∂μ with haa
    set b := ∫ u in Vᶜ, exp (-(β * S u)) ∂μ with hbb
    set a' := ∫ u in V, exp (-(β * S u)) * M β u ∂μ with haa'
    set b' := ∫ u in Vᶜ, exp (-(β * S u)) * M β u ∂μ with hbb'
    have ha0 : 0 ≤ a := integral_nonneg fun _ => (exp_pos _).le
    have hb0 : 0 ≤ b := integral_nonneg fun _ => (exp_pos _).le
    have hb'0 : 0 ≤ b' := integral_nonneg fun u => mul_nonneg (exp_pos _).le (hM0 β u)
    have hprob : (μ.restrict Vᶜ).real Set.univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]; exact measureReal_le_one
    have hb1 : b ≤ exp (-(β * c)) := by
      have h := setIntegral_mono_on (hSi β).integrableOn (integrable_const (exp (-(β * c)))).integrableOn hVm.compl hoff
      rw [integral_const, smul_eq_mul] at h
      exact h.trans (mul_le_of_le_one_left (exp_pos _).le hprob)
    have hb'1 : b' ≤ k * exp (-(β * c)) := by
      have h := setIntegral_mono_on (hMi β).integrableOn (integrable_const (k * exp (-(β * c)))).integrableOn hVm.compl
        (fun u hu => by rw [mul_comm k]; exact mul_le_mul (hoff u hu) (hMk β u hβ.le) (hM0 β u) (exp_pos _).le)
      rw [integral_const, smul_eq_mul] at h
      exact h.trans (mul_le_of_le_one_left (by positivity) hprob)
    have h5 : (n - ε) * a ≤ ω β * a' := by
      rw [haa, haa', ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on ((hSi β).const_mul _).integrableOn ((hMi β).const_mul _).integrableOn hVm fun u hu => ?_
      have := (abs_lt.1 (hin u hu)).1
      nlinarith [exp_pos (-(β * S u))]
    have h6 : ω β * a' ≤ (n + ε) * a := by
      rw [haa, haa', ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on ((hMi β).const_mul _).integrableOn ((hSi β).const_mul _).integrableOn hVm fun u hu => ?_
      have := (abs_lt.1 (hin u hu)).2
      nlinarith [exp_pos (-(β * S u))]
    have hr : 0 < ω₂ β / ω β := div_pos hω₂β hωβ
    constructor
    · rw [div_le_iff₀ (by linarith)]
      -- `k ω₂ J = ω₂ (a' + b')`
      have h7 : k * (ω₂ β * J β) = ω₂ β / ω β * (ω β * a') + ω₂ β * b' := by
        rw [show k * (ω₂ β * J β) = ω₂ β * (k * J β) by ring, hJs]; field_simp
      have h8 : ω₂ β / ω β * (ω β * a') ≤ ω₂ β / ω β * ((n + ε) * a) := mul_le_mul_of_nonneg_left h6 hr.le
      have h9 : ω₂ β * b' ≤ ω₂ β * (k * exp (-(β * c))) := mul_le_mul_of_nonneg_left hb'1 hω₂β.le
      have h10 : ω₂ β / ω β * ((n + ε) * a) ≤ ω₂ β / ω β * Z β * (n + ε) := by
        rw [hZs]
        have : 0 ≤ ω₂ β / ω β * b * (n + ε) := by positivity
        nlinarith
      nlinarith
    · have hne : 0 < n - ε := by linarith
      have h7 : ω₂ β / ω β * a ≤ k * (ω₂ β * J β) / (n - ε) := by
        rw [le_div_iff₀ hne]
        have h8 : ω₂ β / ω β * ((n - ε) * a) ≤ ω₂ β / ω β * (ω β * a') := mul_le_mul_of_nonneg_left h5 hr.le
        have h9 : ω₂ β / ω β * (ω β * a') = ω₂ β * a' := by field_simp
        have h10 : ω₂ β * a' ≤ ω₂ β * (k * J β) := mul_le_mul_of_nonneg_left (by rw [hJs]; linarith) hω₂β.le
        nlinarith
      have h8 : ω₂ β / ω β * b ≤ ω₂ β / ω β * exp (-(β * c)) := mul_le_mul_of_nonneg_left hb1 hr.le
      rw [hZs, mul_add]
      linarith
  -- let the error go to zero
  have hkI : Tendsto (fun β => k * (ω₂ β * J β)) atTop (𝓝 (k * i₀)) := hI.const_mul k
  have lim1 : Tendsto (fun ε : ℝ => (k * i₀ - ε) / (n + ε)) (𝓝[>] 0) (𝓝 (k * i₀ / n)) := by
    have h : ContinuousAt (fun ε : ℝ => (k * i₀ - ε) / (n + ε)) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hn.ne')
    have := h.tendsto
    simp only [sub_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim2 : Tendsto (fun ε : ℝ => k * i₀ / (n - ε) + ε) (𝓝[>] 0) (𝓝 (k * i₀ / n)) := by
    have h : ContinuousAt (fun ε : ℝ => k * i₀ / (n - ε) + ε) 0 := ContinuousAt.add (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hn.ne')) continuousAt_id
    have := h.tendsto
    simp only [sub_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < n := Ioo_mem_nhdsGT hn
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ε, h1, h2, h3⟩ := ((lim1.eventually (lt_mem_nhds ha)).and small).exists
    have h4 : Tendsto (fun β => (k * (ω₂ β * J β) - ε) / (n + ε)) atTop (𝓝 ((k * i₀ - ε) / (n + ε))) := (hkI.sub_const ε).div_const _
    filter_upwards [key ε h2 h3, h4.eventually (lt_mem_nhds h1)] with β hβ h5
    exact h5.trans_le hβ.1
  · obtain ⟨ε, h1, h2, h3⟩ := ((lim2.eventually (gt_mem_nhds ha)).and small).exists
    have h4 : Tendsto (fun β => k * (ω₂ β * J β) / (n - ε) + ε) atTop (𝓝 (k * i₀ / (n - ε) + ε)) := (hkI.div_const _).add_const ε
    filter_upwards [key ε h2 h3, h4.eventually (gt_mem_nhds h1)] with β hβ h5
    exact hβ.2.trans_lt h5

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.orbit_limit
