import Vendor.Whole.Jan01.ShrinkingPair.EveryEnd

/-!
# Every motion lasts for ever, or ends in a collision, or flies off to infinity

Tom, 2027-01-01: "wire it all up and prove it". The second half of the theorem of Painlevé and von Zeipel (the first is `RH.ShrinkingPair.every_end`), with no hypothesis, for any number of bodies of any positive masses.

* **`extends_past`**: if at the end of a finite time the bodies have limiting positions and no two of them agree, the motion goes on past it.
* **`every_start`**: from every state without a collision, the motion lasts for ever, or after a finite time two bodies meet, or after a finite time the bodies fly off to infinity.
* **`no_global_iff`**: so the states that Coley's BS1 (A) counts are exactly those two kinds.

**The proof.** Near limits that are different places the forces are bounded, so the velocities have limits too, and Newton's equations start again from there (Picard and Lindelöf). A longest motion exists because two motions from one state agree (`RH.SixBodies.unique`).

**Not here.** That collisions have volume zero (Saari); motion after a collision.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies

variable {N : ℕ} {m : Fin N → ℝ}

/-- A state with no two bodies at one place. -/
def Apart (z : (Fin N → E3) × (Fin N → E3)) : Prop := ∀ i j, i ≠ j → z.1 i ≠ z.1 j

theorem isOpen_apart : IsOpen {z : (Fin N → E3) × (Fin N → E3) | Apart z} := by
  have e : {z : (Fin N → E3) × (Fin N → E3) | Apart z} = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {z | z.1 i ≠ z.1 j} := by ext z; simp [Apart]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_ne_fun ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_fst)

theorem solution_of_curve {T : ℝ} {f : ℝ → (Fin N → E3) × (Fin N → E3)} {z : (Fin N → E3) × (Fin N → E3)} (h0 : f 0 = z) (h : IsCurve m T f) : IsNBodySolution m T z.1 z.2 (fun t => (f t).1) fun t => (f t).2 :=
  ⟨congrArg Prod.fst h0, congrArg Prod.snd h0, fun t ht => ⟨(h t ht).1, (h t ht).2.fst, (h t ht).2.snd⟩⟩

theorem curve_mono {T T' : ℝ} (hT : T' ≤ T) {f : ℝ → (Fin N → E3) × (Fin N → E3)} (h : IsCurve m T f) : IsCurve m T' f := fun t ht => h t ⟨ht.1, ht.2.trans_le hT⟩

/-- Newton's equations start from every state without a collision, at every time. -/
theorem starts (m : Fin N → ℝ) {z : (Fin N → E3) × (Fin N → E3)} (hz : Apart z) (T : ℝ) :
    ∃ α : ℝ → (Fin N → E3) × (Fin N → E3), α T = z ∧ ∃ ε > 0, ∀ t ∈ Ioo (T - ε) (T + ε), Apart (α t) ∧ HasDerivAt α (field m (α t)) t := by
  obtain ⟨α, h0, ε, hε, h⟩ := (field_contDiffAt m hz).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ T
  have hc : ContinuousAt α T := (h T ⟨by linarith, by linarith⟩).continuousAt
  have h1 : ∀ᶠ t in 𝓝 T, Apart (α t) := hc.eventually (isOpen_apart.mem_nhds (by rw [h0]; exact hz))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨α, h0, min ε δ, lt_min hε hδ, fun t ht => ⟨h2 t ?_, h t ⟨?_, ?_⟩⟩⟩
  · rw [Real.ball_eq_Ioo]; exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩
  · linarith [ht.1, min_le_left ε δ]
  · linarith [ht.2, min_le_left ε δ]

/-- Where the limits are different places the velocities have limits too. -/
theorem velocity_limit {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) {L : Fin N → E3} (hL : Tendsto q (𝓝[<] T) (𝓝 L)) (hLa : ∀ i j, i ≠ j → L i ≠ L j) :
    ∃ V, Tendsto v (𝓝[<] T) (𝓝 V) := by
  have hcf : ContinuousAt (fun x : Fin N → E3 => fun i => accel m x i) L := by
    have h1 := (field_contDiffAt m (z := (L, 0)) hLa).continuousAt.snd
    exact h1.comp (f := fun x : Fin N → E3 => (x, (0 : Fin N → E3))) (continuous_id.prodMk continuous_const).continuousAt
  have h1 : Tendsto (fun t => ‖fun i => accel m (q t) i‖) (𝓝[<] T) (𝓝 ‖fun i => accel m L i‖) := (hcf.tendsto.comp hL).norm
  have h2 : ∀ᶠ t in 𝓝[<] T, ‖fun i => accel m (q t) i‖ < ‖fun i => accel m L i‖ + 1 := h1.eventually (gt_mem_nhds (by linarith))
  obtain ⟨s, hs, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hT).1 h2
  have hlip : LipschitzOnWith (Real.toNNReal (‖fun i => accel m L i‖ + 1)) v (Ioo s T) :=
    (convex_Ioo s T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := fun t i => accel m (q t) i) (fun t ht => ((h.2.2 t ⟨hs.1.trans ht.1.le, ht.2⟩).2.2).mono fun y hy => hs.1.trans hy.1.le)
      fun t ht => NNReal.coe_le_coe.1 (by rw [coe_nnnorm, Real.coe_toNNReal _ (by positivity)]; exact (hsub ht).le)
  have hcau : Cauchy (map v (𝓝[<] T)) := (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hlip.uniformContinuousOn (le_principal_iff.2 (Ioo_mem_nhdsLT hs.2))
  exact CompleteSpace.complete hcau

/-- **Where the limits are different places the motion goes on.** -/
theorem extends_past {T : ℝ} (hT : 0 < T) {z : (Fin N → E3) × (Fin N → E3)} {f : ℝ → (Fin N → E3) × (Fin N → E3)} (h0 : f 0 = z) (h : IsCurve m T f) {L : Fin N → E3}
    (hL : Tendsto (fun t => (f t).1) (𝓝[<] T) (𝓝 L)) (hLa : ∀ i j, i ≠ j → L i ≠ L j) : ∃ T' > T, ∃ g, g 0 = z ∧ IsCurve m T' g := by
  obtain ⟨V, hV⟩ := velocity_limit hT (solution_of_curve h0 h) hL hLa
  have hf : Tendsto f (𝓝[<] T) (𝓝 (L, V)) := hL.prodMk_nhds hV
  obtain ⟨α, hα0, ε, hε, hα⟩ := starts m (z := (L, V)) hLa T
  let g : ℝ → (Fin N → E3) × (Fin N → E3) := fun t => if t < T then f t else α t
  have hgT : g T = (L, V) := by simp [g, hα0]
  have gl : ∀ t < T, g t = f t := fun t ht => if_pos ht
  have gr : ∀ t, T ≤ t → g t = α t := fun t ht => if_neg (not_lt.2 ht)
  have e1 : g =ᶠ[𝓝[<] T] f := by filter_upwards [self_mem_nhdsWithin] with t ht using gl t ht
  refine ⟨T + ε, by linarith, g, by rw [gl 0 hT, h0], fun t ht => ?_⟩
  rcases lt_trichotomy t T with hlt | rfl | hgt
  · have e2 : g =ᶠ[𝓝 t] f := by filter_upwards [Iio_mem_nhds hlt] with s hs using gl s hs
    rw [gl t hlt]
    exact ⟨(h t ⟨ht.1, hlt⟩).1, (h t ⟨ht.1, hlt⟩).2.congr_of_eventuallyEq (e2.filter_mono nhdsWithin_le_nhds) (gl t hlt)⟩
  · rw [hgT]
    refine ⟨hLa, ?_⟩
    have hd : ∀ s ∈ Ioo 0 t, HasDerivAt g (field m (f s)) s := fun s hs => by
      have e2 : g =ᶠ[𝓝 s] f := by filter_upwards [Iio_mem_nhds hs.2] with r hr using gl r hr
      exact (((h s ⟨hs.1.le, hs.2⟩).2.hasDerivAt (Ici_mem_nhds hs.1)).congr_of_eventuallyEq e2)
    have hF : Tendsto (fun s => field m (f s)) (𝓝[<] t) (𝓝 (field m (L, V))) := (field_contDiffAt m (z := (L, V)) hLa).continuousAt.tendsto.comp hf
    have hleft : HasDerivWithinAt g (field m (L, V)) (Iic t) t := by
      refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 t) (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) ?_ (Ioo_mem_nhdsLT hT) ?_
      · have h1 : Tendsto g (𝓝[<] t) (𝓝 (g t)) := by rw [hgT]; exact hf.congr' e1.symm
        exact h1.mono_left (nhdsWithin_mono _ fun s hs => hs.2)
      · refine hF.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hT] with s hs using (hd s hs).deriv.symm
    have hright : HasDerivWithinAt g (field m (L, V)) (Ici t) t := by
      have h1 := (hα t ⟨by linarith, by linarith⟩).2.hasDerivWithinAt (s := Ici t)
      rw [hα0] at h1
      exact h1.congr (fun s hs => gr s hs) (gr t le_rfl)
    have := hleft.union hright
    rw [Iic_union_Ici] at this
    exact this.mono (subset_univ _)
  · have e2 : g =ᶠ[𝓝 t] α := by filter_upwards [Ioi_mem_nhds hgt] with s hs using gr s (le_of_lt hs)
    have h1 := hα t ⟨by linarith, ht.2⟩
    rw [gr t hgt.le]
    exact ⟨h1.1, (h1.2.congr_of_eventuallyEq e2).hasDerivWithinAt⟩

/-- **From every state without a collision** the motion lasts for ever, or the bodies fly off to infinity in a finite time, or two of them meet. -/
theorem every_start (hm : ∀ i, 0 < m i) {z : (Fin N → E3) × (Fin N → E3)} (hz : Apart z) :
    HasGlobalSolution m z ∨ ∃ T > 0, ∃ q v, FliesOff m T z.1 z.2 q v ∨ (IsNBodySolution m T z.1 z.2 q v ∧ ∃ L, Tendsto q (𝓝[<] T) (𝓝 L) ∧ ∃ i j, i ≠ j ∧ L i = L j) := by
  let S : Set ℝ := {T | 0 < T ∧ ∃ f, f 0 = z ∧ IsCurve m T f}
  obtain ⟨α, hα0, ε, hε, hα⟩ := starts m hz 0
  have hεS : ε ∈ S := ⟨hε, α, hα0, fun t ht => by
    have h1 := hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h1.1, h1.2.hasDerivWithinAt⟩⟩
  choose! g hg0 hg using fun T (hT : T ∈ S) => hT.2
  classical
  let F : ℝ → (Fin N → E3) × (Fin N → E3) := fun t => if h : ∃ T ∈ S, t < T then g h.choose t else z
  have hF : ∀ T ∈ S, ∀ t ∈ Ico 0 T, F t = g T t := fun T hT t ht => by
    have hex : ∃ T ∈ S, t < T := ⟨T, hT, ht.2⟩
    have h1 := hex.choose_spec
    simp only [F, dif_pos hex]
    refine unique (T := min hex.choose T) (curve_mono (min_le_left _ _) (hg _ h1.1)) (curve_mono (min_le_right _ _) (hg T hT)) ?_ t ⟨ht.1, lt_min h1.2 ht.2⟩
    rw [hg0 _ h1.1, hg0 T hT]
  have hF0 : F 0 = z := by rw [hF ε hεS 0 ⟨le_rfl, hε⟩, hg0 ε hεS]
  have hFc : ∀ T₁, (∀ t < T₁, ∃ T ∈ S, t < T) → IsCurve m T₁ F := fun T₁ h1 t ht => by
    obtain ⟨T, hT, htT⟩ := h1 t ht.2
    have h2 := hg T hT t ⟨ht.1, htT⟩
    have e : F =ᶠ[𝓝[Ici 0] t] g T := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htT)] with s hs hs' using hF T hT s ⟨hs, hs'⟩
    rw [hF T hT t ⟨ht.1, htT⟩]
    exact ⟨h2.1, h2.2.congr_of_eventuallyEq e (hF T hT t ⟨ht.1, htT⟩)⟩
  by_cases hb : BddAbove S
  · refine Or.inr ⟨sSup S, hε.trans_le (le_csSup hb hεS), fun t => (F t).1, fun t => (F t).2, ?_⟩
    have hpos : 0 < sSup S := hε.trans_le (le_csSup hb hεS)
    have hc := hFc (sSup S) fun t ht => exists_lt_of_lt_csSup ⟨ε, hεS⟩ ht
    have hs := solution_of_curve hF0 hc
    rcases every_end hm hpos hs with h1 | ⟨L, hL⟩
    · exact Or.inl h1
    · refine Or.inr ⟨hs, L, hL, ?_⟩
      by_contra hn
      push Not at hn
      obtain ⟨T', hT', g', h1, h2⟩ := extends_past hpos hF0 hc hL hn
      exact absurd (le_csSup hb (show T' ∈ S from ⟨hpos.trans hT', g', h1, h2⟩)) (not_le.2 hT')
  · refine Or.inl ⟨fun t => (F t).1, fun t => (F t).2, fun T => solution_of_curve hF0 (hFc T fun t _ => ?_)⟩
    rw [not_bddAbove_iff] at hb
    exact hb t

/-- Two bodies that meet end the motion. -/
theorem no_global_of_collision {T : ℝ} (hT : 0 < T) {z : (Fin N → E3) × (Fin N → E3)} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T z.1 z.2 q v) {L : Fin N → E3} (hL : Tendsto q (𝓝[<] T) (𝓝 L)) (hc : ∃ i j, i ≠ j ∧ L i = L j) :
    ¬ HasGlobalSolution m z := by
  rintro ⟨q', v', h'⟩
  obtain ⟨i, j, hij, he⟩ := hc
  have h1 : Tendsto q' (𝓝[<] T) (𝓝 (q' T)) := by
    have h2 := ((h' (T + 1)).2.2 T ⟨hT.le, by linarith⟩).2.1.continuousWithinAt
    refine (h2.mono_left ?_ : Tendsto q' (𝓝[<] T) (𝓝 (q' T)))
    rw [← nhdsWithin_Ico_eq_nhdsLT hT]; exact nhdsWithin_mono _ Ico_subset_Ici_self
  have e : q' =ᶠ[𝓝[<] T] q := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact congrArg Prod.fst (unique (curve_of_solution (h' T)) (curve_of_solution h) (Prod.ext ((h' T).1.trans h.1.symm) ((h' T).2.1.trans h.2.1.symm)) t ht)
  have e2 : q' T = L := tendsto_nhds_unique (h1.congr' e) hL
  exact ((h' (T + 1)).2.2 T ⟨hT.le, by linarith⟩).1 i j hij (by rw [e2]; exact he)

/-- **The states whose motion does not last**: a flight to infinity, or a collision. -/
theorem no_global_iff (hm : ∀ i, 0 < m i) {z : (Fin N → E3) × (Fin N → E3)} (hz : Apart z) :
    ¬ HasGlobalSolution m z ↔ ∃ T > 0, ∃ q v, FliesOff m T z.1 z.2 q v ∨ (IsNBodySolution m T z.1 z.2 q v ∧ ∃ L, Tendsto q (𝓝[<] T) (𝓝 L) ∧ ∃ i j, i ≠ j ∧ L i = L j) := by
  refine ⟨fun h => (every_start hm hz).resolve_left h, ?_⟩
  rintro ⟨T, hT, q, v, hf | ⟨hs, L, hL, hc⟩⟩
  · rintro ⟨q', v', h'⟩
    have he : ∀ t ∈ Ico 0 T, q' t = q t := fun t ht =>
      congrArg Prod.fst (unique (curve_of_solution (h' T)) (curve_of_solution hf.1) (Prod.ext ((h' T).1.trans hf.1.1.symm) ((h' T).2.1.trans hf.1.2.1.symm)) t ht)
    refine no_limit hf.2 ⟨q' T, ?_⟩
    have h2 := ((h' (T + 1)).2.2 T ⟨hT.le, by linarith⟩).2.1.continuousWithinAt
    have h1 : Tendsto q' (𝓝[<] T) (𝓝 (q' T)) := by
      refine (h2.mono_left ?_ : Tendsto q' (𝓝[<] T) (𝓝 (q' T)))
      rw [← nhdsWithin_Ico_eq_nhdsLT hT]; exact nhdsWithin_mono _ Ico_subset_Ici_self
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with t ht using he t ht
  · exact no_global_of_collision hT hs hL hc

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.extends_past
#print axioms RH.ShrinkingPair.every_start
#print axioms RH.ShrinkingPair.no_global_iff
