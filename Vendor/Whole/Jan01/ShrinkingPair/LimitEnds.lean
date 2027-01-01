import Vendor.Whole.Jan01.ShrinkingPair.LightLimit

/-!
# With a speed limit a motion lasts for ever or ends in a collision

Tom, 2027-01-01: "its can't be faster then light?", "don't serach narrowly for a solution". Under Newton's law a motion has three ends: it lasts for ever, two bodies meet, or the bodies fly off to infinity (`RH.ShrinkingPair.every_start`). `LightLimit.lean` took the third away and did not say what is left. Here it is.

* **`longest`**: for any law of motion that is smooth on an open set of states, from every state of the set: the motion lasts for ever, or at the end of a finite time it has no limit in the set. Nothing about bodies is used.
* **`limit_every_start`**: any number of bodies of any masses, Newton's force, any speed limit: from every state without a collision the motion lasts for ever, or two of the bodies meet after a finite time. **`limit_ends_iff`**: and it is one or the other, never both.
* **`limit_lasts`**: so a motion with a speed limit in which the bodies keep a distance from each other lasts for ever.

**What it teaches.** The flight is the one way for a motion to end that is not a place where two bodies meet, and a speed limit takes it away: then everything that can go wrong is a collision, at a place.

**Triviality check.** `longest` is the textbook theorem on the longest solution; Mathlib has the start and the uniqueness, and no longest solution was found in it. The bodies come in only by this: a speed limit gives the places a limit (`has_limit`), and where the limits are different places the forces are bounded, so that the momenta have one too.

**Not here.** What comes after a collision. The force is Newton's, at once at any distance; in Einstein's own theory see `SideBySide.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.LimitEnds

open Set Filter Topology RH.ColeyProblems RH.SixBodies RH.ShrinkingPair.LightLimit

/-! ## 1. The longest motion, for any law -/

section law
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {U : Set E}

/-- A motion by the law `F` in the set of states `U`, for the time `T`. -/
def Runs (F : E → E) (U : Set E) (T : ℝ) (f : ℝ → E) : Prop := ∀ t ∈ Ico 0 T, f t ∈ U ∧ HasDerivWithinAt f (F (f t)) (Ici 0) t

theorem Runs.mono {T T' : ℝ} (hT : T' ≤ T) {f : ℝ → E} (h : Runs F U T f) : Runs F U T' f := fun t ht => h t ⟨ht.1, ht.2.trans_le hT⟩

/-- Two motions from one state agree while both last. -/
theorem runs_unique (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) {T : ℝ} {f g : ℝ → E} (hf : Runs F U T f) (hg : Runs F U T g) (h0 : f 0 = g 0) : ∀ t ∈ Ico 0 T, f t = g t := by
  intro b hb
  have hcf : ContinuousOn f (Icc 0 b) := fun t ht => ((hf t ⟨ht.1, ht.2.trans_lt hb.2⟩).2.continuousWithinAt).mono Icc_subset_Ici_self
  have hcg : ContinuousOn g (Icc 0 b) := fun t ht => ((hg t ⟨ht.1, ht.2.trans_lt hb.2⟩).2.continuousWithinAt).mono Icc_subset_Ici_self
  have hcl : IsClosed ({t | f t = g t} ∩ Icc 0 b) := by
    have := (hcf.prodMk hcg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    rwa [inter_comm] at this
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin h0 (fun t ht => ?_) (right_mem_Icc.2 hb.1)
  obtain ⟨he, ht0, htb⟩ := ht
  have htT : t ∈ Ico 0 T := ⟨ht0, htb.trans hb.2⟩
  obtain ⟨K, s, hs, hK⟩ := (hF _ (hf t htT).1).exists_lipschitzOnWith
  have h1 : ∀ᶠ r in 𝓝[≥] t, f r ∈ s := ((hf t htT).2.continuousWithinAt.mono (Ici_subset_Ici.2 ht0)).eventually hs
  have h2 : ∀ᶠ r in 𝓝[≥] t, g r ∈ s := ((hg t htT).2.continuousWithinAt.mono (Ici_subset_Ici.2 ht0)).eventually (by rw [← show f t = g t from he]; exact hs)
  obtain ⟨c, hc, hcs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' htb).1 (h1.and h2)
  set e := min ((t + c) / 2) b
  have hte : t < e := lt_min (by linarith [show t < c from hc]) htb
  have hec : e < c := (min_le_left _ _).trans_lt (by linarith [show t < c from hc])
  have hsub : Icc t e ⊆ Icc 0 b := Icc_subset_Icc ht0 (min_le_right _ _)
  have hin : ∀ r ∈ Ico t e, r ∈ Ico 0 T := fun r hr => ⟨ht0.trans hr.1, (hr.2.le.trans (min_le_right _ _)).trans_lt hb.2⟩
  have heq : EqOn f g (Icc t e) := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => s) (K := K) (fun _ _ => hK)
    (hcf.mono hsub) (fun r hr => (hf r (hin r hr)).2.mono (Ici_subset_Ici.2 (ht0.trans hr.1))) (fun r hr => (hcs ⟨hr.1, hr.2.trans hec⟩).1)
    (hcg.mono hsub) (fun r hr => (hg r (hin r hr)).2.mono (Ici_subset_Ici.2 (ht0.trans hr.1))) (fun r hr => (hcs ⟨hr.1, hr.2.trans hec⟩).2) he
  exact mem_of_superset (Icc_mem_nhdsGT hte) heq

variable [CompleteSpace E]

/-- The law starts a motion from every state of the set, at every time. -/
theorem runs_start (hU : IsOpen U) (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) {z : E} (hz : z ∈ U) (T : ℝ) : ∃ α : ℝ → E, α T = z ∧ ∃ ε > 0, ∀ t ∈ Ioo (T - ε) (T + ε), α t ∈ U ∧ HasDerivAt α (F (α t)) t := by
  obtain ⟨α, h0, ε, hε, h⟩ := (hF z hz).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ T
  have hc : ContinuousAt α T := (h T ⟨by linarith, by linarith⟩).continuousAt
  have h1 : ∀ᶠ t in 𝓝 T, α t ∈ U := hc.eventually (hU.mem_nhds (by rw [h0]; exact hz))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨α, h0, min ε δ, lt_min hε hδ, fun t ht => ⟨h2 t ?_, h t ⟨?_, ?_⟩⟩⟩
  · rw [Real.ball_eq_Ioo]; exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩
  · linarith [ht.1, min_le_left ε δ]
  · linarith [ht.2, min_le_left ε δ]

/-- **A motion with a limit in the set goes on past it.** -/
theorem runs_past (hU : IsOpen U) (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) {T : ℝ} (hT : 0 < T) {z w : E} {f : ℝ → E} (h0 : f 0 = z) (h : Runs F U T f) (hw : w ∈ U) (hl : Tendsto f (𝓝[<] T) (𝓝 w)) :
    ∃ T' > T, ∃ g, g 0 = z ∧ Runs F U T' g := by
  obtain ⟨α, hα0, ε, hε, hα⟩ := runs_start hU hF hw T
  let g : ℝ → E := fun t => if t < T then f t else α t
  have hgT : g T = w := by simp [g, hα0]
  have gl : ∀ t < T, g t = f t := fun t ht => if_pos ht
  have gr : ∀ t, T ≤ t → g t = α t := fun t ht => if_neg (not_lt.2 ht)
  have e1 : g =ᶠ[𝓝[<] T] f := by filter_upwards [self_mem_nhdsWithin] with t ht using gl t ht
  refine ⟨T + ε, by linarith, g, by rw [gl 0 hT, h0], fun t ht => ?_⟩
  rcases lt_trichotomy t T with hlt | rfl | hgt
  · have e2 : g =ᶠ[𝓝 t] f := by filter_upwards [Iio_mem_nhds hlt] with s hs using gl s hs
    rw [gl t hlt]
    exact ⟨(h t ⟨ht.1, hlt⟩).1, (h t ⟨ht.1, hlt⟩).2.congr_of_eventuallyEq (e2.filter_mono nhdsWithin_le_nhds) (gl t hlt)⟩
  · rw [hgT]
    refine ⟨hw, ?_⟩
    have hd : ∀ s ∈ Ioo 0 t, HasDerivAt g (F (f s)) s := fun s hs => by
      have e2 : g =ᶠ[𝓝 s] f := by filter_upwards [Iio_mem_nhds hs.2] with r hr using gl r hr
      exact (((h s ⟨hs.1.le, hs.2⟩).2.hasDerivAt (Ici_mem_nhds hs.1)).congr_of_eventuallyEq e2)
    have hFl : Tendsto (fun s => F (f s)) (𝓝[<] t) (𝓝 (F w)) := (hF w hw).continuousAt.tendsto.comp hl
    have hleft : HasDerivWithinAt g (F w) (Iic t) t := by
      refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 t) (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) ?_ (Ioo_mem_nhdsLT hT) ?_
      · have h1 : Tendsto g (𝓝[<] t) (𝓝 (g t)) := by rw [hgT]; exact hl.congr' e1.symm
        exact h1.mono_left (nhdsWithin_mono _ fun s hs => hs.2)
      · refine hFl.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hT] with s hs using (hd s hs).deriv.symm
    have hright : HasDerivWithinAt g (F w) (Ici t) t := by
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

/-- **The longest motion**: from every state of the set it lasts for ever, or after a finite time it has no limit in the set. -/
theorem longest (hU : IsOpen U) (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z) {z : E} (hz : z ∈ U) :
    (∃ f, f 0 = z ∧ ∀ T, Runs F U T f) ∨ ∃ T > 0, ∃ f, f 0 = z ∧ Runs F U T f ∧ ¬ ∃ w ∈ U, Tendsto f (𝓝[<] T) (𝓝 w) := by
  let S : Set ℝ := {T | 0 < T ∧ ∃ f, f 0 = z ∧ Runs F U T f}
  obtain ⟨α, hα0, ε, hε, hα⟩ := runs_start hU hF hz 0
  have hεS : ε ∈ S := ⟨hε, α, hα0, fun t ht => by
    have h1 := hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h1.1, h1.2.hasDerivWithinAt⟩⟩
  choose! g hg0 hg using fun T (hT : T ∈ S) => hT.2
  classical
  let G : ℝ → E := fun t => if h : ∃ T ∈ S, t < T then g h.choose t else z
  have hG : ∀ T ∈ S, ∀ t ∈ Ico 0 T, G t = g T t := fun T hT t ht => by
    have hex : ∃ T ∈ S, t < T := ⟨T, hT, ht.2⟩
    have h1 := hex.choose_spec
    simp only [G, dif_pos hex]
    refine runs_unique hF (T := min hex.choose T) ((hg _ h1.1).mono (min_le_left _ _)) ((hg T hT).mono (min_le_right _ _)) ?_ t ⟨ht.1, lt_min h1.2 ht.2⟩
    rw [hg0 _ h1.1, hg0 T hT]
  have hG0 : G 0 = z := by rw [hG ε hεS 0 ⟨le_rfl, hε⟩, hg0 ε hεS]
  have hGc : ∀ T₁, (∀ t < T₁, ∃ T ∈ S, t < T) → Runs F U T₁ G := fun T₁ h1 t ht => by
    obtain ⟨T, hT, htT⟩ := h1 t ht.2
    have h2 := hg T hT t ⟨ht.1, htT⟩
    have e : G =ᶠ[𝓝[Ici 0] t] g T := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htT)] with s hs hs' using hG T hT s ⟨hs, hs'⟩
    rw [hG T hT t ⟨ht.1, htT⟩]
    exact ⟨h2.1, h2.2.congr_of_eventuallyEq e (hG T hT t ⟨ht.1, htT⟩)⟩
  by_cases hb : BddAbove S
  · have hpos : 0 < sSup S := hε.trans_le (le_csSup hb hεS)
    have hc := hGc (sSup S) fun t ht => exists_lt_of_lt_csSup ⟨ε, hεS⟩ ht
    refine Or.inr ⟨sSup S, hpos, G, hG0, hc, ?_⟩
    rintro ⟨w, hw, hl⟩
    obtain ⟨T', hT', g', h1, h2⟩ := runs_past hU hF hpos hG0 hc hw hl
    exact absurd (le_csSup hb (show T' ∈ S from ⟨hpos.trans hT', g', h1, h2⟩)) (not_le.2 hT')
  · refine Or.inl ⟨G, hG0, fun T => hGc T fun t _ => ?_⟩
    rw [not_bddAbove_iff] at hb
    exact hb t

end law

/-! ## 2. Bodies with a speed limit -/

variable {N : ℕ} {m : Fin N → ℝ} {k : ℝ}

theorem runs_of_bodies {T : ℝ} {x₀ p₀ : Fin N → E3} {q p : ℝ → Fin N → E3} (h : IsBodies k m T x₀ p₀ q p) : Runs (limitField k m) {z | Apart z} T fun t => (q t, p t) := fun t ht =>
  ⟨h.2 t ht, (h.1.2.2 t ht).1.prodMk (h.1.2.2 t ht).2⟩

theorem bodies_of_runs {T : ℝ} {z : (Fin N → E3) × (Fin N → E3)} {f : ℝ → (Fin N → E3) × (Fin N → E3)} (h0 : f 0 = z) (h : Runs (limitField k m) {z | Apart z} T f) :
    IsBodies k m T z.1 z.2 (fun t => (f t).1) fun t => (f t).2 :=
  ⟨⟨congrArg Prod.fst h0, congrArg Prod.snd h0, fun t ht => ⟨(h t ht).2.fst, (h t ht).2.snd⟩⟩, fun t ht => (h t ht).1⟩

/-- Where the limits are different places the momenta have limits too. -/
theorem momentum_limit {T : ℝ} (hT : 0 < T) {x₀ p₀ : Fin N → E3} {q p : ℝ → Fin N → E3} (h : IsBodies k m T x₀ p₀ q p) {L : Fin N → E3} (hL : Tendsto q (𝓝[<] T) (𝓝 L)) (hLa : ∀ i j, i ≠ j → L i ≠ L j) :
    ∃ P, Tendsto p (𝓝[<] T) (𝓝 P) := by
  have hcf : ContinuousAt (fun x : Fin N → E3 => fun i => m i • accel m x i) L := by
    have h1 := (field_contDiffAt m (z := (L, 0)) hLa).continuousAt.snd
    have h2 : ContinuousAt (fun x : Fin N → E3 => fun i => accel m x i) L := h1.comp (f := fun x : Fin N → E3 => (x, (0 : Fin N → E3))) (continuous_id.prodMk continuous_const).continuousAt
    exact continuousAt_pi.2 fun i => (continuousAt_pi.1 h2 i).const_smul (m i)
  have h1 : Tendsto (fun t => ‖fun i => m i • accel m (q t) i‖) (𝓝[<] T) (𝓝 ‖fun i => m i • accel m L i‖) := (hcf.tendsto.comp hL).norm
  have h2 : ∀ᶠ t in 𝓝[<] T, ‖fun i => m i • accel m (q t) i‖ < ‖fun i => m i • accel m L i‖ + 1 := h1.eventually (gt_mem_nhds (by linarith))
  obtain ⟨s, hs, hsub⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hT).1 h2
  have hlip : LipschitzOnWith (Real.toNNReal (‖fun i => m i • accel m L i‖ + 1)) p (Ioo s T) :=
    (convex_Ioo s T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := fun t i => m i • accel m (q t) i) (fun t ht => ((h.1.2.2 t ⟨hs.1.trans ht.1.le, ht.2⟩).2).mono fun y hy => hs.1.trans hy.1.le)
      fun t ht => NNReal.coe_le_coe.1 (by rw [coe_nnnorm, Real.coe_toNNReal _ (by positivity)]; exact (hsub ht).le)
  have hcau : Cauchy (map p (𝓝[<] T)) := (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hlip.uniformContinuousOn (le_principal_iff.2 (Ioo_mem_nhdsLT hs.2))
  exact CompleteSpace.complete hcau

/-- The motion with the speed limit from `z` lasts for ever. -/
def Lasts (k : ℝ) (m : Fin N → ℝ) (z : (Fin N → E3) × (Fin N → E3)) : Prop := ∃ q p, ∀ T, IsBodies k m T z.1 z.2 q p

/-- The motion with the speed limit from `z` ends where two bodies meet. -/
def Meets (k : ℝ) (m : Fin N → ℝ) (z : (Fin N → E3) × (Fin N → E3)) : Prop :=
  ∃ T > 0, ∃ q p, IsBodies k m T z.1 z.2 q p ∧ ∃ L, Tendsto q (𝓝[<] T) (𝓝 L) ∧ ∃ i j, i ≠ j ∧ L i = L j

/-- **With a speed limit, from every state without a collision, the motion lasts for ever or two bodies meet after a finite time.** -/
theorem limit_every_start (hk : 0 < k) (hm : ∀ i, 0 < m i) {z : (Fin N → E3) × (Fin N → E3)} (hz : Apart z) : Lasts k m z ∨ Meets k m z := by
  rcases longest isOpen_apart (fun w hw => limitField_contDiffAt hk.le hm hw) (show z ∈ {z | Apart z} from hz) with ⟨f, h0, h⟩ | ⟨T, hT, f, h0, h, hn⟩
  · exact Or.inl ⟨_, _, fun T => bodies_of_runs h0 (h T)⟩
  · have hb := bodies_of_runs h0 h
    obtain ⟨L, hL⟩ := has_limit hT (hb.1.slower hk)
    refine Or.inr ⟨T, hT, _, _, hb, L, hL, ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨P, hP⟩ := momentum_limit hT hb hL hc
    exact hn ⟨(L, P), hc, hL.prodMk_nhds hP⟩

/-- **It is one or the other**: the motion does not last exactly when two bodies meet. -/
theorem limit_ends_iff (hk : 0 < k) (hm : ∀ i, 0 < m i) {z : (Fin N → E3) × (Fin N → E3)} (hz : Apart z) : ¬ Lasts k m z ↔ Meets k m z := by
  refine ⟨(limit_every_start hk hm hz).resolve_left, ?_⟩
  rintro ⟨T, hT, q, p, h, L, hL, i, j, hij, he⟩ ⟨q', p', h'⟩
  have h1 : Tendsto q' (𝓝[<] T) (𝓝 (q' T)) := by
    have h2 := ((h' (T + 1)).1.2.2 T ⟨hT.le, by linarith⟩).1.continuousWithinAt
    refine (h2.mono_left ?_ : Tendsto q' (𝓝[<] T) (𝓝 (q' T)))
    rw [← nhdsWithin_Ico_eq_nhdsLT hT]; exact nhdsWithin_mono _ Ico_subset_Ici_self
  have e : q' =ᶠ[𝓝[<] T] q := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact congrArg Prod.fst (runs_unique (fun w hw => limitField_contDiffAt hk.le hm hw) (runs_of_bodies (h' T)) (runs_of_bodies h) (Prod.ext ((h' T).1.1.trans h.1.1.symm) ((h' T).1.2.1.trans h.1.2.1.symm)) t ht)
  have e2 : q' T = L := tendsto_nhds_unique (h1.congr' e) hL
  exact (h' (T + 1)).2 T ⟨hT.le, by linarith⟩ i j hij (by rw [e2]; exact he)

/-- **Bodies with a speed limit that keep a distance from each other, while they move, move for ever.** -/
theorem limit_lasts (hk : 0 < k) (hm : ∀ i, 0 < m i) {z : (Fin N → E3) × (Fin N → E3)} (hz : Apart z) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ T q p, IsBodies k m T z.1 z.2 q p → ∀ t ∈ Ico 0 T, ∀ i j, i ≠ j → δ ≤ ‖q t i - q t j‖) : Lasts k m z := by
  refine (limit_every_start hk hm hz).resolve_right ?_
  rintro ⟨T, hT, q, p, hb, L, hL, i, j, hij, he⟩
  have h1 : Tendsto (fun t => ‖q t i - q t j‖) (𝓝[<] T) (𝓝 ‖L i - L j‖) := (((continuous_apply i).tendsto L |>.comp hL).sub ((continuous_apply j).tendsto L |>.comp hL)).norm
  have h2 : δ ≤ ‖L i - L j‖ := ge_of_tendsto h1 (by filter_upwards [Ico_mem_nhdsLT hT] with t ht using h T q p hb t ht i j hij)
  rw [he, sub_self, norm_zero] at h2
  linarith

end RH.ShrinkingPair.LimitEnds

end

#print axioms RH.ShrinkingPair.LimitEnds.longest
#print axioms RH.ShrinkingPair.LimitEnds.limit_every_start
#print axioms RH.ShrinkingPair.LimitEnds.limit_ends_iff
#print axioms RH.ShrinkingPair.LimitEnds.limit_lasts
