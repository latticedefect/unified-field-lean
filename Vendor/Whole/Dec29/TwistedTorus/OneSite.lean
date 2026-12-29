import Vendor.Whole.Dec29.TwistedTorus.Limit

/-!
# The four holonomies: constants that do not depend on the box

The twisted box with one site has four links, the holonomies round the four sides. Everything here is compactness on that one space, so the constants are numbers that know nothing of the sides of the large box.

* `holLow`: `act + gg ≥ c₀ |A − 1|²`.
* `holAve`: for `β ≥ β₁` and `act A < s₀` the average over the constant gauge transformations and the four flips is `n₀` up to the factor `ε`.
* `holFar`: with a second unit of flux the action is at least `κ₀`.

Why it is here: the tree gauge reduces the large box to these four links and to lengths of paths, so all that depends on `l` is counted and nothing that depends on `l` is a compactness constant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 MeasureTheory Filter Topology Metric Set RH.TransferOperator RH.OneBox RH.ToricCode
open scoped Quaternion

/-- The lattice of one site. -/
abbrev X₁ : Type := BX 1 1 1

/-- The flat field on it. -/
abbrev B₁ : Bg X₁ := bg 1 1 1

theorem gapped₁ : B₁.Gapped 4 := by have h := bg_gapped (t := 1) (a := 1) (l := 1); simpa using h

/-- The radius of the penalty. -/
def r₁ : ℝ := Classical.choose (B₁.exists_pen (by norm_num) gapped₁)
theorem r₁_pos : 0 < r₁ := (Classical.choose_spec (B₁.exists_pen (by norm_num) gapped₁)).1
theorem r₁_pen : ∀ u : Lk X₁, B₁.act u = 0 → B₁.gg r₁ u = 0 → u = 1 := (Classical.choose_spec (B₁.exists_pen (by norm_num) gapped₁)).2

/-- The function that fixes the constant gauge transformations. -/
def G₁ (A : Lk X₁) : ℝ := B₁.gg r₁ A

theorem G₁_nonneg (A : Lk X₁) : 0 ≤ G₁ A := B₁.gg_nonneg _ _
theorem continuous_G₁ : Continuous G₁ := B₁.continuous_gg _

theorem rtL_quL {X : Type} (u : Lk X) : Bg.rtL (Bg.quL u) = u := by funext x μ; exact rt_qu _

/-- **The action and the gauge function together see the distance from the flat field.** -/
theorem holLow : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : Lk X₁, c₀ * dist (Bg.quL A) 1 ^ 2 ≤ B₁.act A + G₁ A := by
  obtain ⟨c, hc, hL⟩ := B₁.L1_low (by norm_num) gapped₁
  obtain ⟨ρ, hρ, hF⟩ := fixed_zero B₁.strict_F1 B₁.F1_one (half_pos hc)
  have hK : IsCompact {A : Lk X₁ | ρ ≤ dist (Bg.quL A) 1} := (isClosed_le continuous_const (Bg.continuous_quL.dist continuous_const)).isCompact
  obtain ⟨κ, hκ, hκK⟩ := Bg.pos_below hK (B₁.continuous_act.add continuous_G₁) fun A hA => by
    have h1 := B₁.act_nonneg A
    have h2 := G₁_nonneg A
    refine lt_of_le_of_ne (add_nonneg h1 h2) fun h0 => ?_
    have h0' : 0 = B₁.act A + G₁ A := h0
    have hu1 := r₁_pen A (by linarith) (by show G₁ A = 0; linarith)
    have : ρ ≤ dist (Bg.quL A) 1 := hA
    rw [hu1, Bg.quL_one, dist_self] at this
    linarith
  have hd : ∀ A : Lk X₁, dist (Bg.quL A) 1 ≤ 2 := fun A => (dist_pi_le_iff (by norm_num)).2 fun x => (dist_pi_le_iff (by norm_num)).2 fun μ => by
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    show ‖qu (A x μ)‖ + ‖(1 : ℍ[ℝ])‖ ≤ 2
    rw [norm_qu, norm_one]; norm_num
  refine ⟨min (κ / 4) (1 / 2 * (c / 2) ^ 2), lt_min (by positivity) (by positivity), fun A => ?_⟩
  have hd0 : 0 ≤ dist (Bg.quL A) 1 := dist_nonneg
  by_cases hA : ρ ≤ dist (Bg.quL A) 1
  · have h1 : κ ≤ B₁.act A + G₁ A := hκK A hA
    have h2 : dist (Bg.quL A) 1 ^ 2 ≤ 4 := by nlinarith [hd A]
    calc _ ≤ κ / 4 * dist (Bg.quL A) 1 ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ κ := by nlinarith
      _ ≤ _ := h1
  · have hw := hF (Bg.quL A) (mem_ball.2 (not_le.1 hA))
    have hne : ∀ x μ, Bg.quL A x μ ≠ 0 := fun x μ => qu_ne_zero _
    have h1 := B₁.sq_F1 hne
    rw [rtL_quL] at h1
    have h2 : ∑ x, ∑ μ, 1 / 2 * (‖Bg.quL A x μ‖ - 1) ^ 2 = 0 := Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => by
      show 1 / 2 * (‖qu (A x μ)‖ - 1) ^ 2 = 0
      rw [norm_qu]; norm_num
    have h3 : 1 / 2 * ∑ x, ‖B₁.gf (Bg.quL A) x‖ ^ 2 ≤ G₁ A := le_add_of_nonneg_right (Bg.pen_nonneg _ _)
    have h4 : c / 2 * dist (Bg.quL A) 1 ≤ ‖B₁.F1 (Bg.quL A)‖ := by
      have a1 := hL (Bg.quL A - 1)
      have a2 := norm_sub_norm_le (B₁.L1 (Bg.quL A - 1)) (B₁.F1 (Bg.quL A))
      rw [norm_sub_rev] at a2
      rw [dist_eq_norm]; linarith
    obtain ⟨k, hk⟩ : ∃ k, ‖B₁.F1 (Bg.quL A)‖ ≤ ‖B₁.F1 (Bg.quL A) k‖ := by
      have hne' : Nonempty (Bg.Idx X₁) := ⟨Sum.inr (Sum.inl (0, 0, 0, 0))⟩
      obtain ⟨k, hk⟩ := Finite.exists_max fun k => ‖B₁.F1 (Bg.quL A) k‖
      exact ⟨k, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hk⟩
    have h5 : (c / 2 * dist (Bg.quL A) 1) ^ 2 ≤ ∑ k, ‖B₁.F1 (Bg.quL A) k‖ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (h4.trans hk) 2).trans (Finset.single_le_sum (f := fun k => ‖B₁.F1 (Bg.quL A) k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    calc _ ≤ 1 / 2 * (c / 2) ^ 2 * dist (Bg.quL A) 1 ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = 1 / 2 * (c / 2 * dist (Bg.quL A) 1) ^ 2 := by ring
      _ ≤ 1 / 2 * ∑ k, ‖B₁.F1 (Bg.quL A) k‖ ^ 2 := by linarith
      _ ≤ _ := by linarith

/-! ## The average over the constant gauge transformations -/

/-- The average of the gauge function over the constant gauge transformations and the four flips. -/
def M₁ (β : ℝ) (A : Lk X₁) : ℝ := ∑ e : Bool × Bool, gfix (siteHaar X₁) B₁.gact G₁ β (Bg.flip (cW e) A)

/-- Its scale. -/
def om (β : ℝ) : ℝ := (√β) ^ 4 * gam β

theorem om_pos {β : ℝ} (hβ : 0 < β) : 0 < om β := mul_pos (pow_pos (sqrt_pos.2 hβ) _) (gam_pos hβ)

/-- Its limit. -/
def n₀ : ℝ := 2 * ∫ ξ, exp (-B₁.q0 ξ)

theorem n₀_pos : 0 < n₀ := mul_pos two_pos ((qform_of_inj B₁.L0 (B₁.L0_bij (by norm_num) gapped₁).1).integral_pos volume)

theorem M₁_nonneg (β : ℝ) (A : Lk X₁) : 0 ≤ M₁ β A := Finset.sum_nonneg fun _ _ => gfix_nonneg _ _

theorem M₁_le {β : ℝ} (hβ : 0 ≤ β) (A : Lk X₁) : M₁ β A ≤ 4 := by
  refine (Finset.sum_le_sum fun e _ => gfix_le_one continuous_G₁ G₁_nonneg B₁.continuous_gact hβ _).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Bool × Bool) = 4 from rfl]; norm_num

/-- Near each zero of the action. -/
theorem M₁_limit {A : Lk X₁} (hA : B₁.act A = 0) : Tendsto (fun z : ℝ × Lk X₁ => om z.1 * M₁ z.1 z.2) (atTop ×ˢ 𝓝 A) (𝓝 n₀) := by
  classical
  obtain ⟨j, g, rfl⟩ := (bg_zeros (t := 1) (a := 1) (l := 1)).orbit A hA
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Bool × Bool)) fun i _ => B₁.flip_limit (by norm_num) gapped₁ (bg_rigid (t := 1) (a := 1) (l := 1)) bg_zeros r₁_pos r₁_pen i j g
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  refine hsum.congr fun z => ?_
  unfold M₁ om Bg.sav G₁
  rw [Finset.mul_sum]
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one, pow_one]

/-- **Near the flat holonomies the average is a constant**, up to a factor. -/
theorem holAve {ε : ℝ} (hε : 0 < ε) : ∃ s₀ β₁ : ℝ, 0 < s₀ ∧ 0 < β₁ ∧ ∀ β, β₁ ≤ β → ∀ A : Lk X₁, B₁.act A < s₀ → |om β * M₁ β A - n₀| ≤ ε * n₀ := by
  set K : Set (Lk X₁) := {A | B₁.act A = 0} with hKd
  have hK : IsCompact K := (isClosed_eq B₁.continuous_act continuous_const).isCompact
  have hε' : 0 < ε * n₀ := mul_pos hε n₀_pos
  have h1 : {z : ℝ × Lk X₁ | |om z.1 * M₁ z.1 z.2 - n₀| < ε * n₀} ∈ atTop ×ˢ 𝓝ˢ K := by
    refine hK.mem_prod_nhdsSet_of_forall fun u hu => ?_
    have := (M₁_limit hu).eventually (Metric.ball_mem_nhds n₀ hε')
    exact this.mono fun z hz => by simpa [Real.dist_eq] using hz
  obtain ⟨S, hS, W, hW, hSW⟩ := mem_prod_iff.1 h1
  obtain ⟨V, hVo, hKV, hVW⟩ := mem_nhdsSet_iff_exists.1 hW
  obtain ⟨s₀, hs₀, hV⟩ := Bg.pos_below hVo.isClosed_compl.isCompact B₁.continuous_act fun A hA => lt_of_le_of_ne (B₁.act_nonneg A) fun h => hA (hKV h.symm)
  obtain ⟨β₁, hβ₁⟩ := mem_atTop_sets.1 hS
  refine ⟨s₀, max β₁ 1, hs₀, lt_max_of_lt_right one_pos, fun β hβ A hA => ?_⟩
  have h2 : A ∈ V := by_contra fun h => absurd (hV A h) (not_le.2 hA)
  have h3 : ((β, A) : ℝ × Lk X₁) ∈ {z : ℝ × Lk X₁ | |om z.1 * M₁ z.1 z.2 - n₀| < ε * n₀} := hSW (mk_mem_prod (hβ₁ β ((le_max_left _ _).trans hβ)) (hVW h2))
  exact le_of_lt h3

/-- The action with a second unit of flux. -/
def act' {t a l : ℕ} (u : Lk (BX t a l)) : ℝ := ∑ x, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq 2 (s01 x μ ν * (bg t a l).face u x μ ν)

theorem act'_nonneg {t a l : ℕ} (u : Lk (BX t a l)) : 0 ≤ act' u := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg 2 _

/-- **With a second unit of flux the four holonomies pay a fixed action.** -/
theorem holFar : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ A : Lk X₁, κ₀ ≤ act' A := by
  have hc : Continuous (act' : Lk X₁ → ℝ) := by
    unfold act' Bg.face Bg.T
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
    exact (continuous_plaq 2).comp (by fun_prop)
  obtain ⟨κ, hκ, h⟩ := Bg.pos_below (isCompact_univ (X := Lk X₁)) hc fun A _ => by
    refine lt_of_le_of_ne (act'_nonneg A) fun h => no_flat A fun x μ ν hμν => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => plaq_nonneg 2 _).1 h.symm x (Finset.mem_univ x)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => plaq_nonneg 2 _).1 h1 μ (Finset.mem_univ μ)
    exact plaq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun ν _ => plaq_nonneg 2 _).1 h2 ν (by simp [hμν]))
  exact ⟨κ, hκ, fun A => h A (mem_univ A)⟩

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.holLow
#print axioms RH.TwistedTorus.holAve
#print axioms RH.TwistedTorus.holFar
