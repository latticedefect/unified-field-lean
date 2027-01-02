import Vendor.Whole.Jan01.MatterFlow.EveryShape

/-!
# Two flows from the same shape, compared by a clock of their own

Tools for `OneField.lean`, which proves that for three given sides exactly one strength of the field ends on the line.

* **`reclock`**: a flow may be read off a quantity that only grows along it, instead of the time.
* **`race`**: two flows start at the same shape and one is ahead in strength. If being ahead in shape keeps it ahead in strength, and it is pushed ahead in shape whenever the shapes agree, it is ahead for ever.
* **`half_step`**, **`zero_step`**, **`two_step`**: the three inequalities that keep it ahead. `a = Y/X`, `b = W/X`, `r = qφ²/X`, `k = a + b`, `g = ab`. Each difference is a product of factors with known signs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open Filter Topology Set
open Real (exp log)

/-! ## 1. Signs that are kept -/

/-- If `m' = m q + c` with `c > 0`, then `m` is positive from any time on at which it is not negative. -/
theorem rises {m q c : ℝ → ℝ} (hm : ∀ t ≥ 0, HasDerivAt m (m t * q t + c t) t) (hq : ContinuousOn q (Ici 0)) (hc : ∀ t ≥ 0, 0 < c t) {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (h0 : 0 ≤ m u) : 0 < m t := by
  obtain ⟨E, -, e1, e2, -⟩ := linear_exp hq
  have hd : ∀ t ≥ 0, HasDerivAt (fun t => m t * (E t)⁻¹) (c t * (E t)⁻¹) t := fun t ht => by
    have := (e1 t).ne'
    exact ((hm t ht).fun_mul ((e2 t ht).fun_inv this)).congr_deriv (by field_simp; ring)
  have hs : StrictMonoOn (fun t => m t * (E t)⁻¹) (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => by
    rw [(hd s (interior_subset hs)).deriv]; exact mul_pos (hc s (interior_subset hs)) (inv_pos.2 (e1 s))
  have h1 := hs (mem_Ici.2 hu) (mem_Ici.2 (hu.trans hut.le)) hut
  have h2 : 0 ≤ m u * (E u)⁻¹ := mul_nonneg h0 (inv_pos.2 (e1 u)).le
  have h3 : 0 < m t * (E t)⁻¹ := h2.trans_lt h1
  exact (pos_iff_pos_of_mul_pos h3).2 (inv_pos.2 (e1 t))

/-- A function that starts positive and rises whenever it is zero stays positive. -/
theorem stays_pos {f f' : ℝ → ℝ} (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t) (h0 : 0 < f 0) (h : ∀ t ≥ 0, f t = 0 → 0 < f' t) : ∀ t ≥ 0, 0 < f t := by
  have h1 : ∀ t ≥ 0, 0 ≤ f t := fun t ht => by
    have h2 : -f t ≤ 0 := stays_below (f := fun t => -f t) (f' := fun t => -f' t) (T := 0) (a := 0) (fun t ht => (hf t ht).fun_neg) (by show -f 0 ≤ 0; linarith) (fun t ht e => by
      have e' : f t = 0 := neg_eq_zero.1 e
      have := h t ht e'
      show -f' t < 0; linarith) t ht
    linarith
  intro t ht
  refine lt_of_le_of_ne (h1 t ht) fun e => ?_
  have ht0 : 0 < t := lt_of_le_of_ne ht fun e0 => by rw [← e0] at e; linarith
  have hm : IsLocalMin f t := by
    filter_upwards [lt_mem_nhds ht0] with s hs
    rw [← e]; exact h1 s hs.le
  have h3 := hm.hasDerivAt_eq_zero (hf t ht)
  have h4 := h t ht e.symm
  linarith

/-- A function that starts positive and does not fall while it is positive ends at least where it starts. -/
theorem holds_up {v v' : ℝ → ℝ} {m y : ℝ} (hmy : m ≤ y) (cv : ContinuousOn v (Icc m y)) (dv : ∀ x ∈ Ioo m y, HasDerivAt v (v' x) x) (h0 : 0 < v m) (h : ∀ x ∈ Ioo m y, 0 < v x → 0 ≤ v' x) : v m ≤ v y := by
  have mono : ∀ z ∈ Icc m y, (∀ x ∈ Ioo m z, 0 < v x) → v m ≤ v z := fun z hz hp => by
    have hi : ∀ x ∈ interior (Icc m z), x ∈ Ioo m z := fun x hx => by rwa [interior_Icc] at hx
    have hm : MonotoneOn v (Icc m z) := monotoneOn_of_deriv_nonneg (convex_Icc m z) (cv.mono (Icc_subset_Icc_right hz.2)) (fun x hx => (dv x ⟨(hi x hx).1, (hi x hx).2.trans_le hz.2⟩).differentiableAt.differentiableWithinAt) fun x hx => by
      have hx' : x ∈ Ioo m y := ⟨(hi x hx).1, (hi x hx).2.trans_le hz.2⟩
      rw [(dv x hx').deriv]; exact h x hx' (hp x (hi x hx))
    exact hm (left_mem_Icc.2 hz.1) (right_mem_Icc.2 hz.1) hz.1
  have hpos : ∀ x ∈ Icc m y, 0 < v x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hx0⟩ := hcon
    have hcl : IsClosed (Icc m y ∩ v ⁻¹' Iic 0) := cv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hbd : BddBelow (Icc m y ∩ v ⁻¹' Iic 0) := ⟨m, fun z hz => hz.1.1⟩
    have hz := hcl.csInf_mem ⟨x, hx, hx0⟩ hbd
    have h1 := mono _ hz.1 fun u hu => by
      by_contra hu0
      have := csInf_le hbd (show u ∈ Icc m y ∩ v ⁻¹' Iic 0 from ⟨⟨hu.1.le, hu.2.le.trans hz.1.2⟩, not_lt.1 hu0⟩)
      linarith [hu.2]
    have h2 : v (sInf (Icc m y ∩ v ⁻¹' Iic 0)) ≤ 0 := hz.2
    linarith
  exact mono y (right_mem_Icc.2 hmy) fun x hx => hpos x ⟨hx.1.le, hx.2.le⟩

/-! ## 2. A clock of the flow's own -/

/-- **Reading a flow off a growing quantity `θ`** with limit `Θ`: the time as a function of `θ`. -/
theorem reclock {θ θ' : ℝ → ℝ} {Θ : ℝ} (hd : ∀ t ≥ 0, HasDerivAt θ (θ' t) t) (hp : ∀ t > 0, 0 < θ' t) (hl : Tendsto θ atTop (𝓝 Θ)) :
    θ 0 < Θ ∧ ∃ τ : ℝ → ℝ, τ (θ 0) = 0 ∧ (∀ x ∈ Ico (θ 0) Θ, 0 ≤ τ x ∧ θ (τ x) = x) ∧ (∀ x < Θ, ContinuousAt τ x) ∧ (∀ x y, x < y → y < Θ → τ x < τ y) ∧
      (∀ x ∈ Ioo (θ 0) Θ, 0 < τ x ∧ HasDerivAt τ (θ' (τ x))⁻¹ x) ∧ Tendsto τ (𝓝[<] Θ) atTop := by
  have cθ : ContinuousOn θ (Ici 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have sθ : StrictMonoOn θ (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0) cθ fun t ht => by
    rw [interior_Ici] at ht
    rw [(hd t (le_of_lt ht)).deriv]; exact hp t ht
  set g : ℝ → ℝ := fun t => θ (max t 0) + min t 0 with hg
  have gp : ∀ t ≥ 0, g t = θ t := fun t ht => by simp only [hg, max_eq_left ht, min_eq_right ht, add_zero]
  have gn : ∀ t ≤ 0, g t = θ 0 + t := fun t ht => by simp only [hg, max_eq_right ht, min_eq_left ht]
  have cg : Continuous g := (cθ.comp_continuous (continuous_id.max continuous_const) fun t => mem_Ici.2 (le_max_right _ _)).add (continuous_id.min continuous_const)
  have sg : StrictMono g := fun s t hst => by
    rcases le_total 0 s with h1 | h1
    · rw [gp s h1, gp t (h1.trans hst.le)]; exact sθ h1 (h1.trans hst.le) hst
    rcases le_total t 0 with h2 | h2
    · rw [gn s h1, gn t h2]; linarith
    · rw [gn s h1, gp t h2]
      have h3 := sθ.monotoneOn (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 h2) h2
      rcases eq_or_lt_of_le h1 with h4 | h4
      · rw [h4] at hst ⊢; rw [add_zero]; exact sθ (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 h2) hst
      · linarith
  have lg : Tendsto g atTop (𝓝 Θ) := hl.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (gp t ht).symm)
  have bg : ∀ t, g t < Θ := fun t => (sg (lt_add_one t)).trans_le (ge_of_tendsto lg (by filter_upwards [eventually_ge_atTop (t + 1)] with s hs using sg.monotone hs))
  have surj : ∀ x < Θ, ∃ t, g t = x := fun x hx => by
    refine mem_range_of_exists_le_of_exists_ge cg ⟨min 0 (x - θ 0), ?_⟩ ?_
    · rw [gn _ (min_le_left _ _)]; linarith [min_le_right 0 (x - θ 0)]
    · obtain ⟨t, ht⟩ := (lg.eventually (lt_mem_nhds hx)).exists
      exact ⟨t, ht.le⟩
  choose! τ hτ using surj
  have hlt : ∀ x y, x < y → y < Θ → τ x < τ y := fun x y hxy hy => sg.lt_iff_lt.1 (by rw [hτ x (hxy.trans hy), hτ y hy]; exact hxy)
  have cτ : ∀ x < Θ, ContinuousAt τ x := fun x hx => by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h1 : g a < x := by rw [← hτ x hx]; exact sg ha
      filter_upwards [lt_mem_nhds h1, gt_mem_nhds hx] with y h2 h3
      exact sg.lt_iff_lt.1 (by rw [hτ y h3]; exact h2)
    · have h1 : x < g a := by rw [← hτ x hx]; exact sg ha
      filter_upwards [gt_mem_nhds h1, gt_mem_nhds hx] with y h2 h3
      exact sg.lt_iff_lt.1 (by rw [hτ y h3]; exact h2)
  have g0 : g 0 = θ 0 := gp 0 le_rfl
  have h0 : θ 0 < Θ := by rw [← g0]; exact bg 0
  have τ0 : τ (θ 0) = 0 := sg.injective (by rw [hτ _ h0, g0])
  have pos : ∀ x ∈ Ioo (θ 0) Θ, 0 < τ x := fun x hx => by rw [← τ0]; exact hlt _ _ hx.1 hx.2
  refine ⟨h0, τ, τ0, fun x hx => ?_, cτ, hlt, fun x hx => ⟨pos x hx, ?_⟩, ?_⟩
  · have h1 : 0 ≤ τ x := by
      rcases eq_or_lt_of_le hx.1 with h2 | h2
      · rw [← h2, τ0]
      · exact (pos x ⟨h2, hx.2⟩).le
    exact ⟨h1, by rw [← gp _ h1, hτ x hx.2]⟩
  · have h1 := pos x hx
    have h2 : HasDerivAt g (θ' (τ x)) (τ x) := (hd _ h1.le).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds h1] with s hs using gp s hs.le)
    exact h2.of_local_left_inverse (cτ x hx.2) (hp _ h1).ne' (by filter_upwards [gt_mem_nhds hx.2] with y hy using hτ y hy)
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [Ioo_mem_nhdsLT (bg b)] with x hx
    exact (sg.lt_iff_lt.1 (by rw [hτ x hx.2]; exact hx.1)).le

/-! ## 3. The race -/

/-- **The race.** `f` is the lead in shape, `v` the lead in strength. While `f ≥ 0` the lead in strength does not shrink, and `f` is pushed up whenever it is zero: then the lead in strength never shrinks. -/
theorem race {f v f' : ℝ → ℝ} {x₀ x₁ : ℝ} (cf : ∀ x ∈ Ico x₀ x₁, ContinuousAt f x) (df : ∀ x ∈ Ioo x₀ x₁, HasDerivAt f (f' x) x) (f0 : f x₀ = 0)
    (keep : ∀ y ∈ Ico x₀ x₁, (∀ x ∈ Icc x₀ y, 0 ≤ f x) → v x₀ ≤ v y) (push : ∀ y ∈ Ico x₀ x₁, f y = 0 → v x₀ ≤ v y → ∀ᶠ x in 𝓝[>] y, f x ≤ 0 → 0 < f' x) : ∀ y ∈ Ico x₀ x₁, v x₀ ≤ v y := by
  suffices H : ∀ y ∈ Ico x₀ x₁, 0 ≤ f y from fun y hy => keep y hy fun x hx => H x ⟨hx.1, hx.2.trans_lt hy.2⟩
  intro y hy
  by_contra hneg
  have hneg := not_le.1 hneg
  set N := {x | x ∈ Icc x₀ y ∧ f x < 0} with hN
  have hyN : y ∈ N := ⟨right_mem_Icc.2 hy.1, hneg⟩
  have hbd : BddBelow N := ⟨x₀, fun z hz => hz.1.1⟩
  set m := sInf N with hm
  have hm0 : x₀ ≤ m := le_csInf ⟨y, hyN⟩ fun z hz => hz.1.1
  have hmy : m ≤ y := csInf_le hbd hyN
  have hmI : m ∈ Ico x₀ x₁ := ⟨hm0, hmy.trans_lt hy.2⟩
  have hbelow : ∀ x, x₀ ≤ x → x < m → 0 ≤ f x := fun x h1 h2 => by
    by_contra h3
    have := csInf_le hbd (show x ∈ N from ⟨⟨h1, h2.le.trans hmy⟩, not_le.1 h3⟩)
    linarith
  have near : ∀ ε > m, ∃ z ∈ N, z < ε := fun ε hε => exists_lt_of_csInf_lt ⟨y, hyN⟩ hε
  have fm : f m = 0 := by
    refine le_antisymm ?_ ?_
    · by_contra h1
      obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((cf m hmI).eventually (lt_mem_nhds (not_le.1 h1)))
      obtain ⟨z, hz, hzu⟩ := near u hlu.2
      have h2 : 0 < f z := hsub ⟨hlu.1.trans_le (csInf_le hbd hz), hzu⟩
      linarith [hz.2]
    · rcases eq_or_lt_of_le hm0 with h1 | h1
      · rw [← h1, f0]
      · by_contra h2
        have h3 : ∀ᶠ x in 𝓝[<] m, f x < 0 := ((cf m hmI).eventually (gt_mem_nhds (not_le.1 h2))).filter_mono nhdsWithin_le_nhds
        obtain ⟨x, hx1, hx2⟩ := (h3.and (Ioo_mem_nhdsLT h1)).exists
        linarith [hbelow x hx2.1.le hx2.2]
  have hv := keep m hmI fun x hx => by
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · rw [h1, fm]
    · exact hbelow x hx.1 h1
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (push m hmI fm hv)
  obtain ⟨z, hz, hzu⟩ := near u hu
  have hmz : m < z := lt_of_le_of_ne (csInf_le hbd hz) fun e => by rw [← e] at hz; linarith [hz.2]
  have hzI : ∀ x ∈ Icc m z, x ∈ Ico x₀ x₁ := fun x hx => ⟨hm0.trans hx.1, (hx.2.trans hz.1.2).trans_lt hy.2⟩
  obtain ⟨n, hn, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hmz.le) (fun x hx => (cf x (hzI x hx)).continuousWithinAt : ContinuousOn f (Icc m z))
  have hfn : f n ≤ f z := hmin (right_mem_Icc.2 hmz.le)
  have hmn : m < n := lt_of_le_of_ne hn.1 fun e => by rw [← e, fm] at hfn; linarith [hz.2]
  have hpos : 0 < f' n := hsub ⟨hmn, hn.2.trans_lt hzu⟩ (by linarith [hz.2])
  have hs := (df n ⟨hm0.trans_lt hmn, (hzI n hn).2⟩).tendsto_slope.eventually (lt_mem_nhds hpos)
  have hs' : ∀ᶠ x in 𝓝[<] n, 0 < slope f n x := hs.filter_mono (nhdsWithin_mono n fun x hx => (mem_Iio.1 hx).ne)
  obtain ⟨x, hx1, hx2⟩ := (hs'.and (Ioo_mem_nhdsLT hmn)).exists
  rw [slope_def_field] at hx1
  have h1 : f x - f n < 0 := by
    by_contra h2
    have := div_nonpos_of_nonneg_of_nonpos (not_lt.1 h2) (sub_neg.2 hx2.2).le
    linarith
  have h2 : f n ≤ f x := hmin ⟨hx2.1.le, hx2.2.le.trans hn.2⟩
  linarith

/-! ## 4. The three inequalities -/

/-- Half the rate at which `log (YW/X²)` grows, in the time `X² dt`. -/
def turn (a b r : ℝ) : ℝ := 2 + 2 * r - (a + b) - (a - b) ^ 2

/-- Half the rate at which `log (Y/W)` falls. -/
def fall (a b : ℝ) : ℝ := (a - b) * (a + b - 1)

/-- At equal `Y/W = ρ`, while the smaller side is at most the one along the field. -/
theorem half_step {ρ b c : ℝ} (hρ : 1 < ρ) (hb : 0 < b) (hbc : b ≤ c) (hb1 : b ≤ 1) (hk : 1 < (ρ + 1) * b) :
    (-4 + (ρ + 1) * b - ((ρ - 1) * b) ^ 2) / (4 * ((ρ - 1) * b * ((ρ + 1) * b - 1))) ≤ (-4 + (ρ + 1) * c - ((ρ - 1) * c) ^ 2) / (4 * ((ρ - 1) * c * ((ρ + 1) * c - 1))) := by
  have hc : 0 < c := hb.trans_le hbc
  have hρ' : 0 < ρ - 1 := by linarith
  have hk' : 1 < (ρ + 1) * c := hk.trans_le (mul_le_mul_of_nonneg_left hbc (by linarith))
  have p1 : 0 < 4 * ((ρ - 1) * b * ((ρ + 1) * b - 1)) := by have : 0 < (ρ + 1) * b - 1 := by linarith
                                                            positivity
  have p2 : 0 < 4 * ((ρ - 1) * c * ((ρ + 1) * c - 1)) := by have : 0 < (ρ + 1) * c - 1 := by linarith
                                                            positivity
  rw [div_le_div_iff₀ p1 p2]
  have h1 : 0 ≤ ((ρ + 1) * b - 1) + c + ρ * c * (1 - b) := by
    have := mul_nonneg (mul_pos (by linarith : 0 < ρ) hc).le (sub_nonneg.2 hb1)
    linarith
  have h2 := mul_nonneg (mul_nonneg hρ'.le (sub_nonneg.2 hbc)) h1
  have e : (-4 + (ρ + 1) * c - ((ρ - 1) * c) ^ 2) * (4 * ((ρ - 1) * b * ((ρ + 1) * b - 1))) - (-4 + (ρ + 1) * b - ((ρ - 1) * b) ^ 2) * (4 * ((ρ - 1) * c * ((ρ + 1) * c - 1))) =
      16 * ((ρ - 1) * (c - b) * (((ρ + 1) * b - 1) + c + ρ * c * (1 - b))) := by ring
  linarith

/-- At equal `Y/W = ρ`, once the smaller side is at least the one along the field. -/
theorem zero_step {ρ b c r r' : ℝ} (hρ : 1 < ρ) (hb : 1 ≤ b) (hbc : b ≤ c) (hr : r ≤ r') (hr1 : 1 ≤ r) (hw : 4 * ρ * (r - 1) ≤ (ρ - 1) ^ 2) :
    (r - 1 - ((ρ - 1) * b) ^ 2) / (2 * ((ρ - 1) * b * ((ρ + 1) * b - 1))) ≤ (r' - 1 - ((ρ - 1) * c) ^ 2) / (2 * ((ρ - 1) * c * ((ρ + 1) * c - 1))) := by
  have hc : 1 ≤ c := hb.trans hbc
  have hρ' : 0 < ρ - 1 := by linarith
  have q1 : 0 < (ρ + 1) * b - 1 := by nlinarith
  have q2 : 0 < (ρ + 1) * c - 1 := by nlinarith
  have p1 : 0 < 2 * ((ρ - 1) * b * ((ρ + 1) * b - 1)) := by have : 0 < b := by linarith
                                                            positivity
  have p2 : 0 < 2 * ((ρ - 1) * c * ((ρ + 1) * c - 1)) := by have : 0 < c := by linarith
                                                            positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right (show r - 1 - ((ρ - 1) * c) ^ 2 ≤ r' - 1 - ((ρ - 1) * c) ^ 2 by linarith) p2.le)
  rw [div_le_div_iff₀ p1 p2]
  have h1 : 0 ≤ (ρ - 1) ^ 2 * (b * c) - (r - 1) * ((ρ + 1) * (b + c) - 1) := by
    have hM : 0 ≤ (ρ + 1) * (b + c) - 1 := by nlinarith
    have a1 : b + c ≤ 2 * (b * c) := by nlinarith
    have a2 : (ρ + 1) * (b + c) - 1 ≤ 4 * ρ * (b * c) := by
      have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ ρ + 1 by linarith)
      have a4 : 0 ≤ (ρ - 1) * (b * c) := by positivity
      linarith
    have a5 := mul_le_mul_of_nonneg_right hw hM
    have a6 := mul_le_mul_of_nonneg_left a2 (sq_nonneg (ρ - 1))
    have a7 : 0 ≤ 4 * ρ * ((ρ - 1) ^ 2 * (b * c) - (r - 1) * ((ρ + 1) * (b + c) - 1)) := by linarith
    exact nonneg_of_mul_nonneg_right a7 (by linarith)
  have h2 := mul_nonneg (mul_nonneg hρ'.le (sub_nonneg.2 hbc)) h1
  have e : (r - 1 - ((ρ - 1) * c) ^ 2) * (2 * ((ρ - 1) * b * ((ρ + 1) * b - 1))) - (r - 1 - ((ρ - 1) * b) ^ 2) * (2 * ((ρ - 1) * c * ((ρ + 1) * c - 1))) =
      2 * ((ρ - 1) * (c - b) * ((ρ - 1) ^ 2 * (b * c) - (r - 1) * ((ρ + 1) * (b + c) - 1))) := by ring
  linarith

/-- At equal `YW/X² = g`: `k ≥ l` are the two values of `(Y + W)/X`. -/
theorem two_step {g k l r r' : ℝ} (hg : 0 < g) (hl : 0 < l) (hlk : l ≤ k) (h4 : 4 * g ≤ l ^ 2) (hr : 1 ≤ r) (hr' : 0 < r') (hT : r ^ 2 * k ≤ r' ^ 2 * l) (hG : 0 < 2 + 2 * r - k - k ^ 2 + 4 * g)
    (hU : 0 ≤ 2 + k ^ 2 - 4 * g - k + 2 * g / k) :
    (2 + l ^ 2 - 4 * g - l + 2 * g / l) * (2 + 2 * r - k - k ^ 2 + 4 * g) ≤ (2 + k ^ 2 - 4 * g - k + 2 * g / k) * (2 + 2 * r' - l - l ^ 2 + 4 * g) := by
  have hk : 0 < k := hl.trans_le hlk
  have hr0 : 0 < r := by linarith
  have hkl := sub_nonneg.2 hlk
  have hrr : r ≤ r' := by
    have h1 : r ^ 2 * k ≤ r' ^ 2 * k := hT.trans (mul_le_mul_of_nonneg_left hlk (sq_nonneg _))
    exact le_of_sq_le_sq (le_of_mul_le_mul_right h1 hk) hr'.le
  set m := 2 * g / (k * l) with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m * (2 * k) ≤ l := by
    have e : m * (2 * k) = 4 * g / l := by rw [hm]; field_simp; ring
    rw [e, div_le_iff₀ hl]; linarith
  set U := 2 + k ^ 2 - 4 * g - k + 2 * g / k with hUd
  set G := 2 + 2 * r - k - k ^ 2 + 4 * g with hGd
  have e : U * (2 + 2 * r' - l - l ^ 2 + 4 * g) - (2 + l ^ 2 - 4 * g - l + 2 * g / l) * G = U * (2 * (r' - r)) + (k - l) * (U * (1 + k + l) + (k + l - 1 - m) * G) := by
    rw [hUd, hGd, hm]; field_simp; ring
  rcases le_total 1 k with h1 | h1
  · have h2 : 0 ≤ k + l - 1 - m := by nlinarith
    have h3 : 0 ≤ U * (2 * (r' - r)) := mul_nonneg hU (by linarith)
    have h5 : 0 ≤ (k - l) * (U * (1 + k + l) + (k + l - 1 - m) * G) := mul_nonneg hkl (add_nonneg (mul_nonneg hU (by linarith)) (mul_nonneg h2 hG.le))
    linarith
  · have gain : r * (k - l) ≤ 2 * k * (r' - r) := by
      by_contra hcon
      have h2 : 2 * k * r' < r * (3 * k - l) := by nlinarith [not_le.1 hcon]
      have h3 : (2 * k * r') ^ 2 < (r * (3 * k - l)) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
      have h5 : 4 * k ^ 2 * (r ^ 2 * k) ≤ 4 * k ^ 2 * (r' ^ 2 * l) := mul_le_mul_of_nonneg_left hT (by positivity)
      have h6 := mul_lt_mul_of_pos_right h3 hl
      have h7 : 0 ≤ r ^ 2 * ((k - l) ^ 2 * (4 * k - l)) := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
      have e2 : r ^ 2 * ((k - l) ^ 2 * (4 * k - l)) = 4 * k ^ 2 * (r ^ 2 * k) - (r * (3 * k - l)) ^ 2 * l := by ring
      nlinarith
    set p := r / k with hp
    have hpk : r = p * k := by rw [hp]; field_simp
    have hp0 : 0 < p := by positivity
    have gain' : (k - l) * p ≤ 2 * (r' - r) := by
      have h2 : k * ((k - l) * p) ≤ k * (2 * (r' - r)) := by
        have e3 : k * ((k - l) * p) = r * (k - l) := by rw [hpk]; ring
        rw [e3]; linarith
      exact le_of_mul_le_mul_left h2 hk
    have hk2 : 4 * g ≤ k ^ 2 := h4.trans (pow_le_pow_left₀ hl.le hlk 2)
    have hU1 : 2 - k ≤ U := by have : 0 ≤ 2 * g / k := by positivity
                               rw [hUd]; linarith
    have hG1 : G ≤ 2 + 2 * r - k := by rw [hGd]; linarith
    have hm2 : m ≤ 1 / 2 := by
      have : m * (2 * k) ≤ 1 / 2 * (2 * k) := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have b1 : (2 - k) * (p + 1 + k) ≤ U * (p + (1 + k + l)) := mul_le_mul hU1 (by linarith) (by positivity) hU
    have b2 : (k - 3 / 2) * (2 + 2 * r - k) ≤ (k + l - 1 - m) * G := by
      have c1 : (k - 3 / 2) * (2 + 2 * r - k) ≤ (k - 3 / 2) * G := mul_le_mul_of_nonpos_left hG1 (by linarith)
      have c2 : (k - 3 / 2) * G ≤ (k + l - 1 - m) * G := mul_le_mul_of_nonneg_right (by linarith) hG.le
      exact c1.trans c2
    have b3 : 0 ≤ (2 - k) * (p + 1 + k) + (k - 3 / 2) * (2 + 2 * r - k) := by
      have c1 : 0 ≤ k * ((2 - k) * (p + 1 + k) + (k - 3 / 2) * (2 + 2 * r - k)) := by
        have c2 : k * ((2 - k) * (p + 1 + k) + (k - 3 / 2) * (2 + 2 * r - k)) = 2 * (r - 1) * (1 - k) ^ 2 + ((k - 1 / 2) ^ 2 * (9 / 2 - 2 * k) + 7 / 8) + (2 - k) * (p * k - r) := by ring
        rw [c2, ← hpk, sub_self, mul_zero, add_zero]
        have c3 : 0 ≤ 2 * (r - 1) * (1 - k) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have c4 : 0 ≤ (k - 1 / 2) ^ 2 * (9 / 2 - 2 * k) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      exact nonneg_of_mul_nonneg_right c1 hk
    have b4 : 0 ≤ (k - l) * (U * (p + (1 + k + l)) + (k + l - 1 - m) * G) := mul_nonneg hkl (by linarith)
    have b5 : U * ((k - l) * p) ≤ U * (2 * (r' - r)) := mul_le_mul_of_nonneg_left gain' hU
    linarith

/-- What `two_step` asks of the larger `k`. -/
theorem spare_nonneg {g k r : ℝ} (hg : 0 < g) (hk : 0 < k) (h4 : 4 * g ≤ k ^ 2) (hM : k ^ 2 - 4 * k ≤ r - 1) (hw : 4 * g * r ≤ k ^ 2) : 0 ≤ 2 + k ^ 2 - 4 * g - k + 2 * g / k := by
  have e : 2 + k ^ 2 - 4 * g - k + 2 * g / k = (2 * k + k ^ 3 - k ^ 2 - 2 * g * (2 * k - 1)) / k := by field_simp; ring
  rw [e]
  refine div_nonneg ?_ hk.le
  rcases le_total (2 * k) 1 with h1 | h1
  · have h2 : 0 ≤ 2 * g * (1 - 2 * k) := mul_nonneg (by linarith) (by linarith)
    have h3 := pow_pos hk 3
    nlinarith
  have h1' : 0 ≤ 2 * k - 1 := by linarith
  rcases le_total k 4 with h2 | h2
  · have h3 := mul_le_mul_of_nonneg_right h4 h1'
    have h5 : 0 ≤ k * (4 - k) := mul_nonneg hk.le (by linarith)
    nlinarith
  · have hN : 0 < k ^ 2 - 4 * k + 1 := by nlinarith
    have h3 : 4 * g * (k ^ 2 - 4 * k + 1) ≤ k ^ 2 := (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans hw
    have h5 := mul_le_mul_of_nonneg_right h3 h1'
    have h6 : 0 ≤ k * (k - 4) * (k * (k ^ 2 - k + 2) - 1 / 2) := mul_nonneg (mul_nonneg hk.le (by linarith)) (by nlinarith [mul_nonneg hk.le (mul_nonneg hk.le (show 0 ≤ k - 1 by linarith))])
    have h7 : 0 ≤ (k ^ 2 - 4 * k + 1) * (2 * k + k ^ 3 - k ^ 2 - 2 * g * (2 * k - 1)) := by
      have e2 : (k ^ 2 - 4 * k + 1) * (2 * k + k ^ 3 - k ^ 2 - 2 * g * (2 * k - 1)) = k * (k - 4) * (k * (k ^ 2 - k + 2) - 1 / 2) + 1 / 2 * (k ^ 2 * (2 * k - 1) - 4 * g * (k ^ 2 - 4 * k + 1) * (2 * k - 1)) := by ring
      rw [e2]; linarith
    exact nonneg_of_mul_nonneg_right h7 hN

end RH.MatterFlow

end

#print axioms RH.MatterFlow.reclock
#print axioms RH.MatterFlow.race
#print axioms RH.MatterFlow.half_step
#print axioms RH.MatterFlow.zero_step
#print axioms RH.MatterFlow.two_step
#print axioms RH.MatterFlow.spare_nonneg
