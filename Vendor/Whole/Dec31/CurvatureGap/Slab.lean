import Vendor.Whole.Dec31.CurvatureGap.SlabFlips
import Vendor.Whole.Dec30.FiveProved.SmallBoxEnds

/-!
# The slab forgets its first slice from the influence on functions with a slope

The tree has the forgetting of the first slice from `Infl ω τ`, the influence of one plaquette on bounded functions (`slab_decay`), and the
one-box inequality from a forgetting rate (`smallBox_of_forget`). Here the hypothesis is `LipInfl ω τ` of `Basic.lean`, the influence on
functions with a slope, with the plaquette's move measured by the distance `gd`.

* **`oscInfl_wilson`**: for Wilson's weight the influence on bounded functions is at most `(β/N) √N` times the oscillation times the distance.
  The two weights differ by the factor `exp((β/N)(Re Tr(g a) − Re Tr(g b)))`, whose exponent is at most `(β/N) √N gd a b`
  (`abs_re_trace_sub_le`); then `tilt_two_tanh` and `tanh b ≤ b`.
* **`endForget_of_lip`**: `EndForget ω L n D` with `D = 4√N c (s + 1/s + 12) s (n + 1)(3L³)/sⁿ`, when `τ (s + 1/s + 12) < 1`, `s ≥ 1`, `L ≥ 2`,
  `n ≥ 2`. A function of the links `Λ` next to the last slice, of oscillation `ℓ` in each, has no slope. Flipping each link of `Λ` once gives
  it one in every link (`smooth_list`, with `OscInfl ω c`) and does not change its mean, whatever the first slice; the weighted sum of the
  slopes is at most `|Λ| · |Λ|ℓ · c (s + 1/s + 12) s`. Then `lip_decay` with `LipInfl ω τ` and the row sums `slab_row`.
* **`smallBox_of_lipInfl`**: `SmallBox N β` from `LipInfl (wilson N hβ) τ` with `14 τ < 1`, by `smallBox_of_forget` at the sides `2(n + 1)`.

The flips are in `SlabFlips.lean`. What is adapted from the tree, by name: `boundary_decay`, `isFlip` (`HeatBath.lean`), `leak`, `osc_le_sum`,
`tilt_two_tanh` (`FlipContraction.lean`), `staple`, `Infl.many`, `slab_moves`, `slab_row`, `slab_decay` (`SlabFlip.lean`), `rhoV_moves`
(`DoublingDefect.lean`), `local_osc` (`PatchEnds.lean`).

Not here: `LipInfl` for Wilson's weight, which is a hypothesis of the last two theorems.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory Filter Topology StatementsV3 RH.SpectralWeight RH.HurwitzGauge RH.YMLight

/-! ## Wilson's weight on bounded functions -/

private theorem tanh_le_self {b : ℝ} (hb : 0 ≤ b) : Real.tanh b ≤ b := by
  have h1 := abs_sinh_le (le_refl |b|)
  rw [Real.cosh_abs, abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.2 hb)] at h1
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos b)]
  exact h1

/-- **Wilson's weight: the influence on bounded functions.** -/
theorem oscInfl_wilson (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : OscInfl (wilson N hβ) (β / N * Real.sqrt N) := by
  have hκ : 0 ≤ β / N := by positivity
  refine ⟨by positivity, fun l _ a b φ M hφ hM => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 1)
  set ω := wilson N hβ with hω
  set Q : SUN N → ℝ := fun g => (l.map fun s => ω.w (g * s)).prod with hQ
  have hQc : Continuous Q := continuous_list_prod _ fun s _ => ω.cont.comp (by fun_prop)
  have hQpos : ∀ g, 0 < Q g := fun g => List.prod_pos fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx; exact ω.w_pos _
  set W : SUN N → ℝ := fun g => ω.w (g * b) * Q g with hW
  have hWc : Continuous W := (ω.cont.comp (by fun_prop)).mul hQc
  obtain ⟨g₁, _, h1⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), trivial⟩ hWc.continuousOn
  obtain ⟨g₂, _, h2⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : SUN N), trivial⟩ hWc.continuousOn
  set h : SUN N → ℝ := fun g => ω.w (g * a) / ω.w (g * b) with hh
  have hhc : Continuous h := (ω.cont.comp (by fun_prop)).div (ω.cont.comp (by fun_prop)) fun g => (ω.w_pos _).ne'
  have hfac : ∀ g, ω.w (g * a) * Q g = h g * W g := fun g => by
    have := (ω.w_pos (g * b)).ne'
    simp only [hh, hW]
    field_simp
  obtain ⟨c₀, hc₀⟩ := exists_range hφ hM
  set t := β / N * Real.sqrt N * gd a b / 2 with ht
  have ht0 : 0 ≤ t := by have := gd_nonneg a b; positivity
  have hexp : ∀ g, ∃ x : ℝ, |x| ≤ 2 * t ∧ h g = Real.exp x := fun g => by
    refine ⟨β / N * ((((g * a : SUN N) : Mat N)).trace.re - (((g * b : SUN N) : Mat N)).trace.re), ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hκ, ht]
      have h3 := mul_le_mul_of_nonneg_left (abs_re_trace_sub_le g a b) hκ
      rw [Submonoid.coe_mul, Submonoid.coe_mul]
      linarith
    · show Real.exp (-(β * TransferOperator.plaq N (g * a))) / Real.exp (-(β * TransferOperator.plaq N (g * b))) = _
      rw [← Real.exp_sub]
      congr 1
      unfold TransferOperator.plaq
      ring
  have hmain := tilt_two_tanh (sunHaar N) (g := φ) (W := W) (h := h) (K := 1) (b := t) hφ.measurable hWc.measurable hhc.measurable
    hM0 (mul_pos (ω.w_pos (g₁ * b)) (hQpos g₁)) one_pos ht0 hc₀ (fun g => ⟨h1 (Set.mem_univ g), h2 (Set.mem_univ g)⟩) fun g => by
      obtain ⟨x, hx, he⟩ := hexp g
      obtain ⟨hx1, hx2⟩ := abs_le.1 hx
      rw [he, one_mul, one_mul]
      exact ⟨Real.exp_le_exp.2 hx1, Real.exp_le_exp.2 hx2⟩
  have e1 : (fun g => ω.w (g * a) * (l.map fun s => ω.w (g * s)).prod) = fun g => h g * W g := funext hfac
  rw [e1]
  refine hmain.trans ((mul_le_mul_of_nonneg_left (tanh_le_self ht0) hM0).trans ?_)
  have h3 : 0 ≤ β / N * Real.sqrt N * M * gd a b := by have := gd_nonneg a b; positivity
  rw [ht]
  linarith

/-! ## The first slice is forgotten -/

/-- **The first slice is forgotten in the slab with both ends held.** -/
theorem endForget_of_lip {N L n : ℕ} [NeZero L] (ω : PlaqWeight N) {τ c s : ℝ} (hτ : LipInfl ω τ) (hc : OscInfl ω c)
    (hL : 2 ≤ L) (hn : 2 ≤ n) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1) :
    EndForget ω L n (4 * Real.sqrt N * c * (s + s⁻¹ + 12) * s * ((n + 1) * nLinks L) / s ^ n) := by
  intro V U U' φ hφ Λ ℓ hℓ hΛ hin hout
  have hs0 : 0 < s := by linarith
  have hsn : 0 < s ^ n := pow_pos hs0 n
  have hsum0 : 0 ≤ s + s⁻¹ + 12 := by positivity
  have hw0 : ∀ j : Lk n L, 0 ≤ wt s j := fun j => (pow_pos hs0 _).le
  have hΛJ : ∀ i ∈ Λ, i ∈ later n L := fun i hi => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h0 => ?_⟩
    have h1 := hΛ i hi
    rw [h0, Fin.val_zero] at h1
    omega
  -- smoothing
  set M := (Λ.card : ℝ) * ℓ with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨ψ, b, hψ, hb0, hψb, hmass, hE⟩ := smooth_list (continuous_rhoV (n := n) ω V) (rhoV_pos ω V)
    (oscMoves_rhoV hL hc V (later n L)) (infC_nonneg hc.1) hw0 (fun i _ => slab_row hc.1 hs0 i) hM0 Λ.toList
    (fun i hi => hΛJ i (Finset.mem_toList.1 hi)) (φ := φ) (a := fun _ => 0) hφ (fun _ => le_rfl) (local_osc φ Λ hℓ hin hout)
    fun j hj z z' hzz => by
      rw [hout j (fun h => hj (Finset.mem_toList.2 h)) z z' hzz, sub_self, abs_zero, zero_mul]
  -- the weighted slopes
  have hmass' : SpectralWeight.mass (wt s) b ≤ Λ.card * (M * (c * (s + s⁻¹ + 12) * s)) := by
    refine hmass.trans ?_
    have h0 : SpectralWeight.mass (wt s) (fun _ : Lk n L => (0 : ℝ)) = 0 := by simp [SpectralWeight.mass]
    rw [h0, zero_add, Finset.sum_map_toList, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hc.1 hsum0)) hM0
    show s ^ (n - i.1.val) ≤ s
    have h1 := hΛ i hi
    calc s ^ (n - i.1.val) ≤ s ^ 1 := pow_le_pow_right₀ hs (by omega)
      _ = s := pow_one s
  have hcard : (Λ.card : ℝ) ≤ (n + 1) * nLinks L := by
    have h1 : Λ.card ≤ Fintype.card (Lk n L) := Finset.card_le_univ Λ
    rw [Fintype.card_prod, Fintype.card_fin] at h1
    unfold nLinks
    exact_mod_cast h1
  -- the decay
  have hdec := lip_decay (continuous_rhoV (n := n) ω V) (rhoV_pos ω V) (lipMoves_rhoV hL hτ V (later n L)) (infC_nonneg hτ.1)
    (w := wt s) (fun j _ => one_le_pow₀ hs) hsn (fun j hj => by
      have h0 : j.1 = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
      show s ^ n ≤ s ^ (n - j.1.val)
      rw [h0, Fin.val_zero, Nat.sub_zero])
    (mul_nonneg hτ.1 hsum0) hα (fun i _ => slab_row hτ.1 hs0 i) hψ hψb hb0 (still n U) (still n U')
  rw [hE, hE] at hdec
  refine hdec.trans ?_
  have h1 : SpectralWeight.mass (wt s) b ≤ (n + 1) * nLinks L * (M * (c * (s + s⁻¹ + 12) * s)) :=
    hmass'.trans (mul_le_mul_of_nonneg_right hcard (mul_nonneg hM0 (mul_nonneg (mul_nonneg hc.1 hsum0) hs0.le)))
  calc 2 * (2 * Real.sqrt N) * (SpectralWeight.mass (wt s) b / s ^ n) ≤
        2 * (2 * Real.sqrt N) * ((n + 1) * nLinks L * (M * (c * (s + s⁻¹ + 12) * s)) / s ^ n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hsn.le) (by positivity)
    _ = _ := by ring

/-! ## The one-box inequality -/

/-- **The one-box inequality from the influence on functions with a slope.** -/
theorem smallBox_of_lipInfl {N : ℕ} {β τ : ℝ} (hβ : 0 ≤ β) (hτ : LipInfl (wilson N hβ) τ) (h14 : 14 * τ < 1) :
    RH.OneBox.SmallBox N β := by
  obtain ⟨s, hs1, hα⟩ : ∃ s : ℝ, 1 < s ∧ τ * (s + s⁻¹ + 12) < 1 := by
    have hc : ContinuousAt (fun s : ℝ => τ * (s + s⁻¹ + 12)) 1 :=
      continuousAt_const.mul ((continuousAt_id.add (continuousAt_inv₀ one_ne_zero)).add continuousAt_const)
    have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), τ * (s + s⁻¹ + 12) < 1 :=
      hc.eventually (gt_mem_nhds (show τ * ((1 : ℝ) + 1⁻¹ + 12) < 1 by norm_num; linarith))
    obtain ⟨s, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
    exact ⟨s, h3, h2⟩
  have hs0 : 0 < s := by linarith
  have hc := oscInfl_wilson N hβ
  set c := β / N * Real.sqrt N
  set A := 4 * Real.sqrt N * c * (s + s⁻¹ + 12) * s with hA
  have hA0 : 0 ≤ A := by have := hc.1; positivity
  refine RH.FiveProved.smallBox_of_forget hβ
    (fun n => A * ((((n + 1 : ℕ) : ℝ) + 1) * (24 * ((n + 1 : ℕ) : ℝ) ^ 3)) / s ^ (n + 1)) (fun n => by positivity) (fun n hn => ?_) ?_
  · have h1 := endForget_of_lip (L := 2 * (n + 1)) (n := n + 1) (wilson N hβ) hτ hc (by omega) (by omega) hs1.le hα
    rwa [nLinks_double] at h1
  · have hr : |s⁻¹| < 1 := by rw [abs_of_pos (inv_pos.2 hs0)]; exact inv_lt_one_of_one_lt₀ hs1
    have h7 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 7 hr).comp (tendsto_add_atTop_nat 1)
    have h6 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 6 hr).comp (tendsto_add_atTop_nat 1)
    have h := (h7.add h6).const_mul (24 * A)
    rw [add_zero, mul_zero] at h
    refine h.congr fun n => ?_
    show 24 * A * (((n + 1 : ℕ) : ℝ) ^ 7 * s⁻¹ ^ (n + 1) + ((n + 1 : ℕ) : ℝ) ^ 6 * s⁻¹ ^ (n + 1)) = _
    rw [inv_pow]
    ring

end RH.CurvatureGap

end

#print axioms RH.CurvatureGap.oscInfl_wilson
#print axioms RH.CurvatureGap.endForget_of_lip
#print axioms RH.CurvatureGap.smallBox_of_lipInfl
