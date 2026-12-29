import Vendor.Whole.Dec29.GapToStrip.Region
import Vendor.Whole.Dec29.GapToStrip.TimeLinks
import Vendor.Whole.Dec29.GapToStrip.OffAxis

/-!
# The gap gives the strip: `SU(2)` up to `11/25`

Tom, 2026-12-29: "the gap is the strip"; then "Gap gives strip".

* `region_strip`: with all time links held, no zero of the region of the spatial links at `0 ≤ Re β ≤ 11/25`, `|Im β| ≤ δ`, and one held link changes the ratio to the real coupling by at most the share `θ`. One `δ`, one `θ`, for every torus.
* `time_complex`: a time link changes the partition function by a share that falls exponentially with the period in time, at `r ≤ Re β ≤ 11/25 − r` (`time_real` and `off_axis`).
* **`no_zero_torus`**: so on a torus whose volume times that share is below `1/2` the partition function has no zero there.
* **`noZeros_su2`**: for every `B < 11/25` there is `δ > 0` with `NoZeros 2 (−1/20) B δ`. Near `0` this is `GapStrip/Lattice.lean`.

**What it says.** On the range where the gap of the `SU(2)` lattice theory is proved, up to its open end, the strip in the coupling is proved too, by the same losses. The hypothesis is not the gap itself but what proves it: mixing in every region with every boundary. That the gap of the torus alone gives the strip is not shown.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapToStrip

open MeasureTheory StatementsV3 Function Finset RH.GapStrip RH.OneBox RH.SpectralWeight RH.TransferOperator RH.PatchGap RH.ZeroFree

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## One radius, one angle, one width -/

/-- **The constants**, the same for every torus. -/
theorem region_strip : ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X] (e : Fin 4 → X) (T : ℕ), Tor X e T → ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 11 / 25 → |z.im| ≤ δ →
    (∀ σ, DD (sunHaar 2) (trS (shA e) 2) z (spat X) σ ≠ 0) ∧ Turn (sunHaar 2) (trS (shA e) 2) z θ (spat X) := by
  -- the radius: the number of links within `R` against `κ^R`
  have h1 : Filter.Tendsto (fun R : ℕ => ((R + 1 : ℕ) : ℝ) ^ 4 * rateK ^ (R + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by rw [abs_of_pos rateK_pos]; exact rateK_lt)).comp (Filter.tendsto_add_atTop_nat 1)
  have hκ := rateK_pos
  have hC := mixC_pos
  obtain ⟨R₀, hR₀⟩ := (h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (16 * 324 * mixC) by positivity))).exists
  set R := R₀ + 1 with hR
  set N : ℕ := 4 * (2 * R + 1) ^ 4 with hN
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := by rw [hN]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hR2 : 16 * (N : ℝ) * mixC * rateK ^ R ≤ 1 := by
    -- `2R + 1 ≤ 3R`, so `N ≤ 324 R⁴`
    have a1 : (N : ℝ) ≤ 324 * (R : ℝ) ^ 4 := by
      have : (2 * (R : ℝ) + 1) ≤ 3 * R := by have : (1 : ℝ) ≤ R := by rw [hR]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) R₀]
                                             linarith
      calc (N : ℝ) = 4 * (2 * (R : ℝ) + 1) ^ 4 := by rw [hN]; push_cast; ring
        _ ≤ 4 * (3 * (R : ℝ)) ^ 4 := by gcongr
        _ = _ := by ring
    have a2 : (R : ℝ) ^ 4 * rateK ^ R * (16 * 324 * mixC) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact hR₀.le
    have a3 : 0 ≤ mixC * rateK ^ R := by positivity
    calc 16 * (N : ℝ) * mixC * rateK ^ R = 16 * ((N : ℝ) * (mixC * rateK ^ R)) := by ring
      _ ≤ 16 * (324 * (R : ℝ) ^ 4 * (mixC * rateK ^ R)) := by gcongr
      _ = (R : ℝ) ^ 4 * rateK ^ R * (16 * 324 * mixC) := by ring
      _ ≤ 1 := a2
  set θ : ℝ := 1 / (8 * N) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]; linarith
  refine ⟨θ, θ / (32 * 6 * N), θ0, θ1, by positivity, fun X _ _ _ e T hT z z1 z2 z3 => ?_⟩
  have h3 : 32 * ((6 : ℕ) : ℝ) * N * |z.im| ≤ θ := by
    have := mul_le_mul_of_nonneg_left z3 (show (0 : ℝ) ≤ 32 * 6 * N by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    push_cast; exact this
  exact strip_of_mix (sunHaar 2) (act_trS (e := e) 2) (Λ := spat X) (t := far e) (β := z) (C := mixC) (κ := rateK) (θ := θ) (R := R) (N := N) (d := 6) hC.le hκ.le (mix_su2 hT z1 z2) far_self
    (fun p a ha j hj => far_one hT p ha hj) (fun a p i hi j hj => far_step hT a p hi hj) (card_through (shA e) fun μ => shA_injective μ) (by omega) (fun a => card_far hT a R) hR2 θ0.le
    (by rw [hθ, mul_one_div, div_self (by positivity)]) h3 θ1 (spat X) Subset.rfl

/-! ## The time links at a complex coupling -/

section general

variable {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  {lk : P → Finset E} {f : P → (E → G) → ℝ} (hf : Act lk f)

/-- Shares add up along a list of turned links. -/
theorem many {D : (E → G) → ℂ} {ε : ℝ} (hε : 0 ≤ ε) {T : Finset E} (h : ∀ σ, ∀ a ∈ T, ∀ v, ‖D (update σ a v) - D σ‖ ≤ ε * ‖D σ‖) (h1 : T.card * ε ≤ 1) (σ η : E → G) : ‖D (ov T σ η) - D σ‖ ≤ 2 * (T.card * ε) * ‖D σ‖ := by
  have key : ∀ S : Finset E, S ⊆ T → ‖D (ov S σ η) - D σ‖ ≤ ((1 + ε) ^ S.card - 1) * ‖D σ‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have : ov (∅ : Finset E) σ η = σ := by funext i; simp [ov]
      rw [this]; simp
    | insert a S haS ih =>
      intro hS
      have h2 := ih ((subset_insert _ _).trans hS)
      have e : ov (insert a S) σ η = update (ov S σ η) a (η a) := by
        funext i
        unfold ov
        by_cases h : i = a
        · subst h; simp
        · simp [h]
      have h3 := h (ov S σ η) a (hS (mem_insert_self _ _)) (η a)
      rw [← e] at h3
      have h4 : ‖D (ov S σ η)‖ ≤ (1 + ε) ^ S.card * ‖D σ‖ := by
        have := norm_le_norm_add_norm_sub' (D (ov S σ η)) (D σ)
        linarith
      rw [card_insert_of_notMem haS, pow_succ]
      calc _ ≤ ‖D (ov (insert a S) σ η) - D (ov S σ η)‖ + ‖D (ov S σ η) - D σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε * ((1 + ε) ^ S.card * ‖D σ‖) + ((1 + ε) ^ S.card - 1) * ‖D σ‖ := add_le_add (h3.trans (mul_le_mul_of_nonneg_left h4 hε)) h2
        _ = _ := by ring
  refine (key T Subset.rfl).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h0 : 0 ≤ T.card * ε := by positivity
  have e1 : (1 + ε) ^ T.card ≤ Real.exp (T.card * ε) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) _
  have e2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := T.card * ε) (by rwa [abs_of_nonneg h0]))).2
  rw [abs_of_nonneg h0] at e2
  linarith

include hf

/-- The partition function of a region is entire in the coupling. -/
theorem differentiable_Zf (J : Finset E) (σ : E → G) : Differentiable ℂ fun z => Zf ν f J σ z := by
  set S : (E → G) → ℝ := fun ω => Sf f (ov J σ ω) with hS
  have cS : Continuous S := (cont_Sf hf).comp (continuous_ov J σ)
  have hu : ProbabilityTheory.integrableExpSet S (pr ν E) = Set.univ := Set.eq_univ_of_forall fun t => by
    show Integrable (fun ω => Real.exp (t * S ω)) (pr ν E)
    exact integrable_cont _ (Real.continuous_exp.comp (continuous_const.mul cS))
  have h := ProbabilityTheory.differentiableOn_complexMGF (X := S) (μ := pr ν E)
  rw [hu, interior_univ] at h
  exact fun z => h.differentiableAt (by simp)

end general

/-- The bound on the ratio. -/
def bigM : ℝ := 2 * Real.exp 12 + 1

theorem bigM_pos : 0 < bigM := by unfold bigM; positivity

/-- **A time link at a complex coupling.** -/
theorem time_complex {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T : ℕ} (hT : Tor X e T) {θ δ : ℝ} (θ0 : 0 < θ) (θ1 : θ < 1)
    (hA : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 11 / 25 → |z.im| ≤ δ → (∀ σ, DD (sunHaar 2) (trS (shA e) 2) z (spat X) σ ≠ 0) ∧ Turn (sunHaar 2) (trS (shA e) 2) z θ (spat X))
    {r c y : ℝ} (hr : 0 < r) (hrδ : 2 * r ≤ δ) (hc1 : 2 * r ≤ c) (hc2 : c + 2 * r ≤ 11 / 25) (hy : |y| ≤ r / 2) {n : ℕ} (hn : 1 ≤ n) (hnT : 2 * n + 1 < T) (σ : X × Fin 4 → SUN 2) (b : X × Fin 4) (hb : b ∉ spat X) (u : SUN 2) :
    ‖Zf (sunHaar 2) (trS (shA e) 2) (spat X) (update σ b u) (c + y * Complex.I) - Zf (sunHaar 2) (trS (shA e) 2) (spat X) σ (c + y * Complex.I)‖ ≤ (Real.exp 12 * mixC * rateK ^ n) ^ (1 / 2 : ℝ) * bigM ^ (1 / 2 : ℝ) * ‖Zf (sunHaar 2) (trS (shA e) 2) (spat X) σ (c + y * Complex.I)‖ := by
  have act := act_trS (e := e) 2
  set Z := fun σ z => Zf (sunHaar 2) (trS (shA e) 2) (spat X) σ z with hZ
  have hM0 := bigM_pos
  have reg : ∀ z ∈ Metric.ball (c : ℂ) (2 * r), 0 ≤ z.re ∧ z.re ≤ 11 / 25 ∧ |z.im| ≤ δ := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have r1 := (Complex.abs_re_le_norm (z - c)).trans_lt hz
    have r2 := (Complex.abs_im_le_norm (z - c)).trans_lt hz
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at r1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at r2
    exact ⟨by linarith [r1.1], by linarith [r1.2], by linarith⟩
  have ne0 : ∀ z ∈ Metric.ball (c : ℂ) (2 * r), ∀ σ, Z σ z ≠ 0 := fun z hz σ h => by
    obtain ⟨h1, h2, h3⟩ := reg z hz
    refine (hA z h1 h2 h3).1 σ ?_
    unfold DD
    rw [show Zf (sunHaar 2) (trS (shA e) 2) (spat X) σ z = 0 from h, zero_div]
  have hb0 : b = (b.1, 0) := by
    have : b.2 = 0 := by by_contra h; exact hb (mem_filter.2 ⟨mem_univ _, h⟩)
    exact Prod.ext rfl this
  set F : ℂ → ℂ := fun z => Z (update σ b u) z / Z σ z - 1 with hF
  have dF : DifferentiableOn ℂ F (Metric.ball (c : ℂ) (2 * r)) := fun z hz =>
    (((differentiable_Zf (sunHaar 2) act (spat X) (update σ b u) z).div (differentiable_Zf (sunHaar 2) act (spat X) σ z) (ne0 z hz σ)).sub_const 1).differentiableWithinAt
  have bF : ∀ z ∈ Metric.ball (c : ℂ) (2 * r), ‖F z‖ ≤ bigM := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := reg z hz
    obtain ⟨a1, a2⟩ := hA z h1 h2 h3
    have t1 := a2 σ b u hb
    have p1 := Zr_pos (sunHaar 2) act (spat X) σ z.re
    have p2 := Zr_pos (sunHaar 2) act (spat X) (update σ b u) z.re
    have t2 := Zr_turn (sunHaar 2) act (card_through (shA e) fun μ => shA_injective μ) hb σ u h1
    have e1 : Z (update σ b u) z / Z σ z = DD (sunHaar 2) (trS (shA e) 2) z (spat X) (update σ b u) / DD (sunHaar 2) (trS (shA e) 2) z (spat X) σ * ((Zr (sunHaar 2) (trS (shA e) 2) (spat X) (update σ b u) z.re / Zr (sunHaar 2) (trS (shA e) 2) (spat X) σ z.re : ℝ) : ℂ) := by
      unfold DD
      have q1 : (Zr (sunHaar 2) (trS (shA e) 2) (spat X) σ z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
      have q2 : (Zr (sunHaar 2) (trS (shA e) 2) (spat X) (update σ b u) z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p2.ne'
      have q3 := ne0 z hz σ
      simp only [hZ] at q3 ⊢
      push_cast
      field_simp
    have n1 : ‖DD (sunHaar 2) (trS (shA e) 2) z (spat X) (update σ b u) / DD (sunHaar 2) (trS (shA e) 2) z (spat X) σ‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (a1 σ))]
      have := norm_le_norm_add_norm_sub' (DD (sunHaar 2) (trS (shA e) 2) z (spat X) (update σ b u)) (DD (sunHaar 2) (trS (shA e) 2) z (spat X) σ)
      nlinarith [norm_nonneg (DD (sunHaar 2) (trS (shA e) 2) z (spat X) σ)]
    have n2 : ‖((Zr (sunHaar 2) (trS (shA e) 2) (spat X) (update σ b u) z.re / Zr (sunHaar 2) (trS (shA e) 2) (spat X) σ z.re : ℝ) : ℂ)‖ ≤ Real.exp 12 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_pos p2 p1).le, div_le_iff₀ p1]
      refine t2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) p1.le)
      push_cast; linarith
    calc ‖F z‖ ≤ ‖Z (update σ b u) z / Z σ z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp 12 + 1 := by
          rw [e1, norm_mul, norm_one]
          exact add_le_add (mul_le_mul n1 n2 (norm_nonneg _) two_pos.le) le_rfl
  set ε := Real.exp 12 * mixC * rateK ^ n with hε
  have ε0 : 0 ≤ ε := by have := mixC_pos; have := rateK_pos; positivity
  have hreal : ∀ t : ℝ, c - r ≤ t → t ≤ c + r → ‖F t‖ ≤ min ε bigM := fun t h1 h2 => by
    refine le_min ?_ (bF t ?_)
    · have h3 := time_real hT (β := t) (by linarith) (by linarith) σ b.1 u hn hnT
      rw [← hb0] at h3
      have e1 : F t = ((Zt e 2 (update σ b u) t / Zt e 2 σ t - 1 : ℝ) : ℂ) := by
        simp only [hF, hZ]
        rw [Zf_real, Zf_real]; push_cast; rfl
      rw [e1, Complex.norm_real]; exact h3
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  have key := off_axis hr dF bF (le_min ε0 hM0.le) (min_le_right _ _) hM0 hreal hy
  have hz : (c + y * Complex.I : ℂ) ∈ Metric.ball (c : ℂ) (2 * r) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
  have key2 : ‖F (c + y * Complex.I)‖ ≤ ε ^ (1 / 2 : ℝ) * bigM ^ (1 / 2 : ℝ) :=
    key.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_min ε0 hM0.le) (min_le_left _ _) (by norm_num)) (Real.rpow_nonneg hM0.le _))
  have e2 : Z (update σ b u) (c + y * Complex.I) - Z σ (c + y * Complex.I) = F (c + y * Complex.I) * Z σ (c + y * Complex.I) := by
    simp only [hF]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne0 _ hz σ)]
  show ‖Z (update σ b u) _ - Z σ _‖ ≤ _
  rw [e2, norm_mul]
  exact mul_le_mul_of_nonneg_right key2 (norm_nonneg _)

/-- **No zero on a torus whose volume the time links do not outweigh.** -/
theorem no_zero_torus {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T : ℕ} (hT : Tor X e T) {θ δ : ℝ} (θ0 : 0 < θ) (θ1 : θ < 1)
    (hA : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 11 / 25 → |z.im| ≤ δ → (∀ σ, DD (sunHaar 2) (trS (shA e) 2) z (spat X) σ ≠ 0) ∧ Turn (sunHaar 2) (trS (shA e) 2) z θ (spat X))
    {r c y : ℝ} (hr : 0 < r) (hrδ : 2 * r ≤ δ) (hc1 : 2 * r ≤ c) (hc2 : c + 2 * r ≤ 11 / 25) (hy : |y| ≤ r / 2) {n : ℕ} (hn : 1 ≤ n) (hnT : 2 * n + 1 < T)
    (hV : Fintype.card X * ((Real.exp 12 * mixC * rateK ^ n) ^ (1 / 2 : ℝ) * bigM ^ (1 / 2 : ℝ)) ≤ 1 / 4) : siteZc 2 (shA e) (c + y * Complex.I) ≠ 0 := by
  have act := act_trS (e := e) 2
  set z : ℂ := c + y * Complex.I with hz
  set D : (X × Fin 4 → SUN 2) → ℂ := fun σ => Zf (sunHaar 2) (trS (shA e) 2) (spat X) σ z with hD
  set ε := (Real.exp 12 * mixC * rateK ^ n) ^ (1 / 2 : ℝ) * bigM ^ (1 / 2 : ℝ) with hε
  have ε0 : 0 ≤ ε := by have := mixC_pos; have := rateK_pos; have := bigM_pos; positivity
  set Tm : Finset (X × Fin 4) := (spat X)ᶜ with hTm
  have cT : (Tm.card : ℝ) ≤ Fintype.card X := by
    have : Tm.card ≤ (univ : Finset X).card := card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) fun p hp q hq h => by
      have h0 : ∀ {p : X × Fin 4}, p ∈ Tm → p.2 = 0 := fun {p} hp => by
        by_contra h; exact (mem_compl.1 hp) (mem_filter.2 ⟨mem_univ _, h⟩)
      exact Prod.ext h ((h0 (mem_coe.1 hp)).trans (h0 (mem_coe.1 hq)).symm)
    rw [card_univ] at this
    exact_mod_cast this
  have hTε : Tm.card * ε ≤ 1 / 4 := (mul_le_mul_of_nonneg_right cT ε0).trans hV
  set σ₀ : X × Fin 4 → SUN 2 := fun _ => 1
  have hre : z.re = c := by simp [hz]
  have him : z.im = y := by simp [hz]
  have hD0 : D σ₀ ≠ 0 := fun h => by
    refine (hA z (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [him]; linarith)).1 σ₀ ?_
    unfold DD
    rw [show Zf (sunHaar 2) (trS (shA e) 2) (spat X) σ₀ z = 0 from h, zero_div]
  have near : ∀ η, ‖D η - D σ₀‖ ≤ 1 / 2 * ‖D σ₀‖ := fun η => by
    have h1 := many (D := D) ε0 (T := Tm) (fun σ b hb u => time_complex hT θ0 θ1 hA hr hrδ hc1 hc2 hy hn hnT σ b (mem_compl.1 hb) u) (by linarith) σ₀ η
    have h2 : D (ov Tm σ₀ η) = D η := by
      simp only [hD]
      unfold Zf
      have : ∀ ω, ov (spat X) (ov Tm σ₀ η) ω = ov (spat X) η ω := fun ω => ov_congr (fun i hi => by unfold ov; rw [if_pos (mem_compl.2 hi)]) ω
      simp only [this]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  -- the whole integral, the time links last
  have cD : Continuous D := cont_Zf (sunHaar 2) act (spat X) z
  have hall : ZZ (sunHaar 2) z (trS (shA e) 2) = ∫ η, D η ∂pr (sunHaar 2) (X × Fin 4) := by
    have h1 := tower (sunHaar 2) (J' := spat X) (J := univ) (subset_univ _) σ₀ (F := fun ω => Complex.exp (z * Sf (trS (shA e) 2) ω)) ((continuous_const.mul (Complex.continuous_ofReal.comp (cont_Sf act))).cexp)
    have h2 : ∀ ω, ov (univ : Finset (X × Fin 4)) σ₀ ω = ω := fun ω => by funext i; simp [ov]
    simp only [h2] at h1
    refine Eq.trans ?_ h1
    unfold ZZ RH.GapStrip.wt Sf
    congr 1; funext ω; push_cast; rfl
  have hne : ZZ (sunHaar 2) z (trS (shA e) 2) ≠ 0 := fun h0 => by
    rw [hall] at h0
    have h1 : ‖∫ η, (D η - D σ₀) ∂pr (sunHaar 2) (X × Fin 4)‖ ≤ 1 / 2 * ‖D σ₀‖ := by
      have := norm_integral_le_of_norm_le_const (μ := pr (sunHaar 2) (X × Fin 4)) (f := fun η => D η - D σ₀) (Filter.Eventually.of_forall near)
      simpa using this
    rw [integral_sub (intC (sunHaar 2) cD) (integrable_const _), h0, integral_const, probReal_univ, one_smul, zero_sub, norm_neg] at h1
    have := norm_pos_iff.2 hD0
    linarith
  rw [siteZc_eq_ZZ]
  exact mul_ne_zero (Complex.exp_ne_zero _) hne

/-! ## The boxes -/

section box

theorem one_zsmul_iff {n : ℕ} [NeZero n] (c : ℤ) : c • (1 : Fin n) = 0 ↔ (n : ℤ) ∣ c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h : addOrderOf (1 : Fin (m + 1)) = m + 1 := ZMod.addOrderOf_one (m + 1)
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, h]

theorem fin_gen {n : ℕ} [NeZero n] (x : Fin n) : ∃ c : ℤ, x = c • (1 : Fin n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine ⟨(x.val : ℤ), ?_⟩
  have h : ((x.val : ℤ)) • (1 : ZMod (m + 1)) = (x : ZMod (m + 1)) := by
    rw [zsmul_one, Int.cast_natCast]; exact ZMod.natCast_zmod_val (n := m + 1) x
  exact h.symm

theorem rot_eq {n : ℕ} [NeZero n] (x : Fin n) : finRotate n x = x + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact finRotate_apply x

variable (t a b c : ℕ) [NeZero t] [NeZero a] [NeZero b] [NeZero c]

/-- The four steps of the box. -/
def eB : Fin 4 → Fin t × Fin a × Fin b × Fin c := ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

theorem boxSh_eq : boxSh t a b c = shA (eB t a b c) := by
  funext μ x
  obtain ⟨x0, x1, x2, x3⟩ := x
  fin_cases μ
  · show (finRotate t x0, x1, x2, x3) = (x0, x1, x2, x3) + (1, 0, 0, 0)
    rw [rot_eq]; simp
  · show (x0, finRotate a x1, x2, x3) = (x0, x1, x2, x3) + (0, 1, 0, 0)
    rw [rot_eq]; simp
  · show (x0, x1, finRotate b x2, x3) = (x0, x1, x2, x3) + (0, 0, 1, 0)
    rw [rot_eq]; simp
  · show (x0, x1, x2, finRotate c x3) = (x0, x1, x2, x3) + (0, 0, 0, 1)
    rw [rot_eq]; simp

theorem sum_eB (k : Fin 4 → ℤ) : ∑ μ, k μ • eB t a b c μ = (k 0 • 1, k 1 • 1, k 2 • 1, k 3 • 1) := by
  rw [Fin.sum_univ_four]
  simp [eB]

theorem tor_box (ht : 3 ≤ t) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) : Tor (Fin t × Fin a × Fin b × Fin c) (eB t a b c) t where
  indep k hk h := by
    rw [sum_eB] at h
    simp only [Prod.mk_eq_zero, one_zsmul_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have z : ∀ {n : ℕ} {j : ℤ}, 3 ≤ n → |j| ≤ 2 → (n : ℤ) ∣ j → j = 0 := fun {n j} hn hj hd => by
      have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
      exact Int.eq_zero_of_abs_lt_dvd hd (by linarith)
    funext μ
    fin_cases μ
    · exact z ht (hk 0) h0
    · exact z ha (hk 1) h1
    · exact z hb (hk 2) h2
    · exact z hc (hk 3) h3
  gen x := by
    obtain ⟨x0, x1, x2, x3⟩ := x
    obtain ⟨c0, h0⟩ := fin_gen x0
    obtain ⟨c1, h1⟩ := fin_gen x1
    obtain ⟨c2, h2⟩ := fin_gen x2
    obtain ⟨c3, h3⟩ := fin_gen x3
    refine ⟨![c0, c1, c2, c3], ?_⟩
    rw [sum_eB]
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
  per k h := by
    rw [sum_eB] at h
    simp only [Prod.mk_eq_zero, one_zsmul_iff] at h
    exact h.1

end box

/-! ## The strip -/

/-- **The gap gives the strip**: no zeros of the `SU(2)` boxes near the real couplings up to every `B < 11/25`, one width for all large boxes, with no hypothesis. -/
theorem noZeros_su2 {B : ℝ} (hB : B < 11 / 25) : ∃ δ : ℝ, 0 < δ ∧ NoZeros 2 (-(1 / 20)) B δ := by
  obtain ⟨δ₁, d1, base⟩ := noZeros_base (B := 1 / 20) (by norm_num) (by norm_num)
  obtain ⟨a₁, base⟩ := base 2
  obtain ⟨θ, δ, θ0, θ1, δ0, reg⟩ := region_strip
  set r := min (δ / 2) (min (1 / 40) ((11 / 25 - B) / 2)) with hr
  have r0 : 0 < r := lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  have r1 : 2 * r ≤ δ := by linarith [min_le_left (δ / 2) (min (1 / 40) ((11 / 25 - B) / 2))]
  have r2 : r ≤ 1 / 40 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ (11 / 25 - B) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the volume against the time links
  have hκ := rateK_pos
  have hC := mixC_pos
  have hM := bigM_pos
  set K := (Real.exp 12 * mixC) ^ (1 / 2 : ℝ) * bigM ^ (1 / 2 : ℝ) with hK
  have K0 : 0 < K := by positivity
  set ρ := rateK ^ (1 / 2 : ℝ) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ < 1 := Real.rpow_lt_one hκ.le rateK_lt (by norm_num)
  have share : ∀ n : ℕ, (Real.exp 12 * mixC * rateK ^ n) ^ (1 / 2 : ℝ) * bigM ^ (1 / 2 : ℝ) = K * ρ ^ n := fun n => by
    rw [Real.mul_rpow (by positivity) (by positivity), hK, hρ, ← Real.rpow_natCast (rateK ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hκ.le, ← Real.rpow_natCast rateK n, ← Real.rpow_mul hκ.le, mul_comm (n : ℝ)]
    ring
  have lim : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 4 * ρ ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by rw [abs_of_pos ρ0]; exact ρ1)).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (lim.eventually (gt_mem_nhds (show (0 : ℝ) < ρ / (4 * 4096 * K) by positivity)))
  have vol : ∀ a : ℕ, 4 * n₀ ≤ a → 16 * (a : ℝ) ^ 4 * (K * ρ ^ (a / 4)) ≤ 1 / 4 := fun a ha => by
    set n := a / 4 with hn
    have h1 := (hn₀ n (by omega)).le
    have h2 : (a : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ 4 * (n + 1))
    rw [le_div_iff₀ (by positivity), pow_succ ρ n] at h1
    have h3 : ((n + 1 : ℕ) : ℝ) ^ 4 * ρ ^ n * (4 * 4096 * K) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ ρ0
      rw [one_mul]; linarith
    calc 16 * (a : ℝ) ^ 4 * (K * ρ ^ n) ≤ 16 * (4 * ((n + 1 : ℕ) : ℝ)) ^ 4 * (K * ρ ^ n) := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) ^ 4 * ρ ^ n * (4 * 4096 * K) / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  refine ⟨min δ₁ (r / 2), lt_min d1 (by positivity), max a₁ (4 * n₀ + 4), fun a ha z z1 z2 z3 => ?_⟩
  have ha1 : a₁ ≤ a := (le_max_left _ _).trans ha
  have ha2 : 4 * n₀ + 4 ≤ a := (le_max_right _ _).trans ha
  rcases le_total z.re (1 / 20) with h | h
  · exact base a ha1 z z1 h (z3.trans_le (min_le_left _ _))
  have : NeZero a := ⟨by omega⟩
  have : NeZero (2 * a) := ⟨by omega⟩
  have hz : z = (z.re : ℂ) + z.im * Complex.I := (Complex.re_add_im z).symm
  have hy : |z.im| ≤ r / 2 := (z3.trans_le (min_le_right _ _)).le
  have hv := vol a (by omega)
  have ρn : 0 ≤ K * ρ ^ (a / 4) := by positivity
  constructor
  · unfold boxZc
    rw [boxSh_eq, hz]
    refine no_zero_torus (tor_box a (2 * a) (2 * a) (2 * a) (by omega) (by omega) (by omega) (by omega)) θ0 θ1 (reg _ _ _ (tor_box a (2 * a) (2 * a) (2 * a) (by omega) (by omega) (by omega) (by omega))) r0 r1 (by linarith) (by linarith) hy (n := a / 4) (by omega) (by omega) ?_
    rw [share]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ρn) hv
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) a) 4]
  · unfold boxZc
    rw [boxSh_eq, hz]
    refine no_zero_torus (tor_box (2 * a) (2 * a) (2 * a) (2 * a) (by omega) (by omega) (by omega) (by omega)) θ0 θ1 (reg _ _ _ (tor_box (2 * a) (2 * a) (2 * a) (2 * a) (by omega) (by omega) (by omega) (by omega))) r0 r1 (by linarith) (by linarith) hy (n := a / 4) (by omega) (by omega) ?_
    rw [share]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ρn) hv
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact le_of_eq (by ring)

end RH.GapToStrip

end

#print axioms RH.GapToStrip.region_strip
#print axioms RH.GapToStrip.no_zero_torus
#print axioms RH.GapToStrip.noZeros_su2
