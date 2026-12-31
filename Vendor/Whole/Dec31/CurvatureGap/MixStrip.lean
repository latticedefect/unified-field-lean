import Vendor.Whole.Dec29.GapToStrip.Strip
import Vendor.Whole.Dec31.CurvatureGap.Mix

/-!
# No zeros near the real couplings for every `SU(N)`, up to every `B < N²/40`

`GapToStrip/Strip.lean` goes from the mixing of `SU(2)` to a strip without zeros of the boxes' partition functions. It uses `SU(2)` only
through `mix_su2`, its constants `mixC`, `rateK` and the end `11/25` of the range. Here the same steps are written for any `N` and any
mixing `MixTo N B₀ C κ` (`Mix.lean`), `κ < 1`.

* `strip_of_mixTo` (`region_strip`): with all time links held, the region of the spatial links has no zero at `0 ≤ Re β ≤ B₀`,
  `|Im β| ≤ δ`, and one held link changes the ratio to the real coupling by at most the share `θ`. One `θ`, one `δ`, for every torus.
* `time_real_of_mix`, `time_complex_of_mix` (`time_real`, `time_complex`): a time link changes the partition function by a share that falls
  exponentially with the period in time, at a real coupling and then off the axis.
* `no_zero_of_mix` (`no_zero_torus`): so a torus whose volume times that share is below `1/4` has no zero there.
* **`noZeros_of_mixTo`**: `MixTo N B₀ C κ` with `κ < 1` gives, for every `B < B₀`, a `δ > 0` with `NoZeros N (−1/20) B δ`.
* **`noZeros_curvature`**: for every `N ≥ 1` and every `B < N²/40`, with no hypothesis (`mix_curvature`).
* `noZeros_ranges`: `SU(2)` to `11/25` (`noZeros_su2`), `SU(3)` to `9/40`, `SU(N ≥ 4)` to `N²/40`.

Reused by name: `strip_of_mix`, `forget`, `carry_link`, `off_axis`, `many`, `differentiable_Zf`, `tor_box`, and near `0` `noZeros_base`.

**What it does not say.** `δ` depends on `N` and on `B` and is not computed; nothing is said at `Re β ≥ N²/40`. The hypothesis of the general step is
mixing in every region with every boundary, not the gap of the torus alone.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Function Finset RH.GapToStrip RH.GapStrip RH.OneBox RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge RH.ZeroFree

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## One radius, one angle, one width -/

/-- What the strip needs of a coupling: no zero in the region of the spatial links, and a share for each held link. -/
def StripTo (N : ℕ) {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] (e : Fin 4 → X) (B₀ θ δ : ℝ) : Prop :=
  ∀ z : ℂ, 0 ≤ z.re → z.re ≤ B₀ → |z.im| ≤ δ → (∀ σ, DD (sunHaar N) (trS (shA e) N) z (spat X) σ ≠ 0) ∧ Turn (sunHaar N) (trS (shA e) N) z θ (spat X)

/-- **The strip of the spatial links from the mixing**: the constants are the same for every torus. -/
theorem strip_of_mixTo {N : ℕ} {B₀ C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hκ1 : κ < 1) (hM : MixTo N B₀ C κ) : ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧
    ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X] (e : Fin 4 → X) (T : ℕ), Tor X e T → StripTo N e B₀ θ δ := by
  -- the radius: the number of links within `R` against `κ^R`
  have h1 : Filter.Tendsto (fun R : ℕ => ((R + 1 : ℕ) : ℝ) ^ 4 * κ ^ (R + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by rw [abs_of_pos hκ]; exact hκ1)).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨R₀, hR₀⟩ := (h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (16 * 324 * C) by positivity))).exists
  set R := R₀ + 1 with hR
  set M : ℕ := 4 * (2 * R + 1) ^ 4 with hMd
  have hM1 : (1 : ℝ) ≤ M := by
    have : 1 ≤ M := by rw [hMd]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hR2 : 16 * (M : ℝ) * C * κ ^ R ≤ 1 := by
    have a1 : (M : ℝ) ≤ 324 * (R : ℝ) ^ 4 := by
      have : (2 * (R : ℝ) + 1) ≤ 3 * R := by
        have : (1 : ℝ) ≤ R := by rw [hR]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) R₀]
        linarith
      calc (M : ℝ) = 4 * (2 * (R : ℝ) + 1) ^ 4 := by rw [hMd]; push_cast; ring
        _ ≤ 4 * (3 * (R : ℝ)) ^ 4 := by gcongr
        _ = _ := by ring
    have a2 : (R : ℝ) ^ 4 * κ ^ R * (16 * 324 * C) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact hR₀.le
    have a3 : 0 ≤ C * κ ^ R := by positivity
    calc 16 * (M : ℝ) * C * κ ^ R = 16 * ((M : ℝ) * (C * κ ^ R)) := by ring
      _ ≤ 16 * (324 * (R : ℝ) ^ 4 * (C * κ ^ R)) := by gcongr
      _ = (R : ℝ) ^ 4 * κ ^ R * (16 * 324 * C) := by ring
      _ ≤ 1 := a2
  set θ : ℝ := 1 / (8 * M) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]; linarith
  refine ⟨θ, θ / (32 * 6 * M), θ0, θ1, by positivity, fun X _ _ _ e T hT z z1 z2 z3 => ?_⟩
  have h3 : 32 * ((6 : ℕ) : ℝ) * M * |z.im| ≤ θ := by
    have := mul_le_mul_of_nonneg_left z3 (show (0 : ℝ) ≤ 32 * 6 * M by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    push_cast; exact this
  exact strip_of_mix (sunHaar N) (act_trS (e := e) N) (Λ := spat X) (t := GapToStrip.far e) (β := z) (C := C) (κ := κ) (θ := θ) (R := R) (N := M) (d := 6)
    hC.le hκ.le (hM X e T hT _ z1 z2) far_self (fun p a ha j hj => far_one hT p ha hj) (fun a p i hi j hj => far_step hT a p hi hj)
    (card_through (shA e) fun μ => shA_injective μ) (by omega) (fun a => card_far hT a R) hR2 θ0.le
    (by rw [hθ, mul_one_div, div_self (by positivity)]) h3 θ1 (spat X) Subset.rfl

/-! ## The time links -/

/-- The share of a time link at a real coupling. -/
def shareT (B₀ C κ : ℝ) (n : ℕ) : ℝ := Real.exp (12 * B₀) * C * κ ^ n

/-- The bound on the ratio. -/
def bigE (B₀ : ℝ) : ℝ := 2 * Real.exp (12 * B₀) + 1

theorem bigE_pos (B₀ : ℝ) : 0 < bigE B₀ := by unfold bigE; positivity

theorem shareT_nonneg {B₀ C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (n : ℕ) : 0 ≤ shareT B₀ C κ n := by unfold shareT; positivity

section torus

variable {N : ℕ} {B₀ C κ : ℝ} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T : ℕ}

/-- **A time link hardly changes the partition function at a real coupling.** -/
theorem time_real_of_mix (hC : 0 < C) (hκ : 0 < κ) (hM : MixTo N B₀ C κ) (hT : Tor X e T) {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ B₀)
    (σ : X × Fin 4 → SUN N) (y : X) (u : SUN N) {n : ℕ} (hn : 1 ≤ n) (hnT : 2 * n + 1 < T) :
    |Zt e N (update σ (y, 0) u) β / Zt e N σ β - 1| ≤ shareT B₀ C κ n := by
  set y₀ := y - ((n + 1 : ℕ) : ℤ) • e 0 with hy₀
  have hby : (y, (0 : Fin 4)) = tl e y₀ (n + 1) := by simp only [tl, hy₀, sub_add_cancel]
  obtain ⟨g', hg'⟩ := carry_link (N := N) hT y₀ β (n + 1) (by omega) (by omega) σ (u * (σ (tl e y₀ (n + 1)))⁻¹)
  have hub : u * (σ (tl e y₀ (n + 1)))⁻¹ * σ (tl e y₀ (n + 1)) = u := by group
  rw [hub] at hg'
  have hfar : n < GapToStrip.far e (tl e y₀ 0) (tl e y₀ (n + 1)) := far_time hT (m := n + 1) (by simp [tl]) (by omega) (by omega)
  have key := forget (sunHaar N) (act_trS (e := e) N) (Λ := spat X) (J := spat X) Subset.rfl (t := GapToStrip.far e) (x := β) hβ
    (hM X e T hT β hβ hβ2) (d := 6) (card_through (shA e) fun μ => shA_injective μ)
    (fun a p i hi j hj => far_step hT a p hi hj) (a := tl e y₀ 0) (b := tl e y₀ (n + 1)) (fun h => (mem_filter.1 h).2 rfl)
    (fun h => (mem_filter.1 h).2 rfl) hn hfar u σ (g' := g') hg'
  rw [hby]
  have h0 : 0 ≤ C * κ ^ n := by positivity
  have h1 : Real.exp (2 * ((6 : ℕ) : ℝ) * β) ≤ Real.exp (12 * B₀) := Real.exp_le_exp.2 (by push_cast; linarith)
  exact key.trans ((mul_le_mul_of_nonneg_right h1 h0).trans_eq (mul_assoc _ _ _).symm)

/-- **A time link at a complex coupling.** -/
theorem time_complex_of_mix (hC : 0 < C) (hκ : 0 < κ) (hM : MixTo N B₀ C κ) (hT : Tor X e T) {θ δ : ℝ} (θ1 : θ < 1) (hA : StripTo N e B₀ θ δ)
    {r c y : ℝ} (hr : 0 < r) (hrδ : 2 * r ≤ δ) (hc1 : 2 * r ≤ c) (hc2 : c + 2 * r ≤ B₀) (hy : |y| ≤ r / 2) {n : ℕ} (hn : 1 ≤ n)
    (hnT : 2 * n + 1 < T) (σ : X × Fin 4 → SUN N) (b : X × Fin 4) (hb : b ∉ spat X) (u : SUN N) :
    ‖Zf (sunHaar N) (trS (shA e) N) (spat X) (update σ b u) (c + y * Complex.I) - Zf (sunHaar N) (trS (shA e) N) (spat X) σ (c + y * Complex.I)‖ ≤
      shareT B₀ C κ n ^ (1 / 2 : ℝ) * bigE B₀ ^ (1 / 2 : ℝ) * ‖Zf (sunHaar N) (trS (shA e) N) (spat X) σ (c + y * Complex.I)‖ := by
  have act := act_trS (e := e) N
  set Z := fun σ z => Zf (sunHaar N) (trS (shA e) N) (spat X) σ z with hZ
  have hM0 := bigE_pos B₀
  have reg : ∀ z ∈ Metric.ball (c : ℂ) (2 * r), 0 ≤ z.re ∧ z.re ≤ B₀ ∧ |z.im| ≤ δ := fun z hz => by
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
    rw [show Zf (sunHaar N) (trS (shA e) N) (spat X) σ z = 0 from h, zero_div]
  have hb0 : b = (b.1, 0) := by
    have : b.2 = 0 := by by_contra h; exact hb (mem_filter.2 ⟨mem_univ _, h⟩)
    exact Prod.ext rfl this
  set F : ℂ → ℂ := fun z => Z (update σ b u) z / Z σ z - 1 with hF
  have dF : DifferentiableOn ℂ F (Metric.ball (c : ℂ) (2 * r)) := fun z hz =>
    (((differentiable_Zf (sunHaar N) act (spat X) (update σ b u) z).div (differentiable_Zf (sunHaar N) act (spat X) σ z) (ne0 z hz σ)).sub_const 1).differentiableWithinAt
  have bF : ∀ z ∈ Metric.ball (c : ℂ) (2 * r), ‖F z‖ ≤ bigE B₀ := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := reg z hz
    obtain ⟨a1, a2⟩ := hA z h1 h2 h3
    have t1 := a2 σ b u hb
    have p1 := Zr_pos (sunHaar N) act (spat X) σ z.re
    have p2 := Zr_pos (sunHaar N) act (spat X) (update σ b u) z.re
    have t2 := Zr_turn (sunHaar N) act (card_through (shA e) fun μ => shA_injective μ) hb σ u h1
    have e1 : Z (update σ b u) z / Z σ z = DD (sunHaar N) (trS (shA e) N) z (spat X) (update σ b u) / DD (sunHaar N) (trS (shA e) N) z (spat X) σ *
        ((Zr (sunHaar N) (trS (shA e) N) (spat X) (update σ b u) z.re / Zr (sunHaar N) (trS (shA e) N) (spat X) σ z.re : ℝ) : ℂ) := by
      unfold DD
      have q1 : (Zr (sunHaar N) (trS (shA e) N) (spat X) σ z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
      have q2 : (Zr (sunHaar N) (trS (shA e) N) (spat X) (update σ b u) z.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p2.ne'
      have q3 := ne0 z hz σ
      simp only [hZ] at q3 ⊢
      push_cast
      field_simp
    have n1 : ‖DD (sunHaar N) (trS (shA e) N) z (spat X) (update σ b u) / DD (sunHaar N) (trS (shA e) N) z (spat X) σ‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (a1 σ))]
      have := norm_le_norm_add_norm_sub' (DD (sunHaar N) (trS (shA e) N) z (spat X) (update σ b u)) (DD (sunHaar N) (trS (shA e) N) z (spat X) σ)
      nlinarith [norm_nonneg (DD (sunHaar N) (trS (shA e) N) z (spat X) σ)]
    have n2 : ‖((Zr (sunHaar N) (trS (shA e) N) (spat X) (update σ b u) z.re / Zr (sunHaar N) (trS (shA e) N) (spat X) σ z.re : ℝ) : ℂ)‖ ≤ Real.exp (12 * B₀) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_pos p2 p1).le, div_le_iff₀ p1]
      refine t2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) p1.le)
      push_cast; linarith
    calc ‖F z‖ ≤ ‖Z (update σ b u) z / Z σ z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp (12 * B₀) + 1 := by
          rw [e1, norm_mul, norm_one]
          exact add_le_add (mul_le_mul n1 n2 (norm_nonneg _) two_pos.le) le_rfl
  set ε := shareT B₀ C κ n with hε
  have ε0 : 0 ≤ ε := shareT_nonneg hC hκ n
  have hreal : ∀ t : ℝ, c - r ≤ t → t ≤ c + r → ‖F t‖ ≤ min ε (bigE B₀) := fun t h1 h2 => by
    refine le_min ?_ (bF t ?_)
    · have h3 := time_real_of_mix hC hκ hM hT (β := t) (by linarith) (by linarith) σ b.1 u hn hnT
      rw [← hb0] at h3
      have e1 : F t = ((Zt e N (update σ b u) t / Zt e N σ t - 1 : ℝ) : ℂ) := by
        simp only [hF, hZ]
        rw [Zf_real, Zf_real]; push_cast; rfl
      rw [e1, Complex.norm_real]; exact h3
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  have key := off_axis hr dF bF (le_min ε0 hM0.le) (min_le_right _ _) hM0 hreal hy
  have hz : (c + y * Complex.I : ℂ) ∈ Metric.ball (c : ℂ) (2 * r) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
  have key2 : ‖F (c + y * Complex.I)‖ ≤ ε ^ (1 / 2 : ℝ) * bigE B₀ ^ (1 / 2 : ℝ) :=
    key.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_min ε0 hM0.le) (min_le_left _ _) (by norm_num)) (Real.rpow_nonneg hM0.le _))
  have e2 : Z (update σ b u) (c + y * Complex.I) - Z σ (c + y * Complex.I) = F (c + y * Complex.I) * Z σ (c + y * Complex.I) := by
    simp only [hF]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne0 _ hz σ)]
  show ‖Z (update σ b u) _ - Z σ _‖ ≤ _
  rw [e2, norm_mul]
  exact mul_le_mul_of_nonneg_right key2 (norm_nonneg _)

/-- **No zero on a torus whose volume the time links do not outweigh.** -/
theorem no_zero_of_mix (hC : 0 < C) (hκ : 0 < κ) (hM : MixTo N B₀ C κ) (hT : Tor X e T) {θ δ : ℝ} (θ1 : θ < 1) (hA : StripTo N e B₀ θ δ)
    {r c y : ℝ} (hr : 0 < r) (hrδ : 2 * r ≤ δ) (hc1 : 2 * r ≤ c) (hc2 : c + 2 * r ≤ B₀) (hy : |y| ≤ r / 2) {n : ℕ} (hn : 1 ≤ n)
    (hnT : 2 * n + 1 < T) (hV : Fintype.card X * (shareT B₀ C κ n ^ (1 / 2 : ℝ) * bigE B₀ ^ (1 / 2 : ℝ)) ≤ 1 / 4) :
    siteZc N (shA e) (c + y * Complex.I) ≠ 0 := by
  have act := act_trS (e := e) N
  set z : ℂ := c + y * Complex.I with hz
  set D : (X × Fin 4 → SUN N) → ℂ := fun σ => Zf (sunHaar N) (trS (shA e) N) (spat X) σ z with hD
  set ε := shareT B₀ C κ n ^ (1 / 2 : ℝ) * bigE B₀ ^ (1 / 2 : ℝ) with hε
  have ε0 : 0 ≤ ε := mul_nonneg (Real.rpow_nonneg (shareT_nonneg hC hκ n) _) (Real.rpow_nonneg (bigE_pos B₀).le _)
  set Tm : Finset (X × Fin 4) := (spat X)ᶜ with hTm
  have cT : (Tm.card : ℝ) ≤ Fintype.card X := by
    have : Tm.card ≤ (univ : Finset X).card := card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) fun p hp q hq h => by
      have h0 : ∀ {p : X × Fin 4}, p ∈ Tm → p.2 = 0 := fun {p} hp => by
        by_contra h; exact (mem_compl.1 hp) (mem_filter.2 ⟨mem_univ _, h⟩)
      exact Prod.ext h ((h0 (mem_coe.1 hp)).trans (h0 (mem_coe.1 hq)).symm)
    rw [card_univ] at this
    exact_mod_cast this
  have hTε : Tm.card * ε ≤ 1 / 4 := (mul_le_mul_of_nonneg_right cT ε0).trans hV
  set σ₀ : X × Fin 4 → SUN N := fun _ => 1
  have hre : z.re = c := by simp [hz]
  have him : z.im = y := by simp [hz]
  have hD0 : D σ₀ ≠ 0 := fun h => by
    refine (hA z (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [him]; linarith)).1 σ₀ ?_
    unfold DD
    rw [show Zf (sunHaar N) (trS (shA e) N) (spat X) σ₀ z = 0 from h, zero_div]
  have near : ∀ η, ‖D η - D σ₀‖ ≤ 1 / 2 * ‖D σ₀‖ := fun η => by
    have h1 := many (D := D) ε0 (T := Tm) (fun σ b hb u => time_complex_of_mix hC hκ hM hT θ1 hA hr hrδ hc1 hc2 hy hn hnT σ b (mem_compl.1 hb) u)
      (by linarith) σ₀ η
    have h2 : D (ov Tm σ₀ η) = D η := by
      simp only [hD]
      unfold Zf
      have : ∀ ω, ov (spat X) (ov Tm σ₀ η) ω = ov (spat X) η ω := fun ω => ov_congr (fun i hi => by unfold ov; rw [if_pos (mem_compl.2 hi)]) ω
      simp only [this]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  -- the whole integral, the time links last
  have cD : Continuous D := cont_Zf (sunHaar N) act (spat X) z
  have hall : ZZ (sunHaar N) z (trS (shA e) N) = ∫ η, D η ∂(RH.PatchGap.pr (sunHaar N) (X × Fin 4)) := by
    have h1 := tower (sunHaar N) (J' := spat X) (J := univ) (subset_univ _) σ₀ (F := fun ω => Complex.exp (z * Sf (trS (shA e) N) ω))
      ((continuous_const.mul (Complex.continuous_ofReal.comp (cont_Sf act))).cexp)
    have h2 : ∀ ω, ov (univ : Finset (X × Fin 4)) σ₀ ω = ω := fun ω => by funext i; simp [ov]
    simp only [h2] at h1
    refine Eq.trans ?_ h1
    unfold ZZ RH.GapStrip.wt Sf
    congr 1; funext ω; push_cast; rfl
  have hne : ZZ (sunHaar N) z (trS (shA e) N) ≠ 0 := fun h0 => by
    rw [hall] at h0
    have h1 : ‖∫ η, (D η - D σ₀) ∂(RH.PatchGap.pr (sunHaar N) (X × Fin 4))‖ ≤ 1 / 2 * ‖D σ₀‖ := by
      have := norm_integral_le_of_norm_le_const (μ := RH.PatchGap.pr (sunHaar N) (X × Fin 4)) (f := fun η => D η - D σ₀) (Filter.Eventually.of_forall near)
      simpa using this
    rw [integral_sub (intC (sunHaar N) cD) (integrable_const _), h0, integral_const, probReal_univ, one_smul, zero_sub, norm_neg] at h1
    have := norm_pos_iff.2 hD0
    linarith
  rw [siteZc_eq_ZZ]
  exact mul_ne_zero (Complex.exp_ne_zero _) hne

end torus

/-! ## The strip -/

/-- The volume of the boxes against the share of a time link. -/
theorem volume_share {K ρ : ℝ} (K0 : 0 < K) (ρ0 : 0 < ρ) (ρ1 : ρ < 1) : ∃ n₀ : ℕ, ∀ a : ℕ, 4 * n₀ ≤ a →
    16 * (a : ℝ) ^ 4 * (K * ρ ^ (a / 4)) ≤ 1 / 4 := by
  have lim : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 4 * ρ ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by rw [abs_of_pos ρ0]; exact ρ1)).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (lim.eventually (gt_mem_nhds (show (0 : ℝ) < ρ / (4 * 4096 * K) by positivity)))
  refine ⟨n₀, fun a ha => ?_⟩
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

/-- **Mixing in every region gives the strip**, for any `N`: no zeros of the boxes near the real couplings up to every `B < B₀`. -/
theorem noZeros_of_mixTo {N : ℕ} {B₀ C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hκ1 : κ < 1) (hM : MixTo N B₀ C κ) {B : ℝ} (hB : B < B₀) :
    ∃ δ : ℝ, 0 < δ ∧ NoZeros N (-(1 / 20)) B δ := by
  obtain ⟨δ₁, d1, base⟩ := noZeros_base (B := 1 / 20) (by norm_num) (by norm_num)
  obtain ⟨a₁, base⟩ := base N
  obtain ⟨θ, δ, θ0, θ1, δ0, reg⟩ := strip_of_mixTo hC hκ hκ1 hM
  set r := min (δ / 2) (min (1 / 40) ((B₀ - B) / 2)) with hr
  have r0 : 0 < r := lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  have r1 : 2 * r ≤ δ := by linarith [min_le_left (δ / 2) (min (1 / 40) ((B₀ - B) / 2))]
  have r2 : r ≤ 1 / 40 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ (B₀ - B) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the volume against the time links
  have hE := bigE_pos B₀
  set K := (Real.exp (12 * B₀) * C) ^ (1 / 2 : ℝ) * bigE B₀ ^ (1 / 2 : ℝ) with hK
  have K0 : 0 < K := by positivity
  set ρ := κ ^ (1 / 2 : ℝ) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ < 1 := Real.rpow_lt_one hκ.le hκ1 (by norm_num)
  have share : ∀ n : ℕ, shareT B₀ C κ n ^ (1 / 2 : ℝ) * bigE B₀ ^ (1 / 2 : ℝ) = K * ρ ^ n := fun n => by
    unfold shareT
    rw [Real.mul_rpow (by positivity) (by positivity), hK, hρ, ← Real.rpow_natCast (κ ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hκ.le,
      ← Real.rpow_natCast κ n, ← Real.rpow_mul hκ.le, mul_comm (n : ℝ)]
    ring
  obtain ⟨n₀, vol⟩ := volume_share K0 ρ0 ρ1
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
    have ht := tor_box a (2 * a) (2 * a) (2 * a) (by omega) (by omega) (by omega) (by omega)
    refine no_zero_of_mix hC hκ hM ht θ1 (reg _ _ _ ht) r0 r1 (by linarith) (by linarith) hy (n := a / 4) (by omega) (by omega) ?_
    rw [share]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ρn) hv
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) a) 4]
  · unfold boxZc
    rw [boxSh_eq, hz]
    have ht := tor_box (2 * a) (2 * a) (2 * a) (2 * a) (by omega) (by omega) (by omega) (by omega)
    refine no_zero_of_mix hC hκ hM ht θ1 (reg _ _ _ ht) r0 r1 (by linarith) (by linarith) hy (n := a / 4) (by omega) (by omega) ?_
    rw [share]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ρn) hv
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact le_of_eq (by ring)

/-- **The curvature gives the strip**: for every `SU(N)`, no zeros of the boxes near the real couplings up to every `B < N²/40`, one width for all
large boxes, with no hypothesis. -/
theorem noZeros_curvature {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (hB : B < (N : ℝ) ^ 2 / 40) :
    ∃ δ : ℝ, 0 < δ ∧ RH.ZeroFree.NoZeros N (-(1 / 20)) B δ := by
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 / 40 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨B₀, h1, h2⟩ := exists_between (max_lt hB hN2)
  obtain ⟨C, κ, hC, hκ, hκ1, hM⟩ := mix_curvature hN ((le_max_right _ _).trans h1.le) h2
  exact noZeros_of_mixTo hC hκ hκ1 hM ((le_max_left _ _).trans_lt h1)

/-- **The ranges of the strip**, no hypothesis. -/
theorem noZeros_ranges :
    (∀ B : ℝ, B < 11 / 25 → ∃ δ : ℝ, 0 < δ ∧ NoZeros 2 (-(1 / 20)) B δ) ∧
      (∀ B : ℝ, B < 9 / 40 → ∃ δ : ℝ, 0 < δ ∧ NoZeros 3 (-(1 / 20)) B δ) ∧
      ∀ N : ℕ, 4 ≤ N → ∀ B : ℝ, B < (N : ℝ) ^ 2 / 40 → ∃ δ : ℝ, 0 < δ ∧ NoZeros N (-(1 / 20)) B δ :=
  ⟨fun _ h => noZeros_su2 h, fun _ h => noZeros_curvature (by norm_num) (by norm_num; linarith), fun _ hN _ h => noZeros_curvature (by omega) h⟩

end RH.CurvatureGap

end

#print axioms RH.CurvatureGap.mix_curvature
#print axioms RH.CurvatureGap.noZeros_of_mixTo
#print axioms RH.CurvatureGap.noZeros_curvature
#print axioms RH.CurvatureGap.noZeros_ranges
