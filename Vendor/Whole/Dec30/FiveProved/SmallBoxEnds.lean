import Vendor.Whole.Dec29.YMLight.PatchLocal
import Vendor.Whole.Dec27.PurityStep.PurityStep
import Vendor.Whole.Dec29.PatchWide.Gap
import Vendor.Whole.Dec29.SU3Floor.Centre

/-!
# The one-box inequality for SU(3) to `3/16` and for SU(N) to `N²/48`, from Shen, Zhu and Zhu with both slab ends held

Tom, 2026-12-30: "SmallBox to N²/48. Name Shen–Zhu–Zhu with both slab ends held and prove the one-box inequality for SU(3) and SU(N)".

**What the tree had.** `RH.OneBox.SmallBox N β` (`Vendor/Whole/Dec23/OneBox/OneBox.lean`): some box of side `L₀ ≥ 2` has defect below `1/80`.
It gives the gap (`RH.OneBox.uniformGap_of_smallBox`) and is proved for SU(2) to `11/25` (`RH.PatchWide.smallBox_wide`), for SU(3) to
`3/20` and for SU(N ≥ 4) to `1/6` (`RH.SU3Floor.smallBox_three_twentieths`, `smallBox_sixth`). The route from a forgetting rate to the
box is proved for every `N`: if the first slice of a slab of side `2(n + 1)` is forgotten at the far end at the rate `D`
(`RH.YMLight.EndForget`), then `defW ω n ≤ 24(n + 1)³ · 24 c⁻¹² D` (`RH.YMLight.defW_le_of_forget`), and for Wilson's weight `defW` is
the box defect (`RH.BoxPurity.defW_wilson`). Only the last step, `eventually_defB_small_of_forget`, was written for SU(2); here it is
for every `N`, through `defW`.

**Their mechanism, with both ends held.** Shen, Zhu and Zhu (Comm. Math. Phys. 400 (2023), arXiv:2204.12737) check the Bakry–Émery
condition link by link: the Ricci curvature of SU(N), `N/2` in the metric `Re Tr(XY*)`, beats the Hessian of the action, at most
`8(d − 1)N|β|` because each link lies in at most `2(d − 1)` plaquettes (Lemma 4.1); `K_S > 0` exactly for `|β| < 1/(16(d − 1))`, that
is `β < N²/48` in the tree's normalisation (Assumption 1.1, (1.3); see `PoincareGap.lean`). The log-Sobolev and Poincaré constants
do not depend on the volume (Corollary 4.4), and covariances decay as `c₁ e^{−c_N dist}` with `c₁` independent of the volume
(Corollary 4.11). Holding links fixed only removes Hessian terms, so `K_S` is the same with both end slices of a slab held.
Changing one link `b` of the first slice moves the mean of a function `φ` of links next to the last slice by a covariance of `φ`
with the at most six plaquettes at `b`, so by `|Λ| ℓ C e^{−cn}`; telescoping over the `3L³` links of the first slice (as
`RH.YMLight.slab_forget_poly` does) gives the forgetting rate `C · L³ · e^{−cn}`.

* **`ShenZhuZhuEnds`** (a named statement): for every `N ≥ 2` and `0 ≤ β < N²/48` there are `c > 0` and `C ≥ 0` with
  `EndForget (wilson N hβ) (2(n + 1)) (n + 1) (C · (2(n + 1))³ · e^{−cn})` for every `n ≥ 1`. Part of what is named: the passage from
  their gradient norms to the oscillations `EndForget` uses (through the smoothing of the Bakry–Émery semigroup), and the slab
  `ℤ × (ℤ/L)³` with both ends held in place of their tori.
* `tendsto_poly_exp`: `(n + 1)^k e^{−cn} → 0`.
* **`smallBox_of_forget`**: for every `N`, a forgetting rate `D` of Wilson's weight with `(n + 1)³ D_n → 0` gives `SmallBox N β`
  (the general-`N` form of `eventually_defB_small_of_forget`, through `defW_le_of_forget` and `defW_wilson`).
* **`smallBox_of_szzEnds`**: `SmallBox N β` for `0 ≤ β < N²/48`, under `ShenZhuZhuEnds`.
* **`smallBox_su3_of_szzEnds`**, **`smallBox_ranges_with_szzEnds`**: SU(2) to `11/25` (proved), SU(3) to `3/16`, SU(N ≥ 4) to `N²/48`;
  with `uniformGap_of_smallBox`, the gap on the same ranges by a second route.

**Does it solve? Yes, on a range, under the named statement**: the one-box inequality itself, not only the gap, for SU(3) on
`3/20 < β < 3/16` and SU(N ≥ 4) on `1/6 < β < N²/48`. Not SU(2) (`1/12 < 11/25`), not weak coupling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FiveProved

open Filter Topology RH.HurwitzGauge RH.YMLight

/-- **Shen, Zhu and Zhu with both slab ends held** (a named statement): at every `N ≥ 2` and `0 ≤ β < N²/48`, the first slice of a
slab of side `2(n + 1)` is forgotten at the far end at the rate `C · (2(n + 1))³ · e^{−cn}`. -/
def ShenZhuZhuEnds : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (β : ℝ) (hβ : 0 ≤ β), β < (N : ℝ) ^ 2 / 48 →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      EndForget (wilson N hβ) (2 * (n + 1)) (n + 1) (C * ((2 * (n + 1) : ℕ) : ℝ) ^ 3 * Real.exp (-(c * n)))

/-- A polynomial against an exponential: `(n + 1)^k e^{−cn} → 0`. -/
theorem tendsto_poly_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-(c * n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => c * ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hc
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1).const_mul ((c ^ k)⁻¹ * Real.exp c)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
  simp only [Function.comp, mul_pow]
  have he : Real.exp (-(c * ((n + 1 : ℕ) : ℝ))) = Real.exp (-(c * n)) * Real.exp (-c) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [he]
  have hec : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp
  linear_combination hec

/-- **A forgetting rate faster than the volume gives the one-box inequality**, for every `N`. -/
theorem smallBox_of_forget {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n)
    (hf : ∀ n, 1 ≤ n → EndForget (wilson N hβ) (2 * (n + 1)) (n + 1) (D n))
    (hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 * D n) atTop (𝓝 0)) : RH.OneBox.SmallBox N β := by
  have ht := hlim.const_mul (24 * (24 * ((wilson N hβ).c⁻¹) ^ 12))
  rw [mul_zero] at ht
  obtain ⟨n, hn, hn1⟩ :=
    ((ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 80 by norm_num))).and (eventually_ge_atTop 1)).exists
  refine ⟨n + 1, by omega, ?_⟩
  rw [← RH.BoxPurity.defW_wilson hβ n]
  refine (defW_le_of_forget (wilson N hβ) (hD n) (hf n hn1)).trans_lt (lt_of_eq_of_lt ?_ hn)
  ring

/-- **The one-box inequality for SU(N) on `0 ≤ β < N²/48`**, from Shen, Zhu and Zhu with both ends held. -/
theorem smallBox_of_szzEnds (h : ShenZhuZhuEnds) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h1 : β < (N : ℝ) ^ 2 / 48) :
    RH.OneBox.SmallBox N β := by
  obtain ⟨c, C, hc, hC, hf⟩ := h N hN β hβ h1
  refine smallBox_of_forget hβ (fun n => C * ((2 * (n + 1) : ℕ) : ℝ) ^ 3 * Real.exp (-(c * n)))
    (fun n => by positivity) hf ?_
  have h6 := (tendsto_poly_exp hc 6).const_mul (8 * C)
  rw [mul_zero] at h6
  refine h6.congr fun n => ?_
  push_cast
  ring

/-- **The one-box inequality for SU(3) on `0 ≤ β < 3/16`.** -/
theorem smallBox_su3_of_szzEnds (h : ShenZhuZhuEnds) {β : ℝ} (hβ : 0 ≤ β) (h1 : β < 3 / 16) : RH.OneBox.SmallBox 3 β :=
  smallBox_of_szzEnds h (by norm_num) hβ (by norm_num; linarith)

/-- **The one-box ranges, with Shen, Zhu and Zhu named**: SU(2) to `11/25` (proved here), SU(3) to `3/16`, SU(N ≥ 4) to `N²/48`; and
the gap on each, through `uniformGap_of_smallBox`. -/
theorem smallBox_ranges_with_szzEnds (h : ShenZhuZhuEnds) :
    (∀ β : ℝ, 0 ≤ β → β ≤ 11 / 25 → RH.OneBox.SmallBox 2 β) ∧
      (∀ β : ℝ, 0 ≤ β → β < 3 / 16 → RH.OneBox.SmallBox 3 β ∧ RH.TransferOperator.UniformGap 3 β) ∧
      ∀ N : ℕ, 4 ≤ N → ∀ β : ℝ, 0 ≤ β → β < (N : ℝ) ^ 2 / 48 →
        RH.OneBox.SmallBox N β ∧ RH.TransferOperator.UniformGap N β :=
  ⟨fun _ h0 h1 => RH.PatchWide.smallBox_wide h0 h1,
    fun _ h0 h1 => ⟨smallBox_su3_of_szzEnds h h0 h1, RH.OneBox.uniformGap_of_smallBox h0 (smallBox_su3_of_szzEnds h h0 h1)⟩,
    fun _ hN _ h0 h1 => ⟨smallBox_of_szzEnds h (by omega) h0 h1,
      RH.OneBox.uniformGap_of_smallBox h0 (smallBox_of_szzEnds h (by omega) h0 h1)⟩⟩

end RH.FiveProved

end
