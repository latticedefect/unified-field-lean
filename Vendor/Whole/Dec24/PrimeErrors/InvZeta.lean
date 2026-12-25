import Mathlib.Analysis.Complex.Hadamard
import Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull
import Theorems.Thm_RH_riemann_hypothesis

/-!
# `1/ζ(s) = O((1 + |t|)^ε)` on `Re s ≥ ½ + δ`, and the Lindelöf bound there

Under `RiemannHypothesis`, for `0 < δ ≤ 1` and `ε > 0`, on `½ + δ ≤ Re s ≤ 2`: `‖ζ(s)⁻¹‖ ≤ C (1 + |Im s|)^ε` for `s ≠ 1`
(`inv_zeta_bound_of_rh`) and `‖ζ(s)‖ ≤ C (1 + |Im s|)^ε` for `‖s − 1‖ ≥ 1` (`zeta_bound_of_rh`). The root
`RH.riemann_hypothesis` proves both (`inv_zeta_bound`, `zeta_bound`).

The analytic input is already in the tree, in the port of Henriksson's `SelbergZerosFull`
(`Vendor/Whole/Dec19/SelbergCounterexample`): the pole-removed zeta function `SelbergZeros.Zeta.regularized`, its
logarithm on the disk of radius `3/2` about `2 + it` when `ζ` has no zero right of `½` (`SelbergZeros.Zeta.branch`), the
polynomial bound `SelbergZeros.Zeta.right_bound` and the lower bound `SelbergZeros.Zeta.lower_line`. The join is:
Borel–Carathéodory (`Complex.borelCaratheodory_zero`) bounds that logarithm by `O(log(2 + |t|))` on the disk of radius
`3/2 − δ/2` and by a constant on the disk of radius `¼`, and Hadamard's three circles (`three_circles`, Mathlib's three
lines through `exp`) make it `O((log(2 + |t|))^θ)` with `θ < 1` on the radius `3/2 − δ`, which is `≤ ε log(2 + |t|) + C`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeErrors

open Complex Metric Set
open SelbergZeros.Zeta (regularized height height_ge height_pos)

/-- `RiemannHypothesis` gives the zero-free half-plane `Re s > ½` in the form the Selberg port uses
(`SelbergZeros.Zeta.ZeroFree`: the pole-removed `(s − 1) ζ(s)` has no zero there). -/
theorem zeroFree_of_rh (h : RiemannHypothesis) : SelbergZeros.Zeta.ZeroFree := by
  intro s hs
  by_cases hn : s = 1
  · simp [hn]
  rw [SelbergZeros.Zeta.regularized_eq hn]
  refine mul_ne_zero (sub_ne_zero.mpr hn) fun hz => ?_
  have := h s hz (by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [hre] at hs
    nlinarith [Nat.cast_nonneg (α := ℝ) n]) hn
  linarith

/-- **Hadamard's three circles**: if `g` is holomorphic at every point of `‖w‖ ≤ R`, `‖g‖ ≤ B` on `‖w‖ = r` and `‖g‖ ≤ A`
on `‖w‖ = R`, then for `r ≤ ‖z‖ ≤ R`, `‖g z‖ ≤ B^(1 − θ) A^θ` with `θ = (log ‖z‖ − log r)/(log R − log r)`. It is Mathlib's
three-line theorem `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` for `g ∘ exp`. -/
theorem three_circles {g : ℂ → ℂ} {r R A B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : ∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ g w)
    (hB : ∀ w : ℂ, ‖w‖ = r → ‖g w‖ ≤ B) (hA : ∀ w : ℂ, ‖w‖ = R → ‖g w‖ ≤ A)
    {z : ℂ} (hz : r ≤ ‖z‖) (hzR : ‖z‖ ≤ R) :
    ‖g z‖ ≤ B ^ (1 - (Real.log ‖z‖ - Real.log r) / (Real.log R - Real.log r)) *
      A ^ ((Real.log ‖z‖ - Real.log r) / (Real.log R - Real.log r)) := by
  have hR : 0 < R := hr.trans hrR
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz)
  have hexp : ∀ w : ℂ, w.re ≤ Real.log R → ‖exp w‖ ≤ R := fun w hw => by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hw).trans_eq (Real.exp_log hR)
  have hd : ∀ w : ℂ, w.re ≤ Real.log R → DifferentiableAt ℂ (g ∘ exp) w := fun w hw =>
    (hg _ (hexp w hw)).comp w Complex.differentiable_exp.differentiableAt
  have hcl : closure (HadamardThreeLines.verticalStrip (Real.log r) (Real.log R)) ⊆
      HadamardThreeLines.verticalClosedStrip (Real.log r) (Real.log R) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := g ∘ exp)
    (z := Complex.log z) (a := B) (b := A) (Real.log_lt_log hr hrR)
    (by
      change (Complex.log z).re ∈ Icc _ _
      rw [Complex.log_re]
      exact ⟨Real.log_le_log hr hz, Real.log_le_log (hr.trans_le hz) hzR⟩)
    (by
      refine ⟨fun w hw => (hd w ?_).differentiableWithinAt, fun w hw => (hd w ?_).continuousAt.continuousWithinAt⟩
      · exact (show w.re ∈ Ioo _ _ from hw).2.le
      · exact (show w.re ∈ Icc _ _ from hcl hw).2)
    (by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn (f := g)
        fun w hw => (hg w (mem_closedBall_zero_iff.mp hw)).continuousAt.continuousWithinAt
      refine ⟨M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hM _ (mem_closedBall_zero_iff.mpr (hexp w (show w.re ∈ Icc _ _ from hw).2)))
    (by
      intro w hw
      refine hB _ ?_
      rw [Complex.norm_exp, show w.re = Real.log r from hw, Real.exp_log hr])
    (by
      intro w hw
      refine hA _ ?_
      rw [Complex.norm_exp, show w.re = Real.log R from hw, Real.exp_log hR])
  simpa only [Function.comp_apply, Complex.exp_log hz0, Complex.log_re] using key

/-- A power `θ < 1` is eventually below any line: for `0 < η` and `0 ≤ θ < 1` there is `K ≥ 0` with `y^θ ≤ η y + K` for
all `y ≥ 0`. -/
theorem exists_rpow_le_linear {θ η : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 0 ≤ y → y ^ θ ≤ η * y + K := by
  set Y : ℝ := η ^ (1 / (θ - 1)) with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hη _
  refine ⟨Y ^ θ, by positivity, fun y hy => ?_⟩
  rcases le_total y Y with h | h
  · have := Real.rpow_le_rpow hy h hθ
    nlinarith
  · have hy0 : 0 < y := hY0.trans_le h
    have h1 : y ^ (θ - 1) ≤ Y ^ (θ - 1) := Real.rpow_le_rpow_of_nonpos hY0 h (by linarith)
    have h2 : Y ^ (θ - 1) = η := by
      rw [hY, ← Real.rpow_mul hη.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
    have h3 : y ^ θ = y ^ (θ - 1) * y := by
      rw [← Real.rpow_add_one hy0.ne']; ring_nf
    rw [h3]
    have : 0 ≤ Y ^ θ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (h1.trans_eq h2) hy]

/-- `ζ` is bounded on `Re s ≥ 3/2`: `‖ζ(s)‖ ≤ ∑ n^{−3/2}`. -/
theorem zeta_le_right : ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 3 / 2 ≤ s.re → ‖riemannZeta s‖ ≤ K := by
  have hi : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨(∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) + 1, ?_, fun s hs => ?_⟩
  · have : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) := tsum_nonneg fun n => by positivity
    linarith
  · rw [zeta_eq_tsum_one_div_nat_cpow (by linarith : 1 < s.re)]
    refine (tsum_of_norm_bounded hi.hasSum fun n => ?_).trans (by linarith)
    rcases n.eq_zero_or_pos with rfl | hn
    · have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
      simp [Complex.zero_cpow hs0]
    · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn]
      gcongr
      exact_mod_cast hn

/-- The logarithm of the pole-removed `Z(s) = (s − 1) ζ(s)` about `c = 2 + it` (`SelbergZeros.Zeta.branch`), with its real
part bounded: there are constants `a, m > 0` such that for every `t` there is `g`, `g 0 = 0`, `e^{g(z)} Z(c) = Z(c + z)` on
`‖z‖ < 3/2`, with `Re g ≤ a + 2 log(1 + |t|)` there and `Re g ≤ m` on `‖z‖ < ½`. -/
theorem branch_re_le (h : SelbergZeros.Zeta.ZeroFree) :
    ∃ a m : ℝ, 0 < a ∧ 0 < m ∧ ∀ t : ℝ, ∃ g : ℂ → ℂ, g 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) (3 / 2), DifferentiableAt ℂ g z ∧
        exp (g z) * regularized (2 + t * I) = regularized (2 + t * I + z)) ∧
      (∀ z ∈ ball (0 : ℂ) (3 / 2), (g z).re ≤ a + 2 * Real.log (height t)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 / 2), (g z).re ≤ m) := by
  obtain ⟨b, hb, hb'⟩ := SelbergZeros.Zeta.lower_line
  obtain ⟨K, hK, hK'⟩ := zeta_le_right
  refine ⟨|Real.log (125 / b)| + 1, |Real.log (3 / 2 * K / b)| + 1, by positivity, by positivity, fun t => ?_⟩
  set c : ℂ := 2 + t * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hHp := height_pos t
  obtain ⟨g, hg0, hg⟩ := SelbergZeros.Zeta.branch h hcre
  have hc1 : c ≠ 1 := by intro he; norm_num [he] at hcre
  have hcb : b ≤ ‖riemannZeta c‖ := hb' c hcre
  have hc1n : 1 ≤ ‖c - 1‖ := by
    have := re_le_norm (c - 1)
    rw [sub_re, hcre, one_re] at this
    linarith
  have hZc : b * ‖c - 1‖ ≤ ‖regularized c‖ := by
    rw [SelbergZeros.Zeta.regularized_eq hc1, norm_mul, mul_comm]
    gcongr
  have hZb : b ≤ ‖regularized c‖ := (le_mul_of_one_le_right hb.le hc1n).trans hZc
  refine ⟨g, hg0, fun z hz => ⟨(hg z hz).1.differentiableAt, (hg z hz).2⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have hv := congrArg norm (hg z hz).2
    rw [norm_mul, Complex.norm_exp] at hv
    have hzr := SelbergZeros.Zeta.disk_re hcre hz
    have hb1 := SelbergZeros.Zeta.right_bound (by linarith : 1 / 4 ≤ (c + z).re)
    have hcn : ‖c‖ ≤ 2 + |t| := by
      simpa [hc, Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
    have hh : 1 + ‖c + z‖ ≤ 5 * height t := by
      unfold height
      linarith [mem_ball_zero_iff.mp hz, norm_add_le c z, abs_nonneg t]
    have h1 : Real.exp (g z).re * b ≤ 125 * height t ^ 2 := by
      calc Real.exp (g z).re * b ≤ Real.exp (g z).re * ‖regularized c‖ := by gcongr
        _ = ‖regularized (c + z)‖ := hv
        _ ≤ 5 * (1 + ‖c + z‖) ^ 2 := hb1
        _ ≤ 5 * (5 * height t) ^ 2 := by gcongr
        _ = 125 * height t ^ 2 := by ring
    have h2 : Real.exp (g z).re ≤ 125 / b * height t ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      exact h1
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h3
    push_cast at h3
    linarith [le_abs_self (Real.log (125 / b))]
  · have hzn : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
    have hz' : z ∈ ball (0 : ℂ) (3 / 2) := mem_ball_zero_iff.mpr (by linarith)
    have hv := congrArg norm (hg z hz').2
    rw [norm_mul, Complex.norm_exp] at hv
    have hzr : 3 / 2 ≤ (c + z).re := by
      rw [add_re, hcre]
      linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
    have hcz : c + z ≠ 1 := by intro he; norm_num [he] at hzr
    have h1 : Real.exp (g z).re * (b * ‖c - 1‖) ≤ 3 / 2 * ‖c - 1‖ * K := by
      calc Real.exp (g z).re * (b * ‖c - 1‖) ≤ Real.exp (g z).re * ‖regularized c‖ := by gcongr
        _ = ‖regularized (c + z)‖ := hv
        _ = ‖c + z - 1‖ * ‖riemannZeta (c + z)‖ := by
            rw [SelbergZeros.Zeta.regularized_eq hcz, norm_mul]
        _ ≤ 3 / 2 * ‖c - 1‖ * K := by
            gcongr
            · have := norm_add_le (c - 1) z
              rw [show c - 1 + z = c + z - 1 by ring] at this
              linarith
            · exact hK' _ hzr
    have h2 : Real.exp (g z).re ≤ 3 / 2 * K / b := by
      rw [le_div_iff₀ hb]
      have : (Real.exp (g z).re * b) * ‖c - 1‖ ≤ (3 / 2 * K) * ‖c - 1‖ := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    linarith [le_abs_self (Real.log (3 / 2 * K / b))]

/-- The interpolation, with no `ζ` in it: for `a, m > 0`, `0 < δ ≤ 1`, `ε > 0` there is `C ≥ 0` such that every `g`
holomorphic on `‖z‖ < 3/2` with `g 0 = 0`, `Re g ≤ a + 2Λ` there and `Re g ≤ m` on `‖z‖ < ½` has `‖g z‖ ≤ ε Λ + C` on
`‖z‖ ≤ 3/2 − δ`, for every `Λ ≥ 0`. Borel–Carathéodory on the two disks, then `three_circles`. -/
theorem norm_le_of_re_le {a m δ ε : ℝ} (ha0 : 0 < a) (hm0 : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : ℝ) (g : ℂ → ℂ), 0 ≤ Λ → g 0 = 0 →
      (∀ z ∈ ball (0 : ℂ) (3 / 2), DifferentiableAt ℂ g z) →
      (∀ z ∈ ball (0 : ℂ) (3 / 2), (g z).re ≤ a + 2 * Λ) →
      (∀ z ∈ ball (0 : ℂ) (1 / 2), (g z).re ≤ m) →
      ∀ z : ℂ, ‖z‖ ≤ 3 / 2 - δ → ‖g z‖ ≤ ε * Λ + C := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * m + 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 / 2 - δ / 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 3 / 2 - δ := ⟨_, rfl⟩
  have hρR : ρ < R := by linarith
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hrρ : 1 / 4 < ρ := by linarith
  have hrR : 1 / 4 < R := hrρ.trans hρR
  have hden : 0 < Real.log R - Real.log (1 / 4) := sub_pos.mpr (Real.log_lt_log hr hrR)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (Real.log ρ - Real.log (1 / 4)) / (Real.log R - Real.log (1 / 4)) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg (sub_nonneg.mpr (Real.log_le_log hr hrρ.le)) hden.le
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hden]
    linarith [Real.log_lt_log (hr.trans hrρ) hρR]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε * δ / (12 * B) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨L, hL0, hL⟩ := exists_rpow_le_linear hθ0 hθ1 hη0
  refine ⟨B + B * (η * (6 / δ * a + 1) + L), by positivity, fun Λ g hΛ hg0 hg hre hre' z hz => ?_⟩
  have hd : DifferentiableOn ℂ g (ball 0 (3 / 2)) := fun w hw => (hg w hw).differentiableWithinAt
  have hM0 : 0 < a + 2 * Λ := by linarith
  have hsmall : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖g w‖ ≤ B := by
    intro w hw
    refine (borelCaratheodory_zero hm0 (hd.mono (ball_subset_ball (by norm_num))) hre' (by norm_num)
      (mem_ball_zero_iff.mpr (by linarith)) hg0).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h1 : 2 * m * ‖w‖ ≤ 2 * m * (1 / 4) := by gcongr
    have h2 : B * (1 / 4) ≤ B * (1 / 2 - ‖w‖) := by gcongr; linarith
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 6 / δ * (a + 2 * Λ) + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 6 / δ * (a + 2 * Λ) := by positivity
    linarith
  have hlarge : ∀ w : ℂ, ‖w‖ ≤ R → ‖g w‖ ≤ A := by
    intro w hw
    have hgap : δ / 2 ≤ 3 / 2 - ‖w‖ := by linarith
    refine (borelCaratheodory_zero hM0 hd hre (by norm_num)
      (mem_ball_zero_iff.mpr (by linarith)) hg0).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h1 : A * (δ / 2) ≤ A * (3 / 2 - ‖w‖) := by gcongr
    have h2 : A * (δ / 2) = 3 * (a + 2 * Λ) + δ / 2 := by rw [hA]; field_simp; ring
    have h3 : 2 * (a + 2 * Λ) * ‖w‖ ≤ 2 * (a + 2 * Λ) * (3 / 2) := by gcongr; linarith
    linarith
  have hBη : B * (η * (6 / δ * (2 * Λ))) = ε * Λ := by
    rw [hη]; field_simp; ring
  have hfinal : B * A ^ θ ≤ ε * Λ + (B + B * (η * (6 / δ * a + 1) + L)) := by
    have h1 := mul_le_mul_of_nonneg_left (hL A (by linarith)) (by linarith : 0 ≤ B)
    have h2 : B * (η * A + L) = B * (η * (6 / δ * (2 * Λ))) + B * (η * (6 / δ * a + 1) + L) := by
      rw [hA]; ring
    rw [h2, hBη] at h1
    linarith
  rcases le_total ‖z‖ (1 / 4) with hq | hq
  · refine (hsmall z hq).trans ?_
    have h1 : 0 ≤ B * (η * (6 / δ * a + 1) + L) := by positivity
    have h2 : 0 ≤ ε * Λ := by positivity
    linarith
  · have hzρ : ‖z‖ ≤ ρ := by linarith
    have h3 := three_circles (g := g) (A := A) (B := B) hr hrR
      (fun w hw => hg w (mem_ball_zero_iff.mpr (by linarith)))
      (fun w hw => hsmall w hw.le) (fun w hw => hlarge w hw.le) hq (hzρ.trans hρR.le)
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (Real.log ‖z‖ - Real.log (1 / 4)) / (Real.log R - Real.log (1 / 4)) := ⟨_, rfl⟩
    rw [← hτ] at h3
    have hτ0 : 0 ≤ τ := hτ ▸ div_nonneg (sub_nonneg.mpr (Real.log_le_log hr hq)) hden.le
    have hτθ : τ ≤ θ := by
      rw [hτ, hθ]
      have := Real.log_le_log (hr.trans_le hq) hzρ
      gcongr
    have hB' : B ^ (1 - τ) ≤ B := by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by linarith : 1 - τ ≤ 1)
    have hA' : A ^ τ ≤ A ^ θ := Real.rpow_le_rpow_of_exponent_le hA1 hτθ
    exact h3.trans ((mul_le_mul hB' hA' (by positivity) (by linarith)).trans hfinal)

/-- **The logarithm of `ζ` right of the critical line**: when `ζ` has no zero right of `½`, for `0 < δ ≤ 1`, `ε > 0` there is
`C` such that for every `s` with `½ + δ ≤ Re s ≤ 2`, with `c = 2 + i Im s`, some `w` with `‖w‖ ≤ ε log(1 + |Im s|) + C` has
`e^w · Z(c) = Z(s)`, `Z(s) = (s − 1) ζ(s)`: `norm_le_of_re_le` for `branch_re_le`. -/
theorem log_zeta_small (h : SelbergZeros.Zeta.ZeroFree) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → ∃ w : ℂ,
      ‖w‖ ≤ ε * Real.log (height s.im) + C ∧ exp w * regularized (2 + s.im * I) = regularized s := by
  obtain ⟨a, m, ha, hm, hg⟩ := branch_re_le h
  obtain ⟨C, hC, hb⟩ := norm_le_of_re_le ha hm hδ hδ1 hε
  refine ⟨C, hC, fun s hl hu => ?_⟩
  obtain ⟨g, hg0, hg1, hg2, hg3⟩ := hg s.im
  have hzn : ‖s - (2 + s.im * I)‖ ≤ 3 / 2 - δ := by
    have : s - (2 + s.im * I) = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨g (s - (2 + s.im * I)), hb _ g (Real.log_nonneg (height_ge _)) hg0 (fun z hz => (hg1 z hz).1)
    hg2 hg3 _ hzn, ?_⟩
  have := (hg1 (s - (2 + s.im * I)) (mem_ball_zero_iff.mpr (by linarith))).2
  rwa [add_sub_cancel] at this

/-- The two bounds together: when `ζ` has no zero right of `½`, for `0 < δ ≤ 1` and `ε > 0` there is `C > 0` with
`‖s − 1‖ ≤ C H^ε ‖Z(s)‖` and `‖Z(s)‖ ≤ C H^ε ‖s − 1‖ + C H^ε` on `½ + δ ≤ Re s ≤ 2`, `H = 1 + |Im s|`, `Z(s) = (s − 1) ζ(s)`. -/
theorem regularized_bounds (h : SelbergZeros.Zeta.ZeroFree) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖s - 1‖ ≤ C * height s.im ^ ε * ‖regularized s‖ ∧
      ‖regularized s‖ ≤ C * height s.im ^ ε * (1 + ‖s - 1‖) := by
  obtain ⟨C, hC, hw⟩ := log_zeta_small h hδ hδ1 hε
  obtain ⟨b, hb, hb'⟩ := SelbergZeros.Zeta.lower_line
  obtain ⟨K, hK, hK'⟩ := zeta_le_right
  refine ⟨Real.exp C * (5 / 2 / b + 5 / 2 * K), by positivity, fun s hl hu => ?_⟩
  obtain ⟨w, hwn, hwe⟩ := hw s hl hu
  set c : ℂ := 2 + s.im * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hc1 : c ≠ 1 := by intro he; norm_num [he] at hcre
  have hHp := height_pos s.im
  have hc1n : 1 ≤ ‖c - 1‖ := by
    have := re_le_norm (c - 1)
    rw [sub_re, hcre, one_re] at this
    linarith
  have hsc : ‖s - c‖ ≤ 3 / 2 := by
    have : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hc]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : ‖s - 1‖ ≤ 5 / 2 * ‖c - 1‖ := by
    have := norm_add_le (s - c) (c - 1)
    rw [sub_add_sub_cancel] at this
    linarith
  have h2 : ‖c - 1‖ ≤ 5 / 2 * (1 + ‖s - 1‖) := by
    have := norm_add_le (c - s) (s - 1)
    rw [sub_add_sub_cancel, norm_sub_rev c s] at this
    linarith [norm_nonneg (s - 1)]
  have hZc : ‖regularized c‖ = ‖c - 1‖ * ‖riemannZeta c‖ := by
    rw [SelbergZeros.Zeta.regularized_eq hc1, norm_mul]
  have hexp : Real.exp (ε * Real.log (height s.im) + C) = Real.exp C * height s.im ^ ε := by
    rw [Real.exp_add, Real.rpow_def_of_pos hHp, mul_comm ε, mul_comm]
  have hup : ‖exp w‖ ≤ Real.exp C * height s.im ^ ε := by
    rw [← hexp, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm w).trans hwn)
  have hlow : 1 ≤ Real.exp C * height s.im ^ ε * ‖exp w‖ := by
    rw [← hexp, Complex.norm_exp, ← Real.exp_add]
    apply Real.one_le_exp
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have hZs : ‖regularized s‖ = ‖exp w‖ * (‖c - 1‖ * ‖riemannZeta c‖) := by rw [← hwe, norm_mul, hZc]
  have hP : 0 < Real.exp C * height s.im ^ ε := by positivity
  constructor
  · calc ‖s - 1‖ ≤ 5 / 2 * ‖c - 1‖ := h1
      _ ≤ 5 / 2 / b * (‖c - 1‖ * ‖riemannZeta c‖) := by
          rw [show 5 / 2 / b * (‖c - 1‖ * ‖riemannZeta c‖) = 5 / 2 * (‖c - 1‖ * ‖riemannZeta c‖) / b by ring,
            le_div_iff₀ hb]
          have := mul_le_mul_of_nonneg_left (hb' c hcre) (norm_nonneg (c - 1))
          linarith
      _ ≤ 5 / 2 / b * (‖c - 1‖ * ‖riemannZeta c‖) * (Real.exp C * height s.im ^ ε * ‖exp w‖) :=
          le_mul_of_one_le_right (by positivity) hlow
      _ = Real.exp C * (5 / 2 / b) * height s.im ^ ε * ‖regularized s‖ := by rw [hZs]; ring
      _ ≤ Real.exp C * (5 / 2 / b + 5 / 2 * K) * height s.im ^ ε * ‖regularized s‖ := by
          gcongr
          linarith [mul_pos (by norm_num : (0 : ℝ) < 5 / 2) hK]
  · calc ‖regularized s‖ = ‖exp w‖ * (‖c - 1‖ * ‖riemannZeta c‖) := hZs
      _ ≤ Real.exp C * height s.im ^ ε * (5 / 2 * (1 + ‖s - 1‖) * K) := by
          gcongr
          exact hK' c (by rw [hcre]; norm_num)
      _ = Real.exp C * (5 / 2 * K) * height s.im ^ ε * (1 + ‖s - 1‖) := by ring
      _ ≤ Real.exp C * (5 / 2 / b + 5 / 2 * K) * height s.im ^ ε * (1 + ‖s - 1‖) := by
          gcongr
          linarith [div_pos (by norm_num : (0 : ℝ) < 5 / 2) hb]

/-- **`1/ζ` under the Riemann hypothesis**: for `0 < δ ≤ 1` and `ε > 0` there is `C > 0` with
`‖ζ(s)⁻¹‖ ≤ C (1 + |Im s|)^ε` on `½ + δ ≤ Re s ≤ 2` (Littlewood; Titchmarsh 14.2). -/
theorem inv_zeta_bound_of_rh (hRH : RiemannHypothesis) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → s ≠ 1 →
      ‖(riemannZeta s)⁻¹‖ ≤ C * (1 + |s.im|) ^ ε := by
  obtain ⟨C, hC, hb⟩ := regularized_bounds (zeroFree_of_rh hRH) hδ hδ1 hε
  refine ⟨C, hC, fun s hl hu hs => ?_⟩
  have h1 := (hb s hl hu).1
  have hz : riemannZeta s ≠ 0 := by
    have := zeroFree_of_rh hRH s (by linarith)
    rw [SelbergZeros.Zeta.regularized_eq hs] at this
    exact right_ne_zero_of_mul this
  have hs1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs)
  rw [SelbergZeros.Zeta.regularized_eq hs, norm_mul] at h1
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hz)]
  change 1 ≤ C * height s.im ^ ε * ‖riemannZeta s‖
  refine le_of_mul_le_mul_right ?_ hs1
  linarith

/-- **The Lindelöf bound right of the critical line, under the Riemann hypothesis**: for `0 < δ ≤ 1` and `ε > 0` there is
`C > 0` with `‖ζ(s)‖ ≤ C (1 + |Im s|)^ε` on `½ + δ ≤ Re s ≤ 2`, `‖s − 1‖ ≥ 1`. -/
theorem zeta_bound_of_rh (hRH : RiemannHypothesis) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ ε := by
  obtain ⟨C, hC, hb⟩ := regularized_bounds (zeroFree_of_rh hRH) hδ hδ1 hε
  refine ⟨2 * C, by positivity, fun s hl hu hs1 => ?_⟩
  have hs : s ≠ 1 := by rintro rfl; norm_num at hs1
  have h1 := (hb s hl hu).2
  have hHp := height_pos s.im
  rw [SelbergZeros.Zeta.regularized_eq hs, norm_mul] at h1
  change ‖riemannZeta s‖ ≤ 2 * C * height s.im ^ ε
  have hP : 0 < C * height s.im ^ ε := by positivity
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < ‖s - 1‖)
  nlinarith

/-- `1/ζ(s) = O((1 + |Im s|)^ε)` on `½ + δ ≤ Re s ≤ 2`, from the root `RH.riemann_hypothesis`. -/
theorem inv_zeta_bound {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → s ≠ 1 →
      ‖(riemannZeta s)⁻¹‖ ≤ C * (1 + |s.im|) ^ ε :=
  inv_zeta_bound_of_rh RH.riemann_hypothesis hδ hδ1 hε

/-- `ζ(s) = O((1 + |Im s|)^ε)` on `½ + δ ≤ Re s ≤ 2`, `‖s − 1‖ ≥ 1`, from the root `RH.riemann_hypothesis`. -/
theorem zeta_bound {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ ε :=
  zeta_bound_of_rh RH.riemann_hypothesis hδ hδ1 hε

end RH.PrimeErrors

end

#print axioms RH.PrimeErrors.zeroFree_of_rh
#print axioms RH.PrimeErrors.three_circles
#print axioms RH.PrimeErrors.branch_re_le
#print axioms RH.PrimeErrors.norm_le_of_re_le
#print axioms RH.PrimeErrors.log_zeta_small
#print axioms RH.PrimeErrors.regularized_bounds
#print axioms RH.PrimeErrors.inv_zeta_bound_of_rh
#print axioms RH.PrimeErrors.zeta_bound_of_rh
#print axioms RH.PrimeErrors.inv_zeta_bound
#print axioms RH.PrimeErrors.zeta_bound
