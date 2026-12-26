import Vendor.Whole.Dec24.DensityFunctional.EntireL
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import Vendor.Whole.Dec26.WaveExplicit.Growth

/-!
# The `L`-function of an elliptic curve over `ℚ` grows polynomially on `Re s ≥ 0` (2026-12-26)

For an elliptic curve `E` over `ℚ` let `F(u) = L(E, u + ½)`, `L(E, s) = RH.DensityFunctional.curveL E`
(`Vendor/Whole/Dec24/DensityFunctional/EntireL.lean`). **`curveF_growth`**: `‖F(u)‖ ≤ C (1 + ‖u‖)²` on `Re u ≥ −½`.

**The cusp form.** OpenAI's modularity `LT.modularity` gives an atlas `A` with Mathlib's local polynomials, strongly modular:
a cusp form `f` of weight two on `Γ₀(N)` with `q`-expansion `A.coeff` and a Fricke sign (`Atlas.StrongAt.cusp`). OpenAI's public
`XL.Classic.Cadence` has its completed function `Λ = completed f = mellin (f ∘ ray √N)`, entire with `Λ(2 − s) = w Λ(s)`
(`Cadence.fe`), and `plain f s = Λ(s) · scale(s)⁻¹ · Γ(s)⁻¹` for **every** `s` (`Cadence.plain`, `scale(s) = (2π/√N)^{−s}`), which
is `L(A, s)` right of `3/2` (`plain_eq`). So `plain f` is an `IsLFunction` of `E` and equals `curveL E` (`eq_curveL`):
`curveL_eq_plain`. (OpenAI's `BSD.RADCOM.C09.Energy.Elliptic.exists_small`, the growth of this completion, is private to its
module; its exported part is only `provideAnalyticInput`.)

The three inputs of Phragmén–Lindelöf in `−½ ≤ Re u ≤ 2` (Alpöge's `v648205.w838313.w251896`,
`Ports/AlpogeZeros/AlpogeZeros/P/M30782.lean`):
* **right**: on `Re u ≥ 2`, `‖F(u)‖ ≤ Σ |a_n| n^{−5/2}`;
* **left, exactly** (`plain_left_edge`): on `Re s = 0`, `2 − s = conj s + 2`, so `‖Γ(2 − s)‖ = ‖conj s + 1‖ ‖s‖ ‖Γ(s)‖`
  (`Complex.Gamma_add_one`, `Complex.Gamma_conj`), and with `|w| = 1`,
  `‖L(s)‖ = (2π/√N)^{−2} ‖conj s + 1‖ ‖s‖ ‖L(2 − s)‖`; at `s = 0`, `Γ(0) = 0` in Mathlib and `L(0) = 0`. No Stirling;
* **inside** (`plain_order_two`): `Λ` is bounded on vertical strips (`RH.FieldWeilLevels.LChi.mellin_bounded_strip`,
  `Vendor/Whole/Dec24/FieldWeilLevels/LChi.lean`), once its Mellin integral converges everywhere (`mellinConvergent_ray`: `f` decays
  at the cusp, `Cadence.rapid`, and `f(i y/√N) = w y^{−2} f(i/(y√N))`, `Cadence.ray_invert`); `‖Γ(s)⁻¹‖ ≤ exp(2‖s‖ + ‖s‖²)`
  (`SelbergZeros.reciprocal_gamma_bound`).

Used by name: `LT.modularity`, `Atlas.StrongAt.cusp`, `Atlas.euler`, `Atlas.tune_summable`; `Cadence.completed`, `fe`, `plain`,
`plain_diff`, `plain_complete`, `plain_eq`, `scale`, `rapid`, `ray_invert`, `ray_cont`; `RH.DensityFunctional.curveL`,
`eq_curveL`, `isLFunction_curveL`; `RH.FieldWeilLevels.LChi.mellin_bounded_strip`; `SelbergZeros.reciprocal_gamma_bound`;
`RH.WaveExplicit.norm_LSeries_le_of_re_le` (`Vendor/Whole/Dec26/WaveExplicit/Growth.lean`); `v648205.w838313.w251896`.

**Triviality check.** `curveF` is `curveL` shifted, not defined by its bound; the bound is not vacuous (`curveL E` is nonzero right
of `3/2`, the product of its local factors). The exponent `2` is the convexity exponent of a degree-two `L`-function on `Re s = 0`,
read off the Gamma factor `Γ(s)`, not assumed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveExplicit

open OAI.NumberTheory.RankCircuits.XL.Classic OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open CongruenceSubgroup UpperHalfPlane Complex Filter Asymptotics Topology Set MeasureTheory

/-! ## 1. The cusp form's completed function -/

section Cusp

variable {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)

theorem sqrtN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)

/-- `f(i y/√N) = O(y^{−b})` as `y → 0⁺`, for every `b`: `f(i y/√N) = w y^{−2} f(i/(y √N))` (`ray_invert`) and `f` decays at the
cusp (`rapid`). -/
theorem ray_isBigO_bot {w : ℂ} (he : fricke N f = -w • (f : ℍ → ℂ)) (b : ℝ) :
    (fun y : ℝ => f (ray (√N) y)) =O[𝓝[>] 0] fun y : ℝ => y ^ (-b) := by
  have hd := sqrtN_pos (N := N)
  have hpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
  have ha : (fun y : ℝ => f (ray (√N) y⁻¹)) =O[𝓝[>] 0] fun y : ℝ => y⁻¹ ^ (b - 2) := by
    have h := (rapid hd f (b - 2)).comp_tendsto tendsto_inv_nhdsGT_zero
    simpa [Function.comp_def] using h
  have hc : (fun y : ℝ => w * (((y⁻¹ ^ (2 : ℝ) : ℝ)) : ℂ)) =O[𝓝[>] 0] fun y : ℝ => y⁻¹ ^ (2 : ℝ) := by
    refine IsBigO.of_bound ‖w‖ ?_
    filter_upwards [hpos] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.2 hy.le) _)]
  refine (hc.mul ha).congr' ?_ ?_
  · filter_upwards [hpos] with y hy
    have h := ray_invert he y⁻¹ (inv_pos.2 hy)
    rw [one_div, inv_inv] at h
    rw [h, smul_eq_mul]
  · filter_upwards [hpos] with y hy
    rw [← Real.rpow_add (inv_pos.2 hy), Real.inv_rpow hy.le, ← Real.rpow_neg hy.le]
    ring_nf

/-- **The Mellin integral of `f(i y/√N)` converges at every `z`.** -/
theorem mellinConvergent_ray {w : ℂ} (he : fricke N f = -w • (f : ℍ → ℂ)) (z : ℂ) :
    MellinConvergent (fun x : ℝ => f (ray (√N) x)) z := by
  have hd := sqrtN_pos (N := N)
  have hi := (f.holo'.continuous.comp_continuousOn (ray_cont hd)).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  have htop : (fun x : ℝ => f (ray (√N) x)) =O[atTop] fun x : ℝ => x ^ (-(z.re + 1)) := by
    simpa using rapid hd f (-(z.re + 1))
  exact mellinConvergent_of_isBigO_rpow hi htop (by linarith) (ray_isBigO_bot f he (z.re - 1)) (by linarith)

/-- `‖scale N z‖ = (2π/√N)^{−Re z}`. -/
theorem norm_scale (z : ℂ) : ‖scale N z‖ = (2 * Real.pi / √N) ^ (-z.re) := by
  have hd := sqrtN_pos (N := N)
  rw [scale, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]

/-- **The left edge `Re s = 0`, exactly**: `‖L(s)‖ ≤ (2π/√N)^{−2} (Σ |a_n| n^{−2}) (1 + ‖s‖) ‖s‖`. -/
theorem plain_left_edge {A : Atlas} (hs : Score f A.tune) {w : ℂ} (hw : w = 1 ∨ w = -1)
    (hfe : ∀ s, completed f (2 - s) = w * completed f s) {s : ℂ} (hs0 : s.re = 0) :
    ‖plain f s‖ ≤ (2 * Real.pi / √N) ^ (-(2 : ℝ)) * (∑' n, ‖LSeries.term A.tune 2 n‖) * ((1 + ‖s‖) * ‖s‖) := by
  have hd := sqrtN_pos (N := N)
  have hS : LSeriesSummable A.tune ((2 : ℝ) : ℂ) := A.tune_summable (by simp; norm_num)
  have hS0 : 0 ≤ ∑' n, ‖LSeries.term A.tune 2 n‖ := tsum_nonneg fun _ => norm_nonneg _
  have hX0 : 0 ≤ (2 * Real.pi / √N) ^ (-(2 : ℝ)) := by positivity
  by_cases h0 : s = 0
  · subst h0
    rw [plain, Complex.Gamma_zero, inv_zero, mul_zero, norm_zero]
    positivity
  have hΓ : Complex.Gamma s ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => h0 ?_
    have h1 := congrArg Complex.re hm
    simp [hs0] at h1
    rw [hm, h1]; simp
  have hc0 : starRingEnd ℂ s ≠ 0 := by rwa [map_ne_zero]
  have hc1 : starRingEnd ℂ s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs0] at this
  have h2s : 2 - s = starRingEnd ℂ s + 1 + 1 := by
    apply Complex.ext <;> simp [hs0] <;> ring
  have hG2 : ‖Complex.Gamma (2 - s)‖ = ‖starRingEnd ℂ s + 1‖ * ‖s‖ * ‖Complex.Gamma s‖ := by
    rw [h2s, Complex.Gamma_add_one _ hc1, Complex.Gamma_add_one _ hc0, Complex.Gamma_conj, norm_mul, norm_mul,
      Complex.norm_conj, Complex.norm_conj]
    ring
  have hw1 : ‖w‖ = 1 := by rcases hw with rfl | rfl <;> simp
  have hnc : ‖completed f s‖ = ‖completed f (2 - s)‖ := by rw [hfe s, norm_mul, hw1, one_mul]
  have hre2 : (2 - s).re = 2 := by simp [hs0]
  have hL : ‖LSeries A.tune (2 - s)‖ ≤ ∑' n, ‖LSeries.term A.tune 2 n‖ :=
    RH.WaveExplicit.norm_LSeries_le_of_re_le hS hre2.ge
  have hcn : ‖starRingEnd ℂ s + 1‖ ≤ 1 + ‖s‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj, norm_one]; linarith
  have hΓn : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.2 hΓ
  have e1 : ‖plain f s‖ = ‖completed f (2 - s)‖ * ‖scale N s‖⁻¹ * ‖Complex.Gamma s‖⁻¹ := by
    rw [plain, norm_mul, norm_mul, norm_inv, norm_inv, hnc]
  rw [e1, plain_complete (f := f) (by rw [hre2]; norm_num), plain_eq hs (by rw [hre2]; norm_num), norm_mul,
    norm_mul, hG2, norm_scale, norm_scale, hre2, hs0, neg_zero, Real.rpow_zero, inv_one, mul_one]
  have e2 : (2 * Real.pi / √N) ^ (-(2 : ℝ)) * (‖starRingEnd ℂ s + 1‖ * ‖s‖ * ‖Complex.Gamma s‖) *
      ‖LSeries A.tune (2 - s)‖ * ‖Complex.Gamma s‖⁻¹ =
      (2 * Real.pi / √N) ^ (-(2 : ℝ)) * ‖LSeries A.tune (2 - s)‖ * (‖starRingEnd ℂ s + 1‖ * ‖s‖) := by
    field_simp
  rw [e2]
  gcongr

/-- **Order two in the strip**: `‖L(s)‖ ≤ C₀ exp(C₀ ‖s‖²)` on `0 ≤ Re s ≤ 5/2`. -/
theorem plain_order_two {w : ℂ} (he : fricke N f = -w • (f : ℍ → ℂ)) :
    ∃ C₀ : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 5 / 2 → ‖plain f s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) := by
  have hd := sqrtN_pos (N := N)
  obtain ⟨M, hM⟩ := RH.FieldWeilLevels.LChi.mellin_bounded_strip (mellinConvergent_ray f he) 0 (5 / 2)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by norm_num) (by norm_num))
  set c : ℝ := 2 * Real.pi / √N with hc
  have hc0 : 0 < c := by positivity
  set B : ℝ := (1 + c) ^ (5 / 2 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  set C' : ℝ := M * B * Real.exp 1 with hC'
  refine ⟨max C' 2, fun s hs1 hs2 => ?_⟩
  have hsc : ‖(scale N s)⁻¹‖ ≤ B := by
    rw [norm_inv, norm_scale, ← hc, ← Real.rpow_neg hc0.le, neg_neg]
    calc c ^ s.re ≤ (1 + c) ^ s.re := Real.rpow_le_rpow hc0.le (by linarith) hs1
      _ ≤ (1 + c) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs2
  have hg : ‖(Complex.Gamma s)⁻¹‖ ≤ Real.exp 1 * Real.exp (2 * ‖s‖ ^ 2) := by
    refine (SelbergZeros.reciprocal_gamma_bound s).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖s‖ - 1)])
  have hexp : Real.exp (2 * ‖s‖ ^ 2) ≤ Real.exp (max C' 2 * ‖s‖ ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [plain, norm_mul, norm_mul]
  calc ‖completed f s‖ * ‖(scale N s)⁻¹‖ * ‖(Complex.Gamma s)⁻¹‖
      ≤ M * B * (Real.exp 1 * Real.exp (2 * ‖s‖ ^ 2)) :=
        mul_le_mul (mul_le_mul (hM s hs1 hs2) hsc (norm_nonneg _) hM0) hg (norm_nonneg _) (by positivity)
    _ = C' * Real.exp (2 * ‖s‖ ^ 2) := by rw [hC']; ring
    _ ≤ max C' 2 * Real.exp (max C' 2 * ‖s‖ ^ 2) :=
        mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le (le_trans (by norm_num) (le_max_right _ _))

end Cusp

/-! ## 2. The curve -/

/-- **`L(E, s)` is the `L`-function of a cusp form**: for every elliptic curve `E` over `ℚ` there are a level `N`, a cusp form `f` of
weight two on `Γ₀(N)` with a Fricke sign `w`, and an atlas `A` with `q`-expansion `A.tune`, such that `curveL E = plain f`. -/
theorem curveL_eq_plain (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (_ : NeZero N) (f : CuspForm (Gamma0 N) 2) (A : Atlas) (w : ℂ), (w = 1 ∨ w = -1) ∧
      fricke N f = -w • (f : ℍ → ℂ) ∧ (∀ s, completed f (2 - s) = w * completed f s) ∧ Differentiable ℂ (completed f) ∧
      Score f A.tune ∧ RH.DensityFunctional.curveL E = plain f := by
  obtain ⟨A, ⟨N, hn⟩, hpoly⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E inferInstance
  have : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, hfr⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw, he'⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with he | he
    · exact ⟨-1, Or.inr rfl, by simpa using he⟩
    · exact ⟨1, Or.inl rfl, by simpa using he⟩
  obtain ⟨hd, hf⟩ := fe (by rcases hw with rfl | rfl <;> simp) he'
  have hL : OAI.NumberTheory.RankCircuits.HW.IsLFunction E (plain f) := by
    refine ⟨plain_diff hd, fun s hσ => ?_⟩
    rw [plain_eq hs hσ]
    unfold OAI.NumberTheory.RankCircuits.HW.localFactor
    simp_rw [hpoly]
    exact A.euler hσ
  exact ⟨N, inferInstance, f, A, w, hw, he', hf, hd, hs, (RH.DensityFunctional.eq_curveL hL).symm⟩

/-- `F(u) = L(E, u + ½)`: zeros on `Re u = ½` (by the tree's Riemann hypothesis for `L(E, s)`), absolute convergence on `Re u > 1`. -/
def curveF (E : WeierstrassCurve ℚ) [E.IsElliptic] (u : ℂ) : ℂ := RH.DensityFunctional.curveL E (u + 1 / 2)

/-- **`F` is entire.** -/
theorem differentiable_curveF (E : WeierstrassCurve ℚ) [E.IsElliptic] : Differentiable ℂ (curveF E) :=
  (RH.DensityFunctional.isLFunction_curveL E).1.comp (differentiable_id.add_const _)

/-- **The convexity bound for `L(E, s)`**: `‖F(u)‖ ≤ C (1 + ‖u‖)²` on `Re u ≥ −½`, i.e. `‖L(E, s)‖ ≤ C (1 + |s|)²` on
`Re s ≥ 0`. -/
theorem curveF_growth (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, -1 / 2 ≤ u.re → ‖curveF E u‖ ≤ C * (1 + ‖u‖) ^ 2 := by
  obtain ⟨N, _, f, A, w, hw, he, hfe, hd, hs, hLp⟩ := curveL_eq_plain E
  have hF : curveF E = fun u => plain f (u + 1 / 2) := by
    funext u; rw [curveF, hLp]
  obtain ⟨C₀, hC₀⟩ := plain_order_two f he
  set K := (2 * Real.pi / √N) ^ (-(2 : ℝ)) * (∑' n, ‖LSeries.term A.tune 2 n‖) with hK
  have hK0 : 0 ≤ K := by
    have := sqrtN_pos (N := N)
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => norm_nonneg _)
  have hS5 : LSeriesSummable A.tune ((5 / 2 : ℝ) : ℂ) := A.tune_summable (by simp; norm_num)
  set S := ∑' n, ‖LSeries.term A.tune ((5 / 2 : ℝ) : ℂ) n‖ with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  set C := max (2 * K) S with hC
  have hs_le : ∀ u : ℂ, ‖u + 1 / 2‖ ≤ ‖u‖ + 1 / 2 := fun u => by
    refine (norm_add_le _ _).trans ?_; simp
  have ha : ∀ u : ℂ, u.re = -1 / 2 → ‖plain f (u + 1 / 2)‖ ≤ C * (1 + ‖u‖) ^ 2 := by
    intro u hu
    have h1 := plain_left_edge f hs hw hfe (s := u + 1 / 2) (by simp [hu]; norm_num)
    have h2 : (1 + ‖u + 1 / 2‖) * ‖u + 1 / 2‖ ≤ 2 * (1 + ‖u‖) ^ 2 := by
      have := hs_le u; have := norm_nonneg (u + 1 / 2); nlinarith [norm_nonneg u]
    calc ‖plain f (u + 1 / 2)‖ ≤ K * ((1 + ‖u + 1 / 2‖) * ‖u + 1 / 2‖) := h1
      _ ≤ K * (2 * (1 + ‖u‖) ^ 2) := mul_le_mul_of_nonneg_left h2 hK0
      _ = 2 * K * (1 + ‖u‖) ^ 2 := by ring
      _ ≤ C * (1 + ‖u‖) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hb : ∀ u : ℂ, 2 ≤ u.re → ‖plain f (u + 1 / 2)‖ ≤ C * (1 + ‖u‖) ^ 2 := by
    intro u hu
    have hre : (5 / 2 : ℝ) ≤ (u + 1 / 2).re := by simp; linarith
    rw [plain_eq hs (by linarith)]
    have h1 : 1 ≤ (1 + ‖u‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg u])
    calc ‖LSeries A.tune (u + 1 / 2)‖ ≤ S := RH.WaveExplicit.norm_LSeries_le_of_re_le hS5 hre
      _ ≤ C := le_max_right _ _
      _ ≤ C * (1 + ‖u‖) ^ 2 := le_mul_of_one_le_right (le_trans hS0 (le_max_right _ _)) h1
  have hgr : ∀ u : ℂ, -1 / 2 ≤ u.re → u.re ≤ 2 →
      ‖plain f (u + 1 / 2)‖ ≤ (max C₀ 1 * Real.exp (max C₀ 1)) * Real.exp ((2 * max C₀ 1) * ‖u‖ ^ 2) := by
    intro u hu1 hu2
    have h := hC₀ (u + 1 / 2) (by simp; linarith) (by simp; linarith)
    have hsq : ‖u + 1 / 2‖ ^ 2 ≤ 1 + 2 * ‖u‖ ^ 2 := by
      have h3 : ‖u + 1 / 2‖ ^ 2 ≤ (‖u‖ + 1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hs_le u) 2
      nlinarith [sq_nonneg (‖u‖ - 1 / 2)]
    have hm : C₀ ≤ max C₀ 1 := le_max_left _ _
    have hm1 : (0 : ℝ) ≤ max C₀ 1 := le_trans zero_le_one (le_max_right _ _)
    calc ‖plain f (u + 1 / 2)‖ ≤ C₀ * Real.exp (C₀ * ‖u + 1 / 2‖ ^ 2) := h
      _ ≤ max C₀ 1 * Real.exp (max C₀ 1 * (1 + 2 * ‖u‖ ^ 2)) := by
          refine mul_le_mul hm (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hm1
          calc C₀ * ‖u + 1 / 2‖ ^ 2 ≤ max C₀ 1 * ‖u + 1 / 2‖ ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
            _ ≤ max C₀ 1 * (1 + 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hm1
      _ = (max C₀ 1 * Real.exp (max C₀ 1)) * Real.exp ((2 * max C₀ 1) * ‖u‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  set D := max (max C₀ 1 * Real.exp (max C₀ 1)) (2 * max C₀ 1) with hD
  have hgr' : ∀ u : ℂ, -1 / 2 ≤ u.re → u.re ≤ 2 → ‖plain f (u + 1 / 2)‖ ≤ D * Real.exp (D * ‖u‖ ^ 2) := by
    intro u hu1 hu2
    refine (hgr u hu1 hu2).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_trans (by positivity) (le_max_left _ _)))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hdiff : Differentiable ℂ fun u => plain f (u + 1 / 2) := by
    rw [← hF]; exact differentiable_curveF E
  obtain ⟨C', hC'⟩ := v648205.w838313.w251896 hdiff (by norm_num : (-1 / 2 : ℝ) < 2) hgr' ha hb
  refine ⟨max C' 0, le_max_right _ _, fun u hu => ?_⟩
  rw [hF]
  exact (hC' u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end RH.CurveExplicit

end

#print axioms RH.CurveExplicit.mellinConvergent_ray
#print axioms RH.CurveExplicit.plain_left_edge
#print axioms RH.CurveExplicit.plain_order_two
#print axioms RH.CurveExplicit.curveL_eq_plain
#print axioms RH.CurveExplicit.curveF_growth
