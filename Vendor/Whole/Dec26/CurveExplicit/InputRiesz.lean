import Vendor.Whole.Dec26.CurveExplicit.InputZeros
import Vendor.Whole.Dec26.WaveExplicit.Converse

/-!
# The Riesz explicit formula and the square-root prime sum, for any `ExplicitInput` (2026-12-26)

For `g` with `ExplicitInput g a` (`InputZeros.lean`) and the Riesz mean `ψ₁(y) = Σ_{n ≤ y} a(n)(y − n)`
(`RH.WaveExplicit.psi1W`, `Vendor/Whole/Dec26/WaveExplicit/Riesz.lean`):

* **`riesz_error`**: for `x ≥ 2`, `0 < h ≤ x`, `y = x + h`,
  `‖ψ₁(x + h) − ψ₁(x)‖ ≤ C (h √y log² y + √h y^{3/8} + h + 1)`;
* **`primeSum_bound`**: `‖Σ_{k ≤ N} a(k)‖ ≤ C √N log² N` for `N ≥ 2` (`h = 1`, with `ψ₁(N + 1) − ψ₁(N) = Σ_{k ≤ N} a(k)`,
  `RH.WaveExplicit.psi1W_succ_sub`); `primeSum_bound_real` for real `x ≥ 2`;
* **`explicitInput_wave`**: an odd Hecke wave with its zeros on the line (`RH.WaveExplicit.OnLine ψ`) is an `ExplicitInput`, so
  `primeSum_bound` contains the wave's `RH.WaveExplicit.primeSum_bound` (`wave_primeSum_bound`).

The proof is `RH.WaveExplicit.riesz_error_W` (`Riesz.lean`) with the wave's facts replaced by the fields of `ExplicitInput`:
Perron for the Riesz mean (`RH.PrimeErrors.riesz_perron`), OpenAI's `Rectangle.residues` on `[−⅛, 2] × [−T, T]` at a good height
`T ∈ [y³, y³ + 1]`, with the poles at the zeros (all on `Re s = ½`, `ExplicitInput.onLine`) and at `s = 0`, the pole of
`κ(s) = 1/(s(s + 1))`, residue `−(g′/g)(0) h` (`g(0) ≠ 0`); the zero sum `O(h √y log² y)` (`RH.NFExplicit.recip_bound_explicit`),
the left edge `O(√h y^{3/8})` (`RH.WaveExplicit.norm_left_edge_neg`), the horizontal edges and the tail `O(1)`
(`RH.WaveExplicit.norm_horizontal_neg`, `RH.PrimesInAP.norm_tail_f`).

**Triviality check.** `primeSum_bound` bounds a partial sum of `a` by `√N log² N`; the trivial bound for the curve's coefficients is
`Σ 2 log n ≈ 2N log N`, and nothing in `ExplicitInput` mentions partial sums: the content is the contour integral.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveExplicit

open Complex MeasureTheory Filter Topology Set RH.NFExplicit RH.PrimesInAP RH.WaveExplicit
open SelbergZeros.Perron (line line_re line_im line_cont κ factor avg avg_sub avg_const)
open SelbergZeros.Zeta (height height_pos)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral closedRect innerRect residues
  verticalEdge horizontalEdge xy)

namespace ExplicitInput

variable {g : ℂ → ℂ} {a : ℕ → ℂ}

/-- The kernel of `ψ₁(x + h) − ψ₁(x)`: `−g′/g(s) κ(s)((x + h)^{s+1} − x^{s+1})`. -/
def kernelI (g : ℂ → ℂ) (x h' : ℝ) : ℂ → ℂ := fKernel (fun z => -logDeriv g z) x h'

theorem summable_two (hI : ExplicitInput g a) : LSeriesSummable a 2 := by
  have := hI.summable.of_re_le_re (s' := (2 : ℂ)) (by simp; norm_num)
  exact this

theorem psi1_perron (hI : ExplicitInput g a) {y : ℝ} (hy : 0 < y) :
    psi1W a y = (y : ℂ) * avg (fun t => LSeries a (line 2 t) * factor y (line 2 t)) :=
  (RH.PrimeErrors.riesz_perron _ hI.summable_two hy).symm

theorem kernelI_eq (hI : ExplicitInput g a) {x h' : ℝ} (hx : 0 < x) (hxh : 0 < x + h') {z : ℂ}
    (hz : 3 / 2 < z.re) :
    kernelI g x h' z = ((x + h' : ℝ) : ℂ) * (LSeries a z * factor (x + h') z) -
      (x : ℂ) * (LSeries a z * factor x z) := by
  rw [kernelI, fKernel, hI.logDeriv_eq z hz, neg_neg, rieszDiff, factor, factor,
    Complex.cpow_add _ _ (ofReal_ne_zero.mpr hxh.ne'), Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one,
    cpow_one]
  ring

/-- **The Riesz difference is the kernel's mean on `Re s = 2`.** -/
theorem psi1_sub_eq (hI : ExplicitInput g a) {x h' : ℝ} (hx : 0 < x) (hh : 0 ≤ h') :
    psi1W a (x + h') - psi1W a x = avg (fun t => kernelI g x h' (line 2 t)) := by
  have hxh : 0 < x + h' := by linarith
  have hS := hI.summable
  have e : (fun t => kernelI g x h' (line 2 t)) = fun t =>
      ((x + h' : ℝ) : ℂ) * (LSeries a (line 2 t) * factor (x + h') (line 2 t)) -
        (x : ℂ) * (LSeries a (line 2 t) * factor x (line 2 t)) := by
    funext t; exact hI.kernelI_eq hx hxh (by rw [line_re]; norm_num)
  rw [e, avg_sub ((integrable_LSeries_factor_of' _ (by norm_num) hS hxh).const_mul _)
    ((integrable_LSeries_factor_of' _ (by norm_num) hS hx).const_mul _),
    avg_const, avg_const, ← hI.psi1_perron hxh, ← hI.psi1_perron hx]

theorem integrable_kernelI_two (hI : ExplicitInput g a) {x h' : ℝ} (hx : 0 < x) (hh : 0 ≤ h') :
    Integrable fun t => kernelI g x h' (line 2 t) := by
  have hxh : 0 < x + h' := by linarith
  have hS := hI.summable
  refine (((integrable_LSeries_factor_of' _ (by norm_num) hS hxh).const_mul
    (((x + h' : ℝ) : ℂ))).sub ((integrable_LSeries_factor_of' _ (by norm_num) hS hx).const_mul
      (x : ℂ))).congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply]
  exact (hI.kernelI_eq hx hxh (by rw [line_re]; norm_num)).symm

/-! ### The residues -/

theorem differentiableAt_logDeriv_of (hg : Differentiable ℂ g) {z : ℂ} (hz : g z ≠ 0) :
    DifferentiableAt ℂ (logDeriv g) z := by
  unfold logDeriv
  exact ((hg.analyticAt z).deriv.differentiableAt).div (hg z) hz

/-- **The residue at a zero `ρ` of order `m`**: `−m κ(ρ)((x + h)^{ρ+1} − x^{ρ+1})`. -/
theorem kernelI_residue_zero (hI : ExplicitInput g a) {x h' : ℝ} (hx : 0 < x) (hxh : 0 < x + h') {ρ : ℂ}
    (hρ0 : 0 < ρ.re) :
    Tendsto (fun z => kernelI g x h' z * (z - ρ)) (𝓝[≠] ρ)
      (𝓝 (-(analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h' ρ))) := by
  have hg := hI.entireOne
  have hord : meromorphicOrderAt g ρ = ((analyticOrderNatAt g ρ : ℤ) : WithTop ℤ) := by
    rw [(hg.1.analyticAt ρ).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (order_ne_top_of hg ρ)]
    rfl
  have hL := RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order (hg.1.analyticAt ρ).meromorphicAt hord
  have hk : ContinuousAt (fun z => κ z * rieszDiff x h' z) ρ :=
    (SelbergZeros.Perron.κ_diff hρ0).continuousAt.mul (differentiable_rieszDiff hx hxh).continuous.continuousAt
  have hlim := hL.neg.mul (hk.tendsto.mono_left nhdsWithin_le_nhds)
  have hv : -((analyticOrderNatAt g ρ : ℤ) : ℂ) * (κ ρ * rieszDiff x h' ρ) =
      -(analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h' ρ) := by push_cast; ring
  rw [hv] at hlim
  refine hlim.congr' (Eventually.of_forall fun z => ?_)
  simp only [kernelI, fKernel]
  ring

/-- **The residue at `s = 0`**, the pole of `κ`: `−(L′/L)(0) · h`. -/
theorem kernelI_residue_origin (hI : ExplicitInput g a) {x h' : ℝ} (hx : 0 < x) (hxh : 0 < x + h') :
    Tendsto (fun z => kernelI g x h' z * (z - 0)) (𝓝[≠] 0) (𝓝 (-logDeriv g 0 * (h' : ℂ))) := by
  have hc : ContinuousAt (fun z => -logDeriv g z * ((z + 1)⁻¹ * rieszDiff x h' z)) 0 := by
    refine ((differentiableAt_logDeriv_of hI.diff hI.zero_ne).continuousAt.neg).mul
      (ContinuousAt.mul ?_ (differentiable_rieszDiff hx hxh).continuous.continuousAt)
    exact (continuousAt_id.add continuousAt_const).inv₀ (by norm_num)
  have hval : -logDeriv g 0 * ((0 + 1)⁻¹ * rieszDiff x h' 0) = -logDeriv g 0 * (h' : ℂ) := by
    rw [rieszDiff, zero_add, inv_one, one_mul, cpow_one, cpow_one]
    push_cast; ring
  have ht := hc.tendsto
  rw [hval] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  simp only [kernelI, fKernel, κ, sub_zero]
  by_cases hz1 : z + 1 = 0
  · rw [hz1]; simp
  · field_simp

/-! ### The rectangle -/

/-- **The explicit formula of the wave on `[−⅛, 2] × [−T, T]`**, `T` a height with `L(σ ± iT) ≠ 0` on `−⅛ ≤ σ ≤ 2`: the poles
inside are `s = 0` and the zeros of the box, on `Re s = ½`. -/
theorem rect (hI : ExplicitInput g a) {x h' T : ℝ} (hx : 0 < x) (hxh : 0 < x + h')
    (hT : 0 < T) (hgood : ∀ σ : ℝ, -1 / 8 ≤ σ → σ ≤ 2 → g (σ + T * I) ≠ 0 ∧ g (σ - T * I) ≠ 0) :
    boundaryIntegral (kernelI g x h') (-1 / 8) 2 (-T) T =
      -logDeriv g 0 * (h' : ℂ) - ∑ ρ ∈ (zerosBox_finite_of _ hI.entireOne T).toFinset,
        (analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h' ρ) := by
  set Zs := (zerosBox_finite_of _ hI.entireOne T).toFinset with hZs
  have h0Z : (0 : ℂ) ∉ Zs := fun h0 => by
    rw [hZs, Set.Finite.mem_toFinset] at h0
    exact absurd h0.2.1 (by simp)
  have hZprops : ∀ ρ ∈ Zs, g ρ = 0 ∧ ρ.re = 1 / 2 ∧ -T < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    rw [hZs, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hz0, h0, -, him⟩ := hρ
    have hre := hI.onLine ρ (by linarith) hz0
    refine ⟨hz0, hre, lt_of_le_of_ne (neg_le_of_abs_le him) fun he => ?_,
      lt_of_le_of_ne (le_of_abs_le him) fun he => ?_⟩
    · have e : ρ = ((1 / 2 : ℝ) : ℂ) - T * I := by
        apply Complex.ext <;> simp [hre, ← he]
      rw [e] at hz0
      exact (hgood (1 / 2) (by norm_num) (by norm_num)).2 hz0
    · have e : ρ = ((1 / 2 : ℝ) : ℂ) + T * I := by
        apply Complex.ext <;> simp [hre, he]
      rw [e] at hz0
      exact (hgood (1 / 2) (by norm_num) (by norm_num)).1 hz0
  set r : ℂ → ℂ := fun p => if p = 0 then -logDeriv g 0 * (h' : ℂ) else
    -(analyticOrderNatAt g p : ℂ) * (κ p * rieszDiff x h' p) with hr
  have hres := residues (f := kernelI g x h') (s := insert 0 Zs) (r := r) (a := -1 / 8) (b := 2) (c := -T) (d := T)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [innerRect, mem_reProdIm, Complex.zero_re, Complex.zero_im, mem_Ioo]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, hT⟩⟩
      · obtain ⟨_, hre, h3, h4⟩ := hZprops p hp
        simp only [innerRect, mem_reProdIm, mem_Ioo, hre]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨h3, h4⟩⟩)
    (by
      intro z hz'
      have hzrect := hz'.1
      have hznot : z ∉ insert (0 : ℂ) Zs := hz'.2
      have hz0 : z ≠ 0 := fun h => hznot (h ▸ Finset.mem_insert_self _ _)
      have hzZ : z ∉ Zs := fun h => hznot (Finset.mem_insert_of_mem h)
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hzrect
      rw [Set.uIcc_of_le (by norm_num)] at hre
      rw [Set.uIcc_of_le (by linarith)] at him
      have hre1 : -1 / 2 < z.re := by linarith [hre.1]
      have hgz : g z ≠ 0 := by
        intro h0
        have hhalf := hI.onLine z hre1 h0
        refine hzZ ?_
        rw [hZs, Set.Finite.mem_toFinset]
        exact ⟨h0, by rw [hhalf]; norm_num, by rw [hhalf]; norm_num, abs_le.mpr ⟨him.1, him.2⟩⟩
      have hzm1 : z ≠ -1 := fun he => by rw [he] at hre1; norm_num at hre1
      have hd2 := differentiableAt_logDeriv_of hI.diff hgz
      have hd3 : DifferentiableAt ℂ κ z := kappa_differentiableAt hz0 hzm1
      have hd4 := differentiable_rieszDiff hx hxh z
      exact ((hd2.neg).mul (hd3.mul hd4)).differentiableWithinAt)
    (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [hr, if_pos rfl]; exact hI.kernelI_residue_origin hx hxh
      · have hp0 : p ≠ 0 := fun h => h0Z (h ▸ hp)
        obtain ⟨_, hre, _, _⟩ := hZprops p hp
        simp only [hr, if_neg hp0]
        exact hI.kernelI_residue_zero hx hxh (by rw [hre]; norm_num))
  rw [hres, Finset.sum_insert h0Z]
  simp only [hr, if_pos rfl]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p ≠ 0 := fun h => h0Z (h ▸ hp)
  simp [hp0]

/-! ### The Riesz difference, bounded -/

set_option maxHeartbeats 1600000 in
/-- **The Riesz explicit formula, bounded**: for `x ≥ 2`, `0 < h ≤ x`,
`‖ψ₁(x + h) − ψ₁(x)‖ ≤ C (h √(x + h) log²(x + h) + √h (x + h)^{3/8} + h + 1)`. -/
theorem riesz_error (hI : ExplicitInput g a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h' : ℝ, 2 ≤ x → 0 < h' →
    h' ≤ x → ‖psi1W a (x + h') - psi1W a x‖ ≤
      C * (h' * Real.sqrt (x + h') * Real.log (x + h') ^ 2 + Real.sqrt h' * (x + h') ^ (3 / 8 : ℝ) + h' + 1) := by
  obtain ⟨Cg, hCg, hgood⟩ := hI.good_height
  obtain ⟨Cd, hCd, hdens⟩ := hI.zero_density
  obtain ⟨Cℓ, hCℓ, hℓ⟩ := hI.logDeriv_left_line
  obtain ⟨K₀, hK₀, hl⟩ := RH.WaveExplicit.norm_left_edge_neg
  have hg := hI.entireOne
  have ha2 : LSeriesSummable a 2 := hI.summable_two
  set AΛ := ∑' n, ‖LSeries.term a 2 n‖ with hAΛ
  have hAΛ0 : 0 ≤ AΛ := tsum_nonneg fun n => norm_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the reciprocal sum
  have hz1 : 0 ≤ zsumR g 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [zsumR_eq_of g hg]; exact Finset.sum_nonneg fun ρ _ => by positivity
  set cr := zsumR g 1 (fun ρ => 1 / ‖ρ‖) / Real.log 2 ^ 2 + 6 * Cd * (1 / Real.log 2 + 1) with hcr
  have hcr0 : 0 ≤ cr := by positivity
  have hrec : ∀ T : ℝ, 2 ≤ T → zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ cr * Real.log T ^ 2 :=
    fun T hT => recip_bound_explicit g hg hCd hdens T hT
  -- the factor `Φ = −L′/L`
  set Φ : ℂ → ℂ := fun z => -logDeriv g z with hΦ
  set CΦ := 8 * Cℓ with hCΦ
  have hCΦ0 : 0 ≤ CΦ := by positivity
  have hΦleft : ∀ t : ℝ, ‖Φ ((-1 / 8 : ℝ) + t * I)‖ ≤ CΦ * height t ^ (1 / 4 : ℝ) := by
    intro t
    rw [hΦ, norm_neg]
    calc ‖logDeriv g ((-1 / 8 : ℝ) + t * I)‖ ≤ Cℓ * Real.log (|t| + 2) := (hℓ t).2
      _ ≤ Cℓ * (8 * height t ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left (log_le_height t) hCℓ
      _ = CΦ * height t ^ (1 / 4 : ℝ) := by rw [hCΦ]; ring
  have hΦ2 : ∀ t : ℝ, ‖Φ (line 2 t)‖ ≤ AΛ := by
    intro t
    show ‖-logDeriv g (line 2 t)‖ ≤ AΛ
    rw [hI.logDeriv_eq _ (by rw [line_re]; norm_num), neg_neg]
    exact norm_LSeries_le_of a ha2 t
  set L0 := ‖logDeriv g 0‖ with hL0
  refine ⟨16 * cr + K₀ * CΦ + 16 * Cg + 2 * AΛ + L0, by positivity, fun x h' hx hh0 hhx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hh : 0 ≤ h' := hh0.le
  have hy2 : 2 ≤ x + h' := by linarith
  have hy1 : 1 ≤ x + h' := by linarith
  have hy0 : 0 < x + h' := by linarith
  obtain ⟨h8y, hpow4⟩ := cube_facts hy2
  have hY2 : 2 ≤ (x + h') ^ 3 := by linarith
  obtain ⟨T, hT1, hT2, hTb⟩ := hgood ((x + h') ^ 3) hY2
  have hT0 : 0 < T := by linarith
  have hT1' : 1 ≤ T := by linarith
  have hTn : ∀ σ : ℝ, -1 / 8 ≤ σ → σ ≤ 2 → g (σ + T * I) ≠ 0 ∧ g (σ - T * I) ≠ 0 := fun σ h1 h2 =>
    ⟨(hTb σ h1 h2).1.1, (hTb σ h1 h2).2.1⟩
  have hrect := hI.rect (h' := h') hx0 hy0 hT0 hTn
  rw [boundaryIntegral] at hrect
  have hpsi := hI.psi1_sub_eq hx0 hh
  set S := ∑ ρ ∈ (zerosBox_finite_of _ hI.entireOne T).toFinset,
    (analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h' ρ) with hS
  set R0 := -logDeriv g 0 * (h' : ℂ) with hR0
  set V₂ := verticalEdge (kernelI g x h') 2 (-T) T with hV₂
  set V₁ := verticalEdge (kernelI g x h') (-1 / 8) (-T) T with hV₁
  set H := horizontalEdge (kernelI g x h') (-T) (-1 / 8) 2 - horizontalEdge (kernelI g x h') T (-1 / 8) 2
    with hH
  set Av := avg (fun t => kernelI g x h' (line 2 t)) with hAv
  have hid : psi1W a (x + h') - psi1W a x = R0 - S + V₁ - H + (Av - V₂) := by
    rw [hpsi]
    linear_combination hrect
  -- the zero sum
  have hSb : ‖S‖ ≤ 16 * cr * (h' * Real.sqrt (x + h') * Real.log (x + h') ^ 2) := by
    have h1 : ‖S‖ ≤ h' * (x + h') ^ (1 / 2 : ℝ) * zsumR g T (fun ρ => 1 / ‖ρ‖) := by
      rw [hS, zsumR_eq_of g hI.entireOne, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
      have hmem := (Set.Finite.mem_toFinset _).mp hρ
      have hre := hI.onLine ρ (by linarith [hmem.2.1]) hmem.1
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt g ρ : ℝ) * ‖κ ρ * rieszDiff x h' ρ‖
          ≤ (analyticOrderNatAt g ρ : ℝ) * (h' * (x + h') ^ (1 / 2 : ℝ) * (1 / ‖ρ‖)) :=
            mul_le_mul_of_nonneg_left (norm_kappa_rieszDiff_half hx0 hh hre) (Nat.cast_nonneg _)
        _ = h' * (x + h') ^ (1 / 2 : ℝ) * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖)) := by ring
    have h2 := hrec T (by linarith)
    have hlogT := log_le_four_log hy2 hT0 (by linarith)
    have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1'
    have h4 : Real.log T ^ 2 ≤ 16 * Real.log (x + h') ^ 2 := by
      calc Real.log T ^ 2 ≤ (4 * Real.log (x + h')) ^ 2 := pow_le_pow_left₀ hlogT0 hlogT 2
        _ = 16 * Real.log (x + h') ^ 2 := by ring
    have h3 : zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ cr * (16 * Real.log (x + h') ^ 2) :=
      h2.trans (mul_le_mul_of_nonneg_left h4 hcr0)
    rw [← Real.sqrt_eq_rpow] at h1
    calc ‖S‖ ≤ h' * Real.sqrt (x + h') * zsumR g T (fun ρ => 1 / ‖ρ‖) := h1
      _ ≤ h' * Real.sqrt (x + h') * (cr * (16 * Real.log (x + h') ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * cr * (h' * Real.sqrt (x + h') * Real.log (x + h') ^ 2) := by ring
  -- the left edge
  have hV₁b : ‖V₁‖ ≤ K₀ * CΦ * (Real.sqrt h' * (x + h') ^ (3 / 8 : ℝ)) := by
    have h1 := hl Φ CΦ hCΦ0 hΦleft x h' hx0 hh hhx T hT0.le
    calc ‖V₁‖ ≤ K₀ * CΦ * Real.sqrt h' * (x + h') ^ (3 / 8 : ℝ) := h1
      _ = K₀ * CΦ * (Real.sqrt h' * (x + h') ^ (3 / 8 : ℝ)) := by ring
  -- the horizontal edges
  have hHb : ‖H‖ ≤ 16 * Cg := by
    obtain ⟨B, hB⟩ : ∃ B, B = Cg * Real.log ((x + h') ^ 3 + 3) ^ 2 := ⟨_, rfl⟩
    have hb : ∀ σ : ℝ, -1 / 8 ≤ σ → σ ≤ 2 → ‖Φ (σ + T * I)‖ ≤ B ∧ ‖Φ (σ - T * I)‖ ≤ B := by
      intro σ h1 h2
      rw [hΦ, norm_neg, norm_neg, hB]
      exact ⟨(hTb σ h1 h2).1.2, (hTb σ h1 h2).2.2⟩
    have h1 := RH.WaveExplicit.norm_horizontal_neg Φ hx0 hh hy1 hT1' hb
    have hlog : Real.log ((x + h') ^ 3 + 3) ≤ 4 * Real.log (x + h') := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow4
    have hlog2 : Real.log (x + h') ≤ x + h' := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have hlog0 : 0 ≤ Real.log ((x + h') ^ 3 + 3) := Real.log_nonneg (by nlinarith)
    have hBb : B ≤ 16 * Cg * (x + h') ^ 2 := by
      have h5 : Real.log ((x + h') ^ 3 + 3) ≤ 4 * (x + h') := by linarith
      have h6 : Real.log ((x + h') ^ 3 + 3) ^ 2 ≤ 16 * (x + h') ^ 2 := by
        calc _ ≤ (4 * (x + h')) ^ 2 := pow_le_pow_left₀ hlog0 h5 2
          _ = 16 * (x + h') ^ 2 := by ring
      calc B = Cg * Real.log ((x + h') ^ 3 + 3) ^ 2 := hB
        _ ≤ Cg * (16 * (x + h') ^ 2) := mul_le_mul_of_nonneg_left h6 hCg
        _ = 16 * Cg * (x + h') ^ 2 := by ring
    have hy3 : (x + h') ^ (3 : ℝ) = (x + h') ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hy3] at h1
    have hpos3 : 0 < (x + h') ^ 3 := by positivity
    have hfrac := frac_cube_le hy2 hT1
    calc ‖H‖ ≤ B * (2 * (x + h') ^ 3 / T ^ 2) := h1
      _ ≤ (16 * Cg * (x + h') ^ 2) * (2 / (x + h') ^ 3) :=
          mul_le_mul hBb hfrac (by positivity) (by positivity)
      _ = 32 * Cg * (1 / (x + h')) := by field_simp; ring
      _ ≤ 32 * Cg * (1 / 2) := by
          gcongr
      _ = 16 * Cg := by ring
  -- the tail
  have hTlb : ‖Av - V₂‖ ≤ 2 * AΛ := by
    have := norm_tail_f Φ hAΛ0 hΦ2 hx0 hh (hI.integrable_kernelI_two hx0 hh) hT1'
    have hy3 : (x + h') ^ (3 : ℝ) ≤ T := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hT1
    calc ‖Av - V₂‖ ≤ 2 * AΛ * (x + h') ^ (3 : ℝ) / T := this
      _ ≤ 2 * AΛ := by rw [div_le_iff₀ hT0]; exact mul_le_mul_of_nonneg_left hy3 (by positivity)
  -- the pole at `0`
  have hR0b : ‖R0‖ = L0 * h' := by
    rw [hR0, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
  -- together
  set P := h' * Real.sqrt (x + h') * Real.log (x + h') ^ 2 with hP
  set Q := Real.sqrt h' * (x + h') ^ (3 / 8 : ℝ) with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hL00 : 0 ≤ L0 := norm_nonneg _
  rw [hid]
  have htri : ‖R0 - S + V₁ - H + (Av - V₂)‖ ≤ ‖R0‖ + ‖S‖ + ‖V₁‖ + ‖H‖ + ‖Av - V₂‖ := by
    have e1 := norm_add_le (R0 - S + V₁ - H) (Av - V₂)
    have e2 := norm_sub_le (R0 - S + V₁) H
    have e3 := norm_add_le (R0 - S) V₁
    have e4 := norm_sub_le R0 S
    linarith
  set Ctot := 16 * cr + K₀ * CΦ + 16 * Cg + 2 * AΛ + L0 with hCtot
  have hc1 : 16 * cr * P ≤ Ctot * P := mul_le_mul_of_nonneg_right (by rw [hCtot]; nlinarith) hP0
  have hc2 : K₀ * CΦ * Q ≤ Ctot * Q := mul_le_mul_of_nonneg_right (by rw [hCtot]; nlinarith) hQ0
  have hc3 : L0 * h' ≤ Ctot * h' := mul_le_mul_of_nonneg_right (by rw [hCtot]; nlinarith) hh
  have hc4 : 16 * Cg + 2 * AΛ ≤ Ctot * 1 := by rw [hCtot]; nlinarith
  calc ‖R0 - S + V₁ - H + (Av - V₂)‖ ≤ ‖R0‖ + ‖S‖ + ‖V₁‖ + ‖H‖ + ‖Av - V₂‖ := htri
    _ ≤ L0 * h' + 16 * cr * P + K₀ * CΦ * Q + 16 * Cg + 2 * AΛ := by rw [hR0b]; linarith
    _ ≤ Ctot * P + Ctot * Q + Ctot * h' + Ctot * 1 := by linarith
    _ = Ctot * (P + Q + h' + 1) := by ring

/-- **The prime sum**: `‖Σ_{k ≤ N} a(k)‖ ≤ C √N log² N` for `N ≥ 2` (`riesz_error` at `x = N`, `h = 1`, and
`RH.WaveExplicit.psi1W_succ_sub`). -/
theorem primeSum_bound (hI : ExplicitInput g a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
    ‖∑ k ∈ Finset.Icc 1 N, a k‖ ≤ C * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨C, hC, hR⟩ := hI.riesz_error
  refine ⟨20 * C, by positivity, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hb := hR N 1 hN2 one_pos (by linarith)
  rw [psi1W_succ_sub] at hb
  -- the four terms, each `≤ c √N log² N`
  have hlog2 : (1 : ℝ) / 3 ≤ Real.log N ^ 2 := by
    have h1 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
    have h2 := Real.log_two_gt_d9
    nlinarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hsq1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by linarith)
  have hsqN : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt N := by
    rw [show (2 : ℝ) * Real.sqrt N = Real.sqrt (4 * N) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log N := by
    rw [← Real.log_rpow hN0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlogN10 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hX := Real.sqrt_nonneg (N : ℝ)
  have t1 : 1 * Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ^ 2 ≤ 8 * (Real.sqrt N * Real.log N ^ 2) := by
    have := pow_le_pow_left₀ hlogN10 hlogN1 2
    calc 1 * Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ^ 2
        ≤ (2 * Real.sqrt N) * (2 * Real.log N) ^ 2 := by
          rw [one_mul]; exact mul_le_mul hsqN this (by positivity) (by positivity)
      _ = 8 * (Real.sqrt N * Real.log N ^ 2) := by ring
  have t2 : Real.sqrt 1 * ((N : ℝ) + 1) ^ (3 / 8 : ℝ) ≤ 6 * (Real.sqrt N * Real.log N ^ 2) := by
    have h1 : ((N : ℝ) + 1) ^ (3 / 8 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.sqrt_one, one_mul]
    nlinarith
  have t3 : (1 : ℝ) + 1 ≤ 6 * (Real.sqrt N * Real.log N ^ 2) := by nlinarith
  have hN1 : ((N : ℝ) + 1) = (N : ℝ) + 1 := rfl
  calc ‖∑ k ∈ Finset.Icc 1 N, a k‖
      ≤ C * (1 * Real.sqrt ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) ^ 2 +
          Real.sqrt 1 * ((N : ℝ) + 1) ^ (3 / 8 : ℝ) + 1 + 1) := hb
    _ ≤ C * (8 * (Real.sqrt N * Real.log N ^ 2) + 6 * (Real.sqrt N * Real.log N ^ 2) +
          6 * (Real.sqrt N * Real.log N ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        linarith
    _ = 20 * C * Real.sqrt N * Real.log N ^ 2 := by ring

/-- **The same for real `x ≥ 2`**: `‖Σ_{n ≤ x} a(n)‖ ≤ C √x log² x`. -/
theorem primeSum_bound_real (hI : ExplicitInput g a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    ‖∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k‖ ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C, hC, hB⟩ := hI.primeSum_bound
  refine ⟨C, hC, fun x hx => ?_⟩
  have hN : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN2 : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hl0 : 0 ≤ Real.log ⌊x⌋₊ := Real.log_nonneg (by linarith)
  have hl : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log (by linarith) hNx
  refine (hB _ hN).trans ?_
  have h1 : Real.sqrt ⌊x⌋₊ ≤ Real.sqrt x := Real.sqrt_le_sqrt hNx
  have h2 : Real.log ⌊x⌋₊ ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hl0 hl 2
  calc C * Real.sqrt ⌊x⌋₊ * Real.log ⌊x⌋₊ ^ 2 = C * (Real.sqrt ⌊x⌋₊ * Real.log ⌊x⌋₊ ^ 2) := by ring
    _ ≤ C * (Real.sqrt x * Real.log x ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)) hC
    _ = C * Real.sqrt x * Real.log x ^ 2 := by ring

end ExplicitInput

/-! ### The wave is an instance -/

section Wave

open RH.BilliardBound RH.WavePrimeDoor

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **An odd Hecke wave with its zeros on the line is an `ExplicitInput`**: `Lw h` with `Λ_ψ = satakeVM (bw h)`. -/
theorem explicitInput_wave (h : HeckeWave ψ s lam) (hz : OnLine ψ) : ExplicitInput (Lw h) (satakeVM (bw h)) where
  diff := differentiable_Lw h
  one_ne := Lw_one_ne h
  zero_ne := Lw_zero_ne h
  growth := Lw_growth h
  lower := Lw_lower h
  onLine := fun _ hρ h0 => Lw_zero_re h hz (by linarith) h0
  summable := summable_satakeVM_seven_fourths h
  logDeriv_eq := fun _ hu => logDeriv_Lw h hu

/-- The wave's prime sum, from the general statement: `‖Σ_{k ≤ N} Λ_ψ(k)‖ ≤ C √N log² N` under `OnLine ψ`. -/
theorem wave_primeSum_bound (h : HeckeWave ψ s lam) (hz : OnLine ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
    ‖∑ k ∈ Finset.Icc 1 N, satakeVM (bw h) k‖ ≤ C * Real.sqrt N * Real.log N ^ 2 :=
  (explicitInput_wave h hz).primeSum_bound

end Wave

end RH.CurveExplicit

end

#print axioms RH.CurveExplicit.ExplicitInput.rect
#print axioms RH.CurveExplicit.ExplicitInput.riesz_error
#print axioms RH.CurveExplicit.ExplicitInput.primeSum_bound
#print axioms RH.CurveExplicit.ExplicitInput.primeSum_bound_real
#print axioms RH.CurveExplicit.explicitInput_wave
#print axioms RH.CurveExplicit.wave_primeSum_bound
