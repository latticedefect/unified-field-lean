import Vendor.Whole.Dec26.NFExplicit.LogDerivBound
import Vendor.Whole.Dec24.PrimeErrors.MertensSqrt
import Vendor.Whole.Dec24.DensityFunctional.Rank
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

/-!
# Von Koch for every number field, by the Riesz mean (2026-12-26)

Tom: "Close both nodes", "Build explicit_formula for ψ_K and zero_density by Jensen, closing von Koch for K".

**`psiBoundK_all`**: for every number field `K`, `|ψ_K(x) − x| ≤ C √x log² x`; **`lcmBoundK_all`**: the same for
`log N(lcm of the ideals of norm ≤ x)`. Galois or not: the Galois case was `psiBoundK_galois` (OpenAI's Chebotarev
`psi_effective`), and the intake skeleton `plans_2026-12-13/nf_explicit` reached the rest through two `sorry` nodes, a
sharp explicit formula and the zero density. The zero density is `ZeroDensity.lean`; the explicit formula is not needed in
its sharp form. What is proved here is the **Riesz explicit formula** for the difference `ψ₁(x + h) − ψ₁(x)`, `ψ₁(y) =
Σ_{n ≤ y} Λ_K(n)(y − n)`, on the rectangle `[¼, 2] × [−T, T]` at a good height `T ∈ [y³, y³ + 1]`:

`ψ₁(x + h) − ψ₁(x) = ((x + h)² − x²)/2 − Σ_{|γ| < T} m_ρ ((x + h)^{ρ+1} − x^{ρ+1})/(ρ(ρ + 1)) + (edges)`,

so `|ψ₁(x + h) − ψ₁(x) − ((x + h)² − x²)/2| ≤ C (h √y log² y + √h y^{3/4} + 1)`, `y = x + h` (`riesz_error`). Since `ψ_K`
increases, `h ψ_K(x) ≤ ψ₁(x + h) − ψ₁(x) ≤ h ψ_K(x + h)` (`psi1_sub_bounds`), and `h = √x` gives von Koch.

Used by name:
* `RH.PrimeErrors.riesz_perron`: `x · (1/2π) ∫ L(a, 2 + it) x^{2+it}/((2+it)(3+it)) dt = Σ_{n ≤ x} a(n)(x − n)`, absolutely
  convergent: no truncated Perron formula;
* `RH.NFZeta.deriv_eq_of_convolution` with `RH.NFIdeals.idealCount_mul_log`: `L(Λ_K, s) = 1/(s − 1) − g′/g(s)` on `Re s > 1`;
* OpenAI's `Rectangle.residues`, with the residue `m_ρ` of `g′/g` at a zero (`RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order`);
* `IsContinuation.zero_re` (ERH for every continuation, `RH.AlpogePortErh.erh`): the zeros in the rectangle are on `Re s = ½`;
* `logDeriv_left_line`, `good_height` (`LogDerivBound.lean`, Zeta23's Jensen disc) for the edges;
* `recip_bound_of_density` with `zero_density`: `Σ_{|γ| ≤ T} m_ρ/|ρ| ≤ C log² T`.

On the left edge `|(x + h)^{s+1} − x^{s+1}| ≤ √(2|s + 1| h) (x + h)^{3/4}` (the geometric mean of the mean value bound and the
trivial one), so the edge is `O(√h y^{3/4})` and converges against `|g′/g| = O(log)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NFExplicit

open NumberField Complex MeasureTheory Filter Topology Set
open RH.NFIdeals RH.NFVonKoch
open SelbergZeros.Perron (line line_re line_im line_cont κ κ_diff factor avg factor_int factor_norm height_int
  avg_sub avg_const)
open SelbergZeros.Zeta (height height_pos)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral closedRect innerRect residues
  verticalEdge horizontalEdge xy)

variable (K : Type) [Field K] [NumberField K]

local notation "ΛK" => fun n : ℕ => ((vonMangoldtK K n : ℝ) : ℂ)

/-! ### `Λ_K` and `g′/g` -/

theorem lamK_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable ΛK s :=
  RH.NFZeta.LSeriesSummable_of_convolution K (vonMangoldtK K) (vonMangoldtK_nonneg K) (idealCount_mul_log K) hs

theorem ne_zero_of_one_lt (g : ℂ → ℂ) (hg : IsContinuation K g) {s : ℂ} (hs : 1 < s.re) : g s ≠ 0 := fun h => by
  have := zero_re_of K g hg (by linarith) h
  linarith

/-- `L(Λ_K, s) = 1/(s − 1) − g′/g(s)` on `Re s > 1` (`RH.NFZeta.deriv_eq_of_convolution`). -/
theorem LSeries_lamK_eq (g : ℂ → ℂ) (hg : IsContinuation K g) {s : ℂ} (hs : 1 < s.re) :
    LSeries ΛK s = 1 / (s - 1) - logDeriv g s := by
  have hd := RH.NFZeta.deriv_eq_of_convolution K (vonMangoldtK K) (vonMangoldtK_nonneg K) (idealCount_mul_log K) g
    hg.2.2 s hs
  rw [logDeriv_apply, hd, mul_div_cancel_left₀ _ (ne_zero_of_one_lt K g hg hs)]
  ring

theorem continuousAt_logDeriv (g : ℂ → ℂ) (hg : IsContinuation K g) {z : ℂ} (hz : g z ≠ 0) :
    ContinuousAt (logDeriv g) z := by
  unfold logDeriv
  exact ((hg.1.analyticAt z).deriv.continuousAt).div (hg.1.continuous.continuousAt) hz

theorem differentiableAt_logDeriv (g : ℂ → ℂ) (hg : IsContinuation K g) {z : ℂ} (hz : g z ≠ 0) :
    DifferentiableAt ℂ (logDeriv g) z := by
  unfold logDeriv
  exact ((hg.1.analyticAt z).deriv.differentiableAt).div (hg.1 z) hz

/-! ### The Riesz mean and Perron -/

/-- The Riesz mean of order one: `ψ₁(y) = Σ_{n ≤ y} Λ_K(n)(y − n)`. -/
def psi1 (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, vonMangoldtK K n * (y - n)

/-- **Perron for the Riesz mean of `Λ_K`** (`RH.PrimeErrors.riesz_perron`). -/
theorem psi1_perron {y : ℝ} (hy : 0 < y) :
    ((psi1 K y : ℝ) : ℂ) = (y : ℂ) * avg (fun t => LSeries ΛK (line 2 t) * factor y (line 2 t)) := by
  rw [RH.PrimeErrors.riesz_perron _ (lamK_summable K (s := 2) (by norm_num)) hy, psi1]
  push_cast
  rfl

theorem norm_LSeries_lamK_le (t : ℝ) : ‖LSeries ΛK (line 2 t)‖ ≤ ∑' n, ‖LSeries.term ΛK 2 n‖ := by
  have hsum := lamK_summable K (s := 2) (by norm_num)
  have heq : (fun n => ‖LSeries.term ΛK (line 2 t) n‖) = fun n => ‖LSeries.term ΛK 2 n‖ := by
    funext n; simp only [LSeries.norm_term_eq, line_re]; simp
  unfold LSeries
  calc ‖∑' n, LSeries.term ΛK (line 2 t) n‖ ≤ ∑' n, ‖LSeries.term ΛK (line 2 t) n‖ :=
        norm_tsum_le_tsum_norm (by rw [heq]; exact hsum.norm)
    _ = ∑' n, ‖LSeries.term ΛK 2 n‖ := by rw [heq]

theorem integrable_LSeries_factor {y : ℝ} (hy : 0 < y) :
    Integrable fun t => LSeries ΛK (line 2 t) * factor y (line 2 t) := by
  have hab : ∀ t : ℝ, LSeries.abscissaOfAbsConv ΛK < ((line 2 t).re : EReal) := by
    intro t
    have h := (lamK_summable K (s := ((3 / 2 : ℝ) : ℂ)) (by simp; norm_num)).abscissaOfAbsConv_le
    refine lt_of_le_of_lt h ?_
    simp only [Complex.ofReal_re, line_re]
    exact_mod_cast (by norm_num : (3 / 2 : ℝ) < 2)
  have hc : Continuous fun t => LSeries ΛK (line 2 t) * factor y (line 2 t) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((((LSeries_analyticOnNhd ΛK) (line 2 t) (hab t)).continuousAt.mul
        (SelbergZeros.Perron.factor_diff hy (by rw [line_re]; norm_num)).continuousAt).comp
          (line_cont 2).continuousAt : _)
  refine ((factor_int hy (by norm_num : (11 : ℝ) / 20 ≤ 2)).norm.const_mul
    (∑' n, ‖LSeries.term ΛK 2 n‖)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_LSeries_lamK_le K t) (norm_nonneg _)

/-! ### The kernel -/

/-- `(x + h)^{s+1} − x^{s+1}`. -/
def rieszDiff (x h : ℝ) (s : ℂ) : ℂ := ((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)

/-- The kernel of `ψ₁(x + h) − ψ₁(x)`: `(1/(s − 1) − g′/g(s)) ((x + h)^{s+1} − x^{s+1})/(s(s + 1))`. -/
def rieszKernel (g : ℂ → ℂ) (x h : ℝ) (s : ℂ) : ℂ := (1 / (s - 1) - logDeriv g s) * (κ s * rieszDiff x h s)

theorem differentiable_rieszDiff {x h : ℝ} (hx : 0 < x) (hxh : 0 < x + h) : Differentiable ℂ (rieszDiff x h) := by
  intro s
  unfold rieszDiff
  exact ((differentiableAt_id.add_const 1).const_cpow (Or.inl (ofReal_ne_zero.mpr hxh.ne'))).sub
    ((differentiableAt_id.add_const 1).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))

theorem rieszKernel_eq (g : ℂ → ℂ) (hg : IsContinuation K g) {x h : ℝ} (hx : 0 < x) (hxh : 0 < x + h) {s : ℂ}
    (hs : 1 < s.re) :
    rieszKernel g x h s = ((x + h : ℝ) : ℂ) * (LSeries ΛK s * factor (x + h) s) -
      (x : ℂ) * (LSeries ΛK s * factor x s) := by
  rw [rieszKernel, ← LSeries_lamK_eq K g hg hs, rieszDiff, factor, factor,
    Complex.cpow_add _ _ (ofReal_ne_zero.mpr hxh.ne'), Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one,
    cpow_one]
  ring

/-- **The Riesz difference is the kernel's mean on `Re s = 2`.** -/
theorem psi1_sub_eq (g : ℂ → ℂ) (hg : IsContinuation K g) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    ((psi1 K (x + h) - psi1 K x : ℝ) : ℂ) = avg (fun t => rieszKernel g x h (line 2 t)) := by
  have hxh : 0 < x + h := by linarith
  have e : (fun t => rieszKernel g x h (line 2 t)) = fun t =>
      ((x + h : ℝ) : ℂ) * (LSeries ΛK (line 2 t) * factor (x + h) (line 2 t)) -
        (x : ℂ) * (LSeries ΛK (line 2 t) * factor x (line 2 t)) := by
    funext t; exact rieszKernel_eq K g hg hx hxh (by rw [line_re]; norm_num)
  rw [e, avg_sub ((integrable_LSeries_factor K hxh).const_mul _) ((integrable_LSeries_factor K hx).const_mul _),
    avg_const, avg_const, ← psi1_perron K hxh, ← psi1_perron K hx]
  exact Complex.ofReal_sub _ _

theorem integrable_kernel_two (g : ℂ → ℂ) (hg : IsContinuation K g) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    Integrable fun t => rieszKernel g x h (line 2 t) := by
  have hxh : 0 < x + h := by linarith
  refine (((integrable_LSeries_factor K hxh).const_mul (((x + h : ℝ) : ℂ))).sub
    ((integrable_LSeries_factor K hx).const_mul (x : ℂ))).congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply]
  exact (rieszKernel_eq K g hg hx hxh (by rw [line_re]; norm_num)).symm

/-! ### The residues -/

/-- **The residue at `s = 1` is `((x + h)² − x²)/2`**: `g(1) ≠ 0`, so only `1/(s − 1)` has a pole. -/
theorem rieszKernel_residue_one (g : ℂ → ℂ) (hg : IsContinuation K g) {x h : ℝ} (hx : 0 < x) (hxh : 0 < x + h) :
    Tendsto (fun z => rieszKernel g x h z * (z - 1)) (𝓝[≠] 1) (𝓝 (κ 1 * rieszDiff x h 1)) := by
  have hc : ContinuousAt (fun z => (1 - (z - 1) * logDeriv g z) * (κ z * rieszDiff x h z)) 1 :=
    (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul
      (continuousAt_logDeriv K g hg hg.2.1))).mul
      ((κ_diff (by norm_num)).continuousAt.mul (differentiable_rieszDiff hx hxh).continuous.continuousAt)
  have ht := hc.tendsto
  simp only [sub_self, zero_mul, sub_zero, one_mul] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  simp only [rieszKernel]
  field_simp

/-- **The residue at a zero `ρ` of order `m` is `−m κ(ρ)((x + h)^{ρ+1} − x^{ρ+1})`**: the residue of `g′/g` is the order
(`RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order`). -/
theorem rieszKernel_residue_zero (g : ℂ → ℂ) (hg : IsContinuation K g) {x h : ℝ} (hx : 0 < x) (hxh : 0 < x + h)
    {ρ : ℂ} (hρ1 : ρ ≠ 1) (hρ0 : 0 < ρ.re) :
    Tendsto (fun z => rieszKernel g x h z * (z - ρ)) (𝓝[≠] ρ)
      (𝓝 (-(analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h ρ))) := by
  have hord : meromorphicOrderAt g ρ = ((analyticOrderNatAt g ρ : ℤ) : WithTop ℤ) := by
    rw [(hg.1.analyticAt ρ).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (order_ne_top K g hg ρ)]
    rfl
  have hL := RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order (hg.1.analyticAt ρ).meromorphicAt hord
  have hq : ContinuousAt (fun z => (z - ρ) / (z - 1)) ρ :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hρ1)
  have hq' := hq.tendsto
  simp only [sub_self, zero_div] at hq'
  have hk : ContinuousAt (fun z => κ z * rieszDiff x h z) ρ :=
    (κ_diff hρ0).continuousAt.mul (differentiable_rieszDiff hx hxh).continuous.continuousAt
  have hlim := ((hq'.mono_left nhdsWithin_le_nhds).sub hL).mul (hk.tendsto.mono_left nhdsWithin_le_nhds)
  have hv : (0 - ((analyticOrderNatAt g ρ : ℤ) : ℂ)) * (κ ρ * rieszDiff x h ρ) =
      -(analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h ρ) := by push_cast; ring
  rw [hv] at hlim
  refine hlim.congr' (Eventually.of_forall fun z => ?_)
  simp only [rieszKernel]
  ring

/-! ### The rectangle -/

/-- **The Riesz explicit formula on `[¼, 2] × [−T, T]`**, `T` a height where `g(σ ± iT) ≠ 0` on `¼ ≤ σ ≤ 2`: the poles
inside are `s = 1` and the zeros of the box, all on `Re s = ½` (ERH for every continuation). -/
theorem riesz_rect (g : ℂ → ℂ) (hg : IsContinuation K g) {x h T : ℝ} (hx : 0 < x) (hxh : 0 < x + h) (hT : 0 < T)
    (hgood : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → g (σ + T * I) ≠ 0 ∧ g (σ - T * I) ≠ 0) :
    boundaryIntegral (rieszKernel g x h) (1 / 4) 2 (-T) T =
      κ 1 * rieszDiff x h 1 - ∑ ρ ∈ (zerosBox_finite K g hg T).toFinset,
        (analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h ρ) := by
  set Zs := (zerosBox_finite K g hg T).toFinset with hZs
  have h1Z : (1 : ℂ) ∉ Zs := fun h => by
    rw [hZs, Set.Finite.mem_toFinset] at h
    exact absurd h.2.2.1 (by simp)
  have hZprops : ∀ ρ ∈ Zs, g ρ = 0 ∧ ρ.re = 1 / 2 ∧ -T < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    rw [hZs, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hz, h0, -, him⟩ := hρ
    have hre := zero_re_of K g hg h0 hz
    refine ⟨hz, hre, lt_of_le_of_ne (neg_le_of_abs_le him) fun he => ?_,
      lt_of_le_of_ne (le_of_abs_le him) fun he => ?_⟩
    · have e : ρ = ((1 / 2 : ℝ) : ℂ) - T * I := by
        apply Complex.ext <;> simp [hre, ← he]
      rw [e] at hz
      exact (hgood (1 / 2) (by norm_num) (by norm_num)).2 hz
    · have e : ρ = ((1 / 2 : ℝ) : ℂ) + T * I := by
        apply Complex.ext <;> simp [hre, he]
      rw [e] at hz
      exact (hgood (1 / 2) (by norm_num) (by norm_num)).1 hz
  set r : ℂ → ℂ := fun p => if p = 1 then κ 1 * rieszDiff x h 1 else
    -(analyticOrderNatAt g p : ℂ) * (κ p * rieszDiff x h p) with hr
  have hres := residues (f := rieszKernel g x h) (s := insert 1 Zs) (r := r) (a := 1 / 4) (b := 2) (c := -T) (d := T)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [innerRect, mem_reProdIm, Complex.one_re, Complex.one_im, mem_Ioo]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, hT⟩⟩
      · obtain ⟨_, hre, h3, h4⟩ := hZprops p hp
        simp only [innerRect, mem_reProdIm, mem_Ioo, hre]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨h3, h4⟩⟩)
    (by
      intro z hz
      have hzrect := hz.1
      have hznot : z ∉ insert (1 : ℂ) Zs := hz.2
      have hz1 : z ≠ 1 := fun h => hznot (h ▸ Finset.mem_insert_self _ _)
      have hzZ : z ∉ Zs := fun h => hznot (Finset.mem_insert_of_mem h)
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hzrect
      rw [Set.uIcc_of_le (by norm_num)] at hre
      rw [Set.uIcc_of_le (by linarith)] at him
      have hre0 : 0 < z.re := by linarith [hre.1]
      have hgz : g z ≠ 0 := by
        intro h0
        have hhalf := zero_re_of K g hg hre0 h0
        refine hzZ ?_
        rw [hZs, Set.Finite.mem_toFinset]
        exact ⟨h0, by rw [hhalf]; norm_num, by rw [hhalf]; norm_num, abs_le.mpr ⟨him.1, him.2⟩⟩
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) z :=
        (differentiableAt_const _).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz1)
      have hd2 := differentiableAt_logDeriv K g hg hgz
      have hd3 : DifferentiableAt ℂ κ z := κ_diff hre0
      have hd4 := differentiable_rieszDiff hx hxh z
      exact ((hd1.sub hd2).mul (hd3.mul hd4)).differentiableWithinAt)
    (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [hr, if_pos rfl]; exact rieszKernel_residue_one K g hg hx hxh
      · have hp1 : p ≠ 1 := fun h => h1Z (h ▸ hp)
        obtain ⟨_, hre, _, _⟩ := hZprops p hp
        simp only [hr, if_neg hp1]
        exact rieszKernel_residue_zero K g hg hx hxh hp1 (by rw [hre]; norm_num))
  rw [hres, Finset.sum_insert h1Z]
  simp only [hr, if_pos rfl]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : p ≠ 1 := fun h => h1Z (h ▸ hp)
  simp [hp1]

/-! ### The kernel's size -/

/-- The mean value bound: `‖(x + h)^{s+1} − x^{s+1}‖ ≤ ‖s + 1‖ h (x + h)^{Re s}` for `Re s ≥ 0`. -/
theorem norm_rieszDiff_le {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖rieszDiff x h s‖ ≤ ‖s + 1‖ * h * (x + h) ^ s.re := by
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [add_re, one_re, zero_re] at this
    linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun u : ℝ => (u : ℂ) ^ (s + 1))
    (f' := fun u : ℝ => (s + 1) * (u : ℂ) ^ (s + 1 - 1)) (s := Set.Icc x (x + h)) (x := x) (y := x + h)
    (C := ‖s + 1‖ * (x + h) ^ s.re)
    (fun u hu => (hasDerivAt_ofReal_cpow_const (hx.trans_le hu.1).ne' hs1).hasDerivWithinAt)
    (fun u hu => by
      have hu0 : 0 < u := hx.trans_le hu.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, add_sub_cancel_right]
      gcongr
      exact hu.2)
    (convex_Icc _ _) (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have e : ‖(x + h : ℝ) - x‖ = h := by rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh]
  rw [e] at key
  unfold rieszDiff
  calc _ ≤ ‖s + 1‖ * (x + h) ^ s.re * h := key
    _ = ‖s + 1‖ * h * (x + h) ^ s.re := by ring

/-- The trivial bound `‖(x + h)^{s+1} − x^{s+1}‖ ≤ 2 (x + h)^{Re s + 1}`. -/
theorem norm_rieszDiff_le' {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) {s : ℂ} (hs : -1 ≤ s.re) :
    ‖rieszDiff x h s‖ ≤ 2 * (x + h) ^ (s.re + 1) := by
  have hxh : 0 < x + h := by linarith
  unfold rieszDiff
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hxh, Complex.norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
  have : x ^ (s.re + 1) ≤ (x + h) ^ (s.re + 1) := Real.rpow_le_rpow hx.le (by linarith) (by linarith)
  linarith

/-- At a zero on the line: `‖κ(ρ)((x + h)^{ρ+1} − x^{ρ+1})‖ ≤ h √(x + h)/‖ρ‖`. -/
theorem norm_kappa_rieszDiff_half {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖κ ρ * rieszDiff x h ρ‖ ≤ h * (x + h) ^ (1 / 2 : ℝ) * (1 / ‖ρ‖) := by
  have hρ0 : 0 < ‖ρ‖ := by have := Complex.re_le_norm ρ; linarith
  have hρ1 : 0 < ‖ρ + 1‖ := by have := Complex.re_le_norm (ρ + 1); rw [add_re, one_re] at this; linarith
  have hD := norm_rieszDiff_le hx hh (s := ρ) (by rw [hρ]; norm_num)
  rw [hρ] at hD
  have h0 := hρ0.ne'
  have h1 := hρ1.ne'
  rw [norm_mul, κ, norm_inv, norm_mul]
  calc (‖ρ‖ * ‖ρ + 1‖)⁻¹ * ‖rieszDiff x h ρ‖
      ≤ (‖ρ‖ * ‖ρ + 1‖)⁻¹ * (‖ρ + 1‖ * h * (x + h) ^ (1 / 2 : ℝ)) := by gcongr
    _ = h * (x + h) ^ (1 / 2 : ℝ) * (1 / ‖ρ‖) := by field_simp

/-- On a horizontal edge `|Im s| ≥ T ≥ 1`, `¼ ≤ Re s ≤ 2`, `x + h ≥ 1`: `‖kernel‖ ≤ (1 + ‖g′/g‖) 2 (x + h)³/T²`. -/
theorem norm_rieszKernel_horizontal (g : ℂ → ℂ) {x h T : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hxh1 : 1 ≤ x + h)
    (hT : 1 ≤ T) {s : ℂ} (hs1 : 1 / 4 ≤ s.re) (hs2 : s.re ≤ 2) (hsT : T ≤ |s.im|) :
    ‖rieszKernel g x h s‖ ≤ (1 + ‖logDeriv g s‖) * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := by
  have hs0 : T ≤ ‖s‖ := hsT.trans (Complex.abs_im_le_norm s)
  have hs1' : T ≤ ‖s + 1‖ := hsT.trans (by simpa using Complex.abs_im_le_norm (s + 1))
  have hsm : T ≤ ‖s - 1‖ := hsT.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hA : ‖1 / (s - 1) - logDeriv g s‖ ≤ 1 + ‖logDeriv g s‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_div, norm_one, div_le_one (by linarith)]
    linarith
  have hκ : ‖κ s‖ ≤ 1 / T ^ 2 := by
    rw [κ, norm_inv, norm_mul, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hD : ‖rieszDiff x h s‖ ≤ 2 * (x + h) ^ (3 : ℝ) :=
    (norm_rieszDiff_le' hx hh (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hxh1 (by linarith)) (by norm_num))
  rw [rieszKernel, norm_mul, norm_mul]
  calc ‖1 / (s - 1) - logDeriv g s‖ * (‖κ s‖ * ‖rieszDiff x h s‖)
      ≤ (1 + ‖logDeriv g s‖) * (1 / T ^ 2 * (2 * (x + h) ^ (3 : ℝ))) := by gcongr
    _ = (1 + ‖logDeriv g s‖) * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := by ring

/-- **The left edge, `Re s = ¼`**: `‖κ(s)((x + h)^{s+1} − x^{s+1})‖ ≤ 10 √h (x + h)^{3/4} (1 + |t|)^{−3/2}`, the geometric
mean of `norm_rieszDiff_le` and `norm_rieszDiff_le'`. -/
theorem norm_kappa_rieszDiff_left {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (t : ℝ) :
    ‖κ ((1 / 4 : ℝ) + t * I) * rieszDiff x h ((1 / 4 : ℝ) + t * I)‖ ≤
      10 * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ)) := by
  set s : ℂ := (1 / 4 : ℝ) + t * I with hs
  have hxh : 0 < x + h := by linarith
  have hsre : s.re = 1 / 4 := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hu : height t = 1 + |t| := rfl
  have hu1 : 1 ≤ height t := by rw [hu]; linarith [abs_nonneg t]
  have hn1 : height t ≤ 5 * ‖s‖ := by
    have h1 := Complex.abs_im_le_norm s
    have h2 := Complex.abs_re_le_norm s
    rw [hsim] at h1
    rw [hsre, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h2
    rw [hu]; linarith
  have hn2 : height t ≤ 2 * ‖s + 1‖ := by
    have h1 := Complex.abs_im_le_norm (s + 1)
    have h2 := Complex.abs_re_le_norm (s + 1)
    rw [add_im, one_im, add_zero, hsim] at h1
    rw [add_re, one_re, hsre, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4 + 1)] at h2
    rw [hu]; linarith
  have hs0 : 0 < ‖s‖ := by linarith
  have hs1 : 0 < ‖s + 1‖ := by linarith
  have hP := norm_rieszDiff_le hx hh (s := s) (by rw [hsre]; norm_num)
  have hQ := norm_rieszDiff_le' hx hh (s := s) (by rw [hsre]; norm_num)
  rw [hsre] at hP hQ
  set D := ‖rieszDiff x h s‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hD2 : D ^ 2 ≤ (‖s + 1‖ * h * (x + h) ^ (1 / 4 : ℝ)) * (2 * (x + h) ^ (1 / 4 + 1 : ℝ)) := by
    rw [sq]; exact mul_le_mul hP hQ hD0 (by positivity)
  have hXp : (x + h) ^ (1 / 4 : ℝ) * (x + h) ^ (1 / 4 + 1 : ℝ) = (x + h) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hxh]; norm_num
  have hκ : ‖κ s‖ = 1 / (‖s‖ * ‖s + 1‖) := by rw [κ, norm_inv, norm_mul, one_div]
  have hu3 : height t ^ (-(3 : ℝ)) = 1 / height t ^ 3 := by
    rw [Real.rpow_neg (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hcube : height t ^ 3 / 50 ≤ ‖s‖ ^ 2 * ‖s + 1‖ := by
    have := mul_le_mul (mul_le_mul hn1 hn1 (by linarith) (by linarith)) hn2 (by linarith) (by positivity)
    nlinarith
  have hsq : (‖κ s‖ * D) ^ 2 ≤ 100 * h * (x + h) ^ (3 / 2 : ℝ) * height t ^ (-(3 : ℝ)) := by
    rw [mul_pow, hκ, hu3]
    have hp3 : 0 < height t ^ 3 / 50 := by positivity
    calc (1 / (‖s‖ * ‖s + 1‖)) ^ 2 * D ^ 2
        ≤ (1 / (‖s‖ * ‖s + 1‖)) ^ 2 * ((‖s + 1‖ * h * (x + h) ^ (1 / 4 : ℝ)) * (2 * (x + h) ^ (1 / 4 + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = 2 * h * (x + h) ^ (3 / 2 : ℝ) / (‖s‖ ^ 2 * ‖s + 1‖) := by
          rw [← hXp]; field_simp
      _ ≤ 2 * h * (x + h) ^ (3 / 2 : ℝ) / (height t ^ 3 / 50) := by gcongr
      _ = 100 * h * (x + h) ^ (3 / 2 : ℝ) * (1 / height t ^ 3) := by field_simp; ring
  have hR0 : 0 ≤ 10 * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ)) := by positivity
  have e1 : ((x + h) ^ (3 / 4 : ℝ)) ^ 2 = (x + h) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxh.le]; norm_num
  have e2 : (height t ^ (-(3 / 2 : ℝ))) ^ 2 = height t ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hRsq : (10 * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ))) ^ 2 =
      100 * h * (x + h) ^ (3 / 2 : ℝ) * height t ^ (-(3 : ℝ)) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hh, e1, e2]; norm_num
  rw [norm_mul]
  exact (pow_le_pow_iff_left₀ (by positivity) hR0 (by norm_num)).mp (hsq.trans hRsq.symm.le)

/-- `log(|t| + 2) ≤ 8 (1 + |t|)^{1/4}`. -/
theorem log_le_height (t : ℝ) : Real.log (|t| + 2) ≤ 8 * height t ^ (1 / 4 : ℝ) := by
  have hu : height t = 1 + |t| := rfl
  have hu0 : 0 < height t := by rw [hu]; positivity
  have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ |t| + 2) (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : (|t| + 2) ^ (1 / 4 : ℝ) ≤ (2 * height t) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by rw [hu]; linarith [abs_nonneg t]) (by norm_num)
  have h3 : (2 * height t) ^ (1 / 4 : ℝ) ≤ 2 * height t ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hu0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc Real.log (|t| + 2) ≤ (|t| + 2) ^ (1 / 4 : ℝ) / (1 / 4) := h1
    _ = 4 * (|t| + 2) ^ (1 / 4 : ℝ) := by ring
    _ ≤ 4 * (2 * height t ^ (1 / 4 : ℝ)) := by gcongr; exact h2.trans h3
    _ = 8 * height t ^ (1 / 4 : ℝ) := by ring

/-- **The kernel on the left edge**: `‖kernel(¼ + it)‖ ≤ C √h (x + h)^{3/4} (1 + |t|)^{−5/4}`. -/
theorem norm_rieszKernel_left (g : ℂ → ℂ) (hg : IsContinuation K g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, 0 < x → 0 ≤ h →
    ∀ t : ℝ, ‖rieszKernel g x h ((1 / 4 : ℝ) + t * I)‖ ≤
      C * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨C, hC, hL⟩ := logDeriv_left_line K g hg
  refine ⟨10 * (4 / 3 + 8 * C), by positivity, fun x h hx hh t => ?_⟩
  set s : ℂ := (1 / 4 : ℝ) + t * I with hs
  have hu0 : 0 < height t := height_pos t
  have hq1 : 1 ≤ height t ^ (1 / 4 : ℝ) := Real.one_le_rpow (by unfold height; linarith [abs_nonneg t]) (by norm_num)
  have hsm : 3 / 4 ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = -3 / 4 := by simp [hs]; norm_num
    have := Complex.abs_re_le_norm (s - 1)
    rw [hre] at this
    norm_num at this
    linarith
  have hA : ‖1 / (s - 1) - logDeriv g s‖ ≤ (4 / 3 + 8 * C) * height t ^ (1 / 4 : ℝ) := by
    have h1 : ‖1 / (s - 1)‖ ≤ 4 / 3 := by
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
    have h2 : ‖logDeriv g s‖ ≤ C * (8 * height t ^ (1 / 4 : ℝ)) :=
      (hL t).2.trans (mul_le_mul_of_nonneg_left (log_le_height t) hC)
    calc ‖1 / (s - 1) - logDeriv g s‖ ≤ ‖1 / (s - 1)‖ + ‖logDeriv g s‖ := norm_sub_le _ _
      _ ≤ 4 / 3 * height t ^ (1 / 4 : ℝ) + C * (8 * height t ^ (1 / 4 : ℝ)) := by nlinarith
      _ = (4 / 3 + 8 * C) * height t ^ (1 / 4 : ℝ) := by ring
  have hK := norm_kappa_rieszDiff_left hx hh t
  have hpow : height t ^ (1 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ)) = height t ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_add hu0]; norm_num
  rw [rieszKernel, norm_mul]
  calc ‖1 / (s - 1) - logDeriv g s‖ * ‖κ s * rieszDiff x h s‖
      ≤ ((4 / 3 + 8 * C) * height t ^ (1 / 4 : ℝ)) *
          (10 * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ))) := by gcongr
    _ = 10 * (4 / 3 + 8 * C) * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) *
          (height t ^ (1 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ))) := by ring
    _ = 10 * (4 / 3 + 8 * C) * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(5 / 4 : ℝ)) := by rw [hpow]

/-! ### The edges -/

theorem norm_two_pi_complex : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos]

theorem norm_two_pi_I : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
  rw [norm_mul, Complex.norm_I, mul_one, norm_two_pi_complex]

/-- **The left edge is `O(√h (x + h)^{3/4})`**, uniformly in `T`. -/
theorem norm_left_edge_le (g : ℂ → ℂ) (hg : IsContinuation K g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, 0 < x → 0 ≤ h →
    ∀ T : ℝ, 0 ≤ T → ‖verticalEdge (rieszKernel g x h) (1 / 4) (-T) T‖ ≤ C * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := norm_rieszKernel_left K g hg
  have hint : Integrable fun t : ℝ => height t ^ (-(5 / 4 : ℝ)) := height_int (by norm_num)
  set I₀ := ∫ t : ℝ, height t ^ (-(5 / 4 : ℝ)) with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun t => (Real.rpow_pos_of_pos (height_pos t) _).le
  refine ⟨C * I₀ / (2 * Real.pi), by positivity, fun x h hx hh T hT => ?_⟩
  set M : ℝ := C * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hle : ‖∫ t in -T..T, rieszKernel g x h (xy (1 / 4) t)‖ ≤ M * I₀ := by
    calc ‖∫ t in -T..T, rieszKernel g x h (xy (1 / 4) t)‖ ≤ ∫ t in -T..T, M * height t ^ (-(5 / 4 : ℝ)) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (Eventually.of_forall fun t _ => hb x h hx hh t) ((hint.const_mul M).intervalIntegrable)
      _ ≤ ∫ t, M * height t ^ (-(5 / 4 : ℝ)) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_le_integral (hint.const_mul M)
            (Eventually.of_forall fun t => mul_nonneg hM0 (Real.rpow_pos_of_pos (height_pos t) _).le)
      _ = M * I₀ := by rw [integral_const_mul]
  rw [verticalEdge, norm_div, norm_two_pi_complex, div_le_iff₀ Real.two_pi_pos]
  calc ‖∫ t in -T..T, rieszKernel g x h (xy (1 / 4) t)‖ ≤ M * I₀ := hle
    _ = C * I₀ / (2 * Real.pi) * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * (2 * Real.pi) := by
        rw [hM]; field_simp

/-- **The horizontal edges**, where `‖g′/g‖ ≤ B`: `≤ (1 + B) 2 (x + h)³/T²`. -/
theorem norm_horizontal_le (g : ℂ → ℂ) {x h T B : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hxh1 : 1 ≤ x + h) (hT : 1 ≤ T)
    (hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → ‖logDeriv g (σ + T * I)‖ ≤ B ∧ ‖logDeriv g (σ - T * I)‖ ≤ B) :
    ‖horizontalEdge (rieszKernel g x h) (-T) (1 / 4) 2 - horizontalEdge (rieszKernel g x h) T (1 / 4) 2‖ ≤
      (1 + B) * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := by
  set W : ℝ := (1 + B) * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) with hW
  have hone : ∀ y : ℝ, |y| = T → (∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → ‖logDeriv g (xy σ y)‖ ≤ B) →
      ‖horizontalEdge (rieszKernel g x h) y (1 / 4) 2‖ ≤ W / 2 := by
    intro y hy hby
    have hbound : ∀ σ ∈ Set.uIoc (1 / 4 : ℝ) 2, ‖rieszKernel g x h (xy σ y)‖ ≤ W := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      have h1 := norm_rieszKernel_horizontal g hx hh hxh1 hT (s := xy σ y) (by simp; linarith [hσ.1])
        (by simp; linarith [hσ.2]) (by simp [hy])
      calc ‖rieszKernel g x h (xy σ y)‖ ≤ (1 + ‖logDeriv g (xy σ y)‖) * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := h1
        _ ≤ W := by
            rw [hW]
            gcongr
            exact hby σ (by linarith [hσ.1]) hσ.2
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hW0 : 0 ≤ W := le_trans (norm_nonneg _) (hbound 2 (by rw [Set.uIoc_of_le (by norm_num)]; norm_num))
    rw [horizontalEdge, norm_div, norm_two_pi_I, div_le_iff₀ Real.two_pi_pos]
    refine hint.trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 - 1 / 4)]
    nlinarith [Real.pi_gt_three]
  have hm := hone (-T) (by rw [abs_neg, abs_of_pos (by linarith)]) fun σ h1 h2 => by
    have e : xy σ (-T) = (σ : ℂ) - T * I := by simp [xy]; ring
    rw [e]; exact (hb σ h1 h2).2
  have hp := hone T (abs_of_pos (by linarith)) fun σ h1 h2 => (hb σ h1 h2).1
  calc _ ≤ ‖horizontalEdge (rieszKernel g x h) (-T) (1 / 4) 2‖ + ‖horizontalEdge (rieszKernel g x h) T (1 / 4) 2‖ :=
        norm_sub_le _ _
    _ ≤ W / 2 + W / 2 := add_le_add hm hp
    _ = W := by ring

/-- On `Re s = 2`, `|t| ≥ 1`: `‖kernel(2 + it)‖ ≤ 2 A (x + h)³/t²`, `A = Σ ‖Λ_K(n)‖/n²`. -/
theorem norm_kernel_two_le (g : ℂ → ℂ) (hg : IsContinuation K g) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) {t : ℝ}
    (ht : 1 ≤ |t|) :
    ‖rieszKernel g x h (line 2 t)‖ ≤ 2 * (∑' n, ‖LSeries.term ΛK 2 n‖) * (x + h) ^ (3 : ℝ) / t ^ 2 := by
  set s := line 2 t with hs
  have hsre : s.re = 2 := line_re 2 t
  have hsim : s.im = t := line_im 2 t
  have ht2 : 0 < t ^ 2 := by
    have : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
    positivity
  have hn1 : |t| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
  have hn2 : |t| ≤ ‖s + 1‖ := by
    have := Complex.abs_im_le_norm (s + 1); rw [add_im, one_im, add_zero, hsim] at this; exact this
  have hκ : ‖κ s‖ ≤ 1 / t ^ 2 := by
    rw [κ, norm_inv, norm_mul, ← one_div]
    refine one_div_le_one_div_of_le ht2 ?_
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  have hD : ‖rieszDiff x h s‖ ≤ 2 * (x + h) ^ (3 : ℝ) := by
    have := norm_rieszDiff_le' hx hh (s := s) (by rw [hsre]; norm_num)
    rw [hsre, show (2 : ℝ) + 1 = 3 by norm_num] at this
    exact this
  rw [rieszKernel, ← LSeries_lamK_eq K g hg (by rw [hsre]; norm_num), norm_mul, norm_mul]
  have hL := norm_LSeries_lamK_le K t
  calc ‖LSeries ΛK s‖ * (‖κ s‖ * ‖rieszDiff x h s‖)
      ≤ (∑' n, ‖LSeries.term ΛK 2 n‖) * (1 / t ^ 2 * (2 * (x + h) ^ (3 : ℝ))) := by gcongr
    _ = 2 * (∑' n, ‖LSeries.term ΛK 2 n‖) * (x + h) ^ (3 : ℝ) / t ^ 2 := by ring

theorem avg_eq_div' (f : ℝ → ℂ) : avg f = (∫ t, f t) / (2 * Real.pi) := by
  simp only [avg, Complex.real_smul]
  push_cast
  ring

/-- **The tail of the right edge**: `‖(1/2π) ∫_ℝ − (1/2π) ∫_{−T}^{T}‖ ≤ A (x + h)³/T`. -/
theorem norm_tail_le (g : ℂ → ℂ) (hg : IsContinuation K g) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x h : ℝ, 0 < x → 0 ≤ h →
    ∀ T : ℝ, 1 ≤ T → ‖avg (fun t => rieszKernel g x h (line 2 t)) - verticalEdge (rieszKernel g x h) 2 (-T) T‖ ≤
      A * (x + h) ^ (3 : ℝ) / T := by
  set A₀ := ∑' n, ‖LSeries.term ΛK 2 n‖ with hA₀
  have hA₀0 : 0 ≤ A₀ := tsum_nonneg fun n => norm_nonneg _
  refine ⟨2 * A₀, by positivity, fun x h hx hh T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  set f : ℝ → ℂ := fun t => rieszKernel g x h (line 2 t) with hf
  have hfi : Integrable f := integrable_kernel_two K g hg hx hh
  set M : ℝ := 2 * A₀ * (x + h) ^ (3 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hIoi : ∀ φ : ℝ → ℂ, (∀ t : ℝ, T < t → ‖φ t‖ ≤ M * t ^ (-2 : ℝ)) → ‖∫ t in Ioi T, φ t‖ ≤ M / T := by
    intro φ hφ
    have hint : IntegrableOn (fun t : ℝ => M * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hT0).const_mul M
    calc ‖∫ t in Ioi T, φ t‖ ≤ ∫ t in Ioi T, M * t ^ (-2 : ℝ) :=
          norm_integral_le_of_norm_le hint
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hφ t ht))
      _ = M / T := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT0]
          norm_num
          rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hbd : ∀ t : ℝ, T < t → ‖f t‖ ≤ M * t ^ (-2 : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith)]; linarith
    have h1 := norm_kernel_two_le K g hg hx hh ht1
    have e : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div]
    rw [e]
    calc ‖f t‖ ≤ 2 * A₀ * (x + h) ^ (3 : ℝ) / t ^ 2 := h1
      _ = M * (1 / t ^ 2) := by rw [hM]; ring
  have hbd' : ∀ t : ℝ, T < t → ‖f (-t)‖ ≤ M * t ^ (-2 : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ |-t| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
    have h1 := norm_kernel_two_le K g hg hx hh ht1
    have e : t ^ (-2 : ℝ) = 1 / (-t) ^ 2 := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div, neg_sq]
    rw [e]
    calc ‖f (-t)‖ ≤ 2 * A₀ * (x + h) ^ (3 : ℝ) / (-t) ^ 2 := h1
      _ = M * (1 / (-t) ^ 2) := by rw [hM]; ring
  -- `∫_ℝ f − ∫_{−T}^{T} f = ∫_{t < −T} f + ∫_{t > T} f`
  have hsplit : (∫ t, f t) - ∫ t in -T..T, f t = (∫ t in Ioi T, f (-t)) + ∫ t in Ioi T, f t := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := T) hfi.integrableOn hfi.integrableOn,
      ← intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T) hfi.integrableOn hfi.integrableOn,
      integral_comp_neg_Ioi T f]
    ring
  have hve : verticalEdge (rieszKernel g x h) 2 (-T) T = (∫ t in -T..T, f t) / (2 * Real.pi) := rfl
  rw [avg_eq_div', hve, ← sub_div, hsplit, norm_div, norm_two_pi_complex, div_le_iff₀ Real.two_pi_pos]
  calc ‖(∫ t in Ioi T, f (-t)) + ∫ t in Ioi T, f t‖ ≤ M / T + M / T :=
        (norm_add_le _ _).trans (add_le_add (hIoi _ hbd') (hIoi _ hbd))
    _ ≤ 2 * A₀ * (x + h) ^ (3 : ℝ) / T * (2 * Real.pi) := by
        rw [hM]
        have : 0 ≤ 2 * A₀ * (x + h) ^ (3 : ℝ) / T := by positivity
        nlinarith [Real.pi_gt_three]

/-! ### The Riesz difference -/

/-- `a P + b Q + c + d ≤ (a + b + c + d)(P + Q + 1)` for nonnegative reals. -/
theorem combine_le {a b c d P Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) : a * P + b * Q + c + d ≤ (a + b + c + d) * (P + Q + 1) := by
  nlinarith [mul_nonneg ha hQ, mul_nonneg hb hP, mul_nonneg hc hP, mul_nonneg hc hQ, mul_nonneg hd hP,
    mul_nonneg hd hQ]

/-- `log z ≤ 4 log y` for `0 < z ≤ y³ + 2`, `y ≥ 2`. -/
theorem log_le_four_log {y z : ℝ} (hy : 2 ≤ y) (hz : 0 < z) (hzy : z ≤ y ^ 3 + 2) :
    Real.log z ≤ 4 * Real.log y := by
  have hy0 : 0 < y := by linarith
  rw [← Real.log_rpow hy0, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine Real.log_le_log hz (hzy.trans ?_)
  have h8 : 8 ≤ y ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy 3]
  have e : y ^ 4 = y * y ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by positivity : (0 : ℝ) ≤ y ^ 3)]

/-- **The Riesz explicit formula, bounded**: for `x ≥ 2`, `0 < h ≤ x`,
`|ψ₁(x + h) − ψ₁(x) − ((x + h)² − x²)/2| ≤ C (h √(x + h) log²(x + h) + √h (x + h)^{3/4} + 1)`. The zeros give the first
term (`Σ m_ρ/|ρ| ≤ C log² T`, `T ≤ (x + h)³ + 1`), the left edge the second, the horizontal edges and the tail of the
right edge (`T ≥ (x + h)³`) the third. -/
theorem riesz_error (g : ℂ → ℂ) (hg : IsContinuation K g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
    |psi1 K (x + h) - psi1 K x - ((x + h) ^ 2 - x ^ 2) / 2| ≤
      C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) := by
  obtain ⟨Cg, hCg, hgood⟩ := good_height K g hg
  obtain ⟨Cr, hr⟩ := recip_bound_of_density K g hg (zero_density K g hg)
  obtain ⟨Cl, hCl, hl⟩ := norm_left_edge_le K g hg
  obtain ⟨A, hA, htail⟩ := norm_tail_le K g hg
  obtain ⟨Cr', hCr'⟩ : ∃ c, c = max Cr 0 := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr' := by rw [hCr']; exact le_max_right _ _
  have hCrle : Cr ≤ Cr' := by rw [hCr']; exact le_max_left _ _
  refine ⟨16 * Cr' + Cl + (2 + 32 * Cg) + A, by linarith, fun x h hx hh0 hhx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hh : 0 ≤ h := hh0.le
  have hy2 : 2 ≤ x + h := by linarith
  have hy1 : 1 ≤ x + h := by linarith
  have hy0 : 0 < x + h := by linarith
  have hY2 : 2 ≤ (x + h) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy2 3]
  obtain ⟨T, hT1, hT2, hTb⟩ := hgood ((x + h) ^ 3) hY2
  have hT0 : 0 < T := by linarith
  have hT1' : 1 ≤ T := by linarith
  have hTn : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → g (σ + T * I) ≠ 0 ∧ g (σ - T * I) ≠ 0 := fun σ h1 h2 =>
    ⟨(hTb σ h1 h2).1.1, (hTb σ h1 h2).2.1⟩
  have hrect := riesz_rect K g hg (h := h) hx0 hy0 hT0 hTn
  rw [boundaryIntegral] at hrect
  have hpsi := psi1_sub_eq K g hg hx0 hh
  have hk1 : κ 1 * rieszDiff x h 1 = ((((x + h) ^ 2 - x ^ 2) / 2 : ℝ) : ℂ) := by
    simp only [κ, rieszDiff]
    rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, cpow_natCast]
    push_cast
    ring
  set S := ∑ ρ ∈ (zerosBox_finite K g hg T).toFinset, (analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h ρ)
    with hS
  set V₂ := verticalEdge (rieszKernel g x h) 2 (-T) T with hV₂
  set V₁ := verticalEdge (rieszKernel g x h) (1 / 4) (-T) T with hV₁
  set H := horizontalEdge (rieszKernel g x h) (-T) (1 / 4) 2 - horizontalEdge (rieszKernel g x h) T (1 / 4) 2
    with hH
  set Av := avg (fun t => rieszKernel g x h (line 2 t)) with hAv
  have hid : ((psi1 K (x + h) - psi1 K x - ((x + h) ^ 2 - x ^ 2) / 2 : ℝ) : ℂ) = -S + V₁ - H + (Av - V₂) := by
    have hE : ((psi1 K (x + h) - psi1 K x - ((x + h) ^ 2 - x ^ 2) / 2 : ℝ) : ℂ) = Av - κ 1 * rieszDiff x h 1 := by
      rw [hk1, ← hpsi]; push_cast; ring
    linear_combination hE + hrect
  -- the zero sum
  have hSb : ‖S‖ ≤ 16 * Cr' * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) := by
    have h1 : ‖S‖ ≤ h * (x + h) ^ (1 / 2 : ℝ) * zsumR g T (fun ρ => 1 / ‖ρ‖) := by
      rw [hS, zsumR_eq K g hg, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
      have hmem := (Set.Finite.mem_toFinset _).mp hρ
      have hre := zero_re_of K g hg hmem.2.1 hmem.1
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt g ρ : ℝ) * ‖κ ρ * rieszDiff x h ρ‖
          ≤ (analyticOrderNatAt g ρ : ℝ) * (h * (x + h) ^ (1 / 2 : ℝ) * (1 / ‖ρ‖)) :=
            mul_le_mul_of_nonneg_left (norm_kappa_rieszDiff_half hx0 hh hre) (Nat.cast_nonneg _)
        _ = h * (x + h) ^ (1 / 2 : ℝ) * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖)) := by ring
    have h2 := hr T (by linarith)
    have hlogT := log_le_four_log hy2 hT0 (by linarith)
    have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1'
    have h4 : Real.log T ^ 2 ≤ 16 * Real.log (x + h) ^ 2 := by
      calc Real.log T ^ 2 ≤ (4 * Real.log (x + h)) ^ 2 := pow_le_pow_left₀ hlogT0 hlogT 2
        _ = 16 * Real.log (x + h) ^ 2 := by ring
    have h3 : zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ Cr' * (16 * Real.log (x + h) ^ 2) := by
      refine h2.trans ?_
      calc Cr * Real.log T ^ 2 ≤ Cr' * Real.log T ^ 2 := mul_le_mul_of_nonneg_right hCrle (sq_nonneg _)
        _ ≤ Cr' * (16 * Real.log (x + h) ^ 2) := mul_le_mul_of_nonneg_left h4 hCr0
    rw [← Real.sqrt_eq_rpow] at h1
    calc ‖S‖ ≤ h * Real.sqrt (x + h) * zsumR g T (fun ρ => 1 / ‖ρ‖) := h1
      _ ≤ h * Real.sqrt (x + h) * (Cr' * (16 * Real.log (x + h) ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * Cr' * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) := by ring
  -- the left edge
  have hV₁b : ‖V₁‖ ≤ Cl * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) := by
    have := hl x h hx0 hh T hT0.le
    calc ‖V₁‖ ≤ Cl * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := this
      _ = Cl * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) := by ring
  -- the horizontal edges
  have hHb : ‖H‖ ≤ 2 + 32 * Cg := by
    obtain ⟨B, hB⟩ : ∃ B, B = Cg * Real.log ((x + h) ^ 3 + 2) ^ 2 := ⟨_, rfl⟩
    have hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → ‖logDeriv g (σ + T * I)‖ ≤ B ∧ ‖logDeriv g (σ - T * I)‖ ≤ B :=
      fun σ h1 h2 => ⟨hB ▸ (hTb σ h1 h2).1.2, hB ▸ (hTb σ h1 h2).2.2⟩
    have h1 := norm_horizontal_le g hx0 hh hy1 hT1' hb
    have hlog := log_le_four_log hy2 (by positivity : (0 : ℝ) < (x + h) ^ 3 + 2) le_rfl
    have hlog2 : Real.log (x + h) ≤ x + h := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have hlog0 : 0 ≤ Real.log ((x + h) ^ 3 + 2) := Real.log_nonneg (by linarith)
    have hBb : B ≤ 16 * Cg * (x + h) ^ 2 := by
      have h5 : Real.log ((x + h) ^ 3 + 2) ≤ 4 * (x + h) := by linarith
      have h6 : Real.log ((x + h) ^ 3 + 2) ^ 2 ≤ 16 * (x + h) ^ 2 := by
        calc _ ≤ (4 * (x + h)) ^ 2 := pow_le_pow_left₀ hlog0 h5 2
          _ = 16 * (x + h) ^ 2 := by ring
      calc B = Cg * Real.log ((x + h) ^ 3 + 2) ^ 2 := hB
        _ ≤ Cg * (16 * (x + h) ^ 2) := mul_le_mul_of_nonneg_left h6 hCg
        _ = 16 * Cg * (x + h) ^ 2 := by ring
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hy3 : (x + h) ^ (3 : ℝ) = (x + h) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hy3] at h1
    have hpos3 : 0 < (x + h) ^ 3 := by positivity
    have hfrac : 2 * (x + h) ^ 3 / T ^ 2 ≤ 2 / (x + h) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) hpos3]
      have : (x + h) ^ 3 * (x + h) ^ 3 ≤ T * T := mul_le_mul hT1 hT1 hpos3.le hT0.le
      nlinarith
    have hy31 : 1 ≤ (x + h) ^ 3 := by linarith
    calc ‖H‖ ≤ (1 + B) * (2 * (x + h) ^ 3 / T ^ 2) := h1
      _ ≤ (1 + 16 * Cg * (x + h) ^ 2) * (2 / (x + h) ^ 3) :=
          mul_le_mul (by linarith) hfrac (by positivity) (by positivity)
      _ = 2 / (x + h) ^ 3 + 32 * Cg * (1 / (x + h)) := by field_simp; ring
      _ ≤ 2 + 32 * Cg := by
          have e1 : 2 / (x + h) ^ 3 ≤ 2 := by rw [div_le_iff₀ hpos3]; linarith
          have e2 : 1 / (x + h) ≤ 1 := by rw [div_le_iff₀ hy0]; linarith
          have e3 : 32 * Cg * (1 / (x + h)) ≤ 32 * Cg * 1 := mul_le_mul_of_nonneg_left e2 (by positivity)
          linarith
  -- the tail
  have hTlb : ‖Av - V₂‖ ≤ A := by
    have := htail x h hx0 hh T hT1'
    have hy3 : (x + h) ^ (3 : ℝ) ≤ T := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hT1
    calc ‖Av - V₂‖ ≤ A * (x + h) ^ (3 : ℝ) / T := this
      _ ≤ A := by rw [div_le_iff₀ hT0]; exact mul_le_mul_of_nonneg_left hy3 hA
  -- together
  have habs : |psi1 K (x + h) - psi1 K x - ((x + h) ^ 2 - x ^ 2) / 2| = ‖-S + V₁ - H + (Av - V₂)‖ := by
    rw [← hid, Complex.norm_real, Real.norm_eq_abs]
  have hP0 : 0 ≤ h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 := by positivity
  have hQ0 : 0 ≤ Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by positivity
  rw [habs]
  calc ‖-S + V₁ - H + (Av - V₂)‖ ≤ ‖S‖ + ‖V₁‖ + ‖H‖ + ‖Av - V₂‖ := by
        have e1 := norm_add_le (-S + V₁ - H) (Av - V₂)
        have e2 := norm_sub_le (-S + V₁) H
        have e3 := norm_add_le (-S) V₁
        rw [norm_neg] at e3
        linarith
    _ ≤ 16 * Cr' * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) + Cl * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) +
          (2 + 32 * Cg) + A := by linarith
    _ ≤ _ := combine_le (by linarith) hCl (by linarith) hA hP0 hQ0

/-! ### Monotonicity and von Koch -/

theorem psi1_eq_sum_max {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : ⌊y⌋₊ ≤ N) :
    psi1 K y = ∑ n ∈ Finset.Icc 1 N, vonMangoldtK K n * max (y - n) 0 := by
  have hsub := Finset.sum_subset (Finset.Icc_subset_Icc (le_refl 1) hN)
    (f := fun n => vonMangoldtK K n * max (y - n) 0) (fun n hn hnot => by
      have h1 : ¬ n ≤ ⌊y⌋₊ := fun h => hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
      have hn' : y < n := (Nat.floor_lt hy).mp (not_le.mp h1)
      rw [max_eq_right (by linarith), mul_zero])
  rw [← hsub, psi1]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : (n : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy)
  rw [max_eq_left (by linarith)]

theorem psiK_eq_sum_ind {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : ⌊y⌋₊ ≤ N) :
    psiK K y = ∑ n ∈ Finset.Icc 1 N, vonMangoldtK K n * (if (n : ℝ) ≤ y then 1 else 0) := by
  have hsub := Finset.sum_subset (Finset.Icc_subset_Icc (le_refl 1) hN)
    (f := fun n => vonMangoldtK K n * (if (n : ℝ) ≤ y then 1 else 0)) (fun n hn hnot => by
      have h1 : ¬ n ≤ ⌊y⌋₊ := fun h => hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
      have hn' : y < n := (Nat.floor_lt hy).mp (not_le.mp h1)
      rw [if_neg (by linarith), mul_zero])
  rw [← hsub, psiK]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : (n : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy)
  rw [if_pos this, mul_one]

/-- **`ψ_K` increases**: `h ψ_K(x) ≤ ψ₁(x + h) − ψ₁(x) ≤ h ψ_K(x + h)`. -/
theorem psi1_sub_bounds {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * psiK K x ≤ psi1 K (x + h) - psi1 K x ∧ psi1 K (x + h) - psi1 K x ≤ h * psiK K (x + h) := by
  set N := ⌊x + h⌋₊ with hN
  have hN1 : ⌊x⌋₊ ≤ N := Nat.floor_le_floor (by linarith)
  rw [psi1_eq_sum_max K (by linarith) (le_refl N), psi1_eq_sum_max K hx hN1, psiK_eq_sum_ind K hx hN1,
    psiK_eq_sum_ind K (by linarith) (le_refl N), ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun n _ => ?_
    have hΛ := vonMangoldtK_nonneg K n
    rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hΛ
    split_ifs with h1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith : x - (n : ℝ) ≤ 0), mul_zero, sub_zero]
      exact le_max_right _ _
  · refine Finset.sum_le_sum fun n _ => ?_
    have hΛ := vonMangoldtK_nonneg K n
    rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hΛ
    split_ifs with h1
    · rw [max_eq_left (by linarith), mul_one]
      have := le_max_left (x - (n : ℝ)) 0
      linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_zero, sub_zero]

/-- `√(√x) (2x)^{3/4} ≤ 2x`. -/
theorem sqrt_sqrt_mul_le {x : ℝ} (hx : 0 < x) : Real.sqrt (Real.sqrt x) * (2 * x) ^ (3 / 4 : ℝ) ≤ 2 * x := by
  have h1 : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
  have h2 : (2 * x) ^ (3 / 4 : ℝ) = 2 ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hx.le
  have h3 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hx]; norm_num
  rw [h1, h2]
  calc x ^ (1 / 4 : ℝ) * (2 ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) = 2 ^ (3 / 4 : ℝ) * (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) := by
        ring
    _ ≤ 2 * x := by rw [h4]; exact mul_le_mul_of_nonneg_right h3 hx.le

/-- **Von Koch for every number field**: `|ψ_K(x) − x| ≤ C √x log² x`. From `riesz_error` at `h = √x`, with
`h ψ_K(x) ≤ ψ₁(x + h) − ψ₁(x)` and `ψ₁(x) − ψ₁(x − h) ≤ h ψ_K(x)`. -/
theorem psiBoundK_of_continuation (g : ℂ → ℂ) (hg : IsContinuation K g) : PsiBoundK K := by
  obtain ⟨C, hC, hE⟩ := riesz_error K g hg
  refine ⟨1 / 2 + 11 * C, 16, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt x := ⟨_, rfl⟩
  rw [← hh]
  have hh0 : 0 < h := by rw [hh]; exact Real.sqrt_pos.mpr hx0
  have hh4 : 4 ≤ h := by
    rw [hh, show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : h * h = x := by rw [hh]; exact Real.mul_self_sqrt hx0.le
  have hhx : h ≤ x / 4 := by nlinarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hL2 : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hxL : x ≤ x * Real.log x ^ 2 := le_mul_of_one_le_right hx0.le hL2
  -- the two Riesz differences
  have hup := hE x h (by linarith) hh0 (by linarith)
  have hlo := hE (x - h) h (by linarith) hh0 (by linarith)
  rw [sub_add_cancel, ← hh] at hlo
  -- the sizes at `x + h ≤ 2x`
  have hy : x + h ≤ 2 * x := by linarith
  have hsy : Real.sqrt (x + h) ≤ 2 * h := by
    calc Real.sqrt (x + h) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * h := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), hh]
  have hly : Real.log (x + h) ≤ 2 * Real.log x := by
    rw [← Real.log_rpow hx0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hly0 : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  have hq : Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) ≤ 2 * x := by
    calc Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) ≤ Real.sqrt h * (2 * x) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hy (by norm_num)) (Real.sqrt_nonneg _)
      _ ≤ 2 * x := by rw [hh]; exact sqrt_sqrt_mul_le hx0
  have hq' : Real.sqrt h * x ^ (3 / 4 : ℝ) ≤ 2 * x := by
    calc Real.sqrt h * x ^ (3 / 4 : ℝ) ≤ Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)) (Real.sqrt_nonneg _)
      _ ≤ 2 * x := hq
  have hP : h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 ≤ 8 * (x * Real.log x ^ 2) := by
    have h4 : Real.log (x + h) ^ 2 ≤ 4 * Real.log x ^ 2 := by
      calc Real.log (x + h) ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hly0 hly 2
        _ = 4 * Real.log x ^ 2 := by ring
    calc h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 ≤ h * (2 * h) * (4 * Real.log x ^ 2) := by gcongr
      _ = 8 * ((h * h) * Real.log x ^ 2) := by ring
      _ = 8 * (x * Real.log x ^ 2) := by rw [hsq]
  have hE1 : C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) ≤
      C * (11 * (x * Real.log x ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hE2 : C * (h * h * Real.log x ^ 2 + Real.sqrt h * x ^ (3 / 4 : ℝ) + 1) ≤
      C * (11 * (x * Real.log x ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [hsq]; linarith
  have hup' := (abs_le.mp (hup.trans hE1)).2
  have hlo' := (abs_le.mp (hlo.trans hE2)).1
  -- `ψ_K` increases
  obtain ⟨hb1, -⟩ := psi1_sub_bounds K hx0.le hh0.le
  obtain ⟨-, hb2⟩ := psi1_sub_bounds K (x := x - h) (h := h) (by linarith) hh0.le
  rw [sub_add_cancel] at hb2
  have e1 : ((x + h) ^ 2 - x ^ 2) / 2 = h * x + h * (h / 2) := by ring
  have e2 : (x ^ 2 - (x - h) ^ 2) / 2 = h * x - h * (h / 2) := by ring
  rw [e1] at hup'
  rw [e2] at hlo'
  have hxQ : x * Real.log x ^ 2 = h * (h * Real.log x ^ 2) := by rw [← mul_assoc, hsq]
  have hCQ : C * (11 * (x * Real.log x ^ 2)) = h * (11 * C * (h * Real.log x ^ 2)) := by rw [hxQ]; ring
  have hhh : h * (h / 2) ≤ h * (h * Real.log x ^ 2 / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hh0.le
    have : h ≤ h * Real.log x ^ 2 := le_mul_of_one_le_right hh0.le hL2
    linarith
  have hup2 : h * (psiK K x - x) ≤ h * ((1 / 2 + 11 * C) * (h * Real.log x ^ 2)) := by
    have e : h * ((1 / 2 + 11 * C) * (h * Real.log x ^ 2)) =
        h * (h * Real.log x ^ 2 / 2) + h * (11 * C * (h * Real.log x ^ 2)) := by ring
    rw [e, mul_sub]
    linarith
  have hlo2 : h * (-((1 / 2 + 11 * C) * (h * Real.log x ^ 2))) ≤ h * (psiK K x - x) := by
    have e : h * (-((1 / 2 + 11 * C) * (h * Real.log x ^ 2))) =
        -(h * (h * Real.log x ^ 2 / 2)) - h * (11 * C * (h * Real.log x ^ 2)) := by ring
    rw [e, mul_sub]
    linarith
  have hupper := le_of_mul_le_mul_left hup2 hh0
  have hlower := le_of_mul_le_mul_left hlo2 hh0
  rw [abs_le]
  constructor
  · calc -((1 / 2 + 11 * C) * h * Real.log x ^ 2) = -((1 / 2 + 11 * C) * (h * Real.log x ^ 2)) := by ring
      _ ≤ psiK K x - x := hlower
  · calc psiK K x - x ≤ (1 / 2 + 11 * C) * (h * Real.log x ^ 2) := hupper
      _ = (1 / 2 + 11 * C) * h * Real.log x ^ 2 := by ring

/-- **Von Koch for every number field, Galois or not**: `|ψ_K(x) − x| ≤ C √x log² x`. -/
theorem psiBoundK_all : PsiBoundK K := by
  obtain ⟨g, hd, hg1, he, -⟩ := RH.InputJoins.DedekindFE.exists_continuation_erh_fe K
  exact psiBoundK_of_continuation K g ⟨hd, hg1, he⟩

/-- **Von Koch for every number field, in the `lcm` form**: `|log N(lcm of the ideals of norm ≤ x) − x| ≤ C √x log² x`. -/
theorem lcmBoundK_all : LcmBoundK K := (lcmBoundK_iff_psiBoundK K).mpr (psiBoundK_all K)

/-- The intake skeleton's assembly (`plans_2026-12-13/nf_explicit`), now with its two nodes closed: the hypotheses are not
used. -/
theorem lcmBoundK_of_criticalLine (_hCL : OpenAICriticalLine)
    (_hHecke : ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ), IsContinuation K g → HeckeFE K g ∧ FiniteOrder g)
    (K : Type) [Field K] [NumberField K] : LcmBoundK K :=
  lcmBoundK_all K

end RH.NFExplicit

end
