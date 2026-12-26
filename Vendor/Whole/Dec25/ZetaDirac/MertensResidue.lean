import Vendor.Whole.Dec25.ZetaDirac.ZetaPrime
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
import Vendor.Nov01.MoebiusDoor
import Vendor.Nov15.MertensOneSided
import Vendor.Nov05.Hardy

/-!
# The residue form of Mertens' explicit formula, and `1/|ζ′(ρ)|` against the size of `M(x)` (2026-12-26)

Tom: "Build the residue form", "Prove M(x) = Σ x^ρ/(ρζ′(ρ)) and join 1/|ζ′(ρ)| to mertensSqrt".

Perron's formula writes `M(x) = ∑_{n ≤ x} μ(n)` as `(1/2πi) ∫_{(b)} x^s/(s ζ(s)) ds`, `b > 1`. The integrand is written here as
`F_x(s) = x^s (s - 1) Γℝ(s)/(2ξ(s))`, which is `x^s/(sζ(s))` off `{0, 1}` (`mertensKernel_eq`) and holomorphic at `s = 1`.

* **`residue_zero`, `residue_rho`**: `F_x` has residue `1/ζ(0) = -2` at `s = 0` and `x^ρ/(ρ ζ′(ρ))` at a simple zero `ρ`
  (`ξ′(ρ) = ρ(ρ - 1)/2 · Γℝ(ρ) · ζ′(ρ)`, `hasDerivAt_xi_zero`);
* **`rect_explicit`**: for any rectangle `[a, b] × [c, d]` with `-2 < a < 0 < b`, `c < 0 < d`, whose zeros of `ξ` are simple and
  inside, `(1/2πi) ∮ F_x = ∑_{ρ inside} x^ρ/(ρ ζ′(ρ)) - 2`: OpenAI's rectangle residue theorem
  (`OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle.residues`). This is Mertens' explicit formula on every finite rectangle;
* `explicit_formula_of_limits`: if along heights `T_k → ∞` the right edge tends to `M(x)` (Perron) and the horizontal edges to `0`,
  and the left edge to `L(x)`, then `∑_{|γ| < T_k} x^ρ/(ρ ζ′(ρ)) → M(x) + 2 - L(x)`; those two inputs (Perron's formula for `1/ζ`
  in its conditionally convergent form, and Titchmarsh's heights where `1/ζ` is small) are not in the tree, and are hypotheses
  here, named;
* **`inv_norm_rho_deriv_le`**, the join to Mertens: the tree's `1/ζ(s) = s ∫₁^∞ M(t) t^{-s-1} dt` on `Re s > ½`
  (`zeta_mul_moebiusIntegral_eq_one_vendored`, the integral that `mertensSqrt` makes converge) gives, for a zero on the line,
  `1/|ρ ζ′(ρ)| ≤ A` whenever `|M(x)| ≤ A√x` for large `x`, and the zero is then simple;
* `hpForm_lower_of_weakMertens`: under that bound the normalised Hilbert–Pólya metric is `≥ ∑ |b_γ|²/(A |ρ_γ|)`;
* **`mertens_omega_of_zero`**, the same read backwards: for a zero on the line, `|M(x)| > A√x` for arbitrarily large `x`, for every
  `A < 1/|ρ ζ′(ρ)|` (every `A` if the zero is multiple);
* **`mertens_not_littleO`**: with Hardy's zeros on the line (`RH.Hardy.hardy_xiLine_vendored`), with no hypothesis,
  `|M(x)| > c√x` for arbitrarily large `x`, for some `c > 0`: `M(x)` is not `o(√x)`.

**What it teaches.** The inverse weights `1/(ρ ζ′(ρ))` of the Hilbert–Pólya metric are the residues of Mertens' integrand, so the
explicit formula expands `M(x)` in the eigenvalues of Laugesen's operator with exactly those weights: each eigenvalue `γ` is a wave
`√x · x^{iγ}/(ρ ζ′(ρ))`. The Mellin integral `1/ζ = s ∫ M t^{-s-1}` reads it backwards: if `|M| ≤ A√x` then every wave has
amplitude at most `A`. So no wave is ever cancelled by all the others: `M(x)` passes `A√x` infinitely often for every `A` below
one wave's amplitude, and with Hardy's zeros that is a theorem, `M(x) ≠ o(√x)`. A multiple eigenvalue (a Jordan chain of
Laugesen's operator, `ζ′(ρ) = 0`) would make `M(x)/√x` unbounded. The Möbius function is the operator's spectral signal: its
size at `√x` is the size of the Krein weights, and `M = O(√x)` would be exactly the uniform bound `|ζ′(ρ)| ≥ 1/(A|ρ|)` that the
normalised metric needs from below.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.Thesis.Polya
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral closedRect innerRect residues
  verticalEdge horizontalEdge)

noncomputable section

/-! ### Mertens' integrand -/

/-- `F_x(s) = x^s (s - 1) Γℝ(s)/(2ξ(s))`, which is `x^s/(s ζ(s))` off `{0, 1}`. -/
def mertensKernel (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s * ((s - 1) * Gammaℝ s / (2 * RH.Thesis.Xi.xi s))

theorem mertensKernel_eq {x : ℝ} {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hre : 0 < s.re) :
    mertensKernel x s = (x : ℂ) ^ s / (s * riemannZeta s) := by
  have hG := Gammaℝ_ne_zero_of_re_pos hre
  have hxi := RH.Thesis.Xi.xi_eq_completed hs0 hs1
  unfold mertensKernel
  rw [riemannZeta_def_of_ne_zero hs0, hxi]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  by_cases hΛ : completedRiemannZeta s = 0
  · simp [hΛ]
  · field_simp

theorem xi_zero_val : RH.Thesis.Xi.xi 0 = 1 / 2 := by simp [RH.Thesis.Xi.xi]

/-- `ξ′(ρ) = ρ(ρ - 1)/2 · Γℝ(ρ) · ζ′(ρ)` at a nontrivial zero. -/
theorem hasDerivAt_xi_zero {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    HasDerivAt RH.Thesis.Xi.xi (ρ * (ρ - 1) / 2 * Gammaℝ ρ * deriv riemannZeta ρ) ρ := by
  have hρ1 : ρ ≠ 1 := hρ.not_trivial.2
  have hg : HasDerivAt (fun s : ℂ => s * (s - 1) / 2 * Gammaℝ s)
      (deriv (fun s : ℂ => s * (s - 1) / 2 * Gammaℝ s) ρ) ρ :=
    ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s * (s - 1) / 2) ρ).mul
      (differentiableAt_Gammaℝ_of_re_pos hρ.2.1)).hasDerivAt
  have hz : HasDerivAt riemannZeta (deriv riemannZeta ρ) ρ := (differentiableAt_riemannZeta hρ1).hasDerivAt
  have := (hg.mul hz).congr_of_eventuallyEq (xi_eventuallyEq hρ)
  rw [hρ.1, mul_zero, zero_add] at this
  exact this

/-! ### The residues -/

theorem gammaR_mul_tendsto : Tendsto (fun z : ℂ => z * Gammaℝ z) (𝓝[≠] 0) (𝓝 2) := by
  have hc : ContinuousAt (fun z : ℂ => 2 * ((Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2 + 1))) 0 := by
    have hG : ContinuousAt (fun z : ℂ => Gamma (z / 2 + 1)) 0 := by
      have h1 : DifferentiableAt ℂ Gamma 1 := by
        refine differentiableAt_Gamma _ fun m hm => ?_
        have := congrArg Complex.re hm; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have h2 : ContinuousAt (fun z : ℂ => z / 2 + 1) 0 := by fun_prop
      have h3 : ContinuousAt Gamma ((fun z : ℂ => z / 2 + 1) 0) := by simpa using h1.continuousAt
      exact ContinuousAt.comp (g := Gamma) (f := fun z : ℂ => z / 2 + 1) h3 h2
    have hp : ContinuousAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) 0 :=
      ((by fun_prop : Continuous fun z : ℂ => -z / 2).const_cpow
        (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).continuousAt
    exact continuousAt_const.mul (hp.mul hG)
  have hv : (2 : ℂ) * ((Real.pi : ℂ) ^ (-(0 : ℂ) / 2) * Gamma ((0 : ℂ) / 2 + 1)) = 2 := by simp
  have ht := hc.tendsto
  rw [hv] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Gammaℝ_def, Complex.Gamma_add_one _ (div_ne_zero hz two_ne_zero)]
  ring

/-- **The residue at `s = 0` is `1/ζ(0) = -2`.** -/
theorem residue_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun z => mertensKernel x z * (z - 0)) (𝓝[≠] 0) (𝓝 (-2)) := by
  have h1 : Tendsto (fun z : ℂ => (x : ℂ) ^ z) (𝓝[≠] 0) (𝓝 1) := by
    have := ((continuous_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).tendsto (0 : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    simpa using this
  have h2 : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 0) (𝓝 (-1)) := by
    have := ((continuous_sub_right (1 : ℂ)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    simpa using this
  have h3 : Tendsto (fun z : ℂ => 2 * RH.Thesis.Xi.xi z) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun z : ℂ => 2 * RH.Thesis.Xi.xi z) :=
      continuous_const.mul RH.Thesis.Xi.xi_differentiable.continuous
    have := (hc.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    rw [xi_zero_val, show (2 : ℂ) * (1 / 2) = 1 by norm_num] at this
    exact this
  have h := (h1.mul (h2.mul gammaR_mul_tendsto)).div h3 one_ne_zero
  rw [show (1 : ℂ) * (-1 * 2) / 1 = -2 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun z => ?_)
  unfold mertensKernel
  simp only [Pi.div_apply, sub_zero]
  ring

/-- **The residue at a simple zero `ρ` is `x^ρ/(ρ ζ′(ρ))`.** -/
theorem residue_rho {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) (hs : deriv riemannZeta ρ ≠ 0) :
    Tendsto (fun z => mertensKernel x z * (z - ρ)) (𝓝[≠] ρ) (𝓝 ((x : ℂ) ^ ρ / (ρ * deriv riemannZeta ρ))) := by
  have hd := hasDerivAt_xi_zero hρ
  have hxi0 : RH.Thesis.Xi.xi ρ = 0 := (RH.Thesis.Xi.xi_zero_iff ρ).mpr hρ
  have hρ0 : ρ ≠ 0 := by intro h; have := hρ.2.1; rw [h] at this; simp at this
  have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ.not_trivial.2
  have hG : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hρ.2.1
  set D := ρ * (ρ - 1) / 2 * Gammaℝ ρ * deriv riemannZeta ρ with hD
  have hD0 : D ≠ 0 := by
    rw [hD]; exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hρ0 hρ1) two_ne_zero) hG) hs
  have hslope : Tendsto (slope RH.Thesis.Xi.xi ρ) (𝓝[≠] ρ) (𝓝 D) := hd.tendsto_slope
  have hcont : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z * ((z - 1) * Gammaℝ z / 2)) ρ := by
    have hpow : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z) ρ :=
      (continuous_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuousAt
    exact hpow.mul (((continuous_id.sub continuous_const).continuousAt.mul
      (differentiableAt_Gammaℝ_of_re_pos hρ.2.1).continuousAt).div_const 2)
  have h := (hcont.tendsto.mono_left nhdsWithin_le_nhds).div hslope hD0
  have hv : (x : ℂ) ^ ρ * ((ρ - 1) * Gammaℝ ρ / 2) / D = (x : ℂ) ^ ρ / (ρ * deriv riemannZeta ρ) := by
    rw [hD]; field_simp
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  rw [Pi.div_apply, slope_def_field, hxi0, sub_zero]
  unfold mertensKernel
  by_cases hxz : RH.Thesis.Xi.xi z = 0
  · simp [hxz]
  · field_simp

/-! ### The explicit formula on every finite rectangle -/

theorem differentiableAt_mertensKernel {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0)
    (hxi : RH.Thesis.Xi.xi s ≠ 0) : DifferentiableAt ℂ (mertensKernel x) s := by
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  have hG : DifferentiableAt ℂ Gammaℝ s := by
    have e : Gammaℝ = fun s => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := funext Gammaℝ_def
    rw [e]
    refine (DifferentiableAt.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul ?_
    refine (differentiableAt_Gamma _ fun m hm => ?_).comp s (by fun_prop)
    rcases m with _ | _ | m
    · apply hs0; have := congrArg (· * 2) hm; simpa using this
    · have := congrArg Complex.re hm; simp at this; linarith
    · have := congrArg Complex.re hm; simp at this; linarith
  have hd : DifferentiableAt ℂ (fun z => 2 * RH.Thesis.Xi.xi z) s :=
    (RH.Thesis.Xi.xi_differentiable s).const_mul 2
  unfold mertensKernel
  exact hpow.mul (((differentiableAt_id.sub_const 1).mul hG).div hd (mul_ne_zero two_ne_zero hxi))

/-- **Mertens' explicit formula on a finite rectangle.** For `-2 < a < 0 < b`, `c < 0 < d`, and a finite set `S` of simple
nontrivial zeros inside, containing every zero of `ξ` in the closed rectangle,
`(1/2πi) ∮ x^s/(sζ(s)) ds = ∑_{ρ ∈ S} x^ρ/(ρ ζ′(ρ)) - 2`. -/
theorem rect_explicit {x : ℝ} (hx : 0 < x) {a b c d : ℝ} (ha : -2 < a) (ha0 : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d)
    {S : Finset ℂ} (hSin : ∀ ρ ∈ S, ρ ∈ innerRect a b c d)
    (hSz : ∀ ρ ∈ S, Zeta23.IsNontrivialZero ρ ∧ deriv riemannZeta ρ ≠ 0)
    (hall : ∀ s ∈ closedRect a b c d, RH.Thesis.Xi.xi s = 0 → s ∈ S) :
    boundaryIntegral (mertensKernel x) a b c d = ∑ ρ ∈ S, (x : ℂ) ^ ρ / (ρ * deriv riemannZeta ρ) - 2 := by
  have h0S : (0 : ℂ) ∉ S := fun h => by have := (hSz 0 h).1.2.1; simp at this
  have h0in : (0 : ℂ) ∈ innerRect a b c d := by
    simp only [innerRect, mem_reProdIm, Complex.zero_re, Complex.zero_im, mem_Ioo]
    exact ⟨⟨ha0, hb⟩, ⟨hc, hd⟩⟩
  set r : ℂ → ℂ := fun p => if p = 0 then -2 else (x : ℂ) ^ p / (p * deriv riemannZeta p) with hr
  have hres := residues (f := mertensKernel x) (s := insert 0 S) (r := r)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h0in
      · exact hSin p hp)
    (by
      intro s hs
      have hsrect := hs.1
      have hsnot : s ∉ insert (0 : ℂ) S := hs.2
      have hs0 : s ≠ 0 := fun h => hsnot (h ▸ Finset.mem_insert_self _ _)
      have hsS : s ∉ S := fun h => hsnot (Finset.mem_insert_of_mem h)
      have hre : -2 < s.re := by
        have := (mem_reProdIm.mp hsrect).1
        rw [Set.uIcc_of_le (by linarith)] at this
        linarith [this.1]
      have hxi : RH.Thesis.Xi.xi s ≠ 0 := fun h => hsS (hall s hsrect h)
      exact (differentiableAt_mertensKernel hx hre hs0 hxi).differentiableWithinAt)
    (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [hr, if_pos rfl]; exact residue_zero hx
      · have hp0 : p ≠ 0 := fun h => h0S (h ▸ hp)
        simp only [hr, if_neg hp0]
        exact residue_rho hx (hSz p hp).1 (hSz p hp).2)
  rw [hres, Finset.sum_insert h0S]
  simp only [hr, if_pos rfl]
  rw [add_comm, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p ≠ 0 := fun h => h0S (h ▸ hp)
  simp [hp0]

/-- **The explicit formula from its two analytic inputs.** If along heights `T_k → ∞`, with the zero sets `S_k` of the
rectangles `[a, b] × [-T_k, T_k]`, the right edge tends to `M(x)` (Perron's formula), the horizontal edges to `0`, and the
left edge to `L`, then `∑_{ρ ∈ S_k} x^ρ/(ρ ζ′(ρ)) → M(x) + 2 - L`. -/
theorem explicit_formula_of_limits {x : ℝ} (hx : 0 < x) {a b : ℝ} (ha : -2 < a) (ha0 : a < 0) (hb : 0 < b)
    {T : ℕ → ℝ} (hT : ∀ k, 0 < T k) {S : ℕ → Finset ℂ}
    (hSin : ∀ k, ∀ ρ ∈ S k, ρ ∈ innerRect a b (-T k) (T k))
    (hSz : ∀ k, ∀ ρ ∈ S k, Zeta23.IsNontrivialZero ρ ∧ deriv riemannZeta ρ ≠ 0)
    (hall : ∀ k, ∀ s ∈ closedRect a b (-T k) (T k), RH.Thesis.Xi.xi s = 0 → s ∈ S k)
    {L : ℂ}
    (hPerron : Tendsto (fun k => verticalEdge (mertensKernel x) b (-T k) (T k)) atTop
      (𝓝 ((RH.Thesis.MoebiusDoor.mertens x : ℤ) : ℂ)))
    (hHoriz : Tendsto (fun k => horizontalEdge (mertensKernel x) (-T k) a b - horizontalEdge (mertensKernel x) (T k) a b)
      atTop (𝓝 0))
    (hLeft : Tendsto (fun k => verticalEdge (mertensKernel x) a (-T k) (T k)) atTop (𝓝 L)) :
    Tendsto (fun k => ∑ ρ ∈ S k, (x : ℂ) ^ ρ / (ρ * deriv riemannZeta ρ)) atTop
      (𝓝 (((RH.Thesis.MoebiusDoor.mertens x : ℤ) : ℂ) + 2 - L)) := by
  have e : ∀ k, ∑ ρ ∈ S k, (x : ℂ) ^ ρ / (ρ * deriv riemannZeta ρ) =
      verticalEdge (mertensKernel x) b (-T k) (T k) - verticalEdge (mertensKernel x) a (-T k) (T k) +
        (horizontalEdge (mertensKernel x) (-T k) a b - horizontalEdge (mertensKernel x) (T k) a b) + 2 := by
    intro k
    have h := rect_explicit hx ha ha0 hb (by linarith [hT k]) (hT k) (hSin k) (hSz k) (hall k)
    unfold boundaryIntegral at h
    linear_combination -h
  simp_rw [e]
  have := ((hPerron.sub hLeft).add hHoriz).add_const (2 : ℂ)
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

/-! ### `1/|ρ ζ′(ρ)|` against the size of `M(x)` -/

/-- `|M(x)| ≤ A √x` for `x ≥ X`: one notch below `mertensSqrt`'s `O(x^{½ + ε})`. -/
def WeakMertens (A X : ℝ) : Prop := ∀ x : ℝ, X ≤ x → |(RH.Thesis.MoebiusDoor.mertens x : ℝ)| ≤ A * Real.sqrt x

theorem mertensSqrt_of_weak {A X : ℝ} (hA : 0 ≤ A) (hX : 1 ≤ X) (h : WeakMertens A X) :
    RH.Thesis.MoebiusDoor.MertensSqrt := by
  intro ε hε
  refine ⟨A + Real.sqrt X + 1, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hsq : Real.sqrt x ≤ x ^ (1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hpos : 0 ≤ x ^ (1 / 2 + ε) := by positivity
  rcases le_total X x with hXx | hxX
  · calc |(RH.Thesis.MoebiusDoor.mertens x : ℝ)| ≤ A * Real.sqrt x := h x hXx
      _ ≤ A * x ^ (1 / 2 + ε) := mul_le_mul_of_nonneg_left hsq hA
      _ ≤ (A + Real.sqrt X + 1) * x ^ (1 / 2 + ε) := by nlinarith [Real.sqrt_nonneg X]
  · have h1 := RH.Thesis.MoebiusDoor.mertens_abs_le_vendored hx
    have h2 : x ≤ Real.sqrt X * Real.sqrt x := by
      rw [← Real.sqrt_mul (by linarith)]
      calc x = Real.sqrt (x * x) := (Real.sqrt_mul_self hx0.le).symm
        _ ≤ Real.sqrt (X * x) := Real.sqrt_le_sqrt (by nlinarith)
    calc |(RH.Thesis.MoebiusDoor.mertens x : ℝ)| ≤ x := h1
      _ ≤ Real.sqrt X * Real.sqrt x := h2
      _ ≤ Real.sqrt X * x ^ (1 / 2 + ε) := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ ≤ (A + Real.sqrt X + 1) * x ^ (1 / 2 + ε) := by nlinarith

/-- The Mellin integral `∫₁^∞ M(t) t^{-s-1} dt` is bounded by `2√X + A X^{-η}/η` on `Re s = ½ + η`. -/
theorem norm_mellin_le {A X : ℝ} (hA : 0 ≤ A) (hX : 1 ≤ X) (h : WeakMertens A X) {s : ℂ} {η : ℝ} (hη : 0 < η)
    (hs : s.re = 1 / 2 + η) :
    ‖∫ t in Ioi (1 : ℝ), (RH.Thesis.MoebiusDoor.mertens t : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ 2 * Real.sqrt X + A / η := by
  set g : ℝ → ℝ := fun t => (Ioc 1 X).indicator (fun t => t ^ (-(1 / 2 : ℝ))) t + A * t ^ (-1 - η) with hg
  have hnorm : ∀ t ∈ Ioi (1 : ℝ), ‖(RH.Thesis.MoebiusDoor.mertens t : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ g t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (-s - 1).re = -(1 / 2 + η) - 1 by simp [hs]]
    have hM : ‖((RH.Thesis.MoebiusDoor.mertens t : ℤ) : ℂ)‖ = |(RH.Thesis.MoebiusDoor.mertens t : ℝ)| := by
      rw [Complex.norm_intCast]
    rw [hM]
    have hp : 0 < t ^ (-(1 / 2 + η) - 1) := Real.rpow_pos_of_pos ht0 _
    rcases le_total t X with htX | hXt
    · have hmem : t ∈ Ioc 1 X := ⟨ht, htX⟩
      have h1 := RH.Thesis.MoebiusDoor.mertens_abs_le_vendored (le_of_lt ht)
      have e : t * t ^ (-(1 / 2 + η) - 1) ≤ t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' ht0.le (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)
      simp only [hg, indicator_of_mem hmem]
      have : 0 ≤ A * t ^ (-1 - η) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
    · have h1 := h t hXt
      have e : Real.sqrt t * t ^ (-(1 / 2 + η) - 1) = t ^ (-1 - η) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; congr 1; ring
      have hind : 0 ≤ (Ioc 1 X).indicator (fun t => t ^ (-(1 / 2 : ℝ))) t :=
        indicator_nonneg (fun t ht => Real.rpow_nonneg (by linarith [ht.1]) _) t
      simp only [hg]
      calc |(RH.Thesis.MoebiusDoor.mertens t : ℝ)| * t ^ (-(1 / 2 + η) - 1)
          ≤ A * Real.sqrt t * t ^ (-(1 / 2 + η) - 1) := mul_le_mul_of_nonneg_right h1 hp.le
        _ = A * t ^ (-1 - η) := by rw [mul_assoc, e]
        _ ≤ _ := by linarith
  have hint1 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 1 X) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := X) (by norm_num : (-1 : ℝ) < -(1 / 2))).1
  have hint2 : IntegrableOn (fun t : ℝ => A * t ^ (-1 - η)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul A
  have hgint : IntegrableOn g (Ioi 1) := by
    refine Integrable.add ?_ hint2
    exact (hint1.integrable_indicator measurableSet_Ioc).integrableOn
  have hI1 : ∫ t in Ioi (1 : ℝ), (Ioc 1 X).indicator (fun t => t ^ (-(1 / 2 : ℝ))) t ≤ 2 * Real.sqrt X := by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
    rw [← intervalIntegral.integral_of_le hX, integral_rpow (Or.inl (by norm_num))]
    have hXs : X ^ (-(1 / 2 : ℝ) + 1) = Real.sqrt X := by rw [Real.sqrt_eq_rpow]; norm_num
    rw [hXs]; norm_num
    nlinarith [Real.sqrt_nonneg X]
  have hI2 : ∫ t in Ioi (1 : ℝ), A * t ^ (-1 - η) = A / η := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      show (-1 - η + 1) = -η by ring, neg_div_neg_eq]
    ring
  calc ‖∫ t in Ioi (1 : ℝ), (RH.Thesis.MoebiusDoor.mertens t : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi (1 : ℝ), g t :=
        norm_integral_le_of_norm_le hgint ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnorm))
    _ = (∫ t in Ioi (1 : ℝ), (Ioc 1 X).indicator (fun t => t ^ (-(1 / 2 : ℝ))) t) + A / η := by
        simp only [hg]
        rw [integral_add (hint1.integrable_indicator measurableSet_Ioc).integrableOn hint2, hI2]
    _ ≤ 2 * Real.sqrt X + A / η := by linarith

/-- **The join to Mertens: `|M(x)| ≤ A√x` makes every zero on the line simple, with `1/|ρ ζ′(ρ)| ≤ A`.** -/
theorem inv_norm_rho_deriv_le {A X : ℝ} (hA : 0 ≤ A) (hX : 1 ≤ X) (h : WeakMertens A X) {ρ : ℂ}
    (hρ : Zeta23.IsNontrivialZero ρ) (hre : ρ.re = 1 / 2) :
    deriv riemannZeta ρ ≠ 0 ∧ ‖ρ * deriv riemannZeta ρ‖⁻¹ ≤ A := by
  have hMS := mertensSqrt_of_weak hA hX h
  have hρ0 : ρ ≠ 0 := by intro h0; have := hρ.2.1; rw [h0] at this; simp at this
  -- along `s = ρ + η`, `η ↓ 0`: `η / ((ρ + η) ζ(ρ + η)) = η ∫₁^∞ M t^{-s-1}`, of norm `≤ 2√X η + A`
  have hpath : Tendsto (fun η : ℝ => ρ + η) (𝓝[>] 0) (𝓝[≠] ρ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun η : ℝ => ρ + (η : ℂ)) (𝓝 0) (𝓝 (ρ + ((0 : ℝ) : ℂ))) :=
        tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      exact (ne_of_gt hη)
  have hslope : Tendsto (fun η : ℝ => riemannZeta (ρ + η) / η) (𝓝[>] 0) (𝓝 (deriv riemannZeta ρ)) := by
    have hd := (differentiableAt_riemannZeta hρ.not_trivial.2).hasDerivAt.tendsto_slope.comp hpath
    refine hd.congr' (Eventually.of_forall fun η => ?_)
    simp only [Function.comp, slope_def_field, hρ.1, sub_zero, add_sub_cancel_left]
  have hbound : ∀ᶠ η : ℝ in 𝓝[>] 0, ‖(η : ℂ) / ((ρ + η) * riemannZeta (ρ + η))‖ ≤ 2 * Real.sqrt X * η + A := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    have hsre : (ρ + η).re = 1 / 2 + η := by simp [hre]
    have hs1 : ρ + η ≠ 1 := by
      intro h1; have := congrArg Complex.re h1; simp [hre] at this; linarith [hη.2]
    have hmi := RH.Thesis.MoebiusDoor.zeta_mul_moebiusIntegral_eq_one_vendored hMS
      (show 1 / 2 < (ρ + η).re by rw [hsre]; linarith [hη.1]) hs1
    have hsne : ρ + η ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [hre] at this; linarith [hη.1]
    have hz : riemannZeta (ρ + η) ≠ 0 := left_ne_zero_of_mul_eq_one hmi
    have heq : (η : ℂ) / ((ρ + η) * riemannZeta (ρ + η)) =
        η * ∫ t in Ioi (1 : ℝ), (RH.Thesis.MoebiusDoor.mertens t : ℂ) * (t : ℂ) ^ (-(ρ + η) - 1) := by
      have hinv : (riemannZeta (ρ + η))⁻¹ = RH.Thesis.MoebiusDoor.moebiusIntegral (ρ + η) :=
        inv_eq_of_mul_eq_one_right hmi
      unfold RH.Thesis.MoebiusDoor.moebiusIntegral at hinv
      rw [div_eq_mul_inv, mul_inv, hinv]
      field_simp
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1]
    have := norm_mellin_le hA hX h hη.1 hsre
    calc η * ‖∫ t in Ioi (1 : ℝ), (RH.Thesis.MoebiusDoor.mertens t : ℂ) * (t : ℂ) ^ (-(ρ + η) - 1)‖
        ≤ η * (2 * Real.sqrt X + A / η) := mul_le_mul_of_nonneg_left this hη.1.le
      _ = 2 * Real.sqrt X * η + A := by
        rw [mul_add, mul_div_cancel₀ _ hη.1.ne']; ring
  have hnz : ∀ᶠ η : ℝ in 𝓝[>] 0, (ρ + η) * (riemannZeta (ρ + η) / η) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    have hsre : (ρ + η).re = 1 / 2 + η := by simp [hre]
    have hs1 : ρ + η ≠ 1 := by
      intro h1; have := congrArg Complex.re h1; simp [hre] at this; linarith [hη.2]
    have hmi := RH.Thesis.MoebiusDoor.zeta_mul_moebiusIntegral_eq_one_vendored hMS
      (show 1 / 2 < (ρ + η).re by rw [hsre]; linarith [hη.1]) hs1
    have hsne : ρ + η ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [hre] at this; linarith [hη.1]
    exact mul_ne_zero hsne (div_ne_zero (left_ne_zero_of_mul_eq_one hmi) (ofReal_ne_zero.mpr hη.1.ne'))
  have hbtend : Tendsto (fun η : ℝ => 2 * Real.sqrt X * η + A) (𝓝[>] 0) (𝓝 A) := by
    have : Tendsto (fun η : ℝ => 2 * Real.sqrt X * η + A) (𝓝 0) (𝓝 (2 * Real.sqrt X * 0 + A)) := by
      exact ((continuous_const.mul continuous_id).add continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun η : ℝ => (ρ + η) * (riemannZeta (ρ + η) / η)) (𝓝[>] 0)
      (𝓝 (ρ * deriv riemannZeta ρ)) := by
    have : Tendsto (fun η : ℝ => ρ + (η : ℂ)) (𝓝[>] 0) (𝓝 ρ) := tendsto_nhdsWithin_of_tendsto_nhds (by
      have := tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto (0 : ℝ)) (f := fun _ : ℝ => ρ)
      simpa using this)
    exact this.mul hslope
  have hform : ∀ᶠ η : ℝ in 𝓝[>] 0,
      (η : ℂ) / ((ρ + η) * riemannZeta (ρ + η)) = ((ρ + η) * (riemannZeta (ρ + η) / η))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : (η : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hη)
    rw [mul_div_assoc', inv_div]
  by_cases hd : deriv riemannZeta ρ = 0
  · exfalso
    -- the product `(ρ + η) ζ(ρ + η)/η → 0`, so its inverse is unbounded, against the bound
    have h0 : Tendsto (fun η : ℝ => (ρ + η) * (riemannZeta (ρ + η) / η)) (𝓝[>] 0) (𝓝 0) := by
      simpa [hd] using hmul
    have hev1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ‖(ρ + η) * (riemannZeta (ρ + η) / η)‖ < 1 / (2 * Real.sqrt X + A + 1) :=
      (h0.norm).eventually (gt_mem_nhds (by simpa using (show (0 : ℝ) < 1 / (2 * Real.sqrt X + A + 1) by positivity)))
    have hev2 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) (fun η hη => hη.2)
    obtain ⟨η, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := (((hev1.and hbound).and (hform.and hev2)).and hnz).exists
    rw [h3, norm_inv] at h2
    have hpos : 0 < ‖(ρ + η) * (riemannZeta (ρ + η) / η)‖ := norm_pos_iff.mpr h5
    have hc : (0 : ℝ) < 1 / (2 * Real.sqrt X + A + 1) := by positivity
    have := (inv_lt_inv₀ hc hpos).mpr h1
    rw [one_div, inv_inv] at this
    nlinarith [Real.sqrt_nonneg X]
  · refine ⟨hd, ?_⟩
    have hinv : Tendsto (fun η : ℝ => ‖(η : ℂ) / ((ρ + η) * riemannZeta (ρ + η))‖) (𝓝[>] 0)
        (𝓝 ‖(ρ * deriv riemannZeta ρ)⁻¹‖) :=
      ((hmul.inv₀ (mul_ne_zero hρ0 hd)).norm).congr' (hform.mono fun η hη => (congrArg norm hη).symm)
    rw [← norm_inv]
    exact le_of_tendsto_of_tendsto hinv hbtend hbound

/-- **Under `|M(x)| ≤ A√x` the normalised Hilbert–Pólya metric is bounded below**: `∑ |b_γ|² |ζ′(ρ_γ)| ≥ ∑ |b_γ|²/(A |ρ_γ|)`. -/
theorem hpForm_lower_of_weakMertens {A X : ℝ} (hA : 0 < A) (hX : 1 ≤ X) (h : WeakMertens A X) (S : Finset ℝ)
    (hS : ∀ γ ∈ S, xiLine γ = 0) (b : ℝ → ℂ) :
    ∑ γ ∈ S, ‖b γ‖ ^ 2 / (A * ‖(1 / 2 + γ * I : ℂ)‖) ≤
      ∑ γ ∈ S, ‖b γ‖ ^ 2 * ‖deriv riemannZeta (1 / 2 + γ * I)‖ := by
  refine Finset.sum_le_sum fun γ hγ => ?_
  have hρ := nontrivial_of_xiLine (hS γ hγ)
  have hre : (1 / 2 + (γ : ℂ) * I).re = 1 / 2 := by simp
  obtain ⟨hd, hle⟩ := inv_norm_rho_deriv_le hA.le hX h hρ hre
  have hn : 0 < ‖(1 / 2 + (γ : ℂ) * I)‖ := norm_pos_iff.mpr (fun h0 => by
    have := congrArg Complex.re h0; simp at this)
  generalize (1 / 2 + (γ : ℂ) * I) = ρ at hd hle hn ⊢
  have hz : 0 < ‖deriv riemannZeta ρ‖ := norm_pos_iff.mpr hd
  have hp : 0 < ‖ρ‖ * ‖deriv riemannZeta ρ‖ := mul_pos hn hz
  rw [norm_mul] at hle
  have h1 := mul_le_mul_of_nonneg_left hle hp.le
  rw [mul_inv_cancel₀ hp.ne'] at h1
  have key : 1 / (A * ‖ρ‖) ≤ ‖deriv riemannZeta ρ‖ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc ‖b γ‖ ^ 2 / (A * ‖ρ‖) = ‖b γ‖ ^ 2 * (1 / (A * ‖ρ‖)) := by ring
    _ ≤ ‖b γ‖ ^ 2 * ‖deriv riemannZeta ρ‖ := mul_le_mul_of_nonneg_left key (by positivity)

/-! ### Read backwards: each zero on the line pushes `M(x)` past `√x / |ρ ζ′(ρ)|` -/

/-- **The Ω-theorem from one zero.** For a zero `ρ` on the line and any `A` below `1/|ρ ζ′(ρ)|` (any `A` at all if `ρ` is
multiple), `|M(x)| > A √x` for arbitrarily large `x`. -/
theorem mertens_omega_of_zero {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) (hre : ρ.re = 1 / 2) {A : ℝ}
    (hA : deriv riemannZeta ρ = 0 ∨ A < ‖ρ * deriv riemannZeta ρ‖⁻¹) (X : ℝ) :
    ∃ x, X ≤ x ∧ A * Real.sqrt x < |(RH.Thesis.MoebiusDoor.mertens x : ℝ)| := by
  by_contra hne
  push Not at hne
  have hX : 1 ≤ max X 1 := le_max_right _ _
  have hW : WeakMertens A (max X 1) := fun x hx => hne x (le_trans (le_max_left _ _) hx)
  rcases lt_or_ge A 0 with hA0 | hA0
  · have h1 := hW (max X 1) le_rfl
    have hs : 0 < Real.sqrt (max X 1) := Real.sqrt_pos.mpr (by linarith)
    have := abs_nonneg (RH.Thesis.MoebiusDoor.mertens (max X 1) : ℝ)
    nlinarith
  · obtain ⟨hd, hle⟩ := inv_norm_rho_deriv_le hA0 hX hW hρ hre
    rcases hA with hA | hA
    · exact hd hA
    · linarith

/-- **`M(x)` is not `o(√x)`, with no hypothesis.** Hardy's zeros on the line (`hardy_xiLine_vendored`) feed
`mertens_omega_of_zero`: some `c > 0` has `|M(x)| > c √x` for arbitrarily large `x`. -/
theorem mertens_not_littleO :
    ∃ c > 0, ∀ X : ℝ, ∃ x, X ≤ x ∧ c * Real.sqrt x < |(RH.Thesis.MoebiusDoor.mertens x : ℝ)| := by
  obtain ⟨γ, -, hγ⟩ := RH.Hardy.hardy_xiLine_vendored 0
  have hρ := nontrivial_of_xiLine hγ
  have hre : (1 / 2 + (γ : ℂ) * I).re = 1 / 2 := by simp
  by_cases hd : deriv riemannZeta (1 / 2 + (γ : ℂ) * I) = 0
  · exact ⟨1, one_pos, mertens_omega_of_zero hρ hre (Or.inl hd)⟩
  · have hn : 0 < ‖(1 / 2 + (γ : ℂ) * I) * deriv riemannZeta (1 / 2 + (γ : ℂ) * I)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (mul_ne_zero (fun h0 => by
        have := congrArg Complex.re h0; simp at this) hd))
    exact ⟨_, half_pos hn, mertens_omega_of_zero hρ hre (Or.inr (half_lt_self hn))⟩

end

end RH.ZetaDirac
