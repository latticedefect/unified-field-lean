import Vendor.Whole.Dec25.ZetaDirac.DiracKrein
import Vendor.Whole.Nov03.FillDeBruijn

/-!
# The Krein form is diagonal on Laugesen's eigenfunctions, and its signs alternate along the zeros (2026-12-25)

Tom: "keep chasing hilbert polya".

`DiracKrein.lean` computes the indefinite norm `[Y_λ, Y_λ]_J = -Ξ′(λ)` of Laugesen's Dirac eigenfunction. Here the whole
Gram matrix of the form on the eigenfunctions, and the sign of its diagonal:

* `kreinPair_eq_zero`: at two distinct real zeros `λ ≠ μ`, `[Y_λ, Y_μ]_J = 0`. The pairing is
  `(Ξ(c) - conj Ξ(c))/(λ - μ)` with `c = (λ + μ)/2` (one integration by parts against `e^{i(μ - λ)x}`,
  `integral_WD_mul_exp`), and `Ξ` is real on the real line (`conj_xiLine`);
* `krein_signs_alternate`: at two consecutive simple real zeros the Krein norms have opposite signs, since `Ξ` keeps one
  sign between them;
* `krein_first_pos`: the first positive simple zero has positive Krein norm, since `Ξ(0) = ξ(½) > 0`
  (the tree's `posOnImagAxis_xiLine`).

**What it teaches.** On Laugesen's eigenfunctions his indefinite form is diagonal, with diagonal `-Ξ′(γ)`, positive at
`γ₁`, then alternating `+, -, +, …` along the simple zeros. Flipping the sign on the negative-type eigenfunctions gives
a positive form on their span in which `D` is symmetric, with weights `|Ξ′(γ)| = |ρ(ρ - 1)/2 · Γℝ(ρ) · ζ′(ρ)|`. The flip
is `C Y_{γₙ} = (-1)^{n+1} Y_{γₙ}`, the parity of the zero count: in the language of PT-symmetric quantum mechanics,
Bender's `C` operator for this operator is `(-1)^{N(D) + 1}`. So the Hilbert–Pólya metric for Laugesen's operator is
his own form times the parity of the zero-counting function, and it exists exactly as far as the zeros are simple.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.Thesis.Polya

noncomputable section

/-! ### `Ξ` is real on the real line -/

theorem conj_xiLine (t : ℝ) : (starRingEnd ℂ) (xiLine t) = xiLine t := by
  have h := ell_eig (t : ℂ)
  have hc : ∀ s : ℝ, (starRingEnd ℂ) (eig t s) = eig t (-s) := by
    intro s
    unfold eig
    rw [HZero.polya_even_vendored]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj, Complex.ofReal_neg]
    ring_nf
  have hconj : (starRingEnd ℂ) (ell (eig t)) = ell (eig t) := by
    unfold ell
    rw [← integral_conj]
    simp_rw [hc]
    exact integral_neg_eq_self (fun s => eig (t : ℂ) s) volume
  rw [h] at hconj
  have : xiLine t = 2 * (xiLine t / 2) := by ring
  rw [this, map_mul, hconj, map_ofNat]

theorem xiLine_ofReal (t : ℝ) : xiLine t = ((xiLine t).re : ℂ) := by
  have h := conj_xiLine t
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    simp; linarith

theorem deriv_xiLine_ofReal (t : ℝ) : deriv xiLine t = ((deriv xiLine t).re : ℂ) := by
  have h := conj_deriv_xiLine t
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    simp; linarith

/-- `Ξ` on the real line, as a real function. -/
def XiR (t : ℝ) : ℝ := (xiLine t).re

theorem hasDerivAt_XiR (t : ℝ) : HasDerivAt XiR (deriv xiLine t).re t :=
  ((RH.Plans.FillDeBruijn.xiLine_differentiable (t : ℂ)).hasDerivAt).real_of_complex

theorem continuous_XiR : Continuous XiR :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_XiR t).continuousAt

theorem XiR_eq_zero_iff (t : ℝ) : XiR t = 0 ↔ xiLine t = 0 := by
  constructor
  · intro h; rw [xiLine_ofReal t]; unfold XiR at h; rw [h]; simp
  · intro h; unfold XiR; rw [h]; simp

/-- The Krein norm is `-Ξ′`, a real number. -/
theorem krein_re {l : ℝ} (hl : xiLine l = 0) : (krein l).re = -(deriv xiLine l).re := by
  rw [krein_eq hl]; simp

/-! ### Orthogonality -/

/-- The Krein pairing `[Y_λ, Y_μ]_J` of the eigenfunctions at `λ` and `μ`. -/
def kreinPair (l m : ℝ) : ℂ :=
  ∫ x, (vD l (-x) * (starRingEnd ℂ) (hD m x) + hD l (-x) * (starRingEnd ℂ) (vD m x))

theorem krein_eq_kreinPair (l : ℝ) : krein l = kreinPair l l := rfl

theorem hD_div (l m y : ℝ) : hD m y / hD l y = cexp (((m - l : ℝ) : ℂ) * I * y) := by
  unfold hD
  rw [mul_div_mul_left _ _ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (kernelF_pos y)).ne'), ← Complex.exp_sub]
  congr 1; push_cast; ring

theorem vD_mul_hD' (l m y : ℝ) : vD l y * hD m y = I * WD l y * cexp (((m - l : ℝ) : ℂ) * I * y) := by
  unfold vD
  rw [div_mul_eq_mul_div, mul_div_assoc, hD_div]

theorem pair_integrand (l m x : ℝ) :
    vD l (-x) * (starRingEnd ℂ) (hD m x) + hD l (-x) * (starRingEnd ℂ) (vD m x) =
      I * (WD l (-x) * cexp (((m - l : ℝ) : ℂ) * I * ((-x : ℝ) : ℂ))) +
        (starRingEnd ℂ) (I * (WD m x * cexp (((l - m : ℝ) : ℂ) * I * x))) := by
  rw [conj_hD, vD_mul_hD', ← conj_hD, ← map_mul, mul_comm (hD l x), vD_mul_hD']
  ring_nf

theorem norm_cexp_real (k y : ℝ) : ‖cexp ((k : ℂ) * I * y)‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem integrable_WD_mul_exp {l : ℝ} (hl : xiLine l = 0) (k : ℝ) :
    Integrable (fun y => WD l y * cexp ((k : ℂ) * I * y)) := by
  have hW := integrable_WD hl
  refine Integrable.mono' hW.norm ?_ (Eventually.of_forall fun y => ?_)
  · exact ((continuous_WD l).mul (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_cexp_real, mul_one]

theorem wD_mul_exp (l k y : ℝ) : wD l y * cexp ((k : ℂ) * I * y) = wD (l + k / 2) y := by
  unfold wD eig
  rw [mul_assoc, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast; ring

theorem tendsto_exp_neg_abs_atTop : Tendsto (fun x : ℝ => Real.exp (-|x|)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_abs_atTop_atTop

theorem tendsto_exp_neg_abs_atBot : Tendsto (fun x : ℝ => Real.exp (-|x|)) atBot (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_abs_atBot_atTop

/-- **`∫ W_λ e^{ikx} = i Ξ(λ + k/2)/k`** at a zero `λ`, for real `k ≠ 0`. -/
theorem integral_WD_mul_exp {l : ℝ} (hl : xiLine l = 0) {k : ℝ} (hk : k ≠ 0) :
    ∫ y, WD l y * cexp ((k : ℂ) * I * y) = I * xiLine ((l + k / 2 : ℝ) : ℂ) / k := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hkI : (k : ℂ) * I ≠ 0 := mul_ne_zero hk' I_ne_zero
  have hv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => cexp ((k : ℂ) * I * y) / ((k : ℂ) * I)) (cexp ((k : ℂ) * I * y)) y := by
    intro y
    refine ((hasDerivAt_wave (k : ℂ) y).div_const ((k : ℂ) * I)).congr_deriv ?_
    field_simp
  obtain ⟨C, hC0, hC⟩ := Phi_le_exp
  have hlim : ∀ {f : Filter ℝ}, Tendsto (fun x : ℝ => Real.exp (-|x|)) f (𝓝 0) →
      Tendsto (fun y => WD l y * (cexp ((k : ℂ) * I * y) / ((k : ℂ) * I))) f (𝓝 0) := by
    intro f hf
    have hb : Tendsto (fun x : ℝ => 4 * C * Real.exp (-|x|) * ‖((k : ℂ) * I)⁻¹‖) f (𝓝 0) := by
      simpa using (hf.const_mul (4 * C)).mul_const ‖((k : ℂ) * I)⁻¹‖
    refine squeeze_zero_norm (fun y => ?_) hb
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_cexp_real, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_WD_le hl hC0 hC y) (norm_nonneg _)
  have e : ∀ y : ℝ, wD l y * (cexp ((k : ℂ) * I * y) / ((k : ℂ) * I)) = ((k : ℂ) * I)⁻¹ * wD (l + k / 2) y := by
    intro y; rw [div_eq_mul_inv, ← mul_assoc, wD_mul_exp, mul_comm]
  have hint2 : Integrable (fun y => wD l y * (cexp ((k : ℂ) * I * y) / ((k : ℂ) * I))) :=
    ((integrable_wD (l + k / 2)).const_mul ((k : ℂ) * I)⁻¹).congr (Eventually.of_forall fun y => (e y).symm)
  have h := integral_mul_deriv_eq_deriv_mul (u := WD l) (v := fun y : ℝ => cexp ((k : ℂ) * I * y) / ((k : ℂ) * I))
    (u' := wD l) (v' := fun y : ℝ => cexp ((k : ℂ) * I * y)) (a' := 0) (b' := 0)
    (fun x _ => hasDerivAt_WD l x) (fun x _ => hv x) (integrable_WD_mul_exp hl k) hint2
    (hlim tendsto_exp_neg_abs_atBot) (hlim tendsto_exp_neg_abs_atTop)
  simp only [sub_zero, zero_sub] at h
  rw [h]
  simp_rw [e]
  rw [integral_const_mul, integral_wD]
  set X := xiLine ((l + k / 2 : ℝ) : ℂ)
  rw [mul_inv, Complex.inv_I]
  ring

/-- **Laugesen's eigenfunctions at distinct real zeros are Krein-orthogonal.** -/
theorem kreinPair_eq_zero {l m : ℝ} (hl : xiLine l = 0) (hm : xiLine m = 0) (hlm : l ≠ m) : kreinPair l m = 0 := by
  have hml : m - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlm)
  have hlm' : l - m ≠ 0 := sub_ne_zero.mpr hlm
  have h1 := integrable_WD_mul_exp hl (m - l)
  have h2 := integrable_WD_mul_exp hm (l - m)
  have hconj : Integrable (fun x => (starRingEnd ℂ) (I * (WD m x * cexp (((l - m : ℝ) : ℂ) * I * x)))) := by
    have hg := h2.const_mul I
    exact Integrable.mono' hg.norm (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  unfold kreinPair
  simp_rw [pair_integrand]
  rw [integral_add ((h1.comp_neg).const_mul I) hconj, integral_const_mul,
    integral_neg_eq_self (fun y => WD l y * cexp (((m - l : ℝ) : ℂ) * I * y)) volume, integral_conj,
    integral_const_mul, integral_WD_mul_exp hl hml, integral_WD_mul_exp hm hlm']
  have hc : (l + (m - l) / 2 : ℝ) = (m + (l - m) / 2 : ℝ) := by ring
  rw [hc]
  set X := xiLine ((m + (l - m) / 2 : ℝ) : ℂ) with hX
  have hXr : (starRingEnd ℂ) X = X := conj_xiLine _
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, hXr]
  have hml' : ((m - l : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hml
  have hlm'' : ((l - m : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlm'
  field_simp
  push_cast
  ring

/-! ### The signs -/

theorem deriv_nonneg_of_pos_right {g : ℝ → ℝ} {a b d : ℝ} (hab : a < b) (hd : HasDerivAt g d a) (h0 : g a = 0)
    (hpos : ∀ x ∈ Ioo a b, 0 < g x) : 0 ≤ d := by
  have ht : Tendsto (slope g a) (𝓝[>] a) (𝓝 d) := by
    have := hd.hasDerivWithinAt (s := Ioi a)
    rw [hasDerivWithinAt_iff_tendsto_slope] at this
    simpa using this
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  rw [slope_def_field, h0, sub_zero]
  exact (div_pos (hpos x hx) (sub_pos.mpr hx.1)).le

theorem deriv_nonpos_of_pos_left {g : ℝ → ℝ} {a b d : ℝ} (hab : a < b) (hd : HasDerivAt g d b) (h0 : g b = 0)
    (hpos : ∀ x ∈ Ioo a b, 0 < g x) : d ≤ 0 := by
  have ht : Tendsto (slope g b) (𝓝[<] b) (𝓝 d) := by
    have := hd.hasDerivWithinAt (s := Iio b)
    rw [hasDerivWithinAt_iff_tendsto_slope] at this
    simpa using this
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field, h0, sub_zero]
  exact (div_neg_of_pos_of_neg (hpos x hx) (sub_neg.mpr hx.2)).le

/-- A continuous function with no zero on `(a, b)` keeps one sign there. -/
theorem sign_const {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b) (hne : ∀ x ∈ Ioo a b, g x ≠ 0) :
    (∀ x ∈ Ioo a b, 0 < g x) ∨ (∀ x ∈ Ioo a b, g x < 0) := by
  set c := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have key : ∀ x ∈ Ioo a b, 0 < g x ∨ g x < 0 := fun x hx => lt_or_gt_of_ne (hne x hx).symm
  rcases key c hc with hgc | hgc
  · left
    intro x hx
    by_contra hle'
    have hle : g x ≤ 0 := not_lt.mp hle'
    have hsub : uIcc x c ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hc
    have h0 : (0 : ℝ) ∈ uIcc (g x) (g c) := mem_uIcc.mpr (Or.inl ⟨hle, hgc.le⟩)
    obtain ⟨s, hs, hgs⟩ := intermediate_value_uIcc hg.continuousOn h0
    exact hne s (hsub hs) hgs
  · right
    intro x hx
    by_contra hle'
    have hle : 0 ≤ g x := not_lt.mp hle'
    have hsub : uIcc x c ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hc
    have h0 : (0 : ℝ) ∈ uIcc (g x) (g c) := mem_uIcc.mpr (Or.inr ⟨hgc.le, hle⟩)
    obtain ⟨s, hs, hgs⟩ := intermediate_value_uIcc hg.continuousOn h0
    exact hne s (hsub hs) hgs

/-- **At two consecutive simple real zeros the Krein norms have opposite signs.** -/
theorem krein_signs_alternate {a b : ℝ} (hab : a < b) (ha : xiLine a = 0) (hb : xiLine b = 0)
    (hgap : ∀ t ∈ Ioo a b, xiLine t ≠ 0) (hsa : deriv xiLine a ≠ 0) (hsb : deriv xiLine b ≠ 0) :
    (krein a).re * (krein b).re < 0 := by
  rw [krein_re ha, krein_re hb, neg_mul_neg]
  have hne : ∀ x ∈ Ioo a b, XiR x ≠ 0 := fun x hx h => hgap x hx ((XiR_eq_zero_iff x).mp h)
  have hga : XiR a = 0 := (XiR_eq_zero_iff a).mpr ha
  have hgb : XiR b = 0 := (XiR_eq_zero_iff b).mpr hb
  have hda : (deriv xiLine a).re ≠ 0 := fun h => hsa (by rw [deriv_xiLine_ofReal, h]; simp)
  have hdb : (deriv xiLine b).re ≠ 0 := fun h => hsb (by rw [deriv_xiLine_ofReal, h]; simp)
  rcases sign_const continuous_XiR hab hne with hpos | hneg
  · have h1 := deriv_nonneg_of_pos_right hab (hasDerivAt_XiR a) hga hpos
    have h2 := deriv_nonpos_of_pos_left hab (hasDerivAt_XiR b) hgb hpos
    exact mul_neg_of_pos_of_neg (lt_of_le_of_ne h1 (Ne.symm hda)) (lt_of_le_of_ne h2 hdb)
  · have hpos' : ∀ x ∈ Ioo a b, 0 < (-XiR) x := fun x hx => by simpa using hneg x hx
    have h1 := deriv_nonneg_of_pos_right hab (hasDerivAt_XiR a).neg (by simp [hga]) hpos'
    have h2 := deriv_nonpos_of_pos_left hab (hasDerivAt_XiR b).neg (by simp [hgb]) hpos'
    have h1' : (deriv xiLine a).re < 0 := lt_of_le_of_ne (by linarith) hda
    have h2' : 0 < (deriv xiLine b).re := lt_of_le_of_ne (by linarith) (Ne.symm hdb)
    exact mul_neg_of_neg_of_pos h1' h2'

/-- **The first positive simple zero has positive Krein norm** (`Ξ(0) = ξ(½) > 0`). -/
theorem krein_first_pos {b : ℝ} (hb0 : 0 < b) (hb : xiLine b = 0) (hgap : ∀ t ∈ Ioo 0 b, xiLine t ≠ 0)
    (hsb : deriv xiLine b ≠ 0) : 0 < (krein b).re := by
  rw [krein_re hb]
  have h0 : 0 < XiR 0 := by
    have := (RH.Plans.FillDeBruijn.posOnImagAxis_xiLine 0).1
    simpa [XiR] using this
  have hne : ∀ x ∈ Ioo 0 b, XiR x ≠ 0 := fun x hx h => hgap x hx ((XiR_eq_zero_iff x).mp h)
  have hpos : ∀ x ∈ Ioo 0 b, 0 < XiR x := by
    rcases sign_const continuous_XiR hb0 hne with h | h
    · exact h
    · exfalso
      -- `XiR` is positive at `0` and negative just right of it
      have hcont := continuous_XiR.continuousAt (x := 0)
      have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < XiR x := hcont.eventually (lt_mem_nhds h0)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      set x := min (ε / 2) (b / 2)
      have hx0 : 0 < x := lt_min (by linarith) (by linarith)
      have hxb : x < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hxε : dist x 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact lt_asymm (hball hxε) (h x ⟨hx0, hxb⟩)
  have hgb : XiR b = 0 := (XiR_eq_zero_iff b).mpr hb
  have hdb : (deriv xiLine b).re ≠ 0 := fun h => hsb (by rw [deriv_xiLine_ofReal, h]; simp)
  have h2 := deriv_nonpos_of_pos_left hb0 (hasDerivAt_XiR b) hgb hpos
  have : (deriv xiLine b).re < 0 := lt_of_le_of_ne h2 hdb
  linarith

/-! ### The Gram matrix on finite spans, and the positive metric -/

theorem integrable_pair {l m : ℝ} (hl : xiLine l = 0) (hm : xiLine m = 0) :
    Integrable (fun x => vD l (-x) * (starRingEnd ℂ) (hD m x) + hD l (-x) * (starRingEnd ℂ) (vD m x)) := by
  have h1 := integrable_WD_mul_exp hl (m - l)
  have h2 := (integrable_WD_mul_exp hm (l - m)).const_mul I
  have hconj : Integrable (fun x => (starRingEnd ℂ) (I * (WD m x * cexp (((l - m : ℝ) : ℂ) * I * x)))) :=
    Integrable.mono' h2.norm (Complex.continuous_conj.comp_aestronglyMeasurable h2.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  have e : (fun x => vD l (-x) * (starRingEnd ℂ) (hD m x) + hD l (-x) * (starRingEnd ℂ) (vD m x)) =
      fun x => I * (WD l (-x) * cexp (((m - l : ℝ) : ℂ) * I * ((-x : ℝ) : ℂ))) +
        (starRingEnd ℂ) (I * (WD m x * cexp (((l - m : ℝ) : ℂ) * I * x))) := funext (pair_integrand l m)
  rw [e]
  exact ((h1.comp_neg).const_mul I).add hconj

theorem kreinPair_eq_ite {l m : ℝ} (hl : xiLine l = 0) (hm : xiLine m = 0) :
    kreinPair l m = if l = m then krein l else 0 := by
  split_ifs with h
  · rw [h]; rfl
  · exact kreinPair_eq_zero hl hm h

/-- Laugesen's eigenfunctions combined with coefficients `a` over a finite set of zeros: first components. -/
def spanU (S : Finset ℝ) (a : ℝ → ℂ) (x : ℝ) : ℂ := ∑ γ ∈ S, a γ * hD γ x

/-- Second components. -/
def spanV (S : Finset ℝ) (a : ℝ → ℂ) (x : ℝ) : ℂ := ∑ γ ∈ S, a γ * vD γ x

/-- The Krein form `[Y, Z]_J = ⟪J Y, Z⟫` of `Y = (U, V)`, `Z = (U', V')`, with `J Y(x) = (V(-x), U(-x))`. -/
def kreinForm (U V U' V' : ℝ → ℂ) : ℂ :=
  ∫ x, (V (-x) * (starRingEnd ℂ) (U' x) + U (-x) * (starRingEnd ℂ) (V' x))

/-- **The Gram matrix of the Krein form on Laugesen's eigenfunctions is diagonal**, with diagonal `-Ξ′(γ)`. -/
theorem kreinForm_span (S : Finset ℝ) (hS : ∀ γ ∈ S, xiLine γ = 0) (a b : ℝ → ℂ) :
    kreinForm (spanU S a) (spanV S a) (spanU S b) (spanV S b) = ∑ γ ∈ S, a γ * (starRingEnd ℂ) (b γ) * krein γ := by
  set P : ℝ → ℝ → ℝ → ℂ := fun l m x => vD l (-x) * (starRingEnd ℂ) (hD m x) + hD l (-x) * (starRingEnd ℂ) (vD m x)
    with hP
  have hpt : ∀ x, spanV S a (-x) * (starRingEnd ℂ) (spanU S b x) + spanU S a (-x) * (starRingEnd ℂ) (spanV S b x) =
      ∑ γ ∈ S, ∑ γ' ∈ S, a γ * (starRingEnd ℂ) (b γ') * P γ γ' x := by
    intro x
    simp only [spanU, spanV, map_sum, map_mul, hP]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    ring
  unfold kreinForm
  simp_rw [hpt]
  rw [integral_finsetSum _ fun γ hγ => integrable_finsetSum _ fun γ' hγ' =>
    (integrable_pair (hS γ hγ) (hS γ' hγ')).const_mul _]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [integral_finsetSum _ fun γ' hγ' => (integrable_pair (hS γ hγ) (hS γ' hγ')).const_mul _]
  have hterm : ∀ γ' ∈ S, ∫ x, a γ * (starRingEnd ℂ) (b γ') * P γ γ' x =
      if γ = γ' then a γ * (starRingEnd ℂ) (b γ) * krein γ else 0 := by
    intro γ' hγ'
    rw [integral_const_mul]
    have : ∫ x, P γ γ' x = kreinPair γ γ' := rfl
    rw [this, kreinPair_eq_ite (hS γ hγ) (hS γ' hγ')]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq S γ, if_pos hγ]

/-- The sign of the Krein norm: Bender's `C` on Laugesen's eigenfunctions. -/
def kreinSign (γ : ℝ) : ℂ := if 0 < (krein γ).re then 1 else -1

theorem krein_ofReal {l : ℝ} (hl : xiLine l = 0) : krein l = ((krein l).re : ℂ) := by
  rw [krein_eq hl, deriv_xiLine_ofReal l]; simp

theorem kreinSign_mul {l : ℝ} (hl : xiLine l = 0) : kreinSign l * krein l = ((|(krein l).re| : ℝ) : ℂ) := by
  have hk := krein_ofReal hl
  unfold kreinSign
  split_ifs with h
  · rw [one_mul, abs_of_pos h]; exact hk
  · rw [abs_of_nonpos (not_lt.mp h)]
    conv_lhs => rw [hk]
    push_cast; ring

/-- **The Hilbert–Pólya metric on a finite span.** `B(Y, Z) = [C Y, Z]_J`, with `C` the Krein sign, is
`∑ |a_γ|² |Ξ′(γ)|` on `Y = ∑ a_γ Y_γ`. -/
theorem hpForm_span (S : Finset ℝ) (hS : ∀ γ ∈ S, xiLine γ = 0) (a : ℝ → ℂ) :
    kreinForm (spanU S fun γ => kreinSign γ * a γ) (spanV S fun γ => kreinSign γ * a γ) (spanU S a) (spanV S a) =
      ∑ γ ∈ S, ((‖a γ‖ ^ 2 * |(krein γ).re| : ℝ) : ℂ) := by
  rw [kreinForm_span S hS]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have h := kreinSign_mul (hS γ hγ)
  have ha : a γ * (starRingEnd ℂ) (a γ) = ((‖a γ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc kreinSign γ * a γ * (starRingEnd ℂ) (a γ) * krein γ
      = (a γ * (starRingEnd ℂ) (a γ)) * (kreinSign γ * krein γ) := by ring
    _ = _ := by rw [ha, h]; push_cast; ring

/-- **It is positive definite when the zeros are simple**: `B(Y, Y) > 0` for `Y ≠ 0` in the span. -/
theorem hpForm_span_pos (S : Finset ℝ) (hS : ∀ γ ∈ S, xiLine γ = 0) (hsimple : ∀ γ ∈ S, deriv xiLine γ ≠ 0)
    (a : ℝ → ℂ) (ha : ∃ γ ∈ S, a γ ≠ 0) :
    0 < (kreinForm (spanU S fun γ => kreinSign γ * a γ) (spanV S fun γ => kreinSign γ * a γ)
      (spanU S a) (spanV S a)).re := by
  rw [hpForm_span S hS, Complex.re_sum]
  simp only [Complex.ofReal_re]
  obtain ⟨γ₀, hγ₀, ha₀⟩ := ha
  have hterm : ∀ γ ∈ S, 0 ≤ ‖a γ‖ ^ 2 * |(krein γ).re| := fun γ _ => by positivity
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm hγ₀)
  have hk : (krein γ₀).re ≠ 0 := by
    rw [krein_re (hS γ₀ hγ₀)]
    intro h
    apply hsimple γ₀ hγ₀
    rw [deriv_xiLine_ofReal]
    simp only [neg_eq_zero] at h
    rw [h]; simp
  have : 0 < ‖a γ₀‖ := norm_pos_iff.mpr ha₀
  positivity

end

end RH.ZetaDirac
