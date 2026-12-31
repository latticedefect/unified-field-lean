import Vendor.Whole.Dec30.EinsteinLimit.OnlyCurrent

/-!
# The current on the lattice: the Laplacians

`𝒳 F = ∑_j h_j (X(z_j)·∇_j F + ½ q(z_j) F)` is the operator of `OnlyCurrent.lean`, `X = χ (α + β z)`. What it does to the kinetic energy `∑_i −y_i²Δ_i`:

* `tXX`, `tYY`, `tXY`, `dq`: the coefficients `T_ab = ∂_a X^b + ∂_b X^a − (2 X^y/y) δ_ab` and `y ∇q`. **`coef_zero`**: they vanish where the cut-off is `1`, because there `X` is the field of a motion of the half plane.
  `Fld.coef_bounds`: they are bounded, the field having compact support in the table.
* `integral_kin_one`: in one point, `∫ 2 Re (conj (−y²Δf) (X·∇f + ½ q f)) dμ = ∫ (y² T_ab Re(∂_a f̄ ∂_b f) + y² Re(f ∇q·∇f̄)) dμ`: the difference is the integral of the divergence of
  `V_b = X^b |∇f|² − 2 Re(∂_b f̄ X^a ∂_a f) − q Re(f̄ ∂_b f)`, which is of class `C¹` and vanishes off the support of `χ` (`kin_algebra`: the pointwise identity).
* `kin_same`: the Laplacian of the point `j` and the field at `j`: at most a constant times the energy of the point `j` where `z_j ∉ U`, plus `‖F‖²`.
* `kin_off`: the Laplacian of one point and the field at another give `0` on finite sums of waves, since the field at `j` keeps the waves of the other points (`wave_orth`).
* **`XF_kinetic`**: the sum over all points. The constant does not depend on the number of the points.

Used by name: `integral_div_eq_zero`, `integral_eq_zero_slice` (`OnlyCurrentOne.lean`), `XF_anti` (`OnlyCurrent.lean`), `hypLap_eq` (`BilliardBound/WaveDoor.lean`), `pxx_eq_second`, `pyy_eq_second` (`ManyPoints/Moebius.lean`),
`sl_waveF`, `lv_waveC`, `cv_waveC` (`ManyPoints/WaveProducts.lean`), `lv_ae`, `cv_ae` (`ManyPoints/Geometry.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate

namespace Current

/-! ## 1. The coefficients -/

section coef

variable (X : ℂ → ℂ)

/-- `2 ∂_x X^x − 2 X^y/y`. -/
def tXX (w : ℂ) : ℝ := 2 * (fderiv ℝ X w 1).re - 2 * (X w).im / w.im

/-- `2 ∂_y X^y − 2 X^y/y`. -/
def tYY (w : ℂ) : ℝ := 2 * (fderiv ℝ X w Complex.I).im - 2 * (X w).im / w.im

/-- `∂_x X^y + ∂_y X^x`. -/
def tXY (w : ℂ) : ℝ := (fderiv ℝ X w 1).im + (fderiv ℝ X w Complex.I).re

/-- `y` times the derivative of the divergence along `v`. -/
def dq (v w : ℂ) : ℝ := w.im * fderiv ℝ (divX X) w v

end coef

theorem Fld.coef_bounds {X : ℂ → ℂ} {K : Set ℂ} (hX : Fld X K) : ∃ C, 0 ≤ C ∧ ∀ w, |tXX X w| ≤ C ∧ |tYY X w| ≤ C ∧ |tXY X w| ≤ C ∧ |dq X 1 w| ≤ C ∧ |dq X Complex.I w| ≤ C := by
  have ci : ContinuousOn (fun w : ℂ => w.im) upper := Complex.continuous_im.continuousOn
  have hn : ∀ w ∈ upper, w.im ≠ 0 := fun w hw => (show 0 < w.im from hw).ne'
  have cd : ∀ v, Continuous fun w => fderiv ℝ X w v := fun v => (hX.contDiff_fderiv v).continuous
  have c2 : ContinuousOn (fun w : ℂ => 2 * (X w).im / w.im) upper := (continuous_const.mul (Complex.continuous_im.comp hX.smooth.continuous)).continuousOn.div ci hn
  have cq : ∀ v, ContinuousOn (dq X v) upper := fun v => ci.mul ((hX.contDiffOn_divX.continuousOn_fderiv_of_isOpen isOpen_upper (by simp)).clm_apply continuousOn_const)
  have zq : ∀ v w, w ∉ K → dq X v w = 0 := fun v w hw => by
    have : divX X =ᶠ[𝓝 w] fun _ => 0 := by filter_upwards [hX.compact.isClosed.isOpen_compl.mem_nhds hw] with x hx using hX.divX_off hx
    rw [dq, this.fderiv_eq]; simp
  obtain ⟨A, a0, a1⟩ := bdd_of_off hX.compact hX.inside (u := tXX X) ((continuous_const.mul (Complex.continuous_re.comp (cd 1))).continuousOn.sub c2) fun w hw => by simp [tXX, hX.fderiv_off hw, hX.off w hw]
  obtain ⟨B, b0, b1⟩ := bdd_of_off hX.compact hX.inside (u := tYY X) ((continuous_const.mul (Complex.continuous_im.comp (cd Complex.I))).continuousOn.sub c2) fun w hw => by simp [tYY, hX.fderiv_off hw, hX.off w hw]
  obtain ⟨D, d0, d1⟩ := bdd_of_off hX.compact hX.inside (u := tXY X) ((Complex.continuous_im.comp (cd 1)).add (Complex.continuous_re.comp (cd Complex.I))).continuousOn fun w hw => by simp [tXY, hX.fderiv_off hw]
  obtain ⟨E, e0, e1⟩ := bdd_of_off hX.compact hX.inside (cq 1) (zq 1)
  obtain ⟨G, g0, g1⟩ := bdd_of_off hX.compact hX.inside (cq Complex.I) (zq Complex.I)
  exact ⟨A + B + D + E + G, by positivity, fun w => ⟨(a1 w).trans (by linarith), (b1 w).trans (by linarith), (d1 w).trans (by linarith), (e1 w).trans (by linarith), (g1 w).trans (by linarith)⟩⟩

/-- **Where the field is `α + β z` the coefficients vanish**: it is the field of a motion of the half plane. -/
theorem coef_zero {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) {w : ℂ} (hw : w ∈ U) (hy : w.im ≠ 0) :
    tXX (vf χ α β) w = 0 ∧ tYY (vf χ α β) w = 0 ∧ tXY (vf χ α β) w = 0 ∧ dq (vf χ α β) 1 w = 0 ∧ dq (vf χ α β) Complex.I w = 0 := by
  have hv : ∀ x ∈ U, vf χ α β x = α + β * x := fun x hx => by rw [vf, hχ.one x hx, one_smul]
  have hd : ∀ x ∈ U, ∀ v, fderiv ℝ (vf χ α β) x v = β * v := fun x hx v => by
    have h1 : vf χ α β =ᶠ[𝓝 x] fun x => (α : ℂ) + β * x := by filter_upwards [hχ.isOpen.mem_nhds hx] with y hy using hv y hy
    have h2 : HasFDerivAt (fun x : ℂ => (α : ℂ) + β * x) ((β : ℂ) • ContinuousLinearMap.id ℝ ℂ) x := ((hasFDerivAt_id (𝕜 := ℝ) x).const_mul (β : ℂ)).const_add _
    rw [h1.fderiv_eq, h2.fderiv]; rfl
  have hq : ∀ x ∈ U, x.im ≠ 0 → divX (vf χ α β) x = 0 := fun x hx hx0 => by
    rw [divX, hd x hx, hd x hx, hv x hx]
    simp
    field_simp
    ring
  have hq' : ∀ v, dq (vf χ α β) v w = 0 := fun v => by
    have : divX (vf χ α β) =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hχ.isOpen.mem_nhds hw, (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hy] with x h1 h2 using hq x h1 h2
    rw [dq, this.fderiv_eq]; simp
  refine ⟨?_, ?_, ?_, hq' _, hq' _⟩
  · rw [tXX, hd w hw, hv w hw]; simp; field_simp; ring
  · rw [tYY, hd w hw, hv w hw]; simp; field_simp; ring
  · rw [tXY, hd w hw, hd w hw]; simp

/-! ## 2. One point -/

/-- The density of the rate of the energy of one point along the field. -/
def kd (X : ℂ → ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (w.im : ℂ) ^ 2 * (tXX X w * (conj (fderiv ℝ f w 1) * fderiv ℝ f w 1) + tYY X w * (conj (fderiv ℝ f w Complex.I) * fderiv ℝ f w Complex.I) +
    tXY X w * (conj (fderiv ℝ f w 1) * fderiv ℝ f w Complex.I + conj (fderiv ℝ f w Complex.I) * fderiv ℝ f w 1)) +
  (w.im : ℂ) / 2 * (f w * (dq X 1 w * conj (fderiv ℝ f w 1) + dq X Complex.I w * conj (fderiv ℝ f w Complex.I)) +
    conj (f w) * (dq X 1 w * fderiv ℝ f w 1 + dq X Complex.I w * fderiv ℝ f w Complex.I))

theorem second_symm {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f upper) (z : ℍ) : fderiv ℝ (fun w => fderiv ℝ f w 1) z Complex.I = fderiv ℝ (fun w => fderiv ℝ f w Complex.I) z 1 := by
  have hz : (z : ℂ) ∈ upper := z.im_pos
  have h1 : ContDiffAt ℝ 2 f z := hf.contDiffAt (isOpen_upper.mem_nhds hz)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) z := (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 : ∀ u v : ℂ, fderiv ℝ (fun w => fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := fun u v => by
    rw [fderiv_clm_apply h2 (differentiableAt_const _)]; simp
  rw [h3, h3]
  exact h1.isSymmSndFDerivAt (by simp) Complex.I 1

/-- The algebra of the pointwise identity. -/
theorem kin_algebra (y f f' f1 f1' f2 f2' f11 f11' f12 f12' f22 f22' X1 X2 X11 X12 X21 X22 q1 q2 : ℂ) (hy : y ≠ 0) :
    -y ^ 2 * (f11' + f22') * (X1 * f1 + X2 * f2 + 1 / 2 * (X11 + X22 - 2 * X2 / y) * f) + -y ^ 2 * (f11 + f22) * (X1 * f1' + X2 * f2' + 1 / 2 * (X11 + X22 - 2 * X2 / y) * f') -
      (y ^ 2 * ((2 * X11 - 2 * X2 / y) * (f1' * f1) + (2 * X22 - 2 * X2 / y) * (f2' * f2) + (X21 + X12) * (f1' * f2 + f2' * f1)) +
        y / 2 * (f * (y * q1 * f1' + y * q2 * f2') + f' * (y * q1 * f1 + y * q2 * f2))) =
    y ^ 2 * ((X1 * (f1' * f11 + f1 * f11' + (f2' * f12 + f2 * f12')) + (f1' * f1 + f2' * f2) * X11 -
        (f1' * (X1 * f11 + f1 * X11 + (X2 * f12 + f2 * X21)) + (X1 * f1 + X2 * f2) * f11' + (f1 * (X1 * f11' + f1' * X11 + (X2 * f12' + f2' * X21)) + (X1 * f1' + X2 * f2') * f11)) -
        ((X11 + X22 - 2 * X2 / y) * (f' * f11 + f1 * f1' + (f * f11' + f1' * f1)) + (f' * f1 + f * f1') * q1) * (1 / 2)) +
      (X2 * (f1' * f12 + f1 * f12' + (f2' * f22 + f2 * f22')) + (f1' * f1 + f2' * f2) * X22 -
        (f2' * (X1 * f12 + f1 * X12 + (X2 * f22 + f2 * X22)) + (X1 * f1 + X2 * f2) * f22' + (f2 * (X1 * f12' + f1' * X12 + (X2 * f22' + f2' * X22)) + (X1 * f1' + X2 * f2') * f22)) -
        ((X11 + X22 - 2 * X2 / y) * (f' * f22 + f2 * f2' + (f * f22' + f2' * f2)) + (f' * f2 + f * f2') * q2) * (1 / 2))) := by
  field_simp
  ring

/-- **The rate of the energy of one point along the field**, is the integral of `kd`. -/
theorem integral_kin_one {X : ℂ → ℂ} {K : Set ℂ} (hX : Fld X K) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f upper) :
    ∫ z : ℍ, (conj (RH.Paths.Scattering.hypLap f z) * x1 X f z + RH.Paths.Scattering.hypLap f z * conj (x1 X f z) - kd X f z) ∂muT = 0 := by
  have hf1 : ContDiffOn ℝ 1 f upper := hf.of_le (by norm_num)
  have cj : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ 1 g upper → ContDiffOn ℝ 1 (fun w => conj (g w)) upper := fun h => (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn h
  have cX : ContDiff ℝ 1 X := hX.smooth.of_le (by exact_mod_cast le_top)
  have cr : ContDiffOn ℝ 1 (fun w => ((X w).re : ℂ)) upper := (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp cX)).contDiffOn
  have ci : ContDiffOn ℝ 1 (fun w => ((X w).im : ℂ)) upper := (Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp cX)).contDiffOn
  have cqr : ContDiffOn ℝ 1 (divX X) upper := hX.contDiffOn_divX.of_le (by exact_mod_cast le_top)
  have cq : ContDiffOn ℝ 1 (fun w => (divX X w : ℂ)) upper := Complex.ofRealCLM.contDiff.comp_contDiffOn cqr
  obtain ⟨g1, hg1⟩ : ∃ g : ℂ → ℂ, g = fun w => fderiv ℝ f w 1 := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℂ → ℂ, g = fun w => fderiv ℝ f w Complex.I := ⟨_, rfl⟩
  have c1 : ContDiffOn ℝ 1 g1 upper := hg1 ▸ contDiffOn_fderiv hf 1
  have c2 : ContDiffOn ℝ 1 g2 upper := hg2 ▸ contDiffOn_fderiv hf Complex.I
  have ca := (cr.mul c1).add (ci.mul c2)
  have ca' := (cr.mul (cj c1)).add (ci.mul (cj c2))
  have cn := ((cj c1).mul c1).add ((cj c2).mul c2)
  have half : ContDiffOn ℝ 1 (fun _ : ℂ => (1 / 2 : ℂ)) upper := contDiffOn_const
  rw [← integral_div_eq_zero hX.compact hX.inside
    (V₁ := fun w => ((X w).re : ℂ) * (conj (g1 w) * g1 w + conj (g2 w) * g2 w) - (conj (g1 w) * ((X w).re * g1 w + (X w).im * g2 w) + g1 w * ((X w).re * conj (g1 w) + (X w).im * conj (g2 w))) -
      (divX X w : ℂ) * (conj (f w) * g1 w + f w * conj (g1 w)) * (1 / 2))
    (V₂ := fun w => ((X w).im : ℂ) * (conj (g1 w) * g1 w + conj (g2 w) * g2 w) - (conj (g2 w) * ((X w).re * g1 w + (X w).im * g2 w) + g2 w * ((X w).re * conj (g1 w) + (X w).im * conj (g2 w))) -
      (divX X w : ℂ) * (conj (f w) * g2 w + f w * conj (g2 w)) * (1 / 2))
    (((cr.mul cn).sub (((cj c1).mul ca).add (c1.mul ca'))).sub ((cq.mul (((cj hf1).mul c1).add (hf1.mul (cj c1)))).mul half))
    (((ci.mul cn).sub (((cj c2).mul ca).add (c2.mul ca'))).sub ((cq.mul (((cj hf1).mul c2).add (hf1.mul (cj c2)))).mul half))
    (fun w hw => by simp [hX.off w hw, hX.divX_off hw]) (fun w hw => by simp [hX.off w hw, hX.divX_off hw])]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hz : (z : ℂ) ∈ upper := z.im_pos
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have dat : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ 1 g upper → DifferentiableAt ℝ g z := fun h => (h.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hz)
  have dX : HasFDerivAt X (fderiv ℝ X z) z := (cX.differentiable one_ne_zero z).hasFDerivAt
  have dr : ∀ v, DD (fun w => ((X w).re : ℂ)) z v (((fderiv ℝ X z v).re : ℝ) : ℂ) := fun v => ⟨_, Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) (Complex.reCLM.hasFDerivAt.comp (z : ℂ) dX), rfl⟩
  have di : ∀ v, DD (fun w => ((X w).im : ℂ)) z v (((fderiv ℝ X z v).im : ℝ) : ℂ) := fun v => ⟨_, Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) (Complex.imCLM.hasFDerivAt.comp (z : ℂ) dX), rfl⟩
  have dq' : ∀ v, DD (fun w => (divX X w : ℂ)) z v ((fderiv ℝ (divX X) z v : ℝ) : ℂ) := fun v => DD.ofReal ((cqr.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hz)) v
  have h0 := fun v => DD.of (dat hf1) v
  have h1 := fun v => DD.of (dat c1) v
  have h2 := fun v => DD.of (dat c2) v
  have hh : ∀ v, DD (fun _ : ℂ => (1 / 2 : ℂ)) z v 0 := fun v => ⟨0, hasFDerivAt_const _ _, rfl⟩
  have hn := fun v => ((h1 v).conj'.mul (h1 v)).add ((h2 v).conj'.mul (h2 v))
  have ha := fun v => ((dr v).mul (h1 v)).add ((di v).mul (h2 v))
  have ha' := fun v => ((dr v).mul (h1 v).conj').add ((di v).mul (h2 v).conj')
  have e1 := ((((dr 1).mul (hn 1)).sub (((h1 1).conj'.mul (ha 1)).add ((h1 1).mul (ha' 1)))).sub (((dq' 1).mul (((h0 1).conj'.mul (h1 1)).add ((h0 1).mul (h1 1).conj'))).mul (hh 1))).eq
  have e2 := ((((di Complex.I).mul (hn Complex.I)).sub (((h2 Complex.I).conj'.mul (ha Complex.I)).add ((h2 Complex.I).mul (ha' Complex.I)))).sub
    (((dq' Complex.I).mul (((h0 Complex.I).conj'.mul (h2 Complex.I)).add ((h0 Complex.I).mul (h2 Complex.I).conj'))).mul (hh Complex.I))).eq
  have es : fderiv ℝ g1 z Complex.I = fderiv ℝ g2 z 1 := by rw [hg1, hg2]; exact second_symm hf z
  have eL : RH.Paths.Scattering.hypLap f z = -(z.im : ℂ) ^ 2 * (fderiv ℝ g1 z 1 + fderiv ℝ g2 z Complex.I) := by
    have e := hypLap_eq f (z.re, z.im)
    simp only [coe_xy] at e
    rw [e, pxx_eq_second hf, pyy_eq_second hf, hg1, hg2]
  have f1 : fderiv ℝ f z 1 = g1 z := by rw [hg1]
  have f2 : fderiv ℝ f z Complex.I = g2 z := by rw [hg2]
  simp only
  rw [e1, e2, eL, es, x1, kd, split_one (fderiv ℝ f z) (X z), f1, f2]
  have key := kin_algebra (z.im : ℂ) (f z) (conj (f z)) (g1 z) (conj (g1 z)) (g2 z) (conj (g2 z)) (fderiv ℝ g1 z 1) (conj (fderiv ℝ g1 z 1)) (fderiv ℝ g2 z 1) (conj (fderiv ℝ g2 z 1))
    (fderiv ℝ g2 z Complex.I) (conj (fderiv ℝ g2 z Complex.I)) ((X z).re) ((X z).im) ((fderiv ℝ X z 1).re) ((fderiv ℝ X z Complex.I).re) ((fderiv ℝ X z 1).im) ((fderiv ℝ X z Complex.I).im)
    ((fderiv ℝ (divX X) z 1 : ℝ) : ℂ) ((fderiv ℝ (divX X) z Complex.I : ℝ) : ℂ) hy
  have eq : ((divX X z : ℝ) : ℂ) = (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im - 2 * (X z).im / z.im := by rw [divX]; push_cast; rfl
  have eq' : ((1 / 2 * divX X z : ℝ) : ℂ) = 1 / 2 * ((fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im - 2 * (X z).im / z.im) := by rw [← eq]; push_cast; ring
  rw [eq, eq']
  simp only [tXX, tYY, tXY, dq, map_add, map_sub, map_mul, map_neg, map_pow, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.real_smul, coe_im]
  push_cast
  linear_combination key

/-! ## 3. The Laplacian of a point and the field at the same point -/

variable {N : ℕ}

/-- The density at the point `j`. -/
def kj (X : ℂ → ℂ) (j : Fin N) (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) : ℂ := kd X (sl F (cz z) j) (z j)

theorem kj_eq (X : ℂ → ℂ) {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (j : Fin N) (z : Fin N → ℍ) : kj X j F z =
    tXX X (z j) * (conj (Dx j F z) * Dx j F z) + tYY X (z j) * (conj (Dy j F z) * Dy j F z) + tXY X (z j) * (conj (Dx j F z) * Dy j F z + conj (Dy j F z) * Dx j F z) +
      1 / 2 * (F (cz z) * (dq X 1 (z j) * conj (Dx j F z) + dq X Complex.I (z j) * conj (Dy j F z)) + conj (F (cz z)) * (dq X 1 (z j) * Dx j F z + dq X Complex.I (z j) * Dy j F z)) := by
  rw [kj, kd, fderiv_sl hF, fderiv_sl hF, sl_self, Dx_eq hF, Dy_eq hF]
  simp only [map_mul, Complex.conj_ofReal, coe_im]
  ring

theorem norm_kj_le {X : ℂ → ℂ} {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (j : Fin N) (z : Fin N → ℍ) {C : ℝ} (h0 : 0 ≤ C) (h : |tXX X (z j)| ≤ C ∧ |tYY X (z j)| ≤ C ∧ |tXY X (z j)| ≤ C ∧ |dq X 1 (z j)| ≤ C ∧ |dq X Complex.I (z j)| ≤ C) :
    ‖kj X j F z‖ ≤ 3 * C * (‖Dx j F z‖ ^ 2 + ‖Dy j F z‖ ^ 2 + ‖F (cz z)‖ ^ 2) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, a = ‖Dx j F z‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖Dy j F z‖ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ‖F (cz z)‖ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ norm_nonneg _
  have b0 : 0 ≤ b := hb ▸ norm_nonneg _
  have c0 : 0 ≤ c := hc ▸ norm_nonneg _
  have n1 : ∀ (t : ℝ) (u v : ℂ), |t| ≤ C → ‖(t : ℂ) * (u * v)‖ ≤ C * (‖u‖ * ‖v‖) := fun t u v ht => by
    rw [norm_mul, norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right ht (by positivity)
  have n2 : ∀ (t s : ℝ) (u v : ℂ), |t| ≤ C → |s| ≤ C → ‖(t : ℂ) * u + s * v‖ ≤ C * (‖u‖ + ‖v‖) := fun t s u v ht hs => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have t1 := n1 _ (conj (Dx j F z)) (Dx j F z) a1
  have t2 := n1 _ (conj (Dy j F z)) (Dy j F z) a2
  have t3 : ‖(tXY X (z j) : ℂ) * (conj (Dx j F z) * Dy j F z + conj (Dy j F z) * Dx j F z)‖ ≤ C * (a * b + b * a) := by
    rw [norm_mul, Complex.norm_real]
    refine mul_le_mul a3 ((norm_add_le _ _).trans (le_of_eq ?_)) (norm_nonneg _) h0
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, ha, hb]
  have t4 : ‖(1 / 2 : ℂ) * (F (cz z) * (dq X 1 (z j) * conj (Dx j F z) + dq X Complex.I (z j) * conj (Dy j F z)) + conj (F (cz z)) * (dq X 1 (z j) * Dx j F z + dq X Complex.I (z j) * Dy j F z))‖ ≤ C * (c * (a + b)) := by
    have k1 := n2 _ _ (conj (Dx j F z)) (conj (Dy j F z)) a4 a5
    have k2 := n2 _ _ (Dx j F z) (Dy j F z) a4 a5
    rw [RCLike.norm_conj, RCLike.norm_conj] at k1
    rw [← ha, ← hb] at k1 k2
    have k3 := norm_add_le (F (cz z) * (dq X 1 (z j) * conj (Dx j F z) + dq X Complex.I (z j) * conj (Dy j F z))) (conj (F (cz z)) * (dq X 1 (z j) * Dx j F z + dq X Complex.I (z j) * Dy j F z))
    have k4 := mul_le_mul_of_nonneg_left k1 c0
    have k5 := mul_le_mul_of_nonneg_left k2 c0
    rw [norm_mul (F (cz z)), norm_mul (conj (F (cz z))), RCLike.norm_conj, ← hc] at k3
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  rw [RCLike.norm_conj, ← ha] at t1
  rw [RCLike.norm_conj, ← hb] at t2
  rw [kj_eq X hF, ← ha, ← hb, ← hc]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add₃_le.trans (add_le_add (add_le_add t1 t2) t3)) t4).trans ?_)
  have q1 := mul_nonneg h0 (sq_nonneg (a - b))
  have q2 := mul_nonneg h0 (sq_nonneg (a - c))
  have q3 := mul_nonneg h0 (sq_nonneg (b - c))
  have p1 := mul_nonneg h0 (sq_nonneg a)
  have p2 := mul_nonneg h0 (sq_nonneg b)
  have p3 := mul_nonneg h0 (sq_nonneg c)
  nlinarith

theorem continuous_kj {X : ℂ → ℂ} {K : Set ℂ} (hX : Fld X K) {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (j : Fin N) : Continuous (kj X j F) := by
  rw [funext (kj_eq X hF j)]
  have ci : ContinuousOn (fun w : ℂ => w.im) upper := Complex.continuous_im.continuousOn
  have hn : ∀ w ∈ upper, w.im ≠ 0 := fun w hw => (show 0 < w.im from hw).ne'
  have cd : ∀ v, Continuous fun w => fderiv ℝ X w v := fun v => (hX.contDiff_fderiv v).continuous
  have c2 : ContinuousOn (fun w : ℂ => 2 * (X w).im / w.im) upper := (continuous_const.mul (Complex.continuous_im.comp hX.smooth.continuous)).continuousOn.div ci hn
  have cq : ∀ v, ContinuousOn (dq X v) upper := fun v => ci.mul ((hX.contDiffOn_divX.continuousOn_fderiv_of_isOpen isOpen_upper (by simp)).clm_apply continuousOn_const)
  have up : ∀ {u : ℂ → ℝ}, ContinuousOn u upper → Continuous fun z : Fin N → ℍ => ((u (z j) : ℝ) : ℂ) := fun h =>
    Complex.continuous_ofReal.comp (h.comp_continuous (continuous_coe.comp (continuous_apply j)) fun z => (z j).im_pos)
  have k1 := up (u := tXX X) ((continuous_const.mul (Complex.continuous_re.comp (cd 1))).continuousOn.sub c2)
  have k2 := up (u := tYY X) ((continuous_const.mul (Complex.continuous_im.comp (cd Complex.I))).continuousOn.sub c2)
  have k3 := up (u := tXY X) ((Complex.continuous_im.comp (cd 1)).add (Complex.continuous_re.comp (cd Complex.I))).continuousOn
  have k4 := up (cq 1)
  have k5 := up (cq Complex.I)
  have x := continuous_Dx hF j
  have y := continuous_Dy hF j
  have f := continuous_F hF
  have x' := Complex.continuous_conj.comp x
  have y' := Complex.continuous_conj.comp y
  have f' := Complex.continuous_conj.comp f
  exact (((k1.mul (x'.mul x)).add (k2.mul (y'.mul y))).add (k3.mul ((x'.mul y).add (y'.mul x)))).add
    (continuous_const.mul ((f.mul ((k4.mul x').add (k5.mul y'))).add (f'.mul ((k4.mul x).add (k5.mul y)))))

/-- **The Laplacian of the point `j` and the field at the point `j`**: only the part of the state where `z_j` is off the set on which the field is that of a motion counts. -/
theorem kin_same {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (j : Fin N) (F : Core N) (V : HN N), (V : (Fin N → ℍ) → ℂ) =ᵐ[muN N] xj (vf χ α β) j F.1 →
    ‖⟪lv j F, V⟫_ℂ + ⟪V, lv j F⟫_ℂ‖ ≤ C * (∫ z in {z | (z j : ℂ) ∉ U}, grad2 F j z ∂muN N + ‖cv none F‖ ^ 2) := by
  have hX := fld_vf hχ α β
  obtain ⟨C, h0, hC⟩ := hX.coef_bounds
  refine ⟨3 * C, by positivity, fun N j F V hV => ?_⟩
  have hc : IsCore F.1 := F.2
  have mX := memLp_xj hX hc j
  have i1 := integrable_conj_mul (hc.meml j) mX
  have i2 := integrable_conj_mul mX (hc.meml j)
  have ig : Integrable (fun z => grad2 F j z + ‖F.1 (cz z)‖ ^ 2) (muN N) := (integrable_grad2 F j).add (integrable_sq_comp none F)
  have hb : ∀ z, ‖kj (vf χ α β) j F.1 z‖ ≤ 3 * C * (grad2 F j z + ‖F.1 (cz z)‖ ^ 2) := fun z => norm_kj_le hc.c1 j z h0 (hC (z j))
  have ik : Integrable (kj (vf χ α β) j F.1) (muN N) := (ig.const_mul (3 * C)).mono' (continuous_kj hX hc.c1 j).aestronglyMeasurable (ae_of_all _ hb)
  have key : ∫ z, (conj (lapAt j F.1 z) * xj (vf χ α β) j F.1 z + conj (xj (vf χ α β) j F.1 z) * lapAt j F.1 z - kj (vf χ α β) j F.1 z) ∂muN N = 0 := by
    refine integral_eq_zero_slice ((i1.add i2).sub ik) j fun z => ?_
    simp only [xj_update, lapAt, kj, sl_update, Function.update_self]
    rw [← integral_kin_one hX (sl_contDiffOn hc.smooth (cz_mem z) j)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  have e : ⟪lv j F, V⟫_ℂ + ⟪V, lv j F⟫_ℂ = ∫ z, kj (vf χ α β) j F.1 z ∂muN N := by
    rw [inner_ae (lv_ae j F) hV, inner_ae hV (lv_ae j F)]
    refine (integral_add i1 i2).symm.trans (sub_eq_zero.1 ?_)
    exact (integral_sub (i1.add i2) ik).symm.trans key
  have hm : MeasurableSet {z : Fin N → ℍ | (z j : ℂ) ∉ U} := (hχ.isOpen.measurableSet.compl).preimage (measurable_coe.comp (measurable_pi_apply j))
  have hz : ∀ z, z ∉ {z : Fin N → ℍ | (z j : ℂ) ∉ U} → kj (vf χ α β) j F.1 z = 0 := fun z hz => by
    have hz' : (z j : ℂ) ∈ U := not_not.1 hz
    obtain ⟨a1, a2, a3, a4, a5⟩ := coef_zero hχ α β hz' (z j).im_pos.ne'
    rw [kj_eq _ hc.c1, a1, a2, a3, a4, a5]; simp
  rw [e, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono ik.norm.integrableOn (ig.const_mul (3 * C)).integrableOn hb).trans ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have i0 : Integrable (fun z => ‖F.1 (cz z)‖ ^ 2) (muN N) := integrable_sq_comp none F
  rw [integral_add (integrable_grad2 F j).integrableOn i0.integrableOn, norm_sq_cv]
  exact add_le_add le_rfl (setIntegral_le_integral i0 (ae_of_all _ fun z => sq_nonneg _))

/-! ## 4. The Laplacian of one point and the field at another -/

/-- **The field at the point `j` keeps the waves of the other points.** -/
theorem wave_orth {X : ℂ → ℂ} {κ : Type*} (T : WaveSystem κ) {i j : Fin N} (hij : i ≠ j) {P Q : Fin N → κ} (h : P i ≠ Q i) :
    ∫ z, conj ((T.waveC P).1 (cz z)) * xj X j (T.waveC Q).1 z ∂muN N = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : Fin N → ℍ → ℂ, g = fun (m : Fin N) (w : ℍ) => conj (T.ψ (P m) w) * if m = j then x1 X (T.ψ (Q j)) w else T.ψ (Q m) w := ⟨_, rfl⟩
  have e : ∀ z : Fin N → ℍ, conj ((T.waveC P).1 (cz z)) * xj X j (T.waveC Q).1 z = ∏ m, g m (z m) := fun z => by
    have hd : DifferentiableAt ℝ (T.ψ (Q j)) (z j) := ((wave_c1 (T.wave (Q j))).differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds (z j).im_pos)
    have e1 : xj X j (T.waveC Q).1 z = T.rest Q j (cz z) * x1 X (T.ψ (Q j)) (z j) := by
      show xj X j (T.waveF Q) z = _
      rw [xj, T.sl_waveF, x1, x1, fderiv_const_mul hd, smul_apply, smul_eq_mul]
      ring
    have e2 : (T.waveC P).1 (cz z) = ∏ m, T.ψ (P m) (z m) := rfl
    simp only [hg]
    rw [e1, e2, Finset.prod_mul_distrib, map_prod, ← Finset.mul_prod_erase Finset.univ (fun m => if m = j then x1 X (T.ψ (Q j)) (z m) else T.ψ (Q m) (z m)) (Finset.mem_univ j), if_pos rfl, WaveSystem.rest]
    congr 1
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun m hm => by rw [if_neg (Finset.ne_of_mem_erase hm)]; rfl
  rw [integral_congr_ae (ae_of_all _ e)]
  refine (integral_fintype_prod_eq_prod (μ := fun _ : Fin N => muT) (𝕜 := ℂ) g).trans (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  simp only [hg, if_neg hij]
  have h1 : ⟪T.b (P i), T.b (Q i)⟫_ℂ = 0 := T.b.orthonormal.2 h
  rw [← h1, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [T.rep (P i), T.rep (Q i)] with w a b
  rw [a, b, RCLike.inner_apply, mul_comm]

section off

variable {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ)

/-- The operator of the field at the point `j`. -/
abbrev Xe (j : Fin N) : Core N →ₗ[ℂ] HN N := XF hχ α β (Pi.single j 1)

theorem Xe_ae (j : Fin N) (F : Core N) : (Xe hχ α β j F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] xj (vf χ α β) j F.1 := by
  filter_upwards [XF_ae hχ α β (Pi.single j 1) F] with z hz
  rw [hz, Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem XF_sum (h : Fin N → ℝ) (F : Core N) : XF hχ α β h F = ∑ j, (h j : ℂ) • Xe hχ α β j F := by
  refine Lp.ext ?_
  have k1 : ∀ᵐ z ∂muN N, ∀ j, (Xe hχ α β j F : (Fin N → ℍ) → ℂ) z = xj (vf χ α β) j F.1 z := ae_all_iff.2 fun j => Xe_ae hχ α β j F
  have k2 : ∀ᵐ z ∂muN N, ∀ j, (((h j : ℂ) • Xe hχ α β j F : HN N) : (Fin N → ℍ) → ℂ) z = (h j : ℂ) * Xe hχ α β j F z := ae_all_iff.2 fun j => Lp.coeFn_smul _ _
  filter_upwards [XF_ae hχ α β h F, Lp.coeFn_finsetSum Finset.univ fun j => (h j : ℂ) • Xe hχ α β j F, k1, k2] with z a b c d
  rw [a, b, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [d, c]

theorem kin_off_waves {κ : Type*} (T : WaveSystem κ) {i j : Fin N} (hij : i ≠ j) (P Q : Fin N → κ) :
    ⟪lv i (T.waveC P), Xe hχ α β j (T.waveC Q)⟫_ℂ + ⟪Xe hχ α β j (T.waveC P), lv i (T.waveC Q)⟫_ℂ = 0 := by
  have h1 := XF_anti hχ α β (Pi.single j 1) (T.waveC Q) (T.waveC P)
  rw [T.lv_waveC, T.lv_waveC, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← T.cv_waveC, ← T.cv_waveC, h1]
  by_cases h : P i = Q i
  · rw [h]; ring
  · have h2 : ⟪cv none (T.waveC P), Xe hχ α β j (T.waveC Q)⟫_ℂ = 0 := by
      rw [inner_ae (cv_ae none _) (Xe_ae hχ α β j _)]
      exact wave_orth T hij h
    rw [h2] at h1
    rw [← neg_eq_iff_eq_neg.2 h1.symm.symm]
    simp

/-- **The Laplacian of one point and the field at another**: no contribution, on finite sums of waves. -/
theorem kin_off {κ : Type*} (T : WaveSystem κ) {i j : Fin N} (hij : i ≠ j) {F G : Core N} (hF : F ∈ Submodule.span ℂ (range (T.waveC (N := N)))) (hG : G ∈ Submodule.span ℂ (range (T.waveC (N := N)))) :
    ⟪lv i F, Xe hχ α β j G⟫_ℂ + ⟪Xe hχ α β j F, lv i G⟫_ℂ = 0 := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, rfl⟩ := hx
    induction hG using Submodule.span_induction with
    | mem y hy => obtain ⟨Q, rfl⟩ := hy; exact kin_off_waves hχ α β T hij P Q
    | zero => simp
    | add y y' _ _ h h' => rw [map_add, map_add, inner_add_right, inner_add_right]; linear_combination h + h'
    | smul a y _ h => rw [map_smul, map_smul, inner_smul_right, inner_smul_right]; linear_combination a * h
  | zero => simp
  | add x x' _ _ h h' => rw [map_add, map_add, inner_add_left, inner_add_left]; linear_combination h + h'
  | smul a x _ h => rw [map_smul, map_smul, inner_smul_left, inner_smul_left]; linear_combination (conj a) * h

end off

end Current

open Current

/-- **The rate of the kinetic energy along the field**: on finite sums of waves it is at most a constant times the energy of the points that are off the set on which the field is that of a motion of the half plane, and the norm.
The constant depends on the cut-off and the motion only, not on the number of the points. -/
theorem XF_kinetic {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : Type*} (T : WaveSystem κ) (N : ℕ) (h : Fin N → ℝ) (H : ℝ), (∀ j, |h j| ≤ H) →
    ∀ F ∈ Submodule.span ℂ (range (T.waveC (N := N))), |2 * (⟪∑ i, lv i F, XF hχ α β h F⟫_ℂ).re| ≤
      C * H * (∑ j, ∫ z in {z | (z j : ℂ) ∉ U}, grad2 F j z ∂muN N + N * ‖cv none F‖ ^ 2) := by
  obtain ⟨C, h0, hC⟩ := kin_same hχ α β
  refine ⟨C, h0, fun T N h H hH F hF => ?_⟩
  have e : ((2 * (⟪∑ i, lv i F, XF hχ α β h F⟫_ℂ).re : ℝ) : ℂ) = ∑ j, (h j : ℂ) * (⟪lv j F, Xe hχ α β j F⟫_ℂ + ⟪Xe hχ α β j F, lv j F⟫_ℂ) := by
    rw [← Complex.add_conj, inner_conj_symm, XF_sum, inner_sum, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal, ← mul_add, sum_inner, inner_sum, ← Finset.sum_add_distrib,
      Finset.sum_eq_single j (fun i _ hi => kin_off hχ α β T hi hF hF) (by simp)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ j : Fin N, H * (C * (∫ z in {z | (z j : ℂ) ∉ U}, grad2 F j z ∂muN N + ‖cv none F‖ ^ 2)) := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hH j) (hC N j F _ (Xe_ae hχ α β j F)) (norm_nonneg _) ((abs_nonneg _).trans (hH j))
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.XF_kinetic
