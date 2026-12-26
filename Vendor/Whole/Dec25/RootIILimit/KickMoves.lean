import Vendor.Whole.Dec25.RootIILimit.DirQuiet
import Vendor.Whole.Dec25.RootIILimit.KickSign
import Vendor.Whole.Dec24.GravityLaw.WallCrossing

/-!
# The exact energy of a kick and the exact speed it gives an insertion; an insertion moves, at every number of points

Notation: a kick is the multiplication of a state by `e^{is}`, `s = ∑_i c_i a(z_i)` a smeared field; `g_k = gphi a c k` are the components of the hyperbolic gradient of `s`, `gradM … k` the multiplication by `g_k`. `enN` is the energy above the lowest
one, the heat is `|rate| · enN`. For the Gowdy couplings `gRen Z ħ`, `cCl ħ` the rate is `ħZ (n + 1)/(2L)` at every time and the coupling is `e^{−2τ}/(ħZ)²`; `ħZ` plays the part of Planck's constant, so `ħZ · heat` is read as a classical energy.
`vac` is the lowest state at the coupling in question. `gdot a a' = y² ∇a · ∇a'` at one point,
`gradSq = (L/(n+1)) ∑_i h(θ_i)² ∫ y_i² |∇a|²(z_i) |F|²`, `gradMean = (L/(n+1)) ∑_i h(θ_i) h'(θ_i) ∫ y_i² ∇a · ∇a'(z_i) e^{is} |F|²`.

**1. The energy of a kick is an equality.**
* `enN_two_signs`: on ANY state `u` of the form domain, `enN (e^{is} u) + enN (e^{−is} u) = 2 enN u + 2 ∑_k ‖g_k u‖²`. This is `phase_form` with `=` in place of `≤`.
* **`enN_kick_eq`**, `enN_kick_integral`: on the lowest state each sign has energy exactly `∑_k ‖g_k vac‖² = ∫ ∑_k g_k² |vac|²`. The cross term vanishes because the two signs cost the same (`enN_kick_sign`).
* `enN_kick_smul`: the energy of the kick `t • h` is exactly `t²` times that of `h`. `kick_heat_eq`: its heat is `ħZ · (t²/2) · gradSq`. **`kick_heat_classical_eq`**: at `t = 1/(ħZ)`, `ħZ · heat = ½ gradSq`, with no `ħZ` written on the right.

**2. The commutator.** `kick_comm_add`: on any state of the form domain a kick `s₁` changes the commutator form of the insertion `s₂` by exactly `−2 ∫ (∇s₁ · ∇s₂) e^{is₂} |u|²`. **`kick_comm`**: on the lowest state that is all of it. The sign was checked by
computation on one point of an interval before the proof.

**3. The speed.** `hasDerivAt_kick` (any couplings), **`hasDerivAt_kick_gowdy`**: at the time of the kick the mean of the insertion `(v₂, k₂)` in the state kicked by `t • k₁` has derivative `i · ħZ · t · gradMean`. `hasDerivAt_kick_classical`: at `t = 1/(ħZ)` it is
`i · gradMean`. The kick may be made at any time `τ`.
* **`kick_speed_heat`**: for the insertion of the same field and test function, with `|Φ_v(h)| ≤ π/3`, the derivative `D` has `heat ≤ |t| · |D| ≤ 2 · heat`. `kick_speed_classical`: at `t = 1/(ħZ)`, `ħZ · heat ≤ |D| ≤ 2 · ħZ · heat`: the speed is the classical
  energy of the kick, up to a factor `2`.

**4. An insertion on the table moves.** **`kick_moves`**: for an observable that is not constant (`Obs.Nonconstant`), of bounded gradient, a test function not zero at all the points and small enough, any `t ≠ 0` and a time with rate `≠ 0`, the mean of the insertion in the
kicked lowest state is not constant on any interval after the kick. `made_moves`: the same in the state made by the insertion itself at the time `0`. **`exists_moves`**: with an evolution, observables (`smoothObs`) and test function all supplied, for every `ħZ > 0`, `L > 0` and `n`.
What it needs: `exists_gdot_pos`, the gradient of a nonconstant observable is not zero at some point of the table (the table is connected, `isPreconnected_tileC`, and its copies fill the half plane, `exists_smul_mem_closure`), so on an open set of positive
measure (`muN_pos`), and the lowest state has no zeros, almost everywhere (`ground_ne_zero`).

**What this does not say.**
* **It is at each `n` only. Nothing is uniform in `n`**, and `gradSq > 0` comes with no size. The open input this exposes is a lower bound, uniform in `n` and as `Z → 0`, of the mean square gradient `∫ y_i² |∇a|²(z_i) |vac|²` of an observable in the lowest state at the coupling
  `1/(ħZ)²`. The tree does not have it. "No `ħZ` is written" is not "independent of `ħZ`": the lowest state depends on it through the coupling.
* The kick `t = 1/(ħZ)` is outside what `RenSplit` permits (slopes at most `C/√(ħZ)`; a remark on paper, for an observable of nonzero slope where `ħZ → 0`, not a theorem here), so it is not a made state of the split statement. The kick `t = 1` of `made_moves` is a word of the kind the statements use, but there the derivative is `ħZ` times a mean that is bounded for a bounded slope, so it
  tends to `0` where `ħZ → 0`. That covers the even fields of `RenSplit`. For its odd fields, of slope up to `C/√(ħZ)`, the same estimate gives only a bounded derivative.
* The speed is the gradient of the kick against the gradient of the field. It is not a Poisson bracket of two functions of the positions, which is `0`.
* It is about the moment of the kick, and a motion at one `n` is no motion of a limit field. Statements about limit fields in this folder are necessary conditions on data not known to exist. No input of Root II is discharged, and nothing here proves or refutes `RootIISplit`.

**How thin each is.** With `phase_comp` known, `enN_two_signs` is the parallelogram law, and `kick_comm` an expansion of `comm_exact`; both would hold for any `−Δ + V` with real `V`. `hasDerivAt_kick` is `hasDerivAt_latU` with that value put in. `kick_speed_heat` compares two integrals that differ by
`cos s` between `½` and `1`. `exists_moves` has no hypothesis left except positivity; its content is that the mean square gradient is not `0`. None is true by construction: the energy is defined by the form and the lowest eigenvalue, the speed by the evolution. For a constant observable, or `h = 0`,
all the values are `0` and `kick_moves` is false, so its hypotheses are used. The condition `|Φ_v(h)| ≤ π/3` is sufficient, not shown necessary.

**Used by name**: `phase_comp`, `gphi_dot_le` (`DirQuiet.lean`), `gradM`, `gradM_ae`, `gradM_symm`, `gradM_phase`, `gradM_neg`, `sum_gradM_ae`, `comm_exact`, `vac_comm_zero`, `hasDerivAt_latU`, `smear_eq_phi` (`SpeedExact.lean`), `enN_kick_sign`, `act_single_zero` (`KickSign.lean`),
`exp_form`, `coup_phase`, `phi`, `gphi`, `continuous_gphi`, `wgt`, `Slope` (`TimesPhase.lean`), `enN`, `enN_eq`, `enN_vac` (`TimesEnergy.lean`), `gRen_data` (`FlowUnique.lean`), `gRen_rate`, `exists_gowdyFlow` (`Root/LatticeFlow.lean`), `latU`, `act` (`Words.lean`), `vac0` (`Existence.lean`),
`smoothObs_slope`, `smoothObs_separating` (`TimesSmooth.lean`), `flatTest`, `tilePt`, `tilePt_mem` (`BilliardClassical.lean`), `phaseOp_ae`, `phaseOp_adjoint`, `phaseOp_comm`, `phaseOp_zero`, `norm_phase`, `norm_vac`, `abs_smear_le` (`ManyPoints/Lattice.lean`), `isGround_vac` (`Vacuum.lean`),
`ground_ne_zero` (`GroundState.lean`), `muN_pos` (`StateSymmetry.lean`), `Obs.Nonconstant` (`Continuum.lean`), `tileC`, `isOpen_tileC`, `isPreconnected_tileC` (`MinPrinciple.lean`), `norm_QN`, `embN_injective` (`Geometry.lean`), `re_inner_pert` (`Perturbation.lean`), `exists_smul_mem_closure`
(`WallCrossing.lean`). New: the statements above and the small lemmas on `gdot` and on weighted means.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal ComplexConjugate

variable {N : ℕ}

/-! ## 1. The product of two gradients -/

/-- The product of the hyperbolic gradients of two functions at one point: `y² ∇a · ∇a'`. -/
def gdot (a a' : ℂ → ℝ) (z : ℍ) : ℝ :=
  z.im * fderiv ℝ a z 1 * (z.im * fderiv ℝ a' z 1) + z.im * fderiv ℝ a z Complex.I * (z.im * fderiv ℝ a' z Complex.I)

theorem gdot_self_nonneg (a : ℂ → ℝ) (z : ℍ) : 0 ≤ gdot a a z := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The product of the gradients of two phases is a sum over the points. -/
theorem sum_gphi_mul (a a' : ℂ → ℝ) (c c' : Fin N → ℝ) (z : Fin N → ℍ) :
    ∑ k, gphi a c k z * gphi a' c' k z = ∑ i, c i * c' i * gdot a a' (z i) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [gphi, Fintype.sum_bool, zero_mul, zero_add, gdot]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wgt_smul {L : ℝ} (n : ℕ) (t : ℝ) (h : Test L) : wgt L n (t • h) = fun i => t * wgt L n h i := by
  funext i
  show L / (n + 1) * (t * h.1 (i * (L / (n + 1)))) = t * (L / (n + 1) * h.1 (i * (L / (n + 1))))
  ring

section product

variable {a a' : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C C' : ℝ} (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)
  (ha' : ContDiffOn ℝ 1 a' upper) (hC' : ∀ z : ℍ, |z.im * fderiv ℝ a' z 1| ≤ C' ∧ |z.im * fderiv ℝ a' z Complex.I| ≤ C')

include ha ha' in
theorem continuous_gdot (i : Fin N) : Continuous fun z : Fin N → ℍ => gdot a a' (z i) := by
  have h := continuous_finsetSum (Finset.univ : Finset (Comp N)) fun k _ => (continuous_gphi (Pi.single i 1) ha k).mul (continuous_gphi (Pi.single i 1) ha' k)
  refine h.congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [sum_gphi_mul, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) fun hi => absurd (Finset.mem_univ i) hi]
  simp

include hC hC' in
theorem abs_gdot_le (z : ℍ) : |gdot a a' z| ≤ 2 * C * C' := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC z).1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (z.im * fderiv ℝ a z 1), abs_mul (z.im * fderiv ℝ a z Complex.I)]
  have h1 := mul_le_mul (hC z).1 (hC' z).1 (abs_nonneg _) h0
  have h2 := mul_le_mul (hC z).2 (hC' z).2 (abs_nonneg _) h0
  linarith

/-- **The two gradients, one after the other, in a state with a phase between**: an integral against `|F|²`. -/
theorem inner_gradM_gradM (c c' : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (F : HN N) :
    ∑ k, ⟪F, phaseOp s (gradM ha' hC' c' k (gradM ha hC c k F))⟫_ℂ =
      ∫ z, ((∑ k, gphi a c k z * gphi a' c' k z : ℝ) : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ) ∂muN N := by
  rw [← inner_sum, ← map_sum, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [phaseOp_ae s (∑ k, gradM ha' hC' c' k (gradM ha hC c k F)), sum_gradM_ae ha' hC' c' (fun k => gradM ha hC c k F) Finset.univ,
    ae_all_iff.2 fun k => gradM_ae ha hC c k F] with z h1 h2 h3
  rw [h1, h2, RCLike.inner_apply]
  simp only [h3]
  have e : F z * conj (F z) = ((‖F z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : ∑ k, (gphi a' c' k z : ℂ) * ((gphi a c k z : ℂ) * F z) = ((∑ k, gphi a c k z * gphi a' c' k z : ℝ) : ℂ) * F z := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e2, ← e]
  ring

/-- **The mean square gradient of a phase in a state.** -/
theorem sum_norm_gradM (c : Fin N → ℝ) (F : HN N) : ∑ k, ‖gradM ha hC c k F‖ ^ 2 = ∫ z, (∑ k, gphi a c k z ^ 2) * ‖F z‖ ^ 2 ∂muN N := by
  have h := inner_gradM_gradM ha hC ha hC c c 0 F
  have h1 : ∀ k, ⟪F, phaseOp 0 (gradM ha hC c k (gradM ha hC c k F))⟫_ℂ = ((‖gradM ha hC c k F‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [phaseOp_zero, ← gradM_symm, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp only [h1] at h
  have h2 : ∀ z : Fin N → ℍ, ((∑ k, gphi a c k z * gphi a c k z : ℝ) : ℂ) * Complex.exp (((0 : C(Fin N → ℍ, ℝ)) z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ) =
      (((∑ k, gphi a c k z ^ 2) * ‖F z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    simp only [ContinuousMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, pow_two, Complex.ofReal_mul]
  simp only [h2] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

end product

/-- A bounded continuous weight against `|F|²` is integrable. -/
theorem integrable_weight {W : (Fin N → ℍ) → ℂ} (hW : Continuous W) {M : ℝ} (hM : ∀ z, ‖W z‖ ≤ M) (F : HN N) :
    Integrable (fun z => W z * ((‖F z‖ ^ 2 : ℝ) : ℂ)) (muN N) :=
  ((Lp.memLp F).norm.integrable_sq.ofReal).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hM)

/-- **A phase of size at most `π/3` leaves at least half of a mean with a weight `≥ 0`.** -/
theorem weight_phase {W : (Fin N → ℍ) → ℝ} (hW : Continuous W) (h0 : ∀ z, 0 ≤ W z) {M : ℝ} (hM : ∀ z, W z ≤ M) (s : C(Fin N → ℍ, ℝ)) (F : HN N) :
    ‖∫ z, (W z : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ) ∂muN N‖ ≤ ∫ z, W z * ‖F z‖ ^ 2 ∂muN N ∧
      ((∀ z, |s z| ≤ Real.pi / 3) → (∫ z, W z * ‖F z‖ ^ 2 ∂muN N) / 2 ≤
        (∫ z, (W z : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ) ∂muN N).re) := by
  have hc : Continuous fun z => (W z : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) := by fun_prop
  have hb : ∀ z, ‖(W z : ℂ) * Complex.exp ((s z : ℂ) * Complex.I)‖ ≤ M := fun z => by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 z)]; exact hM z
  have i1 := integrable_weight hc hb F
  have i2 : Integrable (fun z => W z * ‖F z‖ ^ 2) (muN N) := by
    refine ((Lp.memLp F).norm.integrable_sq).bdd_mul (c := M) hW.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (h0 z)]; exact hM z
  refine ⟨norm_integral_le_of_norm_le i2 (ae_of_all _ fun z => ?_), fun hs => ?_⟩
  · rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (h0 z), Real.norm_of_nonneg (sq_nonneg _)]
  · have e : (∫ z, (W z : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ) ∂muN N).re =
        ∫ z, ((W z : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ)).re ∂muN N := (integral_re i1).symm
    rw [e, ← integral_div]
    refine integral_mono (i2.div_const 2) i1.re fun z => ?_
    show W z * ‖F z‖ ^ 2 / 2 ≤ ((W z : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ)).re
    rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have h1 : 1 / 2 ≤ Real.cos (s z) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (s z)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (hs z)
    have h2 : 0 ≤ W z * ‖F z‖ ^ 2 := mul_nonneg (h0 z) (sq_nonneg _)
    nlinarith

/-- A continuous weight `≥ 0` that is positive somewhere on the table has a positive mean in a state without zeros. -/
theorem weight_pos {W : (Fin N → ℍ) → ℝ} (hW : Continuous W) (h0 : ∀ z, 0 ≤ W z) {M : ℝ} (hM : ∀ z, W z ≤ M) {F : HN N} (hF : ∀ᵐ z ∂muN N, F z ≠ 0)
    {z₀ : Fin N → ℍ} (ht : ∀ k, z₀ k ∈ tile) (hz : 0 < W z₀) : 0 < ∫ z, W z * ‖F z‖ ^ 2 ∂muN N := by
  have i2 : Integrable (fun z => W z * ‖F z‖ ^ 2) (muN N) := by
    refine ((Lp.memLp F).norm.integrable_sq).bdd_mul (c := M) hW.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (h0 z)]; exact hM z
  have hn : ∀ z, 0 ≤ W z * ‖F z‖ ^ 2 := fun z => mul_nonneg (h0 z) (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg hn) fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg hn i2).1 h.symm
  have h2 : ∀ᵐ z ∂muN N, z ∉ {z | 0 < W z} := by
    filter_upwards [h1, hF] with z a b hz
    have c : 0 < W z * ‖F z‖ ^ 2 := mul_pos hz (pow_pos (norm_pos_iff.2 b) 2)
    exact c.ne' a
  exact (muN_pos (isOpen_lt continuous_const hW) hz ht).ne' (by simpa [ae_iff] using h2)

/-- **The gradient of an observable that is not constant is not zero everywhere on the table**: the table is connected and its copies fill the half plane. -/
theorem exists_gdot_pos {A : Obs} (hA : A.Nonconstant) {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) (hta : ∀ z ∈ tile, a z = A.1 z) : ∃ z ∈ tile, 0 < gdot a a z := by
  by_contra hcon
  push Not at hcon
  have hsub : tileC ⊆ upper := fun w hw => hw.2.2.2
  have hf : tileC.EqOn (fderiv ℝ a) 0 := fun w hw => by
    set z : ℍ := ⟨w, hw.2.2.2⟩ with hz
    have hzt : z ∈ tile := ⟨hw.1, hw.2.1, hw.2.2.1⟩
    have h1 := hcon z hzt
    have hy := z.im_pos.ne'
    rw [gdot] at h1
    have k1 : z.im * fderiv ℝ a z 1 = 0 := by nlinarith [mul_self_nonneg (z.im * fderiv ℝ a z 1), mul_self_nonneg (z.im * fderiv ℝ a z Complex.I)]
    have k2 : z.im * fderiv ℝ a z Complex.I = 0 := by nlinarith [mul_self_nonneg (z.im * fderiv ℝ a z 1), mul_self_nonneg (z.im * fderiv ℝ a z Complex.I)]
    have m1 : fderiv ℝ a w 1 = 0 := (mul_eq_zero.1 k1).resolve_left hy
    have m2 : fderiv ℝ a w Complex.I = 0 := (mul_eq_zero.1 k2).resolve_left hy
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.re_add_im]
    rw [hv, map_add, map_smul, map_smul, m1, m2]
    simp
  obtain ⟨b, hb⟩ := isOpen_tileC.exists_is_const_of_fderiv_eq_zero isPreconnected_tileC ((ha.differentiableOn one_ne_zero).mono hsub) hf
  have h1 : ∀ z ∈ tile, A.1 z = b := fun z hz => by rw [← hta z hz]; exact hb _ ⟨hz.1, hz.2.1, hz.2.2, z.im_pos⟩
  have h2 : closure tile ⊆ {z | A.1 z = b} := closure_minimal h1 (isClosed_eq A.1.continuous continuous_const)
  have h3 : ∀ z, A.1 z = b := fun z => by
    obtain ⟨g, hg⟩ := WallCrossing.exists_smul_mem_closure z
    rw [← A.2 g z]; exact h2 hg
  obtain ⟨z, w, hzw⟩ := hA
  exact hzw ((h3 z).trans (h3 w).symm)

/-! ## 2. The exact energy of a kick -/

section energy

variable {κ : Type*} (T : WaveSystem κ) {n : ℕ} {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C : ℝ}
  (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)

/-- **The two signs of a phase together raise the energy of any state of the form domain by exactly twice the mean square gradient of the phase**, at every coupling: `phase_form` is this with `≤`. -/
theorem enN_two_signs (c : Fin (n + 1) → ℝ) (s : C(Fin (n + 1) → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN (n + 1), s z = phi a c (cz z)) (ε : ℝ) {u p p' : QN (n + 1)}
    (hp : embN (n + 1) p = phaseU s (embN (n + 1) u)) (hp' : embN (n + 1) p' = (phaseU s).symm (embN (n + 1) u)) :
    enN T n ε p + enN T n ε p' = 2 * enN T n ε u + 2 * ∑ k, ‖gradM ha hC c k (embN (n + 1) u)‖ ^ 2 := by
  have hs' : ∀ᵐ z ∂muN (n + 1), (-s) z = phi a (fun i => -c i) (cz z) := by
    filter_upwards [hs] with z hz
    rw [ContinuousMap.neg_apply, hz]
    simp only [phi, neg_mul, Finset.sum_neg_distrib]
  have e1 : ∀ k, ‖(p : GS (n + 1)) k‖ = ‖(u : GS (n + 1)) k + Complex.I • gradM ha hC c k (embN (n + 1) u)‖ := fun k => by
    rw [phase_comp T ha hC c s hs hp k]; exact (phaseU s).norm_map _
  have e2 : ∀ k, ‖(p' : GS (n + 1)) k‖ = ‖(u : GS (n + 1)) k - Complex.I • gradM ha hC c k (embN (n + 1) u)‖ := fun k => by
    rw [phase_comp T ha hC (fun i => -c i) (-s) hs' hp' k, gradM_neg, smul_neg, ← sub_eq_add_neg]; exact (phaseU (-s)).norm_map _
  have e3 : ‖p‖ ^ 2 + ‖p'‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ∑ k, ‖gradM ha hC c k (embN (n + 1) u)‖ ^ 2 := by
    rw [norm_QN, norm_QN, norm_QN, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have k1 := parallelogram_law_with_norm ℂ ((u : GS (n + 1)) k) (Complex.I • gradM ha hC c k (embN (n + 1) u))
    have k2 : ‖Complex.I • gradM ha hC c k (embN (n + 1) u)‖ = ‖gradM ha hC c k (embN (n + 1) u)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [k2] at k1
    rw [e1, e2]
    linarith
  have n1 : ‖embN (n + 1) p‖ = ‖embN (n + 1) u‖ := by rw [hp, LinearIsometryEquiv.norm_map]
  have n2 : ‖embN (n + 1) p'‖ = ‖embN (n + 1) u‖ := by rw [hp', LinearIsometryEquiv.norm_map]
  rw [enN_eq, enN_eq, enN_eq, n1, n2, re_inner_pert, re_inner_pert, re_inner_pert, coup_phase s hp, coup_phase (-s) hp']
  linarith

/-- **The energy of a kick, exactly**: for each sign, the lowest state multiplied by `e^{±is}` lies above the lowest energy by the mean square gradient of the phase in the lowest state. Every phase of class `C¹` with bounded gradient,
every coupling. -/
theorem enN_kick_eq (c : Fin (n + 1) → ℝ) (s : C(Fin (n + 1) → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN (n + 1), s z = phi a c (cz z)) {ε : ℝ} (hε : 0 ≤ ε) {q₀ p p' : QN (n + 1)}
    (hq : embN (n + 1) q₀ = vac T (n + 1) hε) (hp : embN (n + 1) p = phaseU s (embN (n + 1) q₀)) (hp' : embN (n + 1) p' = (phaseU s).symm (embN (n + 1) q₀)) :
    enN T n ε p = ∑ k, ‖gradM ha hC c k (vac T (n + 1) hε)‖ ^ 2 ∧ enN T n ε p' = ∑ k, ‖gradM ha hC c k (vac T (n + 1) hε)‖ ^ 2 := by
  have h1 := enN_two_signs T ha hC c s hs ε hp hp'
  have h2 := enN_kick_sign T n hε s hq hp hp'
  obtain ⟨q, h3, h4⟩ := enN_vac T n hε
  obtain rfl : q = q₀ := embN_injective (h3.trans hq.symm)
  rw [h4, hq] at h1
  constructor <;> linarith

include ha hC in
/-- The same as an integral: `∫ ∑_k g_k² |vac|²`. -/
theorem enN_kick_integral (c : Fin (n + 1) → ℝ) (s : C(Fin (n + 1) → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN (n + 1), s z = phi a c (cz z)) {ε : ℝ} (hε : 0 ≤ ε) {p : QN (n + 1)}
    (hp : embN (n + 1) p = phaseU s (vac T (n + 1) hε)) :
    enN T n ε p = ∫ z, (∑ k, gphi a c k z ^ 2) * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) := by
  obtain ⟨q, h3, -⟩ := enN_vac T n hε
  obtain ⟨m, m', -, hm', -⟩ := exp_form T ha hC c s hs
  rw [(enN_kick_eq T ha hC c s hs hε h3 (by rw [h3]; exact hp) (hm' q)).1, sum_norm_gradM]

end energy

/-! ## 3. The commutator on a kicked state -/

section comm

variable {κ : Type*} (T : WaveSystem κ) {a₁ a₂ : ℂ → ℝ} (h₁ : ContDiffOn ℝ 1 a₁ upper) {C₁ C₂ : ℝ}
  (hC₁ : ∀ z : ℍ, |z.im * fderiv ℝ a₁ z 1| ≤ C₁ ∧ |z.im * fderiv ℝ a₁ z Complex.I| ≤ C₁) (h₂ : ContDiffOn ℝ 1 a₂ upper)
  (hC₂ : ∀ z : ℍ, |z.im * fderiv ℝ a₂ z 1| ≤ C₂ ∧ |z.im * fderiv ℝ a₂ z Complex.I| ≤ C₂)

include T h₁ hC₁ h₂ hC₂ in
/-- **What a kick adds to the commutator form of an insertion, on any state of the form domain**: with `p = e^{is₁} u` the form of `p` is that of `u` minus `2 ∫ (∇s₁ · ∇s₂) e^{is₂} |u|²`. -/
theorem kick_comm_add (c₁ c₂ : Fin N → ℝ) (s₁ s₂ : C(Fin N → ℍ, ℝ)) (hs₁ : ∀ᵐ z ∂muN N, s₁ z = phi a₁ c₁ (cz z)) (hs₂ : ∀ᵐ z ∂muN N, s₂ z = phi a₂ c₂ (cz z))
    (ε : ℝ) {u u' w p p' q' : QN N} (hu' : embN N u' = (phaseU s₂).symm (embN N u)) (hw : embN N w = phaseU s₂ (embN N u))
    (hp : embN N p = phaseU s₁ (embN N u)) (hp' : embN N p' = (phaseU s₂).symm (embN N p)) (hq' : embN N q' = phaseU s₂ (embN N p)) :
    ⟪p', formM N ε p⟫_ℂ - ⟪p, formM N ε q'⟫_ℂ = ⟪u', formM N ε u⟫_ℂ - ⟪u, formM N ε w⟫_ℂ -
      2 * ∫ z, ((∑ k, gphi a₁ c₁ k z * gphi a₂ c₂ k z : ℝ) : ℂ) * Complex.exp ((s₂ z : ℂ) * Complex.I) * ((‖embN N u z‖ ^ 2 : ℝ) : ℂ) ∂muN N := by
  rw [comm_exact h₂ hC₂ T c₂ s₂ hs₂ ε hp' hq', comm_exact h₂ hC₂ T c₂ s₂ hs₂ ε hu' hw, ← inner_gradM_gradM h₁ hC₁ h₂ hC₂, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  set U := embN N u with hU
  set D := gradM h₂ hC₂ c₂ k (gradM h₁ hC₁ c₁ k U) with hD
  have hp1 : embN N p = phaseOp s₁ U := hp
  have hp2 : embN N p' = phaseOp (-s₂) (embN N p) := hp'
  have hq2 : embN N q' = phaseOp s₂ (embN N p) := hq'
  have hu2 : embN N u' = phaseOp (-s₂) U := hu'
  have hw2 : embN N w = phaseOp s₂ U := hw
  have iso : ∀ F G : HN N, ⟪phaseOp s₁ F, phaseOp s₁ G⟫_ℂ = ⟪F, G⟫_ℂ := fun F G => (phaseU s₁).inner_map_map F G
  have e1 : gradM h₂ hC₂ c₂ k ((p : GS N) k) = phaseOp s₁ (gradM h₂ hC₂ c₂ k ((u : GS N) k) + Complex.I • D) := by
    rw [phase_comp T h₁ hC₁ c₁ s₁ hs₁ hp1 k, gradM_phase, map_add, map_smul]
  have e2 : ⟪D, U⟫_ℂ = ⟪U, D⟫_ℂ := by
    rw [hD, gradM_symm, gradM_symm]
    refine congrArg (fun F => ⟪U, F⟫_ℂ) (Lp.ext ?_)
    filter_upwards [gradM_ae h₁ hC₁ c₁ k (gradM h₂ hC₂ c₂ k U), gradM_ae h₂ hC₂ c₂ k (gradM h₁ hC₁ c₁ k U), gradM_ae h₁ hC₁ c₁ k U, gradM_ae h₂ hC₂ c₂ k U] with z b1 b2 b3 b4
    rw [b1, b2, b3, b4]; ring
  have e3 : ⟪D, phaseOp s₂ U⟫_ℂ = ⟪U, phaseOp s₂ D⟫_ℂ := by
    rw [hD, gradM_symm, gradM_symm, gradM_phase, gradM_phase]
    refine congrArg (fun F => ⟪U, phaseOp s₂ F⟫_ℂ) (Lp.ext ?_)
    filter_upwards [gradM_ae h₁ hC₁ c₁ k (gradM h₂ hC₂ c₂ k U), gradM_ae h₂ hC₂ c₂ k (gradM h₁ hC₁ c₁ k U), gradM_ae h₁ hC₁ c₁ k U, gradM_ae h₂ hC₂ c₂ k U] with z b1 b2 b3 b4
    rw [b1, b2, b3, b4]; ring
  rw [e1, hp2, hq2, hp1, hu2, hw2, phaseOp_comm (-s₂) s₁, phaseOp_comm s₂ s₁, iso, iso, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    e3, phaseOp_adjoint (-s₂) U D, neg_neg]
  linear_combination (2 * ⟪U, phaseOp s₂ D⟫_ℂ) * Complex.I_sq

include T h₁ hC₁ h₂ hC₂ in
/-- **The commutator form of an insertion on the kicked lowest state**: exactly `−2 ∫ (∇s₁ · ∇s₂) e^{is₂} |vac|²`. The lowest state's own part is `0` (`vac_comm_zero`). -/
theorem kick_comm [NeZero N] (c₁ c₂ : Fin N → ℝ) (s₁ s₂ : C(Fin N → ℍ, ℝ)) (hs₁ : ∀ᵐ z ∂muN N, s₁ z = phi a₁ c₁ (cz z)) (hs₂ : ∀ᵐ z ∂muN N, s₂ z = phi a₂ c₂ (cz z))
    {ε : ℝ} (hε : 0 ≤ ε) {p p' q' : QN N} (hp : embN N p = phaseU s₁ (vac T N hε)) (hp' : embN N p' = (phaseU s₂).symm (embN N p)) (hq' : embN N q' = phaseU s₂ (embN N p)) :
    ⟪p', formM N ε p⟫_ℂ - ⟪p, formM N ε q'⟫_ℂ =
      -2 * ∫ z, ((∑ k, gphi a₁ c₁ k z * gphi a₂ c₂ k z : ℝ) : ℂ) * Complex.exp ((s₂ z : ℂ) * Complex.I) * ((‖vac T N hε z‖ ^ 2 : ℝ) : ℂ) ∂muN N := by
  obtain ⟨u, hu, -⟩ := isGround_vac T N hε
  obtain ⟨m, m', hm, hm', -⟩ := exp_form T h₂ hC₂ c₂ s₂ hs₂
  rw [kick_comm_add T h₁ hC₁ h₂ hC₂ c₁ c₂ s₁ s₂ hs₁ hs₂ ε (u := u) (hm' u) (hm u) (by rw [hu]; exact hp) hp' hq', vac_comm_zero T hε s₂ hu (hm' u) (hm u), hu]
  ring

end comm

/-! ## 4. The means along the circle -/

variable {L : ℝ} {n : ℕ}

/-- **The mean of the product of two gradients along the circle in a state `F`, with the phase `s` between**: `(L/(n+1)) ∑_i h(θ_i) h'(θ_i) ∫ y_i² ∇a · ∇a'(z_i) e^{is} |F|²`. No `ħZ` is written in it; `F` may depend on it. -/
def gradMean (L : ℝ) (n : ℕ) (h h' : Test L) (a a' : ℂ → ℝ) (s : C(Fin (n + 1) → ℍ, ℝ)) (F : HN (n + 1)) : ℂ :=
  ((L / (n + 1) : ℝ) : ℂ) * ∑ i : Fin (n + 1), ((h.1 (i * (L / (n + 1))) * h'.1 (i * (L / (n + 1))) : ℝ) : ℂ) *
    ∫ z, ((gdot a a' (z i) : ℝ) : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ) ∂muN (n + 1)

/-- **The mean square gradient along the circle in a state `F`**: `(L/(n+1)) ∑_i h(θ_i)² ∫ y_i² |∇a|²(z_i) |F|²`. -/
def gradSq (L : ℝ) (n : ℕ) (h : Test L) (a : ℂ → ℝ) (F : HN (n + 1)) : ℝ :=
  L / (n + 1) * ∑ i : Fin (n + 1), h.1 (i * (L / (n + 1))) ^ 2 * ∫ z, gdot a a (z i) * ‖F z‖ ^ 2 ∂muN (n + 1)

section mean

variable {a a' : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C C' : ℝ} (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)
  (ha' : ContDiffOn ℝ 1 a' upper) (hC' : ∀ z : ℍ, |z.im * fderiv ℝ a' z 1| ≤ C' ∧ |z.im * fderiv ℝ a' z Complex.I| ≤ C')

include ha hC ha' hC' in
theorem gradMean_eq (t : ℝ) (h h' : Test L) (s : C(Fin (n + 1) → ℍ, ℝ)) (F : HN (n + 1)) :
    ∫ z, ((∑ k, gphi a (wgt L n (t • h)) k z * gphi a' (wgt L n h') k z : ℝ) : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ) ∂muN (n + 1) =
      ((t * (L / (n + 1)) : ℝ) : ℂ) * gradMean L n h h' a a' s F := by
  have hi : ∀ i : Fin (n + 1), Integrable (fun z => ((gdot a a' (z i) : ℝ) : ℂ) * Complex.exp ((s z : ℂ) * Complex.I) * ((‖F z‖ ^ 2 : ℝ) : ℂ)) (muN (n + 1)) := fun i => by
    have := continuous_gdot ha ha' i
    refine integrable_weight (M := 2 * C * C') (by fun_prop) (fun z => ?_) F
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real]; exact abs_gdot_le hC hC' _
  rw [gradMean, Finset.mul_sum, Finset.mul_sum]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => ((hi i).const_mul _).const_mul _ |>.const_mul _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [sum_gphi_mul, wgt_smul, wgt]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

include ha hC in
theorem gradSq_eq (t : ℝ) (h : Test L) (F : HN (n + 1)) :
    ∫ z, (∑ k, gphi a (wgt L n (t • h)) k z ^ 2) * ‖F z‖ ^ 2 ∂muN (n + 1) = t ^ 2 * (L / (n + 1)) * gradSq L n h a F := by
  have hi : ∀ i : Fin (n + 1), Integrable (fun z => gdot a a (z i) * ‖F z‖ ^ 2) (muN (n + 1)) := fun i =>
    ((Lp.memLp F).norm.integrable_sq).bdd_mul (c := 2 * C * C) (continuous_gdot ha ha i).aestronglyMeasurable (ae_of_all _ fun z => abs_gdot_le hC hC _)
  rw [gradSq, Finset.mul_sum, Finset.mul_sum]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => ((hi i).const_mul _).const_mul _ |>.const_mul _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [pow_two (gphi _ _ _ _), sum_gphi_mul, wgt_smul, wgt]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

include ha hC in
/-- **With the same observable and test function twice**: the mean with a phase between has modulus at most `gradSq`, and for a phase of size at most `π/3` its real part is at least half of `gradSq`. -/
theorem gradMean_bounds (hL : 0 < L) (h : Test L) (s : C(Fin (n + 1) → ℍ, ℝ)) (F : HN (n + 1)) :
    ‖gradMean L n h h a a s F‖ ≤ gradSq L n h a F ∧ ((∀ z, |s z| ≤ Real.pi / 3) → gradSq L n h a F / 2 ≤ (gradMean L n h h a a s F).re) := by
  have h0 : 0 < L / ((n : ℝ) + 1) := by positivity
  have hc : Continuous fun z => ∑ k, gphi a (wgt L n h) k z * gphi a (wgt L n h) k z :=
    continuous_finsetSum _ fun k _ => (continuous_gphi _ ha k).mul (continuous_gphi _ ha k)
  obtain ⟨k1, k2⟩ := weight_phase hc (fun z => Finset.sum_nonneg fun k _ => mul_self_nonneg _) (fun z => (le_abs_self _).trans (gphi_dot_le hC hC _ _ z)) s F
  have e1 := gradMean_eq ha hC ha hC 1 h h s F
  have e2 := gradSq_eq ha hC 1 h F
  simp only [one_smul, one_mul, one_pow, pow_two (gphi _ _ _ _)] at e1 e2
  rw [e1, e2] at k1 k2
  rw [Complex.re_ofReal_mul] at k2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le] at k1
  exact ⟨le_of_mul_le_mul_left k1 h0, fun hs => le_of_mul_le_mul_left (by linarith [k2 hs]) h0⟩

include ha hC in
/-- **The mean square gradient is positive** for an observable that is not constant, a test function that is not zero at all the points, and a state without zeros. Nothing here is uniform in `n` or in the state. -/
theorem gradSq_pos (hL : 0 < L) {A : Obs} (hA : A.Nonconstant) (hta : ∀ z ∈ tile, a z = A.1 z) {h : Test L} (hi : ∃ i : Fin (n + 1), h.1 (i * (L / (n + 1))) ≠ 0)
    {F : HN (n + 1)} (hF : ∀ᵐ z ∂muN (n + 1), F z ≠ 0) : 0 < gradSq L n h a F := by
  have h0 : 0 < L / ((n : ℝ) + 1) := by positivity
  obtain ⟨z₀, ht, hz⟩ := exists_gdot_pos hA ha hta
  obtain ⟨i, hi⟩ := hi
  have hc : Continuous fun z => ∑ k, gphi a (wgt L n h) k z * gphi a (wgt L n h) k z :=
    continuous_finsetSum _ fun k _ => (continuous_gphi _ ha k).mul (continuous_gphi _ ha k)
  have k1 := weight_pos hc (fun z => Finset.sum_nonneg fun k _ => mul_self_nonneg _) (fun z => (le_abs_self _).trans (gphi_dot_le hC hC _ _ z)) hF
    (z₀ := fun _ => z₀) (fun _ => ht) (by
      simp only [sum_gphi_mul]
      refine Finset.sum_pos' (fun j _ => mul_nonneg (mul_self_nonneg _) (gdot_self_nonneg _ _)) ⟨i, Finset.mem_univ i, mul_pos (mul_self_pos.2 ?_) hz⟩
      exact mul_ne_zero h0.ne' hi)
  have e2 := gradSq_eq ha hC 1 h F
  simp only [one_smul, one_mul, one_pow, pow_two (gphi _ _ _ _)] at e2
  rw [e2] at k1
  exact (mul_pos_iff_of_pos_left h0).1 k1

end mean

/-- The lowest state has no zeros, almost everywhere. -/
theorem vac_ne_zero {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) : ∀ᵐ z ∂muN N, vac T N hε z ≠ 0 :=
  ground_ne_zero T hε (isGround_vac T N hε) fun h => by have := norm_vac T N hε; rw [h, norm_zero] at this; exact zero_ne_one this

/-! ## 5. The energy and the heat of a kick by a smeared field -/

section smeared

variable {κ : Type*} (T : WaveSystem κ) {A : ℕ → ℕ → Obs} {v : ℕ} {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) (hta : ∀ z ∈ tile, a z = (A n v).1 z) {C : ℝ}
  (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)

include ha hta hC in
/-- **The energy of the lowest state kicked by `t • h`**: `t² (L/(n+1)) · gradSq`, at every coupling. -/
theorem enN_kick_smear (h : Test L) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {p : QN (n + 1)} (hp : embN (n + 1) p = phaseU (smear L A n v (t • h)) (vac T (n + 1) hε)) :
    enN T n ε p = t ^ 2 * (L / (n + 1)) * gradSq L n h a (vac T (n + 1) hε) := by
  rw [enN_kick_integral T ha hC (wgt L n (t • h)) (smear L A n v (t • h)) (smear_eq_phi hta (t • h)) hε hp, gradSq_eq ha hC]

/-- **The energy of the kick `t • h` is exactly `t²` times that of `h`**, on the lowest state of any coupling. -/
theorem enN_kick_smul (hS : Slope C (A n v)) (h : Test L) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {p p₁ : QN (n + 1)}
    (hp : embN (n + 1) p = phaseU (smear L A n v (t • h)) (vac T (n + 1) hε)) (hp₁ : embN (n + 1) p₁ = phaseU (smear L A n v h) (vac T (n + 1) hε)) :
    enN T n ε p = t ^ 2 * enN T n ε p₁ := by
  obtain ⟨a, ha, hta, hC⟩ := hS
  have k := enN_kick_smear T ha hta hC h 1 hε (p := p₁) (by rw [one_smul]; exact hp₁)
  rw [enN_kick_smear T ha hta hC h t hε hp, k]
  ring

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ}

include ha hta hC in
/-- **The exact heat of a kick, in the Gowdy units**: the lowest state of the time `τ`, kicked by `t • h` at that time, has heat `ħZ · t²/2 · (L/(n+1)) ∑_i h(θ_i)² ∫ y_i² |∇a|²(z_i) |vac|²`. -/
theorem kick_heat_eq (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (h : Test L) (t τ : ℝ) {p : QN (n + 1)}
    (hp : embN (n + 1) p = phaseU (smear L A n v (t • h)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ))) :
    |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) p =
      ħ * Z ħ n * (t ^ 2 / 2) * gradSq L n h a (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)) := by
  rw [enN_kick_smear T ha hta hC h t (eps_nonneg (gRen Z ħ) n τ) hp, gRen_rate n hn hL, abs_of_nonneg (by positivity)]
  field_simp

include ha hta hC in
/-- **At `t = 1/(ħZ)`: `ħZ · heat = ½ (L/(n+1)) ∑_i h(θ_i)² ∫ y_i² |∇a|²(z_i) |vac|²`.** No `ħZ` is written on the right; the lowest state is that of the coupling `e^{−2τ}/(ħZ)²` and depends on it. No bound from below is claimed. -/
theorem kick_heat_classical_eq (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (h : Test L) (τ : ℝ) {p : QN (n + 1)}
    (hp : embN (n + 1) p = phaseU (smear L A n v ((1 / (ħ * Z ħ n)) • h)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ))) :
    ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) p) = gradSq L n h a (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)) / 2 := by
  rw [kick_heat_eq T ha hta hC hn hL h _ τ hp]
  have := hn.ne'
  generalize ħ * Z ħ n = z at *
  field_simp

end smeared

/-! ## 6. The speed a kick gives an insertion -/

section speed

variable {κ : Type*} (T : WaveSystem κ) {B : ℕ → ℕ → Obs} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {v₁ v₂ : ℕ} {a₁ a₂ : ℂ → ℝ} (h₁ : ContDiffOn ℝ 1 a₁ upper) {C₁ C₂ : ℝ}
  (e₁ : ∀ z ∈ tile, a₁ z = (B n v₁).1 z) (hC₁ : ∀ z : ℍ, |z.im * fderiv ℝ a₁ z 1| ≤ C₁ ∧ |z.im * fderiv ℝ a₁ z Complex.I| ≤ C₁) (h₂ : ContDiffOn ℝ 1 a₂ upper)
  (e₂ : ∀ z ∈ tile, a₂ z = (B n v₂).1 z) (hC₂ : ∀ z : ℍ, |z.im * fderiv ℝ a₂ z 1| ≤ C₂ ∧ |z.im * fderiv ℝ a₂ z Complex.I| ≤ C₂)

include h₁ e₁ hC₁ h₂ e₂ hC₂

/-- **The derivative, at the time of the kick, of the mean of an insertion in the kicked lowest state**, for any couplings: `2i · rate · t · (L/(n+1)) · gradMean`. `x` is the state that at the time `τ` is the lowest state of that time times `e^{i t Φ_{v₁}(k₁)}`. -/
theorem hasDerivAt_kick {g c : ℕ → ℝ → ℝ} {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n))
    (hV : IsLatticeFlow T L g c n V) (k₁ k₂ : Test L) (t τ : ℝ) {x : HN (n + 1)} (hx : V τ 0 x = phaseU (smear L B n v₁ (t • k₁)) (vac T (n + 1) (eps_nonneg g n τ))) :
    HasDerivAt (fun r => ⟪x, latU n (fun _ => B) V (r, v₂, k₂) x⟫_ℂ)
      (Complex.I * ((2 * rate L g c n τ * (t * (L / (n + 1))) : ℝ) : ℂ) * gradMean L n k₁ k₂ a₁ a₂ (smear L B n v₂ k₂) (vac T (n + 1) (eps_nonneg g n τ))) τ := by
  obtain ⟨u, hu, -⟩ := isGround_vac T (n + 1) (eps_nonneg g n τ)
  obtain ⟨m, -, hm, -, -⟩ := exp_form T h₁ hC₁ (wgt L n (t • k₁)) (smear L B n v₁ (t • k₁)) (smear_eq_phi e₁ (t • k₁))
  obtain ⟨l, l', hl, hl', -⟩ := exp_form T h₂ hC₂ (wgt L n k₂) (smear L B n v₂ k₂) (smear_eq_phi e₂ k₂)
  have hp : embN (n + 1) (m u) = phaseU (smear L B n v₁ (t • k₁)) (vac T (n + 1) (eps_nonneg g n τ)) := by rw [hm, hu]; rfl
  have k := hasDerivAt_latU T hd hc hr hV ⟨a₂, h₂, e₂, hC₂⟩ k₂ (hp.trans hx.symm) (hp.trans hx.symm) (hl' (m u)) (hl (m u))
  rw [kick_comm T h₁ hC₁ h₂ hC₂ _ _ _ _ (smear_eq_phi e₁ (t • k₁)) (smear_eq_phi e₂ k₂) (eps_nonneg g n τ) hp (hl' (m u)) (hl (m u)), gradMean_eq h₁ hC₁ h₂ hC₂] at k
  refine k.congr_deriv ?_
  push_cast
  ring

/-- **In the Gowdy units**: the derivative is `i · ħZ · t · (L/(n+1)) ∑_i k₁(θ_i) k₂(θ_i) ∫ y_i² ∇a₁ · ∇a₂(z_i) e^{iΦ₂} |vac|²`, at every time. -/
theorem hasDerivAt_kick_gowdy {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (k₁ k₂ : Test L) (t τ : ℝ)
    {x : HN (n + 1)} (hx : V τ 0 x = phaseU (smear L B n v₁ (t • k₁)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ))) :
    HasDerivAt (fun r => ⟪x, latU n (fun _ => B) V (r, v₂, k₂) x⟫_ℂ)
      (Complex.I * ((ħ * Z ħ n * t : ℝ) : ℂ) * gradMean L n k₁ k₂ a₁ a₂ (smear L B n v₂ k₂) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ))) τ := by
  obtain ⟨d1, d2, d3⟩ := gRen_data (Z := Z) (ħ := ħ) (L := L) n hn hL
  have k := hasDerivAt_kick T h₁ e₁ hC₁ h₂ e₂ hC₂ d1 d2 d3 hV k₁ k₂ t τ hx
  have e : 2 * rate L (gRen Z ħ) (cCl ħ) n τ * (t * (L / (n + 1))) = ħ * Z ħ n * t := by rw [gRen_rate n hn hL]; field_simp
  rwa [e] at k

/-- **At `t = 1/(ħZ)` no `ħZ` is written in the speed**: `i · gradMean`, a mean over the lowest state of the coupling `e^{−2τ}/(ħZ)²`. -/
theorem hasDerivAt_kick_classical {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (k₁ k₂ : Test L) (τ : ℝ)
    {x : HN (n + 1)} (hx : V τ 0 x = phaseU (smear L B n v₁ ((1 / (ħ * Z ħ n)) • k₁)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ))) :
    HasDerivAt (fun r => ⟪x, latU n (fun _ => B) V (r, v₂, k₂) x⟫_ℂ)
      (Complex.I * gradMean L n k₁ k₂ a₁ a₂ (smear L B n v₂ k₂) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ))) τ := by
  have k := hasDerivAt_kick_gowdy T h₁ e₁ hC₁ h₂ e₂ hC₂ hn hL hV k₁ k₂ (1 / (ħ * Z ħ n)) τ hx
  rwa [mul_one_div_cancel hn.ne', Complex.ofReal_one, mul_one] at k

end speed

/-! ## 7. An insertion moves -/

section moves

variable {κ : Type*} (T : WaveSystem κ) {B : ℕ → ℕ → Obs} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {v : ℕ} {C : ℝ}

/-- **The speed of an insertion along its own kick is the heat of the kick, up to a factor `2`**: for the kick `t • h` and the insertion `h` of the same field, `|Φ_v(h)| ≤ π/3`, the derivative `D` of the mean of the insertion at the time of the
kick has `heat ≤ |t| · |D| ≤ 2 · heat`. -/
theorem kick_speed_heat {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (hS : Slope C (B n v)) {h : Test L}
    (hs : ∀ z, |smear L B n v h z| ≤ Real.pi / 3) (t τ : ℝ) {x : HN (n + 1)} (hx : V τ 0 x = phaseU (smear L B n v (t • h)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)))
    {p : QN (n + 1)} (hp : embN (n + 1) p = V τ 0 x) :
    ∃ D : ℂ, HasDerivAt (fun r => ⟪x, latU n (fun _ => B) V (r, v, h) x⟫_ℂ) D τ ∧
      |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) p ≤ |t| * ‖D‖ ∧
        |t| * ‖D‖ ≤ 2 * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) p) := by
  obtain ⟨a, ha, hta, hC⟩ := hS
  refine ⟨_, hasDerivAt_kick_gowdy T ha hta hC ha hta hC hn hL hV h h t τ hx, ?_⟩
  rw [kick_heat_eq T ha hta hC hn hL h t τ (hp.trans hx)]
  obtain ⟨b1, b2⟩ := gradMean_bounds ha hC hL h (smear L B n v h) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ))
  have b3 := (b2 hs).trans (Complex.re_le_norm _)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hn]
  have e : ∀ y : ℝ, |t| * (ħ * Z ħ n * |t| * y) = ħ * Z ħ n * t ^ 2 * y := fun y => by rw [← sq_abs t]; ring
  have h0 : 0 ≤ ħ * Z ħ n * t ^ 2 := by positivity
  rw [e]
  constructor
  · linarith [mul_le_mul_of_nonneg_left b3 h0]
  · linarith [mul_le_mul_of_nonneg_left b1 h0]

/-- **At `t = 1/(ħZ)`: `ħZ · heat ≤ |D| ≤ 2 · ħZ · heat`.** For an insertion read along its own kick, with `|Φ| ≤ π/3`, the speed is the classical energy up to a factor `2`. -/
theorem kick_speed_classical {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (hS : Slope C (B n v)) {h : Test L}
    (hs : ∀ z, |smear L B n v h z| ≤ Real.pi / 3) (τ : ℝ) {x : HN (n + 1)}
    (hx : V τ 0 x = phaseU (smear L B n v ((1 / (ħ * Z ħ n)) • h)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ))) {p : QN (n + 1)} (hp : embN (n + 1) p = V τ 0 x) :
    ∃ D : ℂ, HasDerivAt (fun r => ⟪x, latU n (fun _ => B) V (r, v, h) x⟫_ℂ) D τ ∧
      ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) p) ≤ ‖D‖ ∧
        ‖D‖ ≤ 2 * (ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) p)) := by
  obtain ⟨D, h1, h2, h3⟩ := kick_speed_heat T hn hL hV hS hs _ τ hx hp
  rw [abs_of_pos (one_div_pos.2 hn : 0 < 1 / (ħ * Z ħ n)), one_div_mul_eq_div] at h2 h3
  rw [le_div_iff₀ hn] at h2
  rw [div_le_iff₀ hn] at h3
  exact ⟨D, h1, by linarith, by linarith⟩

/-- **An insertion moves**, for any couplings, at one number of points: for an observable that is not constant, a test function `h` that is not zero at all the points with `|Φ_v(h)| ≤ π/3`, and any kick `t • h`, `t ≠ 0`, at a time at which the
rate is not `0`, the mean of the insertion `h` in the kicked lowest state takes, right after the kick, values different from the one at the kick. Nothing is uniform in `n`. -/
theorem kick_moves {g c : ℕ → ℝ → ℝ} {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n)) (hL : 0 < L)
    (hV : IsLatticeFlow T L g c n V) (hS : Slope C (B n v)) (hB : (B n v).Nonconstant) {h : Test L} (hi : ∃ i : Fin (n + 1), h.1 (i * (L / (n + 1))) ≠ 0)
    (hs : ∀ z, |smear L B n v h z| ≤ Real.pi / 3) {t τ : ℝ} (ht : t ≠ 0) (hρ : rate L g c n τ ≠ 0) {x : HN (n + 1)}
    (hx : V τ 0 x = phaseU (smear L B n v (t • h)) (vac T (n + 1) (eps_nonneg g n τ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ' ∈ Ioo τ (τ + δ), ⟪x, latU n (fun _ => B) V (τ', v, h) x⟫_ℂ ≠ ⟪x, latU n (fun _ => B) V (τ, v, h) x⟫_ℂ := by
  obtain ⟨a, ha, hta, hC⟩ := hS
  have k := hasDerivAt_kick T ha hta hC ha hta hC hd hc hr hV h h t τ hx
  have h1 := gradSq_pos ha hC hL hB hta hi (vac_ne_zero T (n + 1) (eps_nonneg g n τ))
  have h2 := (gradMean_bounds ha hC hL h (smear L B n v h) (vac T (n + 1) (eps_nonneg g n τ))).2 hs
  have h3 : gradMean L n h h a a (smear L B n v h) (vac T (n + 1) (eps_nonneg g n τ)) ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at h2; linarith
  have h4 : 2 * rate L g c n τ * (t * (L / (n + 1))) ≠ 0 := by
    have : L / ((n : ℝ) + 1) ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero two_ne_zero hρ) (mul_ne_zero ht this)
  by_contra hcon
  push Not at hcon
  have k1 : HasDerivWithinAt (fun r => ⟪x, latU n (fun _ => B) V (r, v, h) x⟫_ℂ) 0 (Ioi τ) τ :=
    (hasDerivWithinAt_const τ (Ioi τ) ⟪x, latU n (fun _ => B) V (τ, v, h) x⟫_ℂ).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhdsGT (show τ < τ + δ by linarith)] with r hr using hcon r hr) rfl
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 h4)) h3 ((uniqueDiffWithinAt_Ioi τ).eq_deriv _ k.hasDerivWithinAt k1)

/-- **For the Gowdy couplings, with a state that is made by one insertion**: for every observable of bounded gradient that is not constant there is a test function `h` such that in the state made by the insertion `h` at the time `0` (the kick
`t = 1`) the mean of the same insertion is not the same at the time `0` and at some time in every interval `(0, δ)`. The test function supplied is a constant one (`flatTest`), of a size that depends on `n` and on the observable, so
what moves here is the equally weighted sum over the points; `kick_moves` allows any small `h` that is not zero at some point of the lattice. -/
theorem made_moves {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) (hS : Slope C (B n v))
    (hB : (B n v).Nonconstant) : ∃ h : Test L, ∀ δ : ℝ, 0 < δ → ∃ τ' ∈ Ioo 0 δ,
      ⟪act n (fun _ => B) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, h)], latU n (fun _ => B) V (τ', v, h) (act n (fun _ => B) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, h)])⟫_ℂ ≠
        ⟪act n (fun _ => B) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, h)], latU n (fun _ => B) V (0, v, h) (act n (fun _ => B) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, h)])⟫_ℂ := by
  obtain ⟨d1, d2, d3⟩ := gRen_data (Z := Z) (ħ := ħ) (L := L) n hn hL
  set b := Real.pi / 3 / (L * (‖(B n v).1‖ + 1)) with hb
  have hb0 : 0 < b := by have := Real.pi_pos; positivity
  refine ⟨flatTest L b, fun δ hδ => ?_⟩
  have k := kick_moves T d1 d2 d3 hL hV hS hB (h := flatTest L b) ⟨0, hb0.ne'⟩ (fun z => ?_) (t := 1) (τ := 0) one_ne_zero
    (by rw [gRen_rate n hn hL]; positivity) (x := act n (fun _ => B) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, flatTest L b)])
    (by rw [act_single_zero n (hV.refl 0), one_smul]; rfl) hδ
  · rwa [zero_add] at k
  · refine (abs_smear_le hL.le B n v (flatTest L b) (δ := b) (fun x => (abs_of_pos hb0).le) z).trans ?_
    have h1 : L * b * (‖(B n v).1‖ + 1) = Real.pi / 3 := by rw [hb]; field_simp
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- One of the observables `smoothObs` is not constant. -/
theorem exists_smoothObs_nonconstant : ∃ v, (smoothObs v).Nonconstant := by
  obtain ⟨v, hv⟩ := smoothObs_separating (tilePt 2 (by norm_num)) (tilePt_mem _ _) (tilePt 3 (by norm_num)) (tilePt_mem _ _) fun h => by
    have := congrArg UpperHalfPlane.im h
    exact absurd (show (2 : ℝ) = 3 from this) (by norm_num)
  exact ⟨v, _, _, hv⟩

/-- **With no hypothesis on data, for a given wave system `T`** (`exists_waveSystem` supplies one): for every `ħZ > 0`, every length and every number of points there are an evolution of the lattice, one of the observables `smoothObs` and a test function for which the insertion moves in the state it makes. -/
theorem exists_moves {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) : ∃ (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (v : ℕ) (h : Test L) (x : HN (n + 1)),
    IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V ∧ x = act n (fun _ _ => smoothObs) V (vac0 T (gRen Z ħ) n ()) [((0 : ℝ), v, h)] ∧
      ∀ δ : ℝ, 0 < δ → ∃ τ' ∈ Ioo 0 δ, latU n (fun _ _ => smoothObs) V (τ', v, h) x ≠ latU n (fun _ _ => smoothObs) V (0, v, h) x := by
  obtain ⟨V, hV⟩ := exists_gowdyFlow T n hn hL
  obtain ⟨v, hv⟩ := exists_smoothObs_nonconstant
  obtain ⟨C, hC⟩ := smoothObs_slope v
  obtain ⟨h, hh⟩ := made_moves T (B := fun _ => smoothObs) (v := v) hn hL hV hC hv
  refine ⟨V, v, h, _, hV, rfl, fun δ hδ => ?_⟩
  obtain ⟨τ', h1, h2⟩ := hh δ hδ
  exact ⟨τ', h1, fun e => h2 (by rw [e])⟩

end moves

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.enN_two_signs
#print axioms RH.GravityLaw.RootIILimit.enN_kick_eq
#print axioms RH.GravityLaw.RootIILimit.enN_kick_integral
#print axioms RH.GravityLaw.RootIILimit.enN_kick_smul
#print axioms RH.GravityLaw.RootIILimit.kick_heat_eq
#print axioms RH.GravityLaw.RootIILimit.kick_heat_classical_eq
#print axioms RH.GravityLaw.RootIILimit.kick_comm_add
#print axioms RH.GravityLaw.RootIILimit.kick_comm
#print axioms RH.GravityLaw.RootIILimit.gradMean_bounds
#print axioms RH.GravityLaw.RootIILimit.gradSq_pos
#print axioms RH.GravityLaw.RootIILimit.exists_gdot_pos
#print axioms RH.GravityLaw.RootIILimit.hasDerivAt_kick
#print axioms RH.GravityLaw.RootIILimit.hasDerivAt_kick_gowdy
#print axioms RH.GravityLaw.RootIILimit.hasDerivAt_kick_classical
#print axioms RH.GravityLaw.RootIILimit.kick_speed_heat
#print axioms RH.GravityLaw.RootIILimit.kick_speed_classical
#print axioms RH.GravityLaw.RootIILimit.kick_moves
#print axioms RH.GravityLaw.RootIILimit.made_moves
#print axioms RH.GravityLaw.RootIILimit.exists_moves
