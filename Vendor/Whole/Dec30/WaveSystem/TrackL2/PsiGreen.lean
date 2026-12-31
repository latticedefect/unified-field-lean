import Vendor.Whole.Dec30.WaveSystem.TrackL2.GreenFirst
import Vendor.Whole.Dec30.WaveSystem.TrackL2.TestPlancherel
import Vendor.Whole.Dec30.WaveSystem.TrackE2.Join

/-!
# Track L2 (L6b), module 6: the pseudo-Eisenstein series against the test functions and against itself (Green)

The found table for Track L2 is in `TrackL2/Packet.lean`. Used here by name: Track E2's **`pseisS`**, `latT`, `ht`, `Cop`,
**`pseisS_rho`**, **`C2_pseisS`**, **`lap_pseisS`**, **`pseisH_ae_pseisS`**; `RH.GravityLaw.ManyPoints.lap1`, `C2`;
`RH.Paths.Scattering.hypLap`; Track D1's `exists_support`, `h_high`, `latT_eq_zero` (Track E2); `RH.BilliardBound.rho`,
`rho_apply`, `rho_of_det_one`, `toR_JZ`; Track C2's `Sym`, **`neu_of_sym`**, `coe_T_smul`, `coe_S_smul`, `ofComplex_eq`;
module 5's **`green1_trunc`**, `eX_add_eY`, `uY`; Track L1's **`green_test`**, `tvec`, `coeFn_tvec`, `modeSet`;
`RH.GravityLaw.WaveBasis.integral_tile`; `RH.BilliardBound.inner_eq`.

## Here

* `GP P w = Ψ_P(w)` on `ℂ`; `contDiffOn_GP`; `pseisS_sl`, `pseisS_J`, **`sym_GP`**, **`neu_GP`**: `Ψ_P` is invariant under
  `z ↦ z + 1`, `−1/z`, `−z̄`, so it meets the walls of the table at right angles.
* **`pseisS_eq_zero_high`**: `Ψ_P(z) = 0` for `Im z > e^R` (`k = 0` off `[−R, R]`), at every point.
* `hypLap_eq`, **`pxx_add_pyy_GP`**: `∂ₓ²Ψ_P + ∂ᵧ²Ψ_P = −Ψ_{P.lap}/y²` (from `ΔΨ_P = Ψ_{P.lap}`).
* **`green_test_GP`** (Green against a test function): `∫_table (f_x conj ∂ₓΨ_P + f_y conj ∂ᵧΨ_P) = ⟪Ψ_{P.lap}, f⟫`.
* `dirPsi P = ∫_table |∇Ψ_P|²`; **`dirPsi_eq`** (Green on the whole table): `dirPsi P = ⟪Ψ_P, Ψ_{P.lap}⟫`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped ComplexConjugate Real MatrixGroups Topology
open RH.BilliardBound (px py pxx pyy upper table trunc tile H inner_eq)
open RH.WaveSystem (Profile)
open RH.WaveSystem.TrackD1 (pseisH)
open RH.WaveSystem.TrackE2 (pseisS latT ht Cop)
open RH.GravityLaw.WeylLaw (Ix cut md mx my)

/-- **`Ψ_P` as a function on `ℂ`.** -/
def GP (P : Profile) (w : ℂ) : ℂ := pseisS P (ofComplex w)

theorem contDiffOn_GP (P : Profile) : ContDiffOn ℝ 2 (GP P) upper := RH.WaveSystem.TrackE2.C2_pseisS P

theorem GP_coe (P : Profile) (z : ℍ) : GP P z = pseisS P z := by rw [GP, ofComplex_apply]

/-! ## 1. Symmetry and the Neumann conditions -/

theorem pseisS_sl (P : Profile) (γ : SL(2, ℤ)) (z : ℍ) : pseisS P (γ • z) = pseisS P z := by
  set A : GL (Fin 2) ℤ := Matrix.SpecialLinearGroup.toGL γ with hA
  have h : A.val.det = 1 := by simp [hA]
  have e : RH.BilliardBound.rho A z = γ • z := by
    rw [RH.BilliardBound.rho_of_det_one h]
    congr 1
  rw [← e, RH.WaveSystem.TrackE2.pseisS_rho]

theorem pseisS_J (P : Profile) (z : ℍ) : pseisS P (J • z) = pseisS P z := by
  have e : RH.BilliardBound.rho RH.BilliardBound.JZ z = J • z := by
    rw [RH.BilliardBound.rho_apply, RH.BilliardBound.toR_JZ]
  rw [← e, RH.WaveSystem.TrackE2.pseisS_rho]

/-- **`Ψ_P` is invariant under the reflection group of the table.** -/
theorem sym_GP (P : Profile) : RH.WaveSystem.TrackC2.Sym (GP P) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have hw1 : w + 1 ∈ upper := by simpa [upper] using hw
    have e : ofComplex (w + 1) = ModularGroup.T • ofComplex w := by
      apply UpperHalfPlane.ext
      rw [RH.WaveSystem.TrackC2.coe_T_smul, RH.WaveSystem.TrackC2.ofComplex_eq hw,
        RH.WaveSystem.TrackC2.ofComplex_eq hw1]
    rw [GP, GP, e, pseisS_sl]
  · have hw1 : -w⁻¹ ∈ upper := by
      have := (⟨w, hw⟩ : ℍ).im_inv_neg_coe_pos
      simpa [upper] using this
    have e : ofComplex (-w⁻¹) = ModularGroup.S • ofComplex w := by
      apply UpperHalfPlane.ext
      rw [RH.WaveSystem.TrackC2.coe_S_smul, RH.WaveSystem.TrackC2.ofComplex_eq hw,
        RH.WaveSystem.TrackC2.ofComplex_eq hw1]
    rw [GP, GP, e, pseisS_sl]
  · have hw1 : -conj w ∈ upper := by simpa [upper] using hw
    have e : ofComplex (-conj w) = J • ofComplex w := by
      apply UpperHalfPlane.ext
      rw [coe_J_smul, RH.WaveSystem.TrackC2.ofComplex_eq hw, RH.WaveSystem.TrackC2.ofComplex_eq hw1]
    rw [GP, GP, e, pseisS_J]

/-- **`Ψ_P` satisfies the Neumann conditions of the table.** -/
theorem neu_GP (P : Profile) : RH.WaveSystem.TrackC2.Neu (GP P) :=
  RH.WaveSystem.TrackC2.neu_of_sym ((contDiffOn_GP P).of_le (by norm_num)) (sym_GP P)

/-! ## 2. `Ψ_P` vanishes high in the cusp, at every point -/

theorem ht_le_of_ne (z : ℍ) {v : Cop} (hc : (v : Fin 2 → ℤ) 0 ≠ 0) : ht z v ≤ 1 / z.im := by
  have hy := z.im_pos
  have hc1 : (1 : ℝ) ≤ (((v : Fin 2 → ℤ) 0 : ℤ) : ℝ) ^ 2 := by
    have h : (1 : ℤ) ≤ ((v : Fin 2 → ℤ) 0) ^ 2 := by
      have := Int.one_le_abs hc
      nlinarith [sq_abs ((v : Fin 2 → ℤ) 0)]
    exact_mod_cast h
  have hn : z.im ^ 2 ≤ Complex.normSq ((((v : Fin 2 → ℤ) 0 : ℤ) : ℂ) * (z : ℂ) + (((v : Fin 2 → ℤ) 1 : ℤ) : ℂ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.add_im, Complex.mul_im,
      zero_mul, sub_zero, add_zero]
    have e : (z : ℂ).im = z.im := rfl
    rw [e]
    nlinarith [sq_nonneg ((((v : Fin 2 → ℤ) 0 : ℤ) : ℝ) * (z : ℂ).re + (((v : Fin 2 → ℤ) 1 : ℤ) : ℝ))]
  have hpos : 0 < z.im ^ 2 := by positivity
  rw [RH.WaveSystem.TrackE2.ht, div_le_div_iff₀ (lt_of_lt_of_le hpos hn) hy]
  nlinarith

theorem ht_eq_of_zero (z : ℍ) {v : Cop} (hc : (v : Fin 2 → ℤ) 0 = 0) : ht z v = z.im := by
  have hcop := (EisensteinSeries.mem_gammaSet_one (v : Fin 2 → ℤ)).1 v.2
  rw [hc] at hcop
  have hu : IsUnit ((v : Fin 2 → ℤ) 1) := isCoprime_zero_left.1 hcop
  have hd : ((v : Fin 2 → ℤ) 1) ^ 2 = 1 := by
    rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> norm_num
  have hd' : (((v : Fin 2 → ℤ) 1 : ℤ) : ℝ) * (((v : Fin 2 → ℤ) 1 : ℤ) : ℝ) = 1 := by
    rw [← sq]
    exact_mod_cast hd
  rw [RH.WaveSystem.TrackE2.ht, hc]
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.normSq_intCast]
  rw [hd', div_one]

/-- **`Ψ_P(z) = 0` high in the cusp**, at every point of `ℍ`. -/
theorem pseisS_eq_zero_high (P : Profile) : ∃ Y : ℝ, 1 ≤ Y ∧ ∀ z : ℍ, Y < z.im → pseisS P z = 0 := by
  obtain ⟨R, hR0, hR⟩ := RH.WaveSystem.TrackD1.exists_support P
  refine ⟨Real.exp R, Real.one_le_exp hR0, fun z hz => ?_⟩
  have hy := z.im_pos
  have h0 : ∀ v : Cop, latT P z v = 0 := by
    intro v
    by_cases hc : (v : Fin 2 → ℤ) 0 = 0
    · rw [latT, ht_eq_of_zero z hc]
      exact RH.WaveSystem.TrackD1.h_high P hR hz
    · refine RH.WaveSystem.TrackE2.latT_eq_zero P hR (lt_of_le_of_lt (ht_le_of_ne z hc) ?_)
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ hy (Real.exp_pos R)).2 hz
  rw [RH.WaveSystem.TrackE2.pseisS]
  simp [h0]

theorem fv_GP_high (P : Profile) {Y : ℝ} (hY : ∀ z : ℍ, Y < z.im → pseisS P z = 0) {x y : ℝ} (hy : Y < y)
    (hy0 : 0 < y) : RH.WaveSystem.TrackC2.fv (GP P) (x, y) = 0 := by
  have hm : ((x : ℂ) + y * I) ∈ upper := RH.BilliardBound.mem_upper hy0
  rw [RH.WaveSystem.TrackC2.fv, GP]
  refine hY _ ?_
  rw [← coe_im, RH.WaveSystem.TrackC2.ofComplex_eq hm]
  simpa using hy

theorem px_GP_high (P : Profile) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : ∀ z : ℍ, Y < z.im → pseisS P z = 0) {x y : ℝ}
    (hy : Y < y) : px (GP P) (x, y) = 0 := by
  have hy0 : 0 < y := lt_of_le_of_lt hY0 hy
  have e : (fun x' : ℝ => GP P (x' + y * I)) = fun _ => 0 := funext fun x' => fv_GP_high P hY (x := x') hy hy0
  rw [px, show (x, y).2 = y from rfl, e, deriv_const]

theorem py_GP_high (P : Profile) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : ∀ z : ℍ, Y < z.im → pseisS P z = 0) {x y : ℝ}
    (hy : Y < y) : py (GP P) (x, y) = 0 := by
  have e : (fun y' : ℝ => GP P (x + y' * I)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hy] with y' hy'
    exact fv_GP_high P hY (x := x) hy' (lt_of_le_of_lt hY0 hy')
  rw [py, show (x, y).2 = y from rfl, show (x, y).1 = x from rfl, e.deriv_eq, deriv_const]

/-! ## 3. The Laplacian in coordinates -/

theorem hypLap_eq (F : ℂ → ℂ) (w : ℂ) :
    RH.Paths.Scattering.hypLap F w = -((w.im : ℂ) ^ 2) * (pxx F (w.re, w.im) + pyy F (w.re, w.im)) := rfl

/-- **`∂ₓ²Ψ_P + ∂ᵧ²Ψ_P = −Ψ_{P.lap}/y²`** at every point of the half plane. -/
theorem pxx_add_pyy_GP (P : Profile) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pxx (GP P) p + pyy (GP P) p = -(GP P.lap (p.1 + p.2 * I)) / ((p.2 : ℂ) ^ 2) := by
  have hm : ((p.1 : ℂ) + p.2 * I) ∈ upper := RH.BilliardBound.mem_upper hp
  have h := RH.WaveSystem.TrackE2.lap_pseisS P (ofComplex ((p.1 : ℂ) + p.2 * I))
  rw [RH.GravityLaw.ManyPoints.lap1, hypLap_eq, RH.WaveSystem.TrackC2.ofComplex_eq hm] at h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at h
  have h' : -((p.2 : ℂ) ^ 2) * (pxx (GP P) p + pyy (GP P) p) = pseisS P.lap ⟨(p.1 : ℂ) + p.2 * I, hm⟩ := h
  have hp2 : ((p.2 : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hp.ne')
  have e : GP P.lap (p.1 + p.2 * I) = pseisS P.lap ⟨(p.1 : ℂ) + p.2 * I, hm⟩ := by
    rw [GP, RH.WaveSystem.TrackC2.ofComplex_eq hm]
  have hp1 : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  rw [e, ← h']
  field_simp

/-! ## 4. Green against a test function -/

/-- **Green's identity for `Ψ_P` against a test function**: `∫_table (f_x conj ∂ₓΨ_P + f_y conj ∂ᵧΨ_P) = ⟪Ψ_{P.lap}, f⟫`. -/
theorem green_test_GP {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (v : Ix → ℂ) (P : Profile) :
    ∫ p in table, (cut M (mx M) (RH.WaveSystem.TrackL1.modeSet M J Λ) v p * conj (px (GP P) p) +
      cut M (my M) (RH.WaveSystem.TrackL1.modeSet M J Λ) v p * conj (py (GP P) p)) =
      inner ℂ (pseisH P.lap) (RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) v) := by
  set A := RH.WaveSystem.TrackL1.modeSet M J Λ
  rw [RH.WaveSystem.TrackL1.green_test hM J Λ v (contDiffOn_GP P),
    inner_eq _ _ (RH.WaveSystem.TrackE2.pseisH_ae_pseisS P.lap) (RH.WaveSystem.TrackL1.coeFn_tvec M A v)]
  have h2 : ∫ z in tile, cut M (md M) A v (RH.GravityLaw.WeylLaw.xy z) * conj (pseisS P.lap z) =
      ∫ p in table, ((p.2 ^ 2)⁻¹ : ℝ) • (cut M (md M) A v (((p.1 : ℂ) + p.2 * I).re, ((p.1 : ℂ) + p.2 * I).im) *
        conj (pseisS P.lap (ofComplex ((p.1 : ℂ) + p.2 * I)))) := by
    rw [← RH.GravityLaw.WaveBasis.integral_tile
      (fun w : ℂ => cut M (md M) A v (w.re, w.im) * conj (pseisS P.lap (ofComplex w)))]
    congr 1
    funext z
    simp only [ofComplex_apply]
    rfl
  rw [h2]
  rw [← integral_neg]
  refine setIntegral_congr_fun RH.BilliardBound.measurableSet_table fun p hp => ?_
  have hp2 : 0 < p.2 := RH.BilliardBound.table_subset_upper hp
  rw [pxx_add_pyy_GP P hp2, GP]
  have e1 : ((p.1 : ℂ) + p.2 * I).re = p.1 := by simp
  have e2 : ((p.1 : ℂ) + p.2 * I).im = p.2 := by simp
  rw [e1, e2, Complex.real_smul]
  simp only [map_div₀, map_neg, map_pow, Complex.conj_ofReal]
  have hp2' : ((p.2 : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hp2.ne')
  push_cast
  field_simp
  rw [mul_comm]

/-! ## 5. Green on the whole table: the Dirichlet energy of `Ψ_P` -/

/-- **The Dirichlet energy of `Ψ_P` on the table**, `∫_table (|∂ₓΨ_P|² + |∂ᵧΨ_P|²) dx dy`. -/
def dirPsi (P : Profile) : ℝ := ∫ p in table, (‖px (GP P) p‖ ^ 2 + ‖py (GP P) p‖ ^ 2)

/-- **Green's first identity for `Ψ_P` on the whole table**: `∫_table |∇Ψ_P|² = ⟪Ψ_P, Ψ_{P.lap}⟫`. -/
theorem dirPsi_eq (P : Profile) : (dirPsi P : ℂ) = inner ℂ (pseisH P) (pseisH P.lap) := by
  obtain ⟨Y, hY1, hY⟩ := pseisS_eq_zero_high P
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hY' : (1 : ℝ) ≤ Y + 1 := by linarith
  have hC2 := contDiffOn_GP P
  have hC1 : ContDiffOn ℝ 1 (GP P) upper := hC2.of_le (by norm_num)
  have hg := green1_trunc hC2 hC1 (neu_GP P) hY'
  have htop : ∫ x in Ioo (0 : ℝ) (1 / 2), uY (GP P) (GP P) (x, Y + 1) = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_).trans (integral_zero _ _)
    simp only [uY]
    rw [fv_GP_high P hY (x := x) (by linarith) (by linarith), map_zero, mul_zero]
  rw [htop] at hg
  have hcont1 : ContinuousOn (fun p : ℝ × ℝ => px (GP P) p * conj (px (GP P) p) + py (GP P) p * conj (py (GP P) p))
      {p | 0 < p.2} :=
    ((RH.BilliardBound.continuousOn_px hC1).mul (Complex.continuous_conj.comp_continuousOn
      (RH.BilliardBound.continuousOn_px hC1))).add ((RH.BilliardBound.continuousOn_py hC1).mul
      (Complex.continuous_conj.comp_continuousOn (RH.BilliardBound.continuousOn_py hC1)))
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ => (pxx (GP P) p + pyy (GP P) p) * conj (RH.WaveSystem.TrackC2.fv (GP P) p))
      {p | 0 < p.2} :=
    ((RH.BilliardBound.continuousOn_pxx hC2).add (RH.BilliardBound.continuousOn_pyy hC2)).mul
      (RH.WaveSystem.TrackC2.continuousOn_cfv hC2.continuousOn)
  simp_rw [eX_add_eY] at hg
  rw [integral_add (RH.BilliardBound.integrableOn_trunc hcont1 _) (RH.BilliardBound.integrableOn_trunc hcont2 _),
    add_eq_zero_iff_eq_neg] at hg
  have hsub : trunc (Y + 1) ⊆ table := inter_subset_left
  have hdiff : ∀ p ∈ table \ trunc (Y + 1), Y < p.2 := by
    rintro p ⟨hp, hnot⟩
    have : ¬ p.2 < Y + 1 := fun h => hnot ⟨hp, h⟩
    linarith
  -- the left side over the whole table
  have hL : ∫ p in table, (px (GP P) p * conj (px (GP P) p) + py (GP P) p * conj (py (GP P) p)) =
      ∫ p in trunc (Y + 1), (px (GP P) p * conj (px (GP P) p) + py (GP P) p * conj (py (GP P) p)) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero RH.BilliardBound.measurableSet_table hsub fun p hp => ?_
    have h := hdiff p hp
    rw [show p = (p.1, p.2) from rfl, px_GP_high P hY0 hY h, py_GP_high P hY0 hY h]
    simp
  have hR : ∫ p in table, (pxx (GP P) p + pyy (GP P) p) * conj (RH.WaveSystem.TrackC2.fv (GP P) p) =
      ∫ p in trunc (Y + 1), (pxx (GP P) p + pyy (GP P) p) * conj (RH.WaveSystem.TrackC2.fv (GP P) p) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero RH.BilliardBound.measurableSet_table hsub fun p hp => ?_
    have h := hdiff p hp
    rw [show p = (p.1, p.2) from rfl, fv_GP_high P hY h (by linarith), map_zero, mul_zero]
  rw [← hL, ← hR] at hg
  have hD : (dirPsi P : ℂ) = ∫ p in table, (px (GP P) p * conj (px (GP P) p) + py (GP P) p * conj (py (GP P) p)) := by
    rw [dirPsi, ← integral_complex_ofReal]
    refine setIntegral_congr_fun RH.BilliardBound.measurableSet_table fun p _ => ?_
    simp only [Complex.mul_conj']
    push_cast
    ring
  rw [hD, hg, inner_eq _ _ (RH.WaveSystem.TrackE2.pseisH_ae_pseisS P) (RH.WaveSystem.TrackE2.pseisH_ae_pseisS P.lap)]
  have h2 : ∫ z in tile, pseisS P.lap z * conj (pseisS P z) =
      ∫ p in table, ((p.2 ^ 2)⁻¹ : ℝ) • (pseisS P.lap (ofComplex ((p.1 : ℂ) + p.2 * I)) *
        conj (pseisS P (ofComplex ((p.1 : ℂ) + p.2 * I)))) := by
    rw [← RH.GravityLaw.WaveBasis.integral_tile (fun w : ℂ => pseisS P.lap (ofComplex w) * conj (pseisS P (ofComplex w)))]
    congr 1
    funext z
    simp only [ofComplex_apply]
  rw [h2, ← integral_neg]
  refine setIntegral_congr_fun RH.BilliardBound.measurableSet_table fun p hp => ?_
  have hp2 : 0 < p.2 := RH.BilliardBound.table_subset_upper hp
  rw [pxx_add_pyy_GP P hp2, RH.WaveSystem.TrackC2.fv, Complex.real_smul]
  simp only [GP]
  have hp2' : ((p.2 : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hp2.ne')
  push_cast
  field_simp

end RH.WaveSystem.TrackL2
