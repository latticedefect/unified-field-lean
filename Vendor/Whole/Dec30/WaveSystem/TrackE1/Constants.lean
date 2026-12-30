import Vendor.Whole.Dec30.WaveSystem.TrackE1.ProfileSpace

/-!
# Layer 2c, Track E1, module 2: the constants lie in the closed span of the pseudo-Eisenstein series

**Tree hits used by name.**
* `RH.WaveSystem.norm_sq_pseis` (`WaveSystem/Plancherel.lean`): `‖Ψ_P‖² = (3/2π)‖ĥ(1)‖² + (1/8π) ∫ ‖eisT P‖²`.
* `RH.WaveSystem.TrackD1.oneH`, `oneH_ae`, `inner_one_pseis` (`⟪1, Ψ_P⟫ = ½ ĥ(1)`), `ofRealProfile` (`TrackD1/`).
* `RH.WaveSystem.TrackD2.parseval_half` (`∫ conj k_g k_h e^{−u} = (1/2π) ∫ ĥ_h(½+it) conj ĥ_g(½+it) dt`), `integrable_P1`, `P1`
  (`TrackD2/`).
* `RH.Paths.Scattering.norm_phi_of_re_eq_half_vendored` (`|φ| = 1` on `Re s = ½`, `Vendor/Nov01/Scattering.lean`).
* `RH.BilliardBound.inner_eq`, `RH.GravityLaw.WeylLaw.area_tile_real` (`vol(tile) = π/6`).
* Module 1: `hhat_add`, the vector space of profiles.
* Mathlib: `norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero`, `integral_add_right_eq_self`, `integral_neg_eq_self`,
  `ContDiffBump.integral_pos`, `IsClosed.mem_of_tendsto`.

**Here.**
* **`norm_oneH_sq`**: `‖1‖² = π/6`; `inner_oneH_self`.
* `cconst P = (3/π) ĥ_P(1) = ⟪1, Ψ_P⟫/‖1‖²`, and **`Qv P = Ψ_P − cconst P · 1`**, the projection of `Ψ_P` off the constants:
  **`inner_oneH_Qv`** (`⟪1, Qv P⟫ = 0`) and **`norm_sq_Qv`**: `‖Qv P‖² = (1/8π) ∫ ‖eisT P t‖² dt`.
* `wt P = ∫ ‖k(u)‖² e^{−u} du`; **`integral_norm_hhat_sq`**: `∫ ‖ĥ(½+it)‖² dt = 2π wt P`;
  **`integral_norm_eisT_sq_le`**: `∫ ‖eisT P‖² ≤ 8π wt P`; so **`norm_sq_Qv_le`**: `‖Qv P‖² ≤ wt P`.
* `shift P a`: `k(u) ↦ e^{−a} k(u + a)`, which moves the profile down the cusp, to heights `y e^{−a}`, keeping
  `ĥ(1)` (`hhat_shift_one`) and dividing the weight by `e^a` (`wt_shift`).
* **`tendsto_shift`**: `Ψ_{shift P n} → cconst P · 1` in `L²(tile)`.
* `bumpProfile`, `hhat_bump_ne`: a profile with `ĥ(1) ≠ 0`.
* **`oneH_mem_closure`**: `1 ∈ closure(span ℂ (range Ψ))`.

**What it teaches.** A pseudo-Eisenstein series whose profile sits low in the cusp (heights `y → 0`, where the horocycles
equidistribute) is close to its mean: its distance from the constant `3ĥ(1)/π` is at most `∫ ‖k‖² e^{−u} du`, which a push
down the cusp sends to zero while `ĥ(1)` stays put. So the constants are not a separate piece of the even spectrum to be
added by hand: they are limits of pseudo-Eisenstein series, the residue of `φ` at `s = 1` seen from the automorphic side.

**What is not here.** The decomposition (module 3) and the transform (module 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE1

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open RH.BilliardBound (W tile H halfStrip inner_eq)
open RH.WaveSystem (Profile hhat eisT norm_sq_pseis)
open RH.WaveSystem.TrackD1 (pseis pseisH pseisH_ae oneH oneH_ae)
open scoped ComplexConjugate Topology Real

/-! ## 1. The constant -/

theorem inner_oneH_self : inner ℂ oneH oneH = (π / 6 : ℂ) := by
  rw [inner_eq _ _ oneH_ae oneH_ae]
  simp only [map_one, mul_one]
  rw [setIntegral_const, RH.GravityLaw.WeylLaw.area_tile_real, Complex.real_smul, mul_one]
  push_cast
  ring

/-- **`‖1‖² = vol(tile) = π/6`.** -/
theorem norm_oneH_sq : ‖oneH‖ ^ 2 = π / 6 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_oneH_self]
  simp

/-! ## 2. The projection off the constants -/

/-- `cconst P = (3/π) ĥ_P(1) = ⟪1, Ψ_P⟫ / ‖1‖²`. -/
def cconst (P : Profile) : ℂ := (3 / π : ℂ) * hhat P 1

/-- **`Qv P = Ψ_P − cconst P · 1`**: the pseudo-Eisenstein series with its mean removed. -/
def Qv (P : Profile) : H := pseisH P - cconst P • oneH

theorem inner_oneH_Qv (P : Profile) : inner ℂ oneH (Qv P) = 0 := by
  rw [Qv, inner_sub_right, inner_smul_right, TrackD1.inner_one_pseis, inner_oneH_self, cconst]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem norm_three_div_pi : ‖(3 / π : ℂ)‖ = 3 / π := by
  rw [show (3 / π : ℂ) = ((3 / π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- **The norm of `Ψ_P` off the constants is the Eisenstein part of Plancherel**: `‖Qv P‖² = (1/8π) ∫ ‖eisT P‖²`. -/
theorem norm_sq_Qv (P : Profile) : ‖Qv P‖ ^ 2 = 1 / (8 * π) * ∫ t : ℝ, ‖eisT P t‖ ^ 2 := by
  have hdec : pseisH P = Qv P + cconst P • oneH := by rw [Qv, sub_add_cancel]
  have horth : inner ℂ (Qv P) (cconst P • oneH) = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, inner_oneH_Qv, map_zero, mul_zero]
  have hpy : ‖Qv P + cconst P • oneH‖ ^ 2 = ‖Qv P‖ ^ 2 + ‖cconst P • oneH‖ ^ 2 := by
    rw [sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hdec, norm_sq_pseis, norm_smul, mul_pow, norm_oneH_sq, cconst, norm_mul, mul_pow,
    norm_three_div_pi] at hpy
  have e : (3 / π) ^ 2 * ‖hhat P 1‖ ^ 2 * (π / 6) = 3 / (2 * π) * ‖hhat P 1‖ ^ 2 := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  linarith

/-! ## 3. The bound by the weighted `L²` norm of the profile -/

/-- The weighted norm `∫ ‖k(u)‖² e^{−u} du` (the norm of `h` in `L²(dy/y²)`). -/
def wt (P : Profile) : ℝ := ∫ u : ℝ, ‖P.k u‖ ^ 2 * Real.exp (-u)

/-- **Plancherel on the critical line**: `∫ ‖ĥ(½+it)‖² dt = 2π ∫ ‖k(u)‖² e^{−u} du`. -/
theorem integral_norm_hhat_sq (P : Profile) :
    ∫ t : ℝ, ‖hhat P (1 / 2 + t * I)‖ ^ 2 = 2 * π * wt P := by
  have h := TrackD2.parseval_half P P
  have hL : ∫ u : ℝ, conj (P.k u) * P.k u * (Real.exp (-u) : ℂ) = ((wt P : ℝ) : ℂ) := by
    rw [wt, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    rw [Complex.conj_mul']
    push_cast
    ring
  have hR : ∫ t : ℝ, hhat P (1 / 2 + t * I) * conj (hhat P (1 / 2 + t * I)) =
      ((∫ t : ℝ, ‖hhat P (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [hL, hR] at h
  have h' : wt P = 1 / (2 * π) * ∫ t : ℝ, ‖hhat P (1 / 2 + t * I)‖ ^ 2 := by exact_mod_cast h
  have hπ : 2 * π ≠ 0 := by positivity
  rw [h', ← mul_assoc, mul_one_div_cancel hπ, one_mul]

theorem integrable_norm_hhat_sq (P : Profile) : Integrable fun t : ℝ => ‖hhat P (1 / 2 + t * I)‖ ^ 2 := by
  refine (TrackD2.integrable_P1 P P).norm.congr (ae_of_all _ fun t => ?_)
  simp only [TrackD2.P1]
  rw [Complex.mul_conj', norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

theorem norm_phi_line_neg (t : ℝ) : ‖RH.Paths.Scattering.phi (1 / 2 - t * I)‖ = 1 :=
  RH.Paths.Scattering.norm_phi_of_re_eq_half_vendored (by simp)

/-- **`∫ ‖eisT P‖² ≤ 8π ∫ ‖k‖² e^{−u}`**: the scattering factor has modulus one on the line. -/
theorem integral_norm_eisT_sq_le (P : Profile) : ∫ t : ℝ, ‖eisT P t‖ ^ 2 ≤ 8 * π * wt P := by
  set f : ℝ → ℝ := fun t => ‖hhat P (1 / 2 + t * I)‖ ^ 2 with hf
  have hfi : Integrable f := integrable_norm_hhat_sq P
  have hneg : ∀ t : ℝ, f (-t) = ‖hhat P (1 / 2 - t * I)‖ ^ 2 := by
    intro t
    simp only [f]
    congr 3
    push_cast
    ring
  have hpt : ∀ t : ℝ, ‖eisT P t‖ ^ 2 ≤ 2 * f t + 2 * f (-t) := by
    intro t
    rw [hneg]
    have h1 : ‖eisT P t‖ ≤ ‖hhat P (1 / 2 + t * I)‖ + ‖hhat P (1 / 2 - t * I)‖ := by
      unfold eisT
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_phi_line_neg, one_mul]
    have h2 : 0 ≤ ‖hhat P (1 / 2 + t * I)‖ + ‖hhat P (1 / 2 - t * I)‖ - ‖eisT P t‖ := by linarith
    have h3 : 0 ≤ ‖hhat P (1 / 2 + t * I)‖ + ‖hhat P (1 / 2 - t * I)‖ + ‖eisT P t‖ := by positivity
    simp only [f]
    nlinarith [mul_nonneg h2 h3, sq_nonneg (‖hhat P (1 / 2 + t * I)‖ - ‖hhat P (1 / 2 - t * I)‖)]
  have hgi : Integrable fun t => 2 * f t + 2 * f (-t) := (hfi.const_mul 2).add (hfi.comp_neg.const_mul 2)
  calc ∫ t : ℝ, ‖eisT P t‖ ^ 2 ≤ ∫ t : ℝ, (2 * f t + 2 * f (-t)) :=
        integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _) hgi (ae_of_all _ hpt)
    _ = 4 * ∫ t : ℝ, f t := by
        rw [integral_add (hfi.const_mul 2) (hfi.comp_neg.const_mul 2), integral_const_mul, integral_const_mul,
          integral_neg_eq_self f]
        ring
    _ = 8 * π * wt P := by
        rw [hf, integral_norm_hhat_sq]
        ring

/-- **`‖Ψ_P − cconst P · 1‖² ≤ ∫ ‖k(u)‖² e^{−u} du`.** -/
theorem norm_sq_Qv_le (P : Profile) : ‖Qv P‖ ^ 2 ≤ wt P := by
  rw [norm_sq_Qv]
  have h := integral_norm_eisT_sq_le P
  have hπ : 0 < π := Real.pi_pos
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-! ## 4. Pushing a profile down the cusp -/

/-- **The profile pushed down the cusp**: `k(u) ↦ e^{−a} k(u + a)`, i.e. `h(y) ↦ e^{−a} h(e^a y)`. -/
def shift (P : Profile) (a : ℝ) : Profile where
  k u := (Real.exp (-a) : ℂ) * P.k (u + a)
  smooth := contDiff_const.mul (P.smooth.comp (contDiff_id.add contDiff_const))
  compact := (P.compact.comp_homeomorph (Homeomorph.addRight a)).mul_left

theorem hhat_shift_one (P : Profile) (a : ℝ) : hhat (shift P a) 1 = hhat P 1 := by
  unfold hhat
  have e : ∀ u : ℝ, (shift P a).k u * cexp (-(1 * (u : ℂ))) =
      P.k (u + a) * cexp (-(1 * ((u + a : ℝ) : ℂ))) := by
    intro u
    simp only [shift, one_mul]
    rw [Complex.ofReal_exp]
    push_cast
    rw [show -((u : ℂ) + a) = -u + -a by ring, Complex.exp_add]
    ring
  simp_rw [e]
  exact integral_add_right_eq_self (fun v : ℝ => P.k v * cexp (-(1 * (v : ℂ)))) a

theorem wt_shift (P : Profile) (a : ℝ) : wt (shift P a) = Real.exp (-a) * wt P := by
  unfold wt
  have e : ∀ u : ℝ, ‖(shift P a).k u‖ ^ 2 * Real.exp (-u) =
      Real.exp (-a) * (‖P.k (u + a)‖ ^ 2 * Real.exp (-(u + a))) := by
    intro u
    simp only [shift]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      show -(u + a) = -u + -a by ring, Real.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_add_right_eq_self (fun v : ℝ => ‖P.k v‖ ^ 2 * Real.exp (-v)) a]

/-- **Pushed down the cusp, a pseudo-Eisenstein series tends to its mean**: `Ψ_{shift P n} → (3ĥ(1)/π) · 1`. -/
theorem tendsto_shift (P : Profile) :
    Tendsto (fun n : ℕ => pseisH (shift P n)) atTop (𝓝 (cconst P • oneH)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ n : ℕ, ‖pseisH (shift P n) - cconst P • oneH‖ ≤ Real.sqrt (Real.exp (-(n : ℝ)) * wt P) := by
    intro n
    have e : pseisH (shift P n) - cconst P • oneH = Qv (shift P n) := by
      rw [Qv, cconst, cconst, hhat_shift_one]
    rw [e, ← wt_shift]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (norm_sq_Qv_le _))
  refine squeeze_zero (fun n => norm_nonneg _) hb ?_
  have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) * wt P) atTop (𝓝 (0 * wt P)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const _
  rw [zero_mul] at h0
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h1
  exact h1

/-! ## 5. The constants in the closure -/

/-- A bump on `[−2, 2]`. -/
def bumpB : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- **A profile with `ĥ(1) ≠ 0`**: `k(u) = b(u) e^u` for the bump `b`, so `ĥ(1) = ∫ b > 0`. -/
def bumpProfile : Profile :=
  TrackD1.ofRealProfile (fun u => bumpB u * Real.exp u) (bumpB.contDiff.mul Real.contDiff_exp)
    bumpB.hasCompactSupport.mul_right

theorem hhat_bump_one : hhat bumpProfile 1 = ((∫ u : ℝ, bumpB u : ℝ) : ℂ) := by
  unfold hhat
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [bumpProfile, TrackD1.ofRealProfile, one_mul]
  push_cast
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

theorem hhat_bump_ne : hhat bumpProfile 1 ≠ 0 := by
  rw [hhat_bump_one]
  exact_mod_cast (bumpB.integral_pos (μ := volume)).ne'

/-- **The constants lie in the closed span of the pseudo-Eisenstein series.** -/
theorem oneH_mem_closure : oneH ∈ (Submodule.span ℂ (Set.range pseisH)).topologicalClosure := by
  set K := (Submodule.span ℂ (Set.range pseisH)).topologicalClosure with hK
  have hmem : cconst bumpProfile • oneH ∈ K := by
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (tendsto_shift bumpProfile)
      (Eventually.of_forall fun n => ?_)
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)
  have hc : cconst bumpProfile ≠ 0 := by
    rw [cconst]
    refine mul_ne_zero ?_ hhat_bump_ne
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (by norm_num) hπ
  have h := K.smul_mem (cconst bumpProfile)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

end RH.WaveSystem.TrackE1
