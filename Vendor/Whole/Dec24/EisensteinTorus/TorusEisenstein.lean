import Vendor.Whole.Dec24.EisensteinTorus.RhoLattice
import Vendor.Whole.Nov18.JitterbugStates

/-!
# The SU(3) Yang–Mills torus is the Eisenstein series at `ρ` minus its edge

`E*(z, s) = RH.Paths.Scattering.eisStar z s` is the completed real-analytic Eisenstein series, continued by Riemann's theta
method; `ρ = e^{iπ/3}` (`RH.EisensteinTorus.rho`).

* `hasSum_mellin_latTheta`: for `Re s > 1`, `∫₀^∞ (Θ_z(t) − 1) t^{s−1} dt = Σ_{p ≠ 0} Γ(s) (π Q_z(p))^{−s}`.
* `eisStar_rho`: **`E*(ρ, s) = 3 (√3/2π)^s Γ(s) L(η₀, s)`** for `Re s > 1`.
* `su3Torus_eq_eisStar`: **the area transform of the SU(3) torus is `(2π√3)^s/3 · E*(ρ, s) − Γ(s) 3^s ζ(2s)`**, the
  Eisenstein series at `ρ` less the edge `n = 0` of the sector.
* `eisStar_rho_eq_triSpectrum`: `E*(ρ, s) = ½ (√3/2π)^s Γ(s) · triSpectrum(s)`, the triangle state's spectrum of
  `RH.JitterbugStates`.
* `eisStar_rho_of_half`: the identity of `eisStar_rho` holds on `Re s > ½`, `s ≠ 1`.
* `eisStar_rho_ne_zero_iff`: `E*(ρ, ·)` has no zero on `Re s > ½`, `s ≠ 1`, exactly when `L(η₀)` has none on `Re s > ½`.
* `riemannHypothesis_of_eisStar_rho`: the triangle state's door with `E*(ρ, ·)` as its continuation.

On the proof path: the SU(3) torus's transform reaches `ζ(s) L(s, χ₋₃)` through `RH.EisensteinCount`; here the same
transform is the Eisenstein series of `RH.Paths.Scattering` at the CM point, so it inherits that series' continuation
(`differentiableAt_eisStar`) and functional equation (`eisStar_one_sub`), and its zeros right of `½` are those of `L(η₀)`,
the input of `RH.EisChain.riemannHypothesis_of_Leta0_ne_zero` through the triangle door.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EisensteinTorus

open RH.Paths.Scattering UpperHalfPlane Real

-- an import makes `Classical.decEq` and `Classical.propDecidable` global instances; here the computable ones decide
attribute [-instance] Classical.decEq Classical.propDecidable

/-- **The Mellin transform of `Θ_z − 1` as a lattice sum**: for `Re s > 1`,
`∫₀^∞ (Θ_z(t) − 1) t^{s−1} dt = Σ_{p ≠ 0} Γ(s) (π Q_z(p))^{−s}`. -/
theorem hasSum_mellin_latTheta (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℤ × ℤ => if p = 0 then 0 else Complex.Gamma s / (((π * latQ z p : ℝ)) : ℂ) ^ s)
      (mellin (fun t : ℝ => latTheta z t - 1) s) := by
  have hs0 : 0 < s.re := by linarith
  have hσ : s.re ≠ 0 := hs0.ne'
  let e : ℤ × ℤ ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm
  have he : ∀ i : ℤ × ℤ, e i 0 = i.1 ∧ e i 1 = i.2 := fun i => ⟨rfl, rfl⟩
  set a : ℤ × ℤ → ℂ := fun p => if p = 0 then 0 else 1 with ha
  set P : ℤ × ℤ → ℝ := fun p => π * latQ z p with hP
  have hp : ∀ i, a i = 0 ∨ 0 < P i := by
    intro i
    by_cases h : i = 0
    · left
      simp [ha, h]
    · right
      exact mul_pos Real.pi_pos (latQ_pos z h)
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun i => a i * rexp (-P i * t)) (latTheta z t - 1) := by
    intro t ht
    have hS : HasSum (fun p : ℤ × ℤ => ((rexp (-π * t * latQ z p) : ℝ) : ℂ)) (latTheta z t) :=
      (Complex.summable_ofReal.2 (summable_latTerm z ht)).hasSum
    have h := hS.update 0 0
    have h0 : ((rexp (-π * t * latQ z 0) : ℝ) : ℂ) = 1 := by simp [latQ]
    rw [h0, zero_sub, neg_add_eq_sub] at h
    refine h.congr_fun fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simp [ha]
    · rw [Function.update_of_ne hi]
      simp only [ha, hP, if_neg hi, one_mul]
      congr 2
      ring
  have hR : Summable fun v : Fin 2 → ℤ => (z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ s.re := by
    have h := summable_eisSummandS_vendored (s := (s.re : ℂ)) (by simpa using hs) z
    have e1 : ∀ v : Fin 2 → ℤ, eisSummandS (s.re : ℂ) z v =
        (((z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ s.re : ℝ) : ℂ) := fun v => by
      unfold eisSummandS
      rw [Complex.ofReal_cpow (div_nonneg z.im_pos.le (Complex.normSq_nonneg _))]
      rfl
    exact Complex.summable_ofReal.1 (h.congr e1)
  have hN : ∀ i : ℤ × ℤ, i ≠ 0 →
      z.im / Complex.normSq (((e i 0 : ℤ) : ℂ) * z + ((e i 1 : ℤ) : ℂ)) = (latQ z i)⁻¹ := by
    intro i _
    rw [(he i).1, (he i).2, latQ, inv_div]
  have h_sum : Summable fun i => ‖a i‖ / (P i) ^ s.re := by
    refine ((e.summable_iff.2 hR).mul_left ((π : ℝ) ^ (-s.re))).congr fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simp only [Function.comp_apply, ha, if_pos rfl, norm_zero, zero_div]
      rw [(he 0).1, (he 0).2]
      simp [Real.zero_rpow hσ]
    · simp only [Function.comp_apply, ha, if_neg hi, norm_one, hP]
      rw [hN i hi, Real.inv_rpow (latQ_nonneg z i), Real.mul_rpow Real.pi_pos.le (latQ_nonneg z i),
        Real.rpow_neg Real.pi_pos.le]
      have h1 : 0 < π ^ s.re := Real.rpow_pos_of_pos Real.pi_pos _
      have h2 : 0 < latQ z i ^ s.re := Real.rpow_pos_of_pos (latQ_pos z hi) _
      field_simp
  refine (hasSum_mellin hp hs0 hF h_sum).congr_fun fun i => ?_
  by_cases hi : i = 0
  · simp [ha, hi]
  · simp only [ha, hP, if_neg hi, mul_one]

/-- `c = 2π/√3`, the scale of `π Q_ρ`. -/
theorem rho_scale_pos : 0 < π * (2 / Real.sqrt 3) := by positivity

theorem eisForm_pos {p : ℤ × ℤ} (hp : p ≠ 0) : (0 : ℝ) < ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by
  have h := latQ_pos rho hp
  rw [latQ_rho] at h
  have h2 : (0 : ℝ) < 2 / Real.sqrt 3 := by positivity
  exact pos_of_mul_pos_right h h2.le

/-- For `Re s > 1`, `∫₀^∞ (Θ_ρ(t) − 1) t^{s−1} dt = 6 Γ(s) (2π/√3)^{−s} L(η₀, s)`. -/
theorem mellin_latTheta_rho {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ => latTheta rho t - 1) s =
      Complex.Gamma s * (((π * (2 / Real.sqrt 3) : ℝ) : ℂ) ^ s)⁻¹ * (6 * RH.PhotonSector.Leta0 s) := by
  set c : ℝ := π * (2 / Real.sqrt 3) with hcdef
  have hc : 0 < c := rho_scale_pos
  have hL := (hasSum_lattice hs).mul_left (Complex.Gamma s * ((c : ℂ) ^ s)⁻¹)
  refine (hasSum_mellin_latTheta rho hs).unique (hL.congr_fun fun p => ?_)
  by_cases hp : p = 0
  · simp [hp]
  · simp only [if_neg hp]
    have hN := eisForm_pos hp
    set N : ℝ := ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) with hNdef
    have e1 : ((π * latQ rho p : ℝ) : ℂ) = (c : ℂ) * (N : ℂ) := by
      rw [latQ_rho, hcdef, ← hNdef]
      push_cast
      ring
    have e2 : (((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℂ)) = (N : ℂ) := by
      rw [hNdef, Complex.ofReal_intCast]
    rw [e1, Complex.mul_cpow_ofReal_nonneg hc.le hN.le, e2, Complex.cpow_neg, div_eq_mul_inv, mul_inv]
    ring

/-- **The Eisenstein series at `ρ`**: `E*(ρ, s) = 3 (√3/2π)^s Γ(s) L(η₀, s)` for `Re s > 1`. -/
theorem eisStar_rho {s : ℂ} (hs : 1 < s.re) :
    eisStar rho s = 3 * ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * RH.PhotonSector.Leta0 s := by
  have h := ((latPair rho).hasMellin (s := s) (by simpa [latPair] using hs)).2
  have h' : mellin (fun t => latTheta rho t - 1) s = (latPair rho).Λ s := h
  have hc : 0 < π * (2 / Real.sqrt 3) := rho_scale_pos
  have hinv : ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) = ((π * (2 / Real.sqrt 3) : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    congr 1
    have h3 : 0 < Real.sqrt 3 := by positivity
    field_simp
  have harg : (((π * (2 / Real.sqrt 3) : ℝ) : ℂ)).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hc.le]
    exact Real.pi_ne_zero.symm
  unfold eisStar
  rw [← h', mellin_latTheta_rho hs, hinv, Complex.inv_cpow _ _ harg]
  ring

/-- **The SU(3) torus is the Eisenstein series at `ρ` minus its edge**: for `Re s > 1` the area transform of the SU(3)
Yang–Mills torus is `(2π√3)^s/3 · E*(ρ, s) − Γ(s) 3^s ζ(2s)`. -/
theorem su3Torus_eq_eisStar {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => ((Real.exp (-t) * RH.SU3Torus.su3Torus t : ℝ) : ℂ)) s =
      ((2 * Real.pi * Real.sqrt 3 : ℝ) : ℂ) ^ s / 3 * eisStar rho s -
        Complex.Gamma s * 3 ^ s * riemannZeta (2 * s) := by
  rw [RH.EisensteinCount.mellin_su3Torus_eq hs, eisStar_rho hs]
  have h3 : ((2 * Real.pi * Real.sqrt 3 : ℝ) : ℂ) ^ s * ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s = (3 : ℂ) ^ s := by
    rw [← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← Complex.ofReal_mul]
    have hpi : (0 : ℝ) < π := Real.pi_pos
    have e : 2 * π * Real.sqrt 3 * (Real.sqrt 3 / (2 * π)) = 3 := by
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    rw [e, Complex.ofReal_ofNat]
  linear_combination (Complex.Gamma s * RH.PhotonSector.Leta0 s) * h3.symm

/-- **The Eisenstein series at `ρ` is the triangle state's spectrum**: `E*(ρ, s) = ½ (√3/2π)^s Γ(s) · triSpectrum(s)`
for `Re s > 1`, with `triSpectrum` the count of the jitterbug's triangle lattice in `RH.JitterbugStates`. -/
theorem eisStar_rho_eq_triSpectrum {s : ℂ} (hs : 1 < s.re) :
    eisStar rho s =
      ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * RH.JitterbugStates.triSpectrum s / 2 := by
  rw [eisStar_rho hs, RH.JitterbugStates.triSpectrum_eq hs]
  ring

theorem rho_scale_cpow_ne_zero (s : ℂ) : ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  intro h
  have h3 : 0 < Real.sqrt 3 / (2 * Real.pi) := by positivity
  exact h3.ne' (Complex.ofReal_eq_zero.1 h.1)

/-- The triangle state's spectrum continued by `E*(ρ, ·)`: `2 (√3/2π)^{−s} E*(ρ, s)/Γ(s)`. -/
def rhoSpectrum (s : ℂ) : ℂ := 2 * eisStar rho s / (((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s)

theorem gamma_ne_zero_of_half {s : ℂ} (hs : 1 / 2 < s.re) : Complex.Gamma s ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by linarith)

theorem differentiableAt_rhoSpectrum {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ rhoSpectrum s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have hE := (differentiableAt_eisStar rho hs0 h1).const_mul 2
  have hpow : DifferentiableAt ℂ (fun s : ℂ => ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s) s := by
    refine differentiableAt_id.const_cpow (Or.inl ?_)
    have h3 : 0 < Real.sqrt 3 / (2 * Real.pi) := by positivity
    exact Complex.ofReal_ne_zero.2 h3.ne'
  have hG : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s fun m hm => ?_
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact hE.div (hpow.mul hG) (mul_ne_zero (rho_scale_cpow_ne_zero s) (gamma_ne_zero_of_half hs))

theorem rhoSpectrum_eq_triSpectrum {s : ℂ} (hs : 1 < s.re) : rhoSpectrum s = RH.JitterbugStates.triSpectrum s := by
  have hG := gamma_ne_zero_of_half (s := s) (by linarith)
  have hp := rho_scale_cpow_ne_zero s
  unfold rhoSpectrum
  rw [eisStar_rho_eq_triSpectrum hs]
  field_simp

/-- **The Eisenstein series at `ρ` on `Re s > ½`**: `E*(ρ, s) = 3 (√3/2π)^s Γ(s) L(η₀, s)` for `Re s > ½`, `s ≠ 1`, by the
identity theorem of `RH.JitterbugStates.triangle_continuation_eq`. -/
theorem eisStar_rho_of_half {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    eisStar rho s = 3 * ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * RH.PhotonSector.Leta0 s := by
  have h := RH.JitterbugStates.triangle_continuation_eq rhoSpectrum (fun s hs h1 => differentiableAt_rhoSpectrum hs h1)
    (fun s hs => rhoSpectrum_eq_triSpectrum hs) s hs h1
  have hG := gamma_ne_zero_of_half hs
  have hp := rho_scale_cpow_ne_zero s
  unfold rhoSpectrum at h
  field_simp at h
  linear_combination h / 2

/-- **The zeros of `E*(ρ, ·)` right of `½` are those of `L(η₀)`**: `E*(ρ, s) ≠ 0` for all `Re s > ½`, `s ≠ 1`, exactly when
`L(η₀, s) ≠ 0` for all `Re s > ½`. -/
theorem eisStar_rho_ne_zero_iff :
    (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → eisStar rho s ≠ 0) ↔ ∀ s : ℂ, 1 / 2 < s.re → RH.PhotonSector.Leta0 s ≠ 0 := by
  constructor
  · intro h s hs
    by_cases h1 : s = 1
    · rw [h1]
      exact RH.JitterbugStates.Leta0_one_ne_zero
    · have h0 := h s hs h1
      rw [eisStar_rho_of_half hs h1] at h0
      exact right_ne_zero_of_mul h0
  · intro h s hs h1
    rw [eisStar_rho_of_half hs h1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (rho_scale_cpow_ne_zero s)) (gamma_ne_zero_of_half hs))
      (h s hs)

/-- **The triangle door through the Eisenstein series at `ρ`**: if `E*(ρ, s) ≠ 0` for `Re s > ½`, `s ≠ 1`, the Riemann
hypothesis holds (`RH.JitterbugStates.riemannHypothesis_of_triangle_state` with the continuation `rhoSpectrum`). -/
theorem riemannHypothesis_of_eisStar_rho (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → eisStar rho s ≠ 0) :
    RiemannHypothesis := by
  refine RH.JitterbugStates.riemannHypothesis_of_triangle_state rhoSpectrum
    (fun s hs h1 => differentiableAt_rhoSpectrum hs h1) (fun s hs => rhoSpectrum_eq_triSpectrum hs) fun s hs h1 => ?_
  have hG := gamma_ne_zero_of_half hs
  have hp := rho_scale_cpow_ne_zero s
  unfold rhoSpectrum
  exact div_ne_zero (mul_ne_zero two_ne_zero (h s hs h1)) (mul_ne_zero hp hG)

end RH.EisensteinTorus
