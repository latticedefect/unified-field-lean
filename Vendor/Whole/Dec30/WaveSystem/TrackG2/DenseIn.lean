import Vendor.Whole.Dec30.WaveSystem.TrackG2.Dense

/-!
# Wave system, layer L5, Track G2, module 5: incoming cusp data of mean zero are dense in `D₋`

**Hits used by name** (found-table in module 1).
* `Vendor/Nov02/BKBoundary.lean`: **`RH.BerryKeating.Boundary.dbr`**, `integral_restrict_eq`.
* Track D2: **`hhat_deriv`** (`∫ f′ e^{−su} = s ∫ f e^{−su}`). Track F2: `inData`, `inRep`, `velP`, `kapRS`, `kapR`,
  `coe_kapRS`, **`inRep_inData`**. Track E1: `ae_comp_neg`. Track B: `DmL2`, `mem_DmL2`.
* Modules 1–4: `expL`, **`inner_expL`**, `Dm`, `mem_Dm`, `Dm_closed`, **`inData_mem_Dm_iff`**, `ofKap`, `ofKap_k_eq_zero`,
  **`hhat_ofKap_one`**, `tilt_velP_ofKap`, **`inner_inData_ofKap`**, `hasDerivAt_ofReal_comp`, `deriv_eq_zero_of_notMem`,
  `closure_eq_of_orth`, `testFn`, `testFn_smooth`, `testFn_compact`, `testFn_tsupport`, `testFn_one`,
  **`integral_testFn_mul_exp`**, `exists_deriv_ne_zero`.
* Mathlib: `integral_comp_neg_Ioi`, `integral_Iic_eq_integral_Iio`, `integral_exp_neg_Ioi_zero`, `memLp_const_iff`,
  `MemLp.comp_measurePreserving`, `LocallyIntegrable.integrable_smul_left_of_hasCompactSupport`.

## Here

* `integral_deriv_mul_exp`: `∫ θ′(u) e^{−u/2} du = ½ ∫ θ(u) e^{−u/2} du` for a real test function.
* **`ae_eq_exp_add_const`** (du Bois-Reymond with one constraint): if `∫ θ′ G = 0` for every real test function `θ` on
  `(0, ∞)` with `∫ θ e^{−u/2} = 0`, then `G = κ e^{−u/2} + c` a.e. on `(0, ∞)`. The functional `θ ↦ ∫ θ′ G` vanishes on the
  kernel of `θ ↦ ∫ θ e^{−u/2}`, so it is a multiple of it; `e^{−u/2}` is the function whose weak derivative pairs that way.
* **`eq_zero_of_mem_Dm`**: `x ∈ D₋` orthogonal to every incoming cusp datum `inData P` with `P` supported in `u ≥ 0` and
  `ĥ_P(1) = 0` is `0`. In the (reflected) incoming representation, `x` is `κ e^{−u/2} + c`; `L²` kills `c` and the constraint
  `⟪expL, inRep x⟫ = 0` kills `κ`. So the constant mode `e^{−u/2}`, the one direction the constraint removes from the test
  data, is exactly the one direction it removes from `D₋`.
* **`closure_span_inData`**: `D₋` is the closed span of the incoming cusp data of mean zero.
* **`inData_ne_zero`**, **`Dm_ne_bot`**: `D₋ ≠ 0` (the incoming datum of `testFn`).

## What is not here

`K ≠ 0`: it needs vectors orthogonal to both, i.e. G1's stretch (resonance vectors in `K`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG2

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

open RH.WaveSystem.TrackB (L2R transl DmL2 mem_DmL2)
open RH.WaveSystem.TrackF2 (En wave inRep outRep scat outData inData velP kapS kapRS kapR)
open RH.WaveSystem (Profile hhat)

/-! ## 1. Integration by parts against `e^{−u/2}` -/

/-- **`∫ θ′(u) e^{−u/2} du = ½ ∫ θ(u) e^{−u/2} du`** (`hhat_deriv` at `s = ½`). -/
theorem integral_deriv_mul_exp {θ : ℝ → ℝ} (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    ∫ u, ((deriv θ u : ℝ) : ℂ) * ((Real.exp (-(u / 2)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ((∫ u, θ u * Real.exp (-(u / 2)) : ℝ) : ℂ) := by
  set b : ℝ → ℂ := fun u => ((θ u : ℝ) : ℂ)
  have hb : ContDiff ℝ 1 b := (Complex.ofRealCLM.contDiff.comp hs).of_le (by exact_mod_cast le_top)
  have hbc : HasCompactSupport b := hc.comp_left Complex.ofReal_zero
  have d := TrackD2.hhat_deriv hb hbc (1 / 2)
  have hd : ∀ u, deriv b u = ((deriv θ u : ℝ) : ℂ) := fun u => (hasDerivAt_ofReal_comp hs u).deriv
  have he : ∀ u : ℝ, cexp (-((1 / 2 : ℂ) * u)) = ((Real.exp (-(u / 2)) : ℝ) : ℂ) := fun u => by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp only [hd, he] at d
  rw [d, ← integral_complex_ofReal]
  congr 2
  funext u
  push_cast
  rfl

/-! ## 2. du Bois-Reymond with one constraint -/

/-- **du Bois-Reymond with one constraint**: if `∫ θ′ G = 0` for every real test function `θ` on `(0, ∞)` with
`∫ θ e^{−u/2} = 0`, then `G = κ e^{−u/2} + c` a.e. on `(0, ∞)`. -/
theorem ae_eq_exp_add_const {G : ℝ → ℂ} (hG : LocallyIntegrable G volume)
    (H : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioi 0 →
      ∫ u, θ u * Real.exp (-(u / 2)) = 0 → ∫ u, ((deriv θ u : ℝ) : ℂ) * G u = 0) :
    ∃ κ c : ℂ, ∀ᵐ u ∂(volume.restrict (Ioi 0)), G u = κ * ((Real.exp (-(u / 2)) : ℝ) : ℂ) + c := by
  have iM : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      Integrable fun u => θ u * Real.exp (-(u / 2)) := fun θ hs hc =>
    (hs.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right
  have iL : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      Integrable fun u => ((deriv θ u : ℝ) : ℂ) * G u := fun θ hs hc => by
    have h1 := hG.integrable_smul_left_of_hasCompactSupport (hs.continuous_deriv (by simp)) hc.deriv
    simpa only [Complex.real_smul] using h1
  have iE : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      Integrable fun u => ((deriv θ u : ℝ) : ℂ) * ((Real.exp (-(u / 2)) : ℝ) : ℂ) := fun θ hs hc =>
    ((Complex.continuous_ofReal.comp (hs.continuous_deriv (by simp))).mul
      (by fun_prop)).integrable_of_hasCompactSupport (hc.deriv.comp_left Complex.ofReal_zero).mul_right
  -- the functional `ℓ θ = ∫ θ′ G` is a multiple of `m θ = ∫ θ e^{−u/2}`
  have hlin : ∃ κ₀ : ℂ, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioi 0 →
      ∫ u, ((deriv θ u : ℝ) : ℂ) * G u = ((∫ u, θ u * Real.exp (-(u / 2)) : ℝ) : ℂ) * κ₀ := by
    by_cases hex : ∃ θ₀ : ℝ → ℝ, ContDiff ℝ ∞ θ₀ ∧ HasCompactSupport θ₀ ∧ tsupport θ₀ ⊆ Ioi 0 ∧
        ∫ u, θ₀ u * Real.exp (-(u / 2)) ≠ 0
    · obtain ⟨θ₀, h0s, h0c, h0U, h0m⟩ := hex
      set m₀ : ℝ := ∫ u, θ₀ u * Real.exp (-(u / 2))
      refine ⟨(∫ u, ((deriv θ₀ u : ℝ) : ℂ) * G u) / (m₀ : ℂ), fun θ hs hc hU => ?_⟩
      set a : ℝ := (∫ u, θ u * Real.exp (-(u / 2))) / m₀
      set ψ : ℝ → ℝ := fun u => θ u - a * θ₀ u
      have hψs : ContDiff ℝ ∞ ψ := hs.sub (contDiff_const.mul h0s)
      have hψc : HasCompactSupport ψ := hc.sub h0c.mul_left
      have hψU : tsupport ψ ⊆ Ioi 0 :=
        (tsupport_sub _ _).trans (union_subset hU (tsupport_mul_subset_right.trans h0U))
      have hmψ : ∫ u, ψ u * Real.exp (-(u / 2)) = 0 := by
        have e : (fun u => ψ u * Real.exp (-(u / 2))) =
            fun u => θ u * Real.exp (-(u / 2)) - a * (θ₀ u * Real.exp (-(u / 2))) := by
          funext u
          simp only [ψ]
          ring
        rw [e, integral_sub (iM θ hs hc) ((iM θ₀ h0s h0c).const_mul a), integral_const_mul]
        change _ - a * m₀ = 0
        simp only [a]
        rw [div_mul_cancel₀ _ h0m, sub_self]
      have hd : ∀ u, deriv ψ u = deriv θ u - a * deriv θ₀ u := fun u => by
        have h1 : DifferentiableAt ℝ θ u := (hs.differentiable (by simp)).differentiableAt
        have h2 : DifferentiableAt ℝ θ₀ u := (h0s.differentiable (by simp)).differentiableAt
        exact ((h1.hasDerivAt).sub (h2.hasDerivAt.const_mul a)).deriv
      have hℓψ : ∫ u, ((deriv ψ u : ℝ) : ℂ) * G u =
          (∫ u, ((deriv θ u : ℝ) : ℂ) * G u) - (a : ℂ) * ∫ u, ((deriv θ₀ u : ℝ) : ℂ) * G u := by
        have e : (fun u => ((deriv ψ u : ℝ) : ℂ) * G u) =
            fun u => ((deriv θ u : ℝ) : ℂ) * G u - (a : ℂ) * (((deriv θ₀ u : ℝ) : ℂ) * G u) := by
          funext u
          rw [hd]
          push_cast
          ring
        rw [e, integral_sub (iL θ hs hc) ((iL θ₀ h0s h0c).const_mul _), integral_const_mul]
      have h0 := H ψ hψs hψc hψU hmψ
      rw [hℓψ, sub_eq_zero] at h0
      rw [h0]
      have hm0 : (m₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0m
      simp only [a]
      push_cast
      field_simp
    · push Not at hex
      exact ⟨0, fun θ hs hc hU => by rw [mul_zero]; exact H θ hs hc hU (hex θ hs hc hU)⟩
  obtain ⟨κ₀, hκ₀⟩ := hlin
  set H' : ℝ → ℂ := fun u => G u - (2 * κ₀) * ((Real.exp (-(u / 2)) : ℝ) : ℂ)
  have hl : LocallyIntegrable H' (volume.restrict (Ioi 0)) :=
    (hG.sub (Continuous.locallyIntegrable (by fun_prop))).mono_measure Measure.restrict_le_self
  obtain ⟨c, hc⟩ := RH.BerryKeating.Boundary.dbr isOpen_Ioi ordConnected_Ioi hl fun θ hθs hθc hθU => by
    rw [RH.BerryKeating.Boundary.integral_restrict_eq measurableSet_Ioi (G := fun x => deriv θ x • H' x)
      (fun x hx => by rw [deriv_eq_zero_of_notMem hθU hx, zero_smul])]
    simp_rw [Complex.real_smul]
    have e : (fun x => ((deriv θ x : ℝ) : ℂ) * H' x) =
        fun x => ((deriv θ x : ℝ) : ℂ) * G x - (2 * κ₀) * (((deriv θ x : ℝ) : ℂ) * ((Real.exp (-(x / 2)) : ℝ) : ℂ)) := by
      funext x
      simp only [H']
      ring
    rw [e, integral_sub (iL θ hθs hθc) ((iE θ hθs hθc).const_mul _), integral_const_mul, hκ₀ θ hθs hθc hθU,
      integral_deriv_mul_exp hθs hθc]
    ring
  refine ⟨2 * κ₀, c, ?_⟩
  filter_upwards [hc] with u hu
  simp only [H'] at hu
  rw [← hu]
  ring

/-! ## 3. Density in `D₋` -/

theorem memLp_exp_half : MemLp (fun u : ℝ => ((Real.exp (-(u / 2)) : ℝ) : ℂ)) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have e : (fun u : ℝ => ‖((Real.exp (-(u / 2)) : ℝ) : ℂ)‖ ^ 2) = fun u => Real.exp (-1 * u) := by
    funext u
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  exact exp_neg_integrableOn_Ioi 0 one_pos

/-- **The incoming cusp data of mean zero are complete in `D₋`**: `x ∈ D₋` orthogonal to every `inData P` with `P` supported
in `u ≥ 0` and `ĥ_P(1) = 0` is `0`. -/
theorem eq_zero_of_mem_Dm {x : En} (hx : x ∈ Dm)
    (h0 : ∀ P : Profile, (∀ u < 0, P.k u = 0) → hhat P 1 = 0 → ⟪inData P, x⟫_ℂ = 0) : x = 0 := by
  rw [mem_Dm] at hx
  obtain ⟨hD, hE⟩ := hx
  set g := inRep x
  set G : ℝ → ℂ := fun v => (g : ℝ → ℂ) (-v)
  have hGm : MemLp G 2 volume := (Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_neg volume)
  obtain ⟨κ, c, hκc⟩ := ae_eq_exp_add_const (hGm.locallyIntegrable one_le_two) fun θ hs hc hU hmean => by
    have h1 := h0 (ofKap θ hs hc) (ofKap_k_eq_zero hs hc hU)
      (by rw [hhat_ofKap_one, integral_complex_ofReal, hmean, Complex.ofReal_zero])
    rw [inner_inData_ofKap, mul_eq_zero] at h1
    exact h1.resolve_left I_ne_zero
  -- `L²` kills the constant
  have hc0 : c = 0 := by
    have h1 : MemLp (fun u => κ * ((Real.exp (-(u / 2)) : ℝ) : ℂ) + c) 2 (volume.restrict (Ioi 0)) :=
      (hGm.restrict _).ae_eq hκc
    have h2 : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioi 0)) :=
      (h1.sub (memLp_exp_half.const_mul κ)).ae_eq (Eventually.of_forall fun u => by simp)
    rcases (memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 h2 with h | h
    · exact h
    · rw [Measure.restrict_apply_univ, Real.volume_Ioi] at h
      exact absurd h (lt_irrefl _)
  rw [hc0] at hκc
  -- the constraint kills `κ`
  have hκ : κ = 0 := by
    rw [inner_expL] at hE
    have e1 : ∫ v in Ioi (0 : ℝ), ((Real.exp (-v / 2) : ℝ) : ℂ) * G v = 0 := by
      have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun u => ((Real.exp (u / 2) : ℝ) : ℂ) * (g : ℝ → ℂ) u)
      rw [neg_zero, integral_Iic_eq_integral_Iio, hE] at h1
      rw [← h1]
    have e2 : ∫ v in Ioi (0 : ℝ), ((Real.exp (-v / 2) : ℝ) : ℂ) * G v =
        ∫ v in Ioi (0 : ℝ), κ * ((Real.exp (-v) : ℝ) : ℂ) := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      rw [ae_restrict_iff' measurableSet_Ioi] at hκc
      filter_upwards [hκc] with v hv hv0
      rw [hv hv0, add_zero, ← mul_assoc, mul_comm _ κ, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring
    rw [e2, integral_const_mul, integral_complex_ofReal, integral_exp_neg_Ioi_zero, Complex.ofReal_one,
      mul_one] at e1
    exact e1
  rw [hκ] at hκc
  have hpos : ∀ᵐ u ∂(volume : Measure ℝ), u < 0 → (g : ℝ → ℂ) u = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi] at hκc
    filter_upwards [TrackE1.ae_comp_neg hκc] with u hu hneg
    have h1 := hu (show (0 : ℝ) < -u by linarith)
    simp only [G, neg_neg, zero_mul, add_zero] at h1
    exact h1
  have h2 : g = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hpos, mem_DmL2.1 hD, TrackE1.ae_ne_zero] with u h1 h2 h3
    rcases lt_or_gt_of_ne h3 with h | h
    · exact h1 h
    · exact h2 h
  exact inRep.injective (by rw [show inRep x = g from rfl, h2, map_zero])

/-- The incoming cusp data of mean zero: `inData P` with `P` supported in `u ≥ 0` and `ĥ_P(1) = 0`. -/
def inSet : Set En := {x | ∃ P : Profile, (∀ u < 0, P.k u = 0) ∧ hhat P 1 = 0 ∧ x = inData P}

theorem span_inSet_le : Submodule.span ℂ inSet ≤ Dm :=
  Submodule.span_le.2 fun _ ⟨_, hP, h1, he⟩ => he ▸ (inData_mem_Dm_iff hP).2 h1

/-- **`D₋` is the closed span of the incoming cusp data of mean zero.** -/
theorem closure_span_inData : (Submodule.span ℂ inSet).topologicalClosure = Dm :=
  closure_eq_of_orth Dm_closed span_inSet_le fun _ hx h =>
    eq_zero_of_mem_Dm hx fun P hP h1 => h _ (Submodule.subset_span ⟨P, hP, h1, rfl⟩)

/-! ## 4. `D₋ ≠ 0` -/

/-- **Incoming cusp data of a nonzero test function is nonzero.** -/
theorem inData_ne_zero {θ : ℝ → ℝ} (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) {u₀ : ℝ} (h : θ u₀ ≠ 0) :
    inData (ofKap θ hs hc) ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := exists_deriv_ne_zero hs hc h
  have h1 : inRep (inData (ofKap θ hs hc)) = 0 := by rw [h0, map_zero]
  rw [TrackF2.inRep_inData, smul_eq_zero] at h1
  have h2 := h1.resolve_left I_ne_zero
  have h3 : (kapRS (velP (ofKap θ hs hc)) : ℝ → ℂ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [(kapRS (velP (ofKap θ hs hc))).coeFn_toLp 2 volume,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with v hv1 hv2
    rw [← hv1, h2, hv2]
    rfl
  have h4 := congrFun ((Continuous.ae_eq_iff_eq volume (kapRS (velP (ofKap θ hs hc))).continuous
    continuous_const).1 h3) (-u)
  rw [TrackF2.coe_kapRS, kapR, neg_neg, tilt_velP_ofKap, neg_eq_zero, Complex.ofReal_eq_zero] at h4
  exact hu h4

theorem hhat_ofKap_testFn : hhat (ofKap testFn testFn_smooth testFn_compact) 1 = 0 := by
  rw [hhat_ofKap_one, integral_complex_ofReal, integral_testFn_mul_exp, Complex.ofReal_zero]

/-- **The incoming cusp datum of `testFn` lies in `D₋`.** -/
theorem inData_testFn_mem_Dm : inData (ofKap testFn testFn_smooth testFn_compact) ∈ Dm :=
  (inData_mem_Dm_iff (ofKap_k_eq_zero testFn_smooth testFn_compact testFn_tsupport)).2 hhat_ofKap_testFn

/-- **`D₋ ≠ 0`.** -/
theorem Dm_ne_bot : Dm ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2 ⟨_, inData_testFn_mem_Dm,
    inData_ne_zero testFn_smooth testFn_compact (u₀ := 1) (by rw [testFn_one]; norm_num)⟩

end RH.WaveSystem.TrackG2
