import Vendor.Whole.Dec30.WaveSystem.TrackG2.CuspData
import Vendor.Nov02.BKBoundary

/-!
# Wave system, layer L5, Track G2, module 4: outgoing cusp data are dense in `D₊`

**Hits used by name** (found-table in module 1).
* `Vendor/Nov02/BKBoundary.lean`: **`RH.BerryKeating.Boundary.dbr`** (du Bois-Reymond: on an open interval a locally
  integrable function with zero weak derivative is a.e. constant), `integral_restrict_eq`.
* Track F2: `outData`, `outRep`, `velP`, `kapS`, `coe_kapS`, **`outRep_outData`**. Track B: `mem_DmL2_orth_iff`.
  Track E1: `ae_ne_zero`. Track D2: **`hhat_deriv`**.
* Modules 1–3: `Dp`, `mem_Dp`, `Dp_closed`, `outData_mem_Dp`, **`ofKap`**, `ofKap_k_eq_zero`, **`tilt_velP_ofKap`**,
  **`inner_outData_ofKap`**, `hasDerivAt_ofReal_comp`.
* Mathlib: `Submodule.orthogonal_orthogonal_eq_closure`, `Submodule.topologicalClosure_minimal`, `memLp_const_iff`,
  `ContDiffBump`, `is_const_of_deriv_eq_zero`, `Continuous.ae_eq_iff_eq`, `tsupport_deriv_subset`.

## Here

* `closure_eq_of_orth`: in a Hilbert space, a subspace `M` of a closed `D` with `D ∩ Mᗮ = 0` has closure `D`.
* **`ae_zero_of_weak_deriv`**: an `L²(ℝ)` function `G` with `∫ θ′ G = 0` for every real test function `θ` supported in
  `(0, ∞)` vanishes a.e. on `(0, ∞)`: by `dbr` it is a constant there, and a nonzero constant is not in `L²(0, ∞)`.
* **`eq_zero_of_mem_Dp`**: `x ∈ D₊` orthogonal to every outgoing cusp datum `outData P` (`P` supported in `u ≥ 0`) is `0`.
  In the outgoing representation the data are `i θ′` (`θ = κ_P` any test function on `(0, ∞)`), so this is the statement
  that the derivatives of test functions are dense in `L²(0, ∞)`.
* **`closure_span_outData`**: the closed span of the outgoing cusp data **is** `D₊`.
* `bump` (the `ContDiffBump` at `1`, radii `¼`, `½`), **`testFn = β′ − β/2`**: a test function on `(0, ∞)` with
  `testFn 1 = −½` and **`integral_testFn_mul_exp`**: `∫ testFn(u) e^{−u/2} du = 0` (used for `D₋` in module 5).
* `exists_deriv_ne_zero`, **`outData_ne_zero`**, **`Dp_ne_bot`**: `D₊ ≠ 0`.

## What is not here

The incoming side (module 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG2

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

open RH.WaveSystem.TrackB (L2R transl DmL2 mem_DmL2_orth_iff)
open RH.WaveSystem.TrackF2 (En wave inRep outRep scat outData inData velP kapS kapRS kapR)
open RH.WaveSystem (Profile hhat)

/-! ## 1. Orthogonal density -/

/-- In a Hilbert space, a subspace `M ≤ D` of a closed subspace `D` with `D ∩ Mᗮ = 0` is dense in `D`. -/
theorem closure_eq_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M D : Submodule ℂ E} (hD : IsClosed (D : Set E)) (hMD : M ≤ D)
    (h : ∀ x ∈ D, (∀ m ∈ M, ⟪m, x⟫_ℂ = 0) → x = 0) : M.topologicalClosure = D := by
  refine le_antisymm (M.topologicalClosure_minimal hMD hD) fun x hx => ?_
  have : CompleteSpace D := hD.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro y hy
  have hq : y - D.starProjection y ∈ Dᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have hpM : D.starProjection y ∈ Mᗮ := by
    have h1 := Submodule.sub_mem _ hy (Submodule.orthogonal_le hMD hq)
    rwa [sub_sub_cancel] at h1
  have hp0 : D.starProjection y = 0 :=
    h _ (Submodule.starProjection_apply_mem _ y) fun m hm => Submodule.inner_right_of_mem_orthogonal hm hpM
  rw [hp0, sub_zero] at hq
  exact Submodule.inner_left_of_mem_orthogonal hx hq

/-! ## 2. Zero weak derivative on `(0, ∞)` and `L²` -/

theorem deriv_eq_zero_of_notMem {θ : ℝ → ℝ} (hU : tsupport θ ⊆ Ioi 0) {u : ℝ} (hu : u ∉ Ioi (0 : ℝ)) :
    deriv θ u = 0 :=
  image_eq_zero_of_notMem_tsupport fun hh => hu (hU (tsupport_deriv_subset hh))

/-- **An `L²` function with zero weak derivative on `(0, ∞)` vanishes there** (`dbr`, then `L²` kills the constant). -/
theorem ae_zero_of_weak_deriv {G : ℝ → ℂ} (hG : MemLp G 2 volume)
    (h0 : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioi 0 →
      ∫ u, ((deriv θ u : ℝ) : ℂ) * G u = 0) :
    ∀ᵐ u ∂(volume : Measure ℝ), 0 < u → G u = 0 := by
  have hl : LocallyIntegrable G (volume.restrict (Ioi 0)) := (hG.restrict _).locallyIntegrable one_le_two
  obtain ⟨c, hc⟩ := RH.BerryKeating.Boundary.dbr isOpen_Ioi ordConnected_Ioi hl fun θ hθs hθc hθU => by
    rw [RH.BerryKeating.Boundary.integral_restrict_eq measurableSet_Ioi (G := fun x => deriv θ x • G x)
      (fun x hx => by rw [deriv_eq_zero_of_notMem hθU hx, zero_smul])]
    simp_rw [Complex.real_smul]
    exact h0 θ hθs hθc hθU
  have hc0 : c = 0 := by
    have hm : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioi 0)) := (hG.restrict _).ae_eq hc
    rcases (memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 hm with h | h
    · exact h
    · rw [Measure.restrict_apply_univ, Real.volume_Ioi] at h
      exact absurd h (lt_irrefl _)
  rw [hc0, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hc
  filter_upwards [hc] with u hu hpos using hu hpos

/-! ## 3. Density in `D₊` -/

/-- **The outgoing cusp data are complete in `D₊`**: `x ∈ D₊` orthogonal to every `outData P` with `P` supported in
`u ≥ 0` is `0`. -/
theorem eq_zero_of_mem_Dp {x : En} (hx : x ∈ Dp)
    (h0 : ∀ P : Profile, (∀ u < 0, P.k u = 0) → ⟪outData P, x⟫_ℂ = 0) : x = 0 := by
  have hpos := ae_zero_of_weak_deriv (Lp.memLp (outRep x)) fun θ hθs hθc hθU => by
    have h1 := h0 (ofKap θ hθs hθc) (ofKap_k_eq_zero hθs hθc hθU)
    rw [inner_outData_ofKap, mul_eq_zero] at h1
    exact h1.resolve_left (neg_ne_zero.mpr I_ne_zero)
  have hneg := mem_DmL2_orth_iff.1 (mem_Dp.1 hx)
  have h2 : outRep x = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hpos, hneg, TrackE1.ae_ne_zero] with u h1 h2 h3
    rcases lt_or_gt_of_ne h3 with h | h
    · exact h2 h
    · exact h1 h
  exact outRep.injective (by rw [h2, map_zero])

/-- The outgoing cusp data: `outData P` with `P` supported in `u ≥ 0`. -/
def outSet : Set En := {x | ∃ P : Profile, (∀ u < 0, P.k u = 0) ∧ x = outData P}

theorem span_outSet_le : Submodule.span ℂ outSet ≤ Dp :=
  Submodule.span_le.2 fun _ ⟨_, hP, he⟩ => he ▸ outData_mem_Dp hP

/-- **`D₊` is the closed span of the outgoing cusp data.** -/
theorem closure_span_outData : (Submodule.span ℂ outSet).topologicalClosure = Dp :=
  closure_eq_of_orth Dp_closed span_outSet_le fun _ hx h =>
    eq_zero_of_mem_Dp hx fun P hP => h _ (Submodule.subset_span ⟨P, hP, rfl⟩)

/-! ## 4. A test function, and `D₊ ≠ 0` -/

/-- The bump at `1`: `1` on `[¾, 5/4]`, supported in `[½, 3/2]`. -/
def bump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- **`testFn = β′ − β/2`**, a test function supported in `(0, ∞)`. -/
def testFn (u : ℝ) : ℝ := deriv bump u - 1 / 2 * bump u

theorem testFn_smooth : ContDiff ℝ ∞ testFn :=
  (contDiff_infty_iff_deriv.mp bump.contDiff).2.sub (contDiff_const.mul bump.contDiff)

theorem testFn_compact : HasCompactSupport testFn :=
  bump.hasCompactSupport.deriv.sub bump.hasCompactSupport.mul_left

theorem tsupport_bump : tsupport (bump : ℝ → ℝ) ⊆ Ioi 0 := by
  rw [bump.tsupport_eq]
  intro u hu
  have h1 : dist u 1 ≤ 1 / 2 := hu
  rw [Real.dist_eq] at h1
  have := (abs_le.mp h1).1
  show (0 : ℝ) < u
  linarith

theorem testFn_tsupport : tsupport testFn ⊆ Ioi 0 :=
  (tsupport_sub _ _).trans
    (union_subset (tsupport_deriv_subset.trans tsupport_bump) (tsupport_mul_subset_right.trans tsupport_bump))

theorem testFn_one : testFn 1 = -1 / 2 := by
  have h1 : (bump : ℝ → ℝ) =ᶠ[𝓝 1] fun _ => 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (1 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
    exact bump.one_of_mem_closedBall hu
  rw [testFn, h1.deriv_eq, deriv_const, bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
  norm_num

/-- **`∫ testFn(u) e^{−u/2} du = 0`**: `∫ β′ e^{−u/2} = ½ ∫ β e^{−u/2}` (`hhat_deriv` at `s = ½`). -/
theorem integral_testFn_mul_exp : ∫ u, testFn u * Real.exp (-(u / 2)) = 0 := by
  set b : ℝ → ℂ := fun u => ((bump u : ℝ) : ℂ)
  have hb : ContDiff ℝ 1 b := (Complex.ofRealCLM.contDiff.comp bump.contDiff).of_le (by exact_mod_cast le_top)
  have hbc : HasCompactSupport b := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have d := TrackD2.hhat_deriv hb hbc (1 / 2)
  have hd : ∀ u, deriv b u = ((deriv bump u : ℝ) : ℂ) := fun u =>
    (hasDerivAt_ofReal_comp bump.contDiff u).deriv
  have he : ∀ u : ℝ, cexp (-((1 / 2 : ℂ) * u)) = ((Real.exp (-(u / 2)) : ℝ) : ℂ) := fun u => by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp only [hd, he] at d
  have i1 : Integrable fun u : ℝ => ((deriv bump u : ℝ) : ℂ) * ((Real.exp (-(u / 2)) : ℝ) : ℂ) :=
    ((Complex.continuous_ofReal.comp ((bump.contDiff (n := 1)).continuous_deriv le_rfl)).mul
      (by fun_prop)).integrable_of_hasCompactSupport (bump.hasCompactSupport.deriv.comp_left Complex.ofReal_zero).mul_right
  have i2 : Integrable fun u : ℝ => b u * ((Real.exp (-(u / 2)) : ℝ) : ℂ) :=
    ((Complex.continuous_ofReal.comp bump.continuous).mul (by fun_prop)).integrable_of_hasCompactSupport
      hbc.mul_right
  have key : ((∫ u, testFn u * Real.exp (-(u / 2)) : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal]
    have e : (fun u : ℝ => (((testFn u * Real.exp (-(u / 2))) : ℝ) : ℂ)) = fun u =>
        ((deriv bump u : ℝ) : ℂ) * ((Real.exp (-(u / 2)) : ℝ) : ℂ) - (1 / 2 : ℂ) * (b u * ((Real.exp (-(u / 2)) : ℝ) : ℂ)) := by
      funext u
      simp only [testFn, b]
      push_cast
      ring
    rw [e, integral_sub i1 (i2.const_mul _), integral_const_mul, d, sub_self]
  exact_mod_cast key

/-- A test function that is not identically zero has `θ′` not identically zero. -/
theorem exists_deriv_ne_zero {θ : ℝ → ℝ} (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) {u₀ : ℝ} (h : θ u₀ ≠ 0) :
    ∃ u, deriv θ u ≠ 0 := by
  by_contra hno
  push Not at hno
  have hconst := is_const_of_deriv_eq_zero (hs.differentiable (by simp)) hno
  obtain ⟨b, hb⟩ := hc.isCompact.bddAbove
  have h1 : θ (b + 1) = 0 := image_eq_zero_of_notMem_tsupport fun hh => by linarith [hb hh]
  exact h (by rw [hconst u₀ (b + 1), h1])

/-- **Outgoing cusp data of a nonzero test function is nonzero.** -/
theorem outData_ne_zero {θ : ℝ → ℝ} (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) {u₀ : ℝ} (h : θ u₀ ≠ 0) :
    outData (ofKap θ hs hc) ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := exists_deriv_ne_zero hs hc h
  have h1 : outRep (outData (ofKap θ hs hc)) = 0 := by rw [h0, map_zero]
  rw [TrackF2.outRep_outData, smul_eq_zero] at h1
  have h2 := h1.resolve_left (neg_ne_zero.mpr I_ne_zero)
  have h3 : (kapS (velP (ofKap θ hs hc)) : ℝ → ℂ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [(kapS (velP (ofKap θ hs hc))).coeFn_toLp 2 volume,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with v hv1 hv2
    rw [← hv1, h2, hv2]
    rfl
  have h4 := congrFun ((Continuous.ae_eq_iff_eq volume (kapS (velP (ofKap θ hs hc))).continuous
    continuous_const).1 h3) u
  rw [TrackF2.coe_kapS, tilt_velP_ofKap, neg_eq_zero, Complex.ofReal_eq_zero] at h4
  exact hu h4

/-- **`D₊ ≠ 0`.** -/
theorem Dp_ne_bot : Dp ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2 ⟨_, outData_mem_Dp (ofKap_k_eq_zero testFn_smooth testFn_compact testFn_tsupport),
    outData_ne_zero testFn_smooth testFn_compact (u₀ := 1) (by rw [testFn_one]; norm_num)⟩

end RH.WaveSystem.TrackG2
