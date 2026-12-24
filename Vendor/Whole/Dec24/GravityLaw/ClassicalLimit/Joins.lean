import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Continuation
import Vendor.Whole.Dec22.HartnollAdelic.CycleDilation

/-!
# Joins: the tree's cycles as closed orbits, and the point `s = ½`

* `bkl_cycle_orbit`: the periodic universe `x² = a x + a` of `bkl_cycle` is a primitive closed orbit of the era map's square,
  and its length, computed from the orbit, is the `2 log (x + 1)` of `cycle_dilation`.
* `golden_factor`: the shortest of them, `a = 1`.
* `no_extension_at_half`: no operator-valued function continuous at `s = ½` agrees with `mayerOp` on `Re s > ½`. This
  is a statement on the operator; its determinants are continued in `Meromorphic.lean`.

On the proof path: it puts the tree's classical cycles into the zeta function that the transfer operator's determinants give.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology
open Filter Set RH.BilliardBound

theorem cycle_bounds {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) : (a : ℝ) < x ∧ x < a + 1 := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  constructor <;> nlinarith

theorem gauss_cycle_one {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) : gaussMap x⁻¹ = x - a := by
  obtain ⟨h1, h2⟩ := cycle_bounds ha hx h
  rw [gaussMap, inv_inv, Int.fract_eq_iff]
  exact ⟨by linarith, by linarith, a, by push_cast; ring⟩

theorem gauss_cycle_two {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) : gaussMap (x - a) = x⁻¹ := by
  obtain ⟨h1, h2⟩ := cycle_bounds ha hx h
  have h3 : (0 : ℝ) < x - a := by linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [gaussMap, Int.fract_eq_iff]
  refine ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith), 1, ?_⟩
  field_simp
  push_cast
  nlinarith

/-- **The cycle of `bkl_cycle` as a closed orbit**: `1/x` is a fixed point of the square of the Gauss map in `(0, 1)`. -/
theorem cycle_mem_Per {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) :
    x⁻¹ ∈ Per ∧ per x⁻¹ = 1 := by
  obtain ⟨h1, -⟩ := cycle_bounds ha hx h
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hf : gaussSq x⁻¹ = x⁻¹ := by
    show gaussMap (gaussMap x⁻¹) = x⁻¹
    rw [gauss_cycle_one ha hx h, gauss_cycle_two ha hx h]
  refine ⟨⟨⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, Function.mk_mem_periodicPts one_pos hf⟩, ?_⟩
  exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 hf

/-- **Its length is `2 log (x + 1)`**, the length of the closed geodesic of `cycle_dilation`, obtained from the orbit. -/
theorem bkl_cycle_orbit {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) :
    bkl^[a + 1] x = x ∧ ∃ O : Orb, O = orbOf ⟨x⁻¹, (cycle_mem_Per ha hx h).1⟩ ∧ len O = 2 * Real.log (x + 1) ∧
      ∀ (y : ℝ) (hy : 0 < y), dist (RH.BerryKeating.Modular.iy y hy)
        (RH.BerryKeating.Modular.diagMat (2 * Real.log (x + 1)) • RH.BerryKeating.Modular.iy y hy) = len O := by
  obtain ⟨h1, -⟩ := cycle_bounds ha hx h
  have hl : len (orbOf ⟨x⁻¹, (cycle_mem_Per ha hx h).1⟩) = 2 * Real.log (x + 1) := by
    rw [len_orbOf]
    show 2 * Real.log (mult (2 * per x⁻¹) x⁻¹) = _
    rw [(cycle_mem_Per ha hx h).2, mult, mul_one, Finset.prod_range_succ, Finset.prod_range_one, Function.iterate_zero, id,
      Function.iterate_one, gauss_cycle_one ha hx h, inv_inv]
    congr 2
    have h3 : x - a ≠ 0 := by linarith
    field_simp
    nlinarith
  exact ⟨bkl_cycle ha hx h, _, rfl, hl, fun y hy => by rw [hl]; exact (cycle_dilation hx y hy).2⟩

/-- **The operator does not extend to `s = ½`**: no family of operators continuous there agrees with it on `Re s > ½`. -/
theorem no_extension_at_half : ¬ ∃ F : ℂ → W →L[ℂ] W, ContinuousAt F (1 / 2) ∧ ∀ s : ℂ, 1 / 2 < s.re → F s = mayerOp s := by
  rintro ⟨F, hF, hFs⟩
  have h0 : (0 : ℂ) ∈ disc := by simp [disc]; norm_num
  -- the value `(L_s 1)(0) = ζ(2s)`
  have hval : ∀ s : ℂ, 1 / 2 < s.re → pt (tz 0) (norm_tz_le h0) (F s (e 0)) = riemannZeta (2 * s) := by
    intro s hs
    rw [hFs s hs, ← fn_eq_pt, fn_mayerOp hs (e 0) h0, ← mayer_const_zero hs]
    refine tsum_congr fun n => ?_
    congr 1
    rw [fn, tsum_eq_single 0 fun j hj => by simp [e_apply, hj]]
    simp [e_apply]
  set u : ℕ → ℂ := fun n => ((1 / 2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
  have hu1 : Tendsto u atTop (𝓝 (1 / 2)) := by
    have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    simp only [add_zero] at h2
    push_cast at h2
    exact h2
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hure : ∀ n, 1 / 2 < (u n).re := fun n => by
    simp only [hu, Complex.ofReal_re]; linarith [hpos n]
  have h3 : Tendsto (fun n => pt (tz 0) (norm_tz_le h0) (F (u n) (e 0))) atTop
      (𝓝 (pt (tz 0) (norm_tz_le h0) (F (1 / 2) (e 0)))) := by
    have h4 : ContinuousAt (fun s => pt (tz 0) (norm_tz_le h0) (F s (e 0))) (1 / 2) :=
      (pt (tz 0) (norm_tz_le h0)).continuous.continuousAt.comp (hF.clm_apply continuousAt_const)
    exact h4.tendsto.comp hu1
  have h5 : Tendsto (fun n => 2 * u n) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hu1.const_mul 2, Eventually.of_forall fun n hn => ?_⟩
    have h6 := congrArg Complex.re (show 2 * u n = 1 from hn)
    simp at h6
    linarith [hure n]
  have h7 := riemannZeta_residue_one.comp h5
  have h8 : Tendsto (fun n => 2 * u n - 1) atTop (𝓝 0) := by
    simpa using (hu1.const_mul 2).sub_const 1
  have h9 := h8.mul h3
  rw [zero_mul] at h9
  have h10 := tendsto_nhds_unique h9 (h7.congr fun n => by
    simp only [Function.comp]; rw [hval _ (hure n)])
  exact zero_ne_one h10

end RH.GravityLaw.ClassicalLimit
