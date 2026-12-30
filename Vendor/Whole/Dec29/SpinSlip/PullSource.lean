import Vendor.Whole.Dec29.SpinSlip.GravityPull
import Vendor.Whole.Dec28.RadiationEntropy.LightModes
import Vendor.Whole.Dec23.QueensKerr.QueensKerr
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Dec18.TurokCmHartnollMp.HartnollTurok
import Vendor.Whole.Dec26.DiracTwistor.TaubNUT

/-!
# What sets how hard gravity pulls on light: the dimension light sees, and in the tree's gravity the number of kinds of light

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "Gravity's pull", "Search the tree's gravity for what sets how hard it pulls on light".

`GravityPull.lean` puts in a pull on `1/α` in proportion to itself, `u' = −c + F u`, and its strength `F`. Here the form is proved, and the strength is traced to what the tree has.

**What the tree had**, used here by name.
* Light and scale: in four dimensions the scale of space drops out of Maxwell's equations (`RH.RadiationEntropy.conformal_four`, `Dec28/RadiationEntropy/LightModes.lean`).
* The ladder of holes: on the rung `D` the Polyakov loop's mass is `√(D − 1)(4 − D)/2` (`RH.HawkingPage.polyakovMass_rung`), and the hole's horizon has the curvature `4(D − 4)/((D − 1)D²)` at its pole (`RH.QueensKerr.horizonPoleCurvature_rung`).
* Boyle, Turok and Vaibhav's fixed point of gravity (arXiv:2509.09346): `RH.HartnollTurok.btv_fixed_ray`, the fields for which the vacuum's energy and the other terms do not run: `n½ = 4n₁`, `n₀′ = 3n₁`, `n₀ = 0`, for `n₁` kinds of light, `n½` Weyl spinors, `n₀` common scalars and `n₀′` four-derivative ones.
* A vacuum with light in it made of space alone: `RH.DiracTwistor.taubNUT`.
* Tom's notes of 2026-05-31 already have the dimension falling at short distances as what gravity does (`RH_PICTURE_LOCKED`, section 5b, after Carlip, arXiv:1705.05417).

**1. The pull is a dimension.**
* **`cost_shrink`**: shrink one and the same field of light by the factor `s`, so that its phases stay as they are (`same_phase`): in `D` dimensions it costs `s^(4 − D)` times as much. **`dimension_pull`**: so `1/α` obeys `u' = (4 − D) u`. That gravity pulls in proportion is no longer put in, and the pull is `4 − D`: what light lacks of four dimensions.
  `metric_weight`: the same from the metric.
* **`rest_in_dimension`**, **`dimension_for`**: with seas of the rate `c`, `1/α` rests at `c/(4 − D)`, and each value belongs to one `D`. `four_breaks`: from four dimensions up there is no rest. `whole_too_much`: a whole dimension lost leaves `1/α ≤ c`, about one.
* **`pull_on_rung`**, **`pull_signs`**: on the ladder `4 − D` is the loop's mass and the bend of the horizon, up to positive factors. Light is pulled on just the rungs where the horizon curves inwards at its pole, which is where the hole spins faster than `a/M = √3/2`; at `D = 4`, light's own rung, all three are zero.

**2. How large it is.**
* **`newton_limit`**: Newton's constant as a pure number, `k² G`, goes to `12π/N` at short distances, `N = n½ − 4n₁ + n₀′`, whatever it is at rest. **`newton_of_lights`**: on the fixed ray that is **`4π/n₁`**: the strength of gravity is set by the number of kinds of light.
* **`count_selects`**: with a pull `κ k² G` there is one start, and only one, from which light neither breaks nor dies. **`soft_need`**: how gravity comes on changes it by no more than the factor `2^(f/2)`.
* **`pull_of_lights`**: with the published `κ = 1/2π`, the pull on the fixed ray is **`2/n₁`**. Light sees `4 − 2/n₁` dimensions, and `1/α` rests at `c n₁/2`.
* `circle_shrinks`: light made of a circle of space, in `taubNUT`, is pulled the wrong way: the circle closes towards the centre, and the light is stronger there.

**In numbers, outside Lean.** The standard model has twelve kinds of light, so the pull is `1/6 = 0.167` and light sees `3.83` dimensions. Hypercharge has `c = 41/12π = 1.09` and rests at `1/α_Y = 6.5` at Planck's scale. Measured and run up there it is `55.5`, which needs the pull `0.0196`, `3.980` dimensions, or `102` kinds of light (`lights_needed`).
**The pull is eight and a half times too hard.** It does not give nature's value. As a bound it is kept: at the mass of the Z the charge may be at most `1.41` times the measured one. Eichhorn and Versteegen find `1.35` with a gravity of their own.

**What it teaches.** Two questions have become one. How hard gravity pulls on light is how far below four the dimension is that light sees; and that is set by how much there is for gravity to act on. The more kinds of light, the weaker gravity is at short distances, and the weaker each of them.

**Put in:** the running of `1/G` (their equation 13); `κ = 1/2π` (arXiv:1709.07252, equation 4.6, at no cosmological constant, which is what the ray has); that light at short distances sees a dimension that need not be whole; that the ladder's `D` is that dimension.
**What is weak.** `κ` depends on the way of calculating: in some ways it is zero, and with much matter its authors call the uncertainty large (arXiv:2508.03563). The two papers treat gravity differently, the first as a background and the second as quantum, with the same kind of cut. And the standard model lies on the ray only with thirty-six four-derivative scalars that nobody has seen, and with no elementary Higgs field.

**Triviality check.** `cost_shrink` is a change of variables. `pull_on_rung` puts two proved formulas beside `4 − D`; that both have that factor is what it says, the other factors are theirs. `pull_of_lights` is two published formulas and one theorem of the tree multiplied out; that `π` drops out and only `n₁` is left is the content.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology RH.RunningElectron

/-! ## Light in `D` dimensions -/

section Dimension

variable {D : ℕ}

/-- A field of light in `D` dimensions, its potential. -/
abbrev Pot (D : ℕ) := (Fin D → ℝ) → (Fin D → ℝ)

/-- The field strength `∂ᵢ Aⱼ − ∂ⱼ Aᵢ`. -/
def strengthF (A : Pot D) (x : Fin D → ℝ) (i j : Fin D) : ℝ := fderiv ℝ A x (Pi.single i 1) j - fderiv ℝ A x (Pi.single j 1) i

/-- What the field costs, for one unit of strength: the sum of the squares of the field strength over all of space. -/
def cost (A : Pot D) : ℝ := ∫ x, ∑ i, ∑ j, strengthF A x i j ^ 2

/-- The same field shrunk by the factor `s`. -/
def shrink (s : ℝ) (A : Pot D) : Pot D := fun x => s • A (s • x)

/-- **It is the same field**: along a path that is shrunk with it the phase is the same at every step. -/
theorem same_phase {s : ℝ} (hs : s ≠ 0) (A : Pot D) (x v : Fin D → ℝ) : ∑ i, shrink s A (s⁻¹ • x) i * (s⁻¹ • v) i = ∑ i, A x i * v i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [shrink, smul_inv_smul₀ hs, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem strength_shrink (s : ℝ) (A : Pot D) (x : Fin D → ℝ) (i j : Fin D) : strengthF (shrink s A) x i j = s ^ 2 * strengthF A (s • x) i j := by
  have h : fderiv ℝ (shrink s A) x = s • s • fderiv ℝ A (s • x) := by
    have e : shrink s A = s • fun x => A (s • x) := rfl
    rw [e, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul]
  simp only [strengthF, h, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Shrunk by `s`, the same field costs `s^(4 − D)` times as much**, in `D` dimensions. -/
theorem cost_shrink {s : ℝ} (hs : 0 < s) (A : Pot D) : cost (shrink s A) = s ^ (4 - (D : ℝ)) * cost A := by
  have h1 : cost (shrink s A) = ∫ x, s ^ 4 * (fun y => ∑ i, ∑ j, strengthF A y i j ^ 2) (s • x) := by
    unfold cost
    congr 1; funext x
    simp only [strength_shrink, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin D → ℝ)) (fun y => ∑ i, ∑ j, strengthF A y i j ^ 2) s (hR := hs.le)
  rw [Module.finrank_fin_fun, smul_eq_mul] at h2
  rw [h1, integral_const_mul, h2, ← mul_assoc]
  change _ = _ * ∫ x, ∑ i, ∑ j, strengthF A x i j ^ 2
  congr 1
  rw [rpow_sub hs, rpow_natCast, div_eq_mul_inv]
  congr 1
  exact_mod_cast (rpow_natCast s 4).symm

/-- How hard light is pulled in `D` dimensions. `D` may be any real number: the dimension light sees need not be whole. -/
def pullOf (D : ℝ) : ℝ := 4 - D

/-- **The pull is not put in: it is the dimension.** Let `1/α` be read from what one and the same field costs as it is shrunk, `t` the logarithm of the factor. Then it obeys gravity's law `u' = F u`, in proportion to itself, with `F = 4 − D`; and in four dimensions, and only there, there is no pull. -/
theorem dimension_pull (A : Pot D) (u₀ t : ℝ) : HasDerivAt (fun t => u₀ * cost (shrink (exp t) A)) (pullOf D * (u₀ * cost (shrink (exp t) A))) t ∧ (pullOf D = 0 ↔ D = 4) := by
  constructor
  · have e : (fun t => u₀ * cost (shrink (exp t) A)) = fun t => u₀ * (exp (t * (4 - (D : ℝ))) * cost A) := funext fun t => by
      rw [cost_shrink (exp_pos t), ← exp_mul]
    rw [e, show u₀ * cost (shrink (exp t) A) = u₀ * (exp (t * (4 - (D : ℝ))) * cost A) from congrFun e t]
    refine ((((hasDerivAt_id' t).mul_const (4 - (D : ℝ))).exp.mul_const (cost A)).const_mul u₀).congr_deriv ?_
    rw [pullOf]; ring
  · rw [pullOf, sub_eq_zero]
    exact ⟨fun h => by exact_mod_cast h.symm, fun h => by rw [h]; norm_num⟩

/-- **The same from the metric**: in the metric `φ² δ` of `D` dimensions Maxwell's action has the weight `φ^(D − 4)`. For `D = 4` this is the tree's `conformal_four`. -/
theorem metric_weight {φ : ℝ} (h : 0 < φ) : √((φ ^ 2 • (1 : Matrix (Fin D) (Fin D) ℝ)).det) * (φ ^ 2)⁻¹ * (φ ^ 2)⁻¹ = φ ^ (-pullOf D) := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul, mul_comm 2 D, pow_mul, Real.sqrt_sq (by positivity), pullOf, neg_sub, rpow_sub h, rpow_natCast]
  rw [show φ ^ (4 : ℝ) = φ ^ (4 : ℕ) by exact_mod_cast rpow_natCast φ 4]
  field_simp

end Dimension

/-! ## The dimension that a strength needs -/

/-- **Below four dimensions the seas and the pull balance at `c/(4 − D)`**: the start `one_value` singles out. -/
theorem rest_in_dimension {c D : ℝ} (hD : D < 4) : Tendsto (need (fun _ => c) fun _ => pullOf D) atTop (𝓝 (c / pullOf D)) := by
  have hf : 0 < pullOf D := by rw [pullOf]; linarith
  have h := sharp_need c hf le_rfl
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [lift, intervalIntegral.integral_const, smul_eq_mul, sub_zero, max_eq_right hs.1, mul_comm s]

/-- **Each strength belongs to one dimension**: `D = 4 − c/a`. -/
theorem dimension_for {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : ∃! D, D < 4 ∧ c / pullOf D = a := by
  refine ⟨4 - c / a, ⟨by linarith [div_pos hc ha], ?_⟩, ?_⟩
  · rw [pullOf, sub_sub_cancel, div_div_cancel₀ hc.ne']
  · rintro D ⟨hD, e⟩
    have h : 0 < pullOf D := by rw [pullOf]; linarith
    have : pullOf D = c / a := by rw [← e, div_div_cancel₀ hc.ne']
    rw [pullOf] at this; linarith

/-- **A whole dimension is far too much**: where light sees three dimensions or fewer, `1/α` rests at no more than the seas' rate `c`. -/
theorem whole_too_much {c : ℝ} (hc : 0 < c) {D : ℕ} (hD : D < 4) : c / pullOf D ≤ c := by
  have h : (1 : ℝ) ≤ pullOf D := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast (by omega : D ≤ 3)
    rw [pullOf]; linarith
  exact div_le_self hc.le h

/-- **In four dimensions or more every start breaks.** -/
theorem four_breaks {c D : ℝ} (hc : 0 < c) (hD : 4 ≤ D) {u₀ : ℝ} (hu : 0 < u₀) : ∃ t > 0, held (fun _ => c) (fun _ => pullOf D) u₀ t = 0 := by
  have hn : ∀ t, 0 ≤ t → c * t ≤ need (fun _ => c) (fun _ => pullOf D) t := fun t ht => by
    have h1 : ∫ _ in (0 : ℝ)..t, c ≤ ∫ s in (0 : ℝ)..t, c * exp (-lift (fun _ => pullOf D) s) := by
      refine intervalIntegral.integral_mono_on ht intervalIntegrable_const ((want_cont continuous_const continuous_const).intervalIntegrable _ _) fun s hs => ?_
      have h2 : 0 ≤ -lift (fun _ => pullOf D) s := by
        rw [lift, intervalIntegral.integral_const, smul_eq_mul, sub_zero, pullOf]; nlinarith [hs.1]
      exact le_mul_of_one_le_right hc.le (one_le_exp h2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    rw [need]; linarith
  have hT : 0 < u₀ / c := div_pos hu hc
  have h1 := hn _ hT.le
  rw [mul_div_cancel₀ _ hc.ne'] at h1
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hT.le (need_cont continuous_const continuous_const).continuousOn
    (show u₀ ∈ Icc (need (fun _ => c) (fun _ => pullOf D) 0) (need (fun _ => c) (fun _ => pullOf D) (u₀ / c)) from ⟨by rw [need_zero]; exact hu.le, h1⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 fun h => ?_, by rw [held, e, sub_self, mul_zero]⟩
  rw [← h, need_zero] at e; exact hu.ne e

/-! ## The pull on the tree's ladder -/

/-- **On the rungs the pull is the loop's mass and the bend of the horizon.** The rung `D` of the ladder has a hole of its own; with `4 − D` read as the pull, the mass of the Polyakov loop is `√(D − 1)/2` times it, and the curvature of the hole's horizon at its pole is `−4/((D − 1)D²)` times it. -/
theorem pull_on_rung {D : ℝ} (hD : 2 < D) :
    1 - RH.HawkingPage.z (RH.HawkingPage.yRung D) = √(D - 1) / 2 * pullOf D ∧
      RH.QueensKerr.horizonPoleCurvature (D / 4) (√(D - 1) / 2) = -(4 / ((D - 1) * D ^ 2) * pullOf D) := by
  constructor
  · rw [RH.HawkingPage.polyakovMass_rung hD, pullOf]; ring
  · rw [RH.QueensKerr.horizonPoleCurvature_rung hD, pullOf]; ring

/-- **Three signs that are one**: light is pulled, the horizon bends inwards at its pole, the loop has a mass. -/
theorem pull_signs {D : ℝ} (hD : 2 < D) :
    (0 < pullOf D ↔ RH.QueensKerr.horizonPoleCurvature (D / 4) (√(D - 1) / 2) < 0) ∧ (0 < pullOf D ↔ RH.HawkingPage.z (RH.HawkingPage.yRung D) < 1) := by
  obtain ⟨h1, h2⟩ := pull_on_rung hD
  have p1 : 0 < √(D - 1) / 2 := by have := Real.sqrt_pos.2 (show 0 < D - 1 by linarith); positivity
  have p2 : 0 < 4 / ((D - 1) * D ^ 2) := div_pos four_pos (mul_pos (by linarith) (by positivity))
  constructor
  · rw [h2, neg_lt_zero, mul_pos_iff_of_pos_left p2]
  · rw [← sub_pos (b := RH.HawkingPage.z _), h1, mul_pos_iff_of_pos_left p1]

/-! ## Gravity's strength is set by the count of the fields -/

/-- `1/G` at the energy `k`: Newton's constant at rest and what the fields add, `N = n½ − 4n₁ + n₀′` (Boyle, Turok, Vaibhav, arXiv:2509.09346, eq. 13; put in). -/
def invNewton (N G₀ k : ℝ) : ℝ := 1 / G₀ + N * k ^ 2 / (12 * π)

/-- Gravity's strength at the energy `k`, as a pure number, `k² G`. -/
def newton (N G₀ k : ℝ) : ℝ := k ^ 2 / invNewton N G₀ k

/-- The energy at which gravity's strength is half of what it will be, squared. -/
def onset (N G₀ : ℝ) : ℝ := 12 * π / (N * G₀)

variable {N G₀ : ℝ}

theorem onset_pos (hN : 0 < N) (hG : 0 < G₀) : 0 < onset N G₀ := by unfold onset; positivity

theorem newton_eq (hN : 0 < N) (hG : 0 < G₀) (k : ℝ) : newton N G₀ k = 12 * π / N * (k ^ 2 / (k ^ 2 + onset N G₀)) := by
  have := pi_pos.ne'
  have h : 0 < k ^ 2 + onset N G₀ := by have := onset_pos hN hG; positivity
  have h2 : invNewton N G₀ k = N / (12 * π) * (k ^ 2 + onset N G₀) := by unfold invNewton onset; field_simp; ring
  rw [newton, h2]; field_simp

/-- **At short distances gravity's strength is `12π/N`, whatever Newton's constant is at rest.** -/
theorem newton_limit (hN : 0 < N) (hG : 0 < G₀) : Tendsto (newton N G₀) atTop (𝓝 (12 * π / N)) := by
  have ho := onset_pos hN hG
  have h1 : Tendsto (fun k : ℝ => 1 - onset N G₀ / (k ^ 2 + onset N G₀)) atTop (𝓝 (1 - 0)) :=
    ((tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop _ (tendsto_pow_atTop two_ne_zero)))).const_sub 1
  have h2 := h1.const_mul (12 * π / N)
  rw [sub_zero, mul_one] at h2
  refine h2.congr fun k => ?_
  have h : k ^ 2 + onset N G₀ ≠ 0 := by positivity
  rw [newton_eq hN hG]; congr 1; field_simp; ring

/-- **On the fixed ray it is `4π` over the number of kinds of light.** Where the tree's `btv_fixed_ray` has no running of the other terms, `n½ = 4n₁`, `n₀′ = 3n₁`, the count is `N = 3n₁`; with the twelve of the standard model gravity's strength is `π/3`. -/
theorem newton_of_lights {n1 nh n0 n0' : ℚ} (h1 : n0 - 2 * nh + 2 * n1 + 2 * n0' = 0) (h2 : 3 / 2 * n0 + 9 / 2 * nh + 18 * n1 - 12 * n0' = 0)
    (h3 : -(1 / 2) * n0 - 11 / 4 * nh - 31 * n1 + 14 * n0' = 0) (hn : 0 < n1) :
    12 * π / ((nh - 4 * n1 + n0' : ℚ) : ℝ) = 4 * π / n1 ∧ (n1 = 12 → 12 * π / ((nh - 4 * n1 + n0' : ℚ) : ℝ) = π / 3) := by
  obtain ⟨a, b, -⟩ := (RH.HartnollTurok.btv_fixed_ray n1 nh n0 n0').1 ⟨h1, h2, h3⟩
  have hn' : (0 : ℝ) < n1 := by exact_mod_cast hn
  have e : 12 * π / ((nh - 4 * n1 + n0' : ℚ) : ℝ) = 4 * π / n1 := by
    rw [a, b]; push_cast; field_simp; ring
  refine ⟨e, fun h => ?_⟩
  rw [e, h]; push_cast; ring

/-! ## The pull that follows -/

/-- Gravity's pull on light when light feels gravity's strength `κ` times: `t` is the logarithm of the energy. -/
def pullAt (κ N G₀ t : ℝ) : ℝ := κ * newton N G₀ (exp t)

theorem pullAt_eq (hN : 0 < N) (hG : 0 < G₀) (κ t : ℝ) : pullAt κ N G₀ t = κ * (12 * π / N) * (exp t ^ 2 / (exp t ^ 2 + onset N G₀)) := by
  rw [pullAt, newton_eq hN hG]; ring

theorem pullAt_cont (hN : 0 < N) (hG : 0 < G₀) (κ : ℝ) : Continuous (pullAt κ N G₀) := by
  have ho := onset_pos hN hG
  rw [show pullAt κ N G₀ = fun t => κ * (12 * π / N) * (exp t ^ 2 / (exp t ^ 2 + onset N G₀)) from funext (pullAt_eq hN hG κ)]
  exact continuous_const.mul ((Real.continuous_exp.pow 2).div (by fun_prop) fun t => by positivity)

/-- **So the count of the fields gives light its one point of rest**: any seas, Newton's constant at rest any positive number, and gravity's strength running with the fields. There is one start, and only one, from which light neither breaks nor dies, and far up the pull is `κ · 12π/N`. -/
theorem count_selects {c : ℝ → ℝ} {C κ : ℝ} (hc : Continuous c) (hp : ∀ t, 0 < c t) (hC : ∀ t, c t ≤ C) (hκ : 0 < κ) (hN : 0 < N) (hG : 0 < G₀) :
    (∃! u₀, 0 < u₀ ∧ ∃ B, ∀ t, 0 ≤ t → 0 < held c (pullAt κ N G₀) u₀ t ∧ held c (pullAt κ N G₀) u₀ t ≤ B) ∧ Tendsto (pullAt κ N G₀) atTop (𝓝 (κ * (12 * π / N))) := by
  have hl : Tendsto (pullAt κ N G₀) atTop (𝓝 (κ * (12 * π / N))) := ((newton_limit hN hG).comp tendsto_exp_atTop).const_mul κ
  refine ⟨?_, hl⟩
  have hf : 0 < κ * (12 * π / N) := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds (half_lt_self hf)))
  exact gravity_selects hc (pullAt_cont hN hG κ) hp (half_pos hf) hC fun t ht => (hT t ht).le

theorem pullAt_lift (hN : 0 < N) (hG : 0 < G₀) (κ t : ℝ) : lift (pullAt κ N G₀) t = κ * (12 * π / N) * ((log (exp t ^ 2 + onset N G₀) - log (1 + onset N G₀)) / 2) := by
  have ho := onset_pos hN hG
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => κ * (12 * π / N) * (log (exp s ^ 2 + onset N G₀) / 2)) (pullAt κ N G₀ s) s := fun s _ => by
    rw [pullAt_eq hN hG]
    have h1 : exp s ^ 2 + onset N G₀ ≠ 0 := by positivity
    refine (((((hasDerivAt_exp s).fun_pow 2).add_const (onset N G₀)).log h1).div_const 2 |>.const_mul _).congr_deriv ?_
    push_cast; field_simp
  rw [lift, intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((pullAt_cont hN hG κ).intervalIntegrable 0 t), exp_zero, one_pow]
  ring

/-- **How gravity comes on hardly matters**: the one start lies within the factor `2^(f/2)` of `c t₀ + c/f`, the value for a pull `f = κ · 12π/N` that sets in all at once at the scale `t₀ = ½ log(12π/(N G₀))`. -/
theorem soft_need {c κ a : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hN : 0 < N) (hG : 0 < G₀) (h1 : 1 ≤ onset N G₀) (ha : Tendsto (need (fun _ => c) (pullAt κ N G₀)) atTop (𝓝 a)) :
    let f := κ * (12 * π / N)
    let v := c * (log (onset N G₀) / 2) + c / f
    exp (-(f * (log 2 / 2))) * v ≤ a ∧ a ≤ exp (f * (log 2 / 2)) * v := by
  intro f v
  have hf : 0 < f := by positivity
  have ho := onset_pos hN hG
  set t₀ := log (onset N G₀) / 2 with ht₀
  have h0 : 0 ≤ t₀ := div_nonneg (log_nonneg h1) two_pos.le
  have hM : exp t₀ ^ 2 = onset N G₀ := by rw [← exp_nat_mul, ht₀]; push_cast; rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), exp_log ho]
  have hsharp := sharp_need c hf h0
  -- the summed pull is within `f log 2 / 2` of the sharp one
  have key : ∀ s, 0 ≤ s → |lift (pullAt κ N G₀) s - f * max 0 (s - t₀)| ≤ f * (log 2 / 2) := fun s hs => by
    have two : ∀ {x y : ℝ}, 0 < x → x ≤ y → log y ≤ log (y + x) ∧ log (y + x) ≤ log 2 + log y := fun hx hxy => by
      have hy := hx.trans_le hxy
      refine ⟨log_le_log hy (by linarith), ?_⟩
      rw [← log_mul two_ne_zero hy.ne']; exact log_le_log (by linarith) (by linarith)
    have e1 : ∀ r : ℝ, log (exp r ^ 2) = 2 * r := fun r => by rw [log_pow, log_exp]; push_cast; ring
    have b := two one_pos h1
    have lo : log (onset N G₀) = 2 * t₀ := by rw [ht₀]; ring
    rw [add_comm (onset N G₀) 1, lo] at b
    rw [pullAt_lift hN hG, show κ * (12 * π / N) = f from rfl, ← mul_sub, abs_mul, abs_of_pos hf]
    refine mul_le_mul_of_nonneg_left ?_ hf.le
    rcases le_total s t₀ with h | h
    · have m1 : exp s ^ 2 ≤ onset N G₀ := by rw [← hM]; exact pow_le_pow_left₀ (exp_pos s).le (exp_le_exp.2 h) 2
      have b2 := two (by positivity : 0 < exp s ^ 2) m1
      rw [add_comm (onset N G₀) (exp s ^ 2), lo] at b2
      rw [max_eq_left (by linarith), abs_le]
      constructor <;> linarith [b.1, b.2, b2.1, b2.2]
    · have m1 : onset N G₀ ≤ exp s ^ 2 := by rw [← hM]; exact pow_le_pow_left₀ (exp_pos t₀).le (exp_le_exp.2 h) 2
      have b2 := two ho m1
      rw [e1] at b2
      rw [max_eq_right (by linarith), abs_le]
      constructor <;> linarith [b.1, b.2, b2.1, b2.2]
  have hcs : Continuous fun s : ℝ => c * exp (-(f * max 0 (s - t₀))) := by fun_prop
  have hcw := want_cont (c := fun _ => c) continuous_const (pullAt_cont hN hG κ)
  have lower : ∀ t, 0 ≤ t → exp (-(f * (log 2 / 2))) * ∫ s in (0 : ℝ)..t, c * exp (-(f * max 0 (s - t₀))) ≤ need (fun _ => c) (pullAt κ N G₀) t := fun t ht => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht ((hcs.const_mul _).intervalIntegrable _ _) (hcw.intervalIntegrable _ _) fun s hs => ?_
    rw [mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(abs_le.1 (key s hs.1)).2])) hc.le
  have upper : ∀ t, 0 ≤ t → need (fun _ => c) (pullAt κ N G₀) t ≤ exp (f * (log 2 / 2)) * ∫ s in (0 : ℝ)..t, c * exp (-(f * max 0 (s - t₀))) := fun t ht => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht (hcw.intervalIntegrable _ _) ((hcs.const_mul _).intervalIntegrable _ _) fun s hs => ?_
    rw [mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(abs_le.1 (key s hs.1)).1])) hc.le
  constructor
  · exact le_of_tendsto_of_tendsto (hsharp.const_mul _) ha ((eventually_ge_atTop 0).mono fun t ht => lower t ht)
  · exact le_of_tendsto_of_tendsto ha (hsharp.const_mul _) ((eventually_ge_atTop 0).mono fun t ht => upper t ht)

/-- **On the fixed ray the pull is two over the number of kinds of light.** Put in: that light feels gravity's strength `1/2π` times, the published number where there is no cosmological constant (arXiv:1709.07252, eq. 4.6, `f_g = G/4π` for the charge, so twice that for `1/α`); on the ray there is none. With twelve kinds the pull is `1/6`: light sees `4 − 2/n₁` dimensions, and `1/α` rests at `c n₁/2`. -/
theorem pull_of_lights {n1 nh n0 n0' : ℚ} (h1 : n0 - 2 * nh + 2 * n1 + 2 * n0' = 0) (h2 : 3 / 2 * n0 + 9 / 2 * nh + 18 * n1 - 12 * n0' = 0)
    (h3 : -(1 / 2) * n0 - 11 / 4 * nh - 31 * n1 + 14 * n0' = 0) (hn : 0 < n1) (hG : 0 < G₀) :
    Tendsto (pullAt (1 / (2 * π)) ((nh - 4 * n1 + n0' : ℚ) : ℝ) G₀) atTop (𝓝 (2 / n1)) ∧ pullOf (4 - 2 / (n1 : ℝ)) = 2 / n1 ∧ (∀ c : ℝ, c / (2 / (n1 : ℝ)) = c * n1 / 2) ∧ (n1 = 12 → (2 : ℝ) / n1 = 1 / 6) := by
  have hn' : (0 : ℝ) < n1 := by exact_mod_cast hn
  obtain ⟨a, b, -⟩ := (RH.HartnollTurok.btv_fixed_ray n1 nh n0 n0').1 ⟨h1, h2, h3⟩
  have hN : (0 : ℝ) < ((nh - 4 * n1 + n0' : ℚ) : ℝ) := by
    have : (0 : ℚ) < nh - 4 * n1 + n0' := by rw [a, b]; linarith
    exact_mod_cast this
  refine ⟨?_, by rw [pullOf]; ring, fun c => by field_simp, fun h => by rw [h]; norm_num⟩
  have h := ((newton_limit hN hG).comp tendsto_exp_atTop).const_mul (1 / (2 * π))
  rw [(newton_of_lights h1 h2 h3 hn).1] at h
  have e : 1 / (2 * π) * (4 * π / (n1 : ℝ)) = 2 / n1 := by have := pi_pos.ne'; field_simp; norm_num
  rw [e] at h
  exact h

/-- **How many kinds of light a strength would need**: `1/α` rests at `a` for `n₁ = 2a/c`, and for no other number. -/
theorem lights_needed {c a n : ℝ} (hc : 0 < c) (hn : 0 < n) : c / (2 / n) = a ↔ n = 2 * a / c := by
  rw [div_div_eq_mul_div, div_eq_iff two_ne_zero, eq_div_iff hc.ne']
  constructor <;> intro h <;> linarith

/-! ## Light made of gravity alone goes the other way -/

open RH.DiracTwistor RH.HalphenFlow in
/-- **A circle of gravity shrinks towards its centre.** In the tree's vacuum `taubNUT m`, whose length element ends in `(2m)²/V (dψ + cos θ dφ)²`, a magnetic charge's light on a circle of space, the circle is smaller the nearer one comes (`t = 1/(4mR)` grows), and goes to nothing. Light of this kind has `1/α` as a power of the circle's size, so close in it is stronger: a pull of the wrong sign. -/
theorem circle_shrinks {m : ℝ} (hm : 0 < m) : StrictAntiOn (fun t => side (nutFlow m) t 2) (Ioi 0) ∧ Tendsto (fun t => side (nutFlow m) t 2) atTop (𝓝 0) := by
  constructor
  · intro t ht t' ht' h
    have ht : 0 < t := ht
    have ht' : 0 < t' := ht'
    simp only [nut_side2 hm ht, nut_side2 hm ht']
    refine div_lt_div_of_pos_left (by linarith) (Real.sqrt_pos.2 (nutV_pos hm ht)) (Real.sqrt_lt_sqrt (nutV_pos hm ht).le ?_)
    unfold nutV; nlinarith [mul_pos (pow_pos hm 2) (sub_pos.2 h)]
  · have h1 : Tendsto (nutV m) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by positivity))
    refine ((tendsto_const_nhds (x := 2 * m)).div_atTop (Real.tendsto_sqrt_atTop.comp h1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (nut_side2 hm ht).symm

end RH.SpinSlip

end
