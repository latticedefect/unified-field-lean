import Vendor.Whole.Dec24.GravityLaw.Greybody.Phase
import Vendor.Whole.Dec24.GravityLaw.Greybody.Jost

/-!
# Solutions with prescribed amplitudes for a reference phase

`Jost.lean` solves `u″ + Q u = 0` with prescribed plane-wave behaviour at an end of the line when `Q − q²` is integrable there. Here
the reference is a real phase `θ` with `θ′ = k`, `k` differentiable with continuous derivative `k′`, and `Q` is continuous.

* `exists_jostP_atBot_of_ne_zero`: if `k` never vanishes, `k → q` at `−∞` and `(|Q − k²| + |k′|)/|k|` is integrable on every
  `(−∞, x]`, then for all amplitudes `A`, `B` there is a solution on the whole line with `u ~ A e^{−iθ} + B e^{iθ}` and
  `u′ ~ −iq A e^{−iθ} + iq B e^{iθ}` at `−∞` (`AsympP atBot θ q A B`).
* `exists_jostP_atBot`: the same when `k → q ≠ 0` at `−∞` and `|Q − k²| + |k′|` is integrable on one half-line `(−∞, x₀]`; `k` may
  vanish elsewhere.
* `exists_jostP_atTop`: the same at `+∞`, with `k → ω ≠ 0` and integrability on one half-line `[x₀, ∞)`.
* `exists_jost_atBot_of_phase`: the statement of `exists_jost_atBot` is the case `θ x = q x`, `k = q`, `k′ = 0` of the first.

The construction (namespace `PhaseJost`). Write `u = a e^{−iθ} + b e^{iθ}`, `u′ = −ik a e^{−iθ} + ik b e^{iθ}`. Then `u″ + Q u = 0` is
the first-order system

  `a′ = −((k² − Q)/(2ik)) (a + b e^{2iθ}) − (k′/(2k)) (a − b e^{2iθ})`,
  `b′ = ((k² − Q)/(2ik)) (a e^{−2iθ} + b) + (k′/(2k)) (a e^{−2iθ} − b)`

(`solves_of_system`), whose kernel `kerP` has norm at most `(|Q − k²| + |k′|)/|k|` (`norm_kerP_le`). `exists_volterra` solves
`F′ = N(x) F`, `F → c` at `−∞`, on the whole line for any kernel `N` with `‖N(x) p‖ ≤ |μ(x)| ‖p‖`, `μ` continuous and integrable on
every `(−∞, x]`; it is the contraction of `Jost.lean`, with the weight `Jost.wt μ 1 = e^{2 ∫_{−∞}^x |μ|}` of that file. For
`exists_jostP_atBot` the wavenumber is replaced, away from `−∞`, by `q + (k − q) σ` with `σ` a smooth cut-off, which never vanishes
(`exists_reference`).

On the proof path: `ExtremalPotential.lean` supplies the phase of the extremal horizon and `Extremal.lean` applies
`exists_jostP_atBot` to it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set MeasureTheory Complex
open scoped BoundedContinuousFunction

namespace PhaseJost

open Jost (wt wt_pos inv_wt_le wt_continuous hasDerivAt_integral_Iic)

/-! ## The integral equation for a general kernel -/

section Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : ℝ → E → E} {μ : ℝ → ℝ}

theorem integral_wt_one (hμ : Continuous μ) (hi : ∀ x, IntegrableOn μ (Iic x)) (x : ℝ) :
    IntegrableOn (fun y => |μ y| * wt μ 1 y) (Iic x) ∧ ∫ y in Iic x, |μ y| * wt μ 1 y = (wt μ 1 x - 1) / 2 := by
  simpa only [abs_one, div_one] using Jost.integral_wt hμ hi 1 x

omit [CompleteSpace E] in
theorem norm_kernel_wt_le (hN : ∀ y p, ‖N y p‖ ≤ |μ y| * ‖p‖) (G : ℝ →ᵇ E) (y : ℝ) :
    ‖N y (wt μ 1 y • G y)‖ ≤ ‖G‖ * (|μ y| * wt μ 1 y) := by
  refine (hN y _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wt_pos 1 y)]
  have h0 : 0 ≤ |μ y| * wt μ 1 y := mul_nonneg (abs_nonneg _) (wt_pos 1 y).le
  calc |μ y| * (wt μ 1 y * ‖G y‖) = |μ y| * wt μ 1 y * ‖G y‖ := by ring
    _ ≤ |μ y| * wt μ 1 y * ‖G‖ := mul_le_mul_of_nonneg_left (G.norm_coe_le_norm y) h0
    _ = ‖G‖ * (|μ y| * wt μ 1 y) := by ring

variable (hμ : Continuous μ) (hi : ∀ x, IntegrableOn μ (Iic x)) (hN : ∀ y p, ‖N y p‖ ≤ |μ y| * ‖p‖)
  (hc : ∀ F : ℝ → E, Continuous F → Continuous fun y => N y (F y))

include hμ hi hN

omit [CompleteSpace E] in
theorem norm_integral_kernel_le (G : ℝ →ᵇ E) (x : ℝ) :
    ‖∫ y in Iic x, N y (wt μ 1 y • G y)‖ ≤ ‖G‖ * ((wt μ 1 x - 1) / 2) := by
  have h := norm_integral_le_of_norm_le ((integral_wt_one hμ hi x).1.const_mul ‖G‖)
    (Eventually.of_forall fun y => norm_kernel_wt_le hN G y)
  rwa [integral_const_mul, (integral_wt_one hμ hi x).2] at h

omit [CompleteSpace E] in
/-- The weight halves: `e^{−2φ} ‖∫_{−∞}^x N e^{2φ} G‖ ≤ ‖G‖/2`. -/
theorem inv_wt_mul_norm_le (G : ℝ →ᵇ E) (x : ℝ) :
    (wt μ 1 x)⁻¹ * ‖∫ y in Iic x, N y (wt μ 1 y • G y)‖ ≤ 1 / 2 * ‖G‖ := by
  have hw := wt_pos (V := μ) 1 x
  refine (mul_le_mul_of_nonneg_left (norm_integral_kernel_le hμ hi hN G x) (inv_pos.2 hw).le).trans ?_
  have e : (wt μ 1 x)⁻¹ * (‖G‖ * ((wt μ 1 x - 1) / 2)) = ‖G‖ / 2 * (1 - (wt μ 1 x)⁻¹) := by field_simp
  rw [e]
  have := mul_le_of_le_one_right (show 0 ≤ ‖G‖ / 2 by positivity)
    (show 1 - (wt μ 1 x)⁻¹ ≤ 1 by linarith [inv_pos.2 hw])
  linarith

include hc

omit [CompleteSpace E] in
theorem kernel_integrableOn (G : ℝ →ᵇ E) (x : ℝ) : IntegrableOn (fun y => N y (wt μ 1 y • G y)) (Iic x) :=
  Integrable.mono' ((integral_wt_one hμ hi x).1.const_mul ‖G‖)
    (hc _ ((wt_continuous hμ hi 1).smul G.continuous)).aestronglyMeasurable
    (Eventually.of_forall fun y => norm_kernel_wt_le hN G y)

/-- **A linear first-order system with an integrable kernel has a solution on the whole line with any limit `c` at `−∞`.** The kernel
`N` is subtractive in its vector argument, carries continuous functions to continuous functions, and `‖N(y) p‖ ≤ |μ(y)| ‖p‖` with `μ`
continuous and integrable on every `(−∞, x]`. -/
theorem exists_volterra (hs : ∀ y p p', N y (p - p') = N y p - N y p') (c : E) :
    ∃ F : ℝ → E, (∀ x, HasDerivAt F (N x (F x)) x) ∧ Tendsto F atBot (𝓝 c) := by
  have hwc := wt_continuous hμ hi 1
  have hint := kernel_integrableOn hμ hi hN hc
  have hcont : ∀ G : ℝ →ᵇ E, Continuous fun x => (wt μ 1 x)⁻¹ • (c + ∫ y in Iic x, N y (wt μ 1 y • G y)) := fun G =>
    (hwc.inv₀ fun x => (wt_pos 1 x).ne').smul (continuous_const.add (continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_integral_Iic (hc _ (hwc.smul G.continuous)) (hint G) x).continuousAt))
  have hbd : ∀ (G : ℝ →ᵇ E) (x : ℝ),
      ‖(wt μ 1 x)⁻¹ • (c + ∫ y in Iic x, N y (wt μ 1 y • G y))‖ ≤ ‖c‖ + 1 / 2 * ‖G‖ := fun G x => by
    have hw := inv_pos.2 (wt_pos (V := μ) 1 x)
    rw [smul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (inv_wt_le 1 x)) (inv_wt_mul_norm_le hμ hi hN G x)
  let T : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun G => BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont G) _ (hbd G)
  have hTa : ∀ G x, T G x = (wt μ 1 x)⁻¹ • (c + ∫ y in Iic x, N y (wt μ 1 y • G y)) := fun G x => rfl
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun G H => ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
    have e : (fun y => N y (wt μ 1 y • G y) - N y (wt μ 1 y • H y)) = fun y => N y (wt μ 1 y • (G - H) y) := by
      funext y; rw [← hs, BoundedContinuousFunction.coe_sub, Pi.sub_apply, smul_sub]
    rw [hTa, hTa, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, ← integral_sub (hint G x) (hint H x), e, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 (wt_pos 1 x)), dist_eq_norm]
    have h3 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [h3]
    exact inv_wt_mul_norm_le hμ hi hN (G - H) x
  obtain ⟨G, hG⟩ : ∃ G, T G = G := ⟨_, hT.fixedPoint_isFixedPt⟩
  have heq : ∀ x, wt μ 1 x • G x = c + ∫ y in Iic x, N y (wt μ 1 y • G y) := fun x => by
    have h := hTa G x
    rw [hG] at h
    rw [h, smul_smul, mul_inv_cancel₀ (wt_pos 1 x).ne', one_smul]
  refine ⟨fun x => wt μ 1 x • G x, fun x => ?_, ?_⟩
  · have h := (hasDerivAt_integral_Iic (hc _ (hwc.smul G.continuous)) (hint G) x).const_add c
    exact h.congr_of_eventuallyEq (Eventually.of_forall heq)
  · have h : Tendsto (fun x => c + ∫ y in Iic x, N y (wt μ 1 y • G y)) atBot (𝓝 (c + 0)) :=
      tendsto_const_nhds.add (tendsto_integral_Iic_zero tendsto_id)
    rw [add_zero] at h
    exact h.congr fun x => (heq x).symm

end Volterra

/-! ## The kernel of the system with a phase -/

/-- The right side of the system for `(a, b)`: with `K = (k² − Q)/(2ik)` and `L = k′/(2k)`,
`(−K (a + b e^{2iθ}) − L (a − b e^{2iθ}), K (a e^{−2iθ} + b) + L (a e^{−2iθ} − b))`. -/
def kerP (Q θ k k' : ℝ → ℝ) (y : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (-(((k y ^ 2 - Q y : ℝ) : ℂ) / (2 * I * k y)) * (p.1 + p.2 * ph (2 * θ y)) -
      (k' y : ℂ) / (2 * k y) * (p.1 - p.2 * ph (2 * θ y)),
    ((k y ^ 2 - Q y : ℝ) : ℂ) / (2 * I * k y) * (p.1 * ph (-(2 * θ y)) + p.2) +
      (k' y : ℂ) / (2 * k y) * (p.1 * ph (-(2 * θ y)) - p.2))

variable {Q θ k k' : ℝ → ℝ}

/-- The kernel has norm at most `(|Q − k²| + |k′|)/|k|`. -/
theorem norm_kerP_le (Q θ k k' : ℝ → ℝ) (y : ℝ) (p : ℂ × ℂ) :
    ‖kerP Q θ k k' y p‖ ≤ (|Q y - k y ^ 2| + |k' y|) / |k y| * ‖p‖ := by
  have hK : ‖((k y ^ 2 - Q y : ℝ) : ℂ) / (2 * I * k y)‖ = |Q y - k y ^ 2| / (2 * |k y|) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    simp [Real.norm_eq_abs]
  have hL : ‖(k' y : ℂ) / (2 * k y)‖ = |k' y| / (2 * |k y|) := by
    simp [Real.norm_eq_abs]
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have key : ∀ (K L s t : ℂ), ‖K‖ = |Q y - k y ^ 2| / (2 * |k y|) → ‖L‖ = |k' y| / (2 * |k y|) → ‖s‖ ≤ ‖p‖ → ‖t‖ ≤ ‖p‖ →
      ‖K‖ * ‖s + t‖ + ‖L‖ * ‖s - t‖ ≤ (|Q y - k y ^ 2| + |k' y|) / |k y| * ‖p‖ := fun K L s t eK eL hs ht => by
    have i1 : ‖s + t‖ ≤ 2 * ‖p‖ := (norm_add_le _ _).trans (by linarith)
    have i2 : ‖s - t‖ ≤ 2 * ‖p‖ := (norm_sub_le _ _).trans (by linarith)
    refine (add_le_add (mul_le_mul_of_nonneg_left i1 (norm_nonneg K))
      (mul_le_mul_of_nonneg_left i2 (norm_nonneg L))).trans (le_of_eq ?_)
    rw [eK, eL, mul_comm (2 : ℝ) |k y|, ← div_div, ← div_div]
    ring
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg]
    exact key _ _ _ _ hK hL h1 (by rw [norm_mul, norm_ph, mul_one]; exact h2)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact key _ _ _ _ hK hL (by rw [norm_mul, norm_ph, mul_one]; exact h1) h2

theorem kerP_sub (Q θ k k' : ℝ → ℝ) (y : ℝ) (p p' : ℂ × ℂ) :
    kerP Q θ k k' y (p - p') = kerP Q θ k k' y p - kerP Q θ k k' y p' := by
  unfold kerP; ext <;> simp <;> ring

theorem kerP_continuous (hQ : Continuous Q) (hθ : Continuous θ) (hk : Continuous k) (hk' : Continuous k') (hk0 : ∀ x, k x ≠ 0)
    (F : ℝ → ℂ × ℂ) (hF : Continuous F) : Continuous fun y => kerP Q θ k k' y (F y) := by
  have hkc : Continuous fun y => (k y : ℂ) := continuous_ofReal.comp hk
  have h0 : ∀ y, (k y : ℂ) ≠ 0 := fun y => by exact_mod_cast hk0 y
  have hK : Continuous fun y => ((k y ^ 2 - Q y : ℝ) : ℂ) / (2 * I * k y) :=
    (continuous_ofReal.comp ((hk.pow 2).sub hQ)).div (continuous_const.mul hkc)
      fun y => mul_ne_zero (by simp) (h0 y)
  have hL : Continuous fun y => (k' y : ℂ) / (2 * k y) :=
    (continuous_ofReal.comp hk').div (continuous_const.mul hkc) fun y => mul_ne_zero two_ne_zero (h0 y)
  have hp : Continuous fun y => ph (2 * θ y) := ph_continuous.comp (continuous_const.mul hθ)
  have hm : Continuous fun y => ph (-(2 * θ y)) := ph_continuous.comp (continuous_const.mul hθ).neg
  have h1 := continuous_fst.comp hF
  have h2 := continuous_snd.comp hF
  exact ((hK.neg.mul (h1.add (h2.mul hp))).sub (hL.mul (h1.sub (h2.mul hp)))).prodMk
    ((hK.mul ((h1.mul hm).add h2)).add (hL.mul ((h1.mul hm).sub h2)))

/-! ## From the system to the equation -/

/-- **Variation of constants with a phase.** If `θ′ = k`, `k` has derivative `k′` and never vanishes, and `(a, b)` solves the system
with kernel `kerP`, then `u = a e^{−iθ} + b e^{iθ}` solves `u″ + Q u = 0`, with `u′ = −ik a e^{−iθ} + ik b e^{iθ}`. -/
theorem solves_of_system (hθ : ∀ x, HasDerivAt θ (k x) x) (hk : ∀ x, HasDerivAt k (k' x) x) (hk0 : ∀ x, k x ≠ 0)
    {F : ℝ → ℂ × ℂ} (hF : ∀ x, HasDerivAt F (kerP Q θ k k' x (F x)) x) :
    Solves Q (fun x => pwave θ (F x).1 (F x).2 x) (fun x => pwave' θ (k x) (F x).1 (F x).2 x) := by
  intro x
  have ha : HasDerivAt (fun x => (F x).1) (kerP Q θ k k' x (F x)).1 x := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := F x)).comp_hasDerivAt x (hF x)
    exact this
  have hb : HasDerivAt (fun x => (F x).2) (kerP Q θ k k' x (F x)).2 x := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := F x)).comp_hasDerivAt x (hF x)
    exact this
  have ep := ph_comp_hasDerivAt (hθ x)
  have em : HasDerivAt (fun y => ph (-(θ y))) (I * ((-k x : ℝ) : ℂ) * ph (-(θ x))) x := ph_comp_hasDerivAt (hθ x).fun_neg
  have hkc : HasDerivAt (fun y => (k y : ℂ)) (k' x : ℂ) x := (hk x).ofReal_comp
  have h1 : ph (2 * θ x) * ph (-(θ x)) = ph (θ x) := by rw [← ph_add]; congr 1; ring
  have h2 : ph (-(2 * θ x)) * ph (θ x) = ph (-(θ x)) := by rw [← ph_add]; congr 1; ring
  have h0 : (k x : ℂ) ≠ 0 := by exact_mod_cast hk0 x
  obtain ⟨K, hK⟩ : ∃ K : ℂ, K = ((k x ^ 2 - Q x : ℝ) : ℂ) / (2 * I * k x) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = (k' x : ℂ) / (2 * k x) := ⟨_, rfl⟩
  have hK2 : 2 * I * k x * K = (k x : ℂ) ^ 2 - Q x := by
    rw [hK, mul_div_cancel₀ _ (mul_ne_zero (by simp) h0)]; push_cast; ring
  have hL2 : 2 * k x * L = k' x := by rw [hL, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h0)]
  have e1 : (kerP Q θ k k' x (F x)).1 =
      -K * ((F x).1 + (F x).2 * ph (2 * θ x)) - L * ((F x).1 - (F x).2 * ph (2 * θ x)) := by rw [hK, hL]; rfl
  have e2 : (kerP Q θ k k' x (F x)).2 =
      K * ((F x).1 * ph (-(2 * θ x)) + (F x).2) + L * ((F x).1 * ph (-(2 * θ x)) - (F x).2) := by rw [hK, hL]; rfl
  rw [e1] at ha
  rw [e2] at hb
  constructor
  · refine ((ha.fun_mul em).fun_add (hb.fun_mul ep)).congr_deriv ?_
    unfold pwave'
    push_cast
    linear_combination ((L - K) * (F x).2) * h1 + ((K + L) * (F x).1) * h2
  · have h := (((hkc.const_mul I).fun_neg.fun_mul ha).fun_mul em).fun_add (((hkc.const_mul I).fun_mul hb).fun_mul ep)
    refine h.congr_deriv ?_
    unfold pwave
    push_cast
    linear_combination (-(I * k x) * (L - K) * (F x).2) * h1 + (I * k x * (K + L) * (F x).1) * h2 +
      ((F x).1 * ph (-(θ x)) + (F x).2 * ph (θ x)) * hK2 +
      (I * ((F x).1 * ph (-(θ x)) - (F x).2 * ph (θ x))) * hL2 +
      ((k x : ℂ) ^ 2 * ((F x).1 * ph (-(θ x)) + (F x).2 * ph (θ x))) * I_sq

/-! ## A reference that never vanishes -/

/-- **Changing the reference away from `−∞`.** If `θ′ = k`, `k′` is continuous, `k → q ≠ 0` at `−∞` and `|Q − k²| + |k′|` is
integrable on `(−∞, x₀]`, there is a reference `θ₂`, `k₂`, `k₂′` that agrees with the phase `θ` near `−∞`, whose wavenumber never
vanishes and tends to `q`, and whose error density is integrable on every `(−∞, x]`. -/
theorem exists_reference (hQ : Continuous Q) {q : ℝ} (hq : q ≠ 0)
    (hθ : ∀ x, HasDerivAt θ (k x) x) (hk : ∀ x, HasDerivAt k (k' x) x) (hk' : Continuous k')
    (hlim : Tendsto k atBot (𝓝 q)) {x₀ : ℝ} (hint : IntegrableOn (fun y => |Q y - k y ^ 2| + |k' y|) (Iic x₀)) :
    ∃ θ₂ k₂ k₂' : ℝ → ℝ, (∀ x, HasDerivAt θ₂ (k₂ x) x) ∧ (∀ x, HasDerivAt k₂ (k₂' x) x) ∧ Continuous k₂' ∧ (∀ x, k₂ x ≠ 0) ∧
      Tendsto k₂ atBot (𝓝 q) ∧ (∀ x, IntegrableOn (fun y => (|Q y - k₂ y ^ 2| + |k₂' y|) / |k₂ y|) (Iic x)) ∧
      θ₂ =ᶠ[atBot] θ := by
  have hq2 : 0 < |q| / 2 := by positivity
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun x => (hk x).continuousAt
  obtain ⟨x₁, hx₁0, hx₁⟩ : ∃ x₁ ≤ x₀, ∀ x ≤ x₁, |k x - q| ≤ |q| / 2 := by
    obtain ⟨z, hz⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hlim _ hq2)
    exact ⟨min z x₀, min_le_right _ _, fun x hx => (hz x (hx.trans (min_le_left _ _))).le⟩
  -- the cut-off
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = fun x => Real.smoothTransition (x₁ - x) := ⟨_, rfl⟩
  have hσC : ContDiff ℝ 1 σ := by
    rw [hσ]; exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hσd : ∀ x, HasDerivAt σ (deriv σ x) x := fun x => (hσC.differentiable one_ne_zero x).hasDerivAt
  have hσ'c : Continuous (deriv σ) := hσC.continuous_deriv le_rfl
  have hσ1 : ∀ x ≤ x₁ - 1, σ x = 1 := fun x hx => by
    rw [hσ]; exact Real.smoothTransition.one_of_one_le (by linarith)
  have hσ0 : ∀ x, x₁ ≤ x → σ x = 0 := fun x hx => by
    rw [hσ]; exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ' : ∀ x ≤ x₁ - 2, deriv σ x = 0 := fun x hx => by
    have : σ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show x < x₁ - 1 by linarith)] with y hy using hσ1 y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  have hσn : ∀ x, 0 ≤ σ x := fun x => by rw [hσ]; exact Real.smoothTransition.nonneg _
  have hσl : ∀ x, σ x ≤ 1 := fun x => by rw [hσ]; exact Real.smoothTransition.le_one _
  -- the new wavenumber
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℝ → ℝ, k₂ = fun x => q + (k x - q) * σ x := ⟨_, rfl⟩
  obtain ⟨k₂', hk₂'⟩ : ∃ k₂' : ℝ → ℝ, k₂' = fun x => k' x * σ x + (k x - q) * deriv σ x := ⟨_, rfl⟩
  have hd₂ : ∀ x, HasDerivAt k₂ (k₂' x) x := fun x => by
    rw [hk₂, hk₂']; exact (((hk x).sub_const q).fun_mul (hσd x)).const_add q
  have hk₂c : Continuous k₂ := continuous_iff_continuousAt.2 fun x => (hd₂ x).continuousAt
  have hk₂'c : Continuous k₂' := by
    rw [hk₂']; exact (hk'.mul hσC.continuous).add ((hkc.sub continuous_const).mul hσ'c)
  have hnear : ∀ x, |k₂ x - q| ≤ |q| / 2 := fun x => by
    have e : k₂ x - q = (k x - q) * σ x := by rw [hk₂]; ring
    rw [e, abs_mul, abs_of_nonneg (hσn x)]
    rcases le_total x x₁ with h | h
    · exact (mul_le_of_le_one_right (abs_nonneg _) (hσl x)).trans (hx₁ x h)
    · rw [hσ0 x h, mul_zero]; exact hq2.le
  have hlow : ∀ x, |q| / 2 ≤ |k₂ x| := fun x => by
    have h1 := hnear x
    have h2 := abs_sub_abs_le_abs_sub q (k₂ x)
    rw [abs_sub_comm] at h2
    linarith
  have hk₂0 : ∀ x, k₂ x ≠ 0 := fun x => abs_pos.1 (hq2.trans_le (hlow x))
  have hEq : ∀ x ≤ x₁ - 1, k₂ x = k x := fun x hx => by rw [hk₂]; simp only [hσ1 x hx]; ring
  have hEq' : ∀ x ≤ x₁ - 2, k₂' x = k' x := fun x hx => by
    rw [hk₂']; simp only [hσ1 x (by linarith), hσ' x hx]; ring
  have hμc : Continuous fun y => (|Q y - k₂ y ^ 2| + |k₂' y|) / |k₂ y| :=
    ((hQ.sub (hk₂c.pow 2)).abs.add hk₂'c.abs).div hk₂c.abs fun y => abs_ne_zero.2 (hk₂0 y)
  -- the new phase
  have hdc : Continuous fun t => k₂ t - k t := hk₂c.sub hkc
  refine ⟨fun x => θ x + ∫ t in (x₁ - 1)..x, (k₂ t - k t), k₂, k₂', fun x => ?_, hd₂, hk₂'c, hk₂0, ?_, fun x => ?_, ?_⟩
  · exact ((hθ x).fun_add (hdc.integral_hasStrictDerivAt (x₁ - 1) x).hasDerivAt).congr_deriv (by ring)
  · refine hlim.congr' ?_
    filter_upwards [eventually_le_atBot (x₁ - 1)] with x hx using (hEq x hx).symm
  · have hfar : IntegrableOn (fun y => (|Q y - k₂ y ^ 2| + |k₂' y|) / |k₂ y|) (Iic (x₁ - 2)) := by
      have h0 := (hint.mono_set (Iic_subset_Iic.2 (show x₁ - 2 ≤ x₀ by linarith))).div_const (|q| / 2)
      refine Integrable.mono' h0 hμc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      have hy' : y ≤ x₁ - 2 := hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hl := hlow y
      rw [hEq' y hy']
      rw [hEq y (by linarith)] at hl ⊢
      exact div_le_div_of_nonneg_left (by positivity) hq2 hl
    refine (hfar.union (hμc.continuousOn.integrableOn_Icc (a := x₁ - 2) (b := x))).mono_set fun y hy => ?_
    rcases le_total y (x₁ - 2) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hy⟩
  · filter_upwards [eventually_le_atBot (x₁ - 1)] with x hx
    have h0 : ∫ t in (x₁ - 1)..x, (k₂ t - k t) = ∫ _t in (x₁ - 1)..x, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_ge hx] at ht
        simp only [hEq t ht.2, sub_self]
    rw [h0, intervalIntegral.integral_zero, add_zero]

end PhaseJost

/-! ## The solutions -/

/-- **Prescribed amplitudes at `−∞` for a reference phase, global form.** `Q` is continuous, `θ′ = k`, `k` has the continuous
derivative `k′`, never vanishes and tends to `q` at `−∞`, and `(|Q − k²| + |k′|)/|k|` is integrable on every `(−∞, x]`. Then for all
`A`, `B` there is a solution of `u″ + Q u = 0` on the line with `u ~ A e^{−iθ} + B e^{iθ}` and `u′ ~ −iq A e^{−iθ} + iq B e^{iθ}` at
`−∞`. -/
theorem exists_jostP_atBot_of_ne_zero {Q : ℝ → ℝ} (hQ : Continuous Q) {θ k k' : ℝ → ℝ} {q : ℝ}
    (hθ : ∀ x, HasDerivAt θ (k x) x) (hk : ∀ x, HasDerivAt k (k' x) x) (hk' : Continuous k') (hk0 : ∀ x, k x ≠ 0)
    (hlim : Tendsto k atBot (𝓝 q))
    (hint : ∀ x, IntegrableOn (fun y => (|Q y - k y ^ 2| + |k' y|) / |k y|) (Iic x)) (A B : ℂ) :
    ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ AsympP atBot θ q A B u u' := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun x => (hθ x).continuousAt
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun x => (hk x).continuousAt
  have hμc : Continuous fun y => (|Q y - k y ^ 2| + |k' y|) / |k y| :=
    ((hQ.sub (hkc.pow 2)).abs.add hk'.abs).div hkc.abs fun y => abs_ne_zero.2 (hk0 y)
  obtain ⟨F, hF, hFl⟩ := PhaseJost.exists_volterra (N := PhaseJost.kerP Q θ k k') hμc hint
    (fun y p => (PhaseJost.norm_kerP_le Q θ k k' y p).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
    (PhaseJost.kerP_continuous hQ hθc hkc hk' hk0) (PhaseJost.kerP_sub Q θ k k') (A, B)
  have ha : Tendsto (fun x => (F x).1) atBot (𝓝 A) := (continuous_fst.tendsto (A, B)).comp hFl
  have hb : Tendsto (fun x => (F x).2) atBot (𝓝 B) := (continuous_snd.tendsto (A, B)).comp hFl
  have hkl : Tendsto (fun x => (k x : ℂ)) atBot (𝓝 (q : ℂ)) := (continuous_ofReal.tendsto q).comp hlim
  have bd : ∀ s : ℝ → ℝ, IsBoundedUnder (· ≤ ·) atBot (norm ∘ fun x => ph (s x)) := fun s =>
    isBoundedUnder_of ⟨1, fun x => by simp [norm_ph]⟩
  have z : ∀ {f : ℝ → ℂ} {c : ℂ}, Tendsto f atBot (𝓝 c) → Tendsto (fun x => f x - c) atBot (𝓝 0) := fun {f c} h => by
    simpa using h.sub_const c
  refine ⟨_, _, PhaseJost.solves_of_system hθ hk hk0 hF, ?_, ?_⟩
  · have h := ((z ha).zero_mul_isBoundedUnder_le (bd fun x => -(θ x))).add ((z hb).zero_mul_isBoundedUnder_le (bd θ))
    rw [add_zero] at h
    exact h.congr fun x => by unfold pwave; ring
  · have h := (((z (hkl.mul ha)).zero_mul_isBoundedUnder_le (bd fun x => -(θ x))).const_mul (-I)).add
      (((z (hkl.mul hb)).zero_mul_isBoundedUnder_le (bd θ)).const_mul I)
    simp only [mul_zero, add_zero] at h
    exact h.congr fun x => by unfold pwave'; ring

/-- **Prescribed amplitudes at `−∞` for a reference phase.** `Q` is continuous, `θ′ = k`, `k` has the continuous derivative `k′` and
tends to `q ≠ 0` at `−∞`, and `|Q − k²| + |k′|` is integrable on one half-line `(−∞, x₀]`; `k` may vanish elsewhere. Then for all
`A`, `B` there is a solution of `u″ + Q u = 0` on the line with `u ~ A e^{−iθ} + B e^{iθ}` and `u′ ~ −iq A e^{−iθ} + iq B e^{iθ}` at
`−∞`. -/
theorem exists_jostP_atBot {Q : ℝ → ℝ} (hQ : Continuous Q) {θ k k' : ℝ → ℝ} {q : ℝ} (hq : q ≠ 0)
    (hθ : ∀ x, HasDerivAt θ (k x) x) (hk : ∀ x, HasDerivAt k (k' x) x) (hk' : Continuous k')
    (hlim : Tendsto k atBot (𝓝 q)) {x₀ : ℝ}
    (hint : IntegrableOn (fun y => |Q y - k y ^ 2| + |k' y|) (Iic x₀)) (A B : ℂ) :
    ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ AsympP atBot θ q A B u u' := by
  obtain ⟨θ₂, k₂, k₂', h1, h2, h3, h4, h5, h6, h7⟩ := PhaseJost.exists_reference hQ hq hθ hk hk' hlim hint
  obtain ⟨u, u', hu, ha⟩ := exists_jostP_atBot_of_ne_zero hQ h1 h2 h3 h4 h5 h6 A B
  exact ⟨u, u', hu, ha.congr_phase h7⟩

/-- **Prescribed amplitudes at `+∞` for a reference phase.** `Q` is continuous, `θ′ = k`, `k` has the continuous derivative `k′` and
tends to `ω ≠ 0` at `+∞`, and `|Q − k²| + |k′|` is integrable on one half-line `[x₀, ∞)`. Then for all `A`, `B` there is a solution of
`u″ + Q u = 0` on the line with `u ~ A e^{−iθ} + B e^{iθ}` and `u′ ~ −iω A e^{−iθ} + iω B e^{iθ}` at `+∞`. It is the reflection
`x ↦ −x` of `exists_jostP_atBot`, with the phase `θ(−x)` and the wavenumber `−k(−x)`. -/
theorem exists_jostP_atTop {Q : ℝ → ℝ} (hQ : Continuous Q) {θ k k' : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hθ : ∀ x, HasDerivAt θ (k x) x) (hk : ∀ x, HasDerivAt k (k' x) x) (hk' : Continuous k')
    (hlim : Tendsto k atTop (𝓝 ω)) {x₀ : ℝ}
    (hint : IntegrableOn (fun y => |Q y - k y ^ 2| + |k' y|) (Ici x₀)) (A B : ℂ) :
    ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ AsympP atTop θ ω A B u u' := by
  have hθ' : ∀ x, HasDerivAt (fun y => θ (-y)) (-k (-x)) x := fun x =>
    ((hθ (-x)).scomp x (hasDerivAt_neg x)).congr_deriv (by simp)
  have hk2 : ∀ x, HasDerivAt (fun y => -k (-y)) (k' (-x)) x := fun x =>
    ((hk (-x)).scomp x (hasDerivAt_neg x)).fun_neg.congr_deriv (by simp)
  have hint' : IntegrableOn (fun y => |Q (-y) - (-k (-y)) ^ 2| + |k' (-y)|) (Iic (-x₀)) := by
    have h := IntegrableOn.comp_neg_Iic (c := -x₀) (f := fun y => |Q y - k y ^ 2| + |k' y|) (by rwa [neg_neg])
    simpa only [neg_sq] using h
  obtain ⟨v, v', hv, hva⟩ := exists_jostP_atBot (hQ.comp continuous_neg) (neg_ne_zero.2 hω) hθ' hk2
    (hk'.comp continuous_neg) (hlim.comp tendsto_neg_atBot_atTop).neg hint' A B
  refine ⟨fun x => v (-x), fun x => -v' (-x), fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := (hv (-x)).1.scomp x (hasDerivAt_neg x)
    refine h.congr_deriv ?_
    simp
  · have h := ((hv (-x)).2.scomp x (hasDerivAt_neg x)).fun_neg
    refine h.congr_deriv ?_
    simp
  · have h := hva.1.comp tendsto_neg_atTop_atBot
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, pwave, neg_neg]
  · have h := (hva.2.comp tendsto_neg_atTop_atBot).neg
    rw [neg_zero] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, pwave', neg_neg]
    push_cast
    ring

/-- **The plane-wave case.** `exists_jost_atBot` of `Jost.lean`, with its hypotheses and conclusion, is
`exists_jostP_atBot_of_ne_zero` at `θ x = q x`, `k = q`, `k′ = 0`. -/
theorem exists_jost_atBot_of_phase {Q : ℝ → ℝ} (hQ : Continuous Q) {q : ℝ} (hq : q ≠ 0)
    (hint : ∀ x, IntegrableOn (fun y => Q y - q ^ 2) (Iic x)) (A B : ℂ) :
    ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ Asymp atBot q A B u u' := by
  obtain ⟨u, u', hu, ha⟩ := exists_jostP_atBot_of_ne_zero hQ (θ := fun x => q * x) (k := fun _ => q) (k' := fun _ => 0) (q := q)
    (fun x => by simpa using (hasDerivAt_id x).const_mul q) (fun x => hasDerivAt_const x q) continuous_const (fun _ => hq)
    tendsto_const_nhds (fun x => by simpa only [abs_zero, add_zero, IntegrableOn] using (hint x).abs.div_const |q|) A B
  exact ⟨u, u', hu, asympP_linear.1 ha⟩

end RH.GravityLaw.Greybody
