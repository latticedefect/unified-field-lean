import Vendor.Whole.Dec25.ToricCode.WilsonArea
import Vendor.Whole.Dec25.ToricCode.PlaneWitness
import Vendor.Whole.Dec24.HeckeCoupling.MatchedGap
import Vendor.Whole.Dec24.HeckeCoupling.FluxEdge
import Vendor.Whole.Dec18.SethWilsonNotes.WilsonLoops

/-!
# The area law of the 4D lattice at the coupling matched to a Hecke degree

`RH.ClassGaugeBridge.couplingStar q` is the coupling at which the one-link ratio `r₁` of `SU(2)` is Ramanujan's ratio
`ρ = 2√q/(q + 1)`, and `matchedCoupling q` is the same coupling in the lattice's normalisation. `WilsonArea.lean` and
`TwistArea.lean` bound the Wilson loops and the odd flux sector of the 4D lattice by powers of `2304 β`. Here the coupling
is the matched one and the base is `ρ`. For every real `q ≥ 4·10⁸`:

* **`r1_ge`**: `(β/2) e^{−4β} ≤ r₁(β)` for `β ≥ 0`, the lower bound beside `r1_le`. So `couplingStar_le_ratio`:
  `β*(q) ≤ 2 e^{4β*(q)} ρ`, and `matchedCoupling_le_ratio`: the matched coupling is at most `4.1 ρ`.
* `matched_range`: from `q = 4·10⁸` on the matched coupling is in the range of the area law. `matched_base_lt_one`: there
  `9500 ρ ≤ 19/20`, so the bounds below do fall with the area.
* **`wilson_area_matched_of_le`**, `wilson_area_matched`: `|⟨W(R × T)⟩| ≤ 3 (9500 ρ)^{R T}` on the lattice of OpenAI's
  statement; **`wilsonExpectation_area_matched`**: the same on the tree's own lattice.
* **`fluxZ_div_boxZ_matched`**: the flat sheet's term of the flux sum is exactly `ρ^{L²}`, and the whole odd flux sector is
  at most `½ (9500 ρ)^{L²}`.
* `wilson_area_matched_tension`: in the tension, `|⟨W(R × T)⟩| ≤ 3 e^{−(σ₁ − log 9500) R T}` with
  `σ₁ = tension 1 (β*(q)) = log ((q + 1)/(2√q))`; `matched_tension_pos`: the rate is at least `log (20/19) > 0`.

What is by definition and what is not. `r₁(β*(q)) = ρ` defines `β*(q)`; the flat sheet's `ρ^{L²}`, the value of `σ₁` and
the forms with `decayRatio 1 (couplingStar q)` are that definition read through `planeFlux_term` and `tension`. What is
proved is that the 4D loops and the odd flux sector, over all sheets, are bounded by powers of a constant times the same
`ρ`: that needs the area law and the linear lower bound on `r₁`.

What is not here: `9500` is not sharp, and the bounds say nothing for `q` below about `3.6·10⁸`, where `9500 ρ ≥ 1`. Nothing
here uses or proves Ramanujan's bound for a Hecke eigenvalue: `ρ` enters as a number.

On the proof path: it puts the area law of `WilsonArea.lean` on the coupling where `RH.HeckeCoupling.matched_uniformGap`
has the volume-uniform gap, and in the number of the Hecke side.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 RH.CubeGlue RH.OneBox YangMills.SpecialUnitary RH.ClassGaugeBridge RH.YangMillsTheta
open RH.HeckeCoupling RH.OpenaiLawBridge
open YMCentre.Compactified (halfReTr)
open YangMills (timeAxis Axis)
open YangMills.WilsonDoubling (coreHaar rect)
open RH.WilsonLoops (tension tension_one_couplingStar)
open scoped Real

/-! ## The ratio near zero coupling -/

theorem integral_sin_pow_four : ∫ θ in (0 : ℝ)..π, Real.sin θ ^ 4 = 3 * π / 8 := by
  have h := integral_sin_pow (a := 0) (b := π) 2
  rw [integral_sin_sq] at h
  norm_num at h
  rw [h]; ring

/-- **Near strong coupling the ratio is at least linear**: `(β/2) e^{−4β} ≤ r₁(β)` for `β ≥ 0`. -/
theorem r1_ge {β : ℝ} (hβ : 0 ≤ β) : β / 2 * Real.exp (-(4 * β)) ≤ r1 β := by
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 π := fun hf => hf.intervalIntegrable _ _
  have hZ := classZ_pos β
  have h4 : Real.exp (-(2 * β)) * (3 * π / 8) ≤ ∫ θ in (0 : ℝ)..π, Real.exp (2 * β * Real.cos θ) * Real.sin θ ^ 4 := by
    rw [← integral_sin_pow_four, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le (hi (by fun_prop)) (hi (by fun_prop)) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [Real.neg_one_le_cos θ])) (by positivity)
  have h2 : classZ β ≤ Real.exp (2 * β) * (π / 2) := by
    have e : ∫ θ in (0 : ℝ)..π, Real.sin θ ^ 2 = π / 2 := by rw [integral_sin_sq]; simp
    rw [← e, ← intervalIntegral.integral_const_mul]
    unfold classZ classWeight
    refine intervalIntegral.integral_mono_on Real.pi_pos.le (hi (by fun_prop)) (hi (by fun_prop)) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [Real.cos_le_one θ])) (sq_nonneg _)
  rw [r1_eq_sin4, le_div_iff₀ hZ]
  calc β / 2 * Real.exp (-(4 * β)) * classZ β ≤ β / 2 * Real.exp (-(4 * β)) * (Real.exp (2 * β) * (π / 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * β / 3 * (Real.exp (-(2 * β)) * (3 * π / 8)) := by
        rw [show -(2 * β) = -(4 * β) + 2 * β by ring, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The bridge coupling is at most a constant times Ramanujan's ratio. -/
theorem couplingStar_le_ratio {q : ℝ} (hq : 1 < q) :
    couplingStar q ≤ 2 * Real.exp (4 * couplingStar q) * (2 * √q / (q + 1)) := by
  obtain ⟨h0, h1⟩ := r1_couplingStar hq
  have h := r1_ge h0
  rw [h1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  linarith

/-- **The matched coupling is at most `4.1` times Ramanujan's ratio** once `β*(q) ≤ 1/320`. -/
theorem matchedCoupling_le_ratio {q : ℝ} (hq : 1 < q) (h : couplingStar q ≤ 1 / 320) :
    matchedCoupling q ≤ 41 / 10 * (2 * √q / (q + 1)) := by
  have hρ : 0 ≤ 2 * √q / (q + 1) := by have := Real.sqrt_nonneg q; positivity
  have he : Real.exp (4 * couplingStar q) ≤ 41 / 40 := by
    refine (Real.exp_le_exp.2 (show 4 * couplingStar q ≤ 1 / 80 by linarith)).trans ?_
    have h1 := Real.add_one_le_exp (-(1 / 80 : ℝ))
    rw [Real.exp_neg] at h1
    have h3 := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h1
    exact h3.trans (by norm_num)
  have h2 := couplingStar_le_ratio hq
  have h3 := mul_le_mul_of_nonneg_right he hρ
  unfold matchedCoupling
  linarith

/-! ## The range -/

/-- From `q = 4·10⁸` on Ramanujan's ratio is at most `10⁻⁴`. -/
theorem ratio_le {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) : 2 * √q / (q + 1) ≤ 1 / 10000 := by
  have hs : 20000 ≤ √q := Real.le_sqrt_of_sq_le (by linarith)
  refine (ramanujan_ratio_le (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- **From `q = 4·10⁸` on the matched coupling is in the range of the area law.** -/
theorem matched_range {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) :
    1 < q ∧ couplingStar q ≤ 1 / 320 ∧ 4 * (sheetBase : ℝ) * matchedCoupling q ≤ 1 := by
  have h1 : 1 < q := by linarith
  have h : couplingStar q < 1 / 4608 := by
    refine couplingStar_lt h1 (lt_of_le_of_lt (ratio_le hq) (lt_of_lt_of_le ?_ (r1_ge (by norm_num))))
    have := Real.add_one_le_exp (-(4 * (1 / 4608 : ℝ)))
    linarith
  refine ⟨h1, by linarith, ?_⟩
  unfold matchedCoupling
  norm_num [sheetBase]
  linarith

/-- The base of the area law at the matched coupling is at most `9500` times Ramanujan's ratio. -/
theorem matched_base_le {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) :
    4 * (sheetBase : ℝ) * matchedCoupling q ≤ 9500 * (2 * √q / (q + 1)) := by
  obtain ⟨h1, h2, -⟩ := matched_range hq
  have h := matchedCoupling_le_ratio h1 h2
  have hρ : 0 ≤ 2 * √q / (q + 1) := by have := Real.sqrt_nonneg q; positivity
  norm_num [sheetBase]
  linarith

/-- That base is below `1`, so its powers fall with the area. -/
theorem matched_base_lt_one {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) : 9500 * (2 * √q / (q + 1)) ≤ 19 / 20 := by
  have := ratio_le hq
  linarith

/-! ## The Wilson loops -/

/-- **The area law at the matched coupling, on the lattice of OpenAI's statement**: for `q ≥ 4·10⁸`,
`|⟨W(R × T)⟩| ≤ 3 (9500 · 2√q/(q + 1))^{R T}`. -/
theorem wilson_area_matched_of_le {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) {i : Axis}
    (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂YangMills.wilsonLaw (suGroup 1) m (matchedCoupling q) (coreHaar (suGroup 1))‖ ≤
      3 * (9500 * (2 * √q / (q + 1))) ^ (R * T) := by
  obtain ⟨h1, -, h3⟩ := matched_range hq
  have h0 := (matchedCoupling_pos h1).le
  refine (wilson_area_strong_beta hL h0 h3 hi p q' R T hR hT hq').trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (matched_base_le hq) _) (by norm_num)

/-- **At every Hecke degree from some `q₀` on, the 4D Wilson loops obey an area law with Ramanujan's ratio in the base.**
`q₀ = 4·10⁸` does (`wilson_area_matched_of_le`). -/
theorem wilson_area_matched : ∃ q₀ : ℝ, 1 < q₀ ∧ ∀ q : ℝ, q₀ ≤ q → ∀ (m : ℕ+) (L : ℕ), m.val = 2 * L →
    ∀ (i : Axis), i ≠ timeAxis → ∀ p q' R T : ℕ, 2 ^ p * R = m.val → 2 ^ q' * T = m.val → 1 ≤ q' →
      ‖∫ U, rect U 0 i timeAxis R T ∂YangMills.wilsonLaw (suGroup 1) m (matchedCoupling q) (coreHaar (suGroup 1))‖ ≤
        3 * (9500 * (2 * √q / (q + 1))) ^ (R * T) :=
  ⟨4 * 10 ^ 8, by norm_num, fun _ hq _ _ hL _ hi p q' R T hR hT hq' =>
    wilson_area_matched_of_le hq hL hi p q' R T hR hT hq'⟩

/-- The same with the base written as the one-link ratio at the bridge coupling. -/
theorem wilson_area_matched_decayRatio {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) {i : Axis}
    (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂YangMills.wilsonLaw (suGroup 1) m (matchedCoupling q) (coreHaar (suGroup 1))‖ ≤
      3 * (9500 * decayRatio 1 (couplingStar q)) ^ (R * T) := by
  rw [show decayRatio 1 (couplingStar q) = 2 * √q / (q + 1) from (r1_couplingStar (matched_range hq).1).2]
  exact wilson_area_matched_of_le hq hL hi p q' R T hR hT hq'

/-- The powers of the base as an exponential in the tension of the bridge coupling. -/
theorem matched_pow_eq_exp {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (9500 * (2 * √q / (q + 1))) ^ n = Real.exp (-((tension 1 (couplingStar q) - Real.log 9500) * n)) := by
  have hs : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have hρ : 0 < 2 * √q / (q + 1) := by positivity
  rw [tension_one_couplingStar hq, ← inv_div (2 * √q) (q + 1), Real.log_inv,
    show -((-Real.log (2 * √q / (q + 1)) - Real.log 9500) * n) =
      n * (Real.log 9500 + Real.log (2 * √q / (q + 1))) by ring,
    ← Real.log_mul (by norm_num) hρ.ne', Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- **The area law in the tension**: the 4D loops at the matched coupling fall at least at the rate `σ₁ − log 9500` per
face, `σ₁` the one-link tension at the bridge coupling. -/
theorem wilson_area_matched_tension {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) {i : Axis}
    (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂YangMills.wilsonLaw (suGroup 1) m (matchedCoupling q) (coreHaar (suGroup 1))‖ ≤
      3 * Real.exp (-((tension 1 (couplingStar q) - Real.log 9500) * (R * T))) := by
  have h := wilson_area_matched_of_le hq hL hi p q' R T hR hT hq'
  rw [matched_pow_eq_exp (matched_range hq).1] at h
  push_cast at h
  exact h

/-- That rate is positive: at least `log (20/19)`. -/
theorem matched_tension_pos {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) :
    Real.log (20 / 19) ≤ tension 1 (couplingStar q) - Real.log 9500 := by
  have h1 := (matched_range hq).1
  have hs : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have h := matched_pow_eq_exp h1 1
  rw [pow_one, Nat.cast_one, mul_one] at h
  have h2 := matched_base_lt_one hq
  rw [h] at h2
  have h3 := (Real.le_log_iff_exp_le (by norm_num)).2 h2
  rw [show (19 / 20 : ℝ) = (20 / 19)⁻¹ by norm_num, Real.log_inv] at h3
  linarith

/-- **The same on the tree's own lattice.** -/
theorem wilsonExpectation_area_matched {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) {i : Fin 4}
    (hi : i < 3) (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    |wilsonExpectation 2 m (matchedCoupling q) (fun U => halfReTr (rectHol U 0 i 3 R T))| ≤
      3 * (9500 * (2 * √q / (q + 1))) ^ (R * T) := by
  obtain ⟨h1, -, h3⟩ := matched_range hq
  have h0 := (matchedCoupling_pos h1).le
  have hs : (0 : ℝ) ≤ sheetBase := Nat.cast_nonneg _
  have hle := mul_le_mul_of_nonneg_left (eps_le (matchedCoupling q)) hs
  refine (wilsonExpectation_area_strong hL h0 (hle.trans (by linarith)) hi p q' R T hR hT hq').trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by norm_num)
  · exact mul_nonneg (by norm_num) (mul_nonneg hs (eps_nonneg h0))
  · linarith [matched_base_le hq]

/-! ## The odd flux sector -/

/-- **One sheet and all sheets at the matched coupling**: the term of the flux sum at a flat sheet with flux `1` is
exactly `(2√q/(q + 1))^{L²}`, and the whole odd flux sector is at most `½ (9500 · 2√q/(q + 1))^{L²}`. -/
theorem fluxZ_div_boxZ_matched {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) (L : ℕ) [NeZero L] (r : Pair) (y : LatticeSite L) :
    (∏ p, (((planeFlux r y 1 p : ℕ) : ℝ) + 1) * YMCentre.Toy2D.kappa (matchedCoupling q) (planeFlux r y 1 p)) *
        fluxAmp (planeFlux r y 1) = (2 * √q / (q + 1)) ^ (L ^ 2) ∧
      fluxZ 2 negOne_central negOne_sq (matchedCoupling q) L L L L / boxZ 2 (matchedCoupling q) L L L L ≤
        1 / 2 * (9500 * (2 * √q / (q + 1))) ^ (L ^ 2) := by
  obtain ⟨h1, -, h3⟩ := matched_range hq
  have h0 := (matchedCoupling_pos h1).le
  refine ⟨by rw [planeFlux_term, kappa_matched_one h1], (fluxZ_div_boxZ_le_beta h0 h3).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (matched_base_le hq) _) (by norm_num)

end RH.ToricCode
