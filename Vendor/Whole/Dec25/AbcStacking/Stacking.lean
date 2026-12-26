import Vendor.Whole.Dec25.HalphenFlow.WholeLife
import Vendor.Whole.Dec25.HalphenFlow.UniverseCurve

/-!
# ABC stacking: the shape of a closed universe is the structure factor of three layers, and its handedness never changes

Tom, 2026-12-25: "yeah its a time crsytal and chirlaity abc stacking". `docs/DERIVATION_CHAIN_CLEAN.md` (line 20794): "Stacking order (ABC vs ACB) defines
handedness"; (line 20729): two layers are achiral, three make a screw.

A close-packed crystal is a stack of layers in three positions, `A`, `B`, `C`; seen along the stack the positions differ by a third of a turn. The structure factor of
a stack with the weights `p, q, r` is `F = p + ω q + ω² r`, `ω = e^{2πi/3}`. Here the weights are the three faces of a closed universe.

* **`e4_eq_factor`**: `E₄ = 64 |F|²`. **`factor_cube`**: `F³ = −E₆/512 − i (3√3/2) h`, with the handedness `h = (p − q)(q − r)(r − p)` (`hand`). `delta_eq_hand`:
  `Δ = (32 h)²`. So the unevenness of the universe is the strength of the stacking peak, and `√Δ` is its handedness.
* `factor_cycle`, `factor_swap`: moving the names round, `ABC → BCA`, turns `F` by a third; exchanging two of them, `ABC → ACB`, reflects it. `hand_cycle`, `hand_swap`:
  the first keeps the handedness, the second changes its sign. **`hand_eq_zero_iff`**: it is `0` exactly when two layers are alike. `factor_eq_zero_iff`: `F = 0` exactly for
  the round universe.
* **`factor_flow`**: under the flow `F' = −(4/3) s F + (4/3) F̄²`, `s = p + q + r`: the height of the stack damps it, and the last term has the threefold symmetry of the stack.
* **`handedness_kept`**: under the Ricci flow the handedness of a closed universe keeps its sign for the whole life of the universe, for every shape. **`axis_kept`**: one that
  has two equal faces once has two equal faces always. A universe cannot turn from `ABC` to `ACB`.
* `theta_hand`: for the theta universe `h = −H₂H₃H₄/512`. **`hand_flips_S`**, **`hand_flips_T`**, `hand_kept_ST`: each of the two generators of the modular group exchanges two layers
  and flips the handedness; their product, of order three, moves `ABC → BCA` and keeps it.

**Triviality check.** The identities are algebra in `p, q, r`; `F` is the discrete Fourier transform of three numbers. `handedness_kept` has content: a linear equation for `h`, so its sign cannot
change while the universe exists. `hand_flips_*` are the tree's transformations of the theta functions.

What is not here: a crystal. The layers are the three faces of one homogeneous universe, named after the crystallographer's formula, which has the same algebra. Nothing about the weak
force or the handedness of particles (the document's use of the idea) follows.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AbcStacking

open RH.HalphenFlow SPPort Filter Topology Set
open scoped Real MatrixGroups ModularForm

/-! ## 1. The structure factor -/

/-- `ω = e^{2πi/3} = −½ + (√3/2) i`, the phase of one layer. -/
def om : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem om_sq : om ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have h := sqrt_three_sq
  apply Complex.ext
  · simp only [om, pow_two, Complex.mul_re]; linear_combination (-1 / 4) * h
  · simp only [om, pow_two, Complex.mul_im]; ring

/-- Three layers are one turn. -/
theorem om_cube : om ^ 3 = 1 := by
  have h := sqrt_three_sq
  rw [pow_succ, om_sq]
  apply Complex.ext
  · simp only [om, Complex.mul_re, Complex.one_re]; linear_combination (1 / 4) * h
  · simp only [om, Complex.mul_im, Complex.one_im]; ring

/-- **The structure factor** of three layers with the weights `p, q, r`: `p + ω q + ω² r`. -/
def factor (p q r : ℝ) : ℂ := p + om * q + om ^ 2 * r

theorem factor_re (p q r : ℝ) : (factor p q r).re = p - (q + r) / 2 := by
  rw [factor, om_sq]; simp [om]; ring

theorem factor_im (p q r : ℝ) : (factor p q r).im = √3 / 2 * (q - r) := by
  rw [factor, om_sq]; simp [om]; ring

/-- **`ABC → BCA` turns it by a third.** -/
theorem factor_cycle (p q r : ℝ) : factor q r p = om ^ 2 * factor p q r := by
  have h := om_cube
  unfold factor
  linear_combination (-(q : ℂ) - om * r) * h

/-- **`ABC → ACB` reflects it.** -/
theorem factor_swap (p q r : ℝ) : factor p r q = (starRingEnd ℂ) (factor p q r) := by
  apply Complex.ext
  · rw [Complex.conj_re, factor_re, factor_re]; ring
  · rw [Complex.conj_im, factor_im, factor_im]; ring

/-- The handedness of the stack. -/
def hand (p q r : ℝ) : ℝ := (p - q) * (q - r) * (r - p)

theorem hand_cycle (p q r : ℝ) : hand q r p = hand p q r := by unfold hand; ring
theorem hand_swap (p q r : ℝ) : hand p r q = -hand p q r := by unfold hand; ring

/-- **Two layers alike, no handedness**, and only then. -/
theorem hand_eq_zero_iff (p q r : ℝ) : hand p q r = 0 ↔ p = q ∨ q = r ∨ r = p := by
  unfold hand
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-- **`E₄` is the strength of the stacking peak.** -/
theorem e4_eq_factor (p q r : ℝ) : e4 p q r = 64 * Complex.normSq (factor p q r) := by
  have h := sqrt_three_sq
  rw [Complex.normSq_apply, factor_re, factor_im, e4]
  linear_combination (-16 * (q - r) ^ 2) * h

/-- **The cube of the structure factor**: its real part is `E₆` and its imaginary part the handedness. -/
theorem factor_cube (p q r : ℝ) : factor p q r ^ 3 = ⟨-(e6 p q r) / 512, -(3 * √3 / 2 * hand p q r)⟩ := by
  have h := sqrt_three_sq
  have e : factor p q r = ⟨p - (q + r) / 2, √3 / 2 * (q - r)⟩ := Complex.ext (factor_re p q r) (factor_im p q r)
  rw [e, pow_succ, pow_two]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, e6]
    linear_combination (-3 / 4 * (p - (q + r) / 2) * (q - r) ^ 2) * h
  · simp only [Complex.mul_re, Complex.mul_im, hand]
    linear_combination (-(√3) / 8 * (q - r) ^ 3) * h

/-- **`Δ` is the square of the handedness.** -/
theorem delta_eq_hand (p q r : ℝ) : delta p q r = (32 * hand p q r) ^ 2 := rfl

/-- The structure factor vanishes exactly for the round universe. -/
theorem factor_eq_zero_iff (p q r : ℝ) : factor p q r = 0 ↔ p = q ∧ q = r := by
  rw [← Complex.normSq_eq_zero, ← e4_eq_zero_iff, e4_eq_factor]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.1 h).resolve_left (by norm_num)

/-! ## 2. The flow -/

/-- **The structure factor under the flow**: `F' = −(4/3)(p + q + r) F + (4/3) F̄²`. -/
theorem factor_flow {p q r : ℝ → ℝ} {t : ℝ} (h : Halphen p q r t) : HasDerivAt (fun s => factor (p s) (q s) (r s))
    (-(4 / 3) * ((p t + q t + r t : ℝ) : ℂ) * factor (p t) (q t) (r t) + 4 / 3 * (starRingEnd ℂ) (factor (p t) (q t) (r t)) ^ 2) t := by
  obtain ⟨h1, h2, h3⟩ := h
  have ho := om_cube
  refine ((h1.ofReal_comp.fun_add (h2.ofReal_comp.const_mul om)).fun_add (h3.ofReal_comp.const_mul (om ^ 2))).congr_deriv ?_
  have h3' : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt_three_sq
  have e1 : factor (p t) (q t) (r t) = ⟨p t - (q t + r t) / 2, √3 / 2 * (q t - r t)⟩ := Complex.ext (factor_re _ _ _) (factor_im _ _ _)
  have hs := sqrt_three_sq
  rw [e1, om_sq]
  apply Complex.ext
  · simp [om, pow_two]
    linear_combination (1 / 3 * (q t - r t) ^ 2) * hs
  · simp [om, pow_two]
    ring

/-- The handedness of the faces of a universe. -/
def handOf (c : Fin 3 → ℝ) : ℝ := hand (face c 0) (face c 1) (face c 2)

/-- **The handedness of a closed universe is kept by the Ricci flow for its whole life**: at two moments of an open interval it is the same up to a positive factor. -/
theorem handedness_kept {c : ℝ → Fin 3 → ℝ} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hf : RH.VortexJoins.IsRicciFlow (fun s => still (c s)) I {x | Real.sin (x 1) ≠ 0}) :
    ∀ t ∈ I, ∃ k : ℝ, 0 < k ∧ handOf (c t) = k * handOf (c t₀) := by
  rw [isRicciFlow_still_iff] at hf
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun t => (Real.exp (2 * ∑ k, c t k))⁻¹ := ⟨_, rfl⟩
  have hc : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (v t * RH.GravityLaw.BianchiNine.wallForce (c t) i) t := fun t ht i => by
    rw [hv]; exact (hf t ht i).congr_deriv (div_eq_inv_mul _ _)
  have hR := fun t ht => runs_faces (hc t ht)
  have cc : ∀ i, ContinuousOn (fun s => c s i) I := fun i t ht => (hf t ht i).continuousAt.continuousWithinAt
  have cf : ∀ i, ContinuousOn (fun s => face (c s) i) I := fun i =>
    ((continuousOn_const.mul (cc _)).rexp).mul ((continuousOn_const.mul (cc _)).rexp)
  have cv : ContinuousOn v I := by
    rw [hv]
    exact ((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => cc i)).rexp).inv₀ fun t _ => Real.exp_ne_zero _
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => v t * (-4 * (face (c t) 0 + face (c t) 1 + face (c t) 2)) := ⟨_, rfl⟩
  have cg : ContinuousOn g I := by
    rw [hg]; exact cv.mul (continuousOn_const.mul (((cf 0).add (cf 1)).add (cf 2)))
  have dG : ∀ t ∈ I, HasDerivAt (fun t => ∫ s in t₀..t, g s) (g t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right ((cg.mono (hI'.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (cg.stronglyMeasurableAtFilter hI t ht) (cg.continuousAt (hI.mem_nhds ht))
  have dh : ∀ t ∈ I, HasDerivAt (fun s => handOf (c s)) (g t * handOf (c t)) t := fun t ht => by
    have h : HasDerivAt (fun s => (face (c s) 0, face (c s) 1, face (c s) 2)) (v t • field (face (c t) 0, face (c t) 1, face (c t) 2)) t := hR t ht
    have f0 : HasDerivAt (fun s => face (c s) 0) (v t • field (face (c t) 0, face (c t) 1, face (c t) 2)).1 t := by
      have k := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := (face (c t) 0, face (c t) 1, face (c t) 2))).comp_hasDerivAt t h
      exact k
    have g1 : HasDerivAt (fun s => (face (c s) 1, face (c s) 2)) (v t • field (face (c t) 0, face (c t) 1, face (c t) 2)).2 t :=
      (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t h
    have f1 : HasDerivAt (fun s => face (c s) 1) (v t • field (face (c t) 0, face (c t) 1, face (c t) 2)).2.1 t := by
      have k := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (face (c t) 1, face (c t) 2))).comp_hasDerivAt t g1
      exact k
    have f2 : HasDerivAt (fun s => face (c s) 2) (v t • field (face (c t) 0, face (c t) 1, face (c t) 2)).2.2 t := by
      have k := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (face (c t) 1, face (c t) 2))).comp_hasDerivAt t g1
      exact k
    refine (((f0.fun_sub f1).fun_mul (f1.fun_sub f2)).fun_mul (f2.fun_sub f0)).congr_deriv ?_
    rw [hg]
    simp only [field, handOf, hand, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have dk : ∀ t ∈ I, HasDerivAt (fun s => handOf (c s) * Real.exp (-∫ x in t₀..s, g x)) 0 t := fun t ht => by
    refine ((dh t ht).fun_mul (dG t ht).fun_neg.exp).congr_deriv ?_
    ring
  intro t ht
  have key := hI.is_const_of_deriv_eq_zero hI' (fun s hs => (dk s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (dk s hs).deriv) ht ht₀
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at key
  refine ⟨Real.exp (∫ x in t₀..t, g x), Real.exp_pos _, ?_⟩
  rw [← key, mul_comm (handOf (c t)), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Two faces equal once are two faces equal always**: a universe with an axis keeps an axis, and one without never gets one. -/
theorem axis_kept {c : ℝ → Fin 3 → ℝ} {I : Set ℝ} {t₀ t : ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hf : RH.VortexJoins.IsRicciFlow (fun s => still (c s)) I {x | Real.sin (x 1) ≠ 0}) :
    handOf (c t) = 0 ↔ handOf (c t₀) = 0 := by
  obtain ⟨k, hk, h⟩ := handedness_kept hI hI' ht₀ hf t ht
  rw [h, mul_eq_zero, or_iff_right hk.ne']

/-! ## 3. The modular group moves the layers -/

/-- The handedness of the theta universe. -/
theorem theta_hand {u : ℝ} (hu : u < 0) : hand (th0 u) (th1 u) (th2 u) =
    -(ax H₂ (-u / (2 * π)) * ax H₃ (-u / (2 * π)) * ax H₄ (-u / (2 * π))) / 512 := by
  obtain ⟨-, -, h1, h2, h3⟩ := theta_invariants hu
  have h3' : th2 u - th0 u = -(ax H₃ (-u / (2 * π)) / 8) := by linarith
  rw [hand, h2, h1, h3']
  ring

theorem slash_hand (A : SL(2, ℤ)) : (thetaDelta_f ∣[(6 : ℤ)] A) = (H₂ ∣[(2 : ℤ)] A) * ((H₃ ∣[(2 : ℤ)] A) * (H₄ ∣[(2 : ℤ)] A)) := by
  have h34 : ((H₃ * H₄) ∣[(4 : ℤ)] A) = (H₃ ∣[(2 : ℤ)] A) * (H₄ ∣[(2 : ℤ)] A) := by
    simpa using ModularForm.mul_slash_SL2 2 2 A H₃ H₄
  have h234 : ((H₂ * (H₃ * H₄)) ∣[(6 : ℤ)] A) = (H₂ ∣[(2 : ℤ)] A) * ((H₃ * H₄) ∣[(4 : ℤ)] A) := by
    simpa using ModularForm.mul_slash_SL2 2 4 A H₂ (H₃ * H₄)
  rw [thetaDelta_f, h234, h34]

/-- **`S : τ ↦ −1/τ` exchanges two layers and flips the handedness.** -/
theorem hand_flips_S : (thetaDelta_f ∣[(6 : ℤ)] ModularGroup.S) = -thetaDelta_f := by
  rw [slash_hand, H₂_S_action, H₃_S_action, H₄_S_action, thetaDelta_f]
  ring

/-- **`T : τ ↦ τ + 1` exchanges two layers and flips the handedness.** -/
theorem hand_flips_T : (thetaDelta_f ∣[(6 : ℤ)] ModularGroup.T) = -thetaDelta_f := by
  rw [slash_hand, H₂_T_action, H₃_T_action, H₄_T_action, thetaDelta_f]
  ring

/-- **`ST`, of order three, moves `ABC → BCA` and keeps the handedness.** -/
theorem hand_kept_ST : (thetaDelta_f ∣[(6 : ℤ)] (ModularGroup.S * ModularGroup.T)) = thetaDelta_f := by
  rw [SlashAction.slash_mul, hand_flips_S, SlashAction.neg_slash, hand_flips_T, neg_neg]

end RH.AbcStacking

#print axioms RH.AbcStacking.e4_eq_factor
#print axioms RH.AbcStacking.factor_cube
#print axioms RH.AbcStacking.factor_cycle
#print axioms RH.AbcStacking.factor_swap
#print axioms RH.AbcStacking.factor_flow
#print axioms RH.AbcStacking.hand_eq_zero_iff
#print axioms RH.AbcStacking.handedness_kept
#print axioms RH.AbcStacking.axis_kept
#print axioms RH.AbcStacking.theta_hand
#print axioms RH.AbcStacking.hand_flips_S
#print axioms RH.AbcStacking.hand_flips_T
#print axioms RH.AbcStacking.hand_kept_ST
