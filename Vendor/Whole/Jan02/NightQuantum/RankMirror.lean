module

public import Vendor.Whole.Jan02.NightQuantum.ZeroMirror
public import OAI.NumberTheory.RankCircuits.Arithmetic
import OAI.NumberTheory.BSD.RADCOM
import OAI.NumberTheory.EllipticRank.Main
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.XL.Modularity

/-!
# The zeros of a curve have the mirror with the sign exactly when its rank is even

For an elliptic curve `E` over `ℚ` let `Λ` be a completed `L`-function, with `Λ(2 − s) = w Λ(s)`. Put its zeros, with multiplicity, on the space `HM Λ` of `ZeroMirror.lean`, with the flow that turns a zero at the height `γ` by `e^{iγt}`.

* **`order_eq_rank`**: the order of `Λ` at the centre is the rank of `E(ℚ)`.
* **`rest_is_rank`**: what the flow leaves at rest has the dimension `rank E(ℚ)`: one state at rest for each independent point of infinite order.
* **`sign_is_rank`**: `w = (−1)^rank`.
* **`curve_mirror`**: the space has an antilinear isometry `J` with `J² = −1` that keeps the flow exactly when the rank is even, and exactly when `w = 1`. One with `J² = 1` it always has (`ZeroMirror.real_always`).
* `every_curve`: for every elliptic curve over `ℚ` there is such a `Λ`. No hypothesis.

**Used by name.** OpenAI's `BSD.RADCOM.main` (the order of `L` at 1 is the rank), `EllipticRank.arithmetic` (every zero of a completion is on the line), `LT.modularity` with `XL.Modularity.completion` (there is a completion). `ZeroMirror.quaternion_iff_even`, `restEquiv`.

**Beside it in the tree.** `RH.DensityFunctional.curveL` is the one `L` of the curve (`eq_curveL`), and `order_curveL_eq_finrank`, `completion_zero_re_eq_one`, `sign_eq_neg_one_pow_rank` say the same of it. They are not imported: their files bring in 42,471 others, and the proof here needs about half of them.
`sign_of_order` is the argument of `RH.NightSpace.CentreBody.sign_is_parity` and of `RH.DensityFunctional.sign_eq_neg_one_pow_order`, written again for the same reason.

**Why it is a `module`.** So Lean reads only the public half of OpenAI's compiled files and not their proofs, 10 GB less; as an ordinary file it did not build under the cap of memory.

**What it teaches.** The rational points of the curve are what stands still on the side of the zeros, and the quantum rule that a mirror with the sign needs its states in pairs is there the rule that the rank is even.

**Triviality check.** Both halves are classical: Kramers' theorem, and that the sign of the functional equation is the parity of the order; that the order is the rank is the theorem of Birch and Swinnerton-Dyer's rank statement, OpenAI's. New is the one statement.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace RH.NightQuantum.RankMirror

open Filter Topology RH.NightQuantum.ZeroMirror
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] {L Λ : ℂ → ℂ} {w : ℂ}

/-- The order of `L` at 1 is the rank. -/
theorem order_L (hL : IsLFunction E L) : analyticOrderAt L 1 = ((Module.finrank ℤ E.toAffine.Point : ℕ) : ℕ∞) := by
  obtain ⟨a, ha, hr⟩ := (OAI.NumberTheory.BSD.RADCOM.main E inferInstance).2 L hL
  have hr' : Module.rank ℤ E.toAffine.Point = (a : Cardinal) := hr
  rw [ha, Module.finrank_eq_of_rank_eq hr']

/-- The factor at infinity is analytic and not zero at 1. -/
theorem factor_at_one {N : ℕ} (hN : 0 < N) :
    AnalyticAt ℂ (fun s : ℂ => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s) 1 ∧
      (N : ℂ) ^ ((1 : ℂ) / 2) * (2 * (Real.pi : ℂ)) ^ (-(1 : ℂ)) * Complex.Gamma 1 ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) (fun s hs => ?_) (hopen.mem_nhds (by simp))
    apply DifferentiableAt.differentiableWithinAt
    refine ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl hN0)).mul
      (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi))).mul ?_
    apply Complex.differentiableAt_Gamma
    intro m hm
    have h := congrArg Complex.re hm
    have hs' : 0 < s.re := hs
    simp at h
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.Gamma_ne_zero_of_re_pos (by simp))
    · rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    · rw [Ne, Complex.cpow_eq_zero_iff]; tauto

/-- **The order of the completed function at the centre is the rank.** -/
theorem order_eq_rank (hΛ : IsCompletion E L Λ) : analyticOrderAt Λ 1 = ((Module.finrank ℤ E.toAffine.Point : ℕ) : ℕ∞) := by
  obtain ⟨N, hN, hform⟩ := hΛ.2.2.1
  obtain ⟨hF, hF1⟩ := factor_at_one hN
  have hev : Λ =ᶠ[𝓝 1] (fun s : ℂ => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s) * L := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by simp)] with s hs
    exact hform s hs
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hF (hΛ.1.1.analyticAt 1), hF.analyticOrderAt_eq_zero.2 hF1, zero_add, order_L E hΛ.1]

/-- The completed function of a curve is one with a mirror, and its zeros are on the line. -/
theorem curve_mirrored (hΛ : IsCompletion E L Λ) (h1 : w = 1 ∨ w = -1) (hw : ∀ s, Λ (2 - s) = w * Λ s) : Mirrored Λ 1 w where
  entire := hΛ.2.1
  nonzero := by
    by_contra h
    push Not at h
    have t : analyticOrderAt Λ 1 = ⊤ := analyticOrderAt_eq_top.2 (Eventually.of_forall h)
    rw [order_eq_rank E hΛ] at t
    exact ENat.natCast_ne_top _ t
  sign := by rcases h1 with h | h <;> rw [h] <;> norm_num
  eqn s := by rw [Complex.ofReal_one, mul_one]; exact hw s
  line s hs := (OAI.NumberTheory.EllipticRank.arithmetic E inferInstance).2.1 L Λ hΛ s hs

theorem natOrder_eq_rank (hΛ : IsCompletion E L Λ) : analyticOrderNatAt Λ ((1 : ℝ) : ℂ) = Module.finrank ℤ E.toAffine.Point := by
  rw [Complex.ofReal_one, analyticOrderNatAt, order_eq_rank E hΛ]; rfl

/-- **What the flow of the zeros leaves at rest has the dimension of the rank.** -/
theorem rest_is_rank (hΛ : IsCompletion E L Λ) (h1 : w = 1 ∨ w = -1) (hw : ∀ s, Λ (2 - s) = w * Λ s) :
    Module.finrank ℂ (rest (height Λ)) = Module.finrank ℤ E.toAffine.Point := by
  have h := curve_mirrored E hΛ h1 hw
  have := h.finite_centre
  have : Fintype (Zero (height Λ)) := Fintype.ofFinite _
  rw [(restEquiv (height Λ)).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_congr h.centre, Nat.card_eq_fintype_card, Fintype.card_fin, natOrder_eq_rank E hΛ]

/-- If `Λ(2 − s) = w Λ(s)` and `Λ` has the order `m` at 1, then `w = (−1)^m`. -/
private theorem sign_of_order (hA : AnalyticAt ℂ Λ 1) (hw : ∀ s, Λ (2 - s) = w * Λ s) {m : ℕ} (hm : analyticOrderAt Λ 1 = m) : w = (-1) ^ m := by
  obtain ⟨g, hg, h0, k⟩ := hA.analyticOrderAt_eq_natCast.1 hm
  have r : Tendsto (fun z : ℂ => 2 - z) (𝓝 1) (𝓝 1) := (by fun_prop : Continuous fun z : ℂ => 2 - z).tendsto' 1 1 (by norm_num)
  have z0 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (-1 : ℂ) ^ m * g (2 - z) - w * g z = 0 := by
    filter_upwards [nhdsWithin_le_nhds k, nhdsWithin_le_nhds (r.eventually k), self_mem_nhdsWithin] with z k1 k2 k3
    have hz : (z - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 k3)
    have e := hw z
    rw [k1, k2, smul_eq_mul, smul_eq_mul, show (2 - z - 1 : ℂ) = -(z - 1) by ring, neg_pow] at e
    apply mul_left_cancel₀ hz
    linear_combination e
  have c1 : Tendsto (fun z : ℂ => (-1 : ℂ) ^ m * g (2 - z) - w * g z) (𝓝 1) (𝓝 ((-1 : ℂ) ^ m * g 1 - w * g 1)) :=
    ((hg.continuousAt.tendsto.comp r).const_mul _).sub (hg.continuousAt.tendsto.const_mul _)
  have e := tendsto_nhds_unique (c1.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (z0.mono fun _ h => h.symm))
  exact (mul_right_cancel₀ h0 (sub_eq_zero.1 e)).symm

/-- **The sign of the functional equation is the parity of the rank.** -/
theorem sign_is_rank (hΛ : IsCompletion E L Λ) (hw : ∀ s, Λ (2 - s) = w * Λ s) : w = (-1) ^ Module.finrank ℤ E.toAffine.Point :=
  sign_of_order (hΛ.2.1.analyticAt 1) hw (order_eq_rank E hΛ)

/-- **The zeros of `L(E, s)` have a mirror with the square `−1` exactly when the rank of `E(ℚ)` is even, and exactly when the sign of the functional equation is `1`.** -/
theorem curve_mirror (hΛ : IsCompletion E L Λ) (h1 : w = 1 ∨ w = -1) (hw : ∀ s, Λ (2 - s) = w * Λ s) :
    ((∃ J : HM Λ →ₛₗ[starRingEnd ℂ] HM Λ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn (height Λ) t a) = turn (height Λ) t (J a)) ∧ ∀ a, J (J a) = -a) ↔
        Even (Module.finrank ℤ E.toAffine.Point)) ∧ (Even (Module.finrank ℤ E.toAffine.Point) ↔ w = 1) := by
  refine ⟨?_, ?_⟩
  · rw [quaternion_iff_even (curve_mirrored E hΛ h1 hw), natOrder_eq_rank E hΛ]
  · rw [sign_is_rank E hΛ hw, neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)]

/-- **Every elliptic curve over `ℚ`.** -/
theorem every_curve : ∃ L Λ : ℂ → ℂ, IsCompletion E L Λ ∧ Module.finrank ℂ (rest (height Λ)) = Module.finrank ℤ E.toAffine.Point ∧
    ((∃ J : HM Λ →ₛₗ[starRingEnd ℂ] HM Λ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn (height Λ) t a) = turn (height Λ) t (J a)) ∧ ∀ a, J (J a) = -a) ↔
      Even (Module.finrank ℤ E.toAffine.Point)) := by
  obtain ⟨L, Λ, hΛ⟩ := XL.Modularity.completion LT.modularity E inferInstance
  obtain ⟨w, h1, hw⟩ := hΛ.2.2.2
  exact ⟨L, Λ, hΛ, rest_is_rank E hΛ h1 hw, (curve_mirror E hΛ h1 hw).1⟩

end RH.NightQuantum.RankMirror

#print axioms RH.NightQuantum.RankMirror.order_eq_rank
#print axioms RH.NightQuantum.RankMirror.rest_is_rank
#print axioms RH.NightQuantum.RankMirror.sign_is_rank
#print axioms RH.NightQuantum.RankMirror.curve_mirror
#print axioms RH.NightQuantum.RankMirror.every_curve
