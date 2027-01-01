import Vendor.Whole.Dec31.MeetIntegers.Dense

/-!
# The space of the zeros is quaternionic, and its quaternion commutes with the flow

Tom, 2026-12-31: "keep going on gln".

constantterm/gln's Hilbert space of rational points `H1` (`Challenge.lean` line 18879) carries, in their accepted statements, a cup form
`ω` and an antilinear `J` with `ω u v = ⟪J u, v⟫`:
* `RationalPointsDuality.star` (line 18998): `J` does not increase norms and commutes with the flow `U`, is an isometry with `J (J u) = −u`
  on the parts of conjugate representations, and pairs each representation with its conjugate;
* `ZerosArePoints₂.quaternions` (line 19008): `J` is an antiunitary with `J² = −1`, a quaternionic structure;
* `IsCup.alternating` (line 18972): `ω v v = 0`.

Here the same structure is built on the zeros' side, on `H = ℓ²(zeros of ξ)` with its flow `turn` (`Eigen.lean`). The zeros come in pairs
`ρ`, `1 − ρ`, with ordinates `γ`, `−γ` (`reflect`, `ord_reflect`), and no zero is real (`ord_ne_zero`). Put
`J a (ρ) = sign(γ_ρ) · conj (a (1 − ρ))`.

* **`norm_quat`**: `J` is an isometry.
* **`quat_quat`**: `J (J a) = −a`. The sign makes it `−1`, not `+1`: a quaternionic structure, not a real one.
* **`quat_add`, `quat_smul`**: `J` is additive and antilinear.
* **`quat_turn`**: `J` commutes with the flow, `J (turn t a) = turn t (J a)`.
* **`quat_eigen`**: so `J` sends an eigenvector at `γ` to one at `−γ`: it pairs the zero `½ + iγ` with `½ − iγ`, the functional equation.
* **`cup_alternating`**: the form `ω u v = ⟪J u, v⟫` has `ω v v = 0`, gln's `IsCup.alternating`; and **`cup_turn`**: the flow keeps it.

**Where it comes from.** The functional equation `ξ(1 − s) = ξ(s)` and the absence of real zeros. It holds whatever the multiplicities.
In gln the quaternion is on the points' side, and the statement is that the points' flow has it. Here it is on the zeros' side, where it
is proved.

**Triviality check.** `J² = −1` needs the sign `sign(γ)` and that `1 − ρ ≠ ρ` for every zero (`reflect_ne`). Without the sign, `J² = +1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.Quaternion

open RH.MeetIntegers Complex
open RH.SorryFill.TowerLimitClosed (reflect reflect_reflect)

/-- The sign of the ordinate of a zero: `1` above the axis, `−1` below. -/
def sgn (ρ : Z) : ℂ := if 0 < ord ρ then 1 else -1

theorem sgn_reflect (ρ : Z) : sgn (reflect ρ) = -sgn ρ := by
  unfold sgn
  rw [ord_reflect]
  rcases lt_or_gt_of_ne (ord_ne_zero ρ) with h | h
  · rw [if_pos (by linarith), if_neg (by linarith)]; ring
  · rw [if_neg (by linarith), if_pos h]

theorem norm_sgn (ρ : Z) : ‖sgn ρ‖ = 1 := by unfold sgn; split_ifs <;> simp

theorem conj_sgn (ρ : Z) : (starRingEnd ℂ) (sgn ρ) = sgn ρ := by unfold sgn; split_ifs <;> simp

/-- The reflection `ρ ↦ 1 − ρ` as a permutation of the zeros. -/
def refl : Equiv.Perm Z := Function.Involutive.toPerm reflect reflect_reflect

theorem p_pos : 0 < (2 : ENNReal).toReal := by rw [two_toReal]; norm_num

/-- **The quaternion**: `J a (ρ) = sign(γ_ρ) · conj (a (1 − ρ))`. -/
def quat (a : H) : H :=
  ⟨fun ρ => sgn ρ * (starRingEnd ℂ) (a (reflect ρ)), (memℓp_gen_iff p_pos).2 (by
    have h := (memℓp_gen_iff (p := 2) p_pos).1 a.2
    have h' : Summable fun ρ => ‖a (reflect ρ)‖ ^ (2 : ENNReal).toReal :=
      (refl.summable_iff (f := fun ρ => ‖a ρ‖ ^ (2 : ENNReal).toReal)).2 h
    simpa only [norm_mul, norm_sgn, one_mul, Complex.norm_conj] using h')⟩

theorem quat_apply (a : H) (ρ : Z) : quat a ρ = sgn ρ * (starRingEnd ℂ) (a (reflect ρ)) := rfl

/-- **`J` is an isometry.** -/
theorem norm_quat (a : H) : ‖quat a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) p_pos (quat a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) p_pos a
  have e : ‖quat a‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal := by
    rw [h1, h2]
    have : (fun ρ => ‖quat a ρ‖ ^ (2 : ENNReal).toReal) = fun ρ => ‖a (refl ρ)‖ ^ (2 : ENNReal).toReal := by
      funext ρ; rw [quat_apply, norm_mul, norm_sgn, one_mul, Complex.norm_conj]; rfl
    rw [this]
    exact refl.tsum_eq (fun ρ => ‖a ρ‖ ^ (2 : ENNReal).toReal)
  rw [two_toReal] at e
  exact (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 e

/-- **`J² = −1`**: a quaternionic structure. -/
theorem quat_quat (a : H) : quat (quat a) = -a := by
  ext ρ
  rw [quat_apply, quat_apply, reflect_reflect, map_mul, conj_sgn, Complex.conj_conj, ← mul_assoc, sgn_reflect]
  show sgn ρ * -sgn ρ * a ρ = -(a ρ)
  have : sgn ρ * sgn ρ = 1 := by unfold sgn; split_ifs <;> ring
  linear_combination (-(a ρ)) * this

/-- `J` is additive. -/
theorem quat_add (a b : H) : quat (a + b) = quat a + quat b := by
  ext ρ
  show sgn ρ * (starRingEnd ℂ) ((a + b) (reflect ρ)) = sgn ρ * (starRingEnd ℂ) (a (reflect ρ)) + sgn ρ * (starRingEnd ℂ) (b (reflect ρ))
  rw [lp.coeFn_add, Pi.add_apply, map_add, mul_add]

/-- `J` is antilinear. -/
theorem quat_smul (c : ℂ) (a : H) : quat (c • a) = (starRingEnd ℂ) c • quat a := by
  ext ρ
  show sgn ρ * (starRingEnd ℂ) ((c • a) (reflect ρ)) = (starRingEnd ℂ) c * (sgn ρ * (starRingEnd ℂ) (a (reflect ρ)))
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]; ring

/-- **`J` commutes with the flow.** -/
theorem quat_turn (t : ℝ) (a : H) : quat (turn t a) = turn t (quat a) := by
  ext ρ
  rw [quat_apply, turn_apply, turn_apply, quat_apply, map_mul, ord_reflect, ← Complex.exp_conj]
  have : (starRingEnd ℂ) (((-ord ρ * t : ℝ) : ℂ) * I) = ((ord ρ * t : ℝ) : ℂ) * I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [this]; ring

/-- **`J` pairs `½ + iγ` with `½ − iγ`.** An eigenvector of the flow at `γ` goes to one at `−γ`. -/
theorem quat_eigen {l : ℝ} {v : H} (h : ∀ t, turn t v = Complex.exp ((l * t : ℝ) * I) • v) (t : ℝ) :
    turn t (quat v) = Complex.exp ((-l * t : ℝ) * I) • quat v := by
  rw [← quat_turn, h t, quat_smul, ← Complex.exp_conj]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem inner_eq (u v : H) : inner ℂ u v = ∑' ρ, (starRingEnd ℂ) (u ρ) * v ρ := by
  rw [lp.inner_eq_tsum]; exact tsum_congr fun ρ => by simp only [RCLike.inner_apply]; ring

/-- **The cup form is alternating**: `⟪J v, v⟫ = 0`, gln's `IsCup.alternating`. The terms at `ρ` and `1 − ρ` cancel. -/
theorem cup_alternating (v : H) : inner ℂ (quat v) v = 0 := by
  rw [inner_eq]
  set f : Z → ℂ := fun ρ => (starRingEnd ℂ) (quat v ρ) * v ρ with hf
  have hterm : ∀ ρ, f (refl ρ) = -f ρ := fun ρ => by
    simp only [hf, quat_apply, map_mul, conj_sgn, Complex.conj_conj]
    show sgn (reflect ρ) * v (reflect (reflect ρ)) * v (reflect ρ) = -(sgn ρ * v (reflect ρ) * v ρ)
    rw [reflect_reflect, sgn_reflect]; ring
  have h1 : ∑' ρ, f ρ = ∑' ρ, f (refl ρ) := (refl.tsum_eq f).symm
  have h2 : ∑' ρ, f (refl ρ) = -∑' ρ, f ρ := by rw [tsum_congr hterm, tsum_neg]
  have : ∑' ρ, f ρ = -∑' ρ, f ρ := h1.trans h2
  exact (by linear_combination this / 2 : ∑' ρ, f ρ = 0)

/-- **The flow keeps the cup form.** -/
theorem cup_turn (t : ℝ) (u v : H) : inner ℂ (quat (turn t u)) (turn t v) = inner ℂ (quat u) v := by
  rw [quat_turn]
  have hu : ∀ w : H, inner ℂ (turn t w) (turn t v) = inner ℂ w v := fun w => by
    rw [inner_eq, inner_eq]
    refine tsum_congr fun ρ => ?_
    rw [turn_apply, turn_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have : Complex.exp ((ord ρ * t : ℝ) * -I) * Complex.exp ((ord ρ * t : ℝ) * I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    linear_combination ((starRingEnd ℂ) (w ρ) * v ρ) * this
  exact hu (quat u)

end RH.MeetIntegers.Quaternion
