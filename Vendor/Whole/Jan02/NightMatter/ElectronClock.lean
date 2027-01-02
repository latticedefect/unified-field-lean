import Vendor.Whole.Jan02.NightMatter.OneQuadratic
import Definitions.Def_RH_Lattice_OrderLadder

/-!
# The electron's step in time is half of Frobenius at 2 on its own curve

**Tom's text** (thesis, chapter 6, §6.4.6, list item 114): the electron's curve at 197 has `a₂ = −2` and the angle `θ₂ = 3π/4`, its one rational angle that is not a quarter turn. The item was marked missing.

**What the tree has of it**, named here and not imported (their files rest on 14,700 others):
* `RH.ThesisDirac.rest_is_zeta` (`Dec30/ThesisDirac/OneWilson.lean`): a wave of the one Dirac operator on the network that stands still in space and changes by the factor `t` in a step of time solves it exactly when `t` or `t⁻¹` is a zero of `det(1 − tB + 2t²)`, `B` the step at 2.
* `RH.ThesisDirac.electron_at_rest`, `electron_turns` (`ElectronLine.lean`): the electron at 197 has such a solution with `t = (−1 + i)/2`. It shrinks by `1/√2` and turns by `3π/4` at each step; after four steps it is `−¼` of itself, after eight `1/16`.

**Here the two are Frobenius.**
* **`step_is_half_frobenius`**: for any matrix `B` and `t ≠ 0`, `det(1 − tB + 2t²) = 0` exactly when `2t` is a root of `z² − λz + 2` for a value `λ` of `B`. `q_step`: for the step at `q` it is `qt`.
* **`step_is_horizon`**: for a real value `λ` that says that `t` itself is a horizon, in general complex, of Kerr's hole of mass `λ/4` and spin `√2/2`. This is so at the prime 2 alone: at `q` the step is `2/q` of the horizon.
* `five_points`, `trace_two`: the curve `y² + y = x³ − 5x + 4` has five points over the field of two elements, so its trace of Frobenius at 2 is `−2`. It is `RH.Connect.OrderLadder.E197` (`same_curve`).
* **`electron_clock`**: twice the electron's step, `−1 + i`, is a Frobenius root of that curve at 2. So the step is a horizon of the curve's hole, and the `−1` after four steps is the fourth power of Frobenius, `(−1 + i)⁴ = −4`.

**What it teaches.** At rest, a wave of the network moves in time by Frobenius at 2, scaled: how fast it fades is the size `√q`, and how it turns is the angle. For the electron the angle is three eighths of a turn.

**What it is not.** That the line of the network at 197 belongs to this curve at every prime is not in the tree; here the two agree at 2. The step is that of the operator before any curvature, in units of the lattice. Nothing about a mass.

**Triviality check.** `t² · (z² − λz + 2)` at `z = 1/t`, and a count of four pairs. New is that the two were one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.ElectronClock

open Matrix Complex RH.WeilHodge RH.NightMatter.OneQuadratic

/-! ## A wave at rest -/

section rest
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The step in time at `q`**: `det(1 − tB + qt²) = 0` exactly when `qt` is a root of `z² − λz + q` for a value `λ` of `B`. -/
theorem q_step (B : Matrix ι ι ℂ) {q t : ℂ} (hq : q ≠ 0) (ht : t ≠ 0) :
    (1 - t • B + (q * t ^ 2) • (1 : Matrix ι ι ℂ)).det = 0 ↔ ∃ lam : ℂ, (∃ v : ι → ℂ, v ≠ 0 ∧ B *ᵥ v = lam • v) ∧ (q * t) ^ 2 - lam * (q * t) + q = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have e : ∀ v : ι → ℂ, (1 - t • B + (q * t ^ 2) • (1 : Matrix ι ι ℂ)) *ᵥ v = (1 + q * t ^ 2) • v - t • (B *ᵥ v) := fun v => by
    rw [add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, one_mulVec]; module
  constructor
  · rintro ⟨v, hv, h⟩
    rw [e, sub_eq_zero] at h
    refine ⟨(1 + q * t ^ 2) / t, ⟨v, hv, ?_⟩, by field_simp; ring⟩
    rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · rintro ⟨lam, ⟨v, hv, h⟩, h1⟩
    refine ⟨v, hv, ?_⟩
    have k : 1 + q * t ^ 2 = t * lam := mul_left_cancel₀ hq (by linear_combination h1)
    rw [e, h, smul_smul, k, sub_self]

/-- **At 2 the step is half a Frobenius root.** -/
theorem step_is_half_frobenius (B : Matrix ι ι ℂ) {t : ℂ} (ht : t ≠ 0) :
    (1 - t • B + (2 * t ^ 2) • (1 : Matrix ι ι ℂ)).det = 0 ↔ ∃ lam : ℂ, (∃ v : ι → ℂ, v ≠ 0 ∧ B *ᵥ v = lam • v) ∧ (2 * t) ^ 2 - lam * (2 * t) + 2 = 0 :=
  q_step B two_ne_zero ht

end rest

/-- **And so a horizon**: for a real value `λ` the step `t` solves the horizon equation of the hole with the mass `λ/4` and the spin `√2/2`. -/
theorem step_is_horizon (lam : ℝ) (t : ℂ) :
    (2 * t) ^ 2 - (lam : ℂ) * (2 * t) + 2 = 0 ↔ t ^ 2 - 2 * ((lam / 4 : ℝ) : ℂ) * t + ((√2 / 2 : ℝ) : ℂ) ^ 2 = 0 := by
  have s : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast
  constructor <;> intro h
  · linear_combination (1 / 4 : ℂ) * h + (1 / 4 : ℂ) * s
  · linear_combination 4 * h - s

/-! ## The electron's curve at 2 -/

/-- The curve `y² + y = x³ − 5x + 4` over the whole numbers. -/
def curveZ : WeierstrassCurve ℤ := ⟨0, 0, 1, -5, 4⟩

/-- It is the tree's curve of conductor 197. -/
theorem same_curve : curveZ.map (Int.castRingHom ℚ) = RH.Connect.OrderLadder.E197 := by
  ext <;> simp [curveZ, RH.Connect.OrderLadder.E197]

/-- The curve over the field of two elements. -/
def curve2 : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, -5, 4⟩

theorem curve2_eq : curveZ.map (Int.castRingHom (ZMod 2)) = curve2 := by
  ext <;> simp [curveZ, curve2]

instance : curve2.IsElliptic := ⟨by
  have h : curve2.Δ = 1 := by
    simp only [curve2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    decide
  rw [h]; exact isUnit_one⟩

/-- Every pair is a point. -/
theorem every_pair (x y : ZMod 2) : curve2.toAffine.Nonsingular x y := by
  refine curve2.toAffine.equation_iff_nonsingular.1 ((curve2.toAffine.equation_iff x y).2 ?_)
  show y ^ 2 + 0 * x * y + 1 * y = x ^ 3 + 0 * x ^ 2 + -5 * x + 4
  revert x y; decide

/-- **Five points**: the four pairs and the one at infinity. -/
theorem five_points : curve2.card = 5 := by
  let f : Option (ZMod 2 × ZMod 2) → curve2.toAffine.Point := fun o => match o with
    | none => 0
    | some p => .some p.1 p.2 (every_pair p.1 p.2)
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | ⟨x, y⟩) (_ | ⟨x', y'⟩) h
      · rfl
      · simp [f] at h
      · simp [f] at h
      · simp only [f, WeierstrassCurve.Affine.Point.some.injEq] at h
        rw [h.1, h.2]
    · rintro (_ | ⟨x, y, h⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some (x, y), rfl⟩
  rw [WeierstrassCurve.card, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
  decide

/-- **The trace of Frobenius at 2 is `−2`.** -/
theorem trace_two : curve2.traceOfFrobenius = -2 := by
  rw [WeierstrassCurve.traceOfFrobenius, five_points, Nat.card_zmod]; norm_num

/-- The electron's change in one step of time at rest: the number of `RH.ThesisDirac.electron_at_rest`. -/
def eStep : ℂ := (-1 + I) / 2

/-- **The electron's clock is Frobenius at 2**: twice its step is a Frobenius root of its curve over the field of two elements; the step is a horizon of the curve's hole, of mass `−½` and spin `√2/2`; and after four steps it is `−¼`, the fourth power `−4` of Frobenius over `2⁴`. -/
theorem electron_clock :
    2 * eStep ∈ curveRoots curve2 ∧ (eStep ^ 2 - 2 * (((-2 : ℝ) / 4 : ℝ) : ℂ) * eStep + ((√2 / 2 : ℝ) : ℂ) ^ 2 = 0 ∧ ‖eStep‖ = √2 / 2) ∧
      ((2 * eStep) ^ 4 = -4 ∧ eStep ^ 4 = -(1 / 4)) := by
  have r : (2 * eStep) ^ 2 - ((-2 : ℝ) : ℂ) * (2 * eStep) + 2 = 0 := by
    rw [eStep]; push_cast; linear_combination Complex.I_sq
  have m : 2 * eStep ∈ curveRoots curve2 := by
    rw [mem_frobRoots_iff, trace_two, Nat.card_zmod]
    push_cast at r ⊢
    exact r
  have f : (2 * eStep) ^ 4 = -4 := by
    have e : 2 * eStep = -1 + I := by rw [eStep]; ring
    rw [e]; linear_combination (I ^ 2 - 4 * I + 5) * Complex.I_sq
  refine ⟨m, ⟨(step_is_horizon (-2) eStep).1 r, ?_⟩, f, by linear_combination (1 / 16 : ℂ) * f⟩
  have h := (curve_horizons curve2 m).2
  rwa [mul_div_cancel_left₀ _ (two_ne_zero' ℂ), Nat.card_zmod, Nat.cast_ofNat] at h

/-- So the electron's step is a zero of the network's determinant as soon as the network has the value `−2`. -/
theorem clock_of_value {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} {v : ι → ℂ} (hv : v ≠ 0) (h : B *ᵥ v = (-2 : ℂ) • v) :
    (1 - eStep • B + (2 * eStep ^ 2) • (1 : Matrix ι ι ℂ)).det = 0 := by
  have t0 : eStep ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp [eStep] at this
  refine (step_is_half_frobenius B t0).2 ⟨-2, ⟨v, hv, h⟩, ?_⟩
  rw [eStep]; linear_combination Complex.I_sq

end RH.NightMatter.ElectronClock

end

#print axioms RH.NightMatter.ElectronClock.q_step
#print axioms RH.NightMatter.ElectronClock.step_is_half_frobenius
#print axioms RH.NightMatter.ElectronClock.step_is_horizon
#print axioms RH.NightMatter.ElectronClock.five_points
#print axioms RH.NightMatter.ElectronClock.electron_clock
#print axioms RH.NightMatter.ElectronClock.clock_of_value
