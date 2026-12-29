import Vendor.Whole.Dec29.EraKnot.Words
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.HypClasses
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Eras
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# A closed cycle of the billiard near the bang turns the discriminant

Tom, 2026-12-29: "the whole point is the physics=number theory".

**Physics.** Near a spacelike singularity the universe bounces in Hartnoll's billiard, epoch after epoch and era after era. The number of epochs in an era is `epochs u` (`RH.GravityLaw.GaussErgodic`), the next era is read off by the Gauss map,
and a cycle that repeats is a periodic point `x` of it (`PerT`). Its matrix is `Pm x⁻¹ n = ∏ (a 1; 1 0)` (`RH.GravityLaw.ClassicalLimit`), and the cycles are the hyperbolic classes of the modular group (`orbitClasses`, `cd_hyp`).

**Number theory.** A cycle is a closed geodesic, and so a closed path of lattices `ℤ w₁(s) + ℤ w₂(s)` (`cycle_closed`: after one period the basis has changed by the matrix of the cycle). The discriminant `latticeDelta` is a function of the
lattice that is never zero, so along the cycle it runs round zero a whole number of times (`Winds`, `Winds.unique`).

* **`cycle_winds`**: for the matrix of any cycle that number is its number of turns, `Turns` (Rademacher's function).
* **`era_knot`**: for a cycle of `2m` eras it is `a₀ − a₁ + a₂ − … − a_{2m−1}`, `aᵢ` the number of Kasner epochs in the `i`-th era. **`odd_cycle`**: a cycle of an odd number of eras, run twice, has `0`.
* **`two_eras`**: the cycle with eras of `a` epochs and `1` epoch has `a − 1`, so every whole number `≥ 0` occurs.
* **`trefoil`**: `1728 Δ = g₄³ − g₆²`. So the path `(g₄, g₆)` of a cycle never meets the curve `cube = square`, whose link is the trefoil knot, and runs round it that many times. That this winding is the linking number with the trefoil is
  Ghys's theorem (2007); for these cycles it is proved in `RH.GhysLink` (`ghys`, `turns_eq_linking`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EraKnot

open Complex Set RH.GravityLaw.ClassicalLimit RH.BilliardBound RH.GravityLaw.GaussErgodic
open scoped UpperHalfPlane

/-! ## 1. Going round zero -/

/-- The path `D`, closed after `P`, runs round zero `k` times: it has a continuous logarithm that grows by `2πi k`. -/
def Winds (D : ℝ → ℂ) (P : ℝ) (k : ℤ) : Prop := ∃ l : ℝ → ℂ, Continuous l ∧ (∀ s, cexp (l s) = D s) ∧ ∀ s, l (s + P) = l s + 2 * Real.pi * I * k

theorem Winds.closed {D : ℝ → ℂ} {P : ℝ} {k : ℤ} (h : Winds D P k) (s : ℝ) : D (s + P) = D s := by
  obtain ⟨l, -, e, p⟩ := h
  rw [← e, ← e, p, Complex.exp_add, show (2 : ℂ) * Real.pi * I * k = k * (2 * Real.pi * I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The number is determined by the path. -/
theorem Winds.unique {D : ℝ → ℂ} {P : ℝ} {k k' : ℤ} (h : Winds D P k) (h' : Winds D P k') : k = k' := by
  obtain ⟨l, c, e, p⟩ := h
  obtain ⟨l', c', e', p'⟩ := h'
  have q := const_of_exp (s := univ) isPreconnected_univ (f := fun s => l s - l' s) (c.sub c').continuousOn (fun s _ => by
    rw [Complex.exp_sub, e, e', div_self]; rw [← e s]; exact Complex.exp_ne_zero _) (mem_univ (0 + P)) (mem_univ (0 : ℝ))
  rw [p, p'] at q
  have b : (2 * Real.pi * I : ℂ) * ((k : ℂ) - k') = 0 := by linear_combination q
  rcases mul_eq_zero.1 b with z | z
  · exact absurd z (by simp [Real.pi_ne_zero])
  · exact_mod_cast sub_eq_zero.1 z

/-! ## 2. The path of lattices of a cycle -/

/-- The discriminant of the lattice `ℤ w₁ + ℤ w₂`. -/
def latticeDelta (w₁ w₂ : ℂ) : ℂ := (w₂ ^ 12)⁻¹ * ModularForm.eta (w₁ / w₂) ^ 24

/-- `y` is the fixed point of `M` in front, with the eigenvalue `l > 1`. -/
structure Axis (M : M2) (y l : ℝ) : Prop where
  pos : Pos M
  low : 0 < M 1 0
  top : (M 0 0 : ℝ) * y + M 0 1 = l * y
  bot : (M 1 0 : ℝ) * y + M 1 1 = l
  big : 1 < l

/-- The other fixed point. -/
def back (M : M2) (l : ℝ) : ℝ := (l⁻¹ - M 1 1) / M 1 0

/-- The basis at the time `s`: the geodesic from `back` to `y`, `e^s` times the one eigenvector and `e^{−s}` times the other. -/
def w₂ (s : ℝ) : ℂ := (Real.exp s : ℂ) * I + (Real.exp (-s) : ℂ)
def w₁ (M : M2) (y l s : ℝ) : ℂ := (y : ℂ) * ((Real.exp s : ℂ) * I) + (back M l : ℂ) * (Real.exp (-s) : ℂ)

theorem w₂_re (s : ℝ) : (w₂ s).re = Real.exp (-s) := by simp only [w₂, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
theorem w₂_im (s : ℝ) : (w₂ s).im = Real.exp s := by simp only [w₂, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
theorem w₂_ne (s : ℝ) : w₂ s ≠ 0 := fun h => by have := w₂_re s; rw [h, zero_re] at this; exact absurd this (Real.exp_pos _).ne
theorem w₂_slit (s : ℝ) : w₂ s ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by rw [w₂_re]; exact Real.exp_pos _))
theorem w₂_cont : Continuous w₂ := by unfold w₂; fun_prop
theorem w₁_cont (M : M2) (y l : ℝ) : Continuous (w₁ M y l) := by unfold w₁; fun_prop
theorem w₂_arg (s : ℝ) : |arg (w₂ s)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [w₂_re]; exact Real.exp_pos _))

namespace Axis

variable {M : M2} {y l : ℝ} (A : Axis M y l)
include A

theorem low' : (0 : ℝ) < M 1 0 := by exact_mod_cast A.low
theorem l0 : 0 < l := one_pos.trans A.big

theorem trace_eq : (M 0 0 : ℝ) + M 1 1 = l + l⁻¹ := by
  have c := A.low'.ne'
  have l0 := A.l0.ne'
  have dt : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast A.pos.det
  have h1 := A.top
  have h2 := A.bot
  have : ((M 0 0 : ℝ) + M 1 1) * l = l * l + 1 := by linear_combination (M 1 0 : ℝ) * h1 - ((M 0 0 : ℝ) - l) * h2 + dt
  field_simp; linarith

theorem back_bot : (M 1 0 : ℝ) * back M l + M 1 1 = l⁻¹ := by
  have c := A.low'.ne'
  rw [back]; field_simp; ring

theorem back_top : (M 0 0 : ℝ) * back M l + M 0 1 = l⁻¹ * back M l := by
  have c := A.low'.ne'
  have l0 := A.l0.ne'
  have dt : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast A.pos.det
  have t := A.trace_eq
  have b := A.back_bot
  have k : (M 1 0 : ℝ) * ((M 0 0 : ℝ) * back M l + M 0 1 - l⁻¹ * back M l) = 0 := by
    have : l⁻¹ * l = 1 := inv_mul_cancel₀ l0
    linear_combination ((M 0 0 : ℝ) - l⁻¹) * b - dt + l⁻¹ * t + this
  rcases mul_eq_zero.1 k with h | h
  · exact absurd h c
  · linarith

theorem front : back M l < y := by
  have c := A.low'
  have b := A.back_bot
  have h := A.bot
  have : l⁻¹ < l := (inv_lt_one_of_one_lt₀ A.big).trans A.big
  nlinarith

/-- The lattice does have a point of the upper half plane. -/
theorem tau_im (s : ℝ) : 0 < (w₁ M y l s / w₂ s).im := by
  have n := normSq_pos.2 (w₂_ne s)
  have e : (w₁ M y l s / w₂ s).im = (y - back M l) / normSq (w₂ s) := by
    have r : (w₁ M y l s).re = back M l * Real.exp (-s) := by simp only [w₁, add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
    have i : (w₁ M y l s).im = y * Real.exp s := by simp only [w₁, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
    rw [div_im, w₂_re, w₂_im, r, i, ← sub_div]; congr 1
    have : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (y - back M l) * this
  rw [e]
  exact div_pos (sub_pos.2 A.front) n

/-- **After one period the basis has changed by the matrix**, so the lattice is the same. -/
theorem cycle_closed (s : ℝ) : w₁ M y l (s + Real.log l) = (M 0 0 : ℂ) * w₁ M y l s + M 0 1 * w₂ s ∧ w₂ (s + Real.log l) = (M 1 0 : ℂ) * w₁ M y l s + M 1 1 * w₂ s := by
  have e1 : Real.exp (s + Real.log l) = l * Real.exp s := by rw [Real.exp_add, Real.exp_log A.l0]; ring
  have e2 : Real.exp (-(s + Real.log l)) = l⁻¹ * Real.exp (-s) := by rw [neg_add, Real.exp_add, Real.exp_neg (Real.log l), Real.exp_log A.l0]; ring
  have h1 : ((M 0 0 : ℂ) * y + M 0 1) = l * y := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) A.top
  have h2 : ((M 1 0 : ℂ) * y + M 1 1) = l := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) A.bot
  have h3 : ((M 0 0 : ℂ) * back M l + M 0 1) = ((l⁻¹ : ℝ) : ℂ) * back M l := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) A.back_top
  have h4 : ((M 1 0 : ℂ) * back M l + M 1 1) = ((l⁻¹ : ℝ) : ℂ) := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) A.back_bot
  constructor
  · simp only [w₁, w₂, e1, e2, ofReal_mul]
    linear_combination -((Real.exp s : ℂ) * I) * h1 - (Real.exp (-s) : ℂ) * h3
  · simp only [w₁, w₂, e1, e2, ofReal_mul]
    linear_combination -((Real.exp s : ℂ) * I) * h2 - (Real.exp (-s) : ℂ) * h4

/-- **Along the cycle the discriminant runs round zero as often as its matrix turns `log Δ`.** -/
theorem cycle_winds {k : ℤ} (T : Turns M k) : Winds (fun s => latticeDelta (w₁ M y l s) (w₂ s)) (Real.log l) k := by
  refine ⟨fun s => logD (w₁ M y l s / w₂ s) - 12 * log (w₂ s), ?_, fun s => ?_, fun s => ?_⟩
  · refine Continuous.sub ?_ (continuous_const.mul (w₂_cont.clog w₂_slit))
    exact logD_cont.comp_continuous ((w₁_cont M y l).div w₂_cont w₂_ne) A.tau_im
  · have h := exp_logD (UpperHalfPlane.mk (w₁ M y l s / w₂ s) (A.tau_im s))
    simp only at h
    rw [Complex.exp_sub, h, show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, exp_log (w₂_ne s), div_eq_mul_inv, mul_comm]
    rfl
  · obtain ⟨c1, c2⟩ := A.cycle_closed s
    have w0 := w₂_ne s
    have im := A.tau_im s
    set τ := w₁ M y l s / w₂ s with hτ
    have t1 : w₁ M y l s = τ * w₂ s := by rw [hτ, div_mul_cancel₀ _ w0]
    have j : w₂ (s + Real.log l) = jC M τ * w₂ s := by rw [c2, t1, jC]; ring
    have j0 := jC_ne T.1 im
    have m : w₁ M y l (s + Real.log l) / w₂ (s + Real.log l) = mobC M τ := by
      rw [c1, j, t1, mobC, show (M 0 0 : ℂ) * (τ * w₂ s) + M 0 1 * w₂ s = ((M 0 0 : ℂ) * τ + M 0 1) * w₂ s by ring, mul_div_mul_right _ _ w0]
    have L : log (w₂ (s + Real.log l)) = log (jC M τ) + log (w₂ s) := by
      refine eq_of_exp ?_ ?_
      · rw [Complex.exp_add, exp_log j0, exp_log w0, exp_log (w₂_ne _), j]
      · have a := abs_lt.1 (w₂_arg (s + Real.log l))
        have b := abs_lt.1 (w₂_arg s)
        have c := jC_arg T.1 im
        simp only [add_im, log_im]
        rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
    change logD (w₁ M y l (s + Real.log l) / w₂ (s + Real.log l)) - 12 * log (w₂ (s + Real.log l)) = _
    rw [m, T.2 τ im, L]; ring

/-- **The cycle and the trefoil**: `1728` times the discriminant of the lattice is `g₄³ − g₆²`, with `g₄ = w₂⁻⁴ E₄` and `g₆ = w₂⁻⁶ E₆`. -/
theorem trefoil (s : ℝ) : 1728 * latticeDelta (w₁ M y l s) (w₂ s) =
    ((w₂ s ^ 4)⁻¹ * ModularForm.E₄ (UpperHalfPlane.mk _ (A.tau_im s))) ^ 3 - ((w₂ s ^ 6)⁻¹ * ModularForm.E₆ (UpperHalfPlane.mk _ (A.tau_im s))) ^ 2 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.mk _ (A.tau_im s))
  have h' : ModularForm.eta (w₁ M y l s / w₂ s) ^ 24 = (ModularForm.E₄ (UpperHalfPlane.mk _ (A.tau_im s)) ^ 3 - ModularForm.E₆ (UpperHalfPlane.mk _ (A.tau_im s)) ^ 2) / 1728 := h
  rw [latticeDelta, h']
  have w0 := w₂_ne s
  field_simp

/-- It never meets the curve `cube = square`. -/
theorem off_trefoil (s : ℝ) : ((w₂ s ^ 4)⁻¹ * ModularForm.E₄ (UpperHalfPlane.mk _ (A.tau_im s))) ^ 3 ≠ ((w₂ s ^ 6)⁻¹ * ModularForm.E₆ (UpperHalfPlane.mk _ (A.tau_im s))) ^ 2 := fun h => by
  have t := A.trefoil s
  rw [h, sub_self] at t
  have n : latticeDelta (w₁ M y l s) (w₂ s) ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 12 (w₂_ne s))) (ModularForm.discriminant_ne_zero (UpperHalfPlane.mk _ (A.tau_im s)))
  exact n (by simpa using t)

end Axis

/-! ## 3. The cycles of the billiard -/

/-- The number of Kasner epochs in the `i`-th era of the cycle of `x`. -/
def eraLen (x : ℝ) (i : ℕ) : ℤ := (epochs (gaussMap^[i] x)⁻¹ : ℤ)

theorem eraLen_eq {x : ℝ} (hx : x ∈ PerT) (i : ℕ) : eraLen x i = ⌊cq x⁻¹ i⌋ := by
  have h := orbT_mem hx i
  have h1 : 1 ≤ (gaussMap^[i] x)⁻¹ := (one_le_inv₀ h.1).2 h.2.le
  rw [eraLen, epochs_eq h1, cq_inv, Int.natCast_floor_eq_floor (by linarith)]

/-- The matrix of a cycle of `n` eras has its axis. -/
theorem axis_of_cycle {x : ℝ} (hx : x ∈ PerT) {m : ℕ} (hm : 0 < m) (h : gaussMap^[2 * m] x = x) : Axis (Pm x⁻¹ (2 * m)) x⁻¹ (dn (Pm x⁻¹ (2 * m)) x⁻¹) := by
  have hi := inv_irr (orbT_mem hx)
  have u := un_Pm x⁻¹ (2 * m)
  have x0 : 0 < x⁻¹ := inv_pos.2 hx.1.1
  have P := (turns_Pm x0 m).1
  have big : 1 < dn (Pm x⁻¹ (2 * m)) x⁻¹ := by
    rw [dn_orbit (orbT_mem hx) h]
    have := three_halves_le_mult (n := 2 * m) (by omega) (show x ∈ RH.GravityLaw.ClassicalLimit.Fix (2 * m) from ⟨hx.1, h⟩)
    linarith
  have fr := fix_rel u hi (mob_orbit (orbT_mem hx) h)
  exact ⟨P, lt_of_le_of_ne P.c (lower_ne_zero u big.ne' (by linarith)).symm, fr, rfl, big⟩

/-- **Physics = number theory, for one cycle.** Along a cycle of `2m` eras near the bang the discriminant of the lattice runs round zero `a₀ − a₁ + a₂ − … − a_{2m−1}` times, `aᵢ` the number of Kasner epochs in the `i`-th era. -/
theorem era_knot {x : ℝ} (hx : x ∈ PerT) {m : ℕ} (hm : 0 < m) (h : gaussMap^[2 * m] x = x) :
    Winds (fun s => latticeDelta (w₁ (Pm x⁻¹ (2 * m)) x⁻¹ (dn (Pm x⁻¹ (2 * m)) x⁻¹) s) (w₂ s)) (Real.log (dn (Pm x⁻¹ (2 * m)) x⁻¹)) (∑ i ∈ Finset.range m, (eraLen x (2 * i) - eraLen x (2 * i + 1))) := by
  simp only [eraLen_eq hx]
  exact (axis_of_cycle hx hm h).cycle_winds (turns_Pm (inv_pos.2 hx.1.1) m)

/-- **A cycle of an odd number of eras, run twice, does not run round zero.** -/
theorem odd_cycle {x : ℝ} (hx : x ∈ PerT) (ho : _root_.Odd (perT x)) :
    Winds (fun s => latticeDelta (w₁ (Pm x⁻¹ (2 * perT x)) x⁻¹ (dn (Pm x⁻¹ (2 * perT x)) x⁻¹) s) (w₂ s)) (Real.log (dn (Pm x⁻¹ (2 * perT x)) x⁻¹)) 0 := by
  have f := perT_fix x
  have h2 : gaussMap^[2 * perT x] x = x := by rw [two_mul, Function.iterate_add_apply, f, f]
  have k := era_knot hx (perT_pos hx) h2
  convert k using 1
  have per : ∀ i, eraLen x (perT x + i) = eraLen x i := fun i => by rw [eraLen, eraLen, add_comm, Function.iterate_add_apply, f]
  have e : ∀ n : ℕ, ∑ i ∈ Finset.range n, (eraLen x (2 * i) - eraLen x (2 * i + 1)) = ∑ j ∈ Finset.range (2 * n), (-1) ^ j * eraLen x j := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, pow_mul]; ring
  rw [e, two_mul, Finset.sum_range_add]
  have s : ∀ i, (-1 : ℤ) ^ (perT x + i) * eraLen x (perT x + i) = -((-1) ^ i * eraLen x i) := fun i => by rw [per, pow_add, ho.neg_one_pow]; ring
  simp only [s, Finset.sum_neg_distrib]; ring

/-! ## 4. Every whole number occurs -/

/-- **The cycle with eras of `a` epochs and of one epoch runs round zero `a − 1` times.** `x² = a x + a` is the cycle `bkl_cycle` of the billiard. -/
theorem two_eras {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) :
    Winds (fun s => latticeDelta (w₁ (Pm x⁻¹⁻¹ 2) x⁻¹⁻¹ (dn (Pm x⁻¹⁻¹ 2) x⁻¹⁻¹) s) (w₂ s)) (Real.log (dn (Pm x⁻¹⁻¹ 2) x⁻¹⁻¹)) (a - 1) := by
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have b1 : (a : ℝ) < x := by nlinarith
  have b2 : x < a + 1 := by nlinarith
  have g1 : gaussMap x⁻¹ = x - a := by
    rw [gaussMap, inv_inv, Int.fract_eq_iff]; exact ⟨by linarith, by linarith, a, by push_cast; ring⟩
  have xa : (0 : ℝ) < x - a := by linarith
  have iv : (x - a)⁻¹ = x⁻¹ + 1 := by field_simp; nlinarith
  have g2 : gaussMap (x - a) = x⁻¹ := by
    rw [gaussMap, iv, Int.fract_eq_iff]
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith), 1, by push_cast; ring⟩
  have f : gaussMap^[2 * 1] x⁻¹ = x⁻¹ := by
    change gaussMap (gaussMap x⁻¹) = x⁻¹
    rw [g1, g2]
  have p : x⁻¹ ∈ PerT := ⟨⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, Function.mk_mem_periodicPts (by norm_num) f⟩
  have k := era_knot p one_pos f
  have e0 : eraLen x⁻¹ 0 = a := by
    rw [eraLen_eq p, cq_inv, Function.iterate_zero_apply, inv_inv, Int.floor_eq_iff]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have e1 : eraLen x⁻¹ 1 = 1 := by
    rw [eraLen_eq p, cq_inv, Function.iterate_one, g1, iv, Int.floor_eq_iff]
    have := inv_lt_one_of_one_lt₀ (show 1 < x by linarith)
    exact ⟨by push_cast; linarith [inv_pos.2 hx], by push_cast; linarith⟩
  rw [Finset.sum_range_one, mul_zero, zero_add, e0, e1] at k
  exact k

end RH.EraKnot
