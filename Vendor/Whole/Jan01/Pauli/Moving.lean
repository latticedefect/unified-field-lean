import Vendor.Whole.Jan01.Pauli.Twin
import Vendor.Whole.Jan01.Pauli.Bell
import Vendor.Whole.Dec31.ThesisCh6.InterlaceAlpha
import Vendor.Whole.Jan01.ThesisCh12.FieldEq

/-!
# Gravity's field is a change of the network that light walks on: `α` stays, and the electron's mass is shifted by `α²`

**In plain words.** The thesis says that the graviton is the elasticity of the lattice (its §11.6.3). Take it at its word: gravity's field `h` is a change of the vacuum's network, `B → B + h`, and light walks on the changed network. Then there is no step between two sheets whose cost one could choose. Light's own action says what a change costs: `u`, the cost of a step, which is `α`.

* **The field.** A change that keeps the network's symmetry, that is, commutes with it, is one number for each of its fifteen waves, and nothing else (**`keeps_symmetry`**). Its weight is `e^{−½ tr (B h²)}` (`forward_weight`). That is what gives the `1/√27` of the mass (`widths`), and with any other factor in the weight it would not be 27 (`weight_fixed`).
* **Backward in time.** The same wave run backward in time is a wave of `−B` (`back_in_time`), so its weight has the other sign (`backward_weight`), and it is the wave forward in time turned by `i` (`backward`). This is the twin of `Twin.lean`, and it is not added: it is the other direction of time. Forward and backward together are one complex number, whose mean is nothing in every order, so **they are hidden from every light** (**`any_light`**).
* **`α` stays.** Chapter 10's light is one multiplet, and for it even the wave forward in time alone is hidden on the average (**`light_average`**), for every `u`. So `α` is exactly where `RH.AlphaNetwork.alpha_from_network` puts it (**`alpha_kept_moving`**). Two multiplets would feel it (`two_lights_feel`).
* **The mass moves.** Hidden on the average is not untouched. Light moves each wave forward in time by `−u/(λ(1 − uλ))` (`forward_mean`) and narrows it: the spread about its new place is `1/λ · (1 − u²/(λ(1 − uλ)²))` (**`forward_spread`**). The electron's mass read from the spreads is `(1 + 6u² + …)` times the thesis's (**`forward_mass`**), with or without the wave backward in time. Read from the one backward it is `(1 − 6u² + …)` (`backward_mass`). The product of the spreads is one over the determinant of `Twin.lean`'s field alone, with light's kernel squared (`spread_is_alone`).

**What is put in.** Three things, and no number. That gravity's field is a change of the network that keeps its symmetry; this is the thesis's reading of gravity. That light walks on the changed network. And that the mass is read from the spread of the wave forward in time about its mean: the mean square about nought does not change at all (`forward_square`), and read from that, or from the sum over the field as a whole, there would be no shift.
What `Twin.lean` had put in by hand and is not needed here: the twin, the two copies of light, the cost of a step and its turn.

**A prediction, not a theorem** (2027-01-01). With `u = α`, `G = 6.67440 · 10⁻¹¹` from the electron's mass and `α`. Measured: `6.67430(15)`, `0.7` of its errors away; without the shift it is `27`. The two best single measurements (Nature 2018) are `6.674484(78)`, `1.0` of its errors away, and `6.674184(78)`, `2.8`. Turned round, the measured `G` asks for a shift of `0.957 ± 0.035` times `α²`, and here it is `1`. That `α²` fits was known before this was found, so the fit is not new evidence; that it comes out with nothing to choose, and with `α` untouched, is. A field that sits on the fifteen places and not on the fifteen waves gives `6.67651`, `15` errors off, and moves `α`.

A wave whose number `λ` is negative has an imaginary width: its weight is a bell curve only after the same turn by `i`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Matrix Filter Topology MeasureTheory ProbabilityTheory RH.Thesis.Framework.Brandt Complex
open RH.GapSurvival (spec167 P167 Q167 Q_mul_P B167_diag)
open RH.ThesisCh6.InterlaceAlpha (spec_injective spec_ne_zero)

/-! ## 1. A change of the network that keeps its symmetry -/

/-- The vacuum's network over the complex numbers. -/
def net : Matrix (Fin 15) (Fin 15) ℂ := vac.map Complex.ofRealHom

/-- **A change of the network**: one number for each of its fifteen waves. -/
def change (a : Fin 15 → ℂ) : Matrix (Fin 15) (Fin 15) ℂ := P167.map Complex.ofRealHom * diagonal a * Q167.map Complex.ofRealHom

theorem QP : Q167.map Complex.ofRealHom * P167.map Complex.ofRealHom = 1 := by
  rw [← Matrix.map_mul, Q_mul_P, Matrix.map_one _ (map_zero _) (map_one _)]

theorem PQ : P167.map Complex.ofRealHom * Q167.map Complex.ofRealHom = 1 := mul_eq_one_comm.1 QP

theorem net_eq : net = change fun i => (spec167 i : ℂ) := by
  have h : vac = P167 * diagonal spec167 * Q167 := B167_diag
  rw [net, h, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _)]; rfl

theorem change_mul (a b : Fin 15 → ℂ) : change a * change b = change (a * b) := by
  unfold change
  calc _ = P167.map Complex.ofRealHom * diagonal a * (Q167.map Complex.ofRealHom * P167.map Complex.ofRealHom) * diagonal b * Q167.map Complex.ofRealHom := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [QP, Matrix.mul_one, Matrix.mul_assoc (P167.map _), diagonal_mul_diagonal]; rfl

theorem change_trace (a : Fin 15 → ℂ) : (change a).trace = ∑ i, a i := by
  rw [change, Matrix.trace_mul_comm, ← Matrix.mul_assoc, QP, Matrix.one_mul, trace_diagonal]

theorem change_det (a : Fin 15 → ℂ) : (change a).det = ∏ i, a i := by
  rw [change, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, QP, det_one, one_mul, det_diagonal]

theorem one_eq : (1 : Matrix (Fin 15) (Fin 15) ℂ) = change 1 := by rw [change, Pi.one_def, diagonal_one, Matrix.mul_one, PQ]

theorem change_combine (u : ℂ) (a b : Fin 15 → ℂ) : (1 : Matrix (Fin 15) (Fin 15) ℂ) - u • (change a + change b) = change fun i => 1 - u * (a i + b i) := by
  rw [one_eq]; unfold change
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- **These are all the changes that keep the symmetry**: what commutes with the network is one number for each of its waves. -/
theorem keeps_symmetry (T : Matrix (Fin 15) (Fin 15) ℂ) : T * net = net * T ↔ ∃ a, T = change a := by
  constructor
  · intro h
    let D := Q167.map Complex.ofRealHom * T * P167.map Complex.ofRealHom
    have e : T = P167.map Complex.ofRealHom * D * Q167.map Complex.ofRealHom := by
      calc T = (P167.map Complex.ofRealHom * Q167.map Complex.ofRealHom) * T * (P167.map Complex.ofRealHom * Q167.map Complex.ofRealHom) := by rw [PQ, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [D, Matrix.mul_assoc]
    have c : D * diagonal (fun i => (spec167 i : ℂ)) = diagonal (fun i => (spec167 i : ℂ)) * D := by
      have h2 := congrArg (fun M => Q167.map Complex.ofRealHom * M * P167.map Complex.ofRealHom) h
      simp only [net_eq, change] at h2
      calc _ = Q167.map Complex.ofRealHom * (T * (P167.map Complex.ofRealHom * diagonal (fun i => (spec167 i : ℂ)) * Q167.map Complex.ofRealHom)) * P167.map Complex.ofRealHom := by
            simp only [D, Matrix.mul_assoc, QP, Matrix.mul_one]
        _ = _ := h2
        _ = (Q167.map Complex.ofRealHom * P167.map Complex.ofRealHom) * diagonal (fun i => (spec167 i : ℂ)) * D := by simp only [D, Matrix.mul_assoc]
        _ = _ := by rw [QP, Matrix.one_mul]
    refine ⟨fun i => D i i, ?_⟩
    have d : D = diagonal fun i => D i i := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have q := congrFun (congrFun c i) j
        rw [mul_diagonal, diagonal_mul] at q
        have n : (spec167 j : ℂ) - spec167 i ≠ 0 := sub_ne_zero.2 fun z => hij (spec_injective (Complex.ofReal_injective z)).symm
        rw [diagonal_apply_ne _ hij]
        exact (mul_eq_zero.1 (show ((spec167 j : ℂ) - spec167 i) * D i j = 0 by linear_combination q)).resolve_left n
    rw [change, ← d]; exact e
  · rintro ⟨a, rfl⟩
    rw [net_eq, change_mul, change_mul, mul_comm]

/-! ## 2. Gravity's field forward and backward in time -/

/-- The width of a wave of the network: its square is one over the wave's own number. -/
def width (i : Fin 15) : ℂ := ((spec167 i : ℂ)⁻¹) ^ (((2 : ℕ) : ℂ)⁻¹)

theorem width_sq (i : Fin 15) : width i ^ 2 = (spec167 i : ℂ)⁻¹ := Complex.cpow_nat_inv_pow _ two_ne_zero

theorem spec_ne (i : Fin 15) : (spec167 i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (spec_ne_zero i)

/-- **The wave forward in time.** -/
def forward (z : Fin 15 → ℂ) (i : Fin 15) : ℂ := width i * (z i).re

/-- **The wave backward in time**: the same wave, turned by `i`. -/
def backward (z : Fin 15 → ℂ) (i : Fin 15) : ℂ := Complex.I * (width i * (z i).im)

/-- Backward in time a wave of the network is a wave of its negative. -/
theorem back_in_time (s : ℝ) (i : Fin 15) : (starRingEnd ℂ) (Complex.exp (-(Complex.I * s * spec167 i))) = Complex.exp (-(Complex.I * s * (-spec167 i : ℝ))) := by
  rw [RH.ThesisCh12.FieldEq.conj_reverses_time]; congr 1; push_cast; ring

/-- **The weight.** `e^{−½ tr (B h²)}` for the wave forward in time is the bell curve. -/
theorem forward_weight (z : Fin 15 → ℂ) : (net * (change (forward z) * change (forward z))).trace = ∑ i, ((z i).re : ℂ) ^ 2 := by
  rw [net_eq, change_mul, change_mul, change_trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := width_sq i; have n := spec_ne i
  show (spec167 i : ℂ) * (width i * (z i).re * (width i * (z i).re)) = _
  rw [show (spec167 i : ℂ) * (width i * (z i).re * (width i * (z i).re)) = spec167 i * width i ^ 2 * (z i).re ^ 2 by ring, h, mul_inv_cancel₀ n, one_mul]

/-- **Backward in time the network counts with the other sign**, and the weight is the bell curve again. -/
theorem backward_weight (z : Fin 15 → ℂ) : (-net * (change (backward z) * change (backward z))).trace = ∑ i, ((z i).im : ℂ) ^ 2 := by
  rw [Matrix.neg_mul, trace_neg, net_eq, change_mul, change_mul, change_trace, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := width_sq i; have n := spec_ne i
  show -((spec167 i : ℂ) * (Complex.I * (width i * (z i).im) * (Complex.I * (width i * (z i).im)))) = _
  rw [show -((spec167 i : ℂ) * (Complex.I * (width i * (z i).im) * (Complex.I * (width i * (z i).im)))) = -Complex.I ^ 2 * (spec167 i * width i ^ 2) * (z i).im ^ 2 by ring, h, mul_inv_cancel₀ n, Complex.I_sq]; ring

/-- **The 27**: the widths multiply to one over the network's determinant. -/
theorem widths : ∏ i, width i ^ 2 = -(1 / 27 : ℂ) := by
  have d : net.det = -27 := by
    have h : net.det = ((vac.det : ℝ) : ℂ) := (RingHom.map_det Complex.ofRealHom vac).symm
    rw [h, vac_det]; norm_num
  rw [net_eq, change_det] at d
  simp only [width_sq]
  rw [Finset.prod_inv_distrib, d]; norm_num

/-! ## 3. Light walks on the changed network -/

local notation "bell" => stdGaussian ℂ

/-- Every wave of the network forward and backward in time, each with its bell curve. -/
def world : Measure (Fin 15 → ℂ) := Measure.pi fun _ => bell

/-- **Chapter 10's light on the changed network**: the determinant of `1 − u (B + h)`. With `t = 0` light meets only the wave forward in time, with `t = 1` both. -/
def lightOn (u t : ℂ) (z : Fin 15 → ℂ) : ℂ := (1 - u • (net + change fun i => forward z i + t * backward z i)).det

/-- What one wave of the network gives to it. -/
def factor (u t : ℂ) (i : Fin 15) (x : ℂ) : ℂ := (1 - u * spec167 i) - u * width i * (x.re + t * Complex.I * x.im)

theorem lightOn_eq (u t : ℂ) (z : Fin 15 → ℂ) : lightOn u t z = ∏ i, factor u t i (z i) := by
  rw [lightOn, net_eq, change_combine, change_det]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [forward, backward, factor]; ring

theorem net_light (u : ℂ) : (1 - u • net).det = ∏ i, (1 - u * spec167 i) := by
  have h := change_combine u (fun i => (spec167 i : ℂ)) 0
  have z : change 0 = 0 := by rw [change, diagonal_zero', Matrix.mul_zero, Matrix.zero_mul]
  rw [z, add_zero, ← net_eq] at h
  rw [h, change_det]; simp

theorem world_prod (f : Fin 15 → ℂ → ℂ) : ∫ z, ∏ i, f i (z i) ∂world = ∏ i, ∫ x, f i x ∂bell := integral_fintype_prod_eq_prod f

theorem int_re : Integrable (fun x : ℂ => (x.re : ℂ)) bell := bell_int (by fun_prop) 1 fun z => by rw [pow_one, Complex.norm_real]; exact Complex.abs_re_le_norm z
theorem int_im : Integrable (fun x : ℂ => (x.im : ℂ)) bell := bell_int (by fun_prop) 1 fun z => by rw [pow_one, Complex.norm_real]; exact Complex.abs_im_le_norm z
theorem int_re_re : Integrable (fun x : ℂ => (x.re : ℂ) * x.re) bell := bell_int (by fun_prop) 2 fun z => by
  rw [norm_mul, Complex.norm_real, sq]; exact mul_le_mul (Complex.abs_re_le_norm z) (Complex.abs_re_le_norm z) (norm_nonneg _) (norm_nonneg _)
theorem int_re_im : Integrable (fun x : ℂ => (x.re : ℂ) * x.im) bell := bell_int (by fun_prop) 2 fun z => by
  rw [norm_mul, Complex.norm_real, Complex.norm_real, sq]; exact mul_le_mul (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z) (norm_nonneg _) (norm_nonneg _)
theorem int_im_im : Integrable (fun x : ℂ => (x.im : ℂ) * x.im) bell := bell_int (by fun_prop) 2 fun z => by
  rw [norm_mul, Complex.norm_real, sq]; exact mul_le_mul (Complex.abs_im_le_norm z) (Complex.abs_im_le_norm z) (norm_nonneg _) (norm_nonneg _)
theorem int_cube {f : ℂ → ℂ} (hf : Continuous f) (h : ∀ z, ‖f z‖ ≤ ‖z‖ * ‖z‖) (t : ℂ) : Integrable (fun x : ℂ => f x * (x.re + t * Complex.I * x.im)) bell := by
  have a : Integrable (fun x : ℂ => f x * x.re) bell := bell_int (by fun_prop) 3 fun z => by
    rw [norm_mul, Complex.norm_real, pow_succ, sq]; exact mul_le_mul (h z) (Complex.abs_re_le_norm z) (norm_nonneg _) (by positivity)
  have b : Integrable (fun x : ℂ => f x * x.im) bell := bell_int (by fun_prop) 3 fun z => by
    rw [norm_mul, Complex.norm_real, pow_succ, sq]; exact mul_le_mul (h z) (Complex.abs_im_le_norm z) (norm_nonneg _) (by positivity)
  exact (a.add (b.const_mul (t * Complex.I))).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)

/-- The means of everything up to the second order. -/
theorem second_order (c a b p q r : ℂ) : ∫ x : ℂ, (c + a * x.re + b * x.im + p * (x.re * x.re) + q * (x.re * x.im) + r * (x.im * x.im)) ∂bell = c + p + r := by
  have o : ∫ x : ℂ, (x.re : ℂ) ∂bell = 0 := bell_odd fun z => by simp
  have o' : ∫ x : ℂ, (x.im : ℂ) ∂bell = 0 := bell_odd fun z => by simp
  have i0 : Integrable (fun _ : ℂ => c) bell := integrable_const _
  have i1 : Integrable (fun x : ℂ => c + a * x.re) bell := i0.add (int_re.const_mul a)
  have i2 : Integrable (fun x : ℂ => c + a * x.re + b * x.im) bell := i1.add (int_im.const_mul b)
  have i3 : Integrable (fun x : ℂ => c + a * x.re + b * x.im + p * (x.re * x.re)) bell := i2.add (int_re_re.const_mul p)
  have i4 : Integrable (fun x : ℂ => c + a * x.re + b * x.im + p * (x.re * x.re) + q * (x.re * x.im)) bell := i3.add (int_re_im.const_mul q)
  rw [integral_add i4 (int_im_im.const_mul r), integral_add i3 (int_re_im.const_mul q), integral_add i2 (int_re_re.const_mul p), integral_add i1 (int_im.const_mul b),
    integral_add i0 (int_re.const_mul a), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, o, o', re_sq, im_sq, re_im]
  simp

theorem factor_mean (u t : ℂ) (i : Fin 15) : ∫ x, factor u t i x ∂bell = 1 - u * spec167 i := by
  have h := second_order (1 - u * spec167 i) (-(u * width i)) (-(u * width i * t * Complex.I)) 0 0 0
  rw [add_zero, add_zero] at h
  rw [← h]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [factor]; ring

theorem factor_forward (u t : ℂ) (i : Fin 15) : ∫ x : ℂ, (width i * x.re) * factor u t i x ∂bell = -(u * width i ^ 2) := by
  have h := second_order 0 (width i * (1 - u * spec167 i)) 0 (-(u * width i ^ 2)) (-(u * width i ^ 2 * t * Complex.I)) 0
  rw [zero_add, add_zero] at h
  rw [← h]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [factor]; ring

theorem factor_backward (u t : ℂ) (i : Fin 15) : ∫ x : ℂ, (Complex.I * (width i * x.im)) * factor u t i x ∂bell = u * t * width i ^ 2 := by
  have h := second_order 0 0 (Complex.I * width i * (1 - u * spec167 i)) 0 (-(u * width i ^ 2 * Complex.I)) (u * t * width i ^ 2)
  rw [zero_add, zero_add] at h
  rw [← h]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [factor]; linear_combination (-(u * width i ^ 2 * t * x.im * x.im)) * Complex.I_sq

theorem factor_square (u t k : ℂ) (i : Fin 15) {f : ℂ → ℂ} (hf : Continuous f) (h : ∀ z, ‖f z‖ ≤ ‖z‖ * ‖z‖) (e : ∀ z, f (-z) = f z) (m : ∫ x, f x ∂bell = 1) :
    ∫ x : ℂ, (k * f x) * factor u t i x ∂bell = k * (1 - u * spec167 i) := by
  have o : ∫ x : ℂ, f x * (x.re + t * Complex.I * x.im) ∂bell = 0 := bell_odd fun z => by rw [e]; simp; ring
  have j : Integrable f bell := bell_int hf 2 fun z => (h z).trans (sq ‖z‖).ge
  have s : (fun x : ℂ => (k * f x) * factor u t i x) = fun x => (k * (1 - u * spec167 i)) * f x + (-(k * u * width i)) * (f x * (x.re + t * Complex.I * x.im)) := funext fun x => by
    simp only [factor]; ring
  rw [s, integral_add (j.const_mul _) ((int_cube hf h t).const_mul _), integral_const_mul, integral_const_mul, m, o]; ring

theorem factor_forward_sq (u t : ℂ) (i : Fin 15) : ∫ x : ℂ, (width i * x.re) * (width i * x.re) * factor u t i x ∂bell = width i ^ 2 * (1 - u * spec167 i) := by
  rw [← factor_square u t (width i ^ 2) i (f := fun x : ℂ => (x.re : ℂ) * x.re) (by fun_prop) (fun z => by rw [norm_mul, Complex.norm_real]; exact mul_le_mul (Complex.abs_re_le_norm z) (Complex.abs_re_le_norm z) (norm_nonneg _) (norm_nonneg _)) (fun z => by simp) re_sq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_); show _ = _; ring

theorem factor_backward_sq (u t : ℂ) (i : Fin 15) : ∫ x : ℂ, (Complex.I * (width i * x.im)) * (Complex.I * (width i * x.im)) * factor u t i x ∂bell = -(width i ^ 2) * (1 - u * spec167 i) := by
  rw [← factor_square u t (-(width i ^ 2)) i (f := fun x : ℂ => (x.im : ℂ) * x.im) (by fun_prop) (fun z => by rw [norm_mul, Complex.norm_real]; exact mul_le_mul (Complex.abs_im_le_norm z) (Complex.abs_im_le_norm z) (norm_nonneg _) (norm_nonneg _)) (fun z => by simp) im_sq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = _
  linear_combination (width i ^ 2 * (x.im : ℂ) * x.im * factor u t i x) * Complex.I_sq

/-- **Light does not feel the change, on the average, exactly and at every cost of a step.** -/
theorem light_average (u t : ℂ) : ∫ z, lightOn u t z ∂world = (1 - u • net).det := by
  simp only [lightOn_eq]
  rw [world_prod, net_light]
  exact Finset.prod_congr rfl fun i _ => factor_mean u t i

/-- **Forward and backward together are hidden from every light**: any number `N` of chapter 10's multiplets sees the network as it was. -/
theorem any_light (u : ℂ) (N : ℕ) : ∫ z, lightOn u 1 z ^ N ∂world = (1 - u • net).det ^ N := by
  simp only [lightOn_eq, ← Finset.prod_pow]
  rw [world_prod (fun i x => factor u 1 i x ^ N), net_light, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := bell_poly ((Polynomial.C (1 - u * spec167 i) - Polynomial.C (u * width i) * Polynomial.X) ^ N)
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show factor u 1 i x ^ N = _
  rw [factor, one_mul, mul_comm Complex.I, Complex.re_add_im]

/-- **With the wave forward in time alone, only one multiplet is blind.** Two of them feel it. -/
theorem two_lights_feel (u : ℂ) : ∫ z, lightOn u 0 z ^ 2 ∂world = ∏ i, ((1 - u * spec167 i) ^ 2 + u ^ 2 * (spec167 i : ℂ)⁻¹) := by
  simp only [lightOn_eq, ← Finset.prod_pow]
  rw [world_prod (fun i x => factor u 0 i x ^ 2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := second_order ((1 - u * spec167 i) ^ 2) (-(2 * (1 - u * spec167 i) * u * width i)) 0 (u ^ 2 * width i ^ 2) 0 0
  rw [add_zero, width_sq] at h
  rw [← h]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show factor u 0 i x ^ 2 = _
  rw [factor, ← width_sq]; ring

/-! ## 4. What light does to the waves themselves -/

/-- The mean of `f` over gravity's field with light on the network. -/
def seen (u t : ℂ) (f : (Fin 15 → ℂ) → ℂ) : ℂ := (∫ z, f z * lightOn u t z ∂world) / ∫ z, lightOn u t z ∂world

theorem seen_one {u : ℂ} (h0 : ∀ i, 1 - u * (spec167 i : ℂ) ≠ 0) (t : ℂ) (g : ℂ → ℂ) (i : Fin 15) :
    seen u t (fun z => g (z i)) = (∫ x, g x * factor u t i x ∂bell) / (1 - u * spec167 i) := by
  have e : ∀ z : Fin 15 → ℂ, g (z i) * lightOn u t z = ∏ k, (if k = i then g (z k) else 1) * factor u t k (z k) := fun z => by
    rw [lightOn_eq, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun k => g (z k)]; simp
  rw [seen]; simp only [e]
  rw [world_prod fun k x => (if k = i then g x else 1) * factor u t k x, light_average, net_light, ← Finset.prod_div_distrib, Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp only [hk, if_false, one_mul]
    rw [factor_mean, div_self (h0 k)]
  · simp

theorem seen_two {u : ℂ} (h0 : ∀ i, 1 - u * (spec167 i : ℂ) ≠ 0) (t : ℂ) (g g' : ℂ → ℂ) {i j : Fin 15} (hij : i ≠ j) :
    seen u t (fun z => g (z i) * g' (z j)) = seen u t (fun z => g (z i)) * seen u t (fun z => g' (z j)) := by
  have e : ∀ z : Fin 15 → ℂ, g (z i) * g' (z j) * lightOn u t z = ∏ k, ((if k = i then g (z k) else 1) * (if k = j then g' (z k) else 1)) * factor u t k (z k) := fun z => by
    rw [lightOn_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun k => g (z k), Finset.prod_ite_eq' Finset.univ j fun k => g' (z k)]; simp
  rw [seen_one h0 t g i, seen_one h0 t g' j, seen]; simp only [e]
  rw [world_prod fun k x => ((if k = i then g x else 1) * (if k = j then g' x else 1)) * factor u t k x, light_average, net_light, ← Finset.prod_div_distrib, Finset.prod_eq_mul i j hij]
  · simp [hij, hij.symm]
  · rintro k _ ⟨h1, h2⟩
    simp only [h1, h2, if_false, one_mul]
    rw [factor_mean, div_self (h0 k)]
  · simp
  · simp

/-- **The spread of a wave about where light has moved it**, for every pair of waves. -/
def spread (u t : ℂ) (w : (Fin 15 → ℂ) → Fin 15 → ℂ) : Matrix (Fin 15) (Fin 15) ℂ :=
  Matrix.of fun i j => seen u t (fun z => w z i * w z j) - seen u t (fun z => w z i) * seen u t (fun z => w z j)

/-- **Light moves the wave**, by one step over its own number. -/
theorem forward_mean {u : ℂ} (h0 : ∀ i, 1 - u * (spec167 i : ℂ) ≠ 0) (t : ℂ) (i : Fin 15) : seen u t (fun z => forward z i) = -(u * width i ^ 2) / (1 - u * spec167 i) := by
  have h := seen_one h0 t (fun x => width i * x.re) i
  rwa [factor_forward] at h

theorem backward_mean {u : ℂ} (h0 : ∀ i, 1 - u * (spec167 i : ℂ) ≠ 0) (t : ℂ) (i : Fin 15) : seen u t (fun z => backward z i) = u * t * width i ^ 2 / (1 - u * spec167 i) := by
  have h := seen_one h0 t (fun x => Complex.I * (width i * x.im)) i
  rwa [factor_backward] at h

/-- The mean square about nought is not changed by light. -/
theorem forward_square {u : ℂ} (h0 : ∀ i, 1 - u * (spec167 i : ℂ) ≠ 0) (t : ℂ) (i : Fin 15) : seen u t (fun z => forward z i * forward z i) = (spec167 i : ℂ)⁻¹ := by
  have h := seen_one h0 t (fun x => width i * x.re * (width i * x.re)) i
  rw [factor_forward_sq, mul_div_assoc, div_self (h0 i), mul_one, width_sq] at h
  exact h

theorem backward_square {u : ℂ} (h0 : ∀ i, 1 - u * (spec167 i : ℂ) ≠ 0) (t : ℂ) (i : Fin 15) : seen u t (fun z => backward z i * backward z i) = -(spec167 i : ℂ)⁻¹ := by
  have h := seen_one h0 t (fun x => Complex.I * (width i * x.im) * (Complex.I * (width i * x.im))) i
  rw [factor_backward_sq, mul_div_assoc, div_self (h0 i), mul_one, width_sq] at h
  exact h

/-- **Light narrows the wave forward in time**: the spread is `1/λ` times `1 − u²/(λ (1 − uλ)²)`. Nothing in it is chosen, and the wave backward in time does not matter to it. -/
theorem forward_spread {u : ℂ} (h0 : ∀ i, 1 - u * (spec167 i : ℂ) ≠ 0) (t : ℂ) :
    spread u t forward = diagonal fun i => (spec167 i : ℂ)⁻¹ * (1 - u ^ 2 * ((1 - u * spec167 i) ^ 2 * spec167 i)⁻¹) := by
  ext i j
  rw [spread, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have a := h0 i; have b := spec_ne i
    rw [diagonal_apply_eq, forward_square h0, forward_mean h0, width_sq]
    field_simp
  · rw [diagonal_apply_ne _ hij]
    exact sub_eq_zero.2 (seen_two h0 t (fun x => width i * x.re) (fun x => width j * x.re) hij)

/-- **And it widens the one backward in time** by as much. -/
theorem backward_spread {u : ℂ} (h0 : ∀ i, 1 - u * (spec167 i : ℂ) ≠ 0) :
    spread u 1 backward = diagonal fun i => -(spec167 i : ℂ)⁻¹ * (1 + u ^ 2 * ((1 - u * spec167 i) ^ 2 * spec167 i)⁻¹) := by
  ext i j
  rw [spread, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have a := h0 i; have b := spec_ne i
    rw [diagonal_apply_eq, backward_square h0, backward_mean h0, width_sq]
    field_simp
    ring
  · rw [diagonal_apply_ne _ hij]
    exact sub_eq_zero.2 (seen_two h0 1 (fun x => Complex.I * (width i * x.im)) (fun x => Complex.I * (width j * x.im)) hij)

/-! ## 5. The electron's mass -/

/-- Light twice over the vacuum: `(1 − uB)² B`. -/
def twice (u : ℝ) : Matrix (Fin 15) (Fin 15) ℝ := (1 - u • vac) * (1 - u • vac) * vac

theorem twice_det (u c : ℝ) : (((twice u + c • 1).det : ℝ) : ℂ) = ∏ i, ((1 - (u : ℂ) * spec167 i) ^ 2 * spec167 i + c) := by
  have sm : ∀ (k : ℝ) (M : Matrix (Fin 15) (Fin 15) ℝ), Complex.ofRealHom.mapMatrix (k • M) = (k : ℂ) • Complex.ofRealHom.mapMatrix M := fun k M => by ext i j; simp
  have one : ∀ k : ℂ, k • (1 : Matrix (Fin 15) (Fin 15) ℂ) = change fun _ => k := fun k => by
    rw [one_eq, change, change, ← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h]
  have ad : ∀ a b : Fin 15 → ℂ, change a + change b = change (a + b) := fun a b => by
    unfold change; rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]; rfl
  have n : Complex.ofRealHom.mapMatrix vac = net := rfl
  have l : (1 : Matrix (Fin 15) (Fin 15) ℂ) - (u : ℂ) • net = change fun i => 1 - u * spec167 i := by
    have h := change_combine u (fun i => (spec167 i : ℂ)) 0
    have z : change 0 = 0 := by rw [change, diagonal_zero', Matrix.mul_zero, Matrix.zero_mul]
    rw [z, add_zero, ← net_eq] at h
    rw [h]; simp
  have e : Complex.ofRealHom.mapMatrix (twice u + c • 1) = change fun i => (1 - (u : ℂ) * spec167 i) ^ 2 * spec167 i + c := by
    rw [twice, map_add, map_mul, map_mul, map_sub, map_one, sm, sm, map_one, n, l, one, net_eq, change_mul, change_mul, ad]
    congr 1; funext i; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [show (((twice u + c • 1).det : ℝ) : ℂ) = Complex.ofRealHom (twice u + c • 1).det from rfl, RingHom.map_det, e, change_det]

theorem twice_det_self (u : ℝ) : (twice u).det = -27 * (1 - u • vac).det ^ 2 := by rw [twice, det_mul, det_mul, vac_det]; ring

theorem light_real (u : ℝ) : (((1 - u • vac).det : ℝ) : ℂ) = (1 - (u : ℂ) • net).det := by
  rw [show (((1 - u • vac).det : ℝ) : ℂ) = Complex.ofRealHom (1 - u • vac).det from rfl, RingHom.map_det]
  congr 1; ext i j; simp [net, Matrix.one_apply, apply_ite]

theorem light_waves {u : ℝ} (h : (1 - u • vac).det ≠ 0) : ∀ i, 1 - (u : ℂ) * (spec167 i : ℂ) ≠ 0 := by
  have g : (1 - (u : ℂ) • net).det ≠ 0 := by rw [← light_real]; exact Complex.ofReal_ne_zero.2 h
  rw [net_light] at g
  exact fun i => Finset.prod_ne_zero_iff.1 g i (Finset.mem_univ i)

/-- The product of the spreads, as one determinant over the vacuum. -/
theorem spread_det {u : ℝ} (h : (1 - u • vac).det ≠ 0) (s : ℝ) :
    ∏ i, ((spec167 i : ℂ)⁻¹ * (1 + s * ((1 - (u : ℂ) * spec167 i) ^ 2 * spec167 i)⁻¹)) = ((-(1 / 27) * (1 + s • (twice u)⁻¹).det : ℝ) : ℂ) := by
  have hl := light_waves h
  have hA : (twice u).det ≠ 0 := by rw [twice_det_self]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h)
  have e : (1 + s • (twice u)⁻¹).det * (twice u).det = (twice u + s • 1).det := by
    rw [← det_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]
  have e' : (1 + s • (twice u)⁻¹).det = (twice u + s • 1).det / (twice u).det := eq_div_of_mul_eq hA e
  have a0 := twice_det u 0
  rw [zero_smul, add_zero] at a0
  rw [e']
  push_cast
  rw [twice_det u s, a0, ← Finset.prod_div_distrib]
  have w : (-(1 / 27) : ℂ) = ∏ i, (spec167 i : ℂ)⁻¹ := by rw [← widths]; exact Finset.prod_congr rfl fun i _ => width_sq i
  rw [w, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have a := hl i; have b := spec_ne i
  rw [Complex.ofReal_zero, add_zero, add_div, div_self (mul_ne_zero (pow_ne_zero 2 a) b), div_eq_mul_inv]

/-- **The electron's mass read from the spread of gravity's field**: its own mass at 197 times the root of the product of the spreads, 107 golden steps below Planck's. -/
def spreadMass (G : ℝ) (C : Matrix (Fin 15) (Fin 15) ℂ) : ℝ := (Real.goldenRatio ^ 107)⁻¹ * (5 * √‖C.det‖) / √G

theorem spreadMass_eq (G : ℝ) {C : Matrix (Fin 15) (Fin 15) ℂ} {p : ℝ} (h : ‖C.det‖ = 1 / 27 * p) : spreadMass G C = rungMass G * √p := by
  have r27 : 0 < √(27 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [← kernelMass_vac, kernelMass, vac_det, spreadMass, h, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one, show |(-27 : ℝ)| = 27 by norm_num]
  ring

theorem spread_limit {C : ℝ → Matrix (Fin 15) (Fin 15) ℂ} {p : ℝ → ℝ} {t : ℝ} (hp : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ‖(C u).det‖ = 1 / 27 * p u)
    (ht : Tendsto (fun u => (p u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 t)) (G : ℝ) :
    Tendsto (fun u => (spreadMass G (C u) - rungMass G) / u ^ 2) (𝓝[≠] 0) (𝓝 (t / 2 * rungMass G)) := by
  obtain ⟨pos, l⟩ := inv_limit ht
  have h := mass_limit (M := fun u => diagonal (Function.update (1 : Fin 15 → ℝ) 0 (27 * (p u)⁻¹))) (q := fun u => (p u)⁻¹) ?_ l G
  · rw [show -(-t / 2) = t / 2 by ring] at h
    refine h.congr' ?_
    filter_upwards [hp, pos] with u h1 h2
    rw [spreadMass_eq G h1, kernelMass, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ 0)]
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
    rw [abs_of_pos (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_inv, ← kernelMass_vac, kernelMass, vac_det, show |(-27 : ℝ)| = 27 by norm_num]
    congr 2
    have : √(p u) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
    field_simp
  · filter_upwards [pos] with u h2
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ 0)]
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
    exact abs_of_pos (by positivity)

theorem twice_continuous : ContinuousAt (fun u => (twice u)⁻¹) 0 := by
  have a : Continuous fun u : ℝ => (twice u).adjugate := by unfold twice; fun_prop
  have c : Continuous fun u : ℝ => (twice u).det := by unfold twice; fun_prop
  have d0 : (twice 0).det ≠ 0 := by rw [twice_det_self, zero_smul, sub_zero, det_one]; norm_num
  have e : (fun u => (twice u)⁻¹) = fun u => ((twice u).det)⁻¹ • (twice u).adjugate := funext fun u => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (c.continuousAt.inv₀ d0).smul a.continuousAt

theorem twice_zero : ((twice 0)⁻¹).trace = -12 := by rw [twice, zero_smul, sub_zero, Matrix.one_mul, Matrix.one_mul, vacuum_trace]

/-- **The electron's mass is shifted by `6u²`, and nothing was chosen.** Gravity's field is a change of the vacuum's network, light walks on the changed network at the cost `u` of a step, and the mass is read from the spread of the wave forward in time. The one backward in time may be there or not. -/
theorem forward_mass (G : ℝ) (t : ℂ) : Tendsto (fun u : ℝ => (spreadMass G (spread u t forward) - rungMass G) / u ^ 2) (𝓝[≠] 0) (𝓝 (6 * rungMass G)) := by
  have l := det_square_limit twice_continuous.neg
  rw [Pi.neg_apply, Matrix.trace_neg, twice_zero, neg_neg] at l
  have pos := (inv_limit l).1
  have h := spread_limit (C := fun u => spread u t forward) ?_ l G
  · rwa [show (12 : ℝ) / 2 = 6 by norm_num] at h
  · filter_upwards [pos, light_near.filter_mono nhdsWithin_le_nhds] with u hu hl
    have d := spread_det hl (-(u ^ 2))
    have e : (spread u t forward).det = ((-(1 / 27) * (1 + -(u ^ 2) • (twice u)⁻¹).det : ℝ) : ℂ) := by
      rw [forward_spread (light_waves hl), det_diagonal, ← d]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; ring
    have f : (1 + u ^ 2 • (-fun u => (twice u)⁻¹) u).det = (1 + -(u ^ 2) • (twice u)⁻¹).det := by rw [Pi.neg_apply, smul_neg, neg_smul]
    rw [f] at hu ⊢
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hu]; norm_num

/-- **Read from the wave backward in time** it goes the other way. -/
theorem backward_mass (G : ℝ) : Tendsto (fun u : ℝ => (spreadMass G (spread u 1 backward) - rungMass G) / u ^ 2) (𝓝[≠] 0) (𝓝 (-6 * rungMass G)) := by
  have l := det_square_limit twice_continuous
  rw [twice_zero] at l
  have pos := (inv_limit l).1
  have h := spread_limit (C := fun u => spread u 1 backward) ?_ l G
  · rwa [show (-12 : ℝ) / 2 = -6 by norm_num] at h
  · filter_upwards [pos, light_near.filter_mono nhdsWithin_le_nhds] with u hu hl
    have d := spread_det hl (u ^ 2)
    have e : (spread u 1 backward).det = ((1 / 27 * (1 + u ^ 2 • (twice u)⁻¹).det : ℝ) : ℂ) := by
      rw [backward_spread (light_waves hl), det_diagonal]
      simp only [neg_mul]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have q : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [q, d]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hu]; norm_num

/-- **The same number as the field beside its twin** (`alone_det`), with light's kernel squared: the product of the spreads is one over that determinant. -/
theorem spread_is_alone {u : ℝ} (h : (1 - u • vac).det ≠ 0) (hX : (twice u + -(u ^ 2) • 1).det ≠ 0) (t : ℂ) :
    (spread u t forward).det * ((alone vac (-u • 1) (u • 1) ((1 - u • vac) * (1 - u • vac))).det : ℝ) = 1 := by
  have hA : (twice u).det ≠ 0 := by rw [twice_det_self]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h)
  have hK : ((1 - u • vac) * (1 - u • vac)).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero h h
  have d := spread_det h (-(u ^ 2))
  have e : (spread u t forward).det = ((-(1 / 27) * (1 + -(u ^ 2) • (twice u)⁻¹).det : ℝ) : ℂ) := by
    rw [forward_spread (light_waves h), det_diagonal, ← d]
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring
  have f : (1 + -(u ^ 2) • (twice u)⁻¹).det * (twice u).det = (twice u + -(u ^ 2) • 1).det := by
    rw [← det_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]
  have x' : ∀ K : Matrix (Fin 15) (Fin 15) ℝ, vac + (-u • (1 : Matrix (Fin 15) (Fin 15) ℝ)) * K⁻¹ * (u • 1) = vac * (1 + -(u ^ 2) • (K * vac)⁻¹) := fun K => by
    have uv : IsUnit vac.det := by rw [vac_det]; norm_num
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.mul_inv_rev K vac, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc vac, Matrix.mul_nonsing_inv _ uv, Matrix.one_mul]
    congr 2; ring
  have x : vac + (-u • (1 : Matrix (Fin 15) (Fin 15) ℝ)) * ((1 - u • vac) * (1 - u • vac))⁻¹ * (u • 1) = vac * (1 + -(u ^ 2) • (twice u)⁻¹) := x' _
  have n : (1 + -(u ^ 2) • (twice u)⁻¹).det ≠ 0 := fun z => hX (by rw [← f, z, zero_mul])
  have a := alone_det vac (-u • 1) (u • 1) ((1 - u • vac) * (1 - u • vac)) (isUnit_iff_ne_zero.2 hK) (isUnit_iff_ne_zero.2 (by rw [x, det_mul, vac_det]; exact mul_ne_zero (by norm_num) n))
  rw [x, det_mul, vac_det] at a
  rw [e, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  linear_combination (1 / 729 : ℝ) * a

/-! ## 6. `α` -/

/-- Chapter 10's action with its light on the changed network, averaged over gravity's field. -/
def movingAction (c : ℝ) (t : ℂ) (z : ℝ) : ℝ := z - c * Real.log z - Real.log ‖∫ y, lightOn ((z⁻¹ : ℝ) : ℂ) t y ∂world‖

theorem moving_is_full {z : ℝ} (hz : 3 < z) (c : ℝ) (t : ℂ) : movingAction c t z = fullAction c z - Real.log 729 := by
  rw [movingAction, light_average, ← light_real, Complex.norm_real, Real.norm_eq_abs, Real.log_abs, fullAction, added_const hz, light]; ring

/-- **`α` is where the network puts it, exactly**, with gravity's field in the action and light on the changed network. -/
theorem alpha_kept_moving (t : ℂ) : ∃ β : ℝ, 3 < β ∧ deriv (movingAction (137 + RH.AlphaNetwork.deltaNet) t) β = 0 ∧
    (∀ y : ℝ, 3 < y → deriv (movingAction (137 + RH.AlphaNetwork.deltaNet) t) y = 0 → y = β) ∧
    (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 := by
  obtain ⟨β, h3, h0, hu, lo, hi⟩ := alpha_kept
  have e : ∀ y : ℝ, 3 < y → deriv (movingAction (137 + RH.AlphaNetwork.deltaNet) t) y = deriv (fullAction (137 + RH.AlphaNetwork.deltaNet)) y := fun y hy => by
    have q : movingAction (137 + RH.AlphaNetwork.deltaNet) t =ᶠ[𝓝 y] fun x => fullAction (137 + RH.AlphaNetwork.deltaNet) x - Real.log 729 :=
      (lt_mem_nhds hy).mono fun x hx => moving_is_full hx _ t
    rw [q.deriv_eq, deriv_sub_const]
  exact ⟨β, h3, (e β h3).trans h0, fun y hy h => hu y hy ((e y hy).symm.trans h), lo, hi⟩

/-- **The size of the field is not free**: give the network the factor `k` in the weight, and the 27 in the mass asks for `k = 1`. -/
theorem weight_fixed {k : ℝ} (hk : 0 < k) : |(k • vac).det| = 27 ↔ k = 1 := by
  rw [det_smul, vac_det, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hk 15), show |(-27 : ℝ)| = 27 by norm_num]
  constructor
  · intro h
    have : k ^ 15 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg hk.le (by norm_num)).1 this
  · rintro rfl; norm_num

end RH.Pauli

#print axioms RH.Pauli.keeps_symmetry
#print axioms RH.Pauli.light_average
#print axioms RH.Pauli.any_light
#print axioms RH.Pauli.two_lights_feel
#print axioms RH.Pauli.back_in_time
#print axioms RH.Pauli.forward_weight
#print axioms RH.Pauli.backward_weight
#print axioms RH.Pauli.widths
#print axioms RH.Pauli.forward_square
#print axioms RH.Pauli.forward_spread
#print axioms RH.Pauli.backward_spread
#print axioms RH.Pauli.forward_mass
#print axioms RH.Pauli.backward_mass
#print axioms RH.Pauli.spread_is_alone
#print axioms RH.Pauli.alpha_kept_moving
#print axioms RH.Pauli.weight_fixed
