import Vendor.Whole.Dec25.AbcStacking.ColourCode
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# At the complex time of a hole the flip is the Fourier transform of the three colours: cold confines, heat frees

Tom, 2026-12-25: "colour confinement quarks", "111 is time and there we have likely our codes", "Push, keep chasing".

`share a y` is the sum of `e^{−π y |v|²}` over the places `v` of the colour `a` in a layer, `|v|² = (2/3) quad`. Here `y` is a height on the axis of the modular forms, as the time of a hole is (`RH.HoleComplexTime.HasTime`),
where the flip `y ↦ 1/y` exchanges the spin and the gap of the hole (`time_flip`).

* `coset_flip`: Poisson's summation twice, once along a layer's row and once across the rows.
* **`flip_zero`, `flip_one`**: `share 0 (1/y) = (y/√3)(share 0 y + 2 share 1 y)`, `share 1 (1/y) = (y/√3)(share 0 y − share 1 y)`: the flip acts on the three colours by the Fourier transform of `ℤ/3`.
  `share_two`: a colour and its anticolour have the same share.
* **`balanced_share`**: at the time `1`, that of the hole with `M² = 2a²`, a colour has exactly `(√3 − 1)/2` of the share of no colour.
* **`cold_confines`**, **`hot_frees`**: the ratio goes to `0` as `y → ∞` and to `1` as `y → 0`: far up in time colour is frozen out, far down the three colours are alike.
* **`tetracode_flip`**, **`golay_flip`**: the sums over all states of four crystals glued by the tetracode, and of twelve by the Golay code, keep their form: `Z(1/y) = y⁴ Z(y)`, `G(1/y) = y¹² G(y)`. The codes are
  those the flip does not see.

**Triviality check.** This is the theta function of `A₂` and its cosets, and MacWilliams's identity for ternary codes, known. New in the tree: the transformation law of the cosets, proved from Mathlib's Poisson
summation in one variable, and the reading at a hole's time. `balanced_share` is the fixed point of the flip.

What is not here: a phase transition: the ratio is a smooth function of `y`, and nothing happens at `1` but the symmetry. "Cold" and "hot" are the two ends of `y`, in a sum over places in a crystal; it is not the
deconfinement of quarks. No link between the hole and the crystal but the variable `y`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourStack

open RH.ColourGlue Filter
open scoped Real Topology

/-! ## 1. Poisson's summation with a shift and a phase -/

theorem gauss_shift {A : ℝ} (hA : 0 < A) (c : ℂ) : ∑' n : ℤ, Complex.exp (-π * A * ((n : ℂ) + c) ^ 2) =
    ((√(1 / A) : ℝ) : ℂ) * ∑' k : ℤ, Complex.exp (-π * (k : ℂ) ^ 2 / A - 2 * π * Complex.I * c * k) := by
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hp : 0 < 1 / A := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((1 / A : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact hp) (-Complex.I * c)
  have hr : ((1 / A : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(1 / A) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp.le]
    push_cast
    rfl
  have hs : ((√(1 / A) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  rw [hr] at h
  have e1 : (∑' n : ℤ, Complex.exp (-π * ((1 / A : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * (-Complex.I * c) * n)) =
      ∑' k : ℤ, Complex.exp (-π * (k : ℂ) ^ 2 / A - 2 * π * Complex.I * c * k) := by
    refine tsum_congr fun k => ?_
    congr 1
    push_cast
    field_simp
    ring
  have e2 : (∑' n : ℤ, Complex.exp (-π / ((1 / A : ℝ) : ℂ) * ((n : ℂ) + Complex.I * (-Complex.I * c)) ^ 2)) = ∑' n : ℤ, Complex.exp (-π * A * ((n : ℂ) + c) ^ 2) := by
    refine tsum_congr fun n => ?_
    have i : Complex.I * (-Complex.I * c) = c := by linear_combination (-c) * Complex.I_sq
    rw [i]
    congr 1
    push_cast
    field_simp
  rw [e1, e2] at h
  rw [h]
  field_simp

theorem gauss_phase {A : ℝ} (hA : 0 < A) (c : ℂ) (k : ℤ) : ∑' m : ℤ, Complex.exp (-π * A * ((m : ℂ) + c) ^ 2 + π * Complex.I * k * m) =
    ((√(1 / A) : ℝ) : ℂ) * ∑' l : ℤ, Complex.exp (-π / A * ((l : ℂ) + k / 2) ^ 2 - 2 * π * Complex.I * c * ((l : ℂ) + k / 2)) := by
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have e1 : ∀ m : ℤ, Complex.exp (-π * A * ((m : ℂ) + c) ^ 2 + π * Complex.I * k * m) =
      Complex.exp (-π * Complex.I * k * c - π * (k : ℂ) ^ 2 / (4 * A)) * Complex.exp (-π * A * ((m : ℂ) + (c - Complex.I * k / (2 * A))) ^ 2) := by
    intro m
    rw [← Complex.exp_add]
    congr 1
    field_simp
    linear_combination (4 * (k : ℂ) ^ 2) * Complex.I_sq
  simp only [e1]
  rw [tsum_mul_left, gauss_shift hA, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add]
  congr 1
  field_simp
  linear_combination (16 * (k : ℂ) * l) * Complex.I_sq

/-! ## 2. The places of a layer -/

/-- `e^{−π y |v|²}` at the place `z`, with `|v|² = (2/3) quad z`. -/
def heat (y : ℝ) (z : ℤ × ℤ) : ℝ := Real.exp (-(2 * π / 3) * y * quad z)

theorem heat_pos (y : ℝ) (z : ℤ × ℤ) : 0 < heat y z := Real.exp_pos _

theorem summable_gauss {b : ℝ} (hb : 0 < b) : Summable fun n : ℤ => Real.exp (-b * (n : ℝ) ^ 2) := by
  have h : Summable (fun n : ℤ => jacobiTheta₂_term n 0 (Complex.I * (b / π : ℝ))) := by
    rw [summable_jacobiTheta₂_term_iff]
    simp
    have := Real.pi_pos
    positivity
  have h2 := h.norm
  refine h2.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  congr 1
  have := Real.pi_ne_zero
  simp
  field_simp

theorem summable_gauss_shift {b : ℝ} (hb : 0 < b) (c : ℝ) : Summable fun n : ℤ => Real.exp (-b * ((n : ℝ) + c) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) ((summable_gauss (half_pos hb)).mul_left (Real.exp (b * c ^ 2)))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_nonneg hb.le (sq_nonneg ((n : ℝ) + 2 * c))]

theorem summable_heat {y : ℝ} (hy : 0 < y) : Summable (heat y) := by
  have hb : 0 < π / 3 * y := by have := Real.pi_pos; positivity
  have h := (summable_gauss hb).mul_of_nonneg (summable_gauss hb) (fun n => (Real.exp_pos _).le) fun n => (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun z => (heat_pos y z).le) (fun z => ?_) h
  rw [← Real.exp_add, heat]
  refine Real.exp_le_exp.2 ?_
  unfold quad
  push_cast
  nlinarith [mul_nonneg hb.le (sq_nonneg ((z.1 : ℝ) + z.2))]

/-- The places of the colour `a`, by two whole numbers. -/
def place (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (2 * p.1 - p.2 + a, -p.1 + 2 * p.2)

theorem place_injective (a : ℤ) : Function.Injective (place a) := by
  rintro ⟨m, n⟩ ⟨m', n'⟩ h
  simp only [place, Prod.mk.injEq] at h
  refine Prod.ext ?_ ?_ <;> simp only <;> omega

theorem place_quad (a : ℤ) (p : ℤ × ℤ) : (2 / 3 : ℝ) * quad (place a p) = 2 * ((p.2 : ℝ) - p.1 / 2) ^ 2 + 3 / 2 * ((p.1 : ℝ) + 2 * a / 3) ^ 2 := by
  unfold quad place
  push_cast
  ring

/-- **Poisson's summation for the places of one colour.** -/
theorem coset_flip {y : ℝ} (hy : 0 < y) (a : ℤ) : ∑' p : ℤ × ℤ, ((heat y (place a p) : ℝ) : ℂ) =
    ((1 / (√3 * y) : ℝ) : ℂ) * ∑' q : ℤ × ℤ, Complex.exp (2 * π * Complex.I * a * (q.2 - q.1) / 3) * ((heat (1 / y) (q.2, q.1) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h2y : 0 < 2 * y := by positivity
  have h3y : 0 < 3 * y / 2 := by positivity
  -- the terms, row by row
  have t1 : ∀ m n : ℤ, ((heat y (place a (m, n)) : ℝ) : ℂ) =
      Complex.exp (-π * (3 * y / 2 : ℝ) * ((m : ℂ) + 2 * a / 3) ^ 2) * Complex.exp (-π * (2 * y : ℝ) * ((n : ℂ) + (-(m : ℂ) / 2)) ^ 2) := by
    intro m n
    rw [← Complex.exp_add, heat, Complex.ofReal_exp]
    congr 1
    have := place_quad a (m, n)
    have e : -(2 * π / 3) * y * (quad (place a (m, n)) : ℝ) = -π * y * (2 * ((n : ℝ) - m / 2) ^ 2 + 3 / 2 * ((m : ℝ) + 2 * a / 3) ^ 2) := by rw [← this]; ring
    rw [e]
    push_cast
    ring
  have s1 : Summable fun p : ℤ × ℤ => ((heat y (place a p) : ℝ) : ℂ) := Complex.summable_ofReal.2 ((summable_heat hy).comp_injective (place_injective a))
  -- the swapped family
  let F : ℤ → ℤ → ℂ := fun m k => Complex.exp (-π * (3 * y / 2 : ℝ) * ((m : ℂ) + 2 * a / 3) ^ 2) * Complex.exp (-π * (k : ℂ) ^ 2 / (2 * y : ℝ) - 2 * π * Complex.I * (-(m : ℂ) / 2) * k)
  have hF : Summable (Function.uncurry F) := by
    have b1 : 0 < π * (3 * y / 2) := by positivity
    have b2 : 0 < π / (2 * y) := by positivity
    have h := (summable_gauss_shift b1 (2 * a / 3)).mul_of_nonneg (summable_gauss b2) (fun n => (Real.exp_pos _).le) fun n => (Real.exp_pos _).le
    refine Summable.of_norm (h.congr fun p => ?_)
    show _ = ‖Complex.exp _ * Complex.exp _‖
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    congr 2
    · have : -π * ((3 * y / 2 : ℝ) : ℂ) * ((p.1 : ℂ) + 2 * a / 3) ^ 2 = ((-(π * (3 * y / 2)) * ((p.1 : ℝ) + 2 * a / 3) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    · have : -π * (p.2 : ℂ) ^ 2 / ((2 * y : ℝ) : ℂ) - 2 * π * Complex.I * (-(p.1 : ℂ) / 2) * p.2 =
          ((-(π / (2 * y)) * (p.2 : ℝ) ^ 2 : ℝ) : ℂ) + ((π * p.1 * p.2 : ℝ) : ℂ) * Complex.I := by push_cast; field_simp; ring
      rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have s2 : Summable fun q : ℤ × ℤ => Complex.exp (2 * π * Complex.I * a * (q.2 - q.1) / 3) * ((heat (1 / y) (q.2, q.1) : ℝ) : ℂ) := by
    have h := (summable_heat (by positivity : 0 < 1 / y)).comp_injective (Equiv.prodComm ℤ ℤ).injective
    refine Summable.of_norm (h.congr fun q => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heat_pos _ _).le]
    have : 2 * π * Complex.I * a * ((q.2 : ℂ) - q.1) / 3 = ((2 * π * a * (q.2 - q.1) / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
    rfl
  have c1 : ((√(1 / (2 * y)) : ℝ) : ℂ) * ((√(1 / (3 * y / 2)) : ℝ) : ℂ) = ((1 / (√3 * y) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 1
    have : 1 / (2 * y) * (1 / (3 * y / 2)) = (1 / (√3 * y)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  calc ∑' p : ℤ × ℤ, ((heat y (place a p) : ℝ) : ℂ) = ∑' m : ℤ, ∑' n : ℤ, ((heat y (place a (m, n)) : ℝ) : ℂ) := s1.tsum_prod
    _ = ∑' m : ℤ, ((√(1 / (2 * y)) : ℝ) : ℂ) * ∑' k : ℤ, F m k := by
        refine tsum_congr fun m => ?_
        simp only [t1]
        rw [tsum_mul_left, gauss_shift h2y, tsum_mul_left]
        ring
    _ = ((√(1 / (2 * y)) : ℝ) : ℂ) * ∑' k : ℤ, ∑' m : ℤ, F m k := by rw [tsum_mul_left, hF.tsum_comm]
    _ = ((√(1 / (2 * y)) : ℝ) : ℂ) * ∑' k : ℤ, ((√(1 / (3 * y / 2)) : ℝ) : ℂ) *
          ∑' l : ℤ, Complex.exp (2 * π * Complex.I * a * ((l : ℂ) - k) / 3) * ((heat (1 / y) (l, k) : ℝ) : ℂ) := by
        congr 1
        refine tsum_congr fun k => ?_
        have e : ∀ m : ℤ, F m k = Complex.exp (-π * (k : ℂ) ^ 2 / (2 * y : ℝ)) * Complex.exp (-π * (3 * y / 2 : ℝ) * ((m : ℂ) + 2 * a / 3) ^ 2 + π * Complex.I * k * m) := by
          intro m
          show Complex.exp _ * Complex.exp _ = _
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        simp only [e]
        rw [tsum_mul_left, gauss_phase h3y, mul_left_comm, ← tsum_mul_left]
        congr 1
        refine tsum_congr fun l => ?_
        have per : Complex.exp (2 * π * Complex.I * a * ((l : ℂ) - k) / 3) = Complex.exp (-(2 * π * Complex.I * (2 * a / 3) * ((l : ℂ) + k / 2))) := by
          rw [Complex.exp_eq_exp_iff_exists_int]
          refine ⟨a * l, ?_⟩
          push_cast
          ring
        rw [per, heat, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        unfold quad
        push_cast
        field_simp
        ring
    _ = ((1 / (√3 * y) : ℝ) : ℂ) * ∑' q : ℤ × ℤ, Complex.exp (2 * π * Complex.I * a * (q.2 - q.1) / 3) * ((heat (1 / y) (q.2, q.1) : ℝ) : ℂ) := by
        rw [tsum_mul_left, ← mul_assoc, c1, s2.tsum_prod]

/-! ## 3. The shares of the three colours -/

/-- The colour of a place. -/
def tint (z : ℤ × ℤ) : ZMod 3 := ((z.1 - z.2 : ℤ) : ZMod 3)

/-- The share of the colour `a`: the sum of `e^{−π y |v|²}` over its places. -/
def share (a : ZMod 3) (y : ℝ) : ℝ := ∑' z : ℤ × ℤ, if tint z = a then heat y z else 0

theorem summable_share {y : ℝ} (hy : 0 < y) (a : ZMod 3) : Summable fun z : ℤ × ℤ => if tint z = a then heat y z else 0 := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) (summable_heat hy) <;> split_ifs
  · exact (heat_pos y z).le
  · exact le_rfl
  · exact le_rfl
  · exact (heat_pos y z).le

theorem share_coset (a : ℤ) (y : ℝ) : share (a : ZMod 3) y = ∑' p : ℤ × ℤ, heat y (place a p) := by
  have hc : ∀ p, tint (place a p) = (a : ZMod 3) := fun p => by
    have e : ((place a p).1 - (place a p).2 : ℤ) = a + 3 * (p.1 - p.2) := by unfold place; ring
    unfold tint
    rw [e]
    push_cast
    rw [three_zero, zero_mul, add_zero]
  have hs : Function.support (fun z : ℤ × ℤ => if tint z = (a : ZMod 3) then heat y z else 0) ⊆ Set.range (place a) := by
    intro z hz
    have h1 : tint z = (a : ZMod 3) := by
      by_contra h
      exact hz (if_neg h)
    have h2 : (3 : ℤ) ∣ z.1 - z.2 - a := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_
      unfold tint at h1
      push_cast at h1 ⊢
      rw [h1, sub_self]
    obtain ⟨k, hk⟩ := h2
    refine ⟨(z.2 + 2 * k, z.2 + k), ?_⟩
    unfold place
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith
  rw [share, ← (place_injective a).tsum_eq hs]
  exact tsum_congr fun p => if_pos (hc p)

/-- The real part of the phase: `1` at no colour, `−½` at the two others. -/
theorem cos_third (k : ℤ) : Real.cos (2 * π * k / 3) = if (k : ZMod 3) = 0 then 1 else -1 / 2 := by
  have h3 : Real.cos (2 * π / 3) = -1 / 2 := by
    have : 2 * π / 3 = π - π / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h4 : Real.cos (4 * π / 3) = -1 / 2 := by
    have : 4 * π / 3 = π / 3 + π := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  obtain ⟨j, hj⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := ⟨k / 3, by omega⟩
  rcases hj with rfl | rfl | rfl
  · have e : 2 * π * ((3 * j : ℤ) : ℝ) / 3 = j * (2 * π) := by push_cast; ring
    have z : ((3 * j : ℤ) : ZMod 3) = 0 := by push_cast; rw [three_zero, zero_mul]
    rw [e, Real.cos_int_mul_two_pi, if_pos z]
  · have e : 2 * π * ((3 * j + 1 : ℤ) : ℝ) / 3 = 2 * π / 3 + j * (2 * π) := by push_cast; ring
    have z : ((3 * j + 1 : ℤ) : ZMod 3) ≠ 0 := by push_cast; rw [three_zero, zero_mul, zero_add]; decide
    rw [e, Real.cos_add_int_mul_two_pi, h3, if_neg z]
  · have e : 2 * π * ((3 * j + 2 : ℤ) : ℝ) / 3 = 4 * π / 3 + j * (2 * π) := by push_cast; ring
    have z : ((3 * j + 2 : ℤ) : ZMod 3) ≠ 0 := by push_cast; rw [three_zero, zero_mul, zero_add]; decide
    rw [e, Real.cos_add_int_mul_two_pi, h4, if_neg z]

/-- The flip in real numbers. -/
theorem share_flip {y : ℝ} (hy : 0 < y) (a : ℤ) : share (a : ZMod 3) (1 / y) = y / √3 * ∑' z : ℤ × ℤ, Real.cos (2 * π * (a * (z.1 - z.2) : ℤ) / 3) * heat y z := by
  have hy' : 0 < 1 / y := by positivity
  have h := coset_flip hy' a
  rw [one_div_one_div] at h
  have hs : Summable fun q : ℤ × ℤ => Complex.exp (2 * π * Complex.I * a * (q.2 - q.1) / 3) * ((heat y (q.2, q.1) : ℝ) : ℂ) := by
    have h := (summable_heat hy).comp_injective (Equiv.prodComm ℤ ℤ).injective
    refine Summable.of_norm (h.congr fun q => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heat_pos _ _).le]
    have : 2 * π * Complex.I * a * ((q.2 : ℂ) - q.1) / 3 = ((2 * π * a * (q.2 - q.1) / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
    rfl
  have h2 := congrArg Complex.re h
  rw [← Complex.ofReal_tsum, Complex.ofReal_re, ← share_coset, Complex.re_ofReal_mul, Complex.re_tsum hs] at h2
  rw [h2]
  congr 1
  · field_simp
  · rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
    refine tsum_congr fun q => ?_
    show (Complex.exp (2 * π * Complex.I * a * ((q.1 : ℂ) - q.2) / 3) * ((heat y q : ℝ) : ℂ)).re = _
    have : 2 * π * Complex.I * a * ((q.1 : ℂ) - q.2) / 3 = ((2 * π * (a * (q.1 - q.2) : ℤ) / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]

theorem quad_neg (z : ℤ × ℤ) : quad (-z) = quad z := by
  unfold quad
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

/-- **A colour and its anticolour have the same share.** -/
theorem share_two (y : ℝ) : share 2 y = share 1 y := by
  rw [share, share, ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun z => ?_
  have h1 : tint (-z) = -tint z := by unfold tint; simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring
  have h2 : ∀ a : ZMod 3, -a = 2 ↔ a = 1 := by decide
  have h3 : heat y (-z) = heat y z := by unfold heat; rw [quad_neg]
  simp only [Equiv.neg_apply, h1, h2, h3]

theorem total {y : ℝ} (hy : 0 < y) : ∑' z, heat y z = share 0 y + 2 * share 1 y := by
  have h : share 0 y + share 1 y + share 2 y = ∑' z, heat y z := by
    unfold share
    rw [← (summable_share hy 0).tsum_add (summable_share hy 1), ← ((summable_share hy 0).add (summable_share hy 1)).tsum_add (summable_share hy 2)]
    refine tsum_congr fun z => ?_
    have : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    have d1 : (0 : ZMod 3) ≠ 1 := by decide
    have d2 : (0 : ZMod 3) ≠ 2 := by decide
    have d3 : (1 : ZMod 3) ≠ 2 := by decide
    rcases this (tint z) with k | k | k <;> simp [k, d1, d2, d3, d1.symm, d2.symm, d3.symm]
  rw [← h, share_two]
  ring

/-- **The flip of no colour**: the sum of all three. -/
theorem flip_zero {y : ℝ} (hy : 0 < y) : share 0 (1 / y) = y / √3 * (share 0 y + 2 * share 1 y) := by
  have h := share_flip hy 0
  rw [Int.cast_zero] at h
  rw [h, ← total hy]
  congr 1
  refine tsum_congr fun z => ?_
  simp

/-- **The flip of a colour**: the difference. -/
theorem flip_one {y : ℝ} (hy : 0 < y) : share 1 (1 / y) = y / √3 * (share 0 y - share 1 y) := by
  have h := share_flip hy 1
  rw [Int.cast_one] at h
  rw [h]
  congr 1
  have e : ∀ z : ℤ × ℤ, Real.cos (2 * π * (1 * (z.1 - z.2) : ℤ) / 3) * heat y z = 3 / 2 * (if tint z = 0 then heat y z else 0) - 1 / 2 * heat y z := by
    intro z
    rw [one_mul, cos_third]
    unfold tint
    split_ifs <;> ring
  simp only [e]
  rw [((summable_share hy 0).mul_left _).tsum_sub ((summable_heat hy).mul_left _), tsum_mul_left, tsum_mul_left, total hy]
  unfold share
  ring

/-! ## 4. The balanced time, cold and hot -/

theorem share_zero_ge {y : ℝ} (hy : 0 < y) : 1 ≤ share 0 y := by
  have h := (summable_share hy 0).le_tsum (0, 0) fun z _ => by split_ifs; exacts [(heat_pos y z).le, le_rfl]
  have e : (if tint (0, 0) = 0 then heat y (0, 0) else 0) = 1 := by simp [tint, heat, quad]
  rwa [e] at h

theorem share_nonneg (a : ZMod 3) (y : ℝ) : 0 ≤ share a y := tsum_nonneg fun z => by split_ifs; exacts [(heat_pos y z).le, le_rfl]

/-- **At the balanced time a colour has exactly `(√3 − 1)/2` of the share of no colour.** -/
theorem balanced_share : share 1 1 / share 0 1 = (√3 - 1) / 2 := by
  have h := flip_zero one_pos
  have h0 := share_zero_ge one_pos
  have hs : 0 < √3 := by positivity
  rw [one_div_one, one_div, inv_mul_eq_div, eq_div_iff hs.ne'] at h
  rw [div_eq_div_iff (by linarith) two_ne_zero]
  linarith

/-- The share of a colour falls at least as fast as `e^{−2πy/3}`. -/
theorem share_one_le {y : ℝ} (hy : 1 ≤ y) : share 1 y ≤ share 1 1 * Real.exp (-(2 * π / 3) * (y - 1)) := by
  have hy0 : 0 < y := by linarith
  have hpi := Real.pi_pos
  unfold share
  rw [← tsum_mul_right]
  refine (summable_share hy0 1).tsum_le_tsum (fun z => ?_) ((summable_share one_pos 1).mul_right _)
  split_ifs with h
  · have hq : (1 : ℝ) ≤ quad z := by
      exact_mod_cast one_le_quad (z := z) (by unfold tint at h; rw [h]; decide)
    unfold heat
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ 2 * π / 3 * ((y - 1) * (quad z - 1)) := by
      have h1 : 0 ≤ (y - 1) * ((quad z : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      positivity
    linarith
  · rw [zero_mul]

/-- **Cold confines**: far up in time colour is frozen out. -/
theorem cold_confines : Tendsto (fun y => share 1 y / share 0 y) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun y : ℝ => share 1 1 * Real.exp (-(2 * π / 3) * (y - 1))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => (2 * π / 3) * (y - 1)) atTop atTop := (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop (by positivity)
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (share 1 1)
    rw [mul_zero] at h3
    refine h3.congr fun y => ?_
    simp only [Function.comp_apply]
    ring_nf
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact div_nonneg (share_nonneg _ _) (share_nonneg _ _)
  · filter_upwards [eventually_ge_atTop 1] with y hy
    exact (div_le_self (share_nonneg _ _) (share_zero_ge (by linarith))).trans (share_one_le hy)

/-- The ratio under the flip. -/
theorem ratio_flip {y : ℝ} (hy : 0 < y) : share 1 (1 / y) / share 0 (1 / y) = (1 - share 1 y / share 0 y) / (1 + 2 * (share 1 y / share 0 y)) := by
  have h0 := share_zero_ge hy
  have h1 := share_nonneg 1 y
  have hs : 0 < √3 := by positivity
  rw [flip_zero hy, flip_one hy]
  have p : 0 < share 0 y := by linarith
  have q : 0 < share 0 y + 2 * share 1 y := by linarith
  field_simp

/-- **Heat frees**: at the other end of time the three colours are alike. -/
theorem hot_frees : Tendsto (fun y => share 1 y / share 0 y) (𝓝[>] 0) (𝓝 1) := by
  have h1 := cold_confines
  have h2 : Tendsto (fun y => (1 - share 1 y / share 0 y) / (1 + 2 * (share 1 y / share 0 y))) atTop (𝓝 ((1 - 0) / (1 + 2 * 0))) :=
    (h1.const_sub 1).div ((h1.const_mul 2).const_add 1) (by norm_num)
  have e : ((1 : ℝ) - 0) / (1 + 2 * 0) = 1 := by norm_num
  rw [e] at h2
  have h3 := h2.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y⁻¹ := inv_pos.2 hy
  have := ratio_flip hy'
  rw [one_div, inv_inv] at this
  exact this.symm

/-! ## 5. The codes the flip does not see -/

/-- The product of the shares of the letters of a word. -/
theorem prod_share {n : ℕ} (w : Fin n → ZMod 3) (y : ℝ) : ∏ i, share (w i) y = share 0 y ^ (n - weight w) * share 1 y ^ weight w := by
  have h : ∀ a : ZMod 3, share a y = if a ≠ 0 then share 1 y else share 0 y := by
    intro a
    have : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rcases this with rfl | rfl | rfl
    · simp
    · simp
    · rw [if_pos (by decide), share_two]
  rw [Finset.prod_congr rfl fun i _ => h (w i), Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => w i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at this
  unfold weight
  omega

/-- The sum over the words of the tetracode, for four crystals. -/
def fourSum (y : ℝ) : ℝ := ∑ p : ZMod 3 × ZMod 3, ∏ i, share (RH.ColourGlue.word p.1 p.2 i) y

theorem fourSum_eq (y : ℝ) : fourSum y = share 0 y ^ 4 + 8 * (share 0 y * share 1 y ^ 3) := by
  have hw : ∀ p : ZMod 3 × ZMod 3, weight (RH.ColourGlue.word p.1 p.2) = if p = 0 then 0 else 3 := by decide
  have e : ∀ p : ZMod 3 × ZMod 3, ∏ i, share (RH.ColourGlue.word p.1 p.2 i) y = if p = 0 then share 0 y ^ 4 else share 0 y * share 1 y ^ 3 := by
    intro p
    rw [prod_share, hw]
    split_ifs <;> norm_num
  rw [fourSum, Finset.sum_congr rfl fun p _ => e p, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have c1 : (Finset.univ.filter fun p : ZMod 3 × ZMod 3 => p = 0).card = 1 := by decide
  have c2 : (Finset.univ.filter fun p : ZMod 3 × ZMod 3 => ¬p = 0).card = 8 := by decide
  rw [c1, c2, one_smul, nsmul_eq_mul]
  norm_num

/-- **Four crystals glued by the tetracode keep their form under the flip.** -/
theorem tetracode_flip {y : ℝ} (hy : 0 < y) : fourSum (1 / y) = y ^ 4 * fourSum y := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (y / √3) ^ 4 = y ^ 4 / 9 := by
    rw [div_pow]
    congr 1
    calc √3 ^ 4 = (√3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [h3]; norm_num
  rw [fourSum_eq, fourSum_eq, flip_zero hy, flip_one hy]
  linear_combination ((share 0 y + 2 * share 1 y) ^ 4 + 8 * (share 0 y + 2 * share 1 y) * (share 0 y - share 1 y) ^ 3) * h4

/-- The sum over the words of the Golay code, for twelve. -/
def twelveSum (y : ℝ) : ℝ := ∑ c, ∏ i, share (golay c i) y

theorem golay_values (c : Fin 6 → ZMod 3) : weight (golay c) = 0 ∨ weight (golay c) = 6 ∨ weight (golay c) = 9 ∨ weight (golay c) = 12 := by
  by_cases h : golay c = 0
  · left
    rw [h]
    simp [weight]
  · obtain ⟨h1, h2⟩ := golay_distance c h
    have h3 : weight (golay c) ≤ 12 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 12)
    omega

theorem twelveSum_eq (y : ℝ) : twelveSum y = share 0 y ^ 12 + 264 * (share 0 y ^ 6 * share 1 y ^ 6) + 440 * (share 0 y ^ 3 * share 1 y ^ 9) + 24 * share 1 y ^ 12 := by
  have e : ∀ c, ∏ i, share (golay c i) y = (if weight (golay c) = 0 then share 0 y ^ 12 else 0) + (if weight (golay c) = 6 then share 0 y ^ 6 * share 1 y ^ 6 else 0) +
      (if weight (golay c) = 9 then share 0 y ^ 3 * share 1 y ^ 9 else 0) + (if weight (golay c) = 12 then share 1 y ^ 12 else 0) := by
    intro c
    rw [prod_share]
    rcases golay_values c with h | h | h | h <;> simp [h]
  obtain ⟨n0, n6, n9, n12⟩ := golay_weights
  rw [twelveSum, Finset.sum_congr rfl fun c _ => e c]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const, n0, n6, n9, n12, one_smul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

/-- **Twelve crystals glued by the Golay code keep their form under the flip.** -/
theorem golay_flip {y : ℝ} (hy : 0 < y) : twelveSum (1 / y) = y ^ 12 * twelveSum y := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (y / √3) ^ 12 = y ^ 12 / 729 := by
    rw [div_pow]
    congr 1
    calc √3 ^ 12 = (√3 ^ 2) ^ 6 := by ring
      _ = 729 := by rw [h3]; norm_num
  rw [twelveSum_eq, twelveSum_eq, flip_zero hy, flip_one hy]
  linear_combination ((share 0 y + 2 * share 1 y) ^ 12 + 264 * ((share 0 y + 2 * share 1 y) ^ 6 * (share 0 y - share 1 y) ^ 6) +
    440 * ((share 0 y + 2 * share 1 y) ^ 3 * (share 0 y - share 1 y) ^ 9) + 24 * (share 0 y - share 1 y) ^ 12) * h4

end RH.ColourStack

#print axioms RH.ColourStack.coset_flip
#print axioms RH.ColourStack.flip_zero
#print axioms RH.ColourStack.flip_one
#print axioms RH.ColourStack.share_two
#print axioms RH.ColourStack.balanced_share
#print axioms RH.ColourStack.cold_confines
#print axioms RH.ColourStack.hot_frees
#print axioms RH.ColourStack.ratio_flip
#print axioms RH.ColourStack.fourSum_eq
#print axioms RH.ColourStack.tetracode_flip
#print axioms RH.ColourStack.twelveSum_eq
#print axioms RH.ColourStack.golay_flip
