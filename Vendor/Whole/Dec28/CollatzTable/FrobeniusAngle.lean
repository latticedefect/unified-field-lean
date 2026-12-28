import Vendor.Whole.Dec27.Collatz.CycleCircle
import Vendor.Whole.Dec27.Collatz.LoopBench
import Vendor.Whole.Dec27.Collatz.CycleGap

/-!
# A Collatz composite is a Frobenius pair at the imaginary angle `iΛ/2`

Tom, 2026-12-28: "is the collatz rellay just frobius playing out over the primes when I look at the sato-tate", then "Lean first.
Prove the angle reading (cos θ = cosh(Λ/2)) and the X(D) one before any page".

**What was there.** The composite of a pattern of `K` steps, `m` of them odd, is `holo ε K = (3^m S; 0 2^K)`
(`RH.Collatz.holo_eq`), with trace `3^m + 2^K` and determinant `q = 3^m 2^K` (`holo_trace`, `holo_det`). Its boost is
`sinh²(Λ/2)`, `Λ = K log 2 − m log 3` (`loop_boost`), and it is never in the band `l² ≤ 4q` (`loop_outside_band`). The roots
on the circle of radius `√q` are `circleRoot q θ = √q e^{iθ}`, with `circleRoot q θ + circleRoot q (−θ) = 2√q cos θ`
(`circleRoot_add`). A Frobenius of an elliptic curve at a good prime `p` has trace `a_p = 2√p cos θ_p` with `θ_p` real, which is
Hasse's bound `a_p² ≤ 4p`: the band, the light cone of `RH.PrimeLayer.DecayCone`.

**In Lean.**
* **`holo_roots`**: the two diagonal entries of the composite are the roots on the circle at the imaginary angle `±iΛ/2`:
  `3^m = circleRoot q (iΛ/2)` and `2^K = circleRoot q (−iΛ/2)`.
* **`loop_angle`**: so the trace is `2√q cos θ` at `θ = iΛ/2`; **`loop_angle_cosh`**: `trace = 2√q cosh(Λ/2)`, that is
  `cos θ = cosh(Λ/2)`.
* **`real_angle_iff_band`**: a pair with real trace `l` and product `q ≥ 0` has a real angle, `l = 2√q cos θ` for a real `θ`,
  exactly when `l² ≤ 4q`. **`loop_no_real_angle`**: for `K ≥ 1` a Collatz composite has no real angle; its angle sits off the
  interval where the Sato–Tate angles of an elliptic curve live, at imaginary distance `Λ/2`.
* **`cycle_edge`**: a cycle whose elements are all at least `n₀` has `(3n₀ + 1)(1 − e^{−Λ}) ≤ m`: the nearer the angle is to the
  real interval, the larger the cycle can be.

**What this does not see.** Every statement here sees a pattern only through `K` and `m`; patterns with the same counts have the
same angle (`RH.Collatz.holo_trace_eq_of_count`). Whether a pattern closes is decided by the corner `S`, at the primes of the gap
(`LevelCurve.lean`).

**Triviality check.** `holo_roots` is the identity `√(2^K 3^m)·√(3^m/2^K) = 3^m`; what it adds is that the composite's entries are
the circle's roots at one complex angle, so that the Sato–Tate parametrisation applies to a Collatz pattern verbatim, with the angle
imaginary. `real_angle_iff_band` is `arccos`; `loop_no_real_angle` is it with `loop_outside_band`. `cycle_edge` is `cycle_gap`
divided by `2^K`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzTable

open Real Finset RH.Collatz

/-! ## The roots at an imaginary angle -/

/-- If `e^L = b/a` with `a, b > 0`, then `√(b a) e^{−L/2} = a`. -/
theorem sqrt_mul_exp_neg_half {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : exp L = b / a) :
    √(b * a) * exp (-(L / 2)) = a := by
  have ht : exp (L / 2) * exp (L / 2) = b / a := by rw [← exp_add, add_halves, hL]
  have hs : √(b * a) * √(b * a) = b * a := Real.mul_self_sqrt (by positivity)
  have hpos : 0 < √(b * a) * exp (-(L / 2)) := by positivity
  have hsq : (√(b * a) * exp (-(L / 2))) ^ 2 = a ^ 2 := by
    have e : exp (-(L / 2)) * exp (-(L / 2)) = a / b := by
      rw [← exp_add, ← neg_add, add_halves, exp_neg, hL, inv_div]
    calc (√(b * a) * exp (-(L / 2))) ^ 2 = (√(b * a) * √(b * a)) * (exp (-(L / 2)) * exp (-(L / 2))) := by ring
      _ = (b * a) * (a / b) := by rw [hs, e]
      _ = a ^ 2 := by field_simp
  exact (pow_left_inj₀ hpos.le ha.le two_ne_zero).1 hsq

/-- If `e^L = b/a` with `a, b > 0`, then `√(b a) e^{L/2} = b`. -/
theorem sqrt_mul_exp_half {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : exp L = b / a) :
    √(b * a) * exp (L / 2) = b := by
  have hs : √(b * a) * √(b * a) = b * a := Real.mul_self_sqrt (by positivity)
  have hpos : 0 < √(b * a) * exp (L / 2) := by positivity
  have hsq : (√(b * a) * exp (L / 2)) ^ 2 = b ^ 2 := by
    have e : exp (L / 2) * exp (L / 2) = b / a := by rw [← exp_add, add_halves, hL]
    calc (√(b * a) * exp (L / 2)) ^ 2 = (√(b * a) * √(b * a)) * (exp (L / 2) * exp (L / 2)) := by ring
      _ = (b * a) * (b / a) := by rw [hs, e]
      _ = b ^ 2 := by field_simp
  exact (pow_left_inj₀ hpos.le hb.le two_ne_zero).1 hsq

/-- **The composite's entries are the roots on the circle of radius `√q` at the imaginary angle `±iΛ/2`**: with
`q = 2^K 3^m` and `Λ = K log 2 − m log 3`, `3^m = √q e^{i·(iΛ/2)}` and `2^K = √q e^{−i·(iΛ/2)}`. -/
theorem holo_roots (ε : ℕ → Bool) (K : ℕ) :
    (((holo ε K) 0 0 : ℤ) : ℂ) =
        circleRoot ((2 : ℝ) ^ K * 3 ^ patOdd ε K) (Complex.I * ((logForm K (patOdd ε K) / 2 : ℝ) : ℂ)) ∧
      (((holo ε K) 1 1 : ℤ) : ℂ) =
        circleRoot ((2 : ℝ) ^ K * 3 ^ patOdd ε K) (-(Complex.I * ((logForm K (patOdd ε K) / 2 : ℝ) : ℂ))) := by
  set m := patOdd ε K with hm
  have ha : (0 : ℝ) < 3 ^ m := by positivity
  have hb : (0 : ℝ) < 2 ^ K := by positivity
  have hL := exp_logForm K m
  have e1 : Complex.I * (Complex.I * ((logForm K m / 2 : ℝ) : ℂ)) = ((-(logForm K m / 2) : ℝ) : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
  have e2 : Complex.I * -(Complex.I * ((logForm K m / 2 : ℝ) : ℂ)) = ((logForm K m / 2 : ℝ) : ℂ) := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; push_cast; ring
  have h00 : (holo ε K) 0 0 = 3 ^ m := by rw [holo_eq]; rfl
  have h11 : (holo ε K) 1 1 = 2 ^ K := by rw [holo_eq]; rfl
  refine ⟨?_, ?_⟩
  · rw [h00, circleRoot, e1, ← Complex.ofReal_exp, ← Complex.ofReal_mul, sqrt_mul_exp_neg_half ha hb hL]
    push_cast; ring
  · rw [h11, circleRoot, e2, ← Complex.ofReal_exp, ← Complex.ofReal_mul, sqrt_mul_exp_half ha hb hL]
    push_cast; ring

/-- **`θ = iΛ/2`**: the trace of the composite is `2√q cos θ` at the imaginary angle `θ = iΛ/2`. -/
theorem loop_angle (ε : ℕ → Bool) (K : ℕ) :
    (((holo ε K).trace : ℤ) : ℂ) = 2 * ((√((2 : ℝ) ^ K * 3 ^ patOdd ε K) : ℝ) : ℂ) *
      Complex.cos (Complex.I * ((logForm K (patOdd ε K) / 2 : ℝ) : ℂ)) := by
  rw [← circleRoot_add, ← (holo_roots ε K).1, ← (holo_roots ε K).2, Matrix.trace_fin_two]
  push_cast
  ring

/-- **`cos θ = cosh(Λ/2)`**: the trace of the composite is `2√q cosh(Λ/2)`. -/
theorem loop_angle_cosh (ε : ℕ → Bool) (K : ℕ) :
    (((holo ε K).trace : ℤ) : ℝ) = 2 * √((2 : ℝ) ^ K * 3 ^ patOdd ε K) * cosh (logForm K (patOdd ε K) / 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast, loop_angle, mul_comm Complex.I, Complex.cos_mul_I]
  push_cast
  ring

/-! ## The band: real angles -/

/-- **A pair has a real angle exactly when it is in the band**: for real `l` and `q ≥ 0`, `l = 2√q cos θ` for some real `θ`
exactly when `l² ≤ 4q`. -/
theorem real_angle_iff_band {l q : ℝ} (hq : 0 ≤ q) :
    (∃ θ : ℝ, l = 2 * √q * Real.cos θ) ↔ RH.WaveDoors.Band l q := by
  unfold RH.WaveDoors.Band
  have hs : √q ^ 2 = q := Real.sq_sqrt hq
  constructor
  · rintro ⟨θ, rfl⟩
    have hc := Real.cos_sq_le_one θ
    calc (2 * √q * Real.cos θ) ^ 2 = 4 * √q ^ 2 * Real.cos θ ^ 2 := by ring
      _ ≤ 4 * √q ^ 2 * 1 := by gcongr
      _ = 4 * q := by rw [hs]; ring
  · intro h
    rcases hq.eq_or_lt with h0 | hpos
    · subst h0
      have : l = 0 := by nlinarith [sq_nonneg l]
      exact ⟨0, by simp [this]⟩
    · have hsq : 0 < √q := Real.sqrt_pos.2 hpos
      set x := l / (2 * √q) with hx
      have hx2 : x ^ 2 ≤ 1 := by
        rw [hx, div_pow, div_le_one (by positivity), mul_pow, hs]
        linarith
      have hab : |x| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]; exact hx2
      refine ⟨Real.arccos x, ?_⟩
      rw [Real.cos_arccos (abs_le.1 hab).1 (abs_le.1 hab).2, hx]
      field_simp

/-- **A Collatz composite has no real angle**: for `K ≥ 1` its trace is `2√q cos θ` for no real `θ`, `q` its determinant. Its
angle `iΛ/2` lies off the interval of real angles, where Hasse's bound puts every Frobenius angle of an elliptic curve. -/
theorem loop_no_real_angle (ε : ℕ → Bool) {K : ℕ} (hK : 0 < K) :
    ¬ ∃ θ : ℝ, (((holo ε K).trace : ℤ) : ℝ) = 2 * √(((holo ε K).det : ℤ) : ℝ) * Real.cos θ := by
  rw [real_angle_iff_band (by rw [holo_det]; positivity)]
  exact (loop_outside_band ε hK).1

/-! ## How near the edge a cycle sits -/

/-- **The nearer the angle is to the real interval, the larger the cycle**: a cycle of `K` steps, `m` of them odd, all of whose
elements are at least `n₀`, has `(3n₀ + 1)(1 − e^{−Λ}) ≤ m`, where `Λ/2` is the imaginary part of its angle. -/
theorem cycle_edge {n K n₀ : ℕ} (hn : 0 < n) (hK : orbit n K = n) (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) :
    ((3 * n₀ + 1 : ℕ) : ℝ) * (1 - exp (-(logForm K (oddSteps n K).card))) ≤ (oddSteps n K).card := by
  set m := (oddSteps n K).card with hm
  have hg := cycle_gap hn hK h₀
  rw [← hm] at hg
  have hb : (0 : ℝ) < 2 ^ K := by positivity
  have he : exp (-(logForm K m)) = (3 : ℝ) ^ m / 2 ^ K := by rw [exp_neg, exp_logForm, inv_div]
  rw [he]
  by_cases h : 3 ^ m ≤ 2 ^ K
  · have hR : ((3 * n₀ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K - 3 ^ m) ≤ m * 2 ^ K := by
      have := (Nat.cast_le (α := ℝ)).2 hg
      rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_mul] at this
      push_cast at this ⊢
      linarith
    have : (1 : ℝ) - 3 ^ m / 2 ^ K = ((2 : ℝ) ^ K - 3 ^ m) / 2 ^ K := by field_simp
    rw [this, ← mul_div_assoc, div_le_iff₀ hb]
    linarith
  · rw [not_le] at h
    have h1 : (1 : ℝ) - 3 ^ m / 2 ^ K ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hb, one_mul]; exact_mod_cast h.le
    have h3 : (0 : ℝ) ≤ ((3 * n₀ + 1 : ℕ) : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ m := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3 h1]

end RH.CollatzTable
