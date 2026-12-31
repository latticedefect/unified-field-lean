import Vendor.Whole.Dec30.WaysJoins.WaveCosines
import Vendor.Whole.Dec30.WaysJoins.Splitting

/-!
# The two shapes of a gravitational wave part

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics".

`Splitting.lean` has the algebra of the number `c = |a⁸ + 14 a⁴b⁴ + b⁸| / 12`; that the waves run at `1 ± c q²` was a computation. Here it is proved, for the curvature of the ways, which is Regge's equation to first order (`regge_is_wayCurv`, `real_wave`).

* **`waves_part`**: take a direction `n` in space with `c = split3 n` not 0. For every `ε` and every small enough wave number `q` there are waves with no curvature that strain a cell, with a frequency within `ε q³` of `q (1 + c q²)`, and others within `ε q³` of `q (1 − c q²)`.
* **`speeds_near`**, `waves_only`: there are no others: for every such wave with small `q` and small `ω > 0`, `((ω − q)/q³)²` is within `C q²` of `c²`. `near_light`: `|ω − q| ≤ 768 q³`.
* **`split_spinor`**: `c` is the form `eighth` of `Splitting.lean`, over 12, in the spinor of the direction.
* `split_values`, **`split_le`**: `1/12` along an axis, and nowhere more; `1/16` along a diagonal of a face; 0 along a diagonal of the cube. `axis_two`, `cube_one`: along an axis the condition falls into two factors, along a diagonal of the cube it is a square.

**How.** Near the light cone the three crosses give `σ = −(s + δ) q⁴`, with `ω = q (1 + s q²)` and three numbers `δ` that add up to 0 (`lean3`, `lean_sum`). The condition is then `3 s² = ½ Σ δ²` (`two_roots`, `split_sq`). So the splitting is the size of what is left of three crosses when their mean is taken off.

**What it teaches.** The form in the splitting is the one that Hurwitz's 24 units keep in the eighth degree (`eighth_kept`, `eighth_eigenform`: `invDim 8 = 1`). The proof here finds it by the way of the crosses, and `split_spinor` is an identity of polynomials that says the two are one. **Why it has to be that form** is an argument and not proved: what mixes the two hands of a wave to this order is a form of the eighth degree in the spinor that the units keep, and there is one. By the same argument nothing at this order moves the mean of the two speeds, for that takes a form of the fourth degree, and the units keep none (`invDim 4 = 0`). And nothing at this order changes the speed of light, for that takes a form of the second or of the fourth; in the numbers light with an action made of the triangles has `ω = q` to this order. The number `1/12` is not given by symmetry. In the numbers other rules that are blind to the moves have the same form with another number.

**In the books already.** J. Washburn and E. Allahyarov, arXiv 2612.04408 (1 December 2026, not refereed as far as seen): on the Kuhn lattice the two speeds differ by a multiple of `√((1 + Σ nᵢ⁴)² − 48 n₁²n₂²n₃²)`, the same function of the direction as `split3`, proved there by exact arithmetic on a computer. Their mean depends on the direction as well.
**Triviality check.** `split_spinor`, `axis_two` and `cube_one` are identities.
**Not shown.** That at each of the two speeds there is one shape only besides moves (in the numbers it is so). Waves along the diagonals of the cube, where `c = 0`; in the numbers there are two with one speed.
**What it is not.** A statement on the world. `q` is in units of the lattice, and `ω` is a frequency after the sign of time is turned (`WaveCosines.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix Filter Topology
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Cosines to the fourth power -/

theorem cos_four {x : ℝ} (hx : |x| ≤ 1) : |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have n : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by rw [n]; exact hx) (n := 6) (by norm_num)
  have e : Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 6, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) = ((Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) : ℝ) : ℂ) + ((Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast [Nat.factorial]
    linear_combination (-(x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 * Complex.I / 6 - (x : ℂ) ^ 4 * (Complex.I ^ 2 - 1) / 24 - (x : ℂ) ^ 5 * Complex.I * (Complex.I ^ 2 - 1) / 120) * I2
  have s : |x| ^ 6 = x ^ 6 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  have p : 0 ≤ x ^ 6 := by positivity
  rw [e, n, s] at h
  have r := ((Complex.abs_re_le_norm _).trans h).trans (mul_le_of_le_one_right p (by norm_num [Nat.factorial]))
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using r

theorem cosh_four {x : ℝ} (hx : |x| ≤ 1) : |Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 := by
  have p : 0 ≤ x ^ 6 := by positivity
  have s : |x| ^ 6 = x ^ 6 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  have a := Real.exp_bound hx (n := 6) (by norm_num)
  have b := Real.exp_bound (x := -x) (by rw [abs_neg]; exact hx) (n := 6) (by norm_num)
  have ea : ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast [Nat.factorial]; ring
  have eb : ∑ m ∈ Finset.range 6, (-x) ^ m / (m.factorial : ℝ) = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast [Nat.factorial]; ring
  rw [ea, s] at a; rw [eb, abs_neg, s] at b
  have a' := abs_le.1 (a.trans (mul_le_of_le_one_right p (by norm_num [Nat.factorial])))
  have b' := abs_le.1 (b.trans (mul_le_of_le_one_right p (by norm_num [Nat.factorial])))
  rw [Real.cosh_eq, abs_le]
  constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]

/-- The part of the fourth degree of the square of the wave number along a cross. -/
def quart (ω a b c : ℝ) : ℝ := (ω ^ 4 + a ^ 4 + b ^ 4 + c ^ 4) / 24 + (b ^ 2 * c ^ 2 - ω ^ 2 * a ^ 2) / 4

theorem six {A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : M ≤ 1) (a : A ≤ M) (b : B ≤ M) : A * B ^ 2 ≤ M ^ 3 ∧ A ^ 2 * B ≤ M ^ 3 ∧ A ^ 2 * B ^ 2 ≤ M ^ 3 := by
  have h0 : 0 ≤ M := hA.trans a
  have a2 : A ^ 2 ≤ M ^ 2 := by gcongr
  have b2 : B ^ 2 ≤ M ^ 2 := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · calc A * B ^ 2 ≤ M * M ^ 2 := by gcongr
      _ = M ^ 3 := by ring
  · calc A ^ 2 * B ≤ M ^ 2 * M := by gcongr
      _ = M ^ 3 := by ring
  · calc A ^ 2 * B ^ 2 ≤ M ^ 2 * M ^ 2 := by gcongr
      _ = M ^ 3 * M := by ring
      _ ≤ M ^ 3 * 1 := by gcongr
      _ = M ^ 3 := by ring

/-- What a cross measures, half the square of the wave number, to the fourth degree, with a bound for the rest. -/
theorem cross_four {ω a b c m : ℝ} (hω : |ω| ≤ m) (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) (hm : m ≤ 1) :
    |2 - Real.cosh ω * Real.cos a - Real.cos b * Real.cos c - ((a ^ 2 + b ^ 2 + c ^ 2 - ω ^ 2) / 2 - quart ω a b c)| ≤ 7 * m ^ 6 := by
  have m0 : 0 ≤ m := (abs_nonneg _).trans hω
  have sq : ∀ {x : ℝ}, |x| ≤ m → x ^ 2 ≤ m ^ 2 := fun {x} h => by rw [← sq_abs]; gcongr
  have M1 : m ^ 2 ≤ 1 := by nlinarith
  have p6 : ∀ {x : ℝ}, |x| ≤ m → x ^ 6 ≤ m ^ 6 := fun {x} h => by
    have := sq h
    calc x ^ 6 = (x ^ 2) ^ 3 := by ring
      _ ≤ (m ^ 2) ^ 3 := by gcongr
      _ = m ^ 6 := by ring
  have H := cosh_four (hω.trans hm); have A := cos_four (ha.trans hm); have B := cos_four (hb.trans hm); have C := cos_four (hc.trans hm)
  have H' := H.trans (p6 hω); have A' := A.trans (p6 ha); have B' := B.trans (p6 hb); have C' := C.trans (p6 hc)
  have ca := Real.abs_cos_le_one a; have cc := Real.abs_cos_le_one c
  obtain ⟨u1, u2, u3⟩ := six (sq_nonneg ω) (sq_nonneg a) M1 (sq hω) (sq ha)
  obtain ⟨v1, v2, v3⟩ := six (sq_nonneg b) (sq_nonneg c) M1 (sq hb) (sq hc)
  have e6 : (m ^ 2) ^ 3 = m ^ 6 := by ring
  rw [e6] at u1 u2 u3 v1 v2 v3
  have big : ∀ {x : ℝ}, |x| ≤ m → x ^ 2 ≤ 1 := fun h => (sq h).trans M1
  have hH : |1 + ω ^ 2 / 2 + ω ^ 4 / 24| ≤ 2 := by
    have := big hω; have : ω ^ 4 ≤ 1 := by nlinarith [sq_nonneg ω]
    rw [abs_of_nonneg (by positivity)]; linarith
  have hB : |1 - b ^ 2 / 2 + b ^ 4 / 24| ≤ 2 := by
    have := big hb; have : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg b]
    have : 0 ≤ b ^ 4 := by positivity
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg b]
  have m6 : 0 ≤ m ^ 6 := by positivity
  have t1 : |(Real.cosh ω - (1 + ω ^ 2 / 2 + ω ^ 4 / 24)) * Real.cos a| ≤ m ^ 6 := by rw [abs_mul]; calc _ ≤ m ^ 6 * 1 := by gcongr
      _ = _ := by ring
  have t2 : |(1 + ω ^ 2 / 2 + ω ^ 4 / 24) * (Real.cos a - (1 - a ^ 2 / 2 + a ^ 4 / 24))| ≤ 2 * m ^ 6 := by rw [abs_mul]; gcongr
  have t3 : |(Real.cos b - (1 - b ^ 2 / 2 + b ^ 4 / 24)) * Real.cos c| ≤ m ^ 6 := by rw [abs_mul]; calc _ ≤ m ^ 6 * 1 := by gcongr
      _ = _ := by ring
  have t4 : |(1 - b ^ 2 / 2 + b ^ 4 / 24) * (Real.cos c - (1 - c ^ 2 / 2 + c ^ 4 / 24))| ≤ 2 * m ^ 6 := by rw [abs_mul]; gcongr
  have x1 : 0 ≤ ω ^ 2 * (a ^ 2) ^ 2 := by positivity
  have x2 : 0 ≤ (ω ^ 2) ^ 2 * a ^ 2 := by positivity
  have x3 : 0 ≤ (ω ^ 2) ^ 2 * (a ^ 2) ^ 2 := by positivity
  have y1 : 0 ≤ b ^ 2 * (c ^ 2) ^ 2 := by positivity
  have y2 : 0 ≤ (b ^ 2) ^ 2 * c ^ 2 := by positivity
  have y3 : 0 ≤ (b ^ 2) ^ 2 * (c ^ 2) ^ 2 := by positivity
  have id : 2 - Real.cosh ω * Real.cos a - Real.cos b * Real.cos c - ((a ^ 2 + b ^ 2 + c ^ 2 - ω ^ 2) / 2 - quart ω a b c)
      = -((Real.cosh ω - (1 + ω ^ 2 / 2 + ω ^ 4 / 24)) * Real.cos a) - (1 + ω ^ 2 / 2 + ω ^ 4 / 24) * (Real.cos a - (1 - a ^ 2 / 2 + a ^ 4 / 24)) - (Real.cos b - (1 - b ^ 2 / 2 + b ^ 4 / 24)) * Real.cos c - (1 - b ^ 2 / 2 + b ^ 4 / 24) * (Real.cos c - (1 - c ^ 2 / 2 + c ^ 4 / 24))
        - (ω ^ 2 * (a ^ 2) ^ 2 / 48 - (ω ^ 2) ^ 2 * a ^ 2 / 48 + (ω ^ 2) ^ 2 * (a ^ 2) ^ 2 / 576) + (b ^ 2 * (c ^ 2) ^ 2 / 48 + (b ^ 2) ^ 2 * c ^ 2 / 48 - (b ^ 2) ^ 2 * (c ^ 2) ^ 2 / 576) := by
    rw [quart]; ring
  rw [id]
  rw [abs_le] at t1 t2 t3 t4 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

/-! ## 2. The direction -/

/-- What is left of the three crosses for a wave of light in the direction `n`: three numbers that add up to nothing. -/
def lean3 (n : Fin 3 → ℝ) : Fin 3 → ℝ := ![quart 1 (n 0) (n 1) (n 2), quart 1 (n 1) (n 0) (n 2), quart 1 (n 2) (n 0) (n 1)]

/-- **The splitting in the direction `n`.** -/
def split3 (n : Fin 3 → ℝ) : ℝ := √((1 + n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) ^ 2 - 48 * (n 0 * n 1 * n 2) ^ 2) / 24

variable {n : Fin 3 → ℝ}

theorem lean_sum (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : lean3 n 0 + lean3 n 1 + lean3 n 2 = 0 := by
  have h : n 2 ^ 2 = 1 - n 0 ^ 2 - n 1 ^ 2 := by linarith
  have e : ∀ i, n i ^ 4 = (n i ^ 2) ^ 2 := fun i => by ring
  simp only [lean3, quart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e, h]; ring

theorem split_sq (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : split3 n ^ 2 = (lean3 n 0 ^ 2 + lean3 n 1 ^ 2 + lean3 n 2 ^ 2) / 6 := by
  have h : n 2 ^ 2 = 1 - n 0 ^ 2 - n 1 ^ 2 := by linarith
  have e : ∀ i, n i ^ 4 = (n i ^ 2) ^ 2 := fun i => by ring
  have k : (1 + n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) ^ 2 - 48 * (n 0 * n 1 * n 2) ^ 2 = 96 * (lean3 n 0 ^ 2 + lean3 n 1 ^ 2 + lean3 n 2 ^ 2) := by
    simp only [lean3, quart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e, mul_pow, h]; ring
  rw [split3, k, div_pow, Real.sq_sqrt (by positivity)]; ring

theorem split_nonneg (n : Fin 3 → ℝ) : 0 ≤ split3 n := by rw [split3]; positivity

/-- For three numbers that add up to nothing the second symmetric function is `−½` the sum of the squares. -/
theorem two_roots (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (s : ℝ) :
    (s + lean3 n 0) * (s + lean3 n 1) + (s + lean3 n 1) * (s + lean3 n 2) + (s + lean3 n 2) * (s + lean3 n 0) = 3 * (s ^ 2 - split3 n ^ 2) := by
  have h := lean_sum hn
  rw [split_sq hn]; linear_combination (2 * s + (lean3 n 0 + lean3 n 1 + lean3 n 2) / 2) * h

theorem dir_le (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (i : Fin 3) : n i ^ 2 ≤ 1 ∧ |n i| ≤ 1 := by
  have : n i ^ 2 ≤ 1 := by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  exact ⟨this, by rw [← sq_le_one_iff_abs_le_one]; exact this⟩

theorem quart_le {ω a b c m : ℝ} (hω : ω ^ 2 ≤ m ^ 2) (ha : a ^ 2 ≤ m ^ 2) (hb : b ^ 2 ≤ m ^ 2) (hc : c ^ 2 ≤ m ^ 2) : |quart ω a b c| ≤ m ^ 4 := by
  have q : ∀ {x : ℝ}, x ^ 2 ≤ m ^ 2 → x ^ 4 ≤ m ^ 4 := fun {x} h => by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ ≤ (m ^ 2) ^ 2 := by gcongr
      _ = m ^ 4 := by ring
  have r : ∀ {x y : ℝ}, x ^ 2 ≤ m ^ 2 → y ^ 2 ≤ m ^ 2 → x ^ 2 * y ^ 2 ≤ m ^ 4 := fun {x y} h k => by
    calc x ^ 2 * y ^ 2 ≤ m ^ 2 * m ^ 2 := by gcongr
      _ = m ^ 4 := by ring
  have m4 : 0 ≤ m ^ 4 := by positivity
  have := q hω; have := q ha; have := q hb; have := q hc; have := r hb hc; have := r hω ha
  have : 0 ≤ ω ^ 4 := by positivity
  have : 0 ≤ a ^ 4 := by positivity
  have : 0 ≤ b ^ 4 := by positivity
  have : 0 ≤ c ^ 4 := by positivity
  have : 0 ≤ b ^ 2 * c ^ 2 := by positivity
  have : 0 ≤ ω ^ 2 * a ^ 2 := by positivity
  rw [quart, abs_le]; constructor <;> linarith

theorem lean_le (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (i : Fin 3) : |lean3 n i| ≤ 1 := by
  have q : ∀ i j k, |quart 1 (n i) (n j) (n k)| ≤ 1 := fun i j k => by
    have := quart_le (ω := 1) (m := 1) (a := n i) (b := n j) (c := n k) le_rfl (by simpa using (dir_le hn i).1) (by simpa using (dir_le hn j).1) (by simpa using (dir_le hn k).1)
    simpa using this
  fin_cases i
  · exact q 0 1 2
  · exact q 1 0 2
  · exact q 2 0 1

/-- The wave numbers of a wave in the direction `n`. -/
def ray (q : ℝ) (n : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => q * n i

set_option maxHeartbeats 800000 in
/-- One cross for a wave that runs at `1 + s q²`. -/
theorem quart_near {q s S x y z : ℝ} (hq : 0 < q) (hs : |s| ≤ S) (hS : S * q ^ 2 ≤ 1) (h2 : 2 * q ≤ 1) (u : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1) :
    |(2 - Real.cosh (q * (1 + s * q ^ 2)) * Real.cos (q * x) - Real.cos (q * y) * Real.cos (q * z)) / q ^ 4 + (s + quart 1 x y z)| ≤ (448 + S ^ 2 + 3 * S) * q ^ 2 := by
  have S0 : 0 ≤ S := (abs_nonneg _).trans hs
  set t := s * q ^ 2 with ht
  have tS : |t| ≤ S * q ^ 2 := by rw [ht, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q ^ 2)]; gcongr
  have t1 : |t| ≤ 1 := tS.trans hS
  have ab : ∀ {w : ℝ}, w ^ 2 ≤ 1 → |q * w| ≤ 2 * q := fun {w} h => by
    have : |w| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact h
    rw [abs_mul, abs_of_pos hq]; nlinarith
  have hω : |q * (1 + t)| ≤ 2 * q := by
    rw [abs_mul, abs_of_pos hq]; have : |1 + t| ≤ 2 := by rw [abs_le] at t1 ⊢; constructor <;> linarith [t1.1, t1.2]
    nlinarith
  have B := cross_four hω (ab hx) (ab hy) (ab hz) h2
  have q4 : (0 : ℝ) < q ^ 4 := by positivity
  set F := 2 - Real.cosh (q * (1 + t)) * Real.cos (q * x) - Real.cos (q * y) * Real.cos (q * z) with hF
  have e : F / q ^ 4 + (s + quart 1 x y z) = (F - (((q * x) ^ 2 + (q * y) ^ 2 + (q * z) ^ 2 - (q * (1 + t)) ^ 2) / 2 - quart (q * (1 + t)) (q * x) (q * y) (q * z))) / q ^ 4
      + (-(s * t / 2) - (4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4) / 24 + (2 * t + t ^ 2) * x ^ 2 / 4) := by
    have k : (q * x) ^ 2 + (q * y) ^ 2 + (q * z) ^ 2 = q ^ 2 := by linear_combination q ^ 2 * u
    rw [k]; simp only [quart]; field_simp; rw [ht]; ring
  have b1 : |(F - (((q * x) ^ 2 + (q * y) ^ 2 + (q * z) ^ 2 - (q * (1 + t)) ^ 2) / 2 - quart (q * (1 + t)) (q * x) (q * y) (q * z))) / q ^ 4| ≤ 448 * q ^ 2 := by
    rw [abs_div, abs_of_pos q4, div_le_iff₀ q4]; calc _ ≤ 7 * (2 * q) ^ 6 := B
      _ = 448 * q ^ 2 * q ^ 4 := by ring
  have b2 : |s * t / 2| ≤ S ^ 2 * q ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_two]; have : |s| * |t| ≤ S * (S * q ^ 2) := by gcongr
    linarith
  have a0 := abs_nonneg t
  have p2 : |t| ^ 2 ≤ |t| := pow_le_of_le_one a0 t1 (by norm_num)
  have p3 : |t| ^ 3 ≤ |t| := pow_le_of_le_one a0 t1 (by norm_num)
  have p4 : |t| ^ 4 ≤ |t| := pow_le_of_le_one a0 t1 (by norm_num)
  have b3 : |(4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4) / 24| ≤ |t| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), div_le_iff₀ (by norm_num)]
    have h1 : |4 * t + 6 * t ^ 2 + 4 * t ^ 3 + t ^ 4| ≤ 4 * |t| + 6 * |t| ^ 2 + 4 * |t| ^ 3 + |t| ^ 4 := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> simp [abs_mul, abs_pow]
    linarith
  have b4 : |(2 * t + t ^ 2) * x ^ 2 / 4| ≤ |t| := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
    have h1 : |2 * t + t ^ 2| ≤ 2 * |t| + |t| ^ 2 := by refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> simp [abs_mul, abs_pow]
    have h2 : |2 * t + t ^ 2| * x ^ 2 ≤ |2 * t + t ^ 2| * 1 := by gcongr
    linarith
  rw [e]
  rw [abs_le] at b1 b2 b3 b4 ⊢
  have : 0 ≤ S * q ^ 2 := by positivity
  have : 0 ≤ S ^ 2 * q ^ 2 := by positivity
  have g : (448 + S ^ 2 + 3 * S) * q ^ 2 = 448 * q ^ 2 + S ^ 2 * q ^ 2 + 3 * (S * q ^ 2) := by ring
  rw [g]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- **The condition near the light cone**: over `q⁸` it is `3 (s² − c²)`, up to a multiple of `q²`. -/
theorem disp_near (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {S : ℝ} (S0 : 0 ≤ S) : ∃ C, 0 < C ∧ ∀ q s : ℝ, 0 < q → |s| ≤ S → S * q ^ 2 ≤ 1 → 2 * q ≤ 1 →
    (∀ i, |cro (q * (1 + s * q ^ 2)) (ray q n) i / q ^ 4 + (s + lean3 n i)| ≤ C * q ^ 2) ∧ |disp (q * (1 + s * q ^ 2)) (ray q n) / q ^ 8 - 3 * (s ^ 2 - split3 n ^ 2)| ≤ C * q ^ 2 := by
  set D := 448 + S ^ 2 + 3 * S with hD
  have D0 : 0 < D := by positivity
  refine ⟨D + 6 * (S + 1) * D + 3 * D ^ 2, by positivity, fun q s hq hs hS h2 => ?_⟩
  have x := fun i => (dir_le hn i).1
  have c : ∀ i, |cro (q * (1 + s * q ^ 2)) (ray q n) i / q ^ 4 + (s + lean3 n i)| ≤ D * q ^ 2 := fun i => by
    fin_cases i
    · exact quart_near hq hs hS h2 hn (x 0) (x 1) (x 2)
    · exact quart_near hq hs hS h2 (by linarith) (x 1) (x 0) (x 2)
    · exact quart_near hq hs hS h2 (by linarith) (x 2) (x 0) (x 1)
  have q2 : 0 < q ^ 2 := by positivity
  have q1 : q ^ 2 ≤ 1 := by nlinarith
  have rest : 0 ≤ (6 * (S + 1) * D + 3 * D ^ 2) * q ^ 2 := by positivity
  refine ⟨fun i => (c i).trans (by nlinarith), ?_⟩
  set a := fun i => cro (q * (1 + s * q ^ 2)) (ray q n) i / q ^ 4 with ha
  have l : ∀ i, |s + lean3 n i| ≤ S + 1 := fun i => (abs_add_le _ _).trans (add_le_add hs (lean_le hn i))
  have ms : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
  have pr : ∀ i j, |a i * a j - (s + lean3 n i) * (s + lean3 n j)| ≤ 2 * (S + 1) * (D * q ^ 2) + (D * q ^ 2) ^ 2 := fun i j => by
    have e : a i * a j - (s + lean3 n i) * (s + lean3 n j) = (a i + (s + lean3 n i)) * (a j + (s + lean3 n j)) - (a i + (s + lean3 n i)) * (s + lean3 n j) - (s + lean3 n i) * (a j + (s + lean3 n j)) := by ring
    have h0 : 0 ≤ D * q ^ 2 := by positivity
    rw [e]
    refine (ms _ _).trans ((add_le_add ((ms _ _).trans (add_le_add ?_ ?_)) ?_).trans (le_of_eq ?_ : (D * q ^ 2) * (D * q ^ 2) + (D * q ^ 2) * (S + 1) + (S + 1) * (D * q ^ 2) ≤ _))
    · rw [abs_mul]; exact mul_le_mul (c i) (c j) (abs_nonneg _) h0
    · rw [abs_mul]; exact mul_le_mul (c i) (l j) (abs_nonneg _) h0
    · rw [abs_mul]; exact mul_le_mul (l i) (c j) (abs_nonneg _) (by positivity)
    · ring
  have e : disp (q * (1 + s * q ^ 2)) (ray q n) / q ^ 8 = a 0 * a 1 + a 1 * a 2 + a 2 * a 0 := by
    simp only [ha, disp]; first | (field_simp; ring) | field_simp
  rw [e, ← two_roots hn]
  have p1 := abs_le.1 (pr 0 1); have p2 := abs_le.1 (pr 1 2); have p3 := abs_le.1 (pr 2 0)
  have d2 : (D * q ^ 2) ^ 2 ≤ D ^ 2 * q ^ 2 := by calc (D * q ^ 2) ^ 2 = D ^ 2 * (q ^ 2 * q ^ 2) := by ring
      _ ≤ D ^ 2 * (q ^ 2 * 1) := by gcongr
      _ = _ := by ring
  have D2 : 0 ≤ D * q ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2]

/-! ## 3. The two shapes part -/

theorem split_le (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : split3 n ≤ 1 / 12 := by
  have s : n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4 ≤ 1 := by
    have h : (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) ^ 2 = 1 := by rw [hn]; norm_num
    nlinarith [mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 1)), mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 2)), mul_nonneg (sq_nonneg (n 1)) (sq_nonneg (n 2))]
  have p : 0 ≤ n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4 := by positivity
  have r : √((1 + n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) ^ 2 - 48 * (n 0 * n 1 * n 2) ^ 2) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩; nlinarith [sq_nonneg (n 0 * n 1 * n 2)]
  rw [split3]; linarith

theorem disp_cont (q : ℝ) (n : Fin 3 → ℝ) : Continuous fun s : ℝ => disp (q * (1 + s * q ^ 2)) (ray q n) := by
  simp only [disp, cro, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop

/-- **The two shapes of a gravitational wave part.** Take any direction `n` in space where `c = split3 n` is not 0. Whatever `ε` is, for every small enough wave number `q` there are free waves of the lattice with a frequency within `ε q³` of `q (1 + c q²)`, and with one within `ε q³` of `q (1 − c q²)`. -/
theorem waves_part (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hc : 0 < split3 n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ ω, |ω - q * (1 + σ * split3 n * q ^ 2)| ≤ ε * q ^ 3 ∧ FreeWave ω (ray q n) := by
  set c := split3 n with hcd
  have c1 : c ≤ 1 / 12 := split_le hn
  set e := min ε (c / 2) with he
  have e0 : 0 < e := lt_min hε (by linarith)
  have e1 : e ≤ ε := min_le_left _ _
  have e2 : e ≤ c / 2 := min_le_right _ _
  obtain ⟨C, C0, B⟩ := disp_near hn (S := 1) zero_le_one
  have small : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < q ∧ q ≤ 1 / 2 ∧ C * q ^ 2 < e * c := by
    have a : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < 1 / 2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    have b : ∀ᶠ q in 𝓝[>] (0 : ℝ), C * q ^ 2 < e * c := by
      have : Tendsto (fun q : ℝ => C * q ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous fun q : ℝ => C * q ^ 2 := by fun_prop
        have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); simpa using this
      exact this.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, a, b] with q h1 h2 h3
    exact ⟨h1, h2.le, h3⟩
  filter_upwards [small] with q ⟨hq, q2, hC⟩ σ hσ
  have σ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have σa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have q8 : (0 : ℝ) < q ^ 8 := by positivity
  have n1 : 1 * q ^ 2 ≤ 1 := by nlinarith
  have r : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → |σ * r| ≤ 1 := fun h0 h1 => by rw [abs_mul, σa, one_mul, abs_of_nonneg h0]; exact h1
  let f : ℝ → ℝ := fun r => disp (q * (1 + σ * r * q ^ 2)) (ray q n) / q ^ 8
  have fc : ContinuousOn f (Set.Icc (c - e) (c + e)) := by
    have := (disp_cont q n).comp (continuous_const.mul continuous_id : Continuous fun r : ℝ => σ * r)
    exact (this.div_const _).continuousOn
  have lo : f (c - e) ≤ 0 := by
    have := (B q (σ * (c - e)) hq (r (by linarith) (by linarith)) n1 (by linarith)).2
    rw [abs_le] at this; have t := this.2
    have : (σ * (c - e)) ^ 2 = (c - e) ^ 2 := by rw [mul_pow, σ2, one_mul]
    rw [this] at t; simp only [f]; nlinarith [mul_le_mul_of_nonneg_left e2 e0.le, mul_pos e0 hc]
  have hi : 0 ≤ f (c + e) := by
    have := (B q (σ * (c + e)) hq (r (by linarith) (by linarith)) n1 (by linarith)).2
    rw [abs_le] at this; have t := this.1
    have : (σ * (c + e)) ^ 2 = (c + e) ^ 2 := by rw [mul_pow, σ2, one_mul]
    rw [this] at t; simp only [f]; nlinarith [mul_pos e0 hc, sq_nonneg e]
  obtain ⟨s, ⟨s1, s2⟩, hs⟩ := intermediate_value_Icc (by linarith : c - e ≤ c + e) fc ⟨lo, hi⟩
  have d0 : disp (q * (1 + σ * s * q ^ 2)) (ray q n) = 0 := by simpa [f, q8.ne'] using hs
  refine ⟨q * (1 + σ * s * q ^ 2), ?_, (free_iff ?_).2 d0⟩
  · rw [show q * (1 + σ * s * q ^ 2) - q * (1 + σ * c * q ^ 2) = σ * (s - c) * q ^ 3 by ring, abs_mul, abs_mul, σa, one_mul, abs_of_pos (by positivity : (0 : ℝ) < q ^ 3)]
    have : |s - c| ≤ e := by rw [abs_le]; constructor <;> linarith
    gcongr; exact this.trans e1
  · by_contra no
    push Not at no
    have b := (B q (σ * s) hq (r (by linarith) (by linarith)) n1 (by linarith)).1
    simp only [no, zero_div, zero_add] at b
    have b0 := b 0; have b1 := b 1; have b2 := b 2
    have h := lean_sum hn
    have t : |σ * s| = s := by rw [abs_mul, σa, one_mul, abs_of_nonneg (by linarith)]
    have : |3 * (σ * s)| ≤ 3 * (C * q ^ 2) := by
      rw [show 3 * (σ * s) = (σ * s + lean3 n 0) + (σ * s + lean3 n 1) + (σ * s + lean3 n 2) by linear_combination -h]
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (σ * s + lean3 n 0) (σ * s + lean3 n 1)
      linarith
    rw [abs_mul, t, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
    have g : e * c ≤ c / 2 * (1 / 12) := mul_le_mul e2 c1 hc.le (by linarith)
    linarith

theorem cross_near (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {q w m : ℝ} (hq : 0 ≤ q) (h1 : q ≤ m) (h2 : |w| ≤ m) (hm : m ≤ 1) (i : Fin 3) : |cro w (ray q n) i - (q ^ 2 - w ^ 2) / 2| ≤ m ^ 4 + 7 * m ^ 6 := by
  have a : ∀ i, |q * n i| ≤ m := fun i => by
    rw [abs_mul, abs_of_nonneg hq]; calc q * |n i| ≤ q * 1 := by gcongr; exact (dir_le hn i).2
      _ ≤ m := by linarith
  have m0 : 0 ≤ m := hq.trans h1
  have b : ∀ i, (q * n i) ^ 2 ≤ m ^ 2 := fun i => by rw [← sq_abs]; gcongr; exact a i
  have w2 : w ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; gcongr
  have go : ∀ {x y z : ℝ}, x ^ 2 + y ^ 2 + z ^ 2 = 1 → |q * x| ≤ m → |q * y| ≤ m → |q * z| ≤ m → (q * x) ^ 2 ≤ m ^ 2 → (q * y) ^ 2 ≤ m ^ 2 → (q * z) ^ 2 ≤ m ^ 2 →
      |2 - Real.cosh w * Real.cos (q * x) - Real.cos (q * y) * Real.cos (q * z) - (q ^ 2 - w ^ 2) / 2| ≤ m ^ 4 + 7 * m ^ 6 := fun {x y z} u ax ay az bx by' bz => by
    have A := cross_four h2 ax ay az hm
    have B := quart_le w2 bx by' bz
    have k : (q * x) ^ 2 + (q * y) ^ 2 + (q * z) ^ 2 = q ^ 2 := by linear_combination q ^ 2 * u
    rw [k] at A; rw [abs_le] at A B ⊢; constructor <;> linarith [A.1, A.2, B.1, B.2]
  fin_cases i
  · exact go hn (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  · exact go (by linarith) (a 1) (a 0) (a 2) (b 1) (b 0) (b 2)
  · exact go (by linarith) (a 2) (a 0) (a 1) (b 2) (b 0) (b 1)

/-- A free wave with small numbers is near light: `ω − q` is at most a multiple of `q³`. -/
theorem near_light (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {q w : ℝ} (hq : 0 < q) (q1 : q ≤ 1 / 5) (hw : 0 < w) (w1 : w ≤ 1 / 5) (d : disp w (ray q n) = 0) : |w - q| ≤ 768 * q ^ 3 := by
  have A : w ≤ 2 * q := by
    by_contra no
    push Not at no
    have c : ∀ i, cro w (ray q n) i < 0 := fun i => by
      have cn := (abs_le.1 (cross_near hn hq.le (by linarith : q ≤ w) (abs_of_pos hw).le (by linarith) i)).2
      have w2 : w ^ 2 ≤ 1 / 25 := by nlinarith
      have p2 : 0 < w ^ 2 := by positivity
      have w4 : w ^ 4 ≤ 1 / 25 * w ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left w2 p2.le]
      have w6 : w ^ 6 ≤ 1 / 625 * w ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left w4 p2.le]
      have : q ^ 2 ≤ w ^ 2 / 4 := by nlinarith
      linarith
    rw [disp] at d; nlinarith [mul_pos_of_neg_of_neg (c 0) (c 1), mul_pos_of_neg_of_neg (c 1) (c 2), mul_pos_of_neg_of_neg (c 2) (c 0)]
  set X := (q ^ 2 - w ^ 2) / 2 with hX
  set D := 128 * q ^ 4 with hD
  have D0 : 0 < D := by positivity
  have r : ∀ i, |cro w (ray q n) i - X| ≤ D := fun i => by
    refine (cross_near hn hq.le (by linarith : q ≤ 2 * q) (by rw [abs_of_pos hw]; exact A) (by linarith) i).trans ?_
    have : q ^ 2 ≤ 1 / 4 := by nlinarith
    have q4 : 0 < q ^ 4 := by positivity
    have : q ^ 6 ≤ 1 / 4 * q ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left this q4.le]
    rw [hD]; nlinarith
  have x : |X| ≤ 3 * D := by
    by_contra no
    push Not at no
    have r0 := r 0; have r1 := r 1; have r2 := r 2
    set u := cro w (ray q n) 0 - X; set v := cro w (ray q n) 1 - X; set z := cro w (ray q n) 2 - X
    have e : 3 * X ^ 2 = -(2 * X * (u + v + z)) - (u * v + v * z + z * u) := by rw [disp] at d; simp only [u, v, z]; linear_combination d
    have a1 : |2 * X * (u + v + z)| ≤ 2 * |X| * (3 * D) := by
      rw [abs_mul, abs_mul, abs_two]; gcongr; refine (abs_add_le _ _).trans ?_; linarith [abs_add_le u v]
    have a2 : |u * v + v * z + z * u| ≤ 3 * D ^ 2 := by
      have g : ∀ {x y : ℝ}, |x| ≤ D → |y| ≤ D → |x * y| ≤ D ^ 2 := fun h k => by rw [abs_mul, sq]; gcongr
      refine (abs_add_le _ _).trans ?_; linarith [abs_add_le (u * v) (v * z), g r0 r1, g r1 r2, g r2 r0]
    have s : X ^ 2 = |X| ^ 2 := (sq_abs X).symm
    rw [abs_le] at a1 a2
    nlinarith [a1.1, a2.1, mul_pos (sub_pos.2 no) (by linarith [abs_nonneg X] : 0 < |X| + D)]
  have y : |w - q| * q ≤ 768 * q ^ 3 * q := by
    have h : |w - q| * (w + q) = |2 * X| := by
      have g : (w - q) * (w + q) = -(2 * X) := by rw [hX]; ring
      rw [← abs_neg (2 * X), ← g, abs_mul, abs_of_pos (by linarith : 0 < w + q)]
    have k : |2 * X| ≤ 768 * q ^ 3 * q := by rw [abs_mul, abs_two]; linarith
    nlinarith [abs_nonneg (w - q)]
  exact le_of_mul_le_mul_right y hq

/-- **And there is no other speed**, with a bound. In every direction there is a number `C` such that every free wave that strains a cell, with a small wave number `q` and a small frequency `w > 0`, has `((w − q) / q³)²` within `C q²` of `c²`. -/
theorem speeds_near (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : ∃ C, 0 < C ∧ ∀ q w : ℝ, 0 < q → q < 1 / 28 → 0 < w → w ≤ 1 / 5 → FreeWave w (ray q n) → |(|w - q| / q ^ 3) ^ 2 - split3 n ^ 2| ≤ C * q ^ 2 := by
  obtain ⟨C, C0, B⟩ := disp_near hn (S := 768) (by norm_num)
  refine ⟨C, C0, fun q w hq q1 w0 w1 f => ?_⟩
  have d := disp_of_free f
  have l := near_light hn hq (by linarith) w0 w1 d
  have q3 : 0 < q ^ 3 := by positivity
  set s := (w - q) / q ^ 3 with hs
  have as : |s| = |w - q| / q ^ 3 := by rw [hs, abs_div, abs_of_pos q3]
  have e : w = q * (1 + s * q ^ 2) := by
    have g : s * q ^ 3 = w - q := div_mul_cancel₀ _ q3.ne'
    linear_combination -g
  have b := (B q s hq (by rw [as, div_le_iff₀ q3]; exact l) (by nlinarith) (by linarith)).2
  rw [← e, d, zero_div, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at b
  rw [← as, sq_abs]; linarith [abs_nonneg (s ^ 2 - split3 n ^ 2)]

/-- The same as a limit. Take for every small wave number `q` any free wave in the direction `n` that strains a cell, with a positive frequency that goes to 0 with `q`. Then `|ω − q| / q³` goes to `split3 n`. -/
theorem waves_only (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {ω : ℝ → ℝ} (h : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < ω q ∧ FreeWave (ω q) (ray q n)) (z : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun q => |ω q - q| / q ^ 3) (𝓝[>] 0) (𝓝 (split3 n)) := by
  obtain ⟨C, -, B⟩ := speeds_near hn
  have small : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < 1 / 28 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have ws : ∀ᶠ q in 𝓝[>] (0 : ℝ), ω q < 1 / 5 := z.eventually (Iio_mem_nhds (by norm_num))
  have key : ∀ᶠ q in 𝓝[>] (0 : ℝ), ‖(|ω q - q| / q ^ 3) ^ 2 - split3 n ^ 2‖ ≤ C * q ^ 2 := by
    filter_upwards [h, small, ws, self_mem_nhdsWithin] with q ⟨w0, f⟩ q1 w1 hq
    exact B q (ω q) hq q1 w0 w1.le f
  have g : Tendsto (fun q : ℝ => C * q ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun q : ℝ => C * q ^ 2 := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); simpa using this
  have t : Tendsto (fun q => (|ω q - q| / q ^ 3) ^ 2) (𝓝[>] 0) (𝓝 (split3 n ^ 2)) := by
    have := (squeeze_zero_norm' key g).add_const (split3 n ^ 2); simpa using this
  have r := (Real.continuous_sqrt.tendsto _).comp t
  rw [Real.sqrt_sq (split_nonneg n)] at r
  refine r.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq : 0 < q := hq
  exact Real.sqrt_sq (by positivity)

/-! ## 4. What the splitting is -/

/-- The direction of a spinor. -/
def ofSpinor (a b : ℂ) : Fin 3 → ℝ := ![2 * (starRingEnd ℂ a * b).re, 2 * (starRingEnd ℂ a * b).im, Complex.normSq a - Complex.normSq b]

/-- **The splitting is the form of the eighth degree that Hurwitz's units keep**: in the direction of the spinor `(a, b)` it is `|a⁸ + 14 a⁴b⁴ + b⁸| / 12`. -/
theorem split_spinor {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) : ofSpinor a b 0 ^ 2 + ofSpinor a b 1 ^ 2 + ofSpinor a b 2 ^ 2 = 1 ∧ split3 (ofSpinor a b) = ‖eighth a b‖ / 12 := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  set A := starRingEnd ℂ a with hA
  set B := starRingEnd ℂ b with hB
  have pa : ((Complex.normSq a : ℝ) : ℂ) = a * A := (Complex.mul_conj a).symm
  have pb : ((Complex.normSq b : ℝ) : ℂ) = b * B := (Complex.mul_conj b).symm
  have ct : starRingEnd ℂ (A * b) = a * B := by rw [map_mul, hA, Complex.conj_conj]
  have n0 : ((ofSpinor a b 0 : ℝ) : ℂ) = A * b + a * B := by rw [← ct, Complex.add_conj]; rfl
  have n1 : ((ofSpinor a b 1 : ℝ) : ℂ) * Complex.I = A * b - a * B := by rw [← ct, Complex.sub_conj]; rfl
  have n2 : ((ofSpinor a b 2 : ℝ) : ℂ) = a * A - b * B := by rw [← pa, ← pb, ← Complex.ofReal_sub]; rfl
  have hc : a * A + b * B = 1 := by rw [← pa, ← pb, ← Complex.ofReal_add, h, Complex.ofReal_one]
  have s1 : ((ofSpinor a b 1 : ℝ) : ℂ) ^ 2 = -(A * b - a * B) ^ 2 := by rw [← n1, mul_pow, I2]; ring
  have u : ofSpinor a b 0 ^ 2 + ofSpinor a b 1 ^ 2 + ofSpinor a b 2 ^ 2 = 1 := by
    have : ((ofSpinor a b 0 ^ 2 + ofSpinor a b 1 ^ 2 + ofSpinor a b 2 ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast; rw [n0, s1, n2]; linear_combination (a * A + b * B + 1) * hc
    exact_mod_cast this
  refine ⟨u, ?_⟩
  have ce : starRingEnd ℂ (eighth a b) = A ^ 8 + 14 * A ^ 4 * B ^ 4 + B ^ 8 := by
    simp only [eighth, map_add, map_mul, map_pow, map_ofNat, hA, hB]
  have k : (1 + ofSpinor a b 0 ^ 4 + ofSpinor a b 1 ^ 4 + ofSpinor a b 2 ^ 4) ^ 2 - 48 * (ofSpinor a b 0 * ofSpinor a b 1 * ofSpinor a b 2) ^ 2 = (2 * ‖eighth a b‖) ^ 2 := by
    rw [show (2 * ‖eighth a b‖) ^ 2 = 2 ^ 2 * Complex.normSq (eighth a b) by rw [mul_pow, Complex.normSq_eq_norm_sq]]
    have : (((1 + ofSpinor a b 0 ^ 4 + ofSpinor a b 1 ^ 4 + ofSpinor a b 2 ^ 4) ^ 2 - 48 * (ofSpinor a b 0 * ofSpinor a b 1 * ofSpinor a b 2) ^ 2 : ℝ) : ℂ) = ((2 ^ 2 * Complex.normSq (eighth a b) : ℝ) : ℂ) := by
      have s4 : ((ofSpinor a b 1 : ℝ) : ℂ) ^ 4 = (A * b - a * B) ^ 4 := by rw [show ((ofSpinor a b 1 : ℝ) : ℂ) ^ 4 = (((ofSpinor a b 1 : ℝ) : ℂ) ^ 2) ^ 2 by ring, s1]; ring
      have poly : ((a * A + b * B) ^ 4 + (A * b + a * B) ^ 4 + (A * b - a * B) ^ 4 + (a * A - b * B) ^ 4) ^ 2 - 48 * ((a * A + b * B) ^ 2 * ((A * b + a * B) ^ 2 * -(A * b - a * B) ^ 2 * (a * A - b * B) ^ 2)) = 4 * ((a ^ 8 + 14 * a ^ 4 * b ^ 4 + b ^ 8) * (A ^ 8 + 14 * A ^ 4 * B ^ 4 + B ^ 8)) := by ring
      rw [hc] at poly
      push_cast; rw [mul_pow, mul_pow, s4, s1, n0, n2, ← Complex.mul_conj, ce, eighth]; linear_combination poly
    exact_mod_cast this
  rw [split3, k, Real.sqrt_sq (by positivity)]; ring

/-- Along an axis of space, a diagonal of a face, and a diagonal of the cube. The first is the most there is (`split_le`), and in the last the two shapes stay together. -/
theorem split_values {r t : ℝ} (hr : r ^ 2 = 1 / 2) (ht : t ^ 2 = 1 / 3) : split3 ![1, 0, 0] = 1 / 12 ∧ split3 ![r, r, 0] = 1 / 16 ∧ split3 ![t, t, t] = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ((1 : ℝ) + 1 ^ 4 + 0 ^ 4 + 0 ^ 4) ^ 2 - 48 * (1 * 0 * 0) ^ 2 = 2 ^ 2 := by norm_num
    show √(((1 : ℝ) + 1 ^ 4 + 0 ^ 4 + 0 ^ 4) ^ 2 - 48 * (1 * 0 * 0) ^ 2) / 24 = 1 / 12
    rw [h, Real.sqrt_sq (by norm_num)]; norm_num
  · have h : ((1 : ℝ) + r ^ 4 + r ^ 4 + 0 ^ 4) ^ 2 - 48 * (r * r * 0) ^ 2 = (3 / 2) ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]; norm_num
    show √(((1 : ℝ) + r ^ 4 + r ^ 4 + 0 ^ 4) ^ 2 - 48 * (r * r * 0) ^ 2) / 24 = 1 / 16
    rw [h, Real.sqrt_sq (by norm_num)]; norm_num
  · have h : ((1 : ℝ) + t ^ 4 + t ^ 4 + t ^ 4) ^ 2 - 48 * (t * t * t) ^ 2 = 0 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, show (t * t * t) ^ 2 = (t ^ 2) ^ 3 by ring, ht]; norm_num
    show √(((1 : ℝ) + t ^ 4 + t ^ 4 + t ^ 4) ^ 2 - 48 * (t * t * t) ^ 2) / 24 = 0
    rw [h, Real.sqrt_zero, zero_div]

/-- **Along an axis the condition falls into two**: `cosh ω = 2 − cos q`, or `cosh ω (1 + 2 cos q) = 4 − cos q`. -/
theorem axis_two (ω q : ℝ) : disp ω ![q, 0, 0] = 0 ↔ Real.cosh ω = 2 - Real.cos q ∨ Real.cosh ω * (1 + 2 * Real.cos q) = 4 - Real.cos q := by
  have e : disp ω ![q, 0, 0] = (Real.cosh ω - (2 - Real.cos q)) * (Real.cosh ω * (1 + 2 * Real.cos q) - (4 - Real.cos q)) := by
    simp only [disp, cro, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_zero]; ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Along a diagonal of the cube the condition is three times a square**: the three crosses see the same. -/
theorem cube_one (ω q : ℝ) : disp ω ![q, q, q] = 0 ↔ Real.cosh ω * Real.cos q + Real.cos q ^ 2 = 2 := by
  have e : disp ω ![q, q, q] = 3 * (2 - Real.cosh ω * Real.cos q - Real.cos q ^ 2) ^ 2 := by
    simp only [disp, cro, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [e, mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff]; constructor <;> intro h <;> linarith

end RH.WaysJoins
