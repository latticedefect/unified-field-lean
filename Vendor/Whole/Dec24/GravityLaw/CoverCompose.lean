import Vendor.Whole.Dec24.GravityLaw.CoverGowdy

/-!
# A cover of a cover of a space-time is a cover

`degP P a d`, `degQ Q a d b` (`CoverGowdy.lean`) is the cover `(a, b, d)` of a Gowdy pair `(P, Q)`: shape `(a z + b)/d`.

* `zoom_zoom`: stretching by `c'` and then by `c` is stretching by `c + c'`.
* `coverP_coverP`, `coverQ_coverQ`: the covers of `HoleCover.lean` compose.
* **`degP_degP`, `degQ_degQ`**: the cover `(a', b', d')` of the cover `(a, b, d)` of `(P, Q)` is the cover
  `(a a', a' b + d b', d d')` of `(P, Q)`, the product of the two matrices `(a b; 0 d)`.
* **`deg_deg_listed`**: for integers `b < d`, `b' < d'` it is the listed cover `(a a', B mod d d', d d')`, `B = a' b + d b'`,
  with the integer `⌊B/(d d')⌋` added to `Q` (`degQ_add_mul`: adding `k d` to `b` adds the integer `k` to `Q`).
* `deg_deg_isGowdySolution`: it is a Gowdy solution.
* `gowdyPt_deg_deg`: its shape.
* **`cover_cover_sum`**: Hecke's multiplication law on the space-times. For `F` of period one, the sum of `F` over the shapes of
  the covers of degree `m` of the covers of degree `n` of `(P, Q)` is the sum over the common divisors `d` of `n` and `m` of
  `d` times the sum of `F` over the shapes of the covers of degree `n m/d²` of `(P, Q)`, at the point moved by `2 log d` in area
  time (`coverAll_mul`). The torus scaled by `d` has the same shape and `d²` times the area.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Finset RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.Root RH.BilliardBound UpperHalfPlane

/-! ## 1. The covers compose -/

theorem zoom_zoom (c c' : ℝ) (r : Coord 2) : zoom c (zoom c' r) = zoom (c + c') r := by
  funext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · rw [zoom_zero, zoom_zero, zoom_zero]
    ring
  · rw [zoom_one, zoom_one, zoom_one, neg_add, Real.exp_add]
    ring

theorem coverP_coverP (P : Coord 2 → ℝ) (a c a' c' : ℝ) :
    coverP (coverP P a c) a' c' = coverP P (a + a') (c + c') := by
  funext x
  show P (zoom c (zoom c' x)) - a - a' = P (zoom (c + c') x) - (a + a')
  rw [zoom_zoom]
  ring

theorem coverQ_coverQ (Q : Coord 2 → ℝ) (a b c a' b' c' : ℝ) :
    coverQ (coverQ Q a b c) a' b' c' = coverQ Q (a + a') (Real.exp a' * b + b') (c + c') := by
  funext x
  show Real.exp a' * (Real.exp a * Q (zoom c (zoom c' x)) + b) + b' =
    Real.exp (a + a') * Q (zoom (c + c') x) + (Real.exp a' * b + b')
  rw [zoom_zoom, Real.exp_add]
  ring

theorem deg_logs {a d a' d' : ℕ} (ha : 0 < a) (hd : 0 < d) (ha' : 0 < a') (hd' : 0 < d') :
    Real.log ((a : ℝ) / d) + Real.log ((a' : ℝ) / d') = Real.log (((a * a' : ℕ) : ℝ) / ((d * d' : ℕ) : ℝ)) ∧
      Real.log ((a : ℝ) * d) + Real.log ((a' : ℝ) * d') = Real.log (((a * a' : ℕ) : ℝ) * ((d * d' : ℕ) : ℝ)) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have ha0' : (0 : ℝ) < a' := Nat.cast_pos.2 ha'
  have hd0' : (0 : ℝ) < d' := Nat.cast_pos.2 hd'
  constructor
  · rw [← Real.log_mul (div_pos ha0 hd0).ne' (div_pos ha0' hd0').ne']
    congr 1
    push_cast
    field_simp
  · rw [← Real.log_mul (mul_pos ha0 hd0).ne' (mul_pos ha0' hd0').ne']
    congr 1
    push_cast
    ring

/-- The `P` of the cover `(a', b', d')` of the cover `(a, b, d)` is the `P` of the cover `(a a', ·, d d')`. -/
theorem degP_degP (P : Coord 2 → ℝ) {a d a' d' : ℕ} (ha : 0 < a) (hd : 0 < d) (ha' : 0 < a') (hd' : 0 < d') :
    degP (degP P a d) a' d' = degP P (a * a') (d * d') := by
  obtain ⟨e1, e2⟩ := deg_logs ha hd ha' hd'
  unfold degP
  rw [coverP_coverP, e1, e2]

/-- **The cover `(a', b', d')` of the cover `(a, b, d)` is the cover `(a a', a' b + d b', d d')`.** -/
theorem degQ_degQ (Q : Coord 2 → ℝ) {a d a' d' : ℕ} (ha : 0 < a) (hd : 0 < d) (ha' : 0 < a') (hd' : 0 < d') (b b' : ℝ) :
    degQ (degQ Q a d b) a' d' b' = degQ Q (a * a') (d * d') ((a' : ℝ) * b + (d : ℝ) * b') := by
  obtain ⟨e1, e2⟩ := deg_logs ha hd ha' hd'
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have ha0' : (0 : ℝ) < a' := Nat.cast_pos.2 ha'
  have hd0' : (0 : ℝ) < d' := Nat.cast_pos.2 hd'
  have e3 : (a' : ℝ) / d' * (b / d) + b' / d' = ((a' : ℝ) * b + (d : ℝ) * b') / ((d * d' : ℕ) : ℝ) := by
    push_cast
    field_simp
  unfold degQ
  rw [coverQ_coverQ, Real.exp_log (div_pos ha0' hd0'), e1, e2, e3]

/-- Adding `k d` to `b` adds `k` to `Q`. -/
theorem degQ_add_mul (Q : Coord 2 → ℝ) (a : ℕ) {d : ℕ} (hd : 0 < d) (b k : ℝ) :
    degQ Q a d (b + k * d) = fun x => degQ Q a d b x + k := by
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  funext x
  show Real.exp _ * Q _ + (b + k * (d : ℝ)) / d = Real.exp _ * Q _ + b / d + k
  rw [add_div, mul_div_cancel_right₀ k hd0]
  ring

/-- **A cover of a cover is a listed cover**, up to an integer added to `Q`: for integers `b`, `b'` the cover `(a', b', d')` of
the cover `(a, b, d)` is the cover `(a a', B mod d d', d d')` with `⌊B/(d d')⌋` added to `Q`, `B = a' b + d b'`. -/
theorem deg_deg_listed (P Q : Coord 2 → ℝ) {a d a' d' : ℕ} (ha : 0 < a) (hd : 0 < d) (ha' : 0 < a') (hd' : 0 < d')
    (b b' : ℕ) :
    degP (degP P a d) a' d' = degP P (a * a') (d * d') ∧ (a' * b + d * b') % (d * d') < d * d' ∧
      degQ (degQ Q a d (b : ℝ)) a' d' (b' : ℝ) = fun x =>
        degQ Q (a * a') (d * d') (((a' * b + d * b') % (d * d') : ℕ) : ℝ) x + (((a' * b + d * b') / (d * d') : ℕ) : ℝ) := by
  refine ⟨degP_degP P ha hd ha' hd', Nat.mod_lt _ (Nat.mul_pos hd hd'), ?_⟩
  have hB : (a' : ℝ) * (b : ℝ) + (d : ℝ) * (b' : ℝ) =
      (((a' * b + d * b') % (d * d') : ℕ) : ℝ) + (((a' * b + d * b') / (d * d') : ℕ) : ℝ) * ((d * d' : ℕ) : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (a' * b + d * b') (d * d'))
    push_cast at h ⊢
    linear_combination -h
  exact (degQ_degQ Q ha hd ha' hd' b b').trans
    ((congrArg (degQ Q (a * a') (d * d')) hB).trans (degQ_add_mul Q (a * a') (Nat.mul_pos hd hd') _ _))

/-- A cover of a cover of a Gowdy solution is a Gowdy solution. -/
theorem deg_deg_isGowdySolution {P Q : Coord 2 → ℝ} {T0 ℓ : ℝ} (h : IsGowdySolution P Q T0 ℓ) {a d a' d' : ℕ}
    (ha : 0 < a) (hd : 0 < d) (ha' : 0 < a') (hd' : 0 < d') (b b' : ℝ) :
    IsGowdySolution (degP (degP P a d) a' d') (degQ (degQ Q a d b) a' d' b')
      (T0 - Real.log ((a : ℝ) * d) - Real.log ((a' : ℝ) * d')) ((a' : ℝ) * d' * ((a : ℝ) * d * ℓ)) :=
  deg_isGowdySolution (deg_isGowdySolution h ha hd b) ha' hd' b'

/-- The shape of the cover `(a', b', d')` of the cover `(a, b, d)`. -/
theorem gowdyPt_deg_deg (P Q : Coord 2 → ℝ) {a d a' d' : ℕ} (ha : 0 < a) (hd : 0 < d) (ha' : 0 < a') (hd' : 0 < d')
    (b b' : ℝ) (r : Coord 2) :
    ((gowdyPt (degP (degP P a d) a' d') (degQ (degQ Q a d b) a' d' b') r : ℍ) : ℂ) =
      ((a' : ℂ) * (((a : ℂ) * ((gowdyPt P Q (zoom (Real.log ((a : ℝ) * d * ((a' : ℝ) * d'))) r) : ℍ) : ℂ) + (b : ℂ)) /
        (d : ℂ)) + (b' : ℂ)) / (d' : ℂ) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have ha0' : (0 : ℝ) < a' := Nat.cast_pos.2 ha'
  have hd0' : (0 : ℝ) < d' := Nat.cast_pos.2 hd'
  rw [gowdyPt_deg _ _ ha' hd' b' r, gowdyPt_deg P Q ha hd b, zoom_zoom,
    ← Real.log_mul (mul_pos ha0 hd0).ne' (mul_pos ha0' hd0').ne']

/-! ## 2. Hecke's multiplication law on the space-times -/

/-- **Hecke's multiplication law on the space-times.** For `F` of period one: the sum of `F` over the shapes of the covers of
degree `m` of the covers of degree `n` of `(P, Q)` is the sum over the common divisors `d` of `n` and `m` of `d` times the sum of
`F` over the shapes of the covers of degree `n m/d²` of `(P, Q)`, at the point moved by `2 log d` in area time. -/
theorem cover_cover_sum {F : ℂ → ℂ} (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P Q : Coord 2 → ℝ) (r : Coord 2) :
    ∑ x ∈ n.divisorsAntidiagonal, ∑ j ∈ range x.2, ∑ x' ∈ m.divisorsAntidiagonal, ∑ j' ∈ range x'.2,
        F ((gowdyPt (degP (degP P x.1 x.2) x'.1 x'.2) (degQ (degQ Q x.1 x.2 (j : ℝ)) x'.1 x'.2 (j' : ℝ)) r : ℍ) : ℂ) =
      ∑ d ∈ (Nat.gcd n m).divisors, (d : ℂ) * ∑ y ∈ (n * m / d ^ 2).divisorsAntidiagonal, ∑ i ∈ range y.2,
        F ((gowdyPt (degP P y.1 y.2) (degQ Q y.1 y.2 (i : ℝ)) (zoom (2 * Real.log d) r) : ℍ) : ℂ) := by
  have hz : 0 < ((gowdyPt P Q (zoom (Real.log ((n : ℝ) * m)) r) : ℍ) : ℂ).im := by
    rw [gowdyPt_im]
    exact Real.exp_pos _
  refine Eq.trans ?_ ((coverAll_mul hper hm n hn ((gowdyPt P Q (zoom (Real.log ((n : ℝ) * m)) r) : ℍ) : ℂ) hz).trans ?_)
  · simp only [coverAll, blk]
    refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => sum_congr rfl fun x' hx' => sum_congr rfl fun j' _ => ?_
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    obtain ⟨hmul', -⟩ := Nat.mem_divisorsAntidiagonal.1 hx'
    have e1 : (x.1 : ℝ) * x.2 = n := by exact_mod_cast hmul
    have e2 : (x'.1 : ℝ) * x'.2 = m := by exact_mod_cast hmul'
    rw [gowdyPt_deg_deg P Q (dA_pos hx).1 (dA_pos hx).2 (dA_pos hx').1 (dA_pos hx').2, e1, e2, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
  · refine sum_congr rfl fun d hd => ?_
    obtain ⟨hdn, hdm⟩ := (mem_cd hm).1 hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have hdr : (0 : ℝ) < d := Nat.cast_pos.2 hd0
    have hdvd : d ^ 2 ∣ n * m := by rw [sq]; exact Nat.mul_dvd_mul hdn hdm
    congr 1
    simp only [coverAll, blk]
    refine sum_congr rfl fun y hy => sum_congr rfl fun i _ => ?_
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hy
    have hy0 : (0 : ℝ) < (y.1 : ℝ) * y.2 := mul_pos (Nat.cast_pos.2 (dA_pos hy).1) (Nat.cast_pos.2 (dA_pos hy).2)
    have e : Real.log ((y.1 : ℝ) * y.2) + 2 * Real.log d = Real.log ((n : ℝ) * m) := by
      have h1 : y.1 * y.2 * d ^ 2 = n * m := by rw [hmul, Nat.div_mul_cancel hdvd]
      have e1 : (y.1 : ℝ) * y.2 * (d : ℝ) ^ 2 = (n : ℝ) * m := by exact_mod_cast h1
      rw [← e1, Real.log_mul hy0.ne' (pow_pos hdr 2).ne', Real.log_pow]
      norm_num
    rw [gowdyPt_deg P Q (dA_pos hy).1 (dA_pos hy).2, zoom_zoom, e, Complex.ofReal_natCast]

end RH.GravityLaw.HoleLattice
