import Vendor.Whole.Dec31.SpinningTop.EulerFactors
import Vendor.Whole.Dec31.SpinningTop.Flip
import Vendor.Whole.Dec19.MordellWeil.Stoll.DescentMap

/-!
# A top whose point has infinite order has infinitely many rational spins of one energy and one angular momentum

Tom, 2026-12-31: "look at the tennis racket problem and apply it to the the lean please", "use the euler factors please", "you should use both and connect it to the lean we have on the physics".

A spin `(x, y, z)` with rational moments `a, b, c` is the point `P = (ptX, ptY)` of its curve `topR`, the Frey curve of its legs (`Top.lean`). The curve depends only on the energy and the angular momentum (`topR_kept`), so every spin of the same level is a point of
the same curve, and the curve is the one every `Motion` through the spin keeps for all time (`spins_on_motion`).

* **`rational_spins`**, **`infinitely_many_spins`**: if `P` has infinite order, every odd multiple `(2n + 1) P` is again the point of a rational spin with the same energy and angular momentum, and these spins are all different. The proof is Stoll's
  `x − T` descent map (`WeierstrassCurve.Affine.μ`, kernel `2E(ℚ)`): the three numbers `X − 0`, `X − A`, `X + B` of a point are the squares of the spin about the middle, the first and the last axis, each times a constant of the moments, so
  a point is a spin exactly when its class is the class of `P`, and `2nP` has the trivial class (`descent_root`, `odd_class`, `level_line`).
* **`infinite_of_two`**: on `y² = x(x − A)(x + B)` with `A, B` whole numbers, a point with `v₂(x) < 0` has infinite order: doubling lowers `v₂(x)` by `2` (`double_x`, `val_double`).
* **`two_adic_racket`**: for whole moments and spin, the point of the spin has infinite order when `2` divides `b y²` more often than `abc · en² · off a · off c`: then the spin's point, moved by the half-turn `(0, 0)` of the middle axis, has
  `v₂(x) < 0` (`add_half_x`).
* **`racket_level`**: so such a top has infinitely many rational spins of its energy and angular momentum, and the product of its Euler factors (`EulerFactors.lean`), continued, vanishes at `s = 1`. **`top_123`**: the body with moments
  `1, 2, 3` and spin `(1, 8, 2)` is one.
* **`flip_level`**: the flip of the racket (`flip_path`) has `en = b w²`, `mo = b² w²`, so it runs on the level `off b = 0` at all times. That is the level whose primes `EulerFactors.lean` reads: at a prime `p ∣ off b` the moving top is, modulo
  `p`, on the flip's level.

**What it teaches.** The energy and the angular momentum fix one curve, and the rational states of the body on that level are one coset of `2E(ℚ)`. One state of infinite order gives infinitely many, its odd multiples, and the rank is then
positive, so `L` vanishes at `1`.

**Triviality check.** The descent map and its kernel are Stoll's. New: that the coset of the spin is exactly the set of spins of its level (`level_line` solves the two linear equations for the three squares), the 2-adic criterion, and the example,
which is not a steady spin and not on any axis's level.

**Not here.** Whether the motion through a rational spin passes through the others: they are on its level, which is two loops, the motion's and its half-turn. Spins whose point has finite order.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open WeierstrassCurve Polynomial

instance frey_nf {R : Type*} [CommRing R] (A B : R) : (freyAB A B).IsCharNeTwoNF := ⟨rfl, rfl⟩

/-! ## 1. The Frey curve: equation, negation, the cubic -/

theorem frey_equation_iff {K : Type*} [Field K] {A B x y : K} : (freyAB A B).toAffine.Equation x y ↔ y ^ 2 = x * (x - A) * (x + B) := by
  rw [Affine.equation_iff]; simp only [freyAB]
  constructor <;> intro h <;> linear_combination h

theorem frey_negY {K : Type*} [Field K] {A B x y : K} : (freyAB A B).toAffine.negY x y = -y := by
  simp only [Affine.negY, freyAB]; ring

theorem frey_f_eval {K : Type*} [Field K] (A B t : K) : (freyAB A B).toAffine.f.eval t = t * (t - A) * (t + B) := by
  rw [Affine.eval_f]; simp only [freyAB]; ring

/-! ## 2. Doubling and the prime `2` -/

/-- **Doubling**: `x(2P) = (x² + AB)²/(4y²)`. -/
theorem double_x {A B x y : ℚ} (h : (freyAB A B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ (x' y' : ℚ) (h' : (freyAB A B).toAffine.Nonsingular x' y'),
      2 • Affine.Point.some x y h = Affine.Point.some x' y' h' ∧ x' = (x ^ 2 + A * B) ^ 2 / (4 * y ^ 2) := by
  have hy' : y ≠ (freyAB A B).toAffine.negY x y := by
    rw [frey_negY]; intro e; exact hy (by linarith)
  have e := frey_equation_iff.1 h.1
  refine ⟨_, _, _, by rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy'], ?_⟩
  rw [Affine.slope_of_Y_ne rfl hy', frey_negY, show y - -y = 2 * y by ring]
  simp only [Affine.addX, freyAB, zero_mul, add_zero, sub_zero]
  rw [div_pow, mul_pow, e]
  have hf : x * (x - A) * (x + B) ≠ 0 := by rw [← e]; exact pow_ne_zero 2 hy
  have h1 : x ≠ 0 := fun h0 => hf (by rw [h0]; ring)
  have h2 : x - A ≠ 0 := fun h0 => hf (by rw [h0]; ring)
  have h3 : x + B ≠ 0 := fun h0 => hf (by rw [h0]; ring)
  field_simp
  ring

theorem val_int_nonneg (n : ℤ) : 0 ≤ padicValRat 2 (n : ℚ) := by
  rw [padicValRat.of_int]; exact Nat.cast_nonneg _

theorem val_shift {x : ℚ} {n : ℤ} (hv : padicValRat 2 x < 0) : x + n ≠ 0 ∧ padicValRat 2 (x + n) = padicValRat 2 x := by
  have hx : x ≠ 0 := fun e => by rw [e, padicValRat.zero] at hv; exact lt_irrefl _ hv
  have hs : x + n ≠ 0 := fun e => by
    have : x = ((-n : ℤ) : ℚ) := by push_cast; linarith
    rw [this] at hv; exact absurd (val_int_nonneg _) (not_le.2 hv)
  refine ⟨hs, ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · exact padicValRat.add_eq_of_lt hs hx (Int.cast_ne_zero.2 hn) (hv.trans_le (val_int_nonneg n))

/-- **Doubling lowers `v₂(x)` by two** when `v₂(x) < 0`. -/
theorem val_double {A B : ℤ} {x y : ℚ} (e : y ^ 2 = x * (x - A) * (x + B)) (hv : padicValRat 2 x < 0) :
    y ≠ 0 ∧ padicValRat 2 ((x ^ 2 + (A : ℚ) * B) ^ 2 / (4 * y ^ 2)) = padicValRat 2 x - 2 := by
  have hx : x ≠ 0 := fun h => by rw [h, padicValRat.zero] at hv; exact lt_irrefl _ hv
  obtain ⟨h1, v1⟩ := val_shift (n := -A) hv
  obtain ⟨h2, v2⟩ := val_shift (n := B) hv
  have e1 : x + ((-A : ℤ) : ℚ) = x - (A : ℚ) := by push_cast; ring
  rw [e1] at h1 v1
  have hy2 : y ^ 2 ≠ 0 := by rw [e]; exact mul_ne_zero (mul_ne_zero hx h1) h2
  have hy : y ≠ 0 := fun h => hy2 (by rw [h]; ring)
  have vy : padicValRat 2 (y ^ 2) = 3 * padicValRat 2 x := by
    rw [e, padicValRat.mul (mul_ne_zero hx h1) h2, padicValRat.mul hx h1, v1, v2]; ring
  have vx2 : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by rw [padicValRat.pow]; push_cast; ring
  obtain ⟨h3, v3⟩ := val_shift (x := x ^ 2) (n := A * B) (by rw [vx2]; linarith)
  push_cast at h3 v3
  have v4 : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = ((2 : ℕ) : ℚ) ^ 2 by norm_num, padicValRat.pow, padicValRat.self one_lt_two]; norm_num
  refine ⟨hy, ?_⟩
  rw [padicValRat.div (pow_ne_zero 2 h3) (mul_ne_zero four_ne_zero hy2), padicValRat.pow, v3, padicValRat.mul four_ne_zero hy2, vy, vx2, v4]
  push_cast; ring

theorem two_pow_points {A B : ℤ} {x y : ℚ} (h : (freyAB (A : ℚ) B).toAffine.Nonsingular x y) (hv : padicValRat 2 x < 0) (k : ℕ) :
    ∃ (x' y' : ℚ) (h' : (freyAB (A : ℚ) B).toAffine.Nonsingular x' y'),
      (2 ^ k) • Affine.Point.some x y h = Affine.Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 * k := by
  induction k with
  | zero => exact ⟨x, y, h, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x', y', h', e, v⟩ := ih
    have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have hv' : padicValRat 2 x' < 0 := by rw [v]; linarith
    obtain ⟨hy, vd⟩ := val_double (frey_equation_iff.1 h'.1) hv'
    obtain ⟨x'', y'', h'', e', rfl⟩ := double_x h' hy
    refine ⟨_, _, h'', by rw [pow_succ', ← smul_smul, e, e'], ?_⟩
    rw [vd, v]; push_cast; ring

/-- **A point with `v₂(x) < 0` has infinite order.** -/
theorem infinite_of_two {A B : ℤ} {x y : ℚ} (h : (freyAB (A : ℚ) B).toAffine.Nonsingular x y) (hv : padicValRat 2 x < 0) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y h) := by
  intro hf
  choose X Y H e v using two_pow_points h hv
  have inj : Function.Injective fun k : ℕ => (2 ^ k) • Affine.Point.some x y h := by
    intro k j hkj
    simp only [e, Affine.Point.some.injEq] at hkj
    have := congrArg (padicValRat 2) hkj.1
    rw [v, v] at this
    exact_mod_cast (by linarith : (k : ℤ) = j)
  refine Set.infinite_range_of_injective inj (((Finset.range (addOrderOf (Affine.Point.some x y h))).finite_toSet.image
    fun i => i • Affine.Point.some x y h).subset ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨2 ^ k % addOrderOf (Affine.Point.some x y h), ?_, mod_addOrderOf_nsmul _ _⟩
  rw [Finset.coe_range, Set.mem_Iio]
  exact Nat.mod_lt _ hf.addOrderOf_pos

theorem frey_zero_ns {A B : ℚ} [(freyAB A B).IsElliptic] : (freyAB A B).toAffine.Nonsingular 0 0 :=
  (Affine.equation_iff_nonsingular).1 (frey_equation_iff.2 (by ring))

/-- **The half-turn of the middle axis**: adding the point `(0, 0)` sends `x` to `−AB/x`. -/
theorem add_half_x {A B x y : ℚ} [(freyAB A B).IsElliptic] (h : (freyAB A B).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : (freyAB A B).toAffine.Nonsingular x' y'),
      Affine.Point.some x y h + Affine.Point.some 0 0 frey_zero_ns = Affine.Point.some x' y' h' ∧ x' = -(A * B) / x := by
  refine ⟨_, _, _, Affine.Point.add_of_X_ne hx, ?_⟩
  have e := frey_equation_iff.1 h.1
  rw [Affine.slope_of_X_ne hx]
  simp only [Affine.addX, freyAB, sub_zero]
  rw [div_pow, e]
  field_simp
  ring

theorem half_finite {A B : ℚ} [(freyAB A B).IsElliptic] : IsOfFinAddOrder (Affine.Point.some 0 0 (frey_zero_ns (A := A) (B := B))) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, by rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by rw [frey_negY]; ring)]⟩

/-- **The 2-adic criterion through the half-turn**: if `v₂(AB) < v₂(x)` the point has infinite order. -/
theorem infinite_of_half {A' B' : ℚ} {A B : ℤ} (hA : A' = A) (hB : B' = B) [(freyAB A' B').IsElliptic] {x y : ℚ}
    (h : (freyAB A' B').toAffine.Nonsingular x y) (hx : x ≠ 0) (hAB : A' * B' ≠ 0) (hv : padicValRat 2 (A' * B') < padicValRat 2 x) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y h) := by
  subst hA hB
  obtain ⟨x', y', h', hs, rfl⟩ := add_half_x h hx
  have hinf := infinite_of_two h' (by rw [padicValRat.div (neg_ne_zero.2 hAB) hx, padicValRat.neg]; linarith)
  intro hf
  exact hinf (hs ▸ hf.add (half_finite (A := (A : ℚ)) (B := (B : ℚ))))

/-! ## 3. The descent map and the coset of a spin -/

section Descent

variable {W : WeierstrassCurve.Affine ℚ} [W.IsCharNeTwoNF] [W.IsElliptic]

/-- **Two points of one class differ, at each root `e` of the cubic, by a square in `x − e`.** -/
theorem descent_root {x y x' y' : ℚ} {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'}
    (hμ : W.μ₀ (.some x' y' h') = W.μ₀ (.some x y h)) (hf : W.f.eval x ≠ 0) (hf' : W.f.eval x' ≠ 0) {e : ℚ} (he : W.f.eval e = 0) :
    ∃ s : ℚ, x' - e = (x - e) * s ^ 2 := by
  rw [Affine.μ₀_some, Affine.μ₀_some, Affine.μX_of_eval_f_ne_zero hf, Affine.μX_of_eval_f_ne_zero hf'] at hμ
  obtain ⟨w, hw⟩ := Units.ModPow.mk_eq_mk_iff_exists_eq_mul_pow.1 hμ
  have he' : W.f.eval₂ (RingHom.id ℚ) e = 0 := he
  refine ⟨AdjoinRoot.lift (RingHom.id ℚ) e he' w, ?_⟩
  have := congrArg (AdjoinRoot.lift (RingHom.id ℚ) e he') hw
  simp only [IsUnit.unit_spec, map_mul, map_pow, AdjoinRoot.lift_mk, eval₂_sub, eval₂_C, eval₂_X, RingHom.id_apply] at this
  linear_combination this

/-- **An odd multiple has the class of the point.** -/
theorem odd_class (P : W.Point) (n : ℕ) : W.μ₀ ((2 * n + 1) • P) = W.μ₀ P := by
  rw [← Affine.μ_apply, ← Affine.μ_apply, ofAdd_nsmul, map_pow, pow_succ, pow_mul, Units.ModPow.pow_eq_one, one_pow, one_mul]

/-- An odd multiple of a point of infinite order is affine and not of order two. -/
theorem odd_affine {P : W.Point} (hP : ¬ IsOfFinAddOrder P) (n : ℕ) :
    ∃ (X Y : ℚ) (h : W.Nonsingular X Y), (2 * n + 1) • P = .some X Y h ∧ W.f.eval X ≠ 0 := by
  rcases hQ : (2 * n + 1) • P with _ | ⟨X, Y, h⟩
  · exact (hP (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2 * n + 1, by omega, hQ⟩)).elim
  · refine ⟨X, Y, h, rfl, ?_⟩
    rw [(Affine.equation_iff_eval_f_eq_sq W X Y).1 h.1]
    intro hY
    have hY0 : Y = 0 := pow_eq_zero_iff two_ne_zero |>.1 hY
    apply hP
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2 * (2 * n + 1), by omega, ?_⟩
    rw [← smul_smul, hQ, two_nsmul, Affine.Point.add_self_of_Y_eq]
    simp [Affine.negY, hY0]

end Descent

theorem same_x {W : WeierstrassCurve.Affine ℚ} {x₁ x₂ y₁ y₂ : ℚ} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ = x₂) :
    Affine.Point.some _ _ h₁ = .some _ _ h₂ ∨ Affine.Point.some _ _ h₁ = -.some _ _ h₂ := by
  subst hx
  rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with hy | hy
  · subst hy; exact Or.inl rfl
  · right; rw [Affine.Point.neg_some]; subst hy; rfl

theorem odd_eq {G : Type*} [AddCommGroup G] {P : G} {n m : ℕ} (h : (2 * n + 1) • P = (2 * m + 1) • P) (hnm : n ≠ m) : IsOfFinAddOrder P := by
  wlog hl : n < m generalizing n m
  · exact this h.symm (Ne.symm hnm) (by omega)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2 * (m - n), by omega, ?_⟩
  have e : (2 * m + 1) • P = (2 * (m - n)) • P + (2 * n + 1) • P := by rw [← add_nsmul]; congr 1; omega
  exact add_right_cancel (b := (2 * n + 1) • P) (by rw [zero_add, ← e, h])

theorem odd_neg {G : Type*} [AddCommGroup G] {P : G} {n m : ℕ} (h : (2 * n + 1) • P = -((2 * m + 1) • P)) : IsOfFinAddOrder P :=
  isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2 * n + 1 + (2 * m + 1), by omega, by rw [add_nsmul, h, neg_add_cancel]⟩

/-! ## 4. The spins of one level -/

/-- The curve of a top with rational moments and spin. -/
def topR (a b c x y z : ℚ) : WeierstrassCurve ℚ := freyAB (legA a b c x y z) (legB a b c x y z)

instance (a b c x y z : ℚ) : (topR a b c x y z).IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem topR_elliptic {a b c x y z : ℚ} (h : legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z) ≠ 0) :
    (topR a b c x y z).IsElliptic :=
  ⟨isUnit_iff_ne_zero.2 (by rw [topR, RH.FreyStitch.freyAB_Δ]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h))⟩

/-- The spin as a point of its curve. -/
def spinPt {a b c x y z : ℚ} (h : legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z) ≠ 0) : (topR a b c x y z).toAffine.Point :=
  haveI := topR_elliptic h
  .some _ _ ((Affine.equation_iff_nonsingular).1 (on_curve a b c x y z))

/-- **The curve is kept on a level**: two spins of one energy and one angular momentum have one curve. -/
theorem topR_kept {a b c x y z x' y' z' : ℚ} (h1 : en a b c x' y' z' = en a b c x y z) (h2 : mo a b c x' y' z' = mo a b c x y z) :
    topR a b c x' y' z' = topR a b c x y z := by
  simp only [topR, legA, legB, off, h1, h2]

/-- **A point whose three numbers `X − 0`, `X − A`, `X + B` are those of the spin times squares is a spin of the same level.** -/
theorem level_line {K : Type*} [Field K] {a b c x y z s₁ s₂ s₃ X : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : en a b c x y z ≠ 0)
    (hab : b - a ≠ 0) (hcb : c - b ≠ 0) (hca : c - a ≠ 0)
    (h1 : X = ptX a b c x y z * s₁ ^ 2) (h2 : X - legA a b c x y z = (ptX a b c x y z - legA a b c x y z) * s₂ ^ 2)
    (h3 : X + legB a b c x y z = (ptX a b c x y z + legB a b c x y z) * s₃ ^ 2) :
    en a b c (x * s₂) (y * s₁) (z * s₃) = en a b c x y z ∧ mo a b c (x * s₂) (y * s₁) (z * s₃) = mo a b c x y z ∧
      ptX a b c (x * s₂) (y * s₁) (z * s₃) = X := by
  rw [ptX_sub_A] at h2
  rw [ptX_add_B] at h3
  simp only [legA, legB, off, ptX] at h1 h2 h3
  set E := en a b c x y z with hE
  set Mo := mo a b c x y z with hM
  have hK : a * b * c * E ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (pow_ne_zero 2 he)
  have q1 : a * (c - a) * (x * s₂) ^ 2 + b * (c - b) * (y * s₁) ^ 2 - (E * c - Mo) = 0 := by
    have : a * b * c * E ^ 2 * (b - a) * (a * (c - a) * (x * s₂) ^ 2 + b * (c - b) * (y * s₁) ^ 2 - (E * c - Mo)) = 0 := by
      linear_combination h2 - h1
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hK hab)
  have q2 : b * (b - a) * (y * s₁) ^ 2 + c * (c - a) * (z * s₃) ^ 2 + (E * a - Mo) = 0 := by
    have : a * b * c * E ^ 2 * (c - b) * (b * (b - a) * (y * s₁) ^ 2 + c * (c - a) * (z * s₃) ^ 2 + (E * a - Mo)) = 0 := by
      linear_combination h3 - h1
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hK hcb)
  have hen' : a * (x * s₂) ^ 2 + b * (y * s₁) ^ 2 + c * (z * s₃) ^ 2 = E := by
    have : (c - a) * (a * (x * s₂) ^ 2 + b * (y * s₁) ^ 2 + c * (z * s₃) ^ 2 - E) = 0 := by linear_combination q1 + q2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hca)
  have hen : en a b c (x * s₂) (y * s₁) (z * s₃) = E := hen'
  refine ⟨hen, ?_, ?_⟩
  · show a ^ 2 * (x * s₂) ^ 2 + b ^ 2 * (y * s₁) ^ 2 + c ^ 2 * (z * s₃) ^ 2 = Mo
    linear_combination c * hen' - q1
  · rw [ptX, hen]; linear_combination -h1

/-- **The odd multiples of a spin of infinite order are spins of its level.** -/
theorem rational_spins {a b c x y z : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b - a ≠ 0) (hcb : c - b ≠ 0) (hca : c - a ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hF : legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z) ≠ 0)
    (hP : ¬ IsOfFinAddOrder (spinPt hF)) (n : ℕ) :
    ∃ v : ℚ × ℚ × ℚ, en a b c v.1 v.2.1 v.2.2 = en a b c x y z ∧ mo a b c v.1 v.2.1 v.2.2 = mo a b c x y z ∧
      ∃ (Y : ℚ) (h : (topR a b c x y z).toAffine.Nonsingular (ptX a b c v.1 v.2.1 v.2.2) Y), (2 * n + 1) • spinPt hF = .some _ _ h := by
  haveI := topR_elliptic hF
  have he : en a b c x y z ≠ 0 := fun h0 => hF (by simp [legA, h0])
  have hK : a * b * c * en a b c x y z ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (pow_ne_zero 2 he)
  obtain ⟨X, Y, h, hQ, hfX⟩ := odd_affine hP n
  have hf : ∀ t, (topR a b c x y z).toAffine.f.eval t = t * (t - legA a b c x y z) * (t + legB a b c x y z) := frey_f_eval _ _
  have n1 : ptX a b c x y z ≠ 0 := by
    unfold ptX; exact mul_ne_zero (mul_ne_zero hK (mul_ne_zero (mul_ne_zero hb hab) hcb)) (pow_ne_zero 2 hy)
  have n2 : ptX a b c x y z - legA a b c x y z ≠ 0 := by
    rw [ptX_sub_A]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hK (mul_ne_zero (mul_ne_zero ha hab) hca)) (pow_ne_zero 2 hx))
  have n3 : ptX a b c x y z + legB a b c x y z ≠ 0 := by
    rw [ptX_add_B]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hK (mul_ne_zero (mul_ne_zero hc hca) hcb)) (pow_ne_zero 2 hz))
  have hf0 : (topR a b c x y z).toAffine.f.eval (ptX a b c x y z) ≠ 0 := by rw [hf]; exact mul_ne_zero (mul_ne_zero n1 n2) n3
  have hμ := hQ ▸ odd_class (spinPt hF) n
  obtain ⟨s₁, e1⟩ := descent_root hμ hf0 hfX (e := 0) (by rw [hf]; ring)
  obtain ⟨s₂, e2⟩ := descent_root hμ hf0 hfX (e := legA a b c x y z) (by rw [hf]; ring)
  obtain ⟨s₃, e3⟩ := descent_root hμ hf0 hfX (e := -legB a b c x y z) (by rw [hf]; ring)
  rw [sub_zero, sub_zero] at e1
  rw [sub_neg_eq_add, sub_neg_eq_add] at e3
  obtain ⟨l1, l2, l3⟩ := level_line ha hb hc he hab hcb hca e1 e2 e3
  subst l3
  exact ⟨(x * s₂, y * s₁, z * s₃), l1, l2, Y, h, hQ⟩

/-- **Infinitely many rational spins of one energy and one angular momentum.** -/
theorem infinitely_many_spins {a b c x y z : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b - a ≠ 0) (hcb : c - b ≠ 0) (hca : c - a ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hF : legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z) ≠ 0)
    (hP : ¬ IsOfFinAddOrder (spinPt hF)) :
    Set.Infinite {v : ℚ × ℚ × ℚ | en a b c v.1 v.2.1 v.2.2 = en a b c x y z ∧ mo a b c v.1 v.2.1 v.2.2 = mo a b c x y z} := by
  choose v hen hmo Y h hQ using rational_spins ha hb hc hab hcb hca hx hy hz hF hP
  refine Set.infinite_of_injective_forall_mem (f := v) ?_ fun n => ⟨hen n, hmo n⟩
  intro n m hnm
  by_contra hne
  have hX : ptX a b c (v n).1 (v n).2.1 (v n).2.2 = ptX a b c (v m).1 (v m).2.1 (v m).2.2 := by rw [hnm]
  rcases same_x (h n) (h m) hX with k | k
  · rw [← hQ n, ← hQ m] at k; exact hP (odd_eq k hne)
  · rw [← hQ n, ← hQ m] at k; exact hP (odd_neg k)

/-! ## 5. The physics: the motion and the flip -/

/-- **Every spin of the level has the energy and the angular momentum of the motion at every time.** -/
theorem spins_on_motion {a b c x y z : ℚ} {X Y Z : ℝ → ℝ} (hm : Motion a b c X Y Z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h0 : X 0 = x ∧ Y 0 = y ∧ Z 0 = z) {v : ℚ × ℚ × ℚ}
    (hv : en a b c v.1 v.2.1 v.2.2 = en a b c x y z ∧ mo a b c v.1 v.2.1 v.2.2 = mo a b c x y z) (t : ℝ) :
    en (a : ℝ) b c v.1 v.2.1 v.2.2 = en (a : ℝ) b c (X t) (Y t) (Z t) ∧ mo (a : ℝ) b c v.1 v.2.1 v.2.2 = mo (a : ℝ) b c (X t) (Y t) (Z t) := by
  have ce : ∀ p q r : ℚ, ((en a b c p q r : ℚ) : ℝ) = en (a : ℝ) b c p q r := fun p q r => by simp only [en]; push_cast; rfl
  have cm : ∀ p q r : ℚ, ((mo a b c p q r : ℚ) : ℝ) = mo (a : ℝ) b c p q r := fun p q r => by simp only [mo]; push_cast; rfl
  have ha' : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.2 ha
  have hb' : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hb
  have hc' : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hc
  obtain ⟨hx, hy, hz⟩ := h0
  refine ⟨?_, ?_⟩
  · rw [← ce, hv.1, ce, hm.en_const ha' hb' hc' t 0, hx, hy, hz]
  · rw [← cm, hv.2, cm, hm.mo_const ha' hb' hc' t 0, hx, hy, hz]

open Real in
/-- **The flip runs on the level `off b = 0`**: its energy is `b w²` and its angular momentum `b² w²` at every time. -/
theorem flip_on_level {a b c w : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) (t : ℝ) :
    en a b c (topX a b c w * (1 / cosh (sig a b c w * t))) (w * tanh (sig a b c w * t)) (topZ a b c w * (1 / cosh (sig a b c w * t))) = b * w ^ 2 ∧
      mo a b c (topX a b c w * (1 / cosh (sig a b c w * t))) (w * tanh (sig a b c w * t)) (topZ a b c w * (1 / cosh (sig a b c w * t))) = b ^ 2 * w ^ 2 ∧
        off a b c (topX a b c w * (1 / cosh (sig a b c w * t))) (w * tanh (sig a b c w * t)) (topZ a b c w * (1 / cosh (sig a b c w * t))) b = 0 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  have hST := sech_sq (sig a b c w * t)
  have hX2 : topX a b c w ^ 2 = w ^ 2 * (b * (c - b) / (a * (c - a))) := by rw [topX, mul_pow, Real.sq_sqrt (by positivity)]
  have hZ2 : topZ a b c w ^ 2 = w ^ 2 * (b * (b - a) / (c * (c - a))) := by rw [topZ, mul_pow, Real.sq_sqrt (by positivity)]
  have hen : en a b c (topX a b c w * (1 / cosh (sig a b c w * t))) (w * tanh (sig a b c w * t)) (topZ a b c w * (1 / cosh (sig a b c w * t))) = b * w ^ 2 := by
    simp only [en, mul_pow]; rw [hX2, hZ2, hST]; field_simp; ring
  have hmo : mo a b c (topX a b c w * (1 / cosh (sig a b c w * t))) (w * tanh (sig a b c w * t)) (topZ a b c w * (1 / cosh (sig a b c w * t))) = b ^ 2 * w ^ 2 := by
    simp only [mo, mul_pow]; rw [hX2, hZ2, hST]; field_simp; ring
  exact ⟨hen, hmo, by rw [off, hen, hmo]; ring⟩

/-! ## 6. Whole numbers: the 2-adic racket, the Euler factors, an example -/

section Whole

variable {a b c x y z : ℤ}

theorem cast_legA_q : legA (a : ℚ) b c x y z = ((legA a b c x y z : ℤ) : ℚ) := by simp only [legA, off, en, mo]; push_cast; ring
theorem cast_legB_q : legB (a : ℚ) b c x y z = ((legB a b c x y z : ℤ) : ℚ) := by simp only [legB, off, en, mo]; push_cast; ring
theorem cast_ptX_q : ptX (a : ℚ) b c x y z = ((ptX a b c x y z : ℤ) : ℚ) := by simp only [ptX, en]; push_cast; ring

theorem free_q (hF : Free a b c x y z) :
    legA (a : ℚ) b c x y z * legB (a : ℚ) b c x y z * (legA (a : ℚ) b c x y z + legB (a : ℚ) b c x y z) ≠ 0 := by
  rw [cast_legA_q, cast_legB_q]; exact_mod_cast hF

/-- The curve of whole moments and spin is the curve of the same numbers read in `ℚ`, so its Euler factors are those of `EulerFactors.lean`. -/
theorem topQ_eq_topR : topQ a b c x y z = topR a b c x y z := by
  rw [topQ, topR, cast_legA_q, cast_legB_q]

theorem val_mul_lt {D u w : ℚ} (hD : D ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) (h : padicValRat 2 w < padicValRat 2 u) :
    padicValRat 2 (D * w) < padicValRat 2 (D * u) := by
  rw [padicValRat.mul hD hw, padicValRat.mul hD hu]; linarith

/-- **The 2-adic racket.** If `2` divides `b y²` more often than `abc · en² · off a · off c`, the spin's point has infinite order. -/
theorem two_adic_racket (hF : Free a b c x y z) (hy : y ≠ 0)
    (hv : padicValRat 2 ((a * b * c * en a b c x y z ^ 2 * off a b c x y z a * off a b c x y z c : ℤ) : ℚ) < padicValRat 2 ((b * y ^ 2 : ℤ) : ℚ)) :
    ¬ IsOfFinAddOrder (spinPt (free_q hF)) := by
  have hF' := hF
  unfold Free at hF'
  have hA : legA a b c x y z ≠ 0 := fun h => hF' (by rw [h]; ring)
  have hB : legB a b c x y z ≠ 0 := fun h => hF' (by rw [h]; ring)
  have hK : a * b * c * en a b c x y z ^ 2 ≠ 0 := fun h => hA (by rw [legA, h]; ring)
  have hba : b - a ≠ 0 := fun h => hA (by rw [legA, h]; ring)
  have hoc : off a b c x y z c ≠ 0 := fun h => hA (by rw [legA, h]; ring)
  have hcb : c - b ≠ 0 := fun h => hB (by rw [legB, h]; ring)
  have hoa : off a b c x y z a ≠ 0 := fun h => hB (by rw [legB, h]; ring)
  have hb : b ≠ 0 := fun h => hK (by rw [h]; ring)
  haveI : (freyAB (legA (a : ℚ) b c x y z) (legB (a : ℚ) b c x y z)).IsElliptic := topR_elliptic (free_q hF)
  have eX : ptX a b c x y z = (b - a) * (c - b) * (a * b * c * en a b c x y z ^ 2) * (b * y ^ 2) := by unfold ptX; ring
  have eAB : legA a b c x y z * legB a b c x y z =
      (b - a) * (c - b) * (a * b * c * en a b c x y z ^ 2) * (a * b * c * en a b c x y z ^ 2 * off a b c x y z a * off a b c x y z c) := by
    unfold legA legB; ring
  have hD : (((b - a) * (c - b) * (a * b * c * en a b c x y z ^ 2) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (mul_ne_zero (mul_ne_zero hba hcb) hK)
  have hu : ((b * y ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (mul_ne_zero hb (pow_ne_zero 2 hy))
  have hw : ((a * b * c * en a b c x y z ^ 2 * off a b c x y z a * off a b c x y z c : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.2 (mul_ne_zero (mul_ne_zero hK hoa) hoc)
  unfold spinPt
  refine infinite_of_half (A' := legA (a : ℚ) b c x y z) (B' := legB (a : ℚ) b c x y z) (A := legA a b c x y z) (B := legB a b c x y z)
    cast_legA_q cast_legB_q _ ?_ ?_ ?_
  · rw [cast_ptX_q]
    exact Int.cast_ne_zero.2 (by rw [eX]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hba hcb) hK) (mul_ne_zero hb (pow_ne_zero 2 hy)))
  · rw [cast_legA_q, cast_legB_q]; exact_mod_cast mul_ne_zero hA hB
  · have key := val_mul_lt hD hu hw hv
    rw [← Int.cast_mul, ← Int.cast_mul, ← eAB, ← eX] at key
    rw [cast_legA_q, cast_legB_q, cast_ptX_q, ← Int.cast_mul]
    exact key

/-- **The racket's level.** For whole moments and a spin with no component `0` that passes the 2-adic test: infinitely many rational spins share its energy and its angular momentum, and the product of the Euler factors of its
curve, continued, vanishes at `s = 1`. -/
theorem racket_level (hF : Free a b c x y z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hv : padicValRat 2 ((a * b * c * en a b c x y z ^ 2 * off a b c x y z a * off a b c x y z c : ℤ) : ℚ) < padicValRat 2 ((b * y ^ 2 : ℤ) : ℚ)) :
    Set.Infinite {v : ℚ × ℚ × ℚ | en (a : ℚ) b c v.1 v.2.1 v.2.2 = en (a : ℚ) b c x y z ∧ mo (a : ℚ) b c v.1 v.2.1 v.2.2 = mo (a : ℚ) b c x y z} ∧
      (haveI := topQ_elliptic hF; RH.DensityFunctional.curveL (topQ a b c x y z) 1 = 0) := by
  have hF' := hF
  unfold Free at hF'
  have hA : legA a b c x y z ≠ 0 := fun h => hF' (by rw [h]; ring)
  have hB : legB a b c x y z ≠ 0 := fun h => hF' (by rw [h]; ring)
  have hK : a * b * c * en a b c x y z ^ 2 ≠ 0 := fun h => hA (by rw [legA, h]; ring)
  have hba : b - a ≠ 0 := fun h => hA (by rw [legA, h]; ring)
  have hcb : c - b ≠ 0 := fun h => hB (by rw [legB, h]; ring)
  have hca : c - a ≠ 0 := fun h => hF' (by rw [legs_add, h]; ring)
  have ha : a ≠ 0 := fun h => hK (by rw [h]; ring)
  have hb : b ≠ 0 := fun h => hK (by rw [h]; ring)
  have hc : c ≠ 0 := fun h => hK (by rw [h]; ring)
  have hP := two_adic_racket hF hy hv
  refine ⟨infinitely_many_spins (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast hba) (by exact_mod_cast hcb)
    (by exact_mod_cast hca) (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz) (free_q hF) hP, ?_⟩
  haveI := topQ_elliptic hF
  haveI : (topR (a : ℚ) b c x y z).IsElliptic := topR_elliptic (free_q hF)
  have key : ∀ E : WeierstrassCurve ℚ, ∀ _ : E.IsElliptic, E = topR (a : ℚ) b c x y z → RH.DensityFunctional.curveL E 1 = 0 := by
    rintro E _ rfl
    exact (RH.DensityFunctional.curveL_one_eq_zero_iff _).2 ⟨_, hP⟩
  exact key _ _ topQ_eq_topR

theorem val_two_pow_mul {k m : ℕ} (hm : ¬ 2 ∣ m) : padicValRat 2 (((2 ^ k * m : ℕ) : ℤ) : ℚ) = k := by
  rw [padicValRat.of_int, padicValInt, Int.natAbs_natCast, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hm]
  simp

/-- **An example**: the body with moments `1, 2, 3` spinning at `(1, 8, 2)`. Its energy is `141` and its angular momentum `293`; `2` divides `b y² = 128` seven times and `abc · en² · off a · off c = −2357091360` five times. -/
theorem top_123 :
    Set.Infinite {v : ℚ × ℚ × ℚ | en (1 : ℚ) 2 3 v.1 v.2.1 v.2.2 = 141 ∧ mo (1 : ℚ) 2 3 v.1 v.2.1 v.2.2 = 293} ∧
      (haveI := topQ_elliptic (a := 1) (b := 2) (c := 3) (x := 1) (y := 8) (z := 2) (by simp only [Free, legA, legB, off, en, mo]; norm_num);
        RH.DensityFunctional.curveL (topQ 1 2 3 1 8 2) 1 = 0) := by
  have hF : Free 1 2 3 1 8 2 := by simp only [Free, legA, legB, off, en, mo]; norm_num
  have hv : padicValRat 2 (((1 : ℤ) * 2 * 3 * en 1 2 3 1 8 2 ^ 2 * off 1 2 3 1 8 2 1 * off 1 2 3 1 8 2 3 : ℤ) : ℚ) <
      padicValRat 2 (((2 : ℤ) * 8 ^ 2 : ℤ) : ℚ) := by
    have e1 : ((1 : ℤ) * 2 * 3 * en 1 2 3 1 8 2 ^ 2 * off 1 2 3 1 8 2 1 * off 1 2 3 1 8 2 3 : ℤ) = -(((2 ^ 5 * 73659105 : ℕ) : ℤ)) := by
      simp only [off, en, mo]; norm_num
    have e2 : ((2 : ℤ) * 8 ^ 2 : ℤ) = ((2 ^ 7 * 1 : ℕ) : ℤ) := by norm_num
    rw [e1, e2, Int.cast_neg, padicValRat.neg, val_two_pow_mul (by norm_num), val_two_pow_mul (by norm_num)]
    norm_num
  obtain ⟨h1, h2⟩ := racket_level hF one_ne_zero (by norm_num) two_ne_zero hv
  refine ⟨?_, h2⟩
  convert h1 using 4 <;> simp only [en, mo] <;> norm_num

end Whole

end RH.SpinningTop
