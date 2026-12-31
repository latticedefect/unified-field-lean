import Vendor.Whole.Dec14.FreyCollapse.FreyCollapse

/-!
# The free top is a Frey curve, and its three axes are the three primes' cases of `A + B = C`

Tom, 2026-12-31: "is froneius just pinning objects have strange instabilities known as The Dzhanibekov Effect or Tennis Racket Theorem", "Yes, write it", "this is deep chase".

A free body with the moments `a, b, c` about its three axes and the spin `(x, y, z)` obeys Euler's equations `a x' = (b − c) y z`, `b y' = (c − a) z x`, `c z' = (a − b) x y` (`Motion`). It keeps
`en = a x² + b y² + c z²` (twice the energy) and `mo = a² x² + b² y² + c² z²` (the square of the angular momentum). `off m = en · m − mo` is `0` when the body spins steadily about the axis of moment `m`.

* **`legs_add`**: with `A = abc en² (b − a) off c`, `B = abc en² (c − b) off a`, the sum `A + B` is `abc en² (c − a) off b`. So the top is a sum `A + B = C` with one term to each axis: `A = 0` on the level of the
  axis `c`, `B = 0` on that of `a`, `A + B = 0` on that of the middle one.
* **`on_curve`**: the spin `(x, y, z)` gives the point `(ptX, ptY)`, `ptX = k y²`, `ptY = l x y z`, of the tree's Frey curve `y² = x (x − A)(x + B)` (`RH.FreyStitch.freyAB`), over any field.
* **`moves_evenly`**: `ptX' = (2/(abc en)) ptY`: the top moves along its curve at a constant rate in the curve's own time `dx/y`.
* `half_turn_same_point`: the three half-turns of the body (two of the three spins reversed) do not move the point.
* **`node_mid`**, `node_first`, `node_last`: at a steady spin `w` about the axis `m` the curve is the tree's node `y² = x² (x + C)` and `C = (unit)² · rate m`, where `rate m p q w = −(m − p)(m − q) w²/(p q)`.
* **`wobble`**: that `rate` is the square of the growth rate of a small wobble: Euler's equations linearised at the steady spin, applied twice, multiply the wobble by it.
* **`split_iff_unstable`**: over `ℝ` the node is split, `C` a square, exactly when `rate ≥ 0`; for `a < b < c` it is positive about the middle axis and negative about the other two (`rate_signs`).

**What it teaches.** Whether a spin is stable is whether the two tangents at a node are real. That is the same question that Frobenius answers at a prime of `abc` (`Primes.lean`).

**Triviality check.** That Euler's top moves on an elliptic curve is classical (Jacobi). `on_curve` and `legs_add` are identities. Not by definition: that the curve is the Frey curve with a leg to each axis, and that the node's `C`
is the growth rate up to a square.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open RH.FreyCollapse (freyC nodalAt freyR)

/-! ## 1. The two kept quantities and the legs -/

section Ring

variable {R : Type*} [CommRing R] (a b c x y z : R)

/-- Twice the energy. -/
def en : R := a * x ^ 2 + b * y ^ 2 + c * z ^ 2

/-- The square of the angular momentum. -/
def mo : R := a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 + c ^ 2 * z ^ 2

/-- The distance from the level of a steady spin about an axis of moment `m`. -/
def off (m : R) : R := en a b c x y z * m - mo a b c x y z

/-- The leg of the axis `c`. -/
def legA : R := a * b * c * en a b c x y z ^ 2 * (b - a) * off a b c x y z c

/-- The leg of the axis `a`. -/
def legB : R := a * b * c * en a b c x y z ^ 2 * (c - b) * off a b c x y z a

/-- **The top is a sum `A + B = C`**, and `C` is the leg of the middle axis. -/
theorem legs_add : legA a b c x y z + legB a b c x y z = a * b * c * en a b c x y z ^ 2 * (c - a) * off a b c x y z b := by
  unfold legA legB off; ring

/-- The first coordinate of the top on its curve. -/
def ptX : R := a * b * c * en a b c x y z ^ 2 * (b * (b - a) * (c - b)) * y ^ 2

/-- The second coordinate of the top on its curve. -/
def ptY : R := (a * b * c) ^ 2 * en a b c x y z ^ 3 * ((b - a) * (c - b) * (c - a)) * (x * y * z)

theorem ptX_sub_A : ptX a b c x y z - legA a b c x y z = -(a * b * c * en a b c x y z ^ 2 * (a * (b - a) * (c - a)) * x ^ 2) := by
  have h : off a b c x y z c = a * (c - a) * x ^ 2 + b * (c - b) * y ^ 2 := by unfold off en mo; ring
  unfold ptX legA; rw [h]; ring

theorem ptX_add_B : ptX a b c x y z + legB a b c x y z = -(a * b * c * en a b c x y z ^ 2 * (c * (c - a) * (c - b)) * z ^ 2) := by
  have h : off a b c x y z a = -(b * (b - a) * y ^ 2 + c * (c - a) * z ^ 2) := by unfold off en mo; ring
  unfold ptX legB; rw [h]; ring

/-- **The curve's equation holds at every spin.** -/
theorem curve_eq : ptY a b c x y z ^ 2 = ptX a b c x y z * (ptX a b c x y z - legA a b c x y z) * (ptX a b c x y z + legB a b c x y z) := by
  rw [ptX_sub_A, ptX_add_B]; unfold ptX ptY; ring

/-- **The three half-turns of the body do not move the point**, and keep both legs. -/
theorem half_turn_same_point :
    (ptX a b c x (-y) (-z) = ptX a b c x y z ∧ ptY a b c x (-y) (-z) = ptY a b c x y z) ∧
      (ptX a b c (-x) y (-z) = ptX a b c x y z ∧ ptY a b c (-x) y (-z) = ptY a b c x y z) ∧
      (ptX a b c (-x) (-y) z = ptX a b c x y z ∧ ptY a b c (-x) (-y) z = ptY a b c x y z) := by
  simp only [ptX, ptY, en]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

end Ring

/-! ## 2. The Frey curve and its node, over any field -/

section Field

variable {K : Type*} [Field K] (a b c x y z w : K)

/-- **The top lives on the Frey curve of its legs.** -/
theorem on_curve : (freyAB (legA a b c x y z) (legB a b c x y z)).toAffine.Equation (ptX a b c x y z) (ptY a b c x y z) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [freyAB]
  linear_combination curve_eq a b c x y z

/-- **The square of the growth rate of a wobble** about an axis of moment `m`, the other two moments being `p` and `q`, at the spin `w` (`wobble`). -/
def rate (m p q w : K) : K := -((m - p) * (m - q)) * w ^ 2 / (p * q)

variable {a b c w}

/-- **A steady spin about the middle axis is the node `A + B = 0`**, and the node's `C` is the growth rate up to a square. -/
theorem node_mid (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0) (hab : b ≠ a) (hcb : c ≠ b) :
    legA a b c 0 w 0 + legB a b c 0 w 0 = 0 ∧ legA a b c 0 w 0 ≠ 0 ∧
      freyC (legA a b c 0 w 0) (legB a b c 0 w 0) = (a * b ^ 2 * c * w ^ 2) ^ 2 * rate b a c w := by
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hcb
  have eA : legA a b c 0 w 0 = a * b ^ 4 * c * w ^ 6 * (b - a) * (c - b) := by unfold legA off en mo; ring
  have eB : legB a b c 0 w 0 = -(a * b ^ 4 * c * w ^ 6 * (b - a) * (c - b)) := by unfold legB off en mo; ring
  have hA : legA a b c 0 w 0 ≠ 0 := by rw [eA]; positivity
  have hB : legB a b c 0 w 0 ≠ 0 := by rw [eB, ← eA]; exact neg_ne_zero.2 hA
  refine ⟨by rw [eA, eB]; ring, hA, ?_⟩
  rw [freyC, if_neg hA, if_neg hB, eA, rate]
  field_simp
  ring

/-- **A steady spin about the first axis is the node `B = 0`.** -/
theorem node_first (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0) (hab : b ≠ a) (hca : c ≠ a) :
    legB a b c w 0 0 = 0 ∧ legA a b c w 0 0 ≠ 0 ∧
      freyC (legA a b c w 0 0) (legB a b c w 0 0) = (a ^ 2 * b * c * w ^ 2) ^ 2 * rate a b c w := by
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hca
  have eA : legA a b c w 0 0 = a ^ 4 * b * c * w ^ 6 * (b - a) * (c - a) := by unfold legA off en mo; ring
  have eB : legB a b c w 0 0 = 0 := by unfold legB off en mo; ring
  have hA : legA a b c w 0 0 ≠ 0 := by rw [eA]; positivity
  refine ⟨eB, hA, ?_⟩
  rw [freyC, if_neg hA, if_pos eB, eA, rate]
  field_simp
  ring

/-- **A steady spin about the last axis is the node `A = 0`.** -/
theorem node_last (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0) (hcb : c ≠ b) (hca : c ≠ a) :
    legA a b c 0 0 w = 0 ∧ legB a b c 0 0 w ≠ 0 ∧
      freyC (legA a b c 0 0 w) (legB a b c 0 0 w) = (a * b * c ^ 2 * w ^ 2) ^ 2 * rate c a b w := by
  have h1 := sub_ne_zero.2 hcb
  have h2 := sub_ne_zero.2 hca
  have eA : legA a b c 0 0 w = 0 := by unfold legA off en mo; ring
  have eB : legB a b c 0 0 w = -(a * b * c ^ 4 * w ^ 6 * (c - b) * (c - a)) := by unfold legB off en mo; ring
  have hB : legB a b c 0 0 w ≠ 0 := by rw [eB]; refine neg_ne_zero.2 ?_; positivity
  refine ⟨eA, hB, ?_⟩
  rw [freyC, if_pos eA, eB, rate]
  field_simp

/-- A square factor does not change whether the node is split. -/
theorem split_iff_rate {u r : K} (hu : u ≠ 0) : IsSquare (u ^ 2 * r) ↔ IsSquare r := RH.FreyCollapse.isSquare_mul_sq_iff hu

end Field

/-! ## 3. Euler's equations -/

/-- Euler's equations of the free top. -/
structure Motion (a b c : ℝ) (x y z : ℝ → ℝ) : Prop where
  first : ∀ t, HasDerivAt x ((b - c) / a * (y t * z t)) t
  second : ∀ t, HasDerivAt y ((c - a) / b * (z t * x t)) t
  third : ∀ t, HasDerivAt z ((a - b) / c * (x t * y t)) t

variable {a b c w : ℝ} {x y z : ℝ → ℝ}

namespace Motion

/-- The axes may be renamed round the circle. -/
theorem cycle (h : Motion a b c x y z) : Motion b c a y z x := ⟨h.second, h.third, h.first⟩

/-- **A half-turn of the body takes a motion to a motion.** -/
theorem half_turn (h : Motion a b c x y z) : Motion a b c x (fun t => -y t) fun t => -z t :=
  ⟨fun t => (h.first t).congr_deriv (by ring), fun t => (h.second t).fun_neg.congr_deriv (by ring), fun t => (h.third t).fun_neg.congr_deriv (by ring)⟩

/-- A motion may be started later. -/
theorem later (h : Motion a b c x y z) (s : ℝ) : Motion a b c (fun t => x (t + s)) (fun t => y (t + s)) fun t => z (t + s) :=
  ⟨fun t => (h.first (t + s)).comp_add_const t s, fun t => (h.second (t + s)).comp_add_const t s, fun t => (h.third (t + s)).comp_add_const t s⟩

theorem en_deriv (h : Motion a b c x y z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (t : ℝ) : HasDerivAt (fun t => en a b c (x t) (y t) (z t)) 0 t := by
  refine ((((h.first t).fun_pow 2).const_mul a).fun_add (((h.second t).fun_pow 2).const_mul b) |>.fun_add (((h.third t).fun_pow 2).const_mul c)).congr_deriv ?_
  field_simp; push_cast; ring

theorem mo_deriv (h : Motion a b c x y z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (t : ℝ) : HasDerivAt (fun t => mo a b c (x t) (y t) (z t)) 0 t := by
  refine ((((h.first t).fun_pow 2).const_mul (a ^ 2)).fun_add (((h.second t).fun_pow 2).const_mul (b ^ 2)) |>.fun_add (((h.third t).fun_pow 2).const_mul (c ^ 2))).congr_deriv ?_
  field_simp; push_cast; ring

/-- The energy is kept. -/
theorem en_const (h : Motion a b c x y z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (s t : ℝ) : en a b c (x s) (y s) (z s) = en a b c (x t) (y t) (z t) :=
  is_const_of_deriv_eq_zero (fun t => (h.en_deriv ha hb hc t).differentiableAt) (fun t => (h.en_deriv ha hb hc t).deriv) s t

/-- The size of the angular momentum is kept. -/
theorem mo_const (h : Motion a b c x y z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (s t : ℝ) : mo a b c (x s) (y s) (z s) = mo a b c (x t) (y t) (z t) :=
  is_const_of_deriv_eq_zero (fun t => (h.mo_deriv ha hb hc t).differentiableAt) (fun t => (h.mo_deriv ha hb hc t).deriv) s t

/-- So the curve is kept: both legs are constant. -/
theorem legs_const (h : Motion a b c x y z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (s t : ℝ) :
    legA a b c (x s) (y s) (z s) = legA a b c (x t) (y t) (z t) ∧ legB a b c (x s) (y s) (z s) = legB a b c (x t) (y t) (z t) := by
  simp only [legA, legB, off, h.en_const ha hb hc s t, h.mo_const ha hb hc s t, and_self]

/-- **The top moves evenly along its curve**: `dx/y` is `2 dt/(abc en)`. -/
theorem moves_evenly (h : Motion a b c x y z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (t : ℝ) (he : en a b c (x t) (y t) (z t) ≠ 0) :
    HasDerivAt (fun t => ptX a b c (x t) (y t) (z t)) (2 / (a * b * c * en a b c (x t) (y t) (z t)) * ptY a b c (x t) (y t) (z t)) t := by
  have e : (fun s => ptX a b c (x s) (y s) (z s)) = fun s => a * b * c * en a b c (x t) (y t) (z t) ^ 2 * (b * (b - a) * (c - b)) * y s ^ 2 := by
    funext s; rw [ptX, h.en_const ha hb hc s t]
  rw [e]
  refine (((h.second t).fun_pow 2).const_mul _).congr_deriv ?_
  rw [ptY]
  field_simp; push_cast; ring

end Motion

/-! ## 4. The wobble -/

/-- The right-hand side of Euler's equations. -/
def euler (a b c : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := ((b - c) / a * (v.2.1 * v.2.2), (c - a) / b * (v.2.2 * v.1), (a - b) / c * (v.1 * v.2.1))

theorem motion_iff : Motion a b c x y z ↔ ∀ t, HasDerivAt (fun t => (x t, y t, z t)) (euler a b c (x t, y t, z t)) t := by
  constructor
  · intro h t; exact (h.first t).prodMk ((h.second t).prodMk (h.third t))
  · intro h
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (h t)
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t (h t)
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t (h t)

/-- Euler's equations near a spin `v`: their derivative in the direction `u`. -/
theorem euler_deriv (v u : ℝ × ℝ × ℝ) : HasDerivAt (fun s : ℝ => euler a b c (v + s • u))
    ((b - c) / a * (v.2.1 * u.2.2 + u.2.1 * v.2.2), (c - a) / b * (v.2.2 * u.1 + u.2.2 * v.1), (a - b) / c * (v.1 * u.2.1 + u.1 * v.2.1)) 0 := by
  have l : ∀ p q : ℝ, HasDerivAt (fun s : ℝ => p + s * q) q 0 := fun p q => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add p
  have m : ∀ k p q p' q' : ℝ, HasDerivAt (fun s : ℝ => k * ((p + s * q) * (p' + s * q'))) (k * (p * q' + q * p')) 0 := fun k p q p' q' =>
    (((l p q).fun_mul (l p' q')).const_mul k).congr_deriv (by ring)
  exact (m _ _ _ _ _).prodMk ((m _ _ _ _ _).prodMk (m _ _ _ _ _))

/-- The linear part at the spin `v`. -/
def lin (a b c : ℝ) (v u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((b - c) / a * (v.2.1 * u.2.2 + u.2.1 * v.2.2), (c - a) / b * (v.2.2 * u.1 + u.2.2 * v.1), (a - b) / c * (v.1 * u.2.1 + u.1 * v.2.1))

/-- **The wobble grows at the rate whose square is `rate`**: at a steady spin about any of the three axes, the linear part applied twice to a sideways change multiplies it by the `rate` of that axis. -/
theorem wobble (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    lin a b c (w, 0, 0) (lin a b c (w, 0, 0) (0, p, q)) = rate a b c w • ((0 : ℝ), p, q) ∧
      lin a b c (0, w, 0) (lin a b c (0, w, 0) (p, 0, q)) = rate b a c w • (p, (0 : ℝ), q) ∧
      lin a b c (0, 0, w) (lin a b c (0, 0, w) (p, q, 0)) = rate c a b w • (p, q, (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [lin, rate, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The middle axis is the unstable one**: for `0 < a < b < c` its rate is positive, the other two are negative. -/
theorem rate_signs (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : w ≠ 0) : rate a b c w < 0 ∧ 0 < rate b a c w ∧ rate c a b w < 0 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hw2 : 0 < w ^ 2 := by positivity
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  refine ⟨?_, ?_, ?_⟩
  · have e : rate a b c w = -((b - a) * (c - a) * w ^ 2 / (b * c)) := by unfold rate; ring
    rw [e]; exact neg_neg_of_pos (by positivity)
  · have e : rate b a c w = (b - a) * (c - b) * w ^ 2 / (a * c) := by unfold rate; ring
    rw [e]; positivity
  · have e : rate c a b w = -((c - a) * (c - b) * w ^ 2 / (a * b)) := by unfold rate; ring
    rw [e]; exact neg_neg_of_pos (by positivity)

/-- **The racket is the split node.** For `0 < a < b < c`: over `ℝ` the curve of the steady spin about the middle axis has two real tangents at its node, and those of the other two axes have none. -/
theorem split_iff_unstable (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : w ≠ 0) :
    ¬ IsSquare (freyC (legA a b c w 0 0) (legB a b c w 0 0)) ∧ IsSquare (freyC (legA a b c 0 w 0) (legB a b c 0 w 0)) ∧
      ¬ IsSquare (freyC (legA a b c 0 0 w) (legB a b c 0 0 w)) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  obtain ⟨h1, h2, h3⟩ := rate_signs ha hab hbc hw
  rw [(node_first ha.ne' hb.ne' hc.ne' hw hab.ne' (hab.trans hbc).ne').2.2, (node_mid ha.ne' hb.ne' hc.ne' hw hab.ne' hbc.ne').2.2,
    (node_last ha.ne' hb.ne' hc.ne' hw hbc.ne' (hab.trans hbc).ne').2.2, split_iff_rate (by positivity), split_iff_rate (by positivity),
    split_iff_rate (by positivity)]
  exact ⟨fun h => absurd h.nonneg (not_le.2 h1), (Real.isSquare_iff).2 h2.le, fun h => absurd h.nonneg (not_le.2 h3)⟩

/-- **A body that is round about its spin axis has no racket**: with the other two moments equal the rate is never positive. -/
theorem round_never (m p : ℝ) : rate m p p w ≤ 0 := by
  have e : rate m p p w = -((m - p) ^ 2 * w ^ 2 / (p * p)) := by unfold rate; ring
  rw [e]; exact neg_nonpos.2 (div_nonneg (by positivity) (mul_self_nonneg p))

end RH.SpinningTop
