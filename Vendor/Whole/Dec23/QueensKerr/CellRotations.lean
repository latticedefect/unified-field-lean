import Vendor.Whole.Dec23.QueensKerr.HorizonMap
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Nov17.YmGapNewer.GoldenTree

/-!
# The rotations of the cell's triangle, and the gap

The horizon map of the eight-dimensional cell has the triangle `(2, 5, 6)`, and its quaternion algebra over `ℚ(√5)` is `(φ − 3, 3φ)`
(`HorizonMap.lean`). Here are its rotations, as explicit elements of `ℍ[K, t − 3, 3t]` for any field `K` of characteristic zero and any
`t` with `t² = t + 1`, both places of the golden field at once:

`g = (t + i)/2`, `h = 3/2 + ((9t + 3)/10) i + ((t + 2)/5) k`, `c = h − 1`, `g' = t/2 + ((6t + 7)/10) i + ½ j + ((3t + 1)/10) k`.

* **The triangle `(2, 5, 6)`** (`cell_triangle`): `g⁵ = −1`, `h⁶ = −27`, `(gh)² = −3`, so `g`, `h`, `gh` turn by orders `5`, `6`, `2`
  modulo scalars. Their norms are `1`, `3`, `3` (`nrd_g`, `nrd_h`, `nrd_gh`).
* **Its norm-one part `(3, 5, 5)`** (`norm_one_triangle`): `c³ = −1`, `g'⁵ = −1`, `g g' c = −1`, with `h g = g' h`
  (`conj`): `g'` is `g` turned by `h`.
* **An order** (`g_sq`, `h_sq'`, `hg`): `1, g, h, gh` multiply among themselves with coefficients in `ℤ[t]`.
* **The angles at the real place `t = φ`** (`rotation_angles`): an element of norm `n` and trace `2√n cos θ` turns by `θ`; `g`, `h`, `gh`
  turn by `π/5`, `π/6`, `π/2`, the angles of the triangle.
* **The gap** (`h_gap`, `g_lag`): in `RH.BoostRotation` the vacuum of a step of degree `q + 1` is the boost `2√q cosh η`, matter is the
  rotation `2√q cos θ`, and the gap is the lag between them. The order-6 rotation `h` is matter at `q = 3` with `θ = π/6`: its lag behind
  the vacuum is `4 − 3 = 2√3 (cosh η₃ − cos(π/6)) = 1`, above the floor `(√3 − 1)²`, and it decays per step by
  `cos(π/6)/cosh η₃ = 3/4`. The order-5 rotation `g` has norm `1`: its lag behind `2` is `2 − φ = φ⁻²`, the Yang–Mills deficit of
  `YangMills.GoldenTree.goldenWeight`.

Proved here: the relations, norms, traces and angles. Not proved: that `g` and `h` generate a discrete group of the upper half-plane with
exactly these relations, the triangle group (Poincaré's polygon theorem), and that its algebra is `(φ − 3, 3φ)` (Takeuchi 1977).

On the proof path: the rotations of the cell (`HorizonMap.lean`) as matter in the boost–rotation picture of the gap (`RH.BoostRotation`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Quaternion Real

variable {K : Type*} [Field K] [CharZero K] (t : K)

/-! ## The elements -/

/-- The order-5 rotation `(t + i)/2`. -/
def g : ℍ[K, t - 3, 3 * t] := ⟨t / 2, 1 / 2, 0, 0⟩

/-- The order-6 rotation `3/2 + ((9t + 3)/10) i + ((t + 2)/5) k`. -/
def h : ℍ[K, t - 3, 3 * t] := ⟨3 / 2, (9 * t + 3) / 10, 0, (t + 2) / 5⟩

/-- `c = h − 1`, of norm one and order 3. -/
def c : ℍ[K, t - 3, 3 * t] := ⟨1 / 2, (9 * t + 3) / 10, 0, (t + 2) / 5⟩

/-- `g' = h g h⁻¹`, the second order-5 rotation of norm one. -/
def gp : ℍ[K, t - 3, 3 * t] := ⟨t / 2, (6 * t + 7) / 10, 1 / 2, (3 * t + 1) / 10⟩

variable {t}

theorem c_eq : c t = h t - 1 := by ext <;> simp [c, h] <;> ring

/-! ## The relations, component by component -/

theorem g_sq (ht : t ^ 2 = t + 1) : g t * g t = t • g t - 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (-1/4) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

theorem c_sq (ht : t ^ 2 = t + 1) : c t * c t = c t - 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (-3/25*t ^ 2 + 57/100*t - 12/25) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

theorem h_sq (ht : t ^ 2 = t + 1) : h t * h t = (3 : K) • c t := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (-3/25*t ^ 2 + 57/100*t - 12/25) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

theorem gh_sq (ht : t ^ 2 = t + 1) : (g t * h t) * (g t * h t) = (-3 : K) • 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (-3/100*t ^ 4 + 69/400*t ^ 3 + 21/400*t ^ 2 + 57/400*t - 303/200) * ht
  · simp [g, h, c, gp] <;> linear_combination (81/200*t ^ 2 + 27/200*t + 27/40) * ht
  · simp [g, h, c, gp] <;> linear_combination (9/100*t ^ 2 - 9/100*t - 27/50) * ht
  · simp [g, h, c, gp] <;> linear_combination (9/100*t ^ 2 + 9/50*t) * ht

theorem gp_sq (ht : t ^ 2 = t + 1) : gp t * gp t = t • gp t - 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (-27/100*t ^ 2 + 18/25*t + 47/100) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

/-- **`g'` is `g` turned by `h`.** -/
theorem conj (ht : t ^ 2 = t + 1) : h t * g t = gp t * h t := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (9/50*t ^ 2 - 12/25*t - 9/50) * ht
  · simp [g, h, c, gp] <;> linear_combination (3/10) * ht
  · simp [g, h, c, gp] <;> linear_combination (3/20*t - 3/5) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

/-- **The norm-one triangle relation** `g g' c = −1`. -/
theorem triangle (ht : t ^ 2 = t + 1) : g t * gp t * c t = -1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (-9/100*t ^ 3 + 6/25*t ^ 2 + 39/100*t - 19/40) * ht
  · simp [g, h, c, gp] <;> linear_combination (-9/100*t ^ 2 + 63/200*t + 63/200) * ht
  · simp [g, h, c, gp] <;> linear_combination (-3/40*t ^ 2 + 3/10*t - 3/20) * ht
  · simp [g, h, c, gp] <;> linear_combination (-1/40*t + 1/4) * ht

/-- **The order closes**: `h g = t h + 3 g − 3t − g h`, so with `g² = t g − 1` and `h² = 3h − 3` the span of `1, g, h, gh` is a ring. -/
theorem hg (ht : t ^ 2 = t + 1) : h t * g t = t • h t + (3 : K) • g t - (3 * t) • 1 - g t * h t := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (9/10) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

theorem h_sq' (ht : t ^ 2 = t + 1) : h t * h t = (3 : K) • h t - (3 : K) • 1 := by
  rw [h_sq ht, c_eq, smul_sub]

theorem nrd_g (ht : t ^ 2 = t + 1) : star (g t) * g t = 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (1/4) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

theorem nrd_h (ht : t ^ 2 = t + 1) : star (h t) * h t = (3 : K) • 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (3/25*t ^ 2 - 57/100*t + 12/25) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

theorem nrd_c (ht : t ^ 2 = t + 1) : star (c t) * c t = 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (3/25*t ^ 2 - 57/100*t + 12/25) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

theorem nrd_gp (ht : t ^ 2 = t + 1) : star (gp t) * gp t = 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (27/100*t ^ 2 - 18/25*t - 47/100) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

theorem nrd_gh (ht : t ^ 2 = t + 1) : star (g t * h t) * (g t * h t) = (3 : K) • 1 := by
  ext
  · simp [g, h, c, gp] <;> linear_combination (3/100*t ^ 4 - 69/400*t ^ 3 + 141/400*t ^ 2 - 219/400*t + 111/100) * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht
  · simp [g, h, c, gp] <;> linear_combination 0 * ht

/-! ## The orders -/

/-- In any algebra, a root of `x² = s x − 1` with `s² = s + 1` has `x⁵ = −1`: it turns by a fifth of a half-turn. -/
theorem pow_five_of_sq {A : Type*} [Ring A] [Algebra K A] {x : A} {s : K} (hs : s ^ 2 = s + 1) (hx : x * x = s • x - 1) :
    x ^ 5 = -1 := by
  have e3 : x ^ 3 = s • x - s • 1 := by
    rw [pow_succ, pow_two, hx, sub_mul, smul_mul_assoc, hx, one_mul, smul_sub, smul_smul, ← sq, hs, add_smul, one_smul]
    abel
  have e4 : x ^ 4 = x - s • 1 := by
    rw [pow_succ, e3, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hx, smul_sub, smul_smul, ← sq, hs, add_smul, one_smul]
    abel
  rw [pow_succ, e4, sub_mul, smul_mul_assoc, one_mul, hx]
  abel

theorem c_pow_three (ht : t ^ 2 = t + 1) : c t ^ 3 = -1 := by
  rw [pow_succ, pow_two, mul_assoc, c_sq ht, mul_sub, mul_one, c_sq ht]
  abel

/-- **The triangle `(2, 5, 6)`**: `g⁵ = −1`, `h⁶ = −27`, `(gh)² = −3`. -/
theorem cell_triangle (ht : t ^ 2 = t + 1) :
    g t ^ 5 = -1 ∧ h t ^ 6 = (-27 : K) • 1 ∧ (g t * h t) ^ 2 = (-3 : K) • 1 := by
  refine ⟨pow_five_of_sq ht (g_sq ht), ?_, by rw [pow_two, gh_sq ht]⟩
  rw [show 6 = 2 * 3 by rfl, pow_mul, pow_two, h_sq ht, smul_pow, c_pow_three ht, smul_neg]
  norm_num

/-- **Its norm-one part `(3, 5, 5)`**: `c³ = −1`, `g⁵ = g'⁵ = −1` and `g g' c = −1`. -/
theorem norm_one_triangle (ht : t ^ 2 = t + 1) :
    c t ^ 3 = -1 ∧ g t ^ 5 = -1 ∧ gp t ^ 5 = -1 ∧ g t * gp t * c t = -1 :=
  ⟨c_pow_three ht, pow_five_of_sq ht (g_sq ht), pow_five_of_sq ht (gp_sq ht), triangle ht⟩

/-! ## The angles at the real place -/

theorem cos_pi_div_five' : cos (π / 5) = goldenRatio / 2 := by
  rw [cos_pi_div_five, goldenRatio]; ring

/-- **The angles of the triangle**: at `t = φ`, with trace `2 re` and norm `1`, `3`, `3`, the rotations `g`, `h`, `gh` turn by `π/5`, `π/6`,
`π/2`. -/
theorem rotation_angles :
    2 * (g goldenRatio).re = 2 * √1 * cos (π / 5) ∧ 2 * (h goldenRatio).re = 2 * √3 * cos (π / 6) ∧
      2 * (g goldenRatio * h goldenRatio).re = 2 * √3 * cos (π / 2) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨by rw [Real.sqrt_one, cos_pi_div_five']; simp [g], ?_, ?_⟩
  · rw [cos_pi_div_six]; simp [h]; linarith
  · rw [cos_pi_div_two]; simp [g, h, goldenRatio]; linear_combination (9 / 80 : ℝ) * h5

/-! ## The gap -/

/-- **The order-6 rotation is matter at `q = 3`**: its lag behind the vacuum `4 = 2√3 cosh η₃` is `2√3 (cosh η₃ − cos(π/6)) = 1`, above the
floor `(√3 − 1)²`, and it decays per step by `cos(π/6)/cosh η₃ = 3/4`. -/
theorem h_gap :
    (3 + 1) - 2 * (h goldenRatio).re = 2 * √3 * (cosh (RH.BoostRotation.rapidity 3) - cos (π / 6)) ∧
      (3 + 1) - 2 * (h goldenRatio).re = 1 ∧ (√3 - 1) ^ 2 ≤ (3 + 1) - 2 * (h goldenRatio).re ∧
      2 * (h goldenRatio).re / (3 + 1) = cos (π / 6) / cosh (RH.BoostRotation.rapidity 3) ∧
      cos (π / 6) / cosh (RH.BoostRotation.rapidity 3) = 3 / 4 := by
  have e := rotation_angles.2.1
  have hr : 2 * (h goldenRatio).re = 3 := by simp [h]; norm_num
  have hq : (0 : ℝ) < 3 := by norm_num
  refine ⟨by rw [e]; exact RH.BoostRotation.gap_eq hq _, by rw [hr]; norm_num,
    RH.BoostRotation.gap_ge hq (by rw [e]; nlinarith [cos_le_one (π / 6), Real.sqrt_nonneg 3]),
    by rw [e]; exact RH.BoostRotation.decay_ratio hq _, ?_⟩
  rw [← RH.BoostRotation.decay_ratio hq, ← e, hr]; norm_num

/-- **The order-5 rotation's lag is the Yang–Mills deficit**: `g` has norm `1`, and its lag `2 − φ` behind `2` is `2 (1 − cos(π/5))`,
which is `φ⁻²`, `YangMills.GoldenTree.goldenWeight`. -/
theorem g_lag :
    2 - 2 * (g goldenRatio).re = 2 * (1 - cos (π / 5)) ∧ 2 - 2 * (g goldenRatio).re = YangMills.GoldenTree.goldenWeight := by
  have e : 2 * (g goldenRatio).re = goldenRatio := by simp [g]; ring
  refine ⟨by rw [e, cos_pi_div_five']; ring, ?_⟩
  rw [e, YangMills.GoldenTree.goldenWeight_eq, goldenRatio_sq]; ring

end RH.QueensKerr
