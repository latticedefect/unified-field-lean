import Vendor.Whole.Dec14.Turyn.Turyn
import Vendor.Whole.Dec14.TwistLadder.TwistLadder

/-!
# One inversion: the Golay twist is inversion in `𝔽₈`, and its code transform is a Kloosterman sum

`RH.Turyn` has the twist as a table `inv8` on the 8 points of the cube, with the product `pmul`; `RH.TwistLadder` has
`𝔽₈ = F8` as bit vectors with a field structure and the Kloosterman sums `kloosterman 3`. Reading a point of the cube as
the element of `F8` with the same bits (`toF8`):

* `toF8_mul`, `toF8_inv`, `toF8_bijective`: `toF8` carries `pmul` to the product and `inv8` to the inverse, and is a
  bijection. So `inv8` is field inversion in `F8`.
* `walshZ_inv8_eq_kloosterman`: for `u ≠ 0`, the Walsh coefficient `walshZ inv8 u v` of the twist is the Kloosterman sum
  `K(d(u) d(v))`, with `d = traceDual` the relabelling that turns the dot product of bits into the trace form.
* `twist_row_spectrum`: every row `u ≠ 0` of the twist takes the value `−4` once, `0` four times and `4` three times,
  the same counts as the Kloosterman sums over `F8`.

On the proof path: the twist that makes the Golay code out of three Hamming codes is the same inversion whose code
transform is a Frobenius trace, so the square-root size of the twist is Hasse's bound for a curve.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.Turyn RH.TwistLadder Finset

/-! ## The 8 points of the cube are `𝔽₈`, bit for bit -/

/-- A point of the cube as the element of `F8` with the same bits. -/
def toF8 (x : Fin 8) : F8 := ⟨x.val, lt_of_lt_of_eq x.isLt (by norm_num)⟩

theorem toF8_zero : toF8 0 = 0 := BinField.ext rfl

theorem toF8_injective : Function.Injective toF8 := fun _ _ h => Fin.ext (congrArg BinField.val h)

theorem toF8_surjective : Function.Surjective toF8 := fun y =>
  ⟨⟨y.val, lt_of_lt_of_eq y.isLt (by norm_num)⟩, BinField.ext rfl⟩

/-- `toF8` is a bijection of the cube's 8 points with `F8`. -/
theorem toF8_bijective : Function.Bijective toF8 := ⟨toF8_injective, toF8_surjective⟩

/-- The powers of `α` in the cube's table are the powers of `α` in `F8`. -/
theorem toF8_expPt : ∀ i : Fin 7, toF8 (expPt i) = (BinField.ex i.val : F8) := by
  intro i
  apply BinField.ext
  revert i
  decide +kernel

theorem pmul_zero_left : ∀ y : Fin 8, pmul 0 y = 0 := by decide +kernel

theorem pmul_zero_right : ∀ x : Fin 8, pmul x 0 = 0 := by decide +kernel

theorem pmul_expPt : ∀ i j : Fin 7, pmul (expPt i) (expPt j) = expPt (i + j) := by decide +kernel

theorem toF8_inv_expPt : ∀ i : Fin 7, toF8 (inv8 (expPt i)) = (BinField.ex (2 ^ 3 - 1 - i.val) : F8) := by
  intro i
  apply BinField.ext
  revert i
  decide +kernel

/-- **`toF8` carries the cube's product to the product of `F8`.** -/
theorem toF8_mul (x y : Fin 8) : toF8 (pmul x y) = toF8 x * toF8 y := by
  by_cases hx : x = 0
  · subst hx
    rw [pmul_zero_left, toF8_zero, zero_mul]
  by_cases hy : y = 0
  · subst hy
    rw [pmul_zero_right, toF8_zero, mul_zero]
  obtain ⟨i, rfl⟩ : ∃ i, x = expPt i := ⟨logPt x, (expPt_logPt x hx).symm⟩
  obtain ⟨j, rfl⟩ : ∃ j, y = expPt j := ⟨logPt y, (expPt_logPt y hy).symm⟩
  rw [pmul_expPt]
  simp only [toF8_expPt]
  rw [BinField.ex_mul, Fin.val_add]
  exact BinField.ex_mod _

/-- **The twist is field inversion in `F8`**: `toF8 (inv8 x) = (toF8 x)⁻¹`, with `0 ↦ 0`. It identifies the relabelling
that makes the Golay code with the inversion whose Walsh transform the twist ladder computes. -/
theorem toF8_inv (x : Fin 8) : toF8 (inv8 x) = (toF8 x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    rw [inv8_zero, toF8_zero, inv_zero]
  obtain ⟨i, rfl⟩ : ∃ i, x = expPt i := ⟨logPt x, (expPt_logPt x hx).symm⟩
  rw [toF8_inv_expPt, toF8_expPt, BinField.ex_inv (lt_of_lt_of_eq i.isLt (by norm_num))]

/-! ## The twist's Walsh coefficients are Kloosterman sums -/

/-- The trace-dual relabelling of the cube: it exchanges the bits 1 and 2. With it the dot product of bits `a · x` is
the trace of the product `d(a) x` in `F8`. -/
def traceDual : Fin 8 → Fin 8 := ![0, 1, 4, 5, 2, 3, 6, 7]

/-- The sign of bit 0 of a point of the cube. -/
def sgn0 (z : Fin 8) : ℤ := if z.val.testBit 0 then -1 else 1

theorem chiZ_eq_sgn0 : ∀ a x : Fin 8, chiZ a x = sgn0 (pmul (traceDual a) x) := by decide +kernel

theorem chiZ_comm : ∀ a x : Fin 8, chiZ a x = chiZ x a := by decide +kernel

theorem traceDual_ne_zero : ∀ u : Fin 8, u ≠ 0 → traceDual u ≠ 0 := by decide

/-- The sign of bit 0 is the trace character of `F8`. -/
theorem sgn0_eq_chi (z : Fin 8) : sgn0 z = chi 3 (toF8 z) := by
  rw [BinField.chi_eq trace3]
  rfl

/-- **The twist's Walsh coefficient is a Kloosterman sum.** For `u ≠ 0`, `walshZ inv8 u v = K(d(u) d(v))` over `F8`,
`d = traceDual`. It joins the values `0, ±4` of the Golay twist to the Kloosterman sums, which count the points of the
curves `y² + xy = x³ + a`. -/
theorem walshZ_inv8_eq_kloosterman (u v : Fin 8) (hu : u ≠ 0) :
    walshZ inv8 u v = kloosterman 3 (toF8 (traceDual u) * toF8 (traceDual v)) := by
  have hF : Fintype.card F8 = 2 ^ 3 := BinField.card_eq
  have hne : toF8 (traceDual u) ≠ 0 := fun h =>
    traceDual_ne_zero u hu (toF8_injective (h.trans toF8_zero.symm))
  rw [← walsh_eq_kloosterman hne]
  unfold walshZ RH.TwistLadder.walsh
  rw [show (∑ x : F8, chi 3 (toF8 (traceDual u) * x⁻¹ + toF8 (traceDual v) * x)) =
      ∑ x : Fin 8, chi 3 (toF8 (traceDual u) * (toF8 x)⁻¹ + toF8 (traceDual v) * toF8 x) from
    (toF8_bijective.sum_comp fun y : F8 => chi 3 (toF8 (traceDual u) * y⁻¹ + toF8 (traceDual v) * y)).symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chi_add hF, chiZ_eq_sgn0 u (inv8 x), chiZ_comm x v, chiZ_eq_sgn0 v x]
  simp only [sgn0_eq_chi, toF8_mul, toF8_inv]

/-- Every row `u ≠ 0` of the twist takes `−4` once, `0` four times and `4` three times. -/
theorem twist_row_counts : ∀ u : Fin 8, u ≠ 0 →
    (univ.filter fun v : Fin 8 => walshZ inv8 u v = -4).card = 1 ∧
      (univ.filter fun v : Fin 8 => walshZ inv8 u v = 0).card = 4 ∧
      (univ.filter fun v : Fin 8 => walshZ inv8 u v = 4).card = 3 := by
  decide +kernel

/-- **Each row of the twist has the Kloosterman spectrum of `F8`**: for `c ∈ {−4, 0, 4}` the number of `v` with
`walshZ inv8 u v = c` is the number of `a ∈ F8` with `K(a) = c`. -/
theorem twist_row_spectrum (u : Fin 8) (hu : u ≠ 0) (c : ℤ) (hc : c = -4 ∨ c = 0 ∨ c = 4) :
    (univ.filter fun v : Fin 8 => walshZ inv8 u v = c).card =
      (univ.filter fun a : F8 => kloosterman 3 a = c).card := by
  obtain ⟨h1, h2, h3⟩ := twist_row_counts u hu
  have hs := spectrum_3.2
  rcases hc with rfl | rfl | rfl
  · rw [h1]
    exact (hs (-4, 1) (by simp)).symm
  · rw [h2]
    exact (hs (0, 4) (by simp)).symm
  · rw [h3]
    exact (hs (4, 3) (by simp)).symm

theorem toF8_traceDual_ne_zero (u : Fin 8) (hu : u ≠ 0) : toF8 (traceDual u) ≠ 0 := fun h =>
  traceDual_ne_zero u hu (toF8_injective (h.trans toF8_zero.symm))

/-- **The Golay twist counts the points of a curve.** For `u ≠ 0`, with `a = d(u) d(v)` in `F8`, the number of points of
`y² + xy = x³ + a` over `F8`, the point at infinity included, is `8 + walshZ inv8 u v`. So each Walsh coefficient of the
twist is minus the trace of Frobenius of a curve, shifted by one. -/
theorem golay_twist_counts_points (u v : Fin 8) (hu : u ≠ 0) :
    ((curveAffine (toF8 (traceDual u) * toF8 (traceDual v))).card + 1 : ℤ) = 2 ^ 3 + walshZ inv8 u v := by
  rw [walshZ_inv8_eq_kloosterman u v hu]
  exact curve_count (n := 3) BinField.card_eq (by norm_num) _

/-- **Hasse's bound for the Golay twist**: for `u ≠ 0`, `(walshZ inv8 u v − 1)² ≤ 4 · 2³`. It is the square-root size
of the twist, as the bound on the trace of Frobenius of the curve it counts. -/
theorem golay_twist_hasse (u v : Fin 8) (hu : u ≠ 0) : (walshZ inv8 u v - 1) ^ 2 ≤ 4 * 2 ^ 3 := by
  have hne := toF8_traceDual_ne_zero u hu
  rw [walshZ_inv8_eq_kloosterman u v hu, ← walsh_eq_kloosterman hne]
  exact weil_3_to_8.1 _ _ hne

/-- **The twist is inversion in `F8` and its transform is Kloosterman.** `toF8` is a bijection carrying `pmul` to the
product and `inv8` to the inverse, and for `u ≠ 0` every Walsh coefficient of the twist is a Kloosterman sum over `F8`. -/
theorem twist_is_kloosterman :
    Function.Bijective toF8 ∧ (∀ x y : Fin 8, toF8 (pmul x y) = toF8 x * toF8 y) ∧
      (∀ x : Fin 8, toF8 (inv8 x) = (toF8 x)⁻¹) ∧
      ∀ u v : Fin 8, u ≠ 0 → walshZ inv8 u v = kloosterman 3 (toF8 (traceDual u) * toF8 (traceDual v)) :=
  ⟨toF8_bijective, toF8_mul, toF8_inv, walshZ_inv8_eq_kloosterman⟩

end RH.InversionPath
