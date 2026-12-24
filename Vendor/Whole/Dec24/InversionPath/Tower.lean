import Vendor.Whole.Dec24.InversionPath.Degree25
import Vendor.Whole.Dec24.InversionPath.Nodes
import Vendor.Whole.Nov21.IcosianTower.IcosianTower

/-!
# The fivefold block glued to itself: the tower `5, 25, 125, …`

The polynomial `1 − X^(5^(n+1))` is `1 − X^(5^n)` times the fivefold block `Y⁴ + Y³ + Y² + Y + 1` at `Y = X^(5^n)`
(`layer_factor`): each level is the level below glued to five copies of itself by a fifth root. The degree-25
function's generic local factor is the level `5²` (`selberg_factor_layer`). At every level the `5^n`-th power of a
primitive root is a fifth root of unity, and its fold is a root of `λ² + λ − 1` (`golden_pair_every_layer`): the golden
pair is at the bottom of every level.

The tree's `RH.IcosianTower` is the same tower as fields, the cyclotomic `ℤ₅`-tower of the icosians.
`frobenius_two_order` reads its `two_order`: on the level of degree `5^n` the Frobenius of `2` has order `5^n`. For
`n = 2` that is a cycle of 25 steps, whose Euler factor is `1 − X²⁵`.

`tower_blocks` counts the blocks, `5^(n+1) = 1 + 4(1 + 5 + … + 5^n)`: one fixed direction and `1, 6, 31, …` fivefold
blocks. `E8` is two blocks (`e8_two_copies_of_phi5`) and is carried onto itself by the golden operator `C⁶ + C²⁴`
(`e8_inflation`). `fractal_tower` states these together.

On the proof path: it says that the degree-25 local factor, the `E8` fold and the icosian tower are one block repeated
at every scale, and that what the degree-25 function changes is which primes run the full cycle.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.Connect.E8Arithmetic Matrix

/-- **Each level is the level below times the fivefold block in its top power**:
`1 − X^(5^(n+1)) = (1 − X^(5^n)) (Y⁴ + Y³ + Y² + Y + 1)` with `Y = X^(5^n)`. -/
theorem layer_factor (n : ℕ) (X : ℂ) :
    1 - X ^ 5 ^ (n + 1) =
      (1 - X ^ 5 ^ n) * ((X ^ 5 ^ n) ^ 4 + (X ^ 5 ^ n) ^ 3 + (X ^ 5 ^ n) ^ 2 + X ^ 5 ^ n + 1) := by
  rw [pow_succ, pow_mul]
  ring

/-- **The degree-25 local factor is the second level**: `P 0 X = (1 − X) (X⁴ + X³ + X² + X + 1) (Y⁴ + Y³ + Y² + Y + 1)`
with `Y = X⁵`: the fixed direction, one fivefold block, and five more glued by a fifth root. -/
theorem selberg_factor_layer (X : ℂ) :
    SelbergZeros.P 0 X = (1 - X) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) *
      ((X ^ 5) ^ 4 + (X ^ 5) ^ 3 + (X ^ 5) ^ 2 + X ^ 5 + 1) := by
  rw [SelbergZeros.P_zero]
  ring

/-- **The golden pair is at the bottom of every level.** For a primitive `5^(n+1)`-th root of unity `ζ`: it is a root
of `1 − X^(5^(n+1))`; `Y = ζ^(5^n)` satisfies `Y⁴ + Y³ + Y² + Y + 1 = 0`; and `λ = Y + Y⁴` satisfies `λ² + λ − 1 = 0`. -/
theorem golden_pair_every_layer {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) :
    1 - ζ ^ 5 ^ (n + 1) = 0 ∧
      (ζ ^ 5 ^ n) ^ 4 + (ζ ^ 5 ^ n) ^ 3 + (ζ ^ 5 ^ n) ^ 2 + ζ ^ 5 ^ n + 1 = 0 ∧
      (ζ ^ 5 ^ n + (ζ ^ 5 ^ n) ^ 4) * (ζ ^ 5 ^ n + (ζ ^ 5 ^ n) ^ 4) + (ζ ^ 5 ^ n + (ζ ^ 5 ^ n) ^ 4) - 1 = 0 := by
  have h5 : IsPrimitiveRoot (ζ ^ 5 ^ n) 5 := hζ.pow (by positivity) (pow_succ 5 n)
  have hY := h5.pow_eq_one
  have hne := h5.ne_one (by norm_num)
  have hΦ : (ζ ^ 5 ^ n) ^ 4 + (ζ ^ 5 ^ n) ^ 3 + (ζ ^ 5 ^ n) ^ 2 + ζ ^ 5 ^ n + 1 = 0 := by
    have hmul : (ζ ^ 5 ^ n - 1) *
        ((ζ ^ 5 ^ n) ^ 4 + (ζ ^ 5 ^ n) ^ 3 + (ζ ^ 5 ^ n) ^ 2 + ζ ^ 5 ^ n + 1) = 0 := by
      linear_combination hY
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hne)
  exact ⟨by rw [hζ.pow_eq_one, sub_self], hΦ, (fold_of_golden_root hΦ).2.1⟩

/-- **The Frobenius of `2` runs the full cycle at every level**: `2^(4k) = 1` modulo `5^(n+1)` exactly when
`5^n ∣ k`. On the level of degree `5^n` of the cyclotomic `ℤ₅`-tower the class of `2` has order `5^n`; at `n = 2` it is a
cycle of 25 steps. -/
theorem frobenius_two_order (n k : ℕ) : (2 : ZMod (5 ^ (n + 1))) ^ (4 * k) = 1 ↔ 5 ^ n ∣ k := by
  rw [← orderOf_dvd_iff_pow_eq_one, RH.IcosianTower.two_order n]
  exact Nat.mul_dvd_mul_iff_left (by norm_num)

/-- **The blocks of a level**: `5^(n+1) = 1 + 4 (1 + 5 + … + 5^n)`: one fixed direction and `1 + 5 + … + 5^n`
fivefold blocks of rank four. At `n = 1` that is six blocks, rank 24. -/
theorem tower_blocks (n : ℕ) : 5 ^ (n + 1) = 1 + 4 * ∑ i ∈ Finset.range (n + 1), 5 ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ 5 (n + 1), Finset.sum_range_succ]
    omega

/-- The second level has six blocks, the count of three copies of `E8` at two blocks each. -/
theorem six_blocks : (∑ i ∈ Finset.range 2, 5 ^ i) = 6 ∧ 6 * 4 = 3 * 8 ∧ 25 = 1 + 6 * 4 := by decide

/-- **`E8` is carried onto itself by the golden operator**: `G (G + 1) = 1` for `G = C⁶ + C²⁴`, so `G` is invertible
over the integers. It scales one four-space by `1/φ` and the other by `−φ`: the lattice is its own image at the golden
scale. -/
theorem e8_inflation : goldE8 * (goldE8 + 1) = 1 ∧ (goldE8 + 1) * goldE8 = 1 := by decide +kernel

/-- **The tower.** Each level's polynomial is the level below times the fivefold block in its top power; the
degree-25 local factor is the second level; the golden pair is at the bottom of every level; the Frobenius of `2` has
order `5^n` on the level of degree `5^n`; in the icosian tower the next layer is the fifth rung of the one below; a
level has `1 + 5 + … + 5^n` blocks and a fixed direction; `E8` is two blocks and is carried onto itself by the golden
operator. -/
theorem fractal_tower :
    type_of% (layer_factor) ∧ type_of% (selberg_factor_layer) ∧ type_of% (@golden_pair_every_layer) ∧
    type_of% (frobenius_two_order) ∧ type_of% (@RH.IcosianTower.towerRung_succ) ∧ type_of% (tower_blocks) ∧
    type_of% (six_blocks) ∧ type_of% (e8_two_copies_of_phi5) ∧ type_of% (e8_inflation) :=
  ⟨layer_factor, selberg_factor_layer, @golden_pair_every_layer, frobenius_two_order,
    @RH.IcosianTower.towerRung_succ, tower_blocks, six_blocks, e8_two_copies_of_phi5, e8_inflation⟩

end RH.InversionPath
