import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Nov01.E8Arithmetic
import Vendor.Whole.Oct30.Lucas
import Vendor.Whole.Dec14.LeechLattice.LeechLattice
import Vendor.Whole.Dec27.DoublingLadder.Ladder
import Vendor.Whole.Dec30.ThesisCh7.GoldenAngles
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Tom's thesis Lean for chapter 4, second set, joined to the tree

From `intake/raw/thesis_lean_framework/Framework` (there `native_decide` or `by sage`), under his names, grounded in the
tree:

* **`Brandt/HeckeMultiplicativity167`.** His matrices `B4_167 … B35_167` (Sage's `BrandtModule(167).hecke_matrix(n)`),
  with `T₁₅ = T₃T₅`, `T₁₄ = T₂T₇`, `T₂₁ = T₃T₇`, `T₃₅ = T₅T₇`, `T₂² = T₄ + 2`, `T₃² = T₉ + 3`, commutation and Eichler
  regularity; his `B5_167`, `B7_167` are the tree's (`ThesisCh7.B5_167`, `B7_167`, `brandt167q5`, `q7`: `hecke_same`), so
  the composite steps act on the golden plane by the products of the table's entries (`golden_composites`: `a₁₅ = a₃a₅`,
  `a₄ = a₂² − 2`, `a₉ = a₃² − 3`).
* **`Cascade/LaminatedLadder`, `LeechKissing`.** The ladder `196560, 4320, 240, 24` is the tree's: the Leech minimal shell
  (`leechMin_ncard`), the Barnes–Wall and E₈ shells and `D₄` (`DoublingLadder.doubling_ladder`) (`ladder_grounded`).
* **`Substrate/E8CoxeterExponents`, `Cascade/E8H4GoldenFold`.** The E₈ exponents are the `m < 30` prime to `30`
  (`exponents_are_units`), the eigenvalue angles `2πm/30` of the tree's Coxeter element, whose characteristic polynomial
  is `Φ₃₀` (`exponents_coxeter`); the H₄ fold is `Cascade.h4_exponents`.
* **`Substrate/LucasFibonacciFramework`.** His `fib` is Mathlib's `Nat.fib` and his `lucas` the tree's (`fib_eq`,
  `lucas_eq`); `L₅ = 11 = h(−167)` (`lucas_5_class_number`).
* **`Substrate/FCCCuboctahedron`.** The cuboctahedron is the FCC nearest-neighbour shell `{v ∈ ℤ³ : |v|² = 2}`: 12 vertices,
  24 edges (`|v − w|² = 2`), 8 triangles (`cubocta_grounded`).
* **`Substrate/KerrExtremalityGolden`.** `golden_only_at_d8` and its real form (`Substrate.golden_extremality_iff`).
-/

namespace RH.Thesis.Framework.Brandt

open Matrix

def B4_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1,2,2,2,0,0,0,0,0,0,0,0,0,0,0;
     1,2,0,0,1,0,1,0,0,1,0,1,0,0,0;
     1,0,3,1,0,0,0,0,0,0,1,0,1,0,0;
     1,0,1,1,0,2,0,1,1,0,0,0,0,0,0;
     0,1,0,0,1,0,2,1,0,0,1,0,0,1,0;
     0,0,0,2,0,1,0,1,1,1,0,0,0,0,1;
     0,1,0,0,2,0,1,0,1,0,1,0,0,1,0;
     0,0,0,1,1,1,0,1,1,0,0,0,0,1,1;
     0,0,0,1,0,1,1,1,1,0,0,0,0,1,1;
     0,1,0,0,0,1,0,0,0,1,0,1,2,0,1;
     0,0,1,0,1,0,1,0,0,0,1,0,1,1,1;
     0,3,0,0,0,0,0,0,0,3,0,1,0,0,0;
     0,0,1,0,0,0,0,0,0,2,1,0,3,0,0;
     0,0,0,0,1,0,1,1,1,0,1,0,0,1,1;
     0,0,0,0,0,1,0,1,1,1,1,0,0,1,1]

def B5_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![2,0,0,0,0,0,0,2,2,0,0,0,0,0,0;
     0,2,0,0,1,0,1,0,0,0,0,0,0,2,0;
     0,0,0,2,0,2,0,1,1,0,0,0,0,0,0;
     0,0,2,2,0,0,0,0,0,0,0,0,0,0,2;
     0,1,0,0,0,0,1,0,0,1,1,1,0,0,1;
     0,0,2,0,0,2,0,0,0,0,2,0,0,0,0;
     0,1,0,0,1,0,0,0,0,1,1,1,0,0,1;
     1,0,1,0,0,0,0,0,1,1,0,0,1,1,0;
     1,0,1,0,0,0,0,1,0,1,0,0,1,1,0;
     0,0,0,0,1,0,1,1,1,0,2,0,0,0,0;
     0,0,0,0,1,2,1,0,0,2,0,0,0,0,0;
     0,0,0,0,3,0,3,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0,0,2,2;
     0,2,0,0,0,0,0,1,1,0,0,0,2,0,0;
     0,0,0,2,1,0,1,0,0,0,0,0,2,0,0]

def B7_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,0,0,0,0,0,0,0,0,0,0,4,2,2;
     0,0,0,0,0,0,0,1,1,2,1,0,2,0,1;
     0,0,2,0,1,0,1,0,0,1,1,0,2,0,0;
     0,0,0,0,0,1,0,1,1,2,2,0,0,1,0;
     0,0,1,0,0,1,2,0,1,0,1,0,0,1,1;
     0,0,0,1,1,2,1,0,0,0,0,1,0,0,2;
     0,0,1,0,2,1,0,1,0,0,1,0,0,1,1;
     0,1,0,1,0,0,1,0,3,0,0,0,0,1,1;
     0,1,0,1,1,0,0,3,0,0,0,0,0,1,1;
     0,2,1,2,0,0,0,0,0,3,0,0,0,0,0;
     0,1,1,2,1,0,1,0,0,0,2,0,0,0,0;
     0,0,0,0,0,3,0,0,0,0,0,2,3,0,0;
     2,2,2,0,0,0,0,0,0,0,0,1,1,0,0;
     1,0,0,1,1,0,1,1,1,0,0,0,0,2,0;
     1,1,0,0,1,2,1,1,1,0,0,0,0,0,0]

def B9_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1,0,0,0,0,0,0,2,2,2,0,0,2,4,0;
     0,1,1,0,1,0,1,2,2,0,1,0,2,0,2;
     0,1,1,0,1,2,1,1,1,2,0,0,0,0,3;
     0,0,0,3,1,1,1,0,0,0,2,1,2,2,0;
     0,1,1,1,1,2,2,0,1,2,0,0,1,0,1;
     0,0,2,1,2,2,2,0,0,2,2,0,0,0,0;
     0,1,1,1,2,2,1,1,0,2,0,0,1,0,1;
     1,2,1,0,0,0,1,1,3,0,1,0,2,0,1;
     1,2,1,0,1,0,0,3,1,0,1,0,2,0,1;
     1,0,2,0,2,2,2,0,0,1,0,0,0,2,1;
     0,1,0,2,0,2,0,1,1,0,4,2,0,0,0;
     0,0,0,3,0,0,0,0,0,0,6,1,0,3,0;
     1,2,0,2,1,0,1,2,2,0,0,0,1,1,0;
     2,0,0,2,0,0,0,0,0,2,0,1,1,5,0;
     0,2,3,0,1,0,1,1,1,1,0,0,0,0,3]

def B14_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,0,0,0,0,0,2,2,4,2,0,8,2,4;
     0,0,2,0,1,1,1,1,1,3,3,0,6,3,2;
     0,2,1,2,0,3,0,1,1,5,1,2,5,0,1;
     0,0,2,0,2,2,2,2,2,2,3,0,2,2,3;
     0,1,0,2,2,3,1,4,1,2,2,1,0,2,3;
     0,1,3,2,3,2,3,1,1,0,4,0,0,2,2;
     0,1,0,2,1,3,2,1,4,2,2,1,0,2,3;
     1,1,1,2,4,1,1,5,1,0,1,0,0,4,2;
     1,1,1,2,1,1,4,1,5,0,1,0,0,4,2;
     2,3,5,2,2,0,2,0,0,1,3,1,3,0,0;
     1,3,1,3,2,4,2,1,1,3,0,1,0,0,2;
     0,0,6,0,3,0,3,0,0,3,3,0,6,0,0;
     4,6,5,2,0,0,0,0,0,3,0,2,2,0,0;
     1,3,0,2,2,2,2,4,4,0,0,0,0,2,2;
     2,2,1,3,3,2,3,2,2,0,2,0,0,2,0]

def B15_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,0,4,0,2,8,2,0,0,4,4,0,0,0,0;
     0,2,0,2,3,0,3,1,1,2,4,2,2,0,2;
     2,0,2,4,1,2,1,2,2,2,0,0,4,2,0;
     0,2,4,4,0,0,0,2,2,0,0,0,2,2,6;
     1,3,1,0,2,0,1,1,2,2,1,1,1,5,3;
     4,0,2,0,0,0,0,4,4,2,0,0,2,4,2;
     1,3,1,0,1,0,2,2,1,2,1,1,1,5,3;
     0,1,2,2,1,4,2,2,2,1,5,1,0,0,1;
     0,1,2,2,2,4,1,2,2,1,5,1,0,0,1;
     2,2,2,0,2,2,2,1,1,4,0,0,2,4,0;
     2,4,0,0,1,0,1,5,5,0,2,0,4,0,0;
     0,6,0,0,3,0,3,3,3,0,0,0,6,0,0;
     0,2,4,2,1,2,1,0,0,2,4,2,0,0,4;
     0,0,2,2,5,4,5,0,0,4,0,0,0,0,2;
     0,2,0,6,3,2,3,1,1,0,0,0,4,2,0]

def B21_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,2,2,6,4,4,4,0,0,0,4,2,0,0,4;
     1,3,3,2,3,4,3,2,2,3,2,0,0,2,2;
     1,3,2,2,3,2,3,4,4,1,1,0,2,2,2;
     3,2,2,1,1,2,1,3,3,4,4,1,1,4,0;
     2,3,3,1,2,1,1,2,4,2,2,1,3,2,3;
     2,4,2,2,1,0,1,3,3,0,0,1,5,4,4;
     2,3,3,1,1,1,2,4,2,2,2,1,3,2,3;
     0,2,4,3,2,3,4,0,1,4,2,1,2,1,3;
     0,2,4,3,4,3,2,1,0,4,2,1,2,1,3;
     0,3,1,4,2,0,2,4,4,2,3,0,2,2,3;
     2,2,1,4,2,0,2,2,2,3,0,0,4,6,2;
     3,0,0,3,3,3,3,3,3,0,0,2,3,6,0;
     0,0,2,1,3,5,3,2,2,2,4,1,0,3,4;
     0,2,2,4,2,4,2,1,1,2,6,2,3,1,0;
     2,2,2,0,3,4,3,3,3,3,2,0,4,0,1]

def B35_167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0,4,0,4,2,0,2,6,6,0,0,0,8,8,8;
     2,0,2,2,4,2,4,5,5,4,4,0,4,6,4;
     0,2,0,4,3,6,3,5,5,4,4,2,0,4,6;
     2,2,4,0,4,6,4,4,4,6,6,0,4,2,0;
     1,4,3,4,4,6,2,3,2,5,4,2,5,1,2;
     0,2,6,6,6,4,6,0,0,2,6,2,4,0,4;
     1,4,3,4,2,6,4,2,3,5,4,2,5,1,2;
     3,5,5,4,3,0,2,4,1,4,1,1,7,5,3;
     3,5,5,4,2,0,3,1,4,4,1,1,7,5,3;
     0,4,4,6,5,2,5,4,4,0,6,0,0,4,4;
     0,4,4,6,4,6,4,1,1,6,2,2,0,2,6;
     0,0,6,0,6,6,6,3,3,0,6,0,0,6,6;
     4,4,0,4,5,4,5,7,7,0,0,0,0,6,2;
     4,6,4,2,1,0,1,5,5,4,2,2,6,2,4;
     4,4,6,0,2,4,2,3,3,4,6,2,2,4,2]

/-- **His `B5_167`, `B7_167` are the tree's**: `ThesisCh7.B5_167`, `B7_167` and the Ramanujan tables `brandt167q5`, `q7`. -/
theorem hecke_same : B5_167 = RH.ThesisCh7.B5_167 ∧ B7_167 = RH.ThesisCh7.B7_167 ∧
    B5_167 = RH.ThesisCh4.HeckeLadder.B5 ∧ B7_167 = RH.ThesisCh4.HeckeLadder.B7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`T₁₅ = T₃T₅`**: the composite channel carries no new content. -/
theorem t15_eq_t3_mul_t5 : B15_167 = B3_167 * B5_167 := by decide +kernel
theorem t14_eq_t2_mul_t7 : B14_167 = B167 * B7_167 := by decide +kernel
theorem t21_eq_t3_mul_t7 : B21_167 = B3_167 * B7_167 := by decide +kernel
theorem t35_eq_t5_mul_t7 : B35_167 = B5_167 * B7_167 := by decide +kernel
/-- **`T₂² = T₄ + 2`**, `T_{p²} = T_p² − p`: the overtone of the same string. -/
theorem t2_sq_eq_t4_plus_two : B167 ^ 2 = B4_167 + (2 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by decide +kernel
theorem t3_sq_eq_t9_plus_three : B3_167 ^ 2 = B9_167 + (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by decide +kernel
theorem t2_t3_commute : B167 * B3_167 = B3_167 * B167 := by decide +kernel
theorem t5_t7_commute : B5_167 * B7_167 = B7_167 * B5_167 := by decide +kernel
theorem b5_167_six_regular : B5_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (6 : ℤ)) := by decide +kernel
theorem b7_167_eight_regular : B7_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (8 : ℤ)) := by decide +kernel

/-- **The composite steps on the golden plane** (the tree's golden vectors): `T₁₅ = (−1 − B₂)(−1) = 1 + B₂`
(`a₁₅ = a₃a₅`), `T₄ = B₂² − 2 = −1 − B₂` (`a₄ = a₂² − 2`), `T₉ = T₃² − 3`, `T₁₄ = B₂(B₂ − 2)`. -/
theorem golden_composites :
    RH.ThesisCh4.HeckeLadder.OnGolden B15_167 1 1 ∧ RH.ThesisCh4.HeckeLadder.OnGolden B4_167 (-1) (-1) ∧
    RH.ThesisCh4.HeckeLadder.OnGolden B9_167 (-1) 1 ∧ RH.ThesisCh4.HeckeLadder.OnGolden B14_167 1 (-3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end RH.Thesis.Framework.Brandt

namespace RH.Thesis.Framework.Cascade

/-- His laminated ladder. -/
def laminatedLadder : List ℕ := [196560, 4320, 240, 24, 12, 6, 2]
def laminatedDims : List ℕ := [24, 16, 8, 4, 3, 2, 1]

theorem ladder_length : laminatedLadder.length = laminatedDims.length := by decide
theorem ladder_strictly_decreasing : laminatedLadder.Pairwise (· > ·) := by decide
theorem leech_kissing : (196560 : ℕ) = 240 * 7 * 9 * 13 := by decide
theorem barnes_wall_kissing : (4320 : ℕ) = 240 * 18 := by decide
theorem hE7_is_ZA_plus_ZB : (18 : ℕ) = 12 + 6 := by decide
theorem d4_kissing : (24 : ℕ) = 2 * 12 := by decide
theorem rootful_rungs_are_240_multiples : (240 : ℕ) = 240 * 1 ∧ (4320 : ℕ) = 240 * 18 ∧ (196560 : ℕ) = 240 * 819 := by
  decide
theorem leech_over_e8_multiplier : (819 : ℕ) = 7 * 9 * 13 := by decide

/-- **The ladder is the tree's**: the minimal shells of Leech (24), Barnes–Wall (16), E₈ (8) and D₄ (4). -/
theorem ladder_grounded :
    RH.LeechLattice.leechMin.ncard = laminatedLadder[0]! ∧
    {v | v ∈ RH.PlaneJoins.bw16 ∧ v ⬝ᵥ v = 8}.ncard = laminatedLadder[1]! ∧
    {v | v ∈ RH.CodeDescent.lam 3 ∧ v ⬝ᵥ v = 4}.ncard = laminatedLadder[2]! ∧
    {v | v ∈ RH.CodeDescent.lam 2 ∧ v ⬝ᵥ v = 2}.ncard = laminatedLadder[3]! := by
  obtain ⟨-, -, ⟨-, -, h24, h240, h4320, -⟩, -⟩ := RH.DoublingLadder.doubling_ladder
  exact ⟨RH.LeechLattice.leechMin_ncard, h4320, h240, h24⟩

/-! ## E₈ and H₄ -/

def e8CoxeterExponents : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]
abbrev coxeterNumberE8 : ℕ := 30

theorem e8_coxeter_sum : e8CoxeterExponents.sum = 120 := by decide
theorem e8_exponent_count : e8CoxeterExponents.length = 8 := by decide
theorem e8_coxeter_sum_formula : e8CoxeterExponents.sum = 8 * coxeterNumberE8 / 2 := by decide
theorem m3_in_exponents : 11 ∈ e8CoxeterExponents := by decide
theorem m5_in_exponents : 17 ∈ e8CoxeterExponents := by decide
theorem m8_in_exponents : 29 ∈ e8CoxeterExponents := by decide

/-- **The exponents are the units mod 30**: `m < 30` with `gcd(m, 30) = 1`. -/
theorem exponents_are_units : e8CoxeterExponents = (List.range 30).filter (fun m => Nat.Coprime m 30) := by decide

/-- **They are the eigenvalue angles of the tree's Coxeter element**: its characteristic polynomial is `Φ₃₀`, whose roots
are the `e^{2πim/30}` with `m` prime to 30, and it has order 30. -/
theorem exponents_coxeter :
    RH.Connect.E8Arithmetic.coxE8.charpoly = Polynomial.cyclotomic 30 ℤ ∧
      orderOf RH.Connect.E8Arithmetic.coxE8 = coxeterNumberE8 ∧
      e8CoxeterExponents = (List.range coxeterNumberE8).filter (fun m => Nat.Coprime m coxeterNumberE8) :=
  ⟨RH.Connect.E8Arithmetic.coxE8_charpoly_vendored, RH.Connect.E8Arithmetic.coxE8_orderOf_vendored, exponents_are_units⟩

theorem e8_h4_shared_coxeter : (240 / 8 = 30) ∧ (120 / 4 = 30) := by decide
/-- **The H₄ fold** (`galois_swap_by_b_mod_30`): `m ↦ 7m mod 30` carries `{1, 11, 19, 29}` to `{7, 17, 13, 23}`
(`Cascade.h4_exponents`). -/
theorem galois_swap_by_b_mod_30 :
    (7 * 1) % 30 = 7 ∧ (7 * 11) % 30 = 17 ∧ (7 * 19) % 30 = 13 ∧ (7 * 29) % 30 = 23 := by decide

end RH.Thesis.Framework.Cascade

namespace RH.Thesis.Framework.Substrate

/-! ## Lucas and Fibonacci -/

/-- His Lucas numbers. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- His Fibonacci numbers. -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- **His `fib` is Mathlib's `Nat.fib`.** -/
theorem fib_eq : ∀ n, fib n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [fib, fib_eq (n + 1), fib_eq n, Nat.fib_add_two, add_comm]

/-- **His `lucas` is the tree's** (`Oct30/Lucas`). -/
theorem lucas_eq : ∀ n, (lucas n : ℤ) = _root_.lucas n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [lucas, Nat.cast_add, lucas_eq (n + 1), lucas_eq n]
    simp only [_root_.lucas]

theorem lucas_5_eq_eleven : lucas 5 = 11 := by decide
theorem lucas_8_eq_47 : lucas 8 = 47 := by decide
theorem fib_4_eq_three : fib 4 = 3 := by decide
theorem fib_10_eq_55 : fib 10 = 55 := by decide
theorem fib_11_eq_89 : fib 11 = 89 := by decide
theorem lucas_2_eq_three : lucas 2 = 3 := by decide
theorem fib_first_eleven : (List.range 11).map fib = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55] := by decide
theorem lucas_first_nine : (List.range 9).map lucas = [2, 1, 3, 4, 7, 11, 18, 29, 47] := by decide
theorem n_e_via_fibonacci : (107 : ℕ) = 2 * fib 10 - fib 4 := by decide

/-- **`L₅ = 11 = h(−167)`**, the number of Fricke-fixed cells at 167. -/
theorem lucas_5_class_number :
    lucas 5 = RH.ThesisCh4.Cascade.fixCount RH.FillM8.c167 ∧ RH.Gross23.hurwitz12 167 = 12 * lucas 5 := by
  constructor <;> decide +kernel

/-! ## The cuboctahedron, on the FCC shell -/

/-- The FCC nearest-neighbour shell `{v ∈ {−1, 0, 1}³ : |v|² = 2}`, the cuboctahedron's vertices. -/
def fccShell : Finset (Fin 3 → ℤ) :=
  (Finset.univ.image fun f : Fin 3 → Fin 3 => fun i => ((f i : ℕ) : ℤ) - 1).filter fun v => v ⬝ᵥ v = 2

abbrev cuboctaVertices : ℕ := 12
abbrev cuboctaEdges : ℕ := 24
abbrev cuboctaTriangles : ℕ := 8
abbrev cuboctaSquares : ℕ := 6
abbrev cuboctaFaces : ℕ := 14

theorem face_count_split : cuboctaFaces = cuboctaTriangles + cuboctaSquares := by decide
theorem euler_cuboctahedron : cuboctaVertices + cuboctaFaces = cuboctaEdges + 2 := by decide
theorem edges_eq_twice_vertices : cuboctaEdges = 2 * cuboctaVertices := by decide

/-- **The counts are the FCC shell's**: 12 vertices; 24 edges, the pairs at distance `√2`; 8 triangles, the triples
pairwise at distance `√2`. -/
theorem cubocta_grounded :
    fccShell.card = cuboctaVertices ∧
    ((fccShell ×ˢ fccShell).filter fun p => (p.1 - p.2) ⬝ᵥ (p.1 - p.2) = 2).card = 2 * cuboctaEdges ∧
    ((fccShell ×ˢ fccShell ×ˢ fccShell).filter fun p => (p.1 - p.2.1) ⬝ᵥ (p.1 - p.2.1) = 2 ∧
      (p.1 - p.2.2) ⬝ᵥ (p.1 - p.2.2) = 2 ∧ (p.2.1 - p.2.2) ⬝ᵥ (p.2.1 - p.2.2) = 2).card = 6 * cuboctaTriangles := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Kerr extremality -/

def extremalityDiscriminant (d : ℕ) : ℕ := d - 3

theorem cascade_discriminants : [5, 8, 16, 24, 32].map extremalityDiscriminant = [2, 5, 13, 21, 29] := by decide
theorem golden_only_at_d8 : extremalityDiscriminant 8 = 5 ∧ extremalityDiscriminant 5 ≠ 5 ∧
    extremalityDiscriminant 16 ≠ 5 ∧ extremalityDiscriminant 24 ≠ 5 ∧ extremalityDiscriminant 32 ≠ 5 := by decide
theorem d5_gives_sqrt2 : extremalityDiscriminant 5 = 2 := by decide
theorem spin_axis_tower : [8, 16, 24, 32].map (fun d => (d - 2) / 2) = [3, 7, 11, 15] := by decide
/-- **The join, over `ℝ`, every `d ≥ 4`**: the extremality ratio `1/(d − 3)` is `1/5` only at `d = 8`. -/
theorem golden_only_at_d8_real (d : ℕ) (hd : 4 ≤ d) : 1 / ((d : ℝ) - 3) = 1 / 5 ↔ d = 8 :=
  RH.ThesisCh4.golden_extremality_iff hd

end RH.Thesis.Framework.Substrate
