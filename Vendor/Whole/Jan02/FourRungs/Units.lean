import Vendor.Whole.Jan02.FourRungs.OnlyFour
import Vendor.Whole.Dec18.TurokCmHartnollMp.LadderSeam
import Theorems.Thm_RH_Connect_Octavians_Oct_normSq_mul
import Theorems.Thm_RH_Connect_Octavians_Omega_norm

/-!
# The four rungs are there, and the fringes of their units count their dimension

Tom, 2027-01-02: "integers, gaussian integers, quaternions, octavians seems to be the pattern here".

**What the tree had**, used by name. The octonions with their multiplicative norm (`RH.Connect.Octavians.Oct.normSq_mul`), the 240 unit octavians with the units of the three lower rungs inside them, `2, 4, 24, 240`, and the real parts of all of them (`RH.LadderSeam.ladder_counts`, `ladder_census`).
`RH.FourRungs.only_four` (`OnlyFour.lean`): ways that add and steps that multiply are possible in no other dimension.

* **`steps_iff`**: amplitudes of `n ≥ 1` real numbers whose ways add and whose steps multiply, chances and all, exist exactly for `n = 1, 2, 4, 8`.
* **`unit_left`**: for a unit octavian `U`, what is left of staying against the step is `2 − 2 Re U`: one of `0, 1, 2, 3, 4`.
* **`unit_fringes`**: the third term of staying with a unit is full for 2 units on every rung, half for `0, 0, 16, 112`, and nothing for `0, 2, 6, 126`.
* **`fringes_count_dimension`**: on the rung of dimension `n` with `u` units the squares of the third terms add up to `4u/n`. So the mean square of the fringes is `1/n` of a full one: `1, ½, ¼, ⅛`. The more directions a way has, the less two ways meet.

**What it teaches.** The signs of a real field, the phase of light and the links of `SU(2)` are the units of the first three rungs, and the lattice of the fourth is `E₈`. There is no fifth.

**Triviality check.** `unit_fringes` is the tree's census read as third terms. That the mean square is `1/n` is that the units are a 2-design, which is known for each of the four.

**What it is not.** A force for the fourth rung: its units do not associate, so they are no group and no lattice gauge theory has them for links.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open RH.Connect.Octavians RH.LadderSeam
open scoped Quaternion

/-! ## 1. The four are there -/

/-- Steps carry over to a space with the same lengths. -/
def Steps.carry {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] (S : Steps A) (e : A ≃ₗᵢ[ℝ] B) : Steps B where
  mul := LinearMap.mk₂ ℝ (fun x y => e (S.mul (e.symm x) (e.symm y))) (by simp) (by simp) (by simp) (by simp)
  one := e S.one
  one_mul x := by simp [S.one_mul]
  mul_one x := by simp [S.mul_one]
  norm_mul x y := by simp [S.norm_mul]

/-- A normed algebra with multiplicative length. -/
def Steps.ofAlgebra (A : Type*) [NormedDivisionRing A] [InnerProductSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] : Steps A where
  mul := LinearMap.mul ℝ A
  one := 1
  one_mul x := by simp
  mul_one x := by simp
  norm_mul x y := by simp

/-- Eight numbers as an octonion. -/
def oct (x : EuclideanSpace ℝ (Fin 8)) : Oct ℝ := ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩

/-- And back. -/
def vec (x : Oct ℝ) : EuclideanSpace ℝ (Fin 8) := !₂[x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]

theorem oct_vec (x : Oct ℝ) : oct (vec x) = x := by simp [oct, vec]

theorem norm_vec_sq (x : Oct ℝ) : ‖vec x‖ ^ 2 = x.normSq := by
  rw [EuclideanSpace.norm_sq_eq]; simp [vec, Fin.sum_univ_eight, Oct.normSq]

theorem vec_oct (x : EuclideanSpace ℝ (Fin 8)) : vec (oct x) = x := by
  ext i; fin_cases i <;> simp [oct, vec]

theorem vec_eq_iff {x y : Oct ℝ} : vec x = vec y ↔ x = y := ⟨fun h => by rw [← oct_vec x, h, oct_vec], fun h => by rw [h]⟩

/-- The sum and the multiple of octonions, place by place. -/
def plus (x y : Oct ℝ) : Oct ℝ := ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3, x.x4 + y.x4, x.x5 + y.x5, x.x6 + y.x6, x.x7 + y.x7⟩
def times (c : ℝ) (x : Oct ℝ) : Oct ℝ := ⟨c * x.x0, c * x.x1, c * x.x2, c * x.x3, c * x.x4, c * x.x5, c * x.x6, c * x.x7⟩

theorem oct_add (x y : EuclideanSpace ℝ (Fin 8)) : oct (x + y) = plus (oct x) (oct y) := rfl
theorem oct_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 8)) : oct (c • x) = times c (oct x) := rfl

theorem vec_plus (x y : Oct ℝ) : vec (plus x y) = vec x + vec y := by
  rw [← vec_oct (vec x + vec y), vec_eq_iff, oct_add, oct_vec, oct_vec]

theorem vec_times (c : ℝ) (x : Oct ℝ) : vec (times c x) = c • vec x := by
  rw [← vec_oct (c • vec x), vec_eq_iff, oct_smul, oct_vec]

theorem plus_mul (x y z : Oct ℝ) : (plus x y).mul z = plus (x.mul z) (y.mul z) := by ext <;> simp only [plus, Oct.mul] <;> ring
theorem mul_plus (x y z : Oct ℝ) : x.mul (plus y z) = plus (x.mul y) (x.mul z) := by ext <;> simp only [plus, Oct.mul] <;> ring
theorem times_mul (c : ℝ) (x y : Oct ℝ) : (times c x).mul y = times c (x.mul y) := by ext <;> simp only [times, Oct.mul] <;> ring
theorem mul_times (c : ℝ) (x y : Oct ℝ) : x.mul (times c y) = times c (x.mul y) := by ext <;> simp only [times, Oct.mul] <;> ring

theorem one_mul_oct (x : Oct ℝ) : Oct.mul ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ x = x := by ext <;> simp only [Oct.mul] <;> ring
theorem mul_one_oct (x : Oct ℝ) : Oct.mul x ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ = x := by ext <;> simp only [Oct.mul] <;> ring

/-- The octonions' steps. -/
def octSteps : Steps (EuclideanSpace ℝ (Fin 8)) where
  mul := LinearMap.mk₂ ℝ (fun x y => vec ((oct x).mul (oct y)))
    (fun x y z => by rw [oct_add, plus_mul, vec_plus]) (fun c x y => by rw [oct_smul, times_mul, vec_times])
    (fun x y z => by rw [oct_add, mul_plus, vec_plus]) (fun c x y => by rw [oct_smul, mul_times, vec_times])
  one := vec ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  one_mul x := by rw [LinearMap.mk₂_apply, oct_vec, one_mul_oct, vec_oct]
  mul_one x := by rw [LinearMap.mk₂_apply, oct_vec, mul_one_oct, vec_oct]
  norm_mul x y := by
    rw [LinearMap.mk₂_apply]
    have h : ‖vec ((oct x).mul (oct y))‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
      rw [norm_vec_sq, Oct.normSq_mul, ← norm_vec_sq, ← norm_vec_sq, vec_oct, vec_oct, mul_pow]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem steps_of_finrank {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (S : Steps A) {n : ℕ} (h : Module.finrank ℝ A = n) :
    Nonempty (Steps (EuclideanSpace ℝ (Fin n))) := by
  subst h; exact ⟨S.carry (stdOrthonormalBasis ℝ A).repr⟩

/-- **Ways that add and steps that multiply, chances and all, exist exactly in dimension 1, 2, 4 and 8.** -/
theorem steps_iff {n : ℕ} (hn : 0 < n) : Nonempty (Steps (EuclideanSpace ℝ (Fin n))) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  constructor
  · rintro ⟨S⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h := only_four S
    rwa [finrank_euclideanSpace_fin] at h
  · rintro (rfl | rfl | rfl | rfl)
    · exact steps_of_finrank (Steps.ofAlgebra ℝ) (Module.finrank_self ℝ)
    · exact steps_of_finrank (Steps.ofAlgebra ℂ) Complex.finrank_real_complex
    · exact steps_of_finrank (Steps.ofAlgebra ℍ) Quaternion.finrank_eq_four
    · exact ⟨octSteps⟩

/-! ## 2. The fringes of the units -/

/-- **What is left of staying against a unit octavian** is `2 − 2 Re U`; in doubled coordinates four times that. -/
theorem unit_left : ∀ u ∈ Omega, (subOne u).normSq = 4 * (2 - u.x0) := fun u hu => by
  have h := Omega_norm u hu
  simp only [Oct.normSq, subOne] at h ⊢
  linarith

/-- **The fringes of staying with a unit**, rung by rung: full for two, and the numbers of the others with none and with half. The third term is `2 Re U`. -/
theorem unit_fringes : census rungZ = (2, 0, 0) ∧ census rungGauss = (2, 2, 0) ∧ census rungHurwitz = (2, 6, 16) ∧ census (fun _ => true) = (2, 126, 112) := ladder_census

/-- The squares of the third terms on a rung: 4 for a full one, 1 for a half one. -/
def fringeSum (r : Oct ℤ → Bool) : ℕ := 4 * (census r).1 + (census r).2.2

/-- **The fringes count the dimension**: on the rung of dimension `n` with `u` units the squares of the third terms add up to `4u/n`. -/
theorem fringes_count_dimension : 1 * fringeSum rungZ = 4 * (Omega.filter rungZ).length ∧ 2 * fringeSum rungGauss = 4 * (Omega.filter rungGauss).length ∧
    4 * fringeSum rungHurwitz = 4 * (Omega.filter rungHurwitz).length ∧ 8 * fringeSum (fun _ => true) = 4 * Omega.length := by
  obtain ⟨a, b, c, d, -⟩ := ladder_counts
  obtain ⟨e, f, g, h⟩ := ladder_census
  simp only [fringeSum, a, b, c, d, e, f, g, h]; norm_num

end RH.FourRungs

#print axioms RH.FourRungs.steps_iff
#print axioms RH.FourRungs.unit_left
#print axioms RH.FourRungs.unit_fringes
#print axioms RH.FourRungs.fringes_count_dimension
