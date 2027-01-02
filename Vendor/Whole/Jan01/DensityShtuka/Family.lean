import Vendor.Whole.Jan01.DensityShtuka.Shtuka
import Vendor.Whole.Dec28.DensityFabric.ConnesJoin
import Vendor.Whole.Dec31.ShortCounts.Powers

/-!
# Hohenberg–Kohn for the whole family: the Kohn–Sham density fixes the Satake roots

Tom, 2027-01-01: "stich to to next one".

**What the tree had**, used by name. The Kohn–Sham density of a family of states, the mean of Poisson's kernels turned to their angles (`RH.DensityFabric.ksDensity`), and on the shtuka the family of its cusp modes (`RH.DensityShtuka.shtukaDensity`, join 934), whose record left open that the density fixes all the eigenvalues. Every Fourier coefficient of one density, `∫ cos nθ · P_r(θ − a) = 2π rⁿ cos na` (`RH.DensityFabric.integral_cos_mul_poissonK_shift`). From `Dec31/ShortCounts`, which no later folder used: values whose power sums agree from the second on agree with their multiplicities (`RH.ShortCounts.same_values`).

* **`fourier_ks`**: the `n`-th Fourier coefficient of the Kohn–Sham density is `2π rⁿ` times the family's mean of `cos nα`. **`means_eq`**: two families with the same density at one radius have the same means of `cos nα` for every `n`.
* `roots α`: the Satake roots `e^{±iα}` of the family, one pair for each state. **`roots_fixed`**: two families with the same Kohn–Sham density at one radius `0 < r < 1` have the same share of every root: `|B| · #{roots of α equal to l} = |A| · #{roots of β equal to l}` for every `l`.
* **`hohenberg_kohn_family`**: on two Ramanujan networks, if the Kohn–Sham densities of their cusp modes agree at one radius, every Satake root `e^{±iθ_k}` has the same share among their cusp modes. With as many cusp modes on each side, the same roots with the same multiplicities.

**What it teaches.** On one wave the density reads one eigenvalue (`RH.DensityShtuka.hohenberg_kohn`). On the family it reads them all: the density of the shtuka's cusp modes at one radius is the distribution of their Satake parameters.

**Triviality check.** `fourier_ks` is `integral_cos_mul_poissonK_shift` summed; `roots_fixed` is `same_values` at the roots, whose power sums are `2 Σ cos nα`. The content is the two theorems it joins.

**Not here.** That the distribution tends, as the level grows, to the one of Kesten and McKay (Serre's law, `RH.SerreLaw`): the density of the shtuka would then tend to its mean over that law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DensityShtuka

open Real Finset RH.DensityFabric
open RH.Hammer.WeilCohnElkies (poissonK)

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **The Fourier coefficients of the Kohn–Sham density.** -/
theorem fourier_ks {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (α : A → ℝ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, cos (n * θ) * ksDensity α r θ = 2 * π * r ^ n * ((Fintype.card A : ℝ)⁻¹ * ∑ a, cos (n * α a)) := by
  have hP : ∀ a, Continuous fun θ => cos (n * θ) * poissonK r (θ - α a) := fun a =>
    (continuous_cos.comp (continuous_const.mul continuous_id)).mul ((RH.PrimeLayer.continuous_poissonK h0.le h1).comp (continuous_id.sub continuous_const))
  have e : (fun θ => cos (n * θ) * ksDensity α r θ) = fun θ => ∑ a, (Fintype.card A : ℝ)⁻¹ * (cos (n * θ) * poissonK r (θ - α a)) := by
    funext θ; rw [ksDensity, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [e, intervalIntegral.integral_finsetSum (f := fun a θ => (Fintype.card A : ℝ)⁻¹ * (cos (n * θ) * poissonK r (θ - α a)))
    fun a _ => (continuous_const.mul (hP a)).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, integral_cos_mul_poissonK_shift h0 h1, ← Finset.mul_sum]
  ring

/-- **Two families with one density at one radius have the same means of `cos nα`.** -/
theorem means_eq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (α : A → ℝ) (β : B → ℝ) (h : ∀ θ, ksDensity α r θ = ksDensity β r θ) (n : ℕ) :
    (Fintype.card A : ℝ)⁻¹ * ∑ a, cos (n * α a) = (Fintype.card B : ℝ)⁻¹ * ∑ b, cos (n * β b) := by
  have e := fourier_ks h0 h1 α n
  rw [show (fun θ => cos (n * θ) * ksDensity α r θ) = fun θ => cos (n * θ) * ksDensity β r θ from funext fun θ => by rw [h θ], fourier_ks h0 h1 β n] at e
  have hc : 2 * π * r ^ n ≠ 0 := by have := pi_pos; positivity
  exact (mul_left_cancel₀ hc e).symm

/-- The Satake roots of a family: `e^{iα}` and `e^{−iα}` for each state. -/
def roots (α : A → ℝ) : A ⊕ A → ℂ := Sum.elim (fun a => Complex.exp ((α a : ℂ) * Complex.I)) fun a => Complex.exp (-((α a : ℂ) * Complex.I))

theorem roots_ne_zero (α : A → ℝ) (i : A ⊕ A) : roots α i ≠ 0 := by
  cases i <;> simp [roots, Complex.exp_ne_zero]

theorem roots_pow_sum (α : A → ℝ) (n : ℕ) : ∑ i, roots α i ^ n = ((∑ a, 2 * cos (n * α a) : ℝ) : ℂ) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [roots, Sum.elim_inl, Sum.elim_inr, ← Complex.exp_nat_mul]
  rw [Complex.cos]
  have e1 : (n : ℂ) * ((α a : ℂ) * Complex.I) = ((n : ℂ) * α a) * Complex.I := by ring
  have e2 : (n : ℂ) * -((α a : ℂ) * Complex.I) = -(((n : ℂ) * α a) * Complex.I) := by ring
  rw [e1, e2]; ring

/-- **The Kohn–Sham density at one radius fixes the share of every Satake root.** -/
theorem roots_fixed [Nonempty A] [Nonempty B] {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (α : A → ℝ) (β : B → ℝ) (h : ∀ θ, ksDensity α r θ = ksDensity β r θ) (l : ℂ) :
    (Fintype.card B : ℂ) * ∑ i, (if roots α i = l then (1 : ℂ) else 0) = (Fintype.card A : ℂ) * ∑ j, (if roots β j = l then (1 : ℂ) else 0) := by
  by_cases hl : l = 0
  · have z1 : ∀ i, (if roots α i = l then (1 : ℂ) else 0) = 0 := fun i => if_neg (hl ▸ roots_ne_zero α i)
    have z2 : ∀ j, (if roots β j = l then (1 : ℂ) else 0) = 0 := fun j => if_neg (hl ▸ roots_ne_zero β j)
    simp only [z1, z2, Finset.sum_const_zero, mul_zero]
  have hA' : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB' : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set bn : ℕ → ℂ := fun n => (Fintype.card B : ℂ) * ((∑ a, 2 * cos (((n + 2 : ℕ) : ℝ) * α a) : ℝ) : ℂ) with hbn
  have hA : ∀ n, HasSum (fun i : A ⊕ A => ((Fintype.card B : ℕ) : ℂ) * roots α i ^ (n + 2)) (bn n) := fun n => by
    have := hasSum_fintype (fun i : A ⊕ A => ((Fintype.card B : ℕ) : ℂ) * roots α i ^ (n + 2))
    rwa [← Finset.mul_sum, roots_pow_sum] at this
  have hB : ∀ n, HasSum (fun j : B ⊕ B => ((Fintype.card A : ℕ) : ℂ) * roots β j ^ (n + 2)) (bn n) := fun n => by
    have := hasSum_fintype (fun j : B ⊕ B => ((Fintype.card A : ℕ) : ℂ) * roots β j ^ (n + 2))
    rw [← Finset.mul_sum, roots_pow_sum] at this
    convert this using 1
    have m := means_eq h0 h1 α β h (n + 2)
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hA' hB'] at m
    have key : (Fintype.card B : ℝ) * ∑ a, 2 * cos (((n + 2 : ℕ) : ℝ) * α a) = (Fintype.card A : ℝ) * ∑ b, 2 * cos (((n + 2 : ℕ) : ℝ) * β b) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]; linear_combination 2 * m
    show (Fintype.card B : ℂ) * ((∑ a, 2 * cos (((n + 2 : ℕ) : ℝ) * α a) : ℝ) : ℂ) = _
    exact_mod_cast key
  have e := RH.ShortCounts.same_values hA hB hl
  rw [tsum_fintype, tsum_fintype] at e
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero]
  exact e

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Hohenberg–Kohn for the shtuka's whole family**: two Ramanujan networks whose Kohn–Sham densities agree at one radius give every Satake root the same share among their cusp modes. -/
theorem hohenberg_kohn_family (F : YangMills.HalfStepFamily ι) (F' : YangMills.HalfStepFamily κ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    [Nonempty (Cusp F)] [Nonempty (Cusp F')] (h : ∀ θ, shtukaDensity F r θ = shtukaDensity F' r θ) (l : ℂ) :
    (Fintype.card (Cusp F') : ℂ) * ∑ i, (if roots (fun k : Cusp F => modeAngle F k) i = l then (1 : ℂ) else 0) =
      (Fintype.card (Cusp F) : ℂ) * ∑ j, (if roots (fun k : Cusp F' => modeAngle F' k) j = l then (1 : ℂ) else 0) :=
  roots_fixed h0 h1 _ _ h l

end RH.DensityShtuka
