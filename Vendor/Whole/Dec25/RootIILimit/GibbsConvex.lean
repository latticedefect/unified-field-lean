import Vendor.Whole.Dec25.CircleBox.SpaceOperator

/-!
# The partition function of the lattice has a bounded second difference in the coupling

`circleZ T ε t N` is a limit of integrals `∫ e^{−ε X} dν` over closed paths, `X ≥ 0` the coupling summed along the path, `ν` a measure whose total mass does not depend on the number of
time steps. Each of them, so the limit, satisfies `Z(ε + h) + Z(ε − h) − 2 Z(ε) ≤ K h²` for `|h| ≤ ε/2`, `ε > 0`.

* `Zst_laplace`: at a finite step the partition function is `∫ e^{−ε X} dν`.
* **`circleZ_second_diff`**: the bound for the partition function, at every number of points, `t > 0` and `ε > 0`.

It is what makes the partition function differentiable in the coupling (`GibbsWork.lean`) with no knowledge of the derivatives of the single levels.
Used by name: `ncyc_path`, `stepW` (`CircleBox/SpaceOperator.lean`), `loopM`, `loopM_univ`, `loopM_finite`, `mass_ne` (`SpaceLoopSpace.lean`), `Zst_tendsto` (`SpaceStep.lean`).
New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open RH.GravityLaw.ManyPoints RH.GravityLaw.CircleBox MeasureTheory Filter Set Function UpperHalfPlane RH.BilliardBound

open scoped Topology ENNReal

/-- The second difference of `e^{−εx}` in `ε`, for `x ≥ 0`. -/
theorem exp_second_diff {ε x h : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hh : |h| ≤ ε / 2) :
    Real.exp (-((ε + h) * x)) + Real.exp (-((ε - h) * x)) - 2 * Real.exp (-(ε * x)) ≤ 8 / ε ^ 2 * h ^ 2 := by
  set v := |h| * x / 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have e1 : Real.exp (-((ε + h) * x)) + Real.exp (-((ε - h) * x)) - 2 * Real.exp (-(ε * x)) = Real.exp (-(ε * x)) * (Real.exp v - Real.exp (-v)) ^ 2 := by
    have a1 : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
    have a2 : Real.exp v ^ 2 = Real.exp (|h| * x) := by rw [← Real.exp_nat_mul]; congr 1; rw [hv]; push_cast; ring
    have a3 : Real.exp (-v) ^ 2 = Real.exp (-(|h| * x)) := by rw [← Real.exp_nat_mul]; congr 1; rw [hv]; push_cast; ring
    have a4 : (Real.exp v - Real.exp (-v)) ^ 2 = Real.exp (|h| * x) + Real.exp (-(|h| * x)) - 2 := by
      rw [← a2, ← a3]; linear_combination (-2 : ℝ) * a1
    rw [a4, mul_sub, mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases abs_cases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · rw [show -(ε * x) + h * x = -((ε - h) * x) by ring, show -(ε * x) + -(h * x) = -((ε + h) * x) by ring]; ring
    · rw [show -(ε * x) + -h * x = -((ε + h) * x) by ring, show -(ε * x) + -(-h * x) = -((ε - h) * x) by ring]; ring
  have e2 : 0 ≤ Real.exp v - Real.exp (-v) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e3 : Real.exp v - Real.exp (-v) ≤ Real.exp v * (2 * v) := by
    have b1 := Real.add_one_le_exp (-(2 * v))
    have b2 : Real.exp (-v) = Real.exp v * Real.exp (-(2 * v)) := by rw [← Real.exp_add]; congr 1; ring
    rw [b2]
    nlinarith [mul_le_mul_of_nonneg_left b1 (Real.exp_pos v).le]
  have e4 : (Real.exp v - Real.exp (-v)) ^ 2 ≤ Real.exp (|h| * x) * (h ^ 2 * x ^ 2) := by
    refine (pow_le_pow_left₀ e2 e3 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul, hv, ← sq_abs h]
    rw [show ((2 : ℕ) : ℝ) * (|h| * x / 2) = |h| * x by push_cast; ring]; ring
  set y := ε * x / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have e5 : y ^ 2 / 2 ≤ Real.exp y := by linarith [Real.quadratic_le_exp_of_nonneg hy0]
  have e6 : Real.exp (-(ε * x)) * Real.exp (|h| * x) ≤ Real.exp (-y) := by
    rw [← Real.exp_add, Real.exp_le_exp, hy]
    nlinarith [mul_le_mul_of_nonneg_right hh hx]
  have e7 : Real.exp (-y) * y ^ 2 ≤ 2 := by
    have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left e5 (Real.exp_pos (-y)).le]
  rw [e1]
  calc _ ≤ Real.exp (-(ε * x)) * (Real.exp (|h| * x) * (h ^ 2 * x ^ 2)) := mul_le_mul_of_nonneg_left e4 (Real.exp_pos _).le
    _ = Real.exp (-(ε * x)) * Real.exp (|h| * x) * (h ^ 2 * x ^ 2) := by ring
    _ ≤ Real.exp (-y) * (h ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_right e6 (by positivity)
    _ = Real.exp (-y) * y ^ 2 * (4 / ε ^ 2 * h ^ 2) := by rw [hy]; field_simp; ring
    _ ≤ 2 * (4 / ε ^ 2 * h ^ 2) := mul_le_mul_of_nonneg_right e7 (by positivity)
    _ = _ := by ring

variable {κ : Type*} (T : WaveSystem κ) {t : ℝ}

/-- The coupling summed along `N` closed paths. -/
def pathX (t : ℝ) (n N : ℕ) (x : Fin N → Lev (n + 1) → ℍ) : ℝ :=
  ∑ j, ∑ i : Lev n, t / 2 ^ n * dist (x j (i, true)) (x (finRotate N j) (i, true)) ^ 2

theorem pathX_nonneg (ht : 0 < t) (n N : ℕ) (x : Fin N → Lev (n + 1) → ℍ) : 0 ≤ pathX t n N x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem measurable_pathX (n N : ℕ) : Measurable (pathX t n N) := by
  refine Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ => ?_
  have h1 : ∀ k : Fin N, Measurable fun x : Fin N → Lev (n + 1) → ℍ => x k (i, true) := fun k =>
    (measurable_pi_apply (X := fun _ : Lev (n + 1) => ℍ) (i, true)).comp (measurable_pi_apply k)
  exact (((h1 j).dist (h1 (finRotate N j))).pow_const 2).const_mul _

theorem measurable_expX (ε : ℝ) (n N : ℕ) : Measurable fun x => Real.exp (-(ε * pathX t n N x)) :=
  Real.measurable_exp.comp ((measurable_pathX n N).const_mul ε).neg

theorem prod_stepW_exp (ε : ℝ) (n N : ℕ) (x : Fin N → Lev (n + 1) → ℍ) :
    ∏ j, stepW ε t n (x j) (x (finRotate N j)) = ENNReal.ofReal (Real.exp (-(ε * pathX t n N x))) := by
  unfold stepW pathX
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 3; ring

/-- **At a finite step the partition function is a Laplace transform in the coupling**: `∫ e^{−εX}` over `N` closed paths. -/
theorem Zst_laplace (ht : 0 < t) (ε : ℝ) (n N : ℕ) [NeZero N] :
    (Zst T ε t n N).toReal = ∫ x, Real.exp (-(ε * pathX t n N x)) ∂Measure.pi (fun _ : Fin N => loopM T t (n + 1)) := by
  have hfin := loopM_finite T ht n
  rw [← ncyc_path T (ε := ε) ht (MeasurePreserving.id (loopM T t (n + 1))) N, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (measurable_expX ε n N).aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun x => prod_stepW_exp ε n N x

/-- **The second difference of the partition function in the coupling is at most `K h²`.** -/
theorem circleZ_second_diff (ht : 0 < t) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ h : ℝ, |h| ≤ ε / 2 →
    circleZ T (ε + h) t N + circleZ T (ε - h) t N - 2 * circleZ T ε t N ≤ K * h ^ 2 := by
  set c := hsq muT (tk T (t / 2)) with hc
  refine ⟨8 / ε ^ 2 * (c ^ N).toReal, fun h hh => ?_⟩
  have hh' := abs_le.1 hh
  have a1 : 0 ≤ ε + h := by linarith
  have a2 : 0 ≤ ε - h := by linarith
  refine le_of_tendsto (((Zst_tendsto T N a1 ht).add (Zst_tendsto T N a2 ht)).sub ((Zst_tendsto T N hε.le ht).const_mul 2)) (Eventually.of_forall fun n => ?_)
  have hfin := loopM_finite T ht n
  set ν := Measure.pi (fun _ : Fin N => loopM T t (n + 1)) with hν
  have hmass : ν.real univ = (c ^ N).toReal := by
    rw [Measure.real, hν, Measure.pi_univ]
    simp only [loopM_univ T ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hint : ∀ a : ℝ, 0 ≤ a → Integrable (fun x => Real.exp (-(a * pathX t n N x))) ν := fun a ha =>
    Integrable.of_bound (measurable_expX a n N).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha (pathX_nonneg ht n N x))))
  have i12 : Integrable (fun x => Real.exp (-((ε + h) * pathX t n N x)) + Real.exp (-((ε - h) * pathX t n N x))) ν := (hint _ a1).add (hint _ a2)
  rw [Zst_laplace T ht, Zst_laplace T ht, Zst_laplace T ht, ← hν, ← integral_const_mul, ← integral_add (hint _ a1) (hint _ a2),
    ← integral_sub i12 ((hint _ hε.le).const_mul 2)]
  refine (integral_mono (i12.sub ((hint _ hε.le).const_mul 2)) (integrable_const (8 / ε ^ 2 * h ^ 2)) fun x =>
    exp_second_diff hε (pathX_nonneg ht n N x) hh).trans (le_of_eq ?_)
  rw [integral_const, hmass, smul_eq_mul]; ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.Zst_laplace
#print axioms RH.GravityLaw.RootIILimit.circleZ_second_diff
