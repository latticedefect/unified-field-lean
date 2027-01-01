import Vendor.Whole.Jan01.LevelTheta.Scaled
import Vendor.Whole.Jan01.LevelTheta.FiniteField
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The Gauss sum of an even lattice modulo an odd prime

Tom, 2027-01-01: "Go on" (the phase of `G_c(a, 0)`, `dag/plans/2027-01-01_level_N_theta_plan.md`, 4e).

For `M` even and integral with Gram matrix `A` in the basis `bas M` (`gramZ`), rank `2k`, `p` an odd prime with
`p ∤ det A`, and `p ∤ b`:

**`gauss_prime`**: `G^M_p(b, 0) = ∑_{x ∈ M/pM} e^{πi(b/p)|x|²} = ((−1)^k det A / p) p^k`.

`|x|²/2` is the quadratic form `xᵀ(A/2)x` read modulo `p`, so the sum is `FiniteField.sum_quadForm` with `ψ = e(·/p)`
(Mathlib's `ZMod.stdAddChar`); the factors `b^{2k}` and `2^{−2k}` of the determinant are squares.
-/

set_option autoImplicit false

open Complex MeasureTheory Module Finset
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- The Gram matrix of `M` in the basis `bas M`, with integer entries. -/
noncomputable def gramZ (M : Submodule ℤ ℝⁿ) [Module.Free ℤ M] [Module.Finite ℤ M]
    (hint : ∀ x y : M, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) :
    Matrix (Module.Free.ChooseBasisIndex ℤ M) (Module.Free.ChooseBasisIndex ℤ M) ℤ :=
  fun i j => (hint (bas M i) (bas M j)).choose

theorem gramZ_spec (M : Submodule ℤ ℝⁿ) [Module.Free ℤ M] [Module.Finite ℤ M]
    (hint : ∀ x y : M, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (i j) :
    inner ℝ ((bas M i : M) : ℝⁿ) ((bas M j : M) : ℝⁿ) = gramZ M hint i j :=
  (hint (bas M i) (bas M j)).choose_spec

theorem gramZ_symm (M : Submodule ℤ ℝⁿ) [Module.Free ℤ M] [Module.Finite ℤ M]
    (hint : ∀ x y : M, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (i j) : gramZ M hint i j = gramZ M hint j i := by
  have h := gramZ_spec M hint i j
  rw [real_inner_comm, gramZ_spec] at h
  exact_mod_cast h.symm

theorem norm_rep_sq (M : Submodule ℤ ℝⁿ) [Module.Free ℤ M] [Module.Finite ℤ M]
    (hint : ∀ x y : M, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (c : ℕ)
    (k : Module.Free.ChooseBasisIndex ℤ M → Fin c) :
    ‖((rep M c k : M) : ℝⁿ)‖ ^ 2 = ((∑ i, ∑ j, ((k i : ℕ) : ℤ) * ((k j : ℕ) : ℤ) * gramZ M hint i j : ℤ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [rep, Submodule.coe_sum, sum_inner, inner_sum, Submodule.coe_smul_of_tower]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right,
    gramZ_spec M hint]
  push_cast
  try rw [gramZ_symm M hint j i]
  ring

/-- The sums over `Fin p` and over `ZMod p` agree. -/
noncomputable def finZModEquiv (ι : Type*) (p : ℕ) [NeZero p] : (ι → Fin p) ≃ (ι → ZMod p) where
  toFun k i := ((k i : ℕ) : ZMod p)
  invFun x i := ⟨(x i).val, ZMod.val_lt _⟩
  left_inv k := by funext i; exact Fin.ext (ZMod.val_natCast_of_lt (k i).2)
  right_inv x := by funext i; simp

/-- **The Gauss sum of `M` modulo an odd prime**: `G^M_p(b, 0) = ((−1)^k det A / p) p^k`. -/
theorem gauss_prime (M : Submodule ℤ ℝⁿ) [Module.Free ℤ M] [Module.Finite ℤ M]
    (hint : ∀ x y : M, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : M, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = 2 * k)
    (b : ℤ) (hb : (b : ZMod p) ≠ 0) (hdet : (((gramZ M hint).det : ℤ) : ZMod p) ≠ 0) :
    gaussSumL M p b 0 = chiC (ZMod p) ((-1) ^ k * (((gramZ M hint).det : ℤ) : ZMod p)) * (p : ℂ) ^ k := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  haveI : Invertible (2 : ZMod p) := invertibleOfNonzero h2
  set ι := Module.Free.ChooseBasisIndex ℤ M
  set A := gramZ M hint
  let S : Matrix ι ι (ZMod p) := fun i j => ⅟2 * ((A i j : ℤ) : ZMod p)
  have hS : ∀ i j, S i j = S j i := fun i j => by simp only [S, A, gramZ_symm M hint i j]
  let Q : QuadraticForm (ZMod p) (ι → ZMod p) := (b : ZMod p) • S.toQuadraticForm'
  have hQapp : ∀ x : ι → ZMod p, Q x = (b : ZMod p) * ∑ i, ∑ j, x i * x j * S i j := fun x => by
    simp only [Q, QuadraticMap.smul_apply, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- The determinant.
  have hassoc : QuadraticMap.associated (R := ZMod p) S.toQuadraticForm' = Matrix.toLinearMap₂' (ZMod p) S :=
    QuadraticMap.associated_left_inverse (ZMod p) fun x y => by
      simp only [Matrix.toLinearMap₂'_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hS]; ring
  have hdS : (S.toQuadraticForm').discr' = S.det := by
    rw [QuadraticForm.discr', QuadraticForm.toMatrix', hassoc, LinearMap.toMatrix'_toLinearMap₂']
  have hSeq : S = (⅟2 : ZMod p) • A.map (Int.castRingHom (ZMod p)) := by ext i j; simp [S]
  have hdisc : Q.discr' = ((b : ZMod p) * ⅟2) ^ (2 * k) * (((A.det : ℤ) : ZMod p)) := by
    show ((b : ZMod p) • S.toQuadraticForm').discr' = _
    have hm : (A.map (Int.castRingHom (ZMod p))).det = ((A.det : ℤ) : ZMod p) :=
      (RingHom.map_det (Int.castRingHom (ZMod p)) A).symm
    rw [QuadraticForm.discr'_smul, hdS, hSeq, Matrix.det_smul, hm, hk, mul_pow]
    ring
  have hbh : (b : ZMod p) * ⅟2 ≠ 0 := mul_ne_zero hb (by rw [invOf_eq_inv]; exact inv_ne_zero h2)
  have hdisc0 : Q.discr' ≠ 0 := by rw [hdisc]; exact mul_ne_zero (pow_ne_zero _ hbh) hdet
  have hsum := sum_quadForm hF (ZMod.isPrimitive_stdAddChar p) Q hdisc0 k hk
  rw [hdisc, show ((b : ZMod p) * ⅟2) ^ (2 * k) = (((b : ZMod p) * ⅟2) ^ k) ^ 2 by ring, ← mul_assoc,
    mul_comm ((-1) ^ k) _, mul_assoc, map_mul, chiC_sq (pow_ne_zero _ hbh), one_mul, ZMod.card] at hsum
  rw [← hsum, ← (finZModEquiv ι p).sum_comp]
  unfold gaussSumL
  refine Finset.sum_congr rfl fun x _ => ?_
  -- Each term.
  obtain ⟨N, hN⟩ := hev (rep M p x)
  have hnorm := norm_rep_sq M hint p x
  have hint2 : (∑ i, ∑ j, ((x i : ℕ) : ℤ) * ((x j : ℕ) : ℤ) * A i j) = 2 * N := by
    have := hnorm.symm.trans hN
    exact_mod_cast this
  have hQx : Q (finZModEquiv ι p x) = ((b * N : ℤ) : ZMod p) := by
    rw [hQapp]
    simp only [finZModEquiv, Equiv.coe_fn_mk, S]
    have : (∑ i, ∑ j, ((x i : ℕ) : ZMod p) * ((x j : ℕ) : ZMod p) * (⅟2 * ((A i j : ℤ) : ZMod p))) =
        ⅟2 * (((∑ i, ∑ j, ((x i : ℕ) : ℤ) * ((x j : ℕ) : ℤ) * A i j : ℤ)) : ZMod p) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hint2]
    push_cast
    rw [invOf_eq_inv]
    field_simp
  rw [hQx, ZMod.stdAddChar_coe]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  congr 1
  rw [hN]
  push_cast
  field_simp

end RH.LevelTheta
