import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairScale
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairReadings
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairScalar

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35.Pair

variable {L : ℕ} [NeZero L] {β p : ℝ} {μ ν ρ : Fin 4}

/-- The spin-zero subtraction leaves the complete positive-spin budget,
scaled by the squared Haar norm of the neighboring Wilson density. -/
theorem remOff_eq (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    (readings β x μ ν ρ p).remOff p = Real.sqrt (M β) * wilsonLp1c β p := by
  rw [remOff_explicit hL hβ x hμν hμρ hρν,
    lp1c_scale _ _ _ _ _ hp (zero_le_one.trans (one_lt_M hβ).le) (sq_nonneg _) (sq_nonneg _)]
  rfl

/-- Mixed moment with product Haar as the outer law. -/
theorem haar_mixed_remOff (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    Integrable (fun U => mixedNorm β x μ ν ρ U ^ p) (latticeHaar 2 L) ∧
    (∫ U, mixedNorm β x μ ν ρ U ^ p ∂(latticeHaar 2 L)) ^ (1 / p) ≤
      (readings β x μ ν ρ p).remOff p := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hn (U : LatticeConfig 2 L) : 0 ≤ wilsonFaceMagnitude β x μ ν U := abs_nonneg _
  have hm := Real.sqrt_nonneg (M β)
  have hi : 0 ≤ ∫ U, wilsonFaceMagnitude β x μ ν U ^ p ∂(latticeHaar 2 L) :=
    integral_nonneg fun U => Real.rpow_nonneg (hn U) p
  obtain ⟨hf, ha⟩ := wilson_face_haar_lp1c hL hβ hp x hμν
  simp only [mixedNorm_eq hL β x hμν hμρ hρν, remOff_eq hL hβ hp x hμν hμρ hρν,
    Real.mul_rpow hm (hn _)]
  refine ⟨hf.const_mul _, ?_⟩
  rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hm _) hi, one_div,
    Real.rpow_rpow_inv hm hp0.ne']
  rw [one_div] at ha
  exact mul_le_mul_of_nonneg_left ha hm

/-- The inner Haar square mean on the private ρ link is taken before
the full interacting Wilson expectation. The bound has no volume factor. -/
theorem wilson_mixed_remOff (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    Integrable (fun U => mixedNorm β x μ ν ρ U ^ p *
      Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
    wilsonExpectation 2 L β (fun U => mixedNorm β x μ ν ρ U ^ p) ≤
      Real.exp (6 * β) / Zβ (6 * β) * (readings β x μ ν ρ p).remOff p ^ p := by
  have hp0 : 0 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hn (U : LatticeConfig 2 L) : 0 ≤ wilsonFaceMagnitude β x μ ν U := abs_nonneg _
  have ha : 0 ≤ wilsonLp1c β p := le_trans
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    (wilson_plaquette_lp1c hβ hp).2
  have hm := Real.sqrt_nonneg (M β)
  simp only [mixedNorm_eq hL β x hμν hμρ hρν, remOff_eq hL hβ hp x hμν hμρ hρν,
    Real.mul_rpow hm (hn _), Real.mul_rpow hm ha, mul_assoc]
  refine ⟨(wilson_face_integrable β hp0 x μ ν).const_mul _, ?_⟩
  have h := mul_le_mul_of_nonneg_left (wilson_face_local_moment hL hβ hp x hμν)
    (Real.rpow_nonneg hm p)
  unfold wilsonExpectation at h ⊢
  simp_rw [mul_assoc, integral_const_mul, mul_div_assoc]
  rw [mul_left_comm _ (Real.sqrt (M β) ^ p)]
  exact h

/-- Express the scalar estimate using the same measured off-corner readings.
The extra factor controls the p-th moment of the second face. -/
theorem wilson_scalar_remOff (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    let a := (readings β x μ ν ρ p).remOff p / Real.sqrt (M β)
    wilsonExpectation 2 L β (fun U => |residual β x μ ν ρ U| ^ p) ≤
      (Real.exp (6 * β) / Zβ (6 * β)) ^ 2 * a ^ p * (1 + a) ^ p := by
  have hm : 0 < Real.sqrt (M β) := Real.sqrt_pos_of_pos (zero_lt_one.trans (one_lt_M hβ))
  dsimp only
  rw [remOff_eq hL hβ hp x hμν hμρ hρν, mul_comm (Real.sqrt (M β)),
    mul_div_cancel_right₀ _ hm.ne']
  exact wilson_scalar_moment hL hβ hp x hμν hμρ hρν

end R35.Pair
