import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35

variable {N L : ℕ} [NeZero L] {β p A : ℝ} {f : LatticeConfig N L → ℝ}

/-- Put the full Gibbs density into a nonnegative amplitude before taking its p-th power. -/
noncomputable def wilsonWeighted (β p : ℝ) (f : LatticeConfig N L → ℝ)
    (U : LatticeConfig N L) : ℝ :=
  f U * Real.exp (-wilsonAction N L β U / p)

private theorem exp_div_rpow (x p : ℝ) (hp : 0 < p) :
    (Real.exp (-x / p)) ^ p = Real.exp (-x) := by
  rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne']

private theorem integral_le_of_root {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} (hp : 0 < p) (hn : ∀ᵐ u ∂μ, 0 ≤ F u)
    (h : (∫ u, F u ∂μ) ^ (1 / p) ≤ A) :
    (∫ u, F u ∂μ) ≤ A ^ p := by
  have hi := integral_nonneg_of_ae hn
  have hd := Real.rpow_le_rpow (Real.rpow_nonneg hi _) h hp.le
  rwa [one_div, Real.rpow_inv_rpow hi hp.ne'] at hd

/-- Exact identity at all real couplings. Finiteness on the Haar side also certifies
the integrability of the canonical Wilson numerator. -/
theorem wilson_moment_eq_weighted (β : ℝ) (hp : 0 < p)
    (hn : ∀ᵐ U ∂latticeHaar N L, 0 ≤ f U)
    (hi : Integrable (fun U => wilsonWeighted β p f U ^ p) (latticeHaar N L)) :
    Integrable (fun U => f U ^ p * Real.exp (-wilsonAction N L β U)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun U => f U ^ p) =
        (∫ U, wilsonWeighted β p f U ^ p ∂latticeHaar N L) / wilsonPartitionFunction N L β := by
  have he : (fun U => wilsonWeighted β p f U ^ p) =ᵐ[latticeHaar N L]
      (fun U => f U ^ p * Real.exp (-wilsonAction N L β U)) := by
    filter_upwards [hn] with U hU
    rw [wilsonWeighted, Real.mul_rpow hU (Real.exp_pos _).le, exp_div_rpow _ p hp]
  exact ⟨hi.congr he, congrArg (· / wilsonPartitionFunction N L β) (integral_congr_ae he.symm)⟩

theorem wilson_of_weighted_moment (hp : 0 < p)
    (hn : ∀ᵐ U ∂latticeHaar N L, 0 ≤ f U)
    (hi : Integrable (fun U => wilsonWeighted β p f U ^ p) (latticeHaar N L))
    (h : (∫ U, wilsonWeighted β p f U ^ p ∂latticeHaar N L) ^ (1 / p) ≤ A) :
    Integrable (fun U => f U ^ p * Real.exp (-wilsonAction N L β U)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun U => f U ^ p) ≤ A ^ p / wilsonPartitionFunction N L β := by
  obtain ⟨hf, he⟩ := wilson_moment_eq_weighted β hp hn hi
  refine ⟨hf, he.trans_le (div_le_div_of_nonneg_right
    (integral_le_of_root hp ?_ h) (wilsonPartitionFunction_pos N L β).le)⟩
  filter_upwards [hn] with U hU
  exact Real.rpow_nonneg (mul_nonneg hU (Real.exp_pos _).le) _

/-- The same-exponent comparison pays 1/Z. The missing coefficient in the
numerator is at most one by the unitary trace bound for *each* plaquette. -/
theorem wilson_of_haar_moment (hN : 0 < N) (hβ : 0 ≤ β) (hp : 0 < p)
    (hn : ∀ᵐ U ∂latticeHaar N L, 0 ≤ f U)
    (hi : Integrable (fun U => f U ^ p) (latticeHaar N L))
    (h : (∫ U, f U ^ p ∂latticeHaar N L) ^ (1 / p) ≤ A) :
    Integrable (fun U => f U ^ p * Real.exp (-wilsonAction N L β U)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun U => f U ^ p) ≤ A ^ p / wilsonPartitionFunction N L β := by
  have hw (U : LatticeConfig N L) : Real.exp (-wilsonAction N L β U) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    refine mul_nonneg hβ (Finset.sum_nonneg fun x _ => ?_)
    unfold localWilsonDensity
    refine Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
    exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mpr
      ((le_abs_self _).trans (abs_re_trace_le (plaquetteHolonomy U x μ ν))))
  have hn' := hn.mono fun _ hu => Real.rpow_nonneg hu p
  have hle : ∀ᵐ U ∂latticeHaar N L, f U ^ p * Real.exp (-wilsonAction N L β U) ≤ f U ^ p :=
    hn'.mono fun U hU => mul_le_of_le_one_right hU (hw U)
  have hfi : Integrable (fun U => f U ^ p * Real.exp (-wilsonAction N L β U)) (latticeHaar N L) := by
    have hc := Real.continuous_exp.comp (wilsonAction_continuous N L β).neg
    refine hi.mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards [hn', hle] with U hU hleU
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hU (Real.exp_pos _).le)]
  exact ⟨hfi, div_le_div_of_nonneg_right
    ((integral_mono_ae hfi hi hle).trans (integral_le_of_root hp hn' h))
    (wilsonPartitionFunction_pos N L β).le⟩

/-- Hölder transfer from the ordinary, untilted fourth moment to the cubic Wilson
moment, for either sign of β. No bound on the partition function is substituted. -/
theorem wilson_cubic_of_haar_fourth (β : ℝ)
    (hn : ∀ᵐ U ∂latticeHaar N L, 0 ≤ f U)
    (hm : AEStronglyMeasurable f (latticeHaar N L))
    (hi : Integrable (fun U => f U ^ (4 : ℝ)) (latticeHaar N L))
    (h : (∫ U, f U ^ (4 : ℝ) ∂latticeHaar N L) ^ (1 / (4 : ℝ)) ≤ A) :
    Integrable (fun U => f U ^ 3 * Real.exp (-wilsonAction N L β U)) (latticeHaar N L) ∧
      wilsonExpectation N L β (fun U => f U ^ 3) ≤
        A ^ 3 * wilsonPartitionFunction N L (4 * β) ^ (1 / (4 : ℝ)) /
          wilsonPartitionFunction N L β := by
  let F := fun U => f U ^ 3
  let w := fun U => Real.exp (-wilsonAction N L β U)
  have hc : Real.HolderConjugate (4/3) 4 := by rw [Real.holderConjugate_iff]; norm_num
  have hF : 0 ≤ᵐ[latticeHaar N L] F := hn.mono fun _ hu => pow_nonneg hu 3
  have hw : 0 ≤ᵐ[latticeHaar N L] w := Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hF4 : (fun U => F U ^ (4 / 3 : ℝ)) =ᵐ[latticeHaar N L] (fun U => f U ^ (4 : ℝ)) := by
    filter_upwards [hn] with U hU
    unfold F
    rw [← Real.rpow_natCast_mul hU]
    norm_num
  have hFmem : MemLp F (ENNReal.ofReal (4 / 3)) (latticeHaar N L) := by
    have hq : 0 < (4 / 3 : ℝ) := by norm_num
    have hq' := ENNReal.ofReal_ne_zero_iff.mpr hq
    have hFm : AEStronglyMeasurable F (latticeHaar N L) := hm.pow 3
    rw [← memLp_norm_rpow_iff hFm hq' ENNReal.ofReal_ne_top,
      ENNReal.div_self hq' ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
      ENNReal.toReal_ofReal hq.le]
    refine hi.congr ?_
    filter_upwards [hF4, hF] with U he hU
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F U from hU)]
    exact he.symm
  have hwmem : MemLp w (ENNReal.ofReal 4) (latticeHaar N L) := by
    have hwc : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous N L β).neg
    exact hwc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw4 : (fun U => w U ^ (4 : ℝ)) = fun U => Real.exp (-wilsonAction N L (4 * β) U) := by
    funext U
    unfold w wilsonAction
    rw [← Real.exp_mul]
    congr 1
    ring
  have := hc.ennrealOfReal
  refine ⟨hFmem.integrable_mul hwmem, div_le_div_of_nonneg_right ?_
    (wilsonPartitionFunction_pos N L β).le⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc hF hw hFmem hwmem
  rw [integral_congr_ae hF4, hw4] at hh
  have hn4 := integral_nonneg_of_ae (hn.mono fun _ hu => Real.rpow_nonneg hu (4 : ℝ))
  refine hh.trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (wilsonPartitionFunction_pos N L (4 * β)).le _))
  have he : 1 / (4 / 3 : ℝ) = (1 / 4 : ℝ) * (↑(3 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_mul_natCast hn4]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hn4 _) h _

end R35
