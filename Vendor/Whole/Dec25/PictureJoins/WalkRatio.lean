import Vendor.Nov17.LatticeClasses
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Dec23.TransferOperator.KernelGap
import Vendor.Whole.Dec24.TransferCluster.VacuumCluster
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Brandt walk's gap in the transfer operator's own definition

The Brandt walk of supersingular curves (`YangMills.HalfStepFamily`) and the Yang–Mills transfer operator are one kind of
object: a symmetric step with a vacuum. The transfer operator's gap is `RH.TransferOperator.HasRatio T r`: `T Ω = λ Ω` with
`λ > 0`, `‖Ω‖ = 1`, and `‖T f‖ ≤ r λ ‖f‖` for every `f ⊥ Ω`. This file states the Brandt walk's gap in that definition.

* `stepEntry`, `halfStepCLM`: the averaged half-step on `EuclideanSpace ℝ ι`, with entries
  `√(mass i) · count i j / (√(mass j) · (q + 1))` (`halfStepCLM_apply`), and `halfStepCLM_frame`: it is the average
  `u ↦ (∑ⱼ count i j · uⱼ)/(q + 1)` seen through `u ↦ √mass · u`, which carries the masses' inner product to the usual one.
* `halfStep_hasRatio`: with the bound of Ramanujan, `HasRatio (halfStepCLM F) F.r`, `F.r = 2√q/(q + 1)`. The vacuum is the
  constant observable, with `λ = 1`.
* `halfStep_cluster`: `RH.TransferCluster.hasRatio_cluster`, the transfer operator's decay of correlations, applied to the
  Brandt step.
* `brandt_hasRatio_every_level`, `brandt_cluster_every_level`: both at every prime level `p` and every prime `ℓ ≠ p`, for the
  family of `RH.FltInputs.ramanujan_every_level`, whose bound of Ramanujan is proved.

What is assumed and what is not: `HasRatio` asks nothing about the sign of `T`. The Brandt step has nonnegative entries, but
as an operator it can have negative eigenvalues (level 11, `q = 2`: `-2/3`), so it is not a positive operator in general.

Sources: the four lemmas `stepEntry_symm`, `sum_stepEntry_sqrt`, `sum_stepEntry_sq_le` and the entries are ym_gap's
`YangMills.ClassCount.symR_symm`, `symR_vac`, `sym_contracts_real`, `symR` (`.lake/ym_gap/YMGap/ClassCount.lean`, there on
the way to the complex space), carried to this pin.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PictureJoins

open RH.TransferOperator (HasRatio)
open YangMills (HalfStepFamily)

variable {ι : Type*} [Fintype ι]

/-- The entry of the averaged half-step in the frame of the masses: `√(mass i) · count i j / (√(mass j) · (q + 1))`. It is
the Brandt matrix divided by `q + 1` and conjugated by the square roots of the masses. -/
def stepEntry (F : HalfStepFamily ι) (i j : ι) : ℝ :=
  Real.sqrt (F.mass i) * (F.count i j : ℝ) / (Real.sqrt (F.mass j) * ((F.q : ℝ) + 1))

/-- The matrix is symmetric: this is Eichler's balance `mass i · count i j = mass j · count j i`. -/
theorem stepEntry_symm (F : HalfStepFamily ι) (i j : ι) : stepEntry F i j = stepEntry F j i := by
  unfold stepEntry
  have e1 : Real.sqrt (F.mass i) * Real.sqrt (F.mass i) = F.mass i := Real.mul_self_sqrt (F.mass_pos i).le
  have e2 : Real.sqrt (F.mass j) * Real.sqrt (F.mass j) = F.mass j := Real.mul_self_sqrt (F.mass_pos j).le
  have ha : 0 < Real.sqrt (F.mass i) := Real.sqrt_pos.mpr (F.mass_pos i)
  have hb : 0 < Real.sqrt (F.mass j) := Real.sqrt_pos.mpr (F.mass_pos j)
  have hQ : 0 < (F.q : ℝ) + 1 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((F.q : ℝ) + 1) * (F.count i j : ℝ) * e1 - ((F.q : ℝ) + 1) * (F.count j i : ℝ) * e2
    + ((F.q : ℝ) + 1) * F.balance i j

/-- The matrix on `√mass · u` is `√mass` times the average of `u` over the `q + 1` half-steps. -/
theorem sum_stepEntry_mul (F : HalfStepFamily ι) (u : ι → ℝ) (i : ι) :
    ∑ j, stepEntry F i j * (Real.sqrt (F.mass j) * u j) =
      Real.sqrt (F.mass i) * ((∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1)) := by
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : Real.sqrt (F.mass j) ≠ 0 := (Real.sqrt_pos.mpr (F.mass_pos j)).ne'
  have hQ : (F.q : ℝ) + 1 ≠ 0 := by positivity
  unfold stepEntry
  field_simp

/-- The matrix fixes `√mass`: this is Ward, every row of the Brandt matrix sums to `q + 1`. -/
theorem sum_stepEntry_sqrt (F : HalfStepFamily ι) (i : ι) :
    ∑ j, stepEntry F i j * Real.sqrt (F.mass j) = Real.sqrt (F.mass i) := by
  have h := sum_stepEntry_mul F (fun _ => 1) i
  have hw : ∑ j, (F.count i j : ℝ) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward i
  have hQ : (F.q : ℝ) + 1 ≠ 0 := by positivity
  simpa [hw, div_self hQ] using h

/-- **The bound of Ramanujan in the frame of the masses**: off `√mass` the square norm shrinks by `4q/(q + 1)²`. -/
theorem sum_stepEntry_sq_le (F : HalfStepFamily ι) (hR : F.Ramanujan) (y : ι → ℝ)
    (hy : ∑ i, Real.sqrt (F.mass i) * y i = 0) :
    ∑ i, (∑ j, stepEntry F i j * y j) ^ 2 ≤ F.kappa * ∑ i, y i ^ 2 := by
  have hsq : ∀ j, Real.sqrt (F.mass j) ≠ 0 := fun j => (Real.sqrt_pos.mpr (F.mass_pos j)).ne'
  obtain ⟨u, rfl⟩ : ∃ u : ι → ℝ, y = fun j => Real.sqrt (F.mass j) * u j :=
    ⟨fun j => y j / Real.sqrt (F.mass j), funext fun j => (mul_div_cancel₀ _ (hsq j)).symm⟩
  have hu : ∑ i, F.mass i * u i = 0 := by
    rw [← hy]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (F.mass_pos i).le]
  have hQ : (0 : ℝ) < ((F.q : ℝ) + 1) ^ 2 := by positivity
  have e1 : ∑ i, (∑ j, stepEntry F i j * (Real.sqrt (F.mass j) * u j)) ^ 2 =
      (∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2) / ((F.q : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_stepEntry_mul, mul_pow, div_pow, Real.sq_sqrt (F.mass_pos i).le, mul_div_assoc]
  have e2 : ∑ i, (Real.sqrt (F.mass i) * u i) ^ 2 = ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (F.mass_pos i).le]
  rw [e1, e2, HalfStepFamily.kappa, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hR u hu) hQ.le

variable [DecidableEq ι]

/-- **The averaged half-step of a family as an operator** on `EuclideanSpace ℝ ι`: the matrix `stepEntry F`. -/
def halfStepCLM (F : HalfStepFamily ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.of (stepEntry F))

/-- The entries of the operator: the Brandt matrix over `q + 1`, conjugated by the square roots of the masses. -/
theorem halfStepCLM_apply (F : HalfStepFamily ι) (f : EuclideanSpace ℝ ι) (i : ι) :
    halfStepCLM F f i =
      ∑ j, Real.sqrt (F.mass i) * (F.count i j : ℝ) / (Real.sqrt (F.mass j) * ((F.q : ℝ) + 1)) * f j := rfl

/-- **The operator is the average over the half-steps**, seen through `u ↦ √mass · u`. -/
theorem halfStepCLM_frame (F : HalfStepFamily ι) (u : ι → ℝ) :
    halfStepCLM F (WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * u i) =
      WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * ((∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1)) := by
  ext i
  exact sum_stepEntry_mul F u i

omit [DecidableEq ι] in
/-- The frame `u ↦ √mass · u` carries the inner product weighted by the masses to the usual one. -/
theorem inner_frame (F : HalfStepFamily ι) (u v : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * u i : EuclideanSpace ℝ ι)
      (WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * v i) = ∑ i, F.mass i * (u i * v i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Real.mul_self_sqrt (F.mass_pos i).le
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination (u i * v i) * h

/-- The half-step is symmetric. -/
theorem halfStepCLM_symm (F : HalfStepFamily ι) :
    (halfStepCLM F : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := by
  refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
  ext i j
  exact (star_trivial (stepEntry F j i)).trans (stepEntry_symm F j i)

/-- **The vacuum of the walk**: the constant observable in the frame of the masses, `√(mass i)/√(∑ mass)`. -/
def vacuum (F : HalfStepFamily ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * (Real.sqrt (∑ k, F.mass k))⁻¹

omit [DecidableEq ι] in
theorem norm_vacuum [Nonempty ι] (F : HalfStepFamily ι) : ‖vacuum F‖ = 1 := by
  have hM : 0 < ∑ k, F.mass k := Finset.sum_pos (fun i _ => F.mass_pos i) Finset.univ_nonempty
  have h : ‖vacuum F‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, vacuum, inner_frame, ← Finset.sum_mul, ← mul_inv, Real.mul_self_sqrt hM.le,
      mul_inv_cancel₀ hM.ne']
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- The half-step fixes the vacuum. -/
theorem halfStepCLM_vacuum (F : HalfStepFamily ι) : halfStepCLM F (vacuum F) = vacuum F := by
  ext i
  change ∑ j, stepEntry F i j * (Real.sqrt (F.mass j) * (Real.sqrt (∑ k, F.mass k))⁻¹) =
    Real.sqrt (F.mass i) * (Real.sqrt (∑ k, F.mass k))⁻¹
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, sum_stepEntry_sqrt]

/-- **Off the vacuum the half-step shrinks every vector by `2√q/(q + 1)`.** -/
theorem norm_halfStepCLM_le [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (f : EuclideanSpace ℝ ι)
    (hf : inner ℝ (vacuum F) f = 0) : ‖halfStepCLM F f‖ ≤ F.r * ‖f‖ := by
  have hM : 0 < ∑ k, F.mass k := Finset.sum_pos (fun i _ => F.mass_pos i) Finset.univ_nonempty
  have hc : (Real.sqrt (∑ k, F.mass k))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hM).ne'
  have h0 : ∑ i, Real.sqrt (F.mass i) * f i = 0 := by
    have h1 : inner ℝ (vacuum F) f = (Real.sqrt (∑ k, F.mass k))⁻¹ * ∑ i, Real.sqrt (F.mass i) * f i := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, vacuum]
      ring
    rw [h1] at hf
    exact (mul_eq_zero.mp hf).resolve_left hc
  have hn : ∀ g : EuclideanSpace ℝ ι, ‖g‖ ^ 2 = ∑ i, g i ^ 2 := fun g => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have h2 : ‖halfStepCLM F f‖ ^ 2 ≤ (F.r * ‖f‖) ^ 2 := by
    rw [mul_pow, F.r_sq_vendored, hn, hn]
    exact sum_stepEntry_sq_le F hR (fun i => f i) h0
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg F.r_nonneg_vendored (norm_nonneg f)) two_ne_zero).mp h2

/-- **The Brandt walk is a step with a vacuum, in the transfer operator's own definition.** For a family of lattice classes
with the bound of Ramanujan, the averaged half-step has the spectral ratio `F.r = 2√q/(q + 1)`: the constants are the
vacuum, with eigenvalue `1`, and everything orthogonal to them shrinks by that ratio. -/
theorem halfStep_hasRatio [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) : HasRatio (halfStepCLM F) F.r :=
  ⟨1, vacuum F, one_pos, norm_vacuum F, by rw [halfStepCLM_vacuum, one_smul],
    fun f hf => by simpa using norm_halfStepCLM_le F hR f hf⟩

omit [DecidableEq ι] in
/-- The ratio is less than one as soon as `q > 1`, so the bound is a gap: `1 - 2√q/(q + 1) = (√q - 1)²/(q + 1)`. -/
theorem r_lt_one (F : HalfStepFamily ι) (hq : 1 < F.q) : F.r < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt F.q := by
    rw [Real.lt_sqrt zero_le_one]
    exact_mod_cast (by simpa using hq : 1 ^ 2 < F.q)
  have h2 : 0 < 1 - F.r := by
    rw [F.one_sub_r_vendored]
    have : 0 < Real.sqrt F.q - 1 := by linarith
    positivity
  linarith

/-- **Decay of correlations of the Brandt walk**, by the transfer operator's theorem
`RH.TransferCluster.hasRatio_cluster`: after `t` half-steps the correlation of two observables is within
`(2√q/(q + 1))^t ‖φ‖ ‖ψ‖` of its vacuum value. -/
theorem halfStep_cluster [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (φ ψ : EuclideanSpace ℝ ι) (t : ℕ) :
    |inner ℝ φ ((halfStepCLM F ^ t) ψ) - inner ℝ φ (vacuum F) * inner ℝ (vacuum F) ψ| ≤ F.r ^ t * ‖φ‖ * ‖ψ‖ := by
  have h := RH.TransferCluster.hasRatio_cluster (halfStepCLM_symm F) one_pos F.r_nonneg_vendored (norm_vacuum F)
    (by rw [halfStepCLM_vacuum, one_smul]) (fun f hf => by simpa using norm_halfStepCLM_le F hR f hf) φ ψ t
  simpa using h

/-! ### Every prime level -/

section everyLevel

open ModularCurve

/-- There is a supersingular curve at every prime level, so the walk has a vacuum
(`RH.FltInputs.modularCurve_ssPlaces_nonempty`). -/
theorem nonempty_ssPlaces (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] : Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  exact (RH.FltInputs.modularCurve_ssPlaces_nonempty p 1 hp.not_dvd_one (IsLocalRing.ResidueField A)).to_subtype

/-- **The supersingular Hecke step has the transfer operator's gap at every prime level.** For a prime `p`, a valuation ring
`A` of `ℚ̄` over `p` and a prime `ℓ ≠ p` there is a half-step family on the supersingular places mod `p` with norm `ℓ`, counts
the transposed supersingular Hecke matrix and masses the inverse widths, whose averaged step has
`HasRatio (halfStepCLM F) (2√ℓ/(ℓ + 1))`, and this ratio is less than one. The bound of Ramanujan is
`RH.FltInputs.ramanujan_every_level`; the two integrality hypotheses are that theorem's own. -/
theorem brandt_hasRatio_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      HasRatio (halfStepCLM F) (2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1)) ∧
      2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1) < 1 := by
  have := nonempty_ssPlaces p hp A hA
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have hr : F.r = 2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1) := by rw [HalfStepFamily.r, hq]
  exact ⟨F, hq, hc, hm, hr ▸ halfStep_hasRatio F hR, hr ▸ r_lt_one F (hq ▸ ℓ.2.one_lt)⟩

/-- **Correlations on the supersingular curves decay at every prime level**: `RH.TransferCluster.hasRatio_cluster`, the
theorem that turns the lattice transfer operator's gap into decay of correlations, applied to the same step. After `t`
half-steps of norm `ℓ` the correlation is within `(2√ℓ/(ℓ + 1))^t ‖φ‖ ‖ψ‖` of its vacuum value. -/
theorem brandt_cluster_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      ∀ (φ ψ : EuclideanSpace ℝ ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) (t : ℕ),
        |inner ℝ φ ((halfStepCLM F ^ t) ψ) - inner ℝ φ (vacuum F) * inner ℝ (vacuum F) ψ| ≤
          (2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1)) ^ t * ‖φ‖ * ‖ψ‖ := by
  have := nonempty_ssPlaces p hp A hA
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have hr : F.r = 2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1) := by rw [HalfStepFamily.r, hq]
  exact ⟨F, hq, hc, hm, fun φ ψ t => hr ▸ halfStep_cluster F hR φ ψ t⟩

/-- **The Brandt step's gap at every prime level, with no hypothesis left**: `brandt_hasRatio_every_level` with the two
integrality hypotheses supplied by `RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional` and
`modularCurve_heckeBetaCIntegral_unconditional`. For every prime `p`, every place of `ℚ̄` over `p` and every prime `ℓ ≠ p`,
the supersingular Hecke step at `ℓ` is a step with a vacuum whose ratio, in the transfer operator's definition, is
`2√ℓ/(ℓ + 1) < 1`. -/
theorem brandt_hasRatio_every_level_supplied (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      HasRatio (halfStepCLM F) (2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1)) ∧
      2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1) < 1 :=
  brandt_hasRatio_every_level p hp A hA ℓ hℓp _ _

/-- **Correlations on the supersingular curves decay at every prime level, with no hypothesis left.** -/
theorem brandt_cluster_every_level_supplied (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      ∀ (φ ψ : EuclideanSpace ℝ ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) (t : ℕ),
        |inner ℝ φ ((halfStepCLM F ^ t) ψ) - inner ℝ φ (vacuum F) * inner ℝ (vacuum F) ψ| ≤
          (2 * Real.sqrt (ℓ : ℕ) / (((ℓ : ℕ) : ℝ) + 1)) ^ t * ‖φ‖ * ‖ψ‖ :=
  brandt_cluster_every_level p hp A hA ℓ hℓp _ _

end everyLevel

end RH.PictureJoins
