import Vendor.Whole.Jan01.CuspBridge.LFactorUnique
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.DeltaHalfMulUnrTorus

/-!
# Cusp bridge, part B5: norms and the Haar modulus on `K_v`, in constantterm/gln's normalisation

Tom, 2027-01-01: "do the bridge". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

`K_v = v.adicCompletion K`, `q = N v`, `μ` any additive Haar measure on `K_v`. gln's norm on `K_v` is `‖x‖ = q^{−ord x}`
(Mathlib's `FinitePlace.norm_def`). In this file:

* §1 `norm_eq_log`, `norm_eq_zpow`, `norm_unif`, `exists_unif`, `norm_add_le_max'`, `norm_eq_of_norm_sub_lt`: every `x ≠ 0`
  has `‖x‖ = q^k`, `k ∈ ℤ`; a gln uniformizer (`Unif v ϖ`) exists and has `‖ϖ‖ = q⁻¹`; the norm is ultrametric.
  `instProperSpace`: `K_v` is proper.
* §2 `haarChar_unif`: **the Haar modulus of a uniformizer is `q⁻¹`**, from Alpöge's compiled `nabs_completion`
  (`Ports/AlpogeRow0b/.../DivisorProofs/DeltaHalfMulUnrTorus.lean`: `distribHaarChar K_v x = q^{log v(x)}`);
  `map_unif_inv`, `integral_comp_unif_inv`: `∫ f(ϖ⁻¹x) dμ = q⁻¹ ∫ f dμ` for every `f` and every Haar `μ`.

**Not written** (stopped on the coordinator's order, 2027-01-01): Tate's unramified computation of the zeta integral
`Z(Φ, s) = ∫ χ(x) Φ(x) e^{(s−1) log ‖x‖} dμ` (that `(1 − a q^{−s}) Z(Φ, s)` is a Laurent polynomial in `q^{−s}`), and its
transfer to gln's `1×1` matrices, `isLFactor_of_unram` (`IsLFactor {a} C` for unramified coefficients). Neither is in this file.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial MeasureTheory Filter Topology
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open RH.GLnGalois.GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open scoped NNReal ENNReal Pointwise

namespace RH.CuspBridge.LFactor

variable {K : Type} [Field K] [NumberField K] (v : Pl K)

/-! ## 1. Norms on `K_v` -/

section norms

theorem q_eq : q v = ((Ideal.absNorm v.asIdeal : ℝ≥0) : ℝ) := by
  unfold q; push_cast; rfl

theorem norm_eq_toNNReal (x : v.adicCompletion K) :
    ‖x‖ = (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (Valued.v x) : ℝ) :=
  NumberField.FinitePlace.norm_def v x

theorem norm_eq_log {x : v.adicCompletion K} (hx : x ≠ 0) : ‖x‖ = q v ^ (WithZero.log (Valued.v x)) := by
  have h0 : (Valued.v x : WithZero (Multiplicative ℤ)) ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [norm_eq_toNNReal, WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow, ← q_eq,
    WithZero.toAdd_unzero_eq_log]

theorem norm_eq_zpow {x : v.adicCompletion K} (hx : x ≠ 0) : ∃ k : ℤ, ‖x‖ = q v ^ k :=
  ⟨_, norm_eq_log v hx⟩

theorem norm_unif {ϖ : (v.adicCompletion K)ˣ} (hϖ : Unif v ϖ) : ‖(ϖ : v.adicCompletion K)‖ = (q v)⁻¹ := by
  rw [norm_eq_log v ϖ.ne_zero, hϖ, WithZero.log_exp, zpow_neg_one]

theorem exists_unif : ∃ ϖ : (v.adicCompletion K)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v (WithZero.exp (-1 : ℤ))
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hπ.symm.trans (map_zero _))
  exact ⟨Units.mk0 π hπ0, hπ⟩

theorem norm_add_le_max' (x y : v.adicCompletion K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [norm_eq_toNNReal, norm_eq_toNNReal, norm_eq_toNNReal, ← NNReal.coe_max, NNReal.coe_le_coe]
  have hmono := (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone
  refine (hmono (Valuation.map_add _ x y)).trans ?_
  rw [hmono.map_max]

theorem norm_eq_of_norm_sub_lt {x y : v.adicCompletion K} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  apply le_antisymm
  · have := norm_add_le_max' v x (y - x)
    rw [add_sub_cancel] at this
    exact this.trans (max_le le_rfl h.le)
  · have := norm_add_le_max' v y (x - y)
    rw [add_sub_cancel] at this
    rcases le_max_iff.1 this with h' | h'
    · exact h'
    · rw [norm_sub_rev] at h'; exact absurd h' (not_le.2 h)

instance instProperSpace : ProperSpace (v.adicCompletion K) := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  letI : NontriviallyNormedField (v.adicCompletion K) :=
    { (inferInstance : NormedField (v.adicCompletion K)) with
      non_trivial := ⟨((ϖ⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K), by
        rw [Units.val_inv_eq_inv_val, norm_inv, norm_unif v hϖ, inv_inv]; exact one_lt_q v⟩ }
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _

end norms

/-! ## 2. The Haar modulus of a uniformizer -/

section modulus

attribute [local instance] RH.GLnGalois.GeneralLinearForms.MainStatements₂.borelLocal

/-- **The Haar modulus of a uniformizer is `q⁻¹`** (Alpöge's `nabs_completion`). -/
theorem haarChar_unif {ϖ : (v.adicCompletion K)ˣ} (hϖ : Unif v ϖ) :
    ((distribHaarChar (v.adicCompletion K) ϖ : ℝ≥0) : ℝ) = (q v)⁻¹ := by
  have h := GlobalTheory.LGrp.BorelCompletion.nabs_completion v ϖ
  simp only [GlobalTheory.SplitWeil.nabs] at h
  rw [h, hϖ, WithZero.log_exp, zpow_neg_one]
  rfl

variable (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]

theorem map_unif_inv {ϖ : (v.adicCompletion K)ˣ} (hϖ : Unif v ϖ) :
    μ.map (fun x => (ϖ⁻¹ : (v.adicCompletion K)ˣ) • x) =
      ((distribHaarChar (v.adicCompletion K) ϖ : ℝ≥0) : ℝ≥0∞) • μ := by
  ext S hS
  rw [Measure.map_apply (measurable_const_smul _) hS, Measure.smul_apply, smul_eq_mul,
    distribHaarChar_mul μ ϖ S]
  congr 1
  ext x
  simp only [Set.mem_preimage]
  exact (Set.mem_smul_set_iff_inv_smul_mem).symm

/-- **`∫ f(ϖ⁻¹ x) dμ = q⁻¹ ∫ f dμ`.** -/
theorem integral_comp_unif_inv {ϖ : (v.adicCompletion K)ˣ} (hϖ : Unif v ϖ) (f : v.adicCompletion K → ℂ) :
    ∫ x, f ((ϖ⁻¹ : (v.adicCompletion K)ˣ) • x) ∂μ = ((q v)⁻¹ : ℝ) • ∫ x, f x ∂μ := by
  let e : v.adicCompletion K ≃ᵐ v.adicCompletion K :=
    (Homeomorph.smul (ϖ⁻¹ : (v.adicCompletion K)ˣ)).toMeasurableEquiv
  have he : (e : v.adicCompletion K → v.adicCompletion K) = fun x => (ϖ⁻¹ : (v.adicCompletion K)ˣ) • x := rfl
  change ∫ x, f (e x) ∂μ = _
  rw [← integral_map_equiv e f, he, map_unif_inv v μ hϖ, integral_smul_measure, ← haarChar_unif v hϖ]
  rfl

end modulus

end RH.CuspBridge.LFactor

#print axioms RH.CuspBridge.LFactor.integral_comp_unif_inv
