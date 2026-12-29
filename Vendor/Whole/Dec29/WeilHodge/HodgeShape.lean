import Vendor.Whole.Dec29.WeilHodge.PowerSums
import Vendor.Whole.Dec28.FrobeniusCount.HodgeSlope

/-!
# The roots of `x² − a x + q` are the spectrum of the model's Frobenius on `H¹`

Tom, 2026-12-29: "wire it up". `WeilHodge.lean` proves that the port's `H¹` Frobenius multiset of a model of an elliptic
curve `W` is `curveRoots W`, the roots of `x² − a x + q`. That file imports the AxiomWeil port, whose names clash with
grh-compact's and with P2M's `GeometricallyIrreducible.geometricallyConnected`, both in the import closure of the Hodge
model `RH.CMTorus.HodgeRing`. So the join meets in the shared definition `RH.WeilHodge.frobRoots` (`PowerSums.lean`,
imported by both sides). This file is the Hodge side:

* `e_ne_zero`: the forms `(λ − a)αᵢ + βᵢ` are not zero;
* **`frob_sq`**: the model's Frobenius `frob n a q` (`αᵢ ↦ βᵢ`, `βᵢ ↦ −q αᵢ + a βᵢ`) satisfies `F² − aF + q = 0`;
* **`frob_eigen_of_mem_frobRoots`**: every root `z` of `x² − a x + q` has the eigenvector `(z − a)αᵢ + βᵢ`
  (`RH.FrobeniusCount.frobR_eR`);
* **`hasEigenvalue_frob_iff`**: for `n ≥ 1` the eigenvalues of `frob n a q` are exactly the roots of `x² − a x + q`;
* **`frobRoots_eq_holeShape`**, `curveRoots_eq_holeShape`: in the band `a² ≤ 4q` the roots are the hole shape `π` and
  `π̄` (`RH.CMTorus.HodgeRing.holeShape_add_conj`, `holeShape_mul_conj`, `curve_band`);
* **`curve_hasEigenvalue_iff`**: the eigenvalues of the model's Frobenius of `W` on `H¹(Wⁿ)` are `curveRoots W`;
* `tate_on_curveRoots`: for an ordinary `W`, `tate_ordinary` (every Tate class of the model of `Wⁿ` is a product of
  divisor classes) for the Frobenius whose eigenvalues on `H¹` are `curveRoots W`.

With `RH.WeilHodge.weil_H1_eq_curveRoots`: for every smooth proper geometrically irreducible model `V` of `W`, the
eigenvalues of `frob n a q` on `H¹` are the port's `A 1` of `V`, the eigenvalues of Frobenius on `H¹(V_{𝔽̄_q}, ℚ_ℓ)`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial ComplexConjugate RH.CMTorus.HodgeRing RH.FrobeniusCount

namespace RH.WeilHodge

attribute [-instance] Classical.decEq Classical.propDecidable

/-- The forms `ταᵢ + βᵢ` are not zero: their `βᵢ` coordinate is `1`. -/
theorem e_ne_zero (τ : ℂ) {n : ℕ} (i : Fin n) : e n τ i ≠ 0 := by
  intro h
  have h1 := congrFun h (Fin.natAdd n i)
  have hne : Fin.natAdd n i ≠ Fin.castAdd n i := by
    intro h'
    have := congrArg Fin.val h'
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp only [e, α, β, Pi.basisFun_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Pi.zero_apply] at h1
  rw [if_neg hne] at h1
  simp at h1

/-- **The model's Frobenius satisfies its quadratic**: `F² − aF + q = 0` on `H¹(Eⁿ)`. -/
theorem frob_sq (n : ℕ) (a q : ℝ) (v : M n) :
    frob n a q (frob n a q v) - (a : ℂ) • frob n a q v + (q : ℂ) • v = 0 := by
  have hlin : (frob n a q ∘ₗ frob n a q - (a : ℂ) • frob n a q + (q : ℂ) • LinearMap.id) = 0 := by
    refine (bas n).ext fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · change frob n a q (frob n a q (α n i)) - (a : ℂ) • frob n a q (α n i) + (q : ℂ) • α n i = 0
      rw [frob_α, frob_β]
      module
    · change frob n a q (frob n a q (β n i)) - (a : ℂ) • frob n a q (β n i) + (q : ℂ) • β n i = 0
      rw [frob_β, map_add, map_smul, map_smul, frob_α, frob_β]
      module
  have := congrArg (fun f : M n →ₗ[ℂ] M n => f v) hlin
  simpa using this

/-- **Every root of `x² − a x + q` is an eigenvalue of the model's Frobenius**, with eigenvector `(z − a)αᵢ + βᵢ`. -/
theorem frob_eigen_of_mem_frobRoots {a q : ℤ} {z : ℂ} (hz : z ∈ frobRoots a q) {n : ℕ} (i : Fin n) :
    frob n a q (e n (z - a) i) = z • e n (z - a) i := by
  have h := frobRoots_isRoot hz
  have h' : z ^ 2 - (((a : ℝ)) : ℂ) * z + (((q : ℝ)) : ℂ) = 0 := by push_cast; exact h
  have he : e n (z - (a : ℂ)) i = eR ℂ n z (((a : ℝ)) : ℂ) i := by
    rw [← e_eq_eR]
    push_cast
    rfl
  rw [he, frob_eq_frobR]
  exact frobR_eR h' i

/-- `x² − a x + q` is not zero. -/
theorem frobPoly_ne_zero (a q : ℤ) : frobPoly a q ≠ 0 := by
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots a q
  rw [frobPoly_eq hs hm]
  exact mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero β)

/-- **The eigenvalues of the model's Frobenius on `H¹(Eⁿ)`, `n ≥ 1`, are exactly the roots of `x² − a x + q`.** -/
theorem hasEigenvalue_frob_iff {n : ℕ} (hn : 0 < n) (a q : ℤ) (z : ℂ) :
    Module.End.HasEigenvalue (frob n a q) z ↔ z ∈ frobRoots a q := by
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    have hfv : frob n a q v = z • v := Module.End.mem_eigenspace_iff.1 hv.1
    have h := frob_sq n a q v
    rw [hfv, map_smul, hfv, smul_smul] at h
    have h2 : (z * z - (((a : ℤ) : ℝ) : ℂ) * z + (((q : ℤ) : ℝ) : ℂ)) • v = 0 := by
      linear_combination (norm := module) h
    have hs := (smul_eq_zero.1 h2).resolve_right hv.2
    rw [frobRoots, mem_roots (frobPoly_ne_zero a q), IsRoot, frobPoly]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    push_cast at hs
    linear_combination hs
  · intro hz
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e n (z - a) ⟨0, hn⟩) ⟨?_, e_ne_zero _ _⟩
    exact Module.End.mem_eigenspace_iff.2 (frob_eigen_of_mem_frobRoots hz _)

/-- **In the band the roots are the hole shape and its conjugate**: `{π, π̄}`, `π = holeShape q a`. -/
theorem frobRoots_eq_holeShape {a q : ℤ} (hb : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ)) :
    frobRoots a q = {holeShape q a, starRingEnd ℂ (holeShape q a)} :=
  frobRoots_eq (by exact_mod_cast holeShape_add_conj (q : ℝ) (a : ℝ))
    (by exact_mod_cast holeShape_mul_conj hb)

section Curve

open WeierstrassCurve

variable {k : Type} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic]

/-- **The curve's roots are `π`, `π̄`** of the hole shape of its trace. -/
theorem curveRoots_eq_holeShape :
    curveRoots W = {holeShape (Nat.card k : ℤ) W.traceOfFrobenius,
      starRingEnd ℂ (holeShape (Nat.card k : ℤ) W.traceOfFrobenius)} :=
  frobRoots_eq_holeShape (curve_band W)

omit [Finite k] [W.IsElliptic] in
/-- **The eigenvalues of the model's Frobenius of `W` on `H¹(Wⁿ)` are the curve's roots.** -/
theorem curve_hasEigenvalue_iff {n : ℕ} (hn : 0 < n) (z : ℂ) :
    Module.End.HasEigenvalue (frob n W.traceOfFrobenius (Nat.card k : ℤ)) z ↔ z ∈ curveRoots W :=
  hasEigenvalue_frob_iff hn _ _ z

/-- **Tate's theorem for the Frobenius with the curve's roots.** For an ordinary `W` (trace prime to `q`) and `n ≥ 1`:
the eigenvalues of the model's Frobenius on `H¹(Wⁿ)` are `curveRoots W`, and every Tate class of `⋀ H¹(Wⁿ)` for its
exterior power is a rational combination of products of divisor classes (`tate_ordinary`). -/
theorem tate_on_curveRoots
    (hord : IsCoprime W.traceOfFrobenius (Nat.card k : ℤ)) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (∀ z : ℂ, Module.End.HasEigenvalue (frob n W.traceOfFrobenius (Nat.card k : ℤ)) z ↔ z ∈ curveRoots W) ∧
      TateCl n W.traceOfFrobenius (Nat.card k : ℤ) j ⊆
        (Submodule.span ℚ (TateCl n W.traceOfFrobenius (Nat.card k : ℤ) 1) ^ j : Submodule ℚ (Λ n)) :=
  ⟨curve_hasEigenvalue_iff W hn, tate_ordinary W hord n j⟩

end Curve

end RH.WeilHodge
