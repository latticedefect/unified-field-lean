import Vendor.Whole.Dec13.AlpogeStatements.SerreUniformityQuestion
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_Affine_IsogenyEndDatum_aeval_j_diag_eq_zero_of_finrankAlong_eq
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_eval_jLattice_eq_zero_of_isAddCyclic
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_isUnit_leadingCoeff_diag
import Vendor.FLT.Theorems.Thm_ModularCurve_nonempty_modularPolynomialData
import Vendor.FLT.Theorems.Thm_Int_exists_squarefree_sq_add_mul_add_mul_sq_of_sq_lt_four_mul
import Vendor.FLT.Theorems.Thm_IsAddCyclic_of_squarefree_natCard
import Vendor.FLT.Theorems.Thm_PeriodPair_exists_variableChange_smul_weierstrassCurve_eq

/-!
# E4. Complex multiplication forces an integral `j`, in Alpöge's lattice form

Alpöge's `Alpoge.SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication`
(`Vendor/Whole/Dec13/AlpogeStatements/SerreUniformityQuestion.lean`) says that the period lattice `L` of the curve has no
multiplier `α`, `αL ⊆ L`, outside `ℤ`. The Fermat tree holds the modular polynomials `Φ_N` and what they do to lattices.
This file joins the two: a curve over `ℚ` whose `j` is not an integer has no complex multiplication, with no hypothesis.

**Used by name** (all in `Vendor/FLT/Theorems/`, one file `Thm_<name>.lean` each):
* `ModularCurve.ModularPolynomialData.eval_jLattice_eq_zero_of_isAddCyclic`: `Φ_N(j(L), j(L')) = 0` for `L' ⊆ L` of index `N`
  with cyclic quotient;
* `ModularCurve.nonempty_modularPolynomialData`, `ModularCurve.ModularPolynomialData.isUnit_leadingCoeff_diag`: `Φ_N` exists,
  and `Φ_N(X, X)` has leading coefficient `±1` when `N` is not a square;
* `Int.exists_squarefree_sq_add_mul_add_mul_sq_of_sq_lt_four_mul`: the norm form `a² + tab + nb²` takes a squarefree value `≥ 2`;
* `IsAddCyclic.of_squarefree_natCard`; `PeriodPair.exists_variableChange_smul_weierstrassCurve_eq` (uniformization);
* the homogeneity lemmas `g₂_scale`, `g₃_scale`, `jLattice_scale` and the evaluation lemma `s13_aeval_diag_eq_eval_map` of
  `Vendor/FLT/P2M/Sol/S_WeierstrassCurve_Affine_IsogenyEndDatum_aeval_j_diag_eq_zero_of_finrankAlong_eq.lean`.
The same argument, for endomorphisms of a curve in place of multipliers of a lattice, is inside the Fermat tree's
`WeierstrassCurve.Affine.IsogenyEndDatum.exists_forall_pointEnd_eq_zsmul_of_transcendental_j`.

**New here.** `exists_scale_index` (a multiplier `α ∉ ℤ` gives `β = a + bα` with `βL ⊆ L` of squarefree index `≥ 2`),
`isIntegral_jLattice`, `withoutCM_of_j_not_int`, and `exists_periodPair` (every curve over `ℂ` with `Δ ≠ 0` has a lattice in
Alpöge's normalization `g₂ = c₄/12`, `g₃ = c₆/216`, so his condition is never empty).
-/

set_option autoImplicit false

open Alpoge.SerreUniformityQuestion.GaloisImages

namespace RH.InputJoins.SerreFrey

open P2MW.S_WeierstrassCurve_Affine_IsogenyEndDatum_aeval_j_diag_eq_zero_of_finrankAlong_eq in
/-- Every elliptic curve over `ℂ` has a period lattice in Alpöge's normalization. -/
theorem exists_periodPair (E : WeierstrassCurve ℂ) (hE : E.Δ ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = E.c₄ / 12 ∧ L.g₃ = E.c₆ / 216 := by
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hE⟩
  obtain ⟨L, C, rfl⟩ := PeriodPair.exists_variableChange_smul_weierstrassCurve_eq E
  have h6 : L.weierstrassCurve.c₆ = 216 * L.g₃ := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      PeriodPair.weierstrassCurve]
    ring
  refine ⟨L.scale C.u, ?_, ?_⟩
  · rw [PeriodPair.g₂_scale, WeierstrassCurve.variableChange_c₄, L.weierstrassCurve_c₄, Units.val_inv_eq_inv_val, inv_pow]
    ring
  · rw [PeriodPair.g₃_scale, WeierstrassCurve.variableChange_c₆, h6, Units.val_inv_eq_inv_val, inv_pow]
    ring

/-- A multiplier of a lattice acts by an integral matrix. -/
theorem exists_matrix {L : PeriodPair} {α : ℂ} (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) :
    ∃ p q r s : ℤ, α * L.ω₁ = p * L.ω₁ + q * L.ω₂ ∧ α * L.ω₂ = r * L.ω₁ + s * L.ω₂ := by
  obtain ⟨p, q, h1⟩ := PeriodPair.mem_lattice.mp (hα _ L.ω₁_mem_lattice)
  obtain ⟨r, s, h2⟩ := PeriodPair.mem_lattice.mp (hα _ L.ω₂_mem_lattice)
  exact ⟨p, q, r, s, h1.symm, h2.symm⟩

/-- A real multiplier is an integer. -/
theorem im_ne_zero_of_not_int {L : PeriodPair} {α : ℂ} (hn : ¬ ∃ n : ℤ, α = n) {p q : ℤ}
    (h1 : α * L.ω₁ = p * L.ω₁ + q * L.ω₂) : α.im ≠ 0 := by
  intro him
  have hre : α = (α.re : ℂ) := Complex.ext rfl (by simpa using him)
  have h := LinearIndependent.pair_iff.mp L.indep (α.re - p) (-q) (by
    simp only [Complex.real_smul]
    push_cast
    rw [← hre]
    linear_combination h1)
  exact hn ⟨p, by rw [hre, sub_eq_zero.mp h.1]; simp⟩

/-- **Trace and norm of a multiplier**: `α² − tα + n = 0` with `t² < 4n`. -/
theorem sq_lt_four_mul {L : PeriodPair} {α : ℂ} (him : α.im ≠ 0) {p q r s : ℤ}
    (h1 : α * L.ω₁ = p * L.ω₁ + q * L.ω₂) (h2 : α * L.ω₂ = r * L.ω₁ + s * L.ω₂) :
    (p + s) ^ 2 < 4 * (p * s - q * r) := by
  have hω : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hq : (2 * α - (p + s)) ^ 2 = ((p : ℂ) + s) ^ 2 - 4 * (p * s - q * r) := by
    have h : ((α - p) * (α - s) - q * r) * L.ω₁ = 0 := by linear_combination (α - s) * h1 + q * h2
    linear_combination 4 * (mul_eq_zero.mp h).resolve_right hω
  by_contra hge
  have hge' : (0 : ℝ) ≤ ((p : ℝ) + s) ^ 2 - 4 * (p * s - q * r) := by
    have : (0 : ℤ) ≤ (p + s) ^ 2 - 4 * (p * s - q * r) := by linarith [not_lt.mp hge]
    exact_mod_cast this
  have hq' : (2 * α - (p + s)) ^ 2 = (((((p : ℝ) + s) ^ 2 - 4 * (p * s - q * r) : ℝ)) : ℂ) := by
    rw [hq]; push_cast; ring
  have hR := congrArg Complex.re hq'
  have hI := congrArg Complex.im hq'
  rw [Complex.ofReal_re] at hR
  rw [Complex.ofReal_im] at hI
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at hR hI
  have h0 : 2 * α.re - (p + s) = 0 := by
    have : (2 * α.re - (p + s)) * α.im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right him
  have : 0 < α.im ^ 2 := by positivity
  nlinarith

/-- The determinant of two vectors in a `ℤ`-basis of rank two. -/
theorem det_two {E : Type*} [AddCommGroup E] (e : Module.Basis (Fin 2) ℤ E) (v : Fin 2 → E) {x y z w : ℤ}
    (h0 : v 0 = x • e 0 + y • e 1) (h1 : v 1 = z • e 0 + w • e 1) : e.det v = x * w - z * y := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, h0, h1]

/-- The index of `(a + bα)L` in `L` is the norm `a² + tab + nb²`. -/
theorem sublatticeIndex_scale {L : PeriodPair} {α : ℂ} {p q r s a b : ℤ}
    (h1 : α * L.ω₁ = p * L.ω₁ + q * L.ω₂) (h2 : α * L.ω₂ = r * L.ω₁ + s * L.ω₂) (β : ℂˣ) (hβ : (β : ℂ) = a + b * α) :
    ((L.scale β).lattice : Set ℂ) ⊆ L.lattice ∧
      PeriodPair.sublatticeIndex L (L.scale β) = (a ^ 2 + (p + s) * a * b + (p * s - q * r) * b ^ 2).natAbs := by
  have e1 : (β : ℂ) * L.ω₁ = ((a + b * p : ℤ) : ℂ) * L.ω₁ + ((b * q : ℤ) : ℂ) * L.ω₂ := by
    rw [hβ]; push_cast; linear_combination (b : ℂ) * h1
  have e2 : (β : ℂ) * L.ω₂ = ((b * r : ℤ) : ℂ) * L.ω₁ + ((a + b * s : ℤ) : ℂ) * L.ω₂ := by
    rw [hβ]; push_cast; linear_combination (b : ℂ) * h2
  have hsub : (L.scale β).lattice ≤ L.lattice := by
    rw [PeriodPair.lattice, Submodule.span_le]
    rintro z (rfl | rfl)
    · exact PeriodPair.mem_lattice.mpr ⟨_, _, e1.symm⟩
    · exact PeriodPair.mem_lattice.mpr ⟨_, _, e2.symm⟩
  refine ⟨hsub, ?_⟩
  have hsub' : (L.scale β).lattice.toAddSubgroup ≤ L.lattice.toAddSubgroup := hsub
  have hidx := AddSubgroup.relIndex_eq_natAbs_det _ _ hsub' (L.scale β).latticeBasis L.latticeBasis
  refine hidx.trans (congrArg Int.natAbs ?_)
  have v0 : (⟨((L.scale β).latticeBasis 0 : ℂ), hsub' (SetLike.coe_mem _)⟩ : L.lattice)
      = (a + b * p) • L.latticeBasis 0 + (b * q) • L.latticeBasis 1 := by
    apply Subtype.ext
    simpa [zsmul_eq_mul] using e1
  have v1 : (⟨((L.scale β).latticeBasis 1 : ℂ), hsub' (SetLike.coe_mem _)⟩ : L.lattice)
      = (b * r) • L.latticeBasis 0 + (a + b * s) • L.latticeBasis 1 := by
    apply Subtype.ext
    simpa [zsmul_eq_mul] using e2
  exact (det_two L.latticeBasis _ v0 v1).trans (by ring)

/-- **A multiplier outside `ℤ` gives a cyclic self-map of squarefree degree `N ≥ 2`**: some `β` with `βL ⊆ L` of index `N`. -/
theorem exists_scale_index {L : PeriodPair} {α : ℂ} (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) (hn : ¬ ∃ n : ℤ, α = n) :
    ∃ (β : ℂˣ) (N : ℕ), Squarefree N ∧ 2 ≤ N ∧ ((L.scale β).lattice : Set ℂ) ⊆ L.lattice ∧
      PeriodPair.sublatticeIndex L (L.scale β) = N := by
  obtain ⟨p, q, r, s, h1, h2⟩ := exists_matrix hα
  have him := im_ne_zero_of_not_int hn h1
  obtain ⟨a, b, hb, hsf, hN⟩ :=
    Int.exists_squarefree_sq_add_mul_add_mul_sq_of_sq_lt_four_mul _ _ (sq_lt_four_mul him h1 h2)
  have hβ : (a : ℂ) + b * α ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact this.elim hb him
  obtain ⟨hs, hi⟩ := sublatticeIndex_scale h1 h2 (Units.mk0 _ hβ) rfl
  exact ⟨Units.mk0 _ hβ, _, hsf, hN, hs, hi.trans (by omega)⟩

open P2MW.S_WeierstrassCurve_Affine_IsogenyEndDatum_aeval_j_diag_eq_zero_of_finrankAlong_eq in
/-- **Complex multiplication forces an integral `j`** (over `ℂ`, for lattices): if `αL ⊆ L` with `α ∉ ℤ`, then `j(L)` is an
algebraic integer, a root of `Φ_N(X, X)`. -/
theorem isIntegral_jLattice {L : PeriodPair} {α : ℂ} (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice)
    (hn : ¬ ∃ n : ℤ, α = n) : IsIntegral ℤ L.jLattice := by
  obtain ⟨β, N, hsf, h2, hsub, hidx⟩ := exists_scale_index hα hn
  have : NeZero N := ⟨by omega⟩
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData N
  have hcyc : IsAddCyclic (PeriodPair.sublatticeQuotient L (L.scale β)) :=
    IsAddCyclic.of_squarefree_natCard (by
      have : Nat.card (PeriodPair.sublatticeQuotient L (L.scale β)) = N := hidx
      rwa [this])
  have hroot := ModularCurve.ModularPolynomialData.eval_jLattice_eq_zero_of_isAddCyclic N data L (L.scale β) hsub hidx hcyc
  rw [PeriodPair.jLattice_scale, ← s13_aeval_diag_eq_eval_map] at hroot
  have hNns : ¬ IsSquare N := by
    rintro ⟨m, hm⟩
    have hunit := Nat.isUnit_iff.mp (hsf m (hm ▸ dvd_refl N))
    subst hunit
    omega
  rcases Int.isUnit_iff.mp (ModularCurve.ModularPolynomialData.isUnit_leadingCoeff_diag N h2 hNns data) with h | h
  · exact ⟨_, h, hroot⟩
  · refine ⟨-(data.Φ.eval₂ (RingHom.id (Polynomial ℤ)) Polynomial.X), ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, h]; ring
    · rw [Polynomial.eval₂_neg, neg_eq_zero]; exact hroot

/-- In Alpöge's normalization `g₂ = c₄/12`, `g₃ = c₆/216`, the lattice's `j` is the curve's `c₄³/Δ`. -/
theorem jLattice_eq {E : WeierstrassCurve ℂ} {L : PeriodPair} (h2 : L.g₂ = E.c₄ / 12) (h3 : L.g₃ = E.c₆ / 216) :
    L.jLattice = E.c₄ ^ 3 / E.Δ := by
  have hD : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = E.Δ := by
    rw [h2, h3]; linear_combination (-1 / 1728 : ℂ) * E.c_relation
  rw [PeriodPair.jLattice, hD, h2]
  congr 1
  ring

/-- **A curve over `ℚ` whose `j = c₄³/Δ` is not an integer has no complex multiplication**, in Alpöge's lattice form. -/
theorem withoutCM_of_j_not_int (W : WeierstrassCurve ℚ) (hj : ¬ ∃ n : ℤ, W.c₄ ^ 3 / W.Δ = n) :
    WithoutComplexMultiplication W := by
  intro σ L hL α hα
  by_contra hn
  have hint := isIntegral_jLattice hα hn
  rw [jLattice_eq hL.1 hL.2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, ← map_pow, ← map_div₀] at hint
  have hQ : IsIntegral ℤ (W.c₄ ^ 3 / W.Δ) :=
    (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp hint
  obtain ⟨n, h⟩ := IsIntegrallyClosed.isIntegral_iff.mp hQ
  exact hj ⟨n, h.symm⟩

end RH.InputJoins.SerreFrey

#print axioms RH.InputJoins.SerreFrey.exists_periodPair
#print axioms RH.InputJoins.SerreFrey.exists_scale_index
#print axioms RH.InputJoins.SerreFrey.isIntegral_jLattice
#print axioms RH.InputJoins.SerreFrey.withoutCM_of_j_not_int
#print axioms ModularCurve.ModularPolynomialData.eval_jLattice_eq_zero_of_isAddCyclic
#print axioms ModularCurve.ModularPolynomialData.isUnit_leadingCoeff_diag
#print axioms ModularCurve.nonempty_modularPolynomialData
#print axioms Int.exists_squarefree_sq_add_mul_add_mul_sq_of_sq_lt_four_mul
#print axioms IsAddCyclic.of_squarefree_natCard
#print axioms PeriodPair.exists_variableChange_smul_weierstrassCurve_eq
