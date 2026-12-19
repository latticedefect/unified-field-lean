import Vendor.Whole.Dec15.FamilyNodes.QuadDescent

/-!
# `GL₂` and beyond: the global object is a Galois representation, glued from its places

For `GL₁` the object that glues Hartnoll–Yang's places is an idèle-class character (`RH.GeneralSeat.hecke_unit`). For
`GL_n` it is a continuous `ℓ`-adic representation `ρ` of `Gal(ℚ̄/ℚ)` whose Frobenius traces are the gluing eigenvalues
`a p` (`RH.GluedGenus.HasGaloisRep`). The statements here hold for every such `ρ`, in every rank, and stand on
grh-compact's Chebotarev theorem (`RH.GluedGenus.trace_eq_of_frob_vendored`) and its Brauer–Nesbitt theorem
(`IsTraceNondeg.exists_conj_of_trace_eq`).

* **The places determine the global object** (`glue_unique`). Two continuous representations with the same Frobenius
  traces outside finite sets, one of them irreducible, are conjugate. So an irreducible eigen-system has one glue.
* **The Euler factor at every place is determined** (`euler_factor_determined`): the two representations have the same
  `det(1 − X ρ(σ))` at every `σ`. The local factor, with all `n` of its roots, is a function of the gluing eigenvalues
  alone.
* **The place** (`euler_coeff_one`, `gl2_hole`). In every rank the gluing eigenvalue `a p` is minus the linear
  coefficient of `det(1 − X ρ(Frob_p))`. In rank two the factor is `1 − tr·X + det·X²` and `M² = tr·M − det`: the
  Frobenius of a two-dimensional representation is the hole of trace `tr` and ward `det`.
* **The sheet swap in every rank** (`swap_roots`, `swap_fixed`, `swap_roots_rep`). If `Mᵀ J M = c J` with `J`
  invertible (an orthogonal or symplectic similitude), every root `α` of the characteristic polynomial has `c/α` as a
  root: the horizons of a self-dual Frobenius come in swapped pairs, and the swap fixes `α` iff `α² = c`. For a
  representation that preserves a form up to a character `ψ`, this holds at every `σ` with `c = ψ(σ)`.

For representations with finite image the zeros are on the line in every rank (`RH.GeneralSeat.artin`).
-/

set_option autoImplicit false

namespace RH.GeneralGLn

open Matrix Polynomial RH.GluedGenus

/-! ## 1. The place: the Euler factor of a Frobenius -/

section Hole

attribute [local instance high] instDecidableEqFin

/-- **In rank two the Frobenius is a hole**: `det(1 − X M) = 1 − tr M · X + det M · X²`, and `M² = tr M · M − det M`. -/
theorem gl2_hole {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpolyRev = 1 - C M.trace * X + C M.det * X ^ 2 ∧ M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  constructor
  · rw [Matrix.charpolyRev, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp
    ring
  · rw [Matrix.det_fin_two, Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Hole

/-! ## 2. The sheet swap in every rank -/

section Swap

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The horizons of a self-dual matrix come in swapped pairs.** If `Mᵀ J M = c J` with `det J ≠ 0` and `det M ≠ 0`,
then for every root `α` of the characteristic polynomial of `M`, `c/α` is a root. -/
theorem swap_roots (M J : Matrix ι ι K) (c : K) (hJ : J.det ≠ 0) (hM : M.det ≠ 0) (h : Mᵀ * J * M = c • J)
    {α : K} (hα : M.charpoly.IsRoot α) : M.charpoly.IsRoot (c / α) := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hα ⊢
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hM
    have : (Matrix.scalar ι (0 : K) - M) = -M := by simp
    rw [this, Matrix.det_neg] at hα
    rcases mul_eq_zero.1 hα with h0 | h0
    · exact absurd h0 (pow_ne_zero _ (by norm_num))
    · exact h0
  have key : Mᵀ * J * (Matrix.scalar ι α - M) = (-α) • ((Matrix.scalar ι (c / α) - M)ᵀ * J) := by
    have e1 : Mᵀ * J * (Matrix.scalar ι α - M) = α • (Mᵀ * J) - c • J := by
      rw [Matrix.mul_sub, h]
      congr 1
      ext i j
      simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
    have e2 : (Matrix.scalar ι (c / α) - M)ᵀ * J = (c / α) • J - Mᵀ * J := by
      rw [Matrix.transpose_sub, Matrix.sub_mul]
      congr 1
      ext i j
      simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [e1, e2, smul_sub, smul_smul]
    have : -α * (c / α) = -c := by field_simp
    rw [this]
    simp only [neg_smul, sub_neg_eq_add]
    abel
  have hdet := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, hα, mul_zero, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have h3 : (-α) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hα0)
  rcases mul_eq_zero.1 hdet.symm with h0 | h0
  · exact absurd h0 h3
  · exact (mul_eq_zero.1 h0).resolve_right hJ

/-- **The swap fixes a horizon iff it is a square root of the ward**: for `α ≠ 0`, `c/α = α ↔ α² = c`. -/
theorem swap_fixed {α c : K} (hα : α ≠ 0) : c / α = α ↔ α ^ 2 = c := by
  rw [div_eq_iff hα, sq]
  exact eq_comm

end Swap

/-! ## 3. The global object and its places -/

variable {n ℓ : ℕ} [Fact ℓ.Prime]

/-- **The gluing eigenvalue is minus the linear coefficient of the Frobenius determinant**, in every rank. -/
theorem euler_coeff_one {a : ℕ → ℚ}
    {ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)} {S : Finset ℕ}
    (t : ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) {σ : Field.absoluteGaloisGroup ℚ} (hσ : IsFrobeniusAt σ p) :
    ((ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev).coeff 1 = -algebraMap ℚ (PadicAlgCl ℓ) (a p) := by
  rw [Matrix.coeff_charpolyRev_eq_neg_trace, t p hp hpS σ hσ]

/-- **The places determine the global object.** Two continuous `n`-dimensional representations of `Gal(ℚ̄/ℚ)` at `ℓ`
with the same Frobenius traces `a p` outside finite sets, the first irreducible (its image spans all matrices), are
conjugate. -/
theorem glue_unique {a : ℕ → ℚ}
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)} {S₁ S₂ : Finset ℕ}
    (h₁ : Continuous fun σ => (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (h₂ : Continuous fun σ => (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (t₁ : ∀ p, p.Prime → p ∉ S₁ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (t₂ : ∀ p, p.Prime → p ∉ S₂ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hirr : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun σ => (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), ∀ σ, ρ₂ σ = P * ρ₁ σ * P⁻¹ := by
  have ht : ∀ σ, (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace =
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace :=
    fun σ => (trace_eq_of_frob_vendored h₁ h₂ t₁ t₂ σ).symm
  have hss₁ : IsTraceNondeg ρ₁ := isTraceNondeg_of_span_top_vendored hirr
  have hss₂ : IsTraceNondeg ρ₂ := isTraceNondeg_of_span_top_vendored (RH.FamilyNodes.span_eq_top_of_trace_eq hirr ht)
  obtain ⟨P, hP⟩ := hss₂.exists_conj_of_trace_eq
    (AlgHom.id (PadicAlgCl ℓ) (Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ := (Units.coeHom _).comp ρ₁) hss₁.hasSemiprimeSpan (fun g => by simpa using ht g)
  refine ⟨P, fun σ => Units.ext ?_⟩
  have e := hP σ
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, AlgHom.id_apply] at e
  rw [Units.val_mul, Units.val_mul, ← e, mul_assoc, Units.mul_inv, mul_one]

/-- **The Euler factor at every place is determined by the gluing eigenvalues**: under the hypotheses of
`glue_unique`, `det(1 − X ρ₂(σ)) = det(1 − X ρ₁(σ))` for every `σ`. -/
theorem euler_factor_determined {a : ℕ → ℚ}
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)} {S₁ S₂ : Finset ℕ}
    (h₁ : Continuous fun σ => (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (h₂ : Continuous fun σ => (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (t₁ : ∀ p, p.Prime → p ∉ S₁ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (t₂ : ∀ p, p.Prime → p ∉ S₂ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hirr : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun σ => (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (σ : Field.absoluteGaloisGroup ℚ) :
    (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev := by
  obtain ⟨P, hP⟩ := glue_unique h₁ h₂ t₁ t₂ hirr
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hP σ, Units.val_mul, Units.val_mul,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]

/-- **The sheet swap at every element of a self-dual representation.** If `ρ(σ)ᵀ J ρ(σ) = ψ(σ) J` with `det J ≠ 0`,
every root `α` of the characteristic polynomial of `ρ(σ)` has `ψ(σ)/α` as a root. -/
theorem swap_roots_rep {G : Type*} [Group G] {K : Type*} [Field K]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (J : Matrix (Fin n) (Fin n) K) (ψ : G → K) (hJ : J.det ≠ 0)
    (h : ∀ σ, (ρ σ : Matrix (Fin n) (Fin n) K)ᵀ * J * (ρ σ : Matrix (Fin n) (Fin n) K) = ψ σ • J) (σ : G) {α : K}
    (hα : (ρ σ : Matrix (Fin n) (Fin n) K).charpoly.IsRoot α) :
    (ρ σ : Matrix (Fin n) (Fin n) K).charpoly.IsRoot (ψ σ / α) :=
  swap_roots _ J (ψ σ) hJ ((Matrix.isUnits_det_units (ρ σ)).ne_zero) (h σ) hα

end RH.GeneralGLn
