module

public import Mathlib

/-!
# A mirror whose square is `−1` needs its states in pairs

Kramers' theorem, which is classical: on a complex space of finite dimension an antilinear map `J` with `J (J v) = −v` exists exactly when the dimension is even.

* **`kramers`**: such a `J` forces an even dimension. In a basis `J` is a matrix `A` after complex conjugation, so `A · Ā = −1` and `|det A|² = (−1)ⁿ`. The left side is not negative.
* **`exists_of_even`**: and for an even dimension there is one: each pair of coordinates `(x, y)` goes to `(−ȳ, x̄)`, which is the half-turn of a spinor after conjugation.
* **`kramers_iff`**: the two together. `one_state_has_none`: a single state has no such mirror.

**Two mirrors use it.** Time reversal keeps the energy and turns the evolution round; charge conjugation turns the energy round and keeps the evolution. Each is an antilinear mirror, and the lemma asks only for that.

**Triviality check.** A textbook theorem, in the tree so that the files beside it can use it by name. Searched for first: the tree has Kramers and Wannier's duality (`RH.ThroatLattice.kramers_wannier`), which is another thing, and the alternating-form version of the parity
(`LinearMap.BilinForm.even_finrank_of_isAlt_of_injective`, in the Weil port).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace RH.NightQuantum.Kramers

open Module Matrix
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Kramers' theorem**: an antilinear map with square `−1` on a complex space of finite dimension forces an even dimension. -/
theorem kramers [FiniteDimensional ℂ V] (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ v, J (J v) = -v) : Even (finrank ℂ V) := by
  let b := finBasis ℂ V
  let A : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ := Matrix.of fun i j => b.repr (J (b j)) i
  have hA : A * A.map (starRingEnd ℂ) = -1 := by
    ext k j
    have h1 : J (b j) = ∑ i, A i j • b i := (b.sum_repr (J (b j))).symm
    have h2 : J (J (b j)) = ∑ i, conj (A i j) • J (b i) := by
      conv_lhs => rw [h1]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ]
    have h3 := congrArg (fun v => b.repr v k) ((hJ (b j)).symm.trans h2)
    simp only [map_neg, map_sum, map_smul, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.repr_self] at h3
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    rw [Finsupp.single_apply] at h3
    simp only [Matrix.map_apply]
    rw [show (∑ i, A k i * conj (A i j)) = ∑ i, conj (A i j) * (b.repr (J (b i))) k from Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h3]
    simp only [eq_comm]
  have hd : A.det * conj A.det = (-1) ^ finrank ℂ V := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin] at h
    rw [← h, RingHom.map_det]
    rfl
  by_contra ho
  rw [(Nat.not_even_iff_odd.1 ho).neg_one_pow, Complex.mul_conj] at hd
  have h := congrArg Complex.re hd
  rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h
  linarith [Complex.normSq_nonneg A.det]

/-- **In an even dimension there is one**: each pair of coordinates `(x, y)` goes to `(−ȳ, x̄)`. -/
theorem exists_of_even [FiniteDimensional ℂ V] (h : Even (finrank ℂ V)) : ∃ J : V →ₛₗ[starRingEnd ℂ] V, ∀ v, J (J v) = -v := by
  obtain ⟨m, hm⟩ := h
  have e : Fintype.card (Fin m × Fin 2) = finrank ℂ V := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm]; ring
  let b : Basis (Fin m × Fin 2) ℂ V := (finBasis ℂ V).reindex (Fintype.equivFinOfCardEq e).symm
  let T : (Fin m × Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin m × Fin 2 → ℂ) :=
    { toFun := fun c k => if k.2 = 0 then -conj (c (k.1, 1)) else conj (c (k.1, 0))
      map_add' := fun c d => by funext k; by_cases hk : k.2 = 0 <;> simp [hk]; ring
      map_smul' := fun r c => by funext k; by_cases hk : k.2 = 0 <;> simp [hk] }
  have hT : ∀ c, T (T c) = -c := fun c => by
    funext ⟨k, a⟩
    fin_cases a <;> simp [T]
  refine ⟨(b.equivFun.symm.toLinearMap.comp T).comp b.equivFun.toLinearMap, fun v => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hT, map_neg, LinearEquiv.symm_apply_apply]

/-- **A mirror with square `−1` exists exactly when the dimension is even.** -/
theorem kramers_iff [FiniteDimensional ℂ V] : (∃ J : V →ₛₗ[starRingEnd ℂ] V, ∀ v, J (J v) = -v) ↔ Even (finrank ℂ V) :=
  ⟨fun ⟨J, hJ⟩ => kramers J hJ, exists_of_even⟩

/-- **A state that the mirror sends to a multiple of itself is not changed in sign by two of them**: `J v = c v` gives `J (J v) = |c|² v`, so never `−v`. -/
theorem one_state_has_none (J : V →ₛₗ[starRingEnd ℂ] V) {v : V} (hv : v ≠ 0) {c : ℂ} (hc : J v = c • v) : J (J v) = ((Complex.normSq c : ℝ) : ℂ) • v ∧ J (J v) ≠ -v := by
  have h : J (J v) = ((Complex.normSq c : ℝ) : ℂ) • v := by
    rw [hc, map_smulₛₗ, hc, smul_smul, mul_comm, Complex.mul_conj]
  refine ⟨h, fun h2 => ?_⟩
  rw [h, ← neg_one_smul ℂ v] at h2
  have h3 := congrArg Complex.re (smul_left_injective ℂ hv h2)
  rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h3
  linarith [Complex.normSq_nonneg c]

end RH.NightQuantum.Kramers

#print axioms RH.NightQuantum.Kramers.kramers
#print axioms RH.NightQuantum.Kramers.exists_of_even
#print axioms RH.NightQuantum.Kramers.kramers_iff
#print axioms RH.NightQuantum.Kramers.one_state_has_none
