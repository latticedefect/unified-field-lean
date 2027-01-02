import Mathlib

/-!
# (I), part 1: the Frobenius orbit of `x` multiplies out to a power of its minimal polynomial

Tom, 2027-01-02: "Close (I) and (II)", "Start (I) here".

Lichtman's Prop. 1 reads `S_a(1)` on the ordered-root cover `X_a = {(y₀, …, y_{n−1}) : Π (T − yᵢ) ≡ a (mod g)}`: the points fixed by
`σ ∘ Fr` (`σ` the cyclic shift) are `(x, x^q, …, x^{q^{n−1}})`. What makes that a count of `RH.TwinEveryDegree.progSum_eq_card` is the
identity, for a finite field `L` of degree `n` over `F`, `q = #F`, and `x ∈ L`:

  `Π_{i < n} (T − x^{q^i}) = (minpoly x)^{n / deg}`   (**`orbitPoly_eq`**),

proved here through the Galois group: `Π_{τ ∈ Gal(L/F)} (T − τx) = (minpoly x)^{|Gal| / deg}` (**`prod_galois_eq`**: the fibres of
`τ ↦ τx` are cosets of the stabilizer, the image is the conjugacy class, whose product is the minimal polynomial,
`ConjRootClass.minpoly.map_eq_prod`), and `Gal(L/F) = {Fr^i : i < n}` (Mathlib's `bijective_frobeniusAlgEquivOfAlgebraic_pow`).
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.ClassComparison

variable (F : Type*) [Field F] [Fintype F] {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- The fibre of `τ ↦ τ x` over a point of the orbit has as many elements as the stabilizer of `x`. -/
theorem card_fiber_eq (x y : L) (hy : ∃ τ₀ : L ≃ₐ[F] L, τ₀ x = y) :
    (univ.filter fun τ : L ≃ₐ[F] L => τ x = y).card = (univ.filter fun τ : L ≃ₐ[F] L => τ x = x).card := by
  classical
  obtain ⟨τ₀, rfl⟩ := hy
  refine Finset.card_bij (fun τ _ => τ₀.symm * τ) ?_ ?_ ?_
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    rw [AlgEquiv.mul_apply, hτ, AlgEquiv.symm_apply_apply]
  · intro τ₁ _ τ₂ _ h
    simpa using congrArg (fun σ => τ₀ * σ) h
  · intro σ hσ
    refine ⟨τ₀ * σ, ?_, by rw [← mul_assoc]; ext z; simp⟩
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [AlgEquiv.mul_apply, hσ]

/-- The orbit of `x` under `Gal(L/F)` is the set of roots of its minimal polynomial. -/
theorem mem_orbit_iff (x y : L) : (∃ τ : L ≃ₐ[F] L, τ x = y) ↔ y ∈ (minpoly F x).aroots L := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  rw [← isConjRoot_iff_mem_minpoly_aroots hx, isConjRoot_iff_exists_algEquiv]
  constructor
  · rintro ⟨τ, rfl⟩; exact ⟨τ.symm, by simp⟩
  · rintro ⟨σ, rfl⟩; exact ⟨σ.symm, by simp⟩

/-- **The product over the Galois group is a power of the minimal polynomial.** -/
theorem prod_galois_eq (x : L) :
    ∏ τ : L ≃ₐ[F] L, (X - C (τ x)) = ((minpoly F x).map (algebraMap F L)) ^
      (univ.filter fun τ : L ≃ₐ[F] L => τ x = x).card := by
  classical
  set c : ConjRootClass F L := ConjRootClass.mk F x with hc
  set R : Finset L := c.carrier.toFinset with hR
  have hmemR : ∀ y, y ∈ R ↔ ∃ τ : L ≃ₐ[F] L, τ x = y := by
    intro y
    rw [hR, Set.mem_toFinset, ConjRootClass.mem_carrier, hc, ConjRootClass.mk_eq_mk,
      isConjRoot_iff_exists_algEquiv]
  have hmaps : ∀ τ ∈ (univ : Finset (L ≃ₐ[F] L)), τ x ∈ R := fun τ _ => (hmemR _).2 ⟨τ, rfl⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hfib : ∀ y ∈ R, ∏ τ ∈ univ.filter (fun τ : L ≃ₐ[F] L => τ x = y), (X - C (τ x)) =
      (X - C y) ^ (univ.filter fun τ : L ≃ₐ[F] L => τ x = x).card := by
    intro y hy
    rw [Finset.prod_congr rfl (fun τ hτ => by rw [(mem_filter.1 hτ).2]), prod_const,
      card_fiber_eq F x y ((hmemR y).1 hy)]
  rw [Finset.prod_congr rfl hfib, Finset.prod_pow, hR, ← ConjRootClass.minpoly.map_eq_prod, hc,
    ConjRootClass.minpoly_mk]

/-- The Frobenius orbit over `i < [L : F]` is the Galois group. -/
theorem prod_range_eq_prod_galois (x : L) :
    ∏ i ∈ range (Module.finrank F L), (X - C (x ^ (Fintype.card F ^ i))) = ∏ τ : L ≃ₐ[F] L, (X - C (τ x)) := by
  rw [Finset.prod_range]
  refine Fintype.prod_bijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L) _ _ fun i => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- **The Frobenius orbit of `x` multiplies out to `(minpoly x)^{n / deg}`**, `n = [L : F]`. -/
theorem orbitPoly_eq (x : L) :
    ∏ i ∈ range (Module.finrank F L), (X - C (x ^ (Fintype.card F ^ i))) =
      ((minpoly F x).map (algebraMap F L)) ^ (Module.finrank F L / (minpoly F x).natDegree) := by
  classical
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have key := (prod_range_eq_prod_galois F x).trans (prod_galois_eq F x)
  set s := (univ.filter fun τ : L ≃ₐ[F] L => τ x = x).card with hs
  have hdeg := congrArg natDegree key
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _), natDegree_pow,
    natDegree_map] at hdeg
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one] at hdeg
  have hd : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx
  have hsv : s = Module.finrank F L / (minpoly F x).natDegree := by
    rw [hdeg, Nat.mul_div_cancel _ hd]
  rw [key, hsv]

end RH.ClassComparison

#print axioms RH.ClassComparison.prod_galois_eq
#print axioms RH.ClassComparison.orbitPoly_eq
