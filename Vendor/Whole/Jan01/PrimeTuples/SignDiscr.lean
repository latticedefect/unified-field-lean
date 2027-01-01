import Mathlib
import Vendor.Whole.Dec30.TwinPrime.Pellet

/-!
# Part 2 of the product `S_nᵐ`: signs and discriminants

Tom, 2027-01-01: "Do the product" (`PRODUCT.md`, Part 2).

`L/K` finite Galois, `Pᵢ ∈ K[X]` splitting over `L` as `∏_a (X − ρᵢ(a))` with distinct roots. If every `K`-automorphism `g`, acting
on the roots of each `Pᵢ` by a permutation `πᵢ`, has `∏_{i∈T} sign(πᵢ) = 1`, then `∏_{i∈T} disc(Pᵢ)` is a square in `K`.

* `exists_perm_of_map_eq_prod`: a `K`-automorphism permutes the roots, `g ∘ ρᵢ = ρᵢ ∘ πᵢ`.
* `algEquiv_det_vandermonde`: it multiplies `δᵢ = det (vandermonde ρᵢ) = ∏_{a<b} (ρᵢ b − ρᵢ a)` by `sign πᵢ`
  (`Matrix.det_permute`; the same computation as Frobenius with `finRotate` in `RH.TwinPrime.quadraticChar_discr_of_irreducible`).
* So `δ_T = ∏_{i∈T} δᵢ` is fixed by `Gal(L/K)` and lies in `K` (`IsGalois.mem_range_algebraMap_iff_fixed`).
* `disc(∏_a (X − v a)) = (det vandermonde v)²` is the tree's `RH.TwinPrime.discr_prod_X_sub_C` (Stoll's `discr_X_sub_C_mul`, once per
  root), and `disc` commutes with `K → L` for monic polynomials (`RH.TwinPrime.discr_map_of_monic`): `∏_{i∈T} disc(Pᵢ) ↦ δ_T²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

/-- **A `K`-automorphism permutes the roots.** If `P` splits over `L` as `∏_a (X − v a)` with `v` injective, every `g : L ≃ₐ[K] L`
moves the roots by a permutation: `g (v a) = v (π a)`. -/
theorem exists_perm_of_map_eq_prod {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} {P : K[X]}
    {v : Fin n → L} (hv : P.map (algebraMap K L) = ∏ a, (X - C (v a))) (hinj : Function.Injective v)
    (g : L ≃ₐ[K] L) : ∃ π : Equiv.Perm (Fin n), ∀ a, g (v a) = v (π a) := by
  have hroot : ∀ a, ∃ b, g (v a) = v b := by
    intro a
    have h1 : aeval (v a) P = 0 := by
      rw [← eval_map_algebraMap, hv, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    have h0 : aeval (g (v a)) P = 0 := by
      rw [aeval_algHom_apply, h1, map_zero]
    rw [← eval_map_algebraMap, hv, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨b, -, hb⟩ := h0
    exact ⟨b, by simpa [sub_eq_zero] using hb⟩
  choose σ hσ using hroot
  have hσinj : Function.Injective σ := by
    intro a b hab
    apply hinj
    apply g.injective
    rw [hσ, hσ, hab]
  exact ⟨Equiv.ofBijective σ ⟨hσinj, Finite.surjective_of_injective hσinj⟩, fun a => hσ a⟩

/-- **Permuting the nodes multiplies the Vandermonde determinant by the sign.** -/
theorem det_vandermonde_comp_perm {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (π : Equiv.Perm (Fin n)) :
    (Matrix.vandermonde (v ∘ π)).det = ((Equiv.Perm.sign π : ℤ) : R) * (Matrix.vandermonde v).det := by
  have h : Matrix.vandermonde (v ∘ π) = (Matrix.vandermonde v).submatrix π id := by
    ext i j; simp [Matrix.vandermonde]
  rw [h, Matrix.det_permute]

/-- **A `K`-automorphism acting on the roots by `π` multiplies `δ = det (vandermonde v)` by `sign π`.** -/
theorem algEquiv_det_vandermonde {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} (v : Fin n → L)
    (g : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)) (hg : ∀ a, g (v a) = v (π a)) :
    g (Matrix.vandermonde v).det = ((Equiv.Perm.sign π : ℤ) : L) * (Matrix.vandermonde v).det := by
  rw [AlgEquiv.map_det, ← det_vandermonde_comp_perm]
  congr 1
  ext i j
  simp [Matrix.vandermonde, hg]

/-- **Part 2: signs and discriminants.** If every `K`-automorphism of the Galois extension `L/K` moves the roots of the `Pᵢ`,
`i ∈ T`, by permutations whose signs multiply to `1`, then `∏_{i∈T} disc(Pᵢ)` is a square in `K`: it is `δ_T²`, `δ_T` the product
of the Vandermonde determinants of the roots, and `δ_T` is fixed by `Gal(L/K)`. -/
theorem isSquare_prod_discr {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {m n : ℕ} (P : Fin m → K[X]) (ρ : Fin m → Fin n → L)
    (hρ : ∀ i, (P i).map (algebraMap K L) = ∏ a, (X - C (ρ i a))) (hinj : ∀ i, Function.Injective (ρ i))
    (T : Finset (Fin m))
    (hT : ∀ (g : L ≃ₐ[K] L) (π : Fin m → Equiv.Perm (Fin n)), (∀ i a, g (ρ i a) = ρ i (π i a)) →
      ∏ i ∈ T, Equiv.Perm.sign (π i) = 1) :
    IsSquare (∏ i ∈ T, (P i).discr) := by
  set δ : L := ∏ i ∈ T, (Matrix.vandermonde (ρ i)).det with hδ
  have hfix : ∀ g : L ≃ₐ[K] L, g δ = δ := by
    intro g
    choose π hπ using fun i => exists_perm_of_map_eq_prod (hρ i) (hinj i) g
    have hs : ∏ i ∈ T, ((Equiv.Perm.sign (π i) : ℤ) : L) = 1 := by
      rw [← Int.cast_prod, ← Units.coe_prod, hT g π hπ]
      simp
    rw [hδ, map_prod, Finset.prod_congr rfl fun i _ => algEquiv_det_vandermonde (ρ i) g (π i) (hπ i),
      Finset.prod_mul_distrib, hs, one_mul]
  obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) δ).mpr hfix
  have hmonic : ∀ i, (P i).Monic := fun i => by
    rw [← monic_map_iff (f := algebraMap K L), hρ i]
    exact monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  refine ⟨k, (algebraMap K L).injective ?_⟩
  calc algebraMap K L (∏ i ∈ T, (P i).discr)
      = ∏ i ∈ T, ((P i).map (algebraMap K L)).discr := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun i _ => (RH.TwinPrime.discr_map_of_monic _ (hmonic i)).symm
    _ = ∏ i ∈ T, (Matrix.vandermonde (ρ i)).det ^ 2 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hρ i, RH.TwinPrime.discr_prod_X_sub_C]
    _ = δ * δ := by rw [hδ, ← Finset.prod_mul_distrib]; simp [sq]
    _ = algebraMap K L (k * k) := by rw [map_mul, hk]

end RH.PrimeTuples

#print axioms RH.PrimeTuples.isSquare_prod_discr
