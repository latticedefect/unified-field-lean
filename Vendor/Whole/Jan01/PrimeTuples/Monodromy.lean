import Vendor.Whole.Jan01.ChowlaMany.Many

/-!
# Step 1 of the prime-tuple count in every degree: each shifted family has Galois group `S_n`

Tom, 2027-01-01: "Start step 1" (`dag/plans/2027-01-01_prime_tuples_every_degree.md`).

The family of Bary-Soroker's count is `f_c + h = Xⁿ + Σ_{j<n} c_j Xʲ + h`, `h` of degree `< n`, with the coefficients `c_j` free. Over the
field `K = k(c₀, …, c_{n−1})` it is the generic monic polynomial of degree `n`, moved by a constant shift, so its Galois group is `S_n`
over every field `k` (in particular over `𝔽̄_q`, where it is the geometric monodromy group Chebotarev needs). No ramification theory:

* `galActionHom_bijective_of_perm`: if `p` splits over `L` with distinct roots `r : σ → L`, and every permutation of `σ` is realised by a
  `K`-automorphism of `L`, then `Gal(p)` acts on the roots as the full symmetric group.
* The realisation: `L = k(x_σ)`, the roots `−xᵢ` of `∏ᵢ (X + xᵢ)`; renaming the variables by `π ∈ S_σ` is an automorphism of `L`, and it
  fixes the coefficients, which are the elementary symmetric functions (`rename_coeffMap`). The coefficients `c_j ↦ e_{n−j}` are
  algebraically independent (`coeffMap_injective`, from Mathlib's `esymmAlgHom_injective`, the fundamental theorem of symmetric
  polynomials), so `K` embeds in `L`.
* `gal_card_of_symmetric`: for any domain `A`, any injective `ψ : A → k[x_σ]` into the symmetric polynomials and any `P ∈ A[X]` with
  `ψ(P) = ∏ᵢ (X + xᵢ)`: `|Gal(P / Frac A)| = n!`.
* `gal_card_generic`, `gal_card_shift`: the generic polynomial `Xⁿ + Σ cⱼXʲ` and every shift `+ h`, `deg h < n`, have Galois group of
  order `n!` over `k(c)`; `gal_card_shift_fin` at `σ = Fin n`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

/-! ### All permutations realised gives `S_n` -/

section Abstract

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L] [Fintype σ]

theorem ne_zero_of_map_eq_prod {p : K[X]} {r : σ → L}
    (hp : p.map (algebraMap K L) = ∏ i, (X - C (r i))) : p ≠ 0 := by
  intro h0
  rw [h0, Polynomial.map_zero] at hp
  exact (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)).ne_zero hp.symm

theorem splits_of_map_eq_prod {p : K[X]} {r : σ → L}
    (hp : p.map (algebraMap K L) = ∏ i, (X - C (r i))) : (p.map (algebraMap K L)).Splits := by
  rw [hp]; exact Splits.prod fun _ _ => Splits.X_sub_C _

theorem mem_rootSet_of_map_eq_prod {p : K[X]} {r : σ → L}
    (hp : p.map (algebraMap K L) = ∏ i, (X - C (r i))) (x : L) : x ∈ p.rootSet L ↔ ∃ i, r i = x := by
  classical
  rw [mem_rootSet, aeval_def, eval₂_eq_eval_map, hp, eval_prod]
  simp only [ne_eq, ne_zero_of_map_eq_prod hp, not_false_eq_true, true_and, eval_sub, eval_X, eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, sub_eq_zero]
  exact exists_congr fun i => eq_comm

/-- The roots of `p` in `L`, indexed by `σ`. -/
def rootEquiv {p : K[X]} {r : σ → L} (hr : Function.Injective r)
    (hp : p.map (algebraMap K L) = ∏ i, (X - C (r i))) : σ ≃ p.rootSet L :=
  Equiv.ofBijective (fun i => ⟨r i, (mem_rootSet_of_map_eq_prod hp _).2 ⟨i, rfl⟩⟩)
    ⟨fun i j h => hr (congrArg Subtype.val h), fun x => by
      obtain ⟨i, hi⟩ := (mem_rootSet_of_map_eq_prod hp x).1 x.2
      exact ⟨i, Subtype.ext hi⟩⟩

/-- **Every permutation realised gives the full symmetric group.** -/
theorem galActionHom_bijective_of_perm {p : K[X]} {r : σ → L} (hr : Function.Injective r)
    (hp : p.map (algebraMap K L) = ∏ i, (X - C (r i))) [Fact ((p.map (algebraMap K L)).Splits)]
    (haut : ∀ π : Equiv.Perm σ, ∃ g : L ≃ₐ[K] L, ∀ i, g (r i) = r (π i)) :
    Function.Bijective (Gal.galActionHom p L) := by
  refine ⟨Gal.galActionHom_injective p L, fun τ => ?_⟩
  set e := rootEquiv hr hp with he
  obtain ⟨g, hg⟩ := haut ((e.trans τ).trans e.symm)
  refine ⟨Gal.restrict p L g, Equiv.ext fun x => Subtype.ext ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective x
  rw [Gal.galActionHom_restrict]
  have h1 : ((e i : p.rootSet L) : L) = r i := rfl
  have h2 : ∀ j, r j = ((e j : p.rootSet L) : L) := fun j => rfl
  rw [h1, hg, h2]
  simp

end Abstract

/-! ### Monic polynomials over a ring -/

section Monic

variable {R : Type*} [CommRing R]

/-- `Xⁿ + Σ_{j<n} c_j Xʲ`. Over a field it is `RH.ChowlaAll.monicOf`. -/
def genMonic (n : ℕ) (c : Fin n → R) : R[X] := X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

theorem coeff_lowSum' {n : ℕ} (c : Fin n → R) (m : ℕ) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff m = if h : m < n then c ⟨m, h⟩ else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro i _ hi
      rw [if_neg]
      intro hk; apply hi; ext; simp [hk]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    omega

theorem coeff_genMonic {n : ℕ} (c : Fin n → R) (m : ℕ) :
    (genMonic n c).coeff m = if h : m < n then c ⟨m, h⟩ else if m = n then 1 else 0 := by
  rw [genMonic, coeff_add, coeff_lowSum', coeff_X_pow]
  split_ifs <;> first | omega | simp

theorem genMonic_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (c : Fin n → R) :
    (genMonic n c).map f = genMonic n (fun j => f (c j)) := by
  simp [genMonic, Polynomial.map_add, Polynomial.map_sum]

end Monic

/-! ### The generic polynomial -/

section Generic

variable (k : Type*) [Field k] (σ : Type*) [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- `c_j ↦ e_{n−j}`: the coefficient `c_j` of `Xʲ` goes to the coefficient of `Xʲ` in `∏ᵢ (X + xᵢ)`. -/
def coeffMap (n : ℕ) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval fun j => MvPolynomial.esymm σ k (n - j)

/-- **The coefficients are algebraically independent** (the fundamental theorem of symmetric polynomials). -/
theorem coeffMap_injective (hn : Fintype.card σ = n) : Function.Injective (coeffMap k σ n) := by
  have h : ∀ p, coeffMap k σ n p =
      (MvPolynomial.esymmAlgHom σ k n (MvPolynomial.rename Fin.rev p)).val := by
    intro p
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_rename, coeffMap]
    congr 2
    funext j
    have := j.isLt
    simp only [Function.comp_apply, Fin.val_rev]
    congr 1
    omega
  intro p q hpq
  rw [h, h] at hpq
  exact MvPolynomial.rename_injective _ Fin.rev_injective
    (MvPolynomial.esymmAlgHom_injective k hn.ge (Subtype.ext hpq))

/-- **The coefficients are symmetric.** -/
theorem rename_coeffMap (π : Equiv.Perm σ) (p : MvPolynomial (Fin n) k) :
    MvPolynomial.rename π (coeffMap k σ n p) = coeffMap k σ n p := by
  have : (MvPolynomial.rename (π : σ → σ)).comp (coeffMap k σ n) = coeffMap k σ n := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, coeffMap, MvPolynomial.aeval_X]
    exact MvPolynomial.esymm_isSymmetric σ k _ π
  exact AlgHom.congr_fun this p

/-- **Vieta**: `Xⁿ + Σ e_{n−j} Xʲ = ∏ᵢ (X + xᵢ)`. -/
theorem genMonic_esymm (hn : Fintype.card σ = n) :
    genMonic n (fun j => MvPolynomial.esymm σ k (n - j)) = ∏ i : σ, (X + C (MvPolynomial.X i)) := by
  subst hn
  have hdeg : (∏ i : σ, (X + C (MvPolynomial.X i) : (MvPolynomial σ k)[X])).natDegree = Fintype.card σ := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]; simp
  ext m
  rw [coeff_genMonic]
  split_ifs with h1 h2
  · rw [MvPolynomial.prod_X_add_C_coeff k σ m h1.le]
  · subst h2
    rw [MvPolynomial.prod_X_add_C_coeff k σ _ le_rfl, Nat.sub_self, MvPolynomial.esymm_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **Galois group `S_n` from symmetric coefficients.** For a domain `A`, an injective `ψ : A → k[x_σ]` with symmetric values, and
`P ∈ A[X]` with `ψ(P) = ∏ᵢ (X + xᵢ)`: the Galois group of `P` over `Frac A` has order `|σ|!`. -/
theorem gal_card_of_symmetric {A : Type*} [CommRing A] [IsDomain A] (ψ : A →+* MvPolynomial σ k)
    (hψ : Function.Injective ψ) (hsym : ∀ (π : Equiv.Perm σ) (a : A), MvPolynomial.rename π (ψ a) = ψ a)
    (P : A[X]) (hP : P.map ψ = ∏ i : σ, (X + C (MvPolynomial.X i))) :
    Fintype.card (P.map (algebraMap A (FractionRing A))).Gal = (Fintype.card σ).factorial := by
  classical
  set L := FractionRing (MvPolynomial σ k)
  have hinj : Function.Injective ((algebraMap (MvPolynomial σ k) L).comp ψ) :=
    (IsFractionRing.injective (MvPolynomial σ k) L).comp hψ
  letI : Algebra (FractionRing A) L := (IsFractionRing.lift hinj).toAlgebra
  have halg : ∀ a : A, algebraMap (FractionRing A) L (algebraMap A (FractionRing A) a) =
      algebraMap (MvPolynomial σ k) L (ψ a) := fun a => IsFractionRing.lift_algebraMap hinj a
  set r : σ → L := fun i => -algebraMap (MvPolynomial σ k) L (MvPolynomial.X i) with hr_def
  have hr : Function.Injective r := fun i j h =>
    MvPolynomial.X_injective ((IsFractionRing.injective (MvPolynomial σ k) L) (neg_injective h))
  have hp : (P.map (algebraMap A (FractionRing A))).map (algebraMap (FractionRing A) L) =
      ∏ i, (X - C (r i)) := by
    rw [Polynomial.map_map, show (algebraMap (FractionRing A) L).comp (algebraMap A (FractionRing A)) =
      (algebraMap (MvPolynomial σ k) L).comp ψ from RingHom.ext halg, ← Polynomial.map_map, hP,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hr_def, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, C_neg, sub_neg_eq_add]
  haveI : Fact (((P.map (algebraMap A (FractionRing A))).map (algebraMap (FractionRing A) L)).Splits) :=
    ⟨splits_of_map_eq_prod hp⟩
  have haut : ∀ π : Equiv.Perm σ, ∃ g : L ≃ₐ[FractionRing A] L, ∀ i, g (r i) = r (π i) := by
    intro π
    let g₀ : L ≃+* L :=
      IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) (MvPolynomial.renameEquiv k π).toRingEquiv
    have hg₀ : ∀ b, g₀ (algebraMap (MvPolynomial σ k) L b) =
        algebraMap (MvPolynomial σ k) L (MvPolynomial.rename π b) := fun b =>
      IsFractionRing.ringEquivOfRingEquiv_algebraMap _ b
    have hcomm : ∀ x : FractionRing A,
        g₀ (algebraMap (FractionRing A) L x) = algebraMap (FractionRing A) L x := by
      have : (g₀ : L →+* L).comp (algebraMap (FractionRing A) L) = algebraMap (FractionRing A) L := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors A)
        refine RingHom.ext fun a => ?_
        simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
        rw [halg, hg₀, hsym]
      exact fun x => RingHom.congr_fun this x
    refine ⟨AlgEquiv.ofRingEquiv hcomm, fun i => ?_⟩
    show g₀ (-algebraMap (MvPolynomial σ k) L (MvPolynomial.X i)) =
      -algebraMap (MvPolynomial σ k) L (MvPolynomial.X (π i))
    rw [map_neg, hg₀, MvPolynomial.rename_X]
  have hbij := galActionHom_bijective_of_perm hr hp haut
  rw [Fintype.card_congr (Equiv.ofBijective _ hbij), Fintype.card_perm]
  congr 1
  exact (Fintype.card_congr (rootEquiv hr hp)).symm

/-- The generic monic polynomial `Xⁿ + Σ_{j<n} c_j Xʲ` over `k[c]`. -/
def genericPoly (k : Type*) [Field k] (n : ℕ) : (MvPolynomial (Fin n) k)[X] :=
  genMonic n fun j => MvPolynomial.X j

/-- **The generic polynomial has Galois group `S_n`** over `k(c₀, …, c_{n−1})`, every field `k`. -/
theorem gal_card_generic (hn : Fintype.card σ = n) :
    Fintype.card ((genericPoly k n).map (algebraMap _ (FractionRing (MvPolynomial (Fin n) k)))).Gal =
      n.factorial := by
  have key := gal_card_of_symmetric k σ (coeffMap k σ n).toRingHom (coeffMap_injective k σ hn)
    (fun π a => rename_coeffMap k σ π a) (genericPoly k n) ?_
  · rw [key, hn]
  rw [genericPoly, genMonic_map, ← genMonic_esymm k σ hn]
  congr 1
  funext j
  simp [coeffMap]

/-- The shift `c_j ↦ c_j − h_j`. -/
def shiftMap (n : ℕ) (h : k[X]) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval fun j => MvPolynomial.X j - MvPolynomial.C (h.coeff j)

theorem shiftMap_injective (n : ℕ) (h : k[X]) : Function.Injective (shiftMap k n h) := by
  have hinv : (shiftMap k n (-h)).comp (shiftMap k n h) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [shiftMap]
  exact Function.LeftInverse.injective (g := shiftMap k n (-h)) fun p => AlgHom.congr_fun hinv p

/-- **Every shift of the generic polynomial has Galois group `S_n`**: for `h ∈ k[X]` of degree `< n`, the polynomial
`Xⁿ + Σ_{j<n} c_j Xʲ + h(X)` over `k(c₀, …, c_{n−1})` has a Galois group of order `n!`. -/
theorem gal_card_shift (hn : Fintype.card σ = n) (h : k[X]) (hd : h.natDegree < n) :
    Fintype.card ((genericPoly k n + h.map MvPolynomial.C).map
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) k)))).Gal = n.factorial := by
  have key := gal_card_of_symmetric k σ ((coeffMap k σ n).toRingHom.comp (shiftMap k n h).toRingHom)
    ((coeffMap_injective k σ hn).comp (shiftMap_injective k n h))
    (fun π a => rename_coeffMap k σ π _) (genericPoly k n + h.map MvPolynomial.C) ?_
  · rw [key, hn]
  rw [← genMonic_esymm k σ hn]
  ext m
  rw [Polynomial.map_add, coeff_add, genericPoly, genMonic_map, coeff_genMonic, coeff_genMonic,
    Polynomial.map_map, coeff_map]
  have hC : ∀ a : k, ((coeffMap k σ n).toRingHom.comp (shiftMap k n h).toRingHom).comp MvPolynomial.C a =
      MvPolynomial.C a := fun a => by simp [shiftMap, coeffMap]
  rw [hC]
  split_ifs with h1 h2
  · simp [shiftMap, coeffMap]
  · subst h2; rw [coeff_eq_zero_of_natDegree_lt hd]; simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- **At `σ = Fin n`**: `Xⁿ + Σ c_j Xʲ + h` has Galois group of order `n!` over `k(c)`. -/
theorem gal_card_shift_fin (n : ℕ) (h : k[X]) (hd : h.natDegree < n) :
    Fintype.card ((genericPoly k n + h.map MvPolynomial.C).map
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) k)))).Gal = n.factorial :=
  gal_card_shift k (Fin n) (Fintype.card_fin n) h hd

end Generic

end RH.PrimeTuples

#print axioms RH.PrimeTuples.galActionHom_bijective_of_perm
#print axioms RH.PrimeTuples.coeffMap_injective
#print axioms RH.PrimeTuples.gal_card_of_symmetric
#print axioms RH.PrimeTuples.gal_card_generic
#print axioms RH.PrimeTuples.gal_card_shift
#print axioms RH.PrimeTuples.gal_card_shift_fin
