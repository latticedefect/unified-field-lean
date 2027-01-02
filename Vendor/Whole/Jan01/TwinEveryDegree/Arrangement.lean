import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.NormChar

/-!
# (II), the elementary step: Lemma 3's short sum is a character sum on the complement of `M` hyperplanes in `𝔸ᵗ`

Tom, 2027-01-01: "do (I) and (II)".

Lichtman's proof of Lemma 3 (p. 5) puts a quadratic Kummer local system on a product of punctured lines and restricts it to the
affine `t`-space of the `v` with `deg v < t`. Here that space and its hyperplanes are made explicit, with no cohomology.

For `P` monic irreducible, `θ_P` its root in `k_P = F[X]/(P)` and `E` an algebraic closure of `F`:

* **`quadChar_eq_norm`**, **`dvd_iff_norm_eq_zero`**: `η_P(y) = χ_q(N_{k_P/F}(y))`, and `P ∣ y` exactly when the norm is `0`.
* **`norm_eq_prod_hyperplanes`**: `N_{k_P/F}(y mod P) = Π_σ y(σθ_P)` in `E`, over the `deg P` embeddings `σ : k_P → E`
  (`card_embeddings`).
* **`eval_lowPoly_sub`**: at `v = Σ_{i<t} cᵢ Xⁱ`, `(v − a)(σθ_P) = Σ_i cᵢ (σθ_P)ⁱ − a(σθ_P)`: an affine-linear form in `c ∈ 𝔽_qᵗ`
  (`hyperplane`).
* **`uLocal_eq_norm`**, **`prod_uLocal_eq`**, **`shortSum_eq_arrangement`**: the sum of Lemma 3 is
  `Σ_{c ∈ 𝔽_qᵗ} 1[c avoids the hyperplanes ℓ_{P,a,σ}, a ∈ C_P] · χ_q(Π_P Π_{a ∈ S_P} N(v_c − a))`, and that product is
  `Π_P Π_{a ∈ S_P} Π_σ ℓ_{P,a,σ}(c)` in `E` (`prod_norms_eq_prod_hyperplanes`). There are `M = Σ_P |C_P| deg P` hyperplanes.

So (II) is a statement about the quadratic character of a product of `|S|` of the `M` hyperplanes on their complement in `𝔸ᵗ`:
the geometric side, the Kummer sheaf `ℒ_χ(Π_{S} ℓ)` on `U = 𝔸ᵗ − ⋃ ℓ = 0`, its `Hⁱ_c` (Lemma 1: `dim ≤ C(M, i)`) and their weights
(Weil II), is what remains.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree.Arrangement

open RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **`η_P(y) = χ_q(N_{k_P/F}(y mod P))`.** -/
theorem quadChar_eq_norm (hF : ringChar F ≠ 2) {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (y : F[X]) :
    quadChar P y = (quadraticChar F (Algebra.norm F (AdjoinRoot.mk P y)) : ℝ) := by
  rw [quadChar_eq_resultant hF hPm hP, ← AdjoinRoot.norm_mk_eq_resultant hPm]

/-- **`P ∣ y` exactly when the norm of `y mod P` is `0`.** -/
theorem dvd_iff_norm_eq_zero {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (y : F[X]) :
    P ∣ y ↔ Algebra.norm F (AdjoinRoot.mk P y) = 0 := by
  haveI := Fact.mk hP
  haveI := hPm.finite_adjoinRoot
  rw [Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]

/-- **The local factor in norms**: `u_P(x) = 1[N(x − a) ≠ 0, a ∈ C_P] · χ_q(Π_{a ∈ S_P} N(x − a))`. -/
theorem uLocal_eq_norm (hF : ringChar F ≠ 2) {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (Cp Sp : Finset F[X])
    (x : F[X]) :
    uLocal P Cp Sp x = if ∀ a ∈ Cp, Algebra.norm F (AdjoinRoot.mk P (x - a)) ≠ 0 then
      ((quadraticChar F (∏ a ∈ Sp, Algebra.norm F (AdjoinRoot.mk P (x - a))) : ℤ) : ℝ) else 0 := by
  unfold uLocal
  by_cases h : ∃ a ∈ Cp, P ∣ x - a
  · rw [if_pos h, if_neg]
    obtain ⟨a, ha, hd⟩ := h
    exact fun hall => hall a ha ((dvd_iff_norm_eq_zero hPm hP _).1 hd)
  · rw [if_neg h, if_pos fun a ha hn => h ⟨a, ha, (dvd_iff_norm_eq_zero hPm hP _).2 hn⟩, map_prod, Int.cast_prod]
    exact Finset.prod_congr rfl fun a _ => quadChar_eq_norm hF hPm hP _

/-- **The product of the local factors.** -/
theorem prod_uLocal_eq (hF : ringChar F ≠ 2) (Ps : Finset F[X]) (hPs : ∀ P ∈ Ps, P.Monic ∧ Irreducible P)
    (Cp Sp : F[X] → Finset F[X]) (x : F[X]) :
    ∏ P ∈ Ps, uLocal P (Cp P) (Sp P) x =
      if ∀ P ∈ Ps, ∀ a ∈ Cp P, Algebra.norm F (AdjoinRoot.mk P (x - a)) ≠ 0 then
        ((quadraticChar F (∏ P ∈ Ps, ∏ a ∈ Sp P, Algebra.norm F (AdjoinRoot.mk P (x - a))) : ℤ) : ℝ) else 0 := by
  rw [Finset.prod_congr rfl fun P hP => uLocal_eq_norm hF (hPs P hP).1 (hPs P hP).2 (Cp P) (Sp P) x]
  by_cases h : ∀ P ∈ Ps, ∀ a ∈ Cp P, Algebra.norm F (AdjoinRoot.mk P (x - a)) ≠ 0
  · rw [if_pos h, Finset.prod_congr rfl fun P hP => if_pos (h P hP), map_prod, Int.cast_prod]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨P, hP, a, ha, hn⟩ := h
    exact Finset.prod_eq_zero hP (if_neg fun hall => hall a ha hn)

/-- **The sum of Lemma 3 as a character sum on `𝔽_qᵗ`.** -/
theorem shortSum_eq_norms (hF : ringChar F ≠ 2) (Ps : Finset F[X]) (hPs : ∀ P ∈ Ps, P.Monic ∧ Irreducible P)
    (Cp Sp : F[X] → Finset F[X]) (t : ℕ) :
    ∑ c : Fin t → F, ∏ P ∈ Ps, uLocal P (Cp P) (Sp P) (lowPoly t c) =
      ∑ c : Fin t → F, if ∀ P ∈ Ps, ∀ a ∈ Cp P, Algebra.norm F (AdjoinRoot.mk P (lowPoly t c - a)) ≠ 0 then
        ((quadraticChar F (∏ P ∈ Ps, ∏ a ∈ Sp P, Algebra.norm F (AdjoinRoot.mk P (lowPoly t c - a))) : ℤ) : ℝ) else 0 :=
  Finset.sum_congr rfl fun c _ => prod_uLocal_eq hF Ps hPs Cp Sp (lowPoly t c)

/-! ## The hyperplanes -/

variable (E : Type) [Field E] [Algebra F E] [IsAlgClosed E]

/-- **The norm is the product over the embeddings**: `N_{k_P/F}(y mod P) = Π_σ y(σθ_P)` in `E`. -/
theorem norm_eq_prod_hyperplanes {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (y : F[X]) :
    haveI := Fact.mk hP
    haveI := hPm.finite_adjoinRoot
    haveI : Algebra.IsSeparable F (AdjoinRoot P) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    algebraMap F E (Algebra.norm F (AdjoinRoot.mk P y)) = ∏ σ : AdjoinRoot P →ₐ[F] E, aeval (σ (AdjoinRoot.root P)) y := by
  haveI := Fact.mk hP
  haveI := hPm.finite_adjoinRoot
  haveI : Algebra.IsSeparable F (AdjoinRoot P) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  rw [Algebra.norm_eq_prod_embeddings]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← AdjoinRoot.aeval_eq, aeval_algHom_apply]

/-- **There are `deg P` embeddings**, so `deg P` hyperplanes for each puncture. -/
theorem card_embeddings {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) :
    haveI := Fact.mk hP
    haveI := hPm.finite_adjoinRoot
    haveI : Algebra.IsSeparable F (AdjoinRoot P) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    Fintype.card (AdjoinRoot P →ₐ[F] E) = P.natDegree := by
  haveI := Fact.mk hP
  haveI := hPm.finite_adjoinRoot
  haveI : Algebra.IsSeparable F (AdjoinRoot P) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  rw [AlgHom.card, (AdjoinRoot.powerBasis hP.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

/-- **The hyperplane** `ℓ_{θ,a}(c) = Σ_{i<t} cᵢ θⁱ − a(θ)` on `𝔽_qᵗ`, for a point `θ ∈ E` and a polynomial `a`. -/
def hyperplane (t : ℕ) (θ : E) (a : F[X]) (c : Fin t → F) : E :=
  ∑ i : Fin t, algebraMap F E (c i) * θ ^ (i : ℕ) - aeval θ a

/-- **At `v = Σ cᵢ Xⁱ`, `(v − a)(θ)` is the affine-linear form `ℓ_{θ,a}(c)`.** -/
theorem eval_lowPoly_sub (t : ℕ) (θ : E) (a : F[X]) (c : Fin t → F) :
    aeval θ (lowPoly t c - a) = hyperplane E t θ a c := by
  simp [lowPoly, hyperplane, map_sum, aeval_X_pow]

/-- **The norms at the punctures are products of hyperplanes**: `N(v_c − a) = Π_σ ℓ_{σθ_P, a}(c)`. -/
theorem norm_eq_prod_hyperplane {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (t : ℕ) (a : F[X]) (c : Fin t → F) :
    haveI := Fact.mk hP
    haveI := hPm.finite_adjoinRoot
    haveI : Algebra.IsSeparable F (AdjoinRoot P) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    algebraMap F E (Algebra.norm F (AdjoinRoot.mk P (lowPoly t c - a))) =
      ∏ σ : AdjoinRoot P →ₐ[F] E, hyperplane E t (σ (AdjoinRoot.root P)) a c := by
  rw [norm_eq_prod_hyperplanes E hPm hP]
  exact Finset.prod_congr rfl fun σ _ => eval_lowPoly_sub E t _ a c

/-- **A norm vanishes exactly when `c` is on one of its `deg P` hyperplanes.** -/
theorem norm_ne_zero_iff {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (t : ℕ) (a : F[X]) (c : Fin t → F) :
    Algebra.norm F (AdjoinRoot.mk P (lowPoly t c - a)) ≠ 0 ↔
      ∀ σ : AdjoinRoot P →ₐ[F] E, hyperplane E t (σ (AdjoinRoot.root P)) a c ≠ 0 := by
  haveI := Fact.mk hP
  haveI := hPm.finite_adjoinRoot
  haveI : Algebra.IsSeparable F (AdjoinRoot P) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h := norm_eq_prod_hyperplane E hPm hP t a c
  rw [Ne, ← (algebraMap F E).injective.eq_iff, map_zero, h, Finset.prod_eq_zero_iff]
  push_neg
  exact ⟨fun h σ => h σ (Finset.mem_univ σ), fun h σ _ => h σ⟩

open Classical in
/-- **Lemma 3's short sum on the complement of the hyperplanes.** The sum over `deg v < t` of `Π_P u_P(v mod P)` is the sum over the
`c ∈ 𝔽_qᵗ` off every hyperplane `ℓ_{σθ_P, a}`, `a ∈ C_P`, of `χ_q` of the product of the norms at the `a ∈ S_P`. -/
theorem shortSum_eq_arrangement (hF : ringChar F ≠ 2) (Ps : Finset F[X]) (hPs : ∀ P ∈ Ps, P.Monic ∧ Irreducible P)
    (Cp Sp : F[X] → Finset F[X]) (t : ℕ) :
    ∑ c : Fin t → F, ∏ P ∈ Ps, uLocal P (Cp P) (Sp P) (lowPoly t c) =
      ∑ c : Fin t → F, if ∀ P ∈ Ps, ∀ a ∈ Cp P, ∀ σ : AdjoinRoot P →ₐ[F] E,
          hyperplane E t (σ (AdjoinRoot.root P)) a c ≠ 0 then
        ((quadraticChar F (∏ P ∈ Ps, ∏ a ∈ Sp P, Algebra.norm F (AdjoinRoot.mk P (lowPoly t c - a))) : ℤ) : ℝ) else 0 := by
  rw [shortSum_eq_norms hF Ps hPs Cp Sp t]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : (∀ P ∈ Ps, ∀ a ∈ Cp P, Algebra.norm F (AdjoinRoot.mk P (lowPoly t c - a)) ≠ 0) ↔
      ∀ P ∈ Ps, ∀ a ∈ Cp P, ∀ σ : AdjoinRoot P →ₐ[F] E, hyperplane E t (σ (AdjoinRoot.root P)) a c ≠ 0 :=
    forall₂_congr fun P hP => forall₂_congr fun a _ => norm_ne_zero_iff E (hPs P hP).1 (hPs P hP).2 t a c
  by_cases h : ∀ P ∈ Ps, ∀ a ∈ Cp P, Algebra.norm F (AdjoinRoot.mk P (lowPoly t c - a)) ≠ 0
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg fun h' => h (e.2 h')]

end RH.TwinEveryDegree.Arrangement

end

#print axioms RH.TwinEveryDegree.Arrangement.shortSum_eq_arrangement
#print axioms RH.TwinEveryDegree.Arrangement.norm_eq_prod_hyperplane
#print axioms RH.TwinEveryDegree.Arrangement.card_embeddings
