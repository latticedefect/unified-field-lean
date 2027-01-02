import Vendor.Whole.Jan02.ClassComparison.Charpoly
import Vendor.Whole.Jan02.ClassComparison.CoverScheme

/-!
# (I), part 4b: the twisted form `Y_a` of the ordered-root cover, and `#Y_a(F) = S_a(1)`

Tom, 2027-01-02: "Go on to I.4".

Fix a basis `b₀, …, b_n` of `L` over `F` (`[L : F] = n + 1`). For `c ∈ 𝔸^{n+1}` let `M(c) = Σ_j c_j · M(b_j)` be the matrix of multiplication
by `x = Σ_j c_j b_j` (`twMat`, entries linear in `c` with coefficients in `F`). The twisted form of the ordered-root cover is

  `Y_a = Spec F[c₀, …, c_n]/J_a`,  `J_a` the coefficients of `(charpoly M(c) − a) mod g`   (`twRem`, `twIdeal`, `twRing`):

the Weil restriction of `𝔸¹` from `L` to `F`, cut by the cover's condition. Its Frobenius is `σ ∘ Fr` on `X_a`, so the untwisted trace
formula (Stacks 03V2) applies to `Y_a` directly.

* **`map_twMat`**: at `c ∈ F^{n+1}`, `M(c)` is the matrix of `Σ_j c_j b_j`;
* **`kills_twIdeal_iff`**: `aeval c` kills `J_a` exactly when `(minpoly x)^{(n+1)/deg} ≡ a (mod g)`, `x = Σ c_j b_j`
  (`charpoly_leftMulMatrix_eq`);
* **`twPointsEquiv`**: the `F`-points of `Y_a` in the AxiomWeil port's form are those `c`;
* **`card_twPoints`**: their number is `S_a(1) = progSum F (n + 1) g a`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset Matrix Algebra AlgebraicGeometry CategoryTheory RH.TwinEveryDegree.AffinePoints

namespace RH.ClassComparison

variable {F : Type} [Field F] {L : Type} [Field L] [Algebra F L] {N : ℕ}

/-- The universal matrix of multiplication, `M(c) = Σ_j c_j · M(b_j)`. -/
def twMat (b : Module.Basis (Fin N) F L) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) F) :=
  ∑ j, (MvPolynomial.X j : MvPolynomial (Fin N) F) • (leftMulMatrix b (b j)).map MvPolynomial.C

/-- The universal remainder `(charpoly M(c) − a) mod g`. -/
def twRem (b : Module.Basis (Fin N) F L) (g a : F[X]) : (MvPolynomial (Fin N) F)[X] :=
  ((twMat b).charpoly - a.map MvPolynomial.C) %ₘ g.map MvPolynomial.C

/-- The ideal of the twisted form. -/
def twIdeal (b : Module.Basis (Fin N) F L) (g a : F[X]) : Ideal (MvPolynomial (Fin N) F) :=
  Ideal.span (Set.range fun j : ℕ => (twRem b g a).coeff j)

/-- The ring of the twisted form `Y_a`. -/
abbrev twRing (b : Module.Basis (Fin N) F L) (g a : F[X]) : Type := MvPolynomial (Fin N) F ⧸ twIdeal b g a

/-- **At `c ∈ F^N`, `M(c)` is the matrix of `x = Σ_j c_j b_j`.** -/
theorem map_twMat (b : Module.Basis (Fin N) F L) (c : Fin N → F) :
    (twMat b).map (MvPolynomial.aeval c) = leftMulMatrix b (∑ j, c j • b j) := by
  ext i k
  simp only [twMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, map_smul]

variable [FiniteDimensional F L]

/-- **`aeval c` kills `J_a` exactly when `(minpoly x)^{N/deg} ≡ a (mod g)`**, `x = Σ c_j b_j`. -/
theorem kills_twIdeal_iff (b : Module.Basis (Fin N) F L) {g : F[X]} (hg : g.Monic) (a : F[X]) (c : Fin N → F) :
    (∀ p ∈ twIdeal b g a, MvPolynomial.aeval c p = 0) ↔
      (minpoly F (∑ j, c j • b j)) ^ (N / (minpoly F (∑ j, c j • b j)).natDegree) %ₘ g = a %ₘ g := by
  set x := ∑ j, c j • b j with hx
  have hN : Module.finrank F L = N := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hmap : (twRem b g a).map (MvPolynomial.aeval c).toRingHom = ((leftMulMatrix b x).charpoly - a) %ₘ g := by
    unfold twRem
    rw [map_modByMonic _ (hg.map _), Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map]
    have e : (MvPolynomial.aeval c).toRingHom.comp (MvPolynomial.C : F →+* MvPolynomial (Fin N) F) = RingHom.id F := by
      ext r; simp
    rw [e, Polynomial.map_id, Polynomial.map_id, ← Matrix.charpoly_map]
    congr 2
    exact congrArg Matrix.charpoly (map_twMat b c)
  rw [charpoly_leftMulMatrix_eq F b x, hN] at hmap
  rw [← sub_eq_zero, ← sub_modByMonic, ← hmap]
  constructor
  · intro h
    ext j
    rw [coeff_map, coeff_zero]
    exact h _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h p hp
    have hle : twIdeal b g a ≤ RingHom.ker (MvPolynomial.aeval c).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      have := congrArg (fun P => P.coeff j) h
      simpa [coeff_map] using this
    exact hle hp

/-- **The `F`-points of `Y_a`**, in the port's form, are the `c ∈ F^N` on it. -/
def twPointsEquiv (b : Module.Basis (Fin N) F L) {g : F[X]} (hg : g.Monic) (a : F[X]) :
    {x : Spec (.of F) ⟶ Spec (.of (twRing b g a)) //
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap F (twRing b g a))) = Spec.map (CommRingCat.ofHom (algebraMap F F))} ≃
      {c : Fin N → F // (minpoly F (∑ j, c j • b j)) ^ (N / (minpoly F (∑ j, c j • b j)).natDegree) %ₘ g = a %ₘ g} :=
  (specPointsEquiv (twRing b g a) F).trans <|
    (quotPointsEquiv _ (twIdeal b g a) F).trans <|
      Equiv.subtypeEquiv (mvPointsEquiv (Fin N) F) fun ψ => by
        have e : ∀ p, ψ p = MvPolynomial.aeval (mvPointsEquiv (Fin N) F ψ) p := fun p =>
          congrArg (fun φ => φ p) (MvPolynomial.aeval_unique ψ)
        simp only [e]
        exact kills_twIdeal_iff b hg a _

variable [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L]

omit [FiniteDimensional F L] in
open Classical in
/-- **`#Y_a(F) = S_a(1)`.** -/
theorem card_twPoints (n : ℕ) (b : Module.Basis (Fin (n + 1)) F L) (g a : F[X]) :
    Fintype.card {c : Fin (n + 1) → F //
      (minpoly F (∑ j, c j • b j)) ^ ((n + 1) / (minpoly F (∑ j, c j • b j)).natDegree) %ₘ g = a %ₘ g} =
      RH.TwinEveryDegree.progSum F (n + 1) g a := by
  have hN : Module.finrank F L = n + 1 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [RH.TwinEveryDegree.progSum_eq_card (n + 1) (by omega) hN g a, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv b.equivFun.symm.toEquiv fun c => ?_)
  simp [Module.Basis.equivFun_symm_apply]

end RH.ClassComparison

#print axioms RH.ClassComparison.map_twMat
#print axioms RH.ClassComparison.kills_twIdeal_iff
#print axioms RH.ClassComparison.twPointsEquiv
#print axioms RH.ClassComparison.card_twPoints
