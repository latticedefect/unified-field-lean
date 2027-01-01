import Vendor.Whole.Jan01.OpenAIGalois.Statement

/-!
# What OpenAI's weight–monodromy, unramified Fontaine–Mazur and Galois reciprocity give here

Mined from OpenAI's release of 31 December 2026 (`openai/math` at `a2bbc6fd79ca`), the named statements of `Statement.lean`.

**Proved here.**
* **`eq_scalar_of_sq`**: a semisimple endomorphism `f` with `(f − a)² = 0` is the scalar `a` (its minimal polynomial is
  squarefree and divides `(X − a)²`). **`jordan_not_semisimple`**: the Jordan block `!![a, b; 0, a]`, `b ≠ 0`, is not
  semisimple.
* **`wd_scalar_of_sq`**, from `WeightMonodromyStatement`: for every semisimple geometric representation, at every finite
  place, every Weil group element whose Weil–Deligne operator `f` has `(f − a)² = 0` acts by the scalar `a`. So no Jordan
  block occurs in Frobenius: the corner is zero.
* **`finite_of_unramified_everywhere`**, from `UnramifiedFontaineMazurStatement`: a continuous `p`-adic representation
  unramified at every prime has finite image; **`ramified_of_infinite_image`**: if the image is infinite, then outside any
  finite set of primes avoiding `p` there is a prime with ramification.
* **`samePair_of_same_cusp`**, from a `Correspondence`: two irreducible geometric representations that match the same cusp
  form with the same weight have the same Weil–Deligne pair at every finite place.

**Joins, stated honestly.**
* *Weight–monodromy and `RH.KummerPhoton` (`Jordan.lean`, `Strings.lean`).* `jordan_not_semisimple` is the statement that
  OpenAI's Frobenius semisimplicity excludes the matrix whose corner `RH.KummerPhoton.jordan_detect` reads by "power minus
  scalar", and whose traces `RH.KummerPhoton.jordan_trace` shows to be those of a scalar. The Collatz holonomy mod a prime
  of the gap (`RH.KummerPhoton.holo_mod_jordan`) is such a matrix over `𝔽_ℓ`; it is not a Weil–Deligne operator, so the
  statement says nothing about Collatz cycles: the common object is the corner, not the theorem. The monodromy filtration
  `Monodromy` is centred with `N^j` an isomorphism from grade `j` to grade `−j`; on `Sym^r` of the plane the string of
  `RH.KummerPhoton.string_length` (`N^r ≠ 0`, `N^{r+1} = 0`) has the grades `−r, −r + 2, …, r`. That this string satisfies
  the fields of `Monodromy` is not proved here.
* *Galois reciprocity and the tree's `RH.GLnGalois.Reciprocity`* (`Vendor/Whole/Dec31/GLnLanglands/Statement.lean`, from
  constantterm/gln) and `RH.GLnGalois.curve_automorphic`. Both say that irreducible geometric Galois representations and
  algebraic cusp forms of `GL_n` correspond. They are stated on different definitions: OpenAI's on `Closures`, `World`,
  `Completions`, `Atlas` and `Cusps`; constantterm's on its own `Langlands` group and cuspidal representations. The bridge,
  not proved and not stated as a theorem: an equivalence between OpenAI's `Cusps A` and constantterm's cuspidal
  representations of `GL_n` over the adeles compatible with Satake parameters, and between their Galois sides. With it,
  OpenAI's `Correspondence` adds to the tree the Hodge–Tate weights (`Angles`), the real signs (`Signs`) and the Weil–Deligne
  pairs at the places above `p` (`FiniteMatch`, `localCompatibility`).
* *Unramified Fontaine–Mazur and XVII's examples.* The cyclotomic character `ℚ_p(1)` is unramified outside `p` with infinite
  image: it is ramified at `p`, so it is allowed; OpenAI's statement is that ramification at `p` (or at infinitely many
  primes) is the only way to an infinite image. XVII's `ℚ_ℓ ⊕ ℚ_ℓ(1)` and the Tate module of `y² = x³ − x` over `ℚ(i)` are
  ramified at `ℓ` and are not covered by this statement; they are about Hodge–Tate weights `{0, 1}`, a different theorem
  (XVII, Theorem 1.1), not ported here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIGalois

open Function Filter _root_.Topology _root_.NumberField Polynomial
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
  OAI.NumberTheory.Langlands.Challenges.GaloisTheory

/-! ## 1. Frobenius semisimplicity excludes the Jordan block -/

/-- **A semisimple endomorphism with `(f − a)² = 0` is the scalar `a`.** -/
theorem eq_scalar_of_sq {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (a : K) (hs : f.IsSemisimple)
    (h2 : (f - algebraMap K (Module.End K V) a) ^ 2 = 0) : f = algebraMap K (Module.End K V) a := by
  have hm : minpoly K f ∣ (X - C a) ^ 2 := minpoly.dvd K f (by simp [h2])
  have hsq : Squarefree (minpoly K f) := by
    first
    | exact hs.minpoly_squarefree
    | exact Module.End.IsSemisimple.minpoly_squarefree hs
  have hq : Prime (X - C a : K[X]) := Polynomial.prime_X_sub_C a
  have hd : minpoly K f ∣ X - C a := by
    obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hq 2).1 hm
    interval_cases i
    · exact hassoc.dvd.trans (by simp)
    · exact hassoc.dvd.trans (by simp)
    · exfalso
      have hqq : (X - C a) * (X - C a) ∣ minpoly K f := by rw [← sq]; exact hassoc.symm.dvd
      exact hq.not_unit (hsq _ hqq)
  have h0 : aeval f (X - C a) = 0 := by
    obtain ⟨q, hq⟩ := hd
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  simpa [sub_eq_zero] using h0

/-- **The Jordan block is not semisimple.** -/
theorem jordan_not_semisimple {K : Type*} [Field K] (a b : K) (hb : b ≠ 0) :
    ¬ Module.End.IsSemisimple (Matrix.toLinAlgEquiv' !![a, b; 0, a] : Module.End K (Fin 2 → K)) := by
  intro hs
  set J : Matrix (Fin 2) (Fin 2) K := !![a, b; 0, a]
  have hsq : (J - algebraMap K (Matrix (Fin 2) (Fin 2) K) a) ^ 2 = 0 := by
    rw [Matrix.algebraMap_eq_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (Matrix.toLinAlgEquiv' J - algebraMap K (Module.End K (Fin 2 → K)) a) ^ 2 = 0 := by
    rw [← (Matrix.toLinAlgEquiv' (R := K) (n := Fin 2)).commutes a, ← map_sub, ← map_pow, hsq, map_zero]
  have he := eq_scalar_of_sq _ a hs h2
  rw [← (Matrix.toLinAlgEquiv' (R := K) (n := Fin 2)).commutes a] at he
  have hJ := (Matrix.toLinAlgEquiv' (R := K) (n := Fin 2)).injective he
  have h01 := congrFun (congrFun hJ 0) 1
  rw [Matrix.algebraMap_eq_diagonal] at h01
  simp [J] at h01
  exact hb h01

/-- **From weight–monodromy: no Jordan block in the Weil–Deligne representation of a semisimple geometric
representation.** -/
theorem wd_scalar_of_sq (h : WeightMonodromyStatement) :
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧
      ∀ (F : Type) [Field F] [NumberField F], ∃ w : World p F, w.SoundAt b ∧
        ∀ X : GaloisRep p F, w.Geometric X → X.Semisimple → ∀ v g (a : Coeff p),
          ((w.D X v).r.ρ g - algebraMap (Coeff p) (Module.End (Coeff p) (w.D X v).r) a) ^ 2 = 0 →
          (w.D X v).r.ρ g = algebraMap (Coeff p) (Module.End (Coeff p) (w.D X v).r) a := by
  obtain ⟨Ω, hΩ⟩ := h
  refine ⟨Ω, fun p _ => ?_⟩
  obtain ⟨b, hb, -, hF⟩ := hΩ p
  refine ⟨b, hb, fun F _ _ => ?_⟩
  obtain ⟨w, hw, hX⟩ := hF F
  refine ⟨w, hw, fun X hXg hXs v g a h2 => ?_⟩
  exact eq_scalar_of_sq _ a ((hX X hXg).2.2 hXs v g) h2

/-! ## 2. Unramified Fontaine–Mazur -/

section

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L] [IsAlgClosure F L]
  {p : ℕ} [Fact p.Prime] {k : Type} [NormedField k] [NormedAlgebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

include p in
/-- **Unramified everywhere, finite image.** -/
theorem finite_of_unramified_everywhere (h : UnramifiedFontaineMazurStatement)
    (ρ : Representation k Gal(L/F) V) (hc : ∀ (x : V) (f : V →ₗ[k] k), Continuous (fun g => f (ρ g x)))
    (hu : ∀ ℓ : Nat.Primes, ∀ w : AbsoluteValue L ℝ, w ℓ.val < 1 →
      ∀ g : Gal(L/F), (∀ x : L, w x ≤ 1 → w (g x - x) < 1) → ρ g = 1) :
    (Set.range ρ).Finite :=
  h (p := p) ρ hc ∅ (by simp) (fun ℓ _ => hu ℓ)

/-- **An infinite image needs ramification outside every finite set of primes avoiding `p`.** -/
theorem ramified_of_infinite_image (h : UnramifiedFontaineMazurStatement)
    (ρ : Representation k Gal(L/F) V) (hc : ∀ (x : V) (f : V →ₗ[k] k), Continuous (fun g => f (ρ g x)))
    (hinf : (Set.range ρ).Infinite) (S : Finset Nat.Primes) (hp : ∀ ℓ ∈ S, ℓ.val ≠ p) :
    ∃ ℓ : Nat.Primes, ℓ ∉ S ∧ ∃ w : AbsoluteValue L ℝ, w ℓ.val < 1 ∧
      ∃ g : Gal(L/F), (∀ x : L, w x ≤ 1 → w (g x - x) < 1) ∧ ρ g ≠ 1 := by
  by_contra hno
  push_neg at hno
  exact hinf (h (p := p) ρ hc S hp fun ℓ hℓ w hw g hg => hno ℓ hℓ w hw g hg)

end

/-! ## 3. Galois reciprocity: one cusp form, one Weil–Deligne pair at every place -/

/-- `HilbRep.IsIso` is reflexive. -/
theorem hilbRep_isIso_refl {G : Type*} [Group G] [TopologicalSpace G] (π : HilbRep G) : π.IsIso π :=
  ⟨LinearIsometryEquiv.refl ℂ π, fun _ _ => rfl⟩

section

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}
variable [Closures] {p : ℕ} [Fact p.Prime] {A : Atlas C n}

/-- **Two irreducible geometric representations matching the same cusp form with the same weight have the same
Weil–Deligne pair at every finite place.** -/
theorem samePair_of_same_cusp (w : World p F) (ι : Coeff p ≃+* ℂ) (φ : ∀ v, (w.s v).W) (B : Cusps A) (b : Beaker p)
    (h : Correspondence w ι φ B b) {X Y : GaloisRep p F} {π : B.P} {a : ℤ}
    (hX : IrreducibleGeometric w n X) (hY : IrreducibleGeometric w n Y)
    (mX : Match w ι φ B X π a) (mY : Match w ι φ B Y π a) (v : FinPlace F) :
    SamePair (w.D X v) (w.D Y v) :=
  (h.localCompatibility X Y π π a hX hY mX mY v).1 (hilbRep_isIso_refl _)

end

end RH.OpenAIGalois

#print axioms RH.OpenAIGalois.eq_scalar_of_sq
#print axioms RH.OpenAIGalois.jordan_not_semisimple
#print axioms RH.OpenAIGalois.wd_scalar_of_sq
#print axioms RH.OpenAIGalois.finite_of_unramified_everywhere
#print axioms RH.OpenAIGalois.ramified_of_infinite_image
#print axioms RH.OpenAIGalois.hilbRep_isIso_refl
#print axioms RH.OpenAIGalois.samePair_of_same_cusp
