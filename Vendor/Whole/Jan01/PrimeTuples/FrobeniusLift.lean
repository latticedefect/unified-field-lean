import Vendor.Whole.Jan01.PrimeTuples.FamilyCover
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental

/-!
# The family cover is a Galois curve over `k̄`, and the geometric Frobenius lifts to it

Step 2b of `dag/plans/2027-01-01_prime_tuples_every_degree.md`.

Let `k` be a finite field with `Q` elements, `K = k̄`, `L = K(t)`, `gᵢ ∈ k[X]` and `M = familyCover k g` the splitting field
of `∏ᵢ (gᵢ(X) + t)` over `L`.

* The geometric Frobenius `φ : t ↦ t^Q` of the line is a Frobenius endomorphism: its range is `L^Q`, since `K` is perfect
  (`frobRat_isFrobeniusEndo`), so it is integral (`frobRat_isIntegral`).
* If every `gᵢ` is monic of degree `n` with `gᵢ' ≠ 0` and the `gᵢ` are distinct, then `∏ᵢ (gᵢ + t)` is separable: a root
  `β ∈ K` of `gᵢ'` or of `gⱼ − gᵢ` would give `t = −gᵢ(β) ∈ K`. So `M / L` is Galois (`familyCover_isGalois`), and the
  `m n` roots are distinct (`exists_roots`).
* `M` is a curve over `K` (`familyCover_isCurveOver`): `t` is transcendental over `K` and `M / K(t)` is finite. It is
  generated over `K` by finitely many elements (`familyCover_fg`).
* `φ` lifts to a `K`-algebra endomorphism `ψ` of `M` with `ψ(ρ) = ρ^Q` on every root, and `ψ` is a Frobenius endomorphism
  (`frobenius_lift`), provided the Galois group contains every product of permutations of the roots of the factors.
  The splitting field lifts `φ` to some `ψ'`; since `gᵢ` has coefficients in `k`, `ψ'` permutes the `Q`-th powers of the
  roots of each factor, `ψ'(ρᵢₐ) = ρᵢ,σᵢ(a)^Q`; composing with the Galois element realising `σᵢ⁻¹` gives `ψ`. Its range is
  `M^Q` because both `{y : ψ y ∈ M^Q}` and `{x : x^Q ∈ ψ(M)}` contain `L` and the roots and are closed under sums and
  products, and the roots generate `M` over `L`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

variable {k : Type} [Field k] [Fintype k]

namespace FrobeniusLift

/-- `c ↦ c^Q` on `K`. -/
def coeffFrob : Kbar k →+* Kbar k := (FiniteField.frobeniusAlgHom k (Kbar k)).toRingHom

theorem coeffFrob_apply (c : Kbar k) : coeffFrob (k := k) c = c ^ Fintype.card k := rfl

/-- `K` is perfect: `c ↦ c^Q` is onto. -/
theorem coeffFrob_surjective : Function.Surjective (coeffFrob (k := k)) := fun c => by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Fintype.card_pos (α := k))
  exact ⟨d, hd⟩

/-- On `K[X]`, `f^Q = f^{(Q)}(X^Q)`, where `f^{(Q)}` raises the coefficients to the `Q`-th power. -/
theorem pow_card_eq_expand (f : (Kbar k)[X]) :
    f ^ Fintype.card k = expand (Kbar k) (Fintype.card k) (f.map (coeffFrob (k := k))) := by
  have h : (FiniteField.frobeniusAlgHom k (Kbar k)[X]).toRingHom =
      (expand (Kbar k) (Fintype.card k)).toRingHom.comp (mapRingHom (coeffFrob (k := k))) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [coeffFrob_apply]
    · simp
  exact congrArg (fun F => F f) h

/-- `frobRat (p / q) = p(X^Q) / q(X^Q)`. -/
theorem frobRat_div (p q : (Kbar k)[X]) :
    frobRat k (algebraMap _ (RatFunc (Kbar k)) p / algebraMap _ (RatFunc (Kbar k)) q) =
      algebraMap _ (RatFunc (Kbar k)) (expand (Kbar k) (Fintype.card k) p) /
        algebraMap _ (RatFunc (Kbar k)) (expand (Kbar k) (Fintype.card k) q) :=
  RatFunc.map_apply_div (expand (Kbar k) (Fintype.card k))
    (expand_nonZeroDivisors (Kbar k) (Fintype.card_pos (α := k))) p q

end FrobeniusLift

open FrobeniusLift in
/-- The geometric Frobenius `t ↦ t^Q` of the line over `k̄` has range `K(t)^Q`. -/
theorem frobRat_isFrobeniusEndo : AlgebraicCurve.IsFrobeniusEndo (Fintype.card k) (frobRat k) where
  pow_mem_range x := by
    refine ⟨algebraMap _ (RatFunc (Kbar k)) (x.num.map (coeffFrob (k := k))) /
      algebraMap _ (RatFunc (Kbar k)) (x.denom.map (coeffFrob (k := k))), ?_⟩
    rw [frobRat_div, ← pow_card_eq_expand, ← pow_card_eq_expand, map_pow, map_pow, ← div_pow,
      RatFunc.num_div_denom]
  mem_range_pow y := by
    obtain ⟨a, ha⟩ := Polynomial.map_surjective _ (coeffFrob_surjective (k := k)) y.num
    obtain ⟨b, hb⟩ := Polynomial.map_surjective _ (coeffFrob_surjective (k := k)) y.denom
    refine ⟨algebraMap _ (RatFunc (Kbar k)) a / algebraMap _ (RatFunc (Kbar k)) b, ?_⟩
    rw [← RatFunc.num_div_denom y, frobRat_div, ← ha, ← hb, ← pow_card_eq_expand, ← pow_card_eq_expand,
      map_pow, map_pow, div_pow]

/-- The geometric Frobenius of the line is integral. -/
theorem frobRat_isIntegral : (frobRat k).toRingHom.IsIntegral :=
  frobRat_isFrobeniusEndo.isIntegral Fintype.card_ne_zero

namespace FrobeniusLift

omit [Fintype k] in
/-- No constant of `K` is `t`. -/
theorem X_ne_algebraMap (c : Kbar k) :
    (RatFunc.X : RatFunc (Kbar k)) ≠ algebraMap (Kbar k) (RatFunc (Kbar k)) c := by
  intro h
  apply RatFunc.transcendental_X (K := Kbar k)
  rw [h]
  exact isAlgebraic_algebraMap c

/-- `p` is coprime to `X − r` when `p(r) ≠ 0`: `p = p(r) + (X − r) q`. -/
theorem isCoprime_X_sub_C_of_eval_ne_zero {F : Type*} [Field F] {p : F[X]} {r : F} (h : p.eval r ≠ 0) :
    IsCoprime p (X - C r) := by
  have hp := modByMonic_add_div p (X - C r)
  rw [modByMonic_X_sub_C_eq_C_eval] at hp
  have hc : IsCoprime (X - C r) (C (p.eval r) + (X - C r) * (p /ₘ (X - C r))) :=
    (isCoprime_one_right.of_isCoprime_of_dvd_right
      (isUnit_iff_dvd_one.mp (isUnit_C.mpr h.isUnit))).add_mul_left_right _
  rw [hp] at hc
  exact hc.symm

omit [Fintype k] in
/-- `G₀ + t` is coprime to every nonzero polynomial with coefficients in `K`: a common root is a root of the second in `K`,
where `G₀ + t` takes the value `G₀(β) + t ≠ 0`. -/
theorem isCoprime_add_X (G₀ : (Kbar k)[X]) {h : (Kbar k)[X]} (hh : h ≠ 0) :
    IsCoprime (G₀.map (algebraMap (Kbar k) (RatFunc (Kbar k))) + C RatFunc.X)
      (h.map (algebraMap (Kbar k) (RatFunc (Kbar k)))) := by
  have hs : (h.map (algebraMap (Kbar k) (RatFunc (Kbar k)))).Splits := (IsAlgClosed.splits h).map _
  have h0 : h.map (algebraMap (Kbar k) (RatFunc (Kbar k))) ≠ 0 := Polynomial.map_ne_zero hh
  rw [hs.eq_prod_roots]
  refine IsCoprime.mul_right ?_ ?_
  · refine isCoprime_one_right.of_isCoprime_of_dvd_right ?_
    exact isUnit_iff_dvd_one.mp (isUnit_C.mpr (leadingCoeff_ne_zero.mpr h0).isUnit)
  · refine Multiset.prod_induction _ _ (fun a b ha hb => ha.mul_right hb) isCoprime_one_right ?_
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
    have hroot : (h.map (algebraMap (Kbar k) (RatFunc (Kbar k)))).IsRoot r := (mem_roots h0).mp hr
    obtain ⟨β, rfl⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits h).mem_range_of_isRoot hh hroot)
    refine isCoprime_X_sub_C_of_eval_ne_zero ?_
    rw [eval_add, eval_C, eval_map, eval₂_at_apply]
    intro h1
    apply X_ne_algebraMap (-(G₀.eval β))
    rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact h1

omit [Fintype k] in
/-- The `i`-th factor, its coefficients written through `K`. -/
theorem familyFactor_eq {m : ℕ} (g : Fin m → k[X]) (i : Fin m) :
    familyFactor k g i = ((g i).map (algebraMap k (Kbar k))).map (algebraMap (Kbar k) (RatFunc (Kbar k))) +
      C RatFunc.X := by
  rw [familyFactor, Polynomial.map_map]

/-- `gᵢ + t` is separable when `gᵢ' ≠ 0`. -/
theorem familyFactor_separable {m : ℕ} (g : Fin m → k[X]) (i : Fin m) (hd : derivative (g i) ≠ 0) :
    (familyFactor k g i).Separable := by
  have hder : derivative (familyFactor k g i) =
      ((derivative (g i)).map (algebraMap k (Kbar k))).map (algebraMap (Kbar k) (RatFunc (Kbar k))) := by
    rw [familyFactor_eq, derivative_add, derivative_C, add_zero, derivative_map, derivative_map]
  rw [separable_def, hder, familyFactor_eq]
  exact isCoprime_add_X _ (Polynomial.map_ne_zero hd)

/-- `gᵢ + t` and `gⱼ + t` are coprime when `gᵢ ≠ gⱼ`. -/
theorem familyFactor_coprime {m : ℕ} (g : Fin m → k[X]) {i j : Fin m} (hij : g i ≠ g j) :
    IsCoprime (familyFactor k g i) (familyFactor k g j) := by
  have hj : familyFactor k g j =
      ((g j - g i).map (algebraMap k (Kbar k))).map (algebraMap (Kbar k) (RatFunc (Kbar k))) +
        familyFactor k g i * 1 := by
    simp only [familyFactor_eq, Polynomial.map_sub, mul_one]
    ring
  rw [hj]
  refine IsCoprime.add_mul_left_right ?_ 1
  rw [familyFactor_eq]
  exact isCoprime_add_X _ (Polynomial.map_ne_zero (sub_ne_zero.mpr hij.symm))

/-- `∏ᵢ (gᵢ + t)` is separable. -/
theorem familyPoly_separable {m : ℕ} (g : Fin m → k[X]) (hd : ∀ i, derivative (g i) ≠ 0)
    (hinj : Function.Injective g) : (familyPoly k g).Separable := by
  unfold familyPoly
  exact separable_prod (fun i j hij => familyFactor_coprime g (hinj.ne hij))
    (fun i => familyFactor_separable g i (hd i))

omit [Fintype k] in
/-- `∏ᵢ (gᵢ + t)` moved along a ring hom, factor by factor. -/
theorem familyPoly_map {m : ℕ} (g : Fin m → k[X]) {S : Type*} [CommSemiring S] (f : RatFunc (Kbar k) →+* S) :
    (familyPoly k g).map f = ∏ i, (familyFactor k g i).map f := by
  show (∏ i, familyFactor k g i).map f = _
  rw [Polynomial.map_prod]

omit [Fintype k] in
/-- `gᵢ + t` is monic of degree `n`. -/
theorem familyFactor_monic {m n : ℕ} (g : Fin m → k[X]) (i : Fin m)
    (hg : (g i).Monic ∧ (g i).natDegree = n) (hd : derivative (g i) ≠ 0) :
    (familyFactor k g i).Monic ∧ (familyFactor k g i).natDegree = n := by
  have hn : 0 < n := by
    rw [← hg.2]
    exact Nat.pos_of_ne_zero fun h0 => hd (derivative_of_natDegree_zero h0)
  have hm : ((g i).map (constMap k)).Monic := hg.1.map _
  have hdeg : ((g i).map (constMap k)).natDegree = n := by rw [natDegree_map, hg.2]
  refine ⟨hm.add_of_left ?_, by rw [familyFactor, natDegree_add_C, hdeg]⟩
  refine lt_of_le_of_lt degree_C_le ?_
  rw [degree_eq_natDegree hm.ne_zero, hdeg]
  exact_mod_cast hn

/-- A monic separable polynomial that splits is `∏ₐ (X − rₐ)` with distinct `rₐ`. -/
theorem exists_fin_roots {F : Type*} [Field F] {p : F[X]} (hs : p.Splits) (hm : p.Monic)
    (hsep : p.Separable) {n : ℕ} (hn : p.natDegree = n) :
    ∃ r : Fin n → F, p = ∏ a, (X - C (r a)) ∧ Function.Injective r := by
  classical
  have hnd := nodup_roots hsep
  have hcard : p.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hs.natDegree_eq_card_roots, hn]
  let e := p.roots.toFinset.equivFinOfCardEq hcard
  refine ⟨fun a => (e.symm a : F), ?_, Subtype.val_injective.comp e.symm.injective⟩
  show p = ∏ a : Fin n, (X - C (e.symm a : F))
  have h1 : ∏ a : Fin n, (X - C (e.symm a : F)) = ∏ x : p.roots.toFinset, (X - C (x : F)) :=
    Fintype.prod_equiv e.symm _ _ (fun a => rfl)
  rw [h1, Finset.prod_coe_sort p.roots.toFinset (fun x => X - C x), Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, hnd.dedup]
  exact hs.eq_prod_roots_of_monic hm

theorem eval_prod_X_sub_C_self {F : Type*} [Field F] {n : ℕ} (r : Fin n → F) (a : Fin n) :
    (∏ b, (X - C (r b))).eval (r a) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem not_isCoprime_of_common_root {F : Type*} [Field F] {p q : F[X]} {x : F} (hp : p.eval x = 0)
    (hq : q.eval x = 0) : ¬ IsCoprime p q := by
  rintro ⟨u, v, h⟩
  have := congrArg (eval x) h
  simp [eval_add, eval_mul, hp, hq] at this

omit [Fintype k] in
/-- `K(t) ⊆ K(t)`, inside `M`: every element of `L` lies in `K⟮t⟯`. -/
theorem algebraMap_mem_adjoin_X {m : ℕ} (g : Fin m → k[X]) (x : RatFunc (Kbar k)) :
    algebraMap (RatFunc (Kbar k)) (familyCover k g) x ∈
      IntermediateField.adjoin (Kbar k)
        ({algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X} : Set (familyCover k g)) := by
  have hp : ∀ p : (Kbar k)[X], algebraMap (RatFunc (Kbar k)) (familyCover k g) (algebraMap _ _ p) ∈
      IntermediateField.adjoin (Kbar k)
        ({algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X} : Set (familyCover k g)) := by
    intro p
    have h := (Polynomial.aeval_algHom_apply
      (IsScalarTower.toAlgHom (Kbar k) (RatFunc (Kbar k)) (familyCover k g)) RatFunc.X p).symm
    rw [RatFunc.aeval_X_left_eq_algebraMap] at h
    simp only [IsScalarTower.toAlgHom_apply] at h
    rw [h]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
  rw [← RatFunc.num_div_denom x, map_div₀]
  exact div_mem (hp _) (hp _)

omit [Fintype k] in
/-- `M` is finite over `K⟮t⟯`. -/
theorem finite_adjoin_X {m : ℕ} (g : Fin m → k[X]) :
    Module.Finite (IntermediateField.adjoin (Kbar k)
        ({algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X} : Set (familyCover k g)))
      (familyCover k g) := by
  classical
  obtain ⟨N, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc (Kbar k)) (M := familyCover k g)
  refine Module.finite_def.mpr ⟨Finset.univ.image b, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  rintro y -
  have hy : y ∈ Submodule.span (RatFunc (Kbar k)) (Set.range b) := by rw [hb]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add z w _ _ hz hw => exact add_mem hz hw
  | smul a z _ hz =>
    have : a • z = (⟨_, algebraMap_mem_adjoin_X g a⟩ : IntermediateField.adjoin (Kbar k)
        ({algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X} : Set (familyCover k g))) • z := by
      rw [Algebra.smul_def, IntermediateField.smul_def, smul_eq_mul]
    rw [this]
    exact Submodule.smul_mem _ _ hz

/-- A field finite over `K⟮y⟯` is generated over `K` by finitely many elements
(Sol `BombieriLower.exists_finset_adjoin_eq_top`, `Vendor/P2M/Sol/S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places.lean`). -/
theorem exists_finset_adjoin_eq_top {K M : Type*} [Field K] [Field M] [Algebra K M] (y : M)
    [Module.Finite (IntermediateField.adjoin K ({y} : Set M)) M] :
    ∃ s : Finset M, IntermediateField.adjoin K (s : Set M) = ⊤ := by
  classical
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := IntermediateField.adjoin K ({y} : Set M)) (M := M)
  refine ⟨insert y (Finset.univ.image b), ?_⟩
  rw [eq_top_iff]
  rintro m -
  have hm : m ∈ Submodule.span (IntermediateField.adjoin K ({y} : Set M)) (Set.range b) := by
    rw [hb]; exact Submodule.mem_top
  have hsub : IntermediateField.adjoin K ({y} : Set M) ≤
      IntermediateField.adjoin K ((insert y (Finset.univ.image b) : Finset M) : Set M) := by
    apply IntermediateField.adjoin.mono
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    simp
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    apply IntermediateField.subset_adjoin
    simp
  | zero => exact zero_mem _
  | add z w _ _ hz hw => exact add_mem hz hw
  | smul a z _ hz =>
    change (a : M) * z ∈ _
    exact mul_mem (hsub a.2) hz

omit [Fintype k] in
/-- Every element of `M` satisfies a property that holds on `L` and on the roots and is closed under sums and products:
the roots generate `M` over `L`. -/
theorem familyCover_induction {m n : ℕ} (g : Fin m → k[X]) (ρ : Fin m → Fin n → familyCover k g)
    (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) =
      ∏ a, (X - C (ρ i a)))
    (P : familyCover k g → Prop)
    (halg : ∀ x, P (algebraMap (RatFunc (Kbar k)) (familyCover k g) x)) (hroot : ∀ i a, P (ρ i a))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y))
    (y : familyCover k g) : P y := by
  have hy : y ∈ Algebra.adjoin (RatFunc (Kbar k)) ((familyPoly k g).rootSet (familyCover k g)) := by
    rw [SplittingField.adjoin_rootSet]; exact Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [mem_rootSet'] at hx
    obtain ⟨-, hx⟩ := hx
    rw [← eval_map_algebraMap, familyPoly_map, eval_prod] at hx
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hx
    rw [hρ i, eval_prod] at hi
    obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp hi
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at ha
    rw [ha]
    exact hroot i a
  | algebraMap r => exact halg r
  | add x y _ _ hx hy => exact hadd x y hx hy
  | mul x y _ _ hx hy => exact hmul x y hx hy

/-- `M` with `K(t)` acting through the geometric Frobenius `t ↦ t^Q`: the target of the lift. -/
def Twist {m : ℕ} (g : Fin m → k[X]) : Type := familyCover k g

instance {m : ℕ} (g : Fin m → k[X]) : Field (Twist g) := inferInstanceAs (Field (familyCover k g))

instance {m : ℕ} (g : Fin m → k[X]) : Algebra (RatFunc (Kbar k)) (Twist g) :=
  RingHom.toAlgebra (S := Twist g)
    ((algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (frobRat k).toRingHom)

end FrobeniusLift

open FrobeniusLift

/-- If every `gᵢ` is monic of degree `n`, `gᵢ' ≠ 0` and the `gᵢ` are distinct, the family cover is Galois over `K(t)`. -/
theorem familyCover_isGalois {m n : ℕ} (g : Fin m → k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (hd : ∀ i, derivative (g i) ≠ 0) (hinj : Function.Injective g) :
    IsGalois (RatFunc (Kbar k)) (familyCover k g) :=
  IsGalois.of_separable_splitting_field (familyPoly_separable g hd hinj)

/-- The family cover is a curve over `K`: `t` is transcendental and `M / K(t)` is finite. -/
theorem familyCover_isCurveOver {m : ℕ} (g : Fin m → k[X]) :
    AlgebraicCurve.IsCurveOver (Kbar k) (familyCover k g) := by
  have := finite_adjoin_X g
  exact AlgebraicCurve.isCurveOver_of_isAlgClosed_of_transcendental _
    ((transcendental_algebraMap_iff (algebraMap (RatFunc (Kbar k)) (familyCover k g)).injective).mpr
      RatFunc.transcendental_X)

/-- The family cover is finitely generated over `K`. -/
theorem familyCover_fg {m : ℕ} (g : Fin m → k[X]) :
    ∃ s : Finset (familyCover k g), IntermediateField.adjoin (Kbar k) (s : Set (familyCover k g)) = ⊤ := by
  have := finite_adjoin_X g
  exact exists_finset_adjoin_eq_top (algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X)

/-- The roots of the factors, enumerated: `gᵢ + t = ∏ₐ (X − ρᵢₐ)` in `M`, and the `m n` roots are distinct. -/
theorem exists_roots {m n : ℕ} (g : Fin m → k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (hd : ∀ i, derivative (g i) ≠ 0) (hinj : Function.Injective g) :
    ∃ ρ : Fin m → Fin n → familyCover k g,
      (∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a))) ∧
      Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2) := by
  classical
  have hsep := familyPoly_separable g hd hinj
  have hsplit : ((familyPoly k g).map (algebraMap (RatFunc (Kbar k)) (familyCover k g))).Splits :=
    SplittingField.splits (familyPoly k g)
  have hne : (familyPoly k g).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) ≠ 0 :=
    Polynomial.map_ne_zero hsep.ne_zero
  have hfac : ∀ i, ∃ r : Fin n → familyCover k g,
      (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (r a)) ∧
        Function.Injective r := by
    intro i
    obtain ⟨hmon, hdeg⟩ := familyFactor_monic g i (hg i) (hd i)
    have hsi : ((familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g))).Splits := by
      refine hsplit.of_dvd hne (Polynomial.map_dvd _ ?_)
      unfold familyPoly
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact exists_fin_roots hsi (hmon.map _) (familyFactor_separable g i (hd i)).map
      (by rw [natDegree_map, hdeg])
  choose ρ hρ hρinj using hfac
  refine ⟨ρ, hρ, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  simp only at hab
  by_cases hij : i = j
  · subst hij
    rw [hρinj i hab]
  · exfalso
    have hc : IsCoprime ((familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)))
        ((familyFactor k g j).map (algebraMap (RatFunc (Kbar k)) (familyCover k g))) :=
      (familyFactor_coprime g (hinj.ne hij)).map (mapRingHom (algebraMap (RatFunc (Kbar k)) (familyCover k g)))
    rw [hρ i, hρ j] at hc
    refine not_isCoprime_of_common_root (eval_prod_X_sub_C_self (ρ i) a) ?_ hc
    rw [hab]
    exact eval_prod_X_sub_C_self (ρ j) b

/-- **The geometric Frobenius lifts to the family cover.** If the Galois group of `M / K(t)` contains every product of
permutations of the roots of the factors, then `t ↦ t^Q` lifts to a `K`-algebra endomorphism `ψ` of `M` with `ψ(ρ) = ρ^Q`
on every root, and `ψ` is a Frobenius endomorphism of `M`. -/
theorem frobenius_lift {m n : ℕ} (g : Fin m → k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (ρ : Fin m → Fin n → familyCover k g)
    (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (hfull : ∀ π : Fin m → Equiv.Perm (Fin n), ∃ τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g,
      ∀ i a, τ (ρ i a) = ρ i (π i a)) :
    ∃ ψ : familyCover k g →ₐ[Kbar k] familyCover k g,
      AlgebraicCurve.IsFrobeniusEndo (Fintype.card k) ψ ∧
      (∀ x : RatFunc (Kbar k), ψ (algebraMap (RatFunc (Kbar k)) (familyCover k g) x) =
        algebraMap (RatFunc (Kbar k)) (familyCover k g) (frobRat k x)) ∧
      ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k := by
  classical
  -- the `Q`-th power on `M`
  have hpow : ∀ x y : familyCover k g,
      (x + y) ^ Fintype.card k = x ^ Fintype.card k + y ^ Fintype.card k :=
    fun x y => map_add (FiniteField.frobeniusAlgHom k (familyCover k g)) x y
  -- the constants `k` are fixed by `φ` and by the `Q`-th power
  have hconst : ((algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (frobRat k).toRingHom).comp (constMap k) =
      (algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (constMap k) := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  have hconst' : ((FiniteField.frobeniusAlgHom k (familyCover k g)).toRingHom.comp
      (algebraMap (RatFunc (Kbar k)) (familyCover k g))).comp (constMap k) =
      (algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (constMap k) := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      FiniteField.frobeniusAlgHom_apply, ← map_pow, FiniteField.pow_card]
  -- `gᵢ + t^Q = ∏ₐ (X − ρᵢₐ^Q)`
  have hG : ∀ i, (familyFactor k g i).map
      ((algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (frobRat k).toRingHom) =
        ∏ a, (X - C (ρ i a ^ Fintype.card k)) := by
    intro i
    have e1 : (familyFactor k g i).map
        ((algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (frobRat k).toRingHom) =
        (g i).map ((algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (constMap k)) +
          C (algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X ^ Fintype.card k) := by
      rw [familyFactor, Polynomial.map_add, Polynomial.map_map, hconst, Polynomial.map_C, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, frobRat_X, map_pow]
    have e2 : ((familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g))).map
        (FiniteField.frobeniusAlgHom k (familyCover k g)).toRingHom =
        (g i).map ((algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (constMap k)) +
          C (algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X ^ Fintype.card k) := by
      rw [familyFactor, Polynomial.map_add, Polynomial.map_add, Polynomial.map_map, Polynomial.map_map, hconst',
        Polynomial.map_C, Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        FiniteField.frobeniusAlgHom_apply]
    rw [e1, ← e2, hρ i, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, FiniteField.frobeniusAlgHom_apply]
  -- so the family, moved by `φ`, splits in `M`, and the splitting field lifts `φ`
  have hsplit : ((familyPoly k g).map (algebraMap (RatFunc (Kbar k)) (Twist g))).Splits := by
    show ((familyPoly k g).map
      ((algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (frobRat k).toRingHom)).Splits
    rw [familyPoly_map]
    exact Splits.prod fun i _ => by rw [hG i]; exact Splits.prod fun a _ => Splits.X_sub_C _
  obtain ⟨ψ1, hψ1⟩ : ∃ ψ1 : familyCover k g →+* familyCover k g, ∀ x,
      ψ1 (algebraMap (RatFunc (Kbar k)) (familyCover k g) x) =
        algebraMap (RatFunc (Kbar k)) (familyCover k g) (frobRat k x) :=
    ⟨(SplittingField.lift (familyPoly k g) hsplit).toRingHom,
      fun x => (SplittingField.lift (familyPoly k g) hsplit).commutes x⟩
  -- `ψ1` permutes the `Q`-th powers of the roots of each factor
  have hperm : ∀ i a, ∃ b, ψ1 (ρ i a) = ρ i b ^ Fintype.card k := by
    intro i a
    have h0 : ((familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g))).eval (ρ i a) = 0 := by
      rw [hρ i]; exact eval_prod_X_sub_C_self _ a
    have h1 : (((familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g))).map ψ1).eval
        (ψ1 (ρ i a)) = 0 := by
      rw [eval_map, eval₂_at_apply, h0, map_zero]
    have hcomp : ψ1.comp (algebraMap (RatFunc (Kbar k)) (familyCover k g)) =
        (algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (frobRat k).toRingHom :=
      RingHom.ext hψ1
    rw [Polynomial.map_map, hcomp, hG i, eval_prod] at h1
    obtain ⟨b, -, hb⟩ := Finset.prod_eq_zero_iff.mp h1
    exact ⟨b, by simpa [sub_eq_zero] using hb⟩
  choose σ hσ using hperm
  have hσinj : ∀ i, Function.Injective (σ i) := by
    intro i a a' h
    have h1 : ψ1 (ρ i a) = ψ1 (ρ i a') := by rw [hσ, hσ, h]
    exact congrArg Prod.snd (hρinj (a₁ := (i, a)) (a₂ := (i, a')) (ψ1.injective h1))
  let σe : Fin m → Equiv.Perm (Fin n) := fun i =>
    Equiv.ofBijective (σ i) (Finite.injective_iff_bijective.mp (hσinj i))
  obtain ⟨τ, hτ⟩ := hfull (fun i => (σe i).symm)
  -- compose with the Galois element realising `σᵢ⁻¹`
  obtain ⟨ψ2, hψ2root, hψ2alg⟩ : ∃ ψ2 : familyCover k g →+* familyCover k g,
      (∀ i a, ψ2 (ρ i a) = ρ i a ^ Fintype.card k) ∧
      ∀ x, ψ2 (algebraMap (RatFunc (Kbar k)) (familyCover k g) x) =
        algebraMap (RatFunc (Kbar k)) (familyCover k g) (frobRat k x) := by
    refine ⟨ψ1.comp τ.toRingEquiv.toRingHom, fun i a => ?_, fun x => ?_⟩
    · show ψ1 (τ (ρ i a)) = _
      have hs : σ i ((σe i).symm a) = a := (σe i).apply_symm_apply a
      rw [hτ i a, hσ, hs]
    · show ψ1 (τ (algebraMap (RatFunc (Kbar k)) (familyCover k g) x)) = _
      rw [τ.commutes x, hψ1]
  have hψ2K : ∀ c : Kbar k, ψ2 (algebraMap (Kbar k) (familyCover k g) c) = algebraMap (Kbar k) (familyCover k g) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply (Kbar k) (RatFunc (Kbar k)) (familyCover k g) c, hψ2alg,
      (frobRat k).commutes]
  refine ⟨{ toRingHom := ψ2, commutes' := hψ2K }, ⟨fun x => ?_, fun y => ?_⟩, fun x => hψ2alg x,
    fun i a => hψ2root i a⟩
  · show ∃ y, ψ2 y = x ^ Fintype.card k
    refine familyCover_induction g ρ hρ (fun x => ∃ y, ψ2 y = x ^ Fintype.card k) ?_ ?_ ?_ ?_ x
    · intro w
      obtain ⟨v, hv⟩ := (frobRat_isFrobeniusEndo (k := k)).pow_mem_range w
      exact ⟨algebraMap _ _ v, by rw [hψ2alg, hv, map_pow]⟩
    · intro i a
      exact ⟨ρ i a, hψ2root i a⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' + y', by rw [map_add, hx, hy, hpow]⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' * y', by rw [map_mul, hx, hy, mul_pow]⟩
  · show ∃ x, ψ2 y = x ^ Fintype.card k
    refine familyCover_induction g ρ hρ (fun y => ∃ x, ψ2 y = x ^ Fintype.card k) ?_ ?_ ?_ ?_ y
    · intro w
      obtain ⟨v, hv⟩ := (frobRat_isFrobeniusEndo (k := k)).mem_range_pow w
      exact ⟨algebraMap _ _ v, by rw [hψ2alg, hv, map_pow]⟩
    · intro i a
      exact ⟨ρ i a, hψ2root i a⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' + y', by rw [map_add, hx, hy, hpow]⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' * y', by rw [map_mul, hx, hy, mul_pow]⟩

end RH.PrimeTuples

#print axioms RH.PrimeTuples.frobRat_isFrobeniusEndo
#print axioms RH.PrimeTuples.frobRat_isIntegral
#print axioms RH.PrimeTuples.familyCover_isGalois
#print axioms RH.PrimeTuples.familyCover_isCurveOver
#print axioms RH.PrimeTuples.familyCover_fg
#print axioms RH.PrimeTuples.exists_roots
#print axioms RH.PrimeTuples.frobenius_lift
