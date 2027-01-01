import Vendor.Whole.Jan01.PrimeTuples.DirCover
import Vendor.Whole.Jan01.PrimeTuples.FrobeniusLift

/-!
# The cover along a direction `v` is a Galois curve over `k̄`, and the geometric Frobenius lifts to it

Part A of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md` (Tom, 2027-01-01: "now do characteristic p ≤ n").

Let `k` be a finite field with `Q` elements, `K = k̄`, `L = K(t)`, `gᵢ, v ∈ k[X]` and `M = dirCover k g v` the splitting field of
`∏ᵢ (gᵢ(X) + t·v(X))` over `L`. The model is `FrobeniusLift` (the family `gᵢ + t`); what changes is separability.

* **`gᵢ + t·v` is separable in every characteristic** (`dirFactor_separable`). With `W = g'v − gv'`,
  `v · (g + tv)' − v' · (g + tv) = W`, a polynomial over `K`. `W ≠ 0`: if `g` is monic of degree `n` and `deg v = n − 1`, the
  coefficient of `X^{2n−2}` in `W` is `n · lc v − (n − 1) · lc v = lc v` (`coeff_W`), in every characteristic. And `g + t·v` is
  coprime to every nonzero `H ∈ K[X]` when `g, v` are coprime (`isCoprime_add_X_mul`): at a root `β ∈ K` of `H`, `v(β) = 0`
  forces `g(β) ≠ 0`, and `v(β) ≠ 0` would give `t = −g(β)/v(β) ∈ K`. So `g + t·v` is coprime to `W`, hence to its derivative.
* `gᵢ + t·v` and `gⱼ + t·v` differ by `gⱼ − gᵢ ∈ K[X]`, nonzero for `i ≠ j`: coprime (`dirFactor_coprime`). So `∏ᵢ (gᵢ + t·v)`
  is separable, `M / L` is Galois (`dirCover_isGalois`) and its `m n` roots are distinct (`dir_exists_roots`).
* `M` is a curve over `K` and finitely generated (`dirCover_isCurveOver`, `dirCover_fg`): `t` is transcendental, `M / K(t)` finite.
* **The geometric Frobenius lifts** (`dir_frobenius_lift`): `t ↦ t^Q` sends `gᵢ + t·v` to `gᵢ + t^Q·v`, since the coefficients of
  `gᵢ` and `v` lie in `k`, and this is `∏ₐ (X − ρᵢₐ^Q)`; the splitting field lifts `t ↦ t^Q` to some `ψ'` permuting the `Q`-th
  powers of the roots of each factor, and composing with the Galois element realising the inverse permutations gives `ψ` with
  `ψ(ρ) = ρ^Q`, a Frobenius endomorphism of `M`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

variable {k : Type} [Field k] [Fintype k]

namespace DirLift

open FrobeniusLift

/-- **The coefficient of `X^{2d}` in `W = G'V − GV'` is `lc V`** when `G` is monic of degree `d + 1` and `deg V = d`:
`(d + 1) · lc V − d · lc V`, in every characteristic. -/
theorem coeff_W {L : Type*} [Field L] {G V : L[X]} {d : ℕ} (hG : G.Monic) (hGd : G.natDegree = d + 1)
    (hVd : V.natDegree = d) :
    (derivative G * V - G * derivative V).coeff (d + d) = V.leadingCoeff := by
  have hG1 : G.coeff (d + 1) = 1 := by rw [← hGd]; exact hG.coeff_natDegree
  have h1 : (derivative G * V).coeff (d + d) = ((d : L) + 1) * V.leadingCoeff := by
    rw [coeff_mul_add_eq_of_natDegree_le ((natDegree_derivative_le G).trans (by omega)) hVd.le, coeff_derivative, hG1,
      leadingCoeff, hVd]
    ring
  have h2 : (G * derivative V).coeff (d + d) = (d : L) * V.leadingCoeff := by
    rcases d with _ | e
    · rw [derivative_of_natDegree_zero hVd]
      simp
    · rw [show e + 1 + (e + 1) = (e + 2) + e by omega,
        coeff_mul_add_eq_of_natDegree_le (by omega : G.natDegree ≤ e + 2) ((natDegree_derivative_le V).trans (by omega)),
        coeff_derivative, show e + 2 = e + 1 + 1 by omega, hG1, leadingCoeff, hVd]
      push_cast
      ring
  rw [coeff_sub, h1, h2]
  ring

/-- `W = G'V − GV' ≠ 0` when `G` is monic of degree `deg V + 1` and `V ≠ 0`. -/
theorem W_ne_zero {L : Type*} [Field L] {G V : L[X]} (hG : G.Monic) (hGd : G.natDegree = V.natDegree + 1)
    (hV : V ≠ 0) : derivative G * V - G * derivative V ≠ 0 := by
  intro h
  have h1 := coeff_W hG hGd rfl
  rw [h, coeff_zero] at h1
  exact leadingCoeff_ne_zero.mpr hV h1.symm

omit [Fintype k] in
/-- **`G + t·V` is coprime to every nonzero polynomial with coefficients in `K`**, when `G, V` are coprime: at a root `β ∈ K`
of the second, `V(β) = 0` forces `G(β) ≠ 0`, and `V(β) ≠ 0` would give `t = −G(β)/V(β) ∈ K`. -/
theorem isCoprime_add_X_mul {G V : (Kbar k)[X]} (hGV : IsCoprime G V) {H : (Kbar k)[X]} (hH : H ≠ 0) :
    IsCoprime (G.map (algebraMap (Kbar k) (RatFunc (Kbar k))) +
        C RatFunc.X * V.map (algebraMap (Kbar k) (RatFunc (Kbar k))))
      (H.map (algebraMap (Kbar k) (RatFunc (Kbar k)))) := by
  have hs : (H.map (algebraMap (Kbar k) (RatFunc (Kbar k)))).Splits := (IsAlgClosed.splits H).map _
  have h0 : H.map (algebraMap (Kbar k) (RatFunc (Kbar k))) ≠ 0 := Polynomial.map_ne_zero hH
  rw [hs.eq_prod_roots]
  refine IsCoprime.mul_right ?_ ?_
  · refine isCoprime_one_right.of_isCoprime_of_dvd_right ?_
    exact isUnit_iff_dvd_one.mp (isUnit_C.mpr (leadingCoeff_ne_zero.mpr h0).isUnit)
  · refine Multiset.prod_induction _ _ (fun a b ha hb => ha.mul_right hb) isCoprime_one_right ?_
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
    have hroot : (H.map (algebraMap (Kbar k) (RatFunc (Kbar k)))).IsRoot r := (mem_roots h0).mp hr
    obtain ⟨β, rfl⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits H).mem_range_of_isRoot hH hroot)
    refine isCoprime_X_sub_C_of_eval_ne_zero ?_
    rw [eval_add, eval_mul, eval_C, eval_map, eval_map, eval₂_at_apply, eval₂_at_apply]
    intro h1
    by_cases hv : V.eval β = 0
    · rw [hv, map_zero, mul_zero, add_zero, map_eq_zero] at h1
      exact not_isCoprime_of_common_root h1 hv hGV
    · apply X_ne_algebraMap (-(G.eval β) / V.eval β)
      have hv' : algebraMap (Kbar k) (RatFunc (Kbar k)) (V.eval β) ≠ 0 := (_root_.map_ne_zero _).mpr hv
      rw [map_div₀, map_neg, eq_div_iff hv', ← sub_eq_zero, ← h1]
      ring

omit [Fintype k] in
/-- The `i`-th factor, its coefficients written through `K`. -/
theorem dirFactor_eq {m : ℕ} (g : Fin m → k[X]) (v : k[X]) (i : Fin m) :
    dirFactor k g v i = ((g i).map (algebraMap k (Kbar k))).map (algebraMap (Kbar k) (RatFunc (Kbar k))) +
      C RatFunc.X * (v.map (algebraMap k (Kbar k))).map (algebraMap (Kbar k) (RatFunc (Kbar k))) := by
  rw [dirFactor, Polynomial.map_map, Polynomial.map_map]

omit [Fintype k] in
/-- **`gᵢ + t·v` is separable**, in every characteristic, when `gᵢ` is monic of degree `n`, `deg v = n − 1` and `gᵢ, v` are
coprime. -/
theorem dirFactor_separable {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (i : Fin m)
    (hg : (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hcop : IsCoprime (g i) v) :
    (dirFactor k g v i).Separable := by
  have hGV : IsCoprime ((g i).map (algebraMap k (Kbar k))) (v.map (algebraMap k (Kbar k))) :=
    (isCoprime_map _).mpr hcop
  have hGm : ((g i).map (algebraMap k (Kbar k))).Monic := hg.1.map _
  have hGd : ((g i).map (algebraMap k (Kbar k))).natDegree = (v.map (algebraMap k (Kbar k))).natDegree + 1 := by
    rw [natDegree_map, natDegree_map, hg.2, hv]
  have hV0 : v.map (algebraMap k (Kbar k)) ≠ 0 := by
    intro h
    rw [h, isCoprime_zero_right] at hGV
    have := natDegree_eq_zero_of_isUnit hGV
    omega
  have hW := W_ne_zero hGm hGd hV0
  rw [separable_def, dirFactor_eq]
  set G := (g i).map (algebraMap k (Kbar k)) with hG
  set V := v.map (algebraMap k (Kbar k)) with hV
  set P := G.map (algebraMap (Kbar k) (RatFunc (Kbar k))) +
    C RatFunc.X * V.map (algebraMap (Kbar k) (RatFunc (Kbar k))) with hP
  clear_value P
  clear_value G V
  have hder : derivative P = (derivative G).map (algebraMap (Kbar k) (RatFunc (Kbar k))) +
      C RatFunc.X * (derivative V).map (algebraMap (Kbar k) (RatFunc (Kbar k))) := by
    rw [hP, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_map, derivative_map]
  have hc : IsCoprime P ((derivative G * V - G * derivative V).map (algebraMap (Kbar k) (RatFunc (Kbar k)))) :=
    hP ▸ isCoprime_add_X_mul hGV hW
  have hid : (derivative G * V - G * derivative V).map (algebraMap (Kbar k) (RatFunc (Kbar k))) =
      V.map (algebraMap (Kbar k) (RatFunc (Kbar k))) * derivative P +
        P * (-(derivative V).map (algebraMap (Kbar k) (RatFunc (Kbar k)))) := by
    rw [hder, hP, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
    ring
  rw [hid] at hc
  exact hc.of_add_mul_left_right.of_mul_right_right

omit [Fintype k] in
/-- `gᵢ + t·v` and `gⱼ + t·v` are coprime when `gᵢ ≠ gⱼ` and `gᵢ, v` are coprime: they differ by `gⱼ − gᵢ ∈ K[X]`. -/
theorem dirFactor_coprime {m : ℕ} (g : Fin m → k[X]) (v : k[X]) {i j : Fin m} (hij : g i ≠ g j)
    (hcop : IsCoprime (g i) v) : IsCoprime (dirFactor k g v i) (dirFactor k g v j) := by
  have hj : dirFactor k g v j =
      ((g j - g i).map (algebraMap k (Kbar k))).map (algebraMap (Kbar k) (RatFunc (Kbar k))) +
        dirFactor k g v i * 1 := by
    simp only [dirFactor_eq, Polynomial.map_sub, mul_one]
    ring
  rw [hj]
  refine IsCoprime.add_mul_left_right ?_ 1
  rw [dirFactor_eq]
  exact isCoprime_add_X_mul ((isCoprime_map _).mpr hcop) (Polynomial.map_ne_zero (sub_ne_zero.mpr hij.symm))

omit [Fintype k] in
/-- `∏ᵢ (gᵢ + t·v)` is separable. -/
theorem dirPoly_separable {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (hv : v.natDegree + 1 = n) (hcop : ∀ i, IsCoprime (g i) v) (hinj : Function.Injective g) :
    (dirPoly k g v).Separable := by
  unfold dirPoly
  exact separable_prod (fun i j hij => dirFactor_coprime g v (hinj.ne hij) (hcop i))
    (fun i => dirFactor_separable g v i (hg i) hv (hcop i))

omit [Fintype k] in
/-- `∏ᵢ (gᵢ + t·v)` moved along a ring hom, factor by factor. -/
theorem dirPoly_map {m : ℕ} (g : Fin m → k[X]) (v : k[X]) {S : Type*} [CommSemiring S]
    (f : RatFunc (Kbar k) →+* S) : (dirPoly k g v).map f = ∏ i, (dirFactor k g v i).map f := by
  show (∏ i, dirFactor k g v i).map f = _
  rw [Polynomial.map_prod]

omit [Fintype k] in
/-- `gᵢ + t·v` moved along a ring hom `φ`: `gᵢ^φ + φ(t)·v^φ`. -/
theorem dirFactor_map {m : ℕ} (g : Fin m → k[X]) (v : k[X]) (i : Fin m) {S : Type*} [CommSemiring S]
    (f : RatFunc (Kbar k) →+* S) :
    (dirFactor k g v i).map f = (g i).map (f.comp (constMap k)) + C (f RatFunc.X) * v.map (f.comp (constMap k)) := by
  rw [dirFactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, Polynomial.map_C]

omit [Fintype k] in
/-- `gᵢ + t·v` is monic of degree `n` when `deg v < n`. -/
theorem dirFactor_monic {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (i : Fin m)
    (hg : (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree < n) :
    (dirFactor k g v i).Monic ∧ (dirFactor k g v i).natDegree = n := by
  have hm : ((g i).map (constMap k)).Monic := hg.1.map _
  have hdeg : ((g i).map (constMap k)).natDegree = n := by rw [natDegree_map, hg.2]
  have hlt : (C RatFunc.X * v.map (constMap k)).degree < ((g i).map (constMap k)).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hdeg]
    refine degree_le_natDegree.trans_lt ?_
    have h1 : (C RatFunc.X * v.map (constMap k)).natDegree < n :=
      (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_map]; exact hv)
    exact_mod_cast h1
  exact ⟨hm.add_of_left hlt, by rw [dirFactor, natDegree_add_eq_left_of_degree_lt hlt, hdeg]⟩

omit [Fintype k] in
/-- Every element of `L` lies in `K⟮t⟯`, inside `M`. -/
theorem dir_algebraMap_mem_adjoin_X {m : ℕ} (g : Fin m → k[X]) (v : k[X]) (x : RatFunc (Kbar k)) :
    algebraMap (RatFunc (Kbar k)) (dirCover k g v) x ∈
      IntermediateField.adjoin (Kbar k)
        ({algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X} : Set (dirCover k g v)) := by
  have hp : ∀ p : (Kbar k)[X], algebraMap (RatFunc (Kbar k)) (dirCover k g v) (algebraMap _ _ p) ∈
      IntermediateField.adjoin (Kbar k)
        ({algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X} : Set (dirCover k g v)) := by
    intro p
    have h := (Polynomial.aeval_algHom_apply
      (IsScalarTower.toAlgHom (Kbar k) (RatFunc (Kbar k)) (dirCover k g v)) RatFunc.X p).symm
    rw [RatFunc.aeval_X_left_eq_algebraMap] at h
    simp only [IsScalarTower.toAlgHom_apply] at h
    rw [h]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
  rw [← RatFunc.num_div_denom x, map_div₀]
  exact div_mem (hp _) (hp _)

omit [Fintype k] in
/-- `M` is finite over `K⟮t⟯`. -/
theorem dir_finite_adjoin_X {m : ℕ} (g : Fin m → k[X]) (v : k[X]) :
    Module.Finite (IntermediateField.adjoin (Kbar k)
        ({algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X} : Set (dirCover k g v)))
      (dirCover k g v) := by
  classical
  obtain ⟨N, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc (Kbar k)) (M := dirCover k g v)
  refine Module.finite_def.mpr ⟨Finset.univ.image b, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  rintro y -
  have hy : y ∈ Submodule.span (RatFunc (Kbar k)) (Set.range b) := by rw [hb]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add z w _ _ hz hw => exact add_mem hz hw
  | smul a z _ hz =>
    have : a • z = (⟨_, dir_algebraMap_mem_adjoin_X g v a⟩ : IntermediateField.adjoin (Kbar k)
        ({algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X} : Set (dirCover k g v))) • z := by
      rw [Algebra.smul_def, IntermediateField.smul_def, smul_eq_mul]
    rw [this]
    exact Submodule.smul_mem _ _ hz

omit [Fintype k] in
/-- Every element of `M` satisfies a property that holds on `L` and on the roots and is closed under sums and products:
the roots generate `M` over `L`. -/
theorem dirCover_induction {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (ρ : Fin m → Fin n → dirCover k g v)
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) =
      ∏ a, (X - C (ρ i a)))
    (P : dirCover k g v → Prop)
    (halg : ∀ x, P (algebraMap (RatFunc (Kbar k)) (dirCover k g v) x)) (hroot : ∀ i a, P (ρ i a))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y))
    (y : dirCover k g v) : P y := by
  have hy : y ∈ Algebra.adjoin (RatFunc (Kbar k)) ((dirPoly k g v).rootSet (dirCover k g v)) := by
    rw [SplittingField.adjoin_rootSet]; exact Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [mem_rootSet'] at hx
    obtain ⟨-, hx⟩ := hx
    rw [← eval_map_algebraMap, dirPoly_map, eval_prod] at hx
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
def DirTwist {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : Type := dirCover k g v

instance {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : Field (DirTwist g v) := inferInstanceAs (Field (dirCover k g v))

instance {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : Algebra (RatFunc (Kbar k)) (DirTwist g v) :=
  RingHom.toAlgebra (S := DirTwist g v)
    ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (frobRat k).toRingHom)

end DirLift

open FrobeniusLift DirLift

/-- **The cover along `v` is Galois over `K(t)`**, in every characteristic: every `gᵢ` monic of degree `n`, `deg v = n − 1`,
`gᵢ, v` coprime, the `gᵢ` distinct. -/
theorem dirCover_isGalois {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (hv : v.natDegree + 1 = n) (hcop : ∀ i, IsCoprime (g i) v) (hinj : Function.Injective g) :
    IsGalois (RatFunc (Kbar k)) (dirCover k g v) :=
  IsGalois.of_separable_splitting_field (dirPoly_separable g v hg hv hcop hinj)

/-- The cover along `v` is a curve over `K`: `t` is transcendental and `M / K(t)` is finite. -/
theorem dirCover_isCurveOver {m : ℕ} (g : Fin m → k[X]) (v : k[X]) :
    AlgebraicCurve.IsCurveOver (Kbar k) (dirCover k g v) := by
  have := dir_finite_adjoin_X g v
  exact AlgebraicCurve.isCurveOver_of_isAlgClosed_of_transcendental _
    ((transcendental_algebraMap_iff (algebraMap (RatFunc (Kbar k)) (dirCover k g v)).injective).mpr
      RatFunc.transcendental_X)

/-- The cover along `v` is finitely generated over `K`. -/
theorem dirCover_fg {m : ℕ} (g : Fin m → k[X]) (v : k[X]) :
    ∃ s : Finset (dirCover k g v), IntermediateField.adjoin (Kbar k) (s : Set (dirCover k g v)) = ⊤ := by
  have := dir_finite_adjoin_X g v
  exact exists_finset_adjoin_eq_top (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)

/-- The roots of the factors, enumerated: `gᵢ + t·v = ∏ₐ (X − ρᵢₐ)` in `M`, and the `m n` roots are distinct. -/
theorem dir_exists_roots {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (hv : v.natDegree + 1 = n) (hcop : ∀ i, IsCoprime (g i) v) (hinj : Function.Injective g) :
    ∃ ρ : Fin m → Fin n → dirCover k g v,
      (∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a))) ∧
      Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2) := by
  classical
  have hsep := dirPoly_separable g v hg hv hcop hinj
  have hsplit : ((dirPoly k g v).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v))).Splits :=
    SplittingField.splits (dirPoly k g v)
  have hne : (dirPoly k g v).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) ≠ 0 :=
    Polynomial.map_ne_zero hsep.ne_zero
  have hfac : ∀ i, ∃ r : Fin n → dirCover k g v,
      (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (r a)) ∧
        Function.Injective r := by
    intro i
    obtain ⟨hmon, hdeg⟩ := dirFactor_monic g v i (hg i) (by omega)
    have hsi : ((dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v))).Splits := by
      refine hsplit.of_dvd hne (Polynomial.map_dvd _ ?_)
      unfold dirPoly
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact exists_fin_roots hsi (hmon.map _) (dirFactor_separable g v i (hg i) hv (hcop i)).map
      (by rw [natDegree_map, hdeg])
  choose ρ hρ hρinj using hfac
  refine ⟨ρ, hρ, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  simp only at hab
  by_cases hij : i = j
  · subst hij
    rw [hρinj i hab]
  · exfalso
    have hc : IsCoprime ((dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)))
        ((dirFactor k g v j).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v))) :=
      (dirFactor_coprime g v (hinj.ne hij) (hcop i)).map
        (mapRingHom (algebraMap (RatFunc (Kbar k)) (dirCover k g v)))
    rw [hρ i, hρ j] at hc
    refine not_isCoprime_of_common_root (eval_prod_X_sub_C_self (ρ i) a) ?_ hc
    rw [hab]
    exact eval_prod_X_sub_C_self (ρ j) b

/-- **The geometric Frobenius lifts to the cover along `v`.** If the Galois group of `M / K(t)` contains every product of
permutations of the roots of the factors, then `t ↦ t^Q` lifts to a `K`-algebra endomorphism `ψ` of `M` with `ψ(ρ) = ρ^Q`
on every root, and `ψ` is a Frobenius endomorphism of `M`. -/
theorem dir_frobenius_lift {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (hv : v.natDegree < n) (ρ : Fin m → Fin n → dirCover k g v)
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (hfull : ∀ π : Fin m → Equiv.Perm (Fin n), ∃ τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v,
      ∀ i a, τ (ρ i a) = ρ i (π i a)) :
    ∃ ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v,
      AlgebraicCurve.IsFrobeniusEndo (Fintype.card k) ψ ∧
      (∀ x : RatFunc (Kbar k), ψ (algebraMap (RatFunc (Kbar k)) (dirCover k g v) x) =
        algebraMap (RatFunc (Kbar k)) (dirCover k g v) (frobRat k x)) ∧
      ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k := by
  classical
  -- the `Q`-th power on `M`
  have hpow : ∀ x y : dirCover k g v,
      (x + y) ^ Fintype.card k = x ^ Fintype.card k + y ^ Fintype.card k :=
    fun x y => map_add (FiniteField.frobeniusAlgHom k (dirCover k g v)) x y
  -- the constants `k` are fixed by `φ` and by the `Q`-th power
  have hconst : ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (frobRat k).toRingHom).comp (constMap k) =
      (algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (constMap k) := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  have hconst' : ((FiniteField.frobeniusAlgHom k (dirCover k g v)).toRingHom.comp
      (algebraMap (RatFunc (Kbar k)) (dirCover k g v))).comp (constMap k) =
      (algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (constMap k) := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      FiniteField.frobeniusAlgHom_apply, ← map_pow, FiniteField.pow_card]
  -- `gᵢ + t^Q·v = ∏ₐ (X − ρᵢₐ^Q)`
  have hG : ∀ i, (dirFactor k g v i).map
      ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (frobRat k).toRingHom) =
        ∏ a, (X - C (ρ i a ^ Fintype.card k)) := by
    intro i
    have e1 : (dirFactor k g v i).map
        ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (frobRat k).toRingHom) =
        (g i).map ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (constMap k)) +
          C (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X ^ Fintype.card k) *
            v.map ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (constMap k)) := by
      rw [dirFactor_map, hconst, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, frobRat_X,
        map_pow]
    have e2 : ((dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v))).map
        (FiniteField.frobeniusAlgHom k (dirCover k g v)).toRingHom =
        (g i).map ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (constMap k)) +
          C (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X ^ Fintype.card k) *
            v.map ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (constMap k)) := by
      rw [Polynomial.map_map, dirFactor_map, hconst', RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, FiniteField.frobeniusAlgHom_apply]
    rw [e1, ← e2, hρ i, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, FiniteField.frobeniusAlgHom_apply]
  -- so the family, moved by `φ`, splits in `M`, and the splitting field lifts `φ`
  have hsplit : ((dirPoly k g v).map (algebraMap (RatFunc (Kbar k)) (DirTwist g v))).Splits := by
    show ((dirPoly k g v).map
      ((algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (frobRat k).toRingHom)).Splits
    rw [dirPoly_map]
    exact Splits.prod fun i _ => by rw [hG i]; exact Splits.prod fun a _ => Splits.X_sub_C _
  obtain ⟨ψ1, hψ1⟩ : ∃ ψ1 : dirCover k g v →+* dirCover k g v, ∀ x,
      ψ1 (algebraMap (RatFunc (Kbar k)) (dirCover k g v) x) =
        algebraMap (RatFunc (Kbar k)) (dirCover k g v) (frobRat k x) :=
    ⟨(SplittingField.lift (dirPoly k g v) hsplit).toRingHom,
      fun x => (SplittingField.lift (dirPoly k g v) hsplit).commutes x⟩
  -- `ψ1` permutes the `Q`-th powers of the roots of each factor
  have hperm : ∀ i a, ∃ b, ψ1 (ρ i a) = ρ i b ^ Fintype.card k := by
    intro i a
    have h0 : ((dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v))).eval (ρ i a) = 0 := by
      rw [hρ i]; exact eval_prod_X_sub_C_self _ a
    have h1 : (((dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v))).map ψ1).eval
        (ψ1 (ρ i a)) = 0 := by
      rw [eval_map, eval₂_at_apply, h0, map_zero]
    have hcomp : ψ1.comp (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) =
        (algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (frobRat k).toRingHom :=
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
  obtain ⟨ψ2, hψ2root, hψ2alg⟩ : ∃ ψ2 : dirCover k g v →+* dirCover k g v,
      (∀ i a, ψ2 (ρ i a) = ρ i a ^ Fintype.card k) ∧
      ∀ x, ψ2 (algebraMap (RatFunc (Kbar k)) (dirCover k g v) x) =
        algebraMap (RatFunc (Kbar k)) (dirCover k g v) (frobRat k x) := by
    refine ⟨ψ1.comp τ.toRingEquiv.toRingHom, fun i a => ?_, fun x => ?_⟩
    · show ψ1 (τ (ρ i a)) = _
      have hs : σ i ((σe i).symm a) = a := (σe i).apply_symm_apply a
      rw [hτ i a, hσ, hs]
    · show ψ1 (τ (algebraMap (RatFunc (Kbar k)) (dirCover k g v) x)) = _
      rw [τ.commutes x, hψ1]
  have hψ2K : ∀ c : Kbar k, ψ2 (algebraMap (Kbar k) (dirCover k g v) c) =
      algebraMap (Kbar k) (dirCover k g v) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply (Kbar k) (RatFunc (Kbar k)) (dirCover k g v) c, hψ2alg,
      (frobRat k).commutes]
  refine ⟨{ toRingHom := ψ2, commutes' := hψ2K }, ⟨fun x => ?_, fun y => ?_⟩, fun x => hψ2alg x,
    fun i a => hψ2root i a⟩
  · show ∃ y, ψ2 y = x ^ Fintype.card k
    refine dirCover_induction g v ρ hρ (fun x => ∃ y, ψ2 y = x ^ Fintype.card k) ?_ ?_ ?_ ?_ x
    · intro w
      obtain ⟨u, hu⟩ := (frobRat_isFrobeniusEndo (k := k)).pow_mem_range w
      exact ⟨algebraMap _ _ u, by rw [hψ2alg, hu, map_pow]⟩
    · intro i a
      exact ⟨ρ i a, hψ2root i a⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' + y', by rw [map_add, hx, hy, hpow]⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' * y', by rw [map_mul, hx, hy, mul_pow]⟩
  · show ∃ x, ψ2 y = x ^ Fintype.card k
    refine dirCover_induction g v ρ hρ (fun y => ∃ x, ψ2 y = x ^ Fintype.card k) ?_ ?_ ?_ ?_ y
    · intro w
      obtain ⟨u, hu⟩ := (frobRat_isFrobeniusEndo (k := k)).mem_range_pow w
      exact ⟨algebraMap _ _ u, by rw [hψ2alg, hu, map_pow]⟩
    · intro i a
      exact ⟨ρ i a, hψ2root i a⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' + y', by rw [map_add, hx, hy, hpow]⟩
    · rintro x y ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨x' * y', by rw [map_mul, hx, hy, mul_pow]⟩

end RH.PrimeTuples

#print axioms RH.PrimeTuples.dirCover_isGalois
#print axioms RH.PrimeTuples.dirCover_isCurveOver
#print axioms RH.PrimeTuples.dirCover_fg
#print axioms RH.PrimeTuples.dir_exists_roots
#print axioms RH.PrimeTuples.dir_frobenius_lift
