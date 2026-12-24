import Vendor.Whole.Dec24.HeckeEulerStitch.HeckeAtOne

/-!
# The infinity type of an OpenAI Hecke character, and Hecke at `s = 1` for every character of order at least 3

An OpenAI `HeckeCharacter K` has finite order `n`. On the units of an archimedean completion `K_w` it is therefore trivial
on every `n`-th power: at a complex place every unit is one (`K_w ≅ ℂ`), at a real place every positive unit is one
(`K_w ≅ ℝ`). So on the infinite idèles `χ` is a product of signs, `χ(y) = ∏_{w real, y_w < 0} χ(−1_w)`.

* `infPart χ`, `localInf χ w`: `χ` on the infinite idèles and on the units of `K_w`; `infPart_eq_prod`.
* `localInf_eq_one_of_isComplex`, `localInf_eq_one_of_pos`, `localInf_eq_signAt_of_neg`: the three cases.
* `infinityType χ w`: `1` at the real places where `χ(−1_w) = −1`, else `0`; `isHeckeOfType_finPart_infinityType`:
  `finPart χ` is grh-compact's Hecke character of type `infinityType χ` (`IsHeckeOfType`), for every OpenAI `χ`.
* `infPart_sq`: `χ² = 1` on the infinite idèles; `finPart_sq_ne_one_of_sq`: `χ² ≠ 1` gives `(finPart χ)² ≠ 1`.
* `isLFunction_analyticAt_one_ne_zero_of_sq`: every OpenAI `L`-function of a Hecke character with `χ² ≠ 1` is analytic
  and nonzero at `s = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeEulerStitch

open NumberField IsDedekindDomain InfinitePlace InfinitePlace.Completion
open OAI.NumberTheory.ExtendedRiemannHypothesis (HeckeCharacter Ideles FinitePrime HasHeckeEulerFactors IsLFunction)
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-! ## The infinite idèles as a product over the infinite places -/

/-- The units of the infinite adèles are the families of units of the archimedean completions. -/
def infUnitsEquiv : (InfiniteAdeleRing K)ˣ ≃* ∀ v : InfinitePlace K, (v.Completion)ˣ :=
  MulEquiv.piUnits

/-- The unit of the infinite adèles equal to `t` at `w` and to `1` at the other infinite places. -/
def infSingle (w : InfinitePlace K) : (w.Completion)ˣ →* (InfiniteAdeleRing K)ˣ :=
  infUnitsEquiv.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun v : InfinitePlace K => (v.Completion)ˣ) w)

/-- The component at `w` of a unit of the infinite adèles. -/
def infAt (w : InfinitePlace K) : (InfiniteAdeleRing K)ˣ →* (w.Completion)ˣ :=
  (Pi.evalMonoidHom (fun v : InfinitePlace K => (v.Completion)ˣ) w).comp infUnitsEquiv.toMonoidHom

omit [NumberField K] in
@[simp] theorem coe_infAt (w : InfinitePlace K) (y : (InfiniteAdeleRing K)ˣ) :
    ((infAt w y : (w.Completion)ˣ) : w.Completion) = (y : InfiniteAdeleRing K) w :=
  rfl

/-- Every unit of the infinite adèles is the product of its components. -/
theorem prod_infSingle_infAt (y : (InfiniteAdeleRing K)ˣ) : ∏ w, infSingle w (infAt w y) = y := by
  apply (infUnitsEquiv (K := K)).injective
  rw [map_prod]
  simp only [infSingle, infAt, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, MonoidHom.mulSingle_apply, Pi.evalMonoidHom_apply]
  exact Finset.univ_prod_mulSingle _

/-! ## `χ` at the infinite places -/

/-- An OpenAI Hecke character on the infinite idèles. On the path: its values there are the infinity type that
grh-compact's `IsHeckeOfType` asks for. -/
def infPart (χ : HeckeCharacter K) : (InfiniteAdeleRing K)ˣ →* ℂ :=
  χ.character.toMonoidHom.comp infIncl

/-- An OpenAI Hecke character on the units of the completion at one infinite place. -/
def localInf (χ : HeckeCharacter K) (w : InfinitePlace K) : (w.Completion)ˣ →* ℂ :=
  (infPart χ).comp (infSingle w)

/-- `χ` on the infinite idèles is the product of its local components. -/
theorem infPart_eq_prod (χ : HeckeCharacter K) (y : (InfiniteAdeleRing K)ˣ) :
    infPart χ y = ∏ w, localInf χ w (infAt w y) := by
  conv_lhs => rw [← prod_infSingle_infAt y]
  rw [map_prod]
  rfl

theorem localInf_pow_eq_one (χ : HeckeCharacter K) (w : InfinitePlace K) :
    ∃ n : ℕ, 0 < n ∧ ∀ t : (w.Completion)ˣ, localInf χ w (t ^ n) = 1 := by
  obtain ⟨n, hn, h⟩ := χ.finite_order
  exact ⟨n, hn, fun t => by rw [map_pow]; exact h _⟩

/-- **At a complex place a finite-order Hecke character is trivial**: every unit of `K_w ≅ ℂ` is an `n`-th power. -/
theorem localInf_eq_one_of_isComplex (χ : HeckeCharacter K) {w : InfinitePlace K} (hw : IsComplex w)
    (t : (w.Completion)ˣ) : localInf χ w t = 1 := by
  obtain ⟨n, hn, h⟩ := localInf_pow_eq_one χ w
  let E := ringEquivComplexOfIsComplex hw
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (E t) hn
  have hz0 : E.symm z ≠ 0 := by
    rw [Ne, map_eq_zero]
    rintro rfl
    rw [zero_pow hn.ne', eq_comm, map_eq_zero] at hz
    exact t.ne_zero hz
  have e : t = (Units.mk0 _ hz0) ^ n := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hz, E.symm_apply_apply]
  rw [e, h]

/-- **At a real place a finite-order Hecke character is trivial on the positive units**: they are `n`-th powers in
`K_w ≅ ℝ`. -/
theorem localInf_eq_one_of_pos (χ : HeckeCharacter K) {w : InfinitePlace K} (hw : IsReal w)
    (t : (w.Completion)ˣ) (ht : 0 < extensionEmbeddingOfIsReal hw t) : localInf χ w t = 1 := by
  obtain ⟨n, hn, h⟩ := localInf_pow_eq_one χ w
  let E := ringEquivRealOfIsReal hw
  have hr : 0 < E t := ht
  have hz0 : E.symm ((E t) ^ (n⁻¹ : ℝ)) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact (Real.rpow_pos_of_pos hr _).ne'
  have e : t = (Units.mk0 _ hz0) ^ n := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, Real.rpow_inv_natCast_pow hr.le hn.ne',
      E.symm_apply_apply]
  rw [e, h]

/-- The value of `χ` at `−1` in the completion at `w`. -/
def signAt (χ : HeckeCharacter K) (w : InfinitePlace K) : ℂ :=
  localInf χ w (-1)

/-- At a real place, `χ` takes the value `χ(−1_w)` on the negative units. -/
theorem localInf_eq_signAt_of_neg (χ : HeckeCharacter K) {w : InfinitePlace K} (hw : IsReal w)
    (t : (w.Completion)ˣ) (ht : extensionEmbeddingOfIsReal hw t < 0) : localInf χ w t = signAt χ w := by
  have h' : 0 < extensionEmbeddingOfIsReal hw ((-t : (w.Completion)ˣ) : w.Completion) := by
    rw [Units.val_neg, map_neg]
    exact neg_pos.2 ht
  have e : t = -1 * -t := by simp
  rw [e, map_mul, localInf_eq_one_of_pos χ hw _ h', mul_one]
  rfl

theorem signAt_sq (χ : HeckeCharacter K) (w : InfinitePlace K) : signAt χ w ^ 2 = 1 := by
  rw [signAt, ← map_pow, neg_one_sq, map_one]

theorem signAt_eq_one_of_isComplex (χ : HeckeCharacter K) {w : InfinitePlace K} (hw : IsComplex w) :
    signAt χ w = 1 :=
  localInf_eq_one_of_isComplex χ hw _

theorem signAt_eq_neg_one_of_ne_one (χ : HeckeCharacter K) {w : InfinitePlace K} (h : signAt χ w ≠ 1) :
    signAt χ w = -1 := by
  have h2 : signAt χ w * signAt χ w = 1 := by rw [← sq]; exact signAt_sq χ w
  exact (mul_self_eq_one_iff.1 h2).resolve_left h

/-- **A finite-order Hecke character is trivial at infinity exactly when `χ(−1_w) = 1` at every real place.** -/
theorem trivialAtInfinity_iff (χ : HeckeCharacter K) :
    TrivialAtInfinity χ ↔ ∀ w : InfinitePlace K, IsReal w → signAt χ w = 1 := by
  refine ⟨fun h w _ => h _, fun h y => ?_⟩
  change infPart χ y = 1
  rw [infPart_eq_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  rcases isReal_or_isComplex w with hw | hw
  · have h0 : extensionEmbeddingOfIsReal hw (infAt w y : w.Completion) ≠ 0 :=
      (map_ne_zero _).2 (Units.ne_zero _)
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [localInf_eq_signAt_of_neg χ hw _ hneg, h w hw]
    · exact localInf_eq_one_of_pos χ hw _ hpos
  · exact localInf_eq_one_of_isComplex χ hw _

/-! ## The infinity type -/

/-- The infinity type of `χ`: `1` at the infinite places where `χ(−1_w) ≠ 1` (they are real, and there `χ(−1_w) = −1`),
`0` elsewhere. On the path: the `n` for which `finPart χ` satisfies grh-compact's `IsHeckeOfType`. -/
def infinityType (χ : HeckeCharacter K) (w : InfinitePlace K) : ℤ :=
  if signAt χ w = 1 then 0 else 1

omit [NumberField K] in
/-- grh-compact's chosen embedding at a real place is the place's embedding. -/
theorem placeEmbedding_eq_embedding_of_isReal [PlaceEmbedding K] {w : InfinitePlace K} (hw : IsReal w) :
    Φ w = w.embedding := by
  have h := mk_Φ w
  rcases embedding_mk_eq (Φ w) with e | e
  · rw [h] at e
    exact e.symm
  · rw [h] at e
    have e' := congrArg ComplexEmbedding.conjugate e
    rw [ComplexEmbedding.involutive_conjugate K (Φ w), conjugate_embedding_eq_of_isReal hw] at e'
    exact e'.symm

omit [NumberField K] in
/-- The component at a real place `w` of the infinite principal idèle of `x` is the real embedding of `x`. -/
theorem extensionEmbeddingOfIsReal_infAt_algebraMap {w : InfinitePlace K} (hw : IsReal w) (x : Kˣ) :
    extensionEmbeddingOfIsReal hw
        (infAt w (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom x) : w.Completion) =
      embedding_of_isReal hw (x : K) := by
  rw [coe_infAt]
  change extensionEmbeddingOfIsReal hw (algebraMap K (InfiniteAdeleRing K) (x : K) w) = _
  have := congrArg (fun z => z.1 ⟨w, hw⟩)
    (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K (x := (x : K)))
  simp only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, mixedEmbedding.mixedEmbedding_apply_isReal] at this
  exact this.symm

/-- At each infinite place, `χ` on the principal idèle of `x` is grh-compact's factor
`(Φ_w(x) / |Φ_w(x)|)^{n_w}` with `n = infinityType χ`. -/
theorem localInf_algebraMap [PlaceEmbedding K] (χ : HeckeCharacter K) (w : InfinitePlace K) (x : Kˣ) :
    localInf χ w (infAt w (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom x)) =
      (Φ w (x : K) / (‖Φ w (x : K)‖ : ℂ)) ^ infinityType χ w := by
  rcases isReal_or_isComplex w with hw | hw
  · have hval := extensionEmbeddingOfIsReal_infAt_algebraMap hw x
    have hr0 : embedding_of_isReal hw (x : K) ≠ 0 := (map_ne_zero _).2 x.ne_zero
    have hΦx : Φ w (x : K) = ((embedding_of_isReal hw (x : K) : ℝ) : ℂ) := by
      rw [placeEmbedding_eq_embedding_of_isReal hw, embedding_of_isReal_apply]
    rw [hΦx, Complex.norm_real, Real.norm_eq_abs, infinityType]
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · rw [localInf_eq_signAt_of_neg χ hw _ (hval ▸ hneg), abs_of_neg hneg]
      split_ifs with h1
      · rw [h1, zpow_zero]
      · rw [signAt_eq_neg_one_of_ne_one χ h1, zpow_one, Complex.ofReal_neg, div_neg,
          div_self (Complex.ofReal_ne_zero.2 hr0)]
    · rw [localInf_eq_one_of_pos χ hw _ (hval ▸ hpos), abs_of_pos hpos,
        div_self (Complex.ofReal_ne_zero.2 hr0), one_zpow]
  · rw [localInf_eq_one_of_isComplex χ hw, infinityType, if_pos (signAt_eq_one_of_isComplex χ hw), zpow_zero]

/-- `χ` on the infinite principal idèle of `x` is `∏_w (Φ_w(x) / |Φ_w(x)|)^{n_w}` with `n = infinityType χ`. -/
theorem infPart_algebraMap [PlaceEmbedding K] (χ : HeckeCharacter K) (x : Kˣ) :
    infPart χ (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom x) =
      ∏ w, (Φ w (x : K) / (‖Φ w (x : K)‖ : ℂ)) ^ infinityType χ w := by
  rw [infPart_eq_prod]
  exact Finset.prod_congr rfl fun w _ => localInf_algebraMap χ w x

/-- **Every OpenAI Hecke character is a grh-compact Hecke character of type `infinityType χ`**:
`IsHeckeOfType (finPart χ) (infinityType χ)`. On the path: grh-compact's Hecke theorem at `s = 1` applies to every
OpenAI character, not only to those trivial at infinity. -/
theorem isHeckeOfType_finPart_infinityType [PlaceEmbedding K] (χ : HeckeCharacter K) :
    IsHeckeOfType (finPart χ) (infinityType χ) := by
  refine ⟨isOpen_ker_finPart χ, fun x => ?_⟩
  rw [← infPart_algebraMap, coe_finPart, mul_comm]
  have h1 := χ.principal x
  rw [diag_eq_infIncl_mul_finIncl, map_mul] at h1
  exact h1

/-! ## Squares, and Hecke at `s = 1` -/

/-- **A finite-order Hecke character squares to `1` on the infinite idèles.** -/
theorem infPart_sq (χ : HeckeCharacter K) (y : (InfiniteAdeleRing K)ˣ) : infPart χ y ^ 2 = 1 := by
  rw [← map_pow, infPart_eq_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  rcases isReal_or_isComplex w with hw | hw
  · refine localInf_eq_one_of_pos χ hw _ ?_
    have h0 : extensionEmbeddingOfIsReal hw (infAt w y : w.Completion) ≠ 0 :=
      (map_ne_zero _).2 (Units.ne_zero _)
    rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h0).symm
  · exact localInf_eq_one_of_isComplex χ hw _

/-- `χ(x)² = (finPart χ)(x_fin)²` at every idèle. -/
theorem character_sq_eq (χ : HeckeCharacter K) (x : Ideles K) :
    χ.character x ^ 2 = ((finPart χ (finProj x) : ℂˣ) : ℂ) ^ 2 := by
  conv_lhs => rw [← infIncl_infProj_mul_finIncl_finProj x]
  rw [map_mul, mul_pow, coe_finPart]
  have h := infPart_sq χ (infProj x)
  change χ.character (infIncl (infProj x)) ^ 2 = 1 at h
  rw [h, one_mul]

/-- For every OpenAI Hecke character, `χ² ≠ 1` gives `(finPart χ)² ≠ 1`. -/
theorem finPart_sq_ne_one_of_sq (χ : HeckeCharacter K) (h2 : ∃ x : Ideles K, χ.character x ^ 2 ≠ 1) :
    finPart χ ^ 2 ≠ 1 := by
  intro hsq
  obtain ⟨x, hx⟩ := h2
  apply hx
  rw [character_sq_eq]
  have := congrArg (fun f : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ => ((f (finProj x) : ℂˣ) : ℂ)) hsq
  simpa using this

/-- **Hecke's theorem at `s = 1` for every OpenAI Hecke character with `χ² ≠ 1`**: every `L` with `IsLFunction D S L`
for `χ`'s Euler denominators is analytic at `1` with `L 1 ≠ 0`. On the path: grh-compact's `eulerProd_ne_zero` and
`exists_hasPrimeDensity` (through `isHeckeOfType_finPart_infinityType` and `isLFunction_ofReal_eq_eulerProd`) give
OpenAI's Hecke `L`-functions at the point `s = 1`, which OpenAI's statements leave out, for every character of order at
least 3, odd or even. -/
theorem isLFunction_analyticAt_one_ne_zero_of_sq (χ : HeckeCharacter K) (h2 : ∃ x : Ideles K, χ.character x ^ 2 ≠ 1)
    {D : FinitePrime K → ℂ → ℂ} (hD : HasHeckeEulerFactors χ D) {S : Finset (FinitePrime K)} {L : ℂ → ℂ}
    (hL : IsLFunction D S L) : AnalyticAt ℂ L 1 ∧ L 1 ≠ 0 :=
  isLFunction_analyticAt_one_ne_zero_of_isHeckeOfType χ (isHeckeOfType_finPart_infinityType χ)
    (finPart_sq_ne_one_of_sq χ h2) hD hL

end RH.HeckeEulerStitch
