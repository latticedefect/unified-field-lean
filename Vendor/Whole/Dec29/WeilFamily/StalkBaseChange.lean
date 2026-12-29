import Vendor.Whole.Dec29.WeilFamily.FibreFrobeniusTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TwistedFrobeniusCurveWeil
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantCurveCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DimensionZeroTraceFormula

/-!
# The level traces of `π̄^*` on `H¹` of the fibre `E_y`, and the one remaining link for `τ`'s monodromy

Tom, 2026-12-29: "build the universal curve for tau too".

`FibreFrobeniusTrace.lean` named `StalkFibreH1`: the `ℤ/ℓⁿ⁺¹`-traces of the stalk Frobenius `r1StalkFrob` on
`R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ` are the reductions of one `t ∈ ℤ_ℓ` equal to the trace of the port's `H¹` Frobenius of the
fibre. Since that trace is the integer `a_{E_y}` (`fibreFrobenius_trace_det`), `t = a_{E_y}` and no `ℓ`-adic limit is
needed: it is enough that each level trace is `a_{E_y} mod ℓⁿ⁺¹`. That is Weil's formula at finite level, which the
port proves (`Stacks.EtaleCohomology.weilTraceInput`). Here:

* **`natCard_fixedSections_geometricFrobeniusBaseChange`**: the `k̄`-points of `X_k̄` fixed by `π̄ = π_X × id` are the
  rational points of `X`; **`natCard_fixedSections_sq`**: those fixed by `π̄²` are the points over the quadratic
  extension `k₂` (any `k₂` with `q²` elements).
* **`picardTorsionTrace_geometricFrobeniusBaseChange`**, **`..._sq`**: for `X` smooth proper geometrically irreducible
  of dimension one over `𝔽_q`, `Tr(π̄^* | Pic(X_k̄)[ℓⁿ]) = 1 + q − #X(𝔽_q)` and
  `Tr((π̄²)^* | Pic(X_k̄)[ℓⁿ]) = 1 + q² − #X(𝔽_{q²})` in `ℤ/ℓⁿ` (`weilTraceInput` with `Ψ = id × Spec(frob)` and `Ψ²`).
* **`picardTorsionTrace_fibreBarFrob`**, **`..._sq`**: on the fibre `E_y` these are `a_{E_y}` and `a_{E_y}² − 2q`
  (`univFibreCount`; `#E_y(κ₂) = q² + 1 − (a² − 2q)` from `curveRoots_count`).
* **`zmodTrace_eq_of_ext`**, **`zmodTrace_sq_eq_of_ext`**: the same on `Ext¹(ℤ/ℓⁿ⁺¹, ℤ/ℓⁿ⁺¹) = H¹(E_{y,κ̄}, ℤ/ℓⁿ⁺¹)`
  with `π̄^*` (the port's `exists_ext_one_addEquiv_torsionBy`, `Pic[ℓⁿ⁺¹] ≅ (ℤ/ℓⁿ⁺¹)^{2g}`), read on any group carried
  to it.
* **`StalkLevelExt`** (named, the remaining link): proper base change at `ȳ` with its Frobenius, one level, degree one:
  `(R¹toU_*(ℤ/ℓⁿ⁺¹))_ȳ ≃+ H¹(E_{y,κ̄}, ℤ/ℓⁿ⁺¹)` carrying the stalk map of `frobeniusPointHom U y` to `π̄^*`. The port
  proves the Galois equivariance of the 03Q9 comparison in degree zero only (`GaloisActionFibreCohomology.lean`).
* **`stalkFibreH1_of_stalkLevelExt`**, **`stalkFibreH1Det_of_stalkLevelExt`**: the link gives both named statements
  of `FibreFrobeniusTrace.lean`, the determinant for every `ℓ ≠ p` (`ℓ = 2` included): `2 det σ(F_y) =
  (Tr σ(F_y))² − Tr σ(F_y)²` is solved in `ℚ_ℓ`, and the level determinants are its reductions.
* **`exists_monodromy_rep_frobenius_of_stalkLevelExt`**: the continuous `σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` of
  `exists_monodromy_rep_univ` has `Tr σ(F_y) = a_{E_y}` and `det σ(F_y) = #κ(y)`, given only the link.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

/-! ## A curve over a finite field: the `π̄`-fixed points and Weil's formula at level `ℓⁿ` -/

section Curve

variable {k : Type} [Field k] [Fintype k] (X : Over (Spec (.of k))) (p f : ℕ) [Fact p.Prime]
  [CharP k p] (hcard : Fintype.card k = p ^ f)

omit [Fintype k] [Fact p.Prime] in
/-- `k̄ = AlgebraicClosure k` has characteristic `p`. -/
theorem charP_algebraicClosure : CharP (AlgebraicClosure k) p :=
  charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p

/-- **The `k̄`-points of `X_k̄` fixed by `π̄ = π_X × id` are the rational points of `X`** (the port's
`fixedSectionsEquivRationalPoints`, without its étale and finite hypotheses). -/
theorem natCard_fixedSections_geometricFrobeniusBaseChange :
    Nat.card (fixedSections (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)))
        (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard)) =
      Nat.card (rationalPoints X.hom) := by
  have := charP_algebraicClosure (k := k) p
  have hex : ∀ y : fixedSections (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)))
      (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard),
      ∃ x : Spec (.of k) ⟶ X.left, x ≫ X.hom = 𝟙 _ ∧
        specAlgebraMap k (AlgebraicClosure k) ≫ x =
          y.1 ≫ pullback.fst X.hom (specAlgebraMap k (AlgebraicClosure k)) := by
    intro y
    refine exists_rationalPoint_of_specMap_comp_eq (AlgebraicClosure k) X.hom
      (arithmeticFrobenius k (AlgebraicClosure k) p f hcard)
      (fun z => arithmeticFrobenius_apply k (AlgebraicClosure k) p f hcard z) _ ?_ ?_
    · rw [Category.assoc, pullback.condition, ← Category.assoc, y.2.1, Category.id_comp]
    · rw [← comp_geometricFrobenius_left X (AlgebraicClosure k) p f hcard, Category.assoc,
        ← geometricFrobeniusBaseChange_comp_fst, ← Category.assoc, y.2.2]
  refine Nat.card_congr
    { toFun := fun y => ⟨(hex y).choose, (hex y).choose_spec.1⟩
      invFun := fun x => ⟨rationalPointBaseChangeLift X (AlgebraicClosure k) x.1 x.2,
        rationalPointBaseChangeLift_snd X (AlgebraicClosure k) x.1 x.2,
        rationalPointBaseChangeLift_comp_geometricFrobeniusBaseChange X (AlgebraicClosure k) x.1 x.2
          p f hcard⟩
      left_inv := fun y => Subtype.ext (pullback.hom_ext
        ((rationalPointBaseChangeLift_fst X (AlgebraicClosure k) _ (hex y).choose_spec.1).trans
          (hex y).choose_spec.2)
        ((rationalPointBaseChangeLift_snd X (AlgebraicClosure k) _ (hex y).choose_spec.1).trans
          y.2.1.symm))
      right_inv := fun x => by
        have : Epi (specAlgebraMap k (AlgebraicClosure k)) := Flat.epi_of_flat_of_surjective _
        exact Subtype.ext ((cancel_epi (specAlgebraMap k (AlgebraicClosure k))).1
          ((hex _).choose_spec.2.trans
            (rationalPointBaseChangeLift_fst X (AlgebraicClosure k) x.1 x.2))) }

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyIrreducible X.hom]

omit [Fintype k] in
/-- **`X_k̄` is a smooth proper curve over `k̄`** for `X` smooth proper geometrically irreducible of
relative dimension one over `k`. -/
theorem isCurve_fieldBaseChange :
    IsCurve (AlgebraicClosure k) (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) ∧
      Smooth (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) ∧
      IsProper (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) := by
  have : SmoothOfRelativeDimension 1 (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback X.hom (specAlgebraMap k (AlgebraicClosure k))) inferInstance
  have : Smooth (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) :=
    SmoothOfRelativeDimension.smooth 1 _
  have : IrreducibleSpace (fieldBaseChange X (AlgebraicClosure k)) :=
    (‹GeometricallyIrreducible X.hom›).geometrically_irreducibleSpace
      (specAlgebraMap k (AlgebraicClosure k)) (pullback.fst _ _) (pullback.snd _ _)
      (IsPullback.of_hasPullback _ _)
  have : IsReduced (fieldBaseChange X (AlgebraicClosure k)) :=
    isReduced_of_smooth (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)))
  have : IsIntegral (fieldBaseChange X (AlgebraicClosure k)) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1
    (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)))
  have : IsCurve (AlgebraicClosure k) (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) :=
    { topologicalKrullDim_eq_one := by exact_mod_cast hd }
  exact ⟨this, inferInstance, inferInstance⟩

/-- **Weil's formula for `π̄` at level `ℓⁿ`**: the trace of `π̄^*` on `Pic(X_k̄)[ℓⁿ]` is
`1 + q − #X(k)` in `ℤ/ℓⁿ` (the port's `weilTraceInput`, with `Ψ = id_X × Spec(frob_k)`,
`Ψ ≫ π̄ = F^f`, the `π̄`-fixed points the rational points, and `deg π̄ = q`). -/
theorem picardTorsionTrace_geometricFrobeniusBaseChange (ℓ n : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (hn : 1 ≤ n) :
    haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    picardTorsionTrace (fieldBaseChange X (AlgebraicClosure k))
        (Stacks.Picard.schemePullbackClassHom
          (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard)) ℓ n =
      1 + (Fintype.card k : ZMod (ℓ ^ n)) - (Nat.card (rationalPoints X.hom) : ZMod (ℓ ^ n)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have := charP_algebraicClosure (k := k) p
  obtain ⟨hC, hS, hP⟩ := isCurve_fieldBaseChange X
  have halg := isAlgebraic_zmod_of_finite k (AlgebraicClosure k) p
  have hℓ' : (ℓ : AlgebraicClosure k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
    exact (map_ne_zero _).mpr hℓ
  have hf : 0 < f := Nat.pos_of_ne_zero (ne_zero_of_card_eq_pow hcard)
  have hY := isInCharacteristic_fieldBaseChange X (AlgebraicClosure k) p
  have hiso := isIso_galoisBaseChange X (AlgebraicClosure k)
    (arithmeticFrobenius k (AlgebraicClosure k) p f hcard)
  let Ψ : fieldBaseChange X (AlgebraicClosure k) ≅ fieldBaseChange X (AlgebraicClosure k) :=
    asIso (galoisBaseChange X (AlgebraicClosure k) (arithmeticFrobenius k (AlgebraicClosure k) p f hcard))
  have hσ : ∀ x : AlgebraicClosure k,
      arithmeticFrobenius k (AlgebraicClosure k) p f hcard x = x ^ p ^ f := fun x => by
    rw [arithmeticFrobenius_apply, hcard]
  have hΨ : Ψ.hom ≫ geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard =
      absoluteFrobeniusPow _ p hY f :=
    galoisBaseChange_comp_geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard _ hσ
  have hΨ' : geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫ Ψ.hom =
      absoluteFrobeniusPow _ p hY f :=
    geometricFrobeniusBaseChange_comp_galoisBaseChange X (AlgebraicClosure k) p f hcard _ hσ
  have hnc : ¬ ∃ y : fieldBaseChange X (AlgebraicClosure k),
      ∀ x, (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard).base x = y := by
    rintro ⟨y, hy⟩
    obtain ⟨a, -, b, -, hab⟩ := (infinite_closedPoints_of_isCurve
      (f := pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)))).nontrivial
    exact hab (phi_base_injective _ p hY f Ψ hΨ' ((hy a).trans (hy b).symm))
  have hW := weilTraceInput (AlgebraicClosure k) p halg (fieldBaseChange X (AlgebraicClosure k))
    (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)))
    (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard)
    (geometricFrobeniusBaseChange_comp_snd X (AlgebraicClosure k) p f hcard) hnc f hf hY Ψ hΨ
    ℓ n hℓ' hn
  rw [natCard_fixedSections_geometricFrobeniusBaseChange,
    degreeOver_eq_pow_of_comp_eq_absoluteFrobeniusPow p
      (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) hY _
      (geometricFrobeniusBaseChange_comp_snd X (AlgebraicClosure k) p f hcard) hnc f hf Ψ hΨ] at hW
  rw [hcard]
  push_cast at hW ⊢
  linear_combination hW

end Curve

/-! ## The square `π̄²`: its fixed points are the points over the quadratic extension -/

section Square

variable {k : Type} [Field k] [Fintype k] (X : Over (Spec (.of k))) (p f : ℕ) [Fact p.Prime]
  [CharP k p] (hcard : Fintype.card k = p ^ f)
  (k₂ : Type) [Field k₂] [Fintype k₂] [Algebra k k₂] (hcard₂ : Fintype.card k₂ = p ^ (2 * f))

/-- `Spec(frob_k) ≫ Spec(frob_k)` is `Spec` of `z ↦ z ^ (q²)`, the arithmetic Frobenius of `k₂ ⊂ k̄`. -/
theorem specMap_arith_comp_arith (ι : k₂ →ₐ[k] AlgebraicClosure k) :
    letI : Algebra k₂ (AlgebraicClosure k) := ι.toRingHom.toAlgebra
    haveI := charP_algebraicClosure (k := k) p
    Spec.map (CommRingCat.ofHom (arithmeticFrobenius k (AlgebraicClosure k) p f hcard).toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (arithmeticFrobenius k (AlgebraicClosure k) p f hcard).toAlgHom.toRingHom) =
      Spec.map (CommRingCat.ofHom
        (arithmeticFrobenius k₂ (AlgebraicClosure k) p (2 * f) hcard₂).toAlgHom.toRingHom) := by
  letI : Algebra k₂ (AlgebraicClosure k) := ι.toRingHom.toAlgebra
  haveI := charP_algebraicClosure (k := k) p
  rw [← Spec.map_comp]
  congr 1
  ext z
  change arithmeticFrobenius k (AlgebraicClosure k) p f hcard
      (arithmeticFrobenius k (AlgebraicClosure k) p f hcard z) =
    arithmeticFrobenius k₂ (AlgebraicClosure k) p (2 * f) hcard₂ z
  rw [arithmeticFrobenius_apply, arithmeticFrobenius_apply, arithmeticFrobenius_apply, hcard, hcard₂,
    ← pow_mul, ← pow_add, two_mul]

include hcard₂ in
/-- **The `k̄`-points of `X_k̄` fixed by `π̄²` are the `k₂`-points of `X`**, `k₂` the extension of `k` with
`q²` elements. -/
theorem natCard_fixedSections_sq [Algebra.IsAlgebraic k k₂] :
    Nat.card (fixedSections (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)))
        (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
          geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard)) =
      Nat.card (fieldValuedPoints X.hom k₂) := by
  have := charP_algebraicClosure (k := k) p
  let ι : k₂ →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  letI : Algebra k₂ (AlgebraicClosure k) := ι.toRingHom.toAlgebra
  have hιk : specAlgebraMap k₂ (AlgebraicClosure k) ≫ specAlgebraMap k k₂ =
      specAlgebraMap k (AlgebraicClosure k) := by
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact ι.commutes z
  have hepi : Epi (specAlgebraMap k₂ (AlgebraicClosure k)) := Flat.epi_of_flat_of_surjective _
  have hσσ := specMap_arith_comp_arith p f hcard k₂ hcard₂ ι
  -- `c ≫ π ≫ π = Spec(σ₂) ≫ c`
  have hππ : ∀ c : Spec (.of (AlgebraicClosure k)) ⟶ X.left,
      c ≫ (geometricFrobenius X p f hcard).left ≫ (geometricFrobenius X p f hcard).left =
        Spec.map (CommRingCat.ofHom
          (arithmeticFrobenius k₂ (AlgebraicClosure k) p (2 * f) hcard₂).toAlgHom.toRingHom) ≫ c :=
    fun c => by
    have h1 := comp_geometricFrobenius_left X (AlgebraicClosure k) p f hcard c
    have h2 := comp_geometricFrobenius_left X (AlgebraicClosure k) p f hcard
      (Spec.map (CommRingCat.ofHom
        (arithmeticFrobenius k (AlgebraicClosure k) p f hcard).toAlgHom.toRingHom) ≫ c)
    calc c ≫ (geometricFrobenius X p f hcard).left ≫ (geometricFrobenius X p f hcard).left
        = (c ≫ (geometricFrobenius X p f hcard).left) ≫ (geometricFrobenius X p f hcard).left :=
          (Category.assoc _ _ _).symm
      _ = (Spec.map (CommRingCat.ofHom
            (arithmeticFrobenius k (AlgebraicClosure k) p f hcard).toAlgHom.toRingHom) ≫ c) ≫
              (geometricFrobenius X p f hcard).left := by rw [h1]
      _ = Spec.map (CommRingCat.ofHom
            (arithmeticFrobenius k (AlgebraicClosure k) p f hcard).toAlgHom.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom
            (arithmeticFrobenius k (AlgebraicClosure k) p f hcard).toAlgHom.toRingHom) ≫ c) := h2
      _ = _ := by rw [← Category.assoc, hσσ]
  -- `Spec(σ₂)` fixes `Spec k̄ ⟶ Spec k₂`
  have hσι : Spec.map (CommRingCat.ofHom
      (arithmeticFrobenius k₂ (AlgebraicClosure k) p (2 * f) hcard₂).toAlgHom.toRingHom) ≫
        specAlgebraMap k₂ (AlgebraicClosure k) = specAlgebraMap k₂ (AlgebraicClosure k) := by
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact (arithmeticFrobenius k₂ (AlgebraicClosure k) p (2 * f) hcard₂).commutes z
  have hFF : ∀ c : Spec (.of (AlgebraicClosure k)) ⟶ fieldBaseChange X (AlgebraicClosure k),
      (c ≫ geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
        geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard) ≫
          pullback.fst X.hom (specAlgebraMap k (AlgebraicClosure k)) =
        c ≫ pullback.fst X.hom (specAlgebraMap k (AlgebraicClosure k)) ≫
          (geometricFrobenius X p f hcard).left ≫ (geometricFrobenius X p f hcard).left := fun c => by
    simp only [Category.assoc, geometricFrobeniusBaseChange_comp_fst,
      geometricFrobeniusBaseChange_comp_fst_assoc]
  -- forward: a `π̄²`-fixed point comes from a `k₂`-point
  have hfwd : ∀ y : Spec (.of (AlgebraicClosure k)) ⟶ fieldBaseChange X (AlgebraicClosure k),
      y ≫ pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)) = 𝟙 _ →
      y ≫ geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
        geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard = y →
      ∃ b : Spec (.of k₂) ⟶ X.left, b ≫ X.hom = specAlgebraMap k k₂ ∧
        specAlgebraMap k₂ (AlgebraicClosure k) ≫ b =
          y ≫ pullback.fst X.hom (specAlgebraMap k (AlgebraicClosure k)) := by
    intro y hy1 hy2
    have hw : (y ≫ pullback.fst X.hom (specAlgebraMap k (AlgebraicClosure k))) ≫ X.hom =
        specAlgebraMap k₂ (AlgebraicClosure k) ≫ specAlgebraMap k k₂ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hy1, Category.id_comp, hιk]
    have hfix : Spec.map (CommRingCat.ofHom
        (arithmeticFrobenius k₂ (AlgebraicClosure k) p (2 * f) hcard₂).toAlgHom.toRingHom) ≫
          pullback.lift (y ≫ pullback.fst X.hom (specAlgebraMap k (AlgebraicClosure k)))
            (specAlgebraMap k₂ (AlgebraicClosure k)) hw =
        pullback.lift (y ≫ pullback.fst X.hom (specAlgebraMap k (AlgebraicClosure k)))
          (specAlgebraMap k₂ (AlgebraicClosure k)) hw := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← hππ, Category.assoc, ← hFF, hy2]
      · rw [Category.assoc, pullback.lift_snd, hσι]
    obtain ⟨x, hx1, hx2⟩ := exists_rationalPoint_of_specMap_comp_eq (AlgebraicClosure k)
      (pullback.snd X.hom (specAlgebraMap k k₂))
      (arithmeticFrobenius k₂ (AlgebraicClosure k) p (2 * f) hcard₂)
      (fun z => arithmeticFrobenius_apply k₂ (AlgebraicClosure k) p (2 * f) hcard₂ z) _
      (pullback.lift_snd _ _ _) hfix
    refine ⟨x ≫ pullback.fst _ _, ?_, ?_⟩
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hx1, Category.id_comp]
    · rw [← Category.assoc, hx2, pullback.lift_fst]
  -- backward: a `k₂`-point gives a `π̄²`-fixed point
  have hbwd : ∀ (b : Spec (.of k₂) ⟶ X.left) (hb : b ≫ X.hom = specAlgebraMap k k₂),
      pullback.lift (specAlgebraMap k₂ (AlgebraicClosure k) ≫ b) (𝟙 _)
          (by rw [Category.assoc, hb, Category.id_comp]; exact hιk) ≫
        geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
          geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard =
      pullback.lift (specAlgebraMap k₂ (AlgebraicClosure k) ≫ b) (𝟙 _)
          (by rw [Category.assoc, hb, Category.id_comp]; exact hιk) := by
    intro b hb
    apply pullback.hom_ext
    · rw [hFF, pullback.lift_fst_assoc, hππ, ← Category.assoc, hσι, pullback.lift_fst]
    · simp only [Category.assoc, geometricFrobeniusBaseChange_comp_snd]
  refine Nat.card_congr
    { toFun := fun y => ⟨(hfwd y.1 y.2.1 y.2.2).choose, (hfwd y.1 y.2.1 y.2.2).choose_spec.1⟩
      invFun := fun b => ⟨pullback.lift (specAlgebraMap k₂ (AlgebraicClosure k) ≫ b.1) (𝟙 _)
          (by rw [Category.assoc, b.2, Category.id_comp]; exact hιk),
        pullback.lift_snd _ _ _, hbwd b.1 b.2⟩
      left_inv := fun y => Subtype.ext (pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans (hfwd y.1 y.2.1 y.2.2).choose_spec.2)
        ((pullback.lift_snd _ _ _).trans y.2.1.symm))
      right_inv := fun b => Subtype.ext ((cancel_epi (specAlgebraMap k₂ (AlgebraicClosure k))).1
        ((hfwd _ (pullback.lift_snd _ _ _) (hbwd b.1 b.2)).choose_spec.2.trans
          (pullback.lift_fst _ _ _))) }

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyIrreducible X.hom]

include hcard₂ in
/-- **Weil's formula for `π̄²` at level `ℓⁿ`**: the trace of `(π̄²)^*` on `Pic(X_k̄)[ℓⁿ]` is `1 + q² − #X(k₂)`
(`weilTraceInput` with `Ψ²`, `Ψ² ≫ π̄² = F^{2f}`). -/
theorem picardTorsionTrace_geometricFrobeniusBaseChange_sq [Algebra.IsAlgebraic k k₂] (ℓ n : ℕ)
    [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (hn : 1 ≤ n) :
    haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    picardTorsionTrace (fieldBaseChange X (AlgebraicClosure k))
        (Stacks.Picard.schemePullbackClassHom
          (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
            geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard)) ℓ n =
      1 + (Fintype.card k : ZMod (ℓ ^ n)) ^ 2 -
        (Nat.card (fieldValuedPoints X.hom k₂) : ZMod (ℓ ^ n)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have := charP_algebraicClosure (k := k) p
  obtain ⟨hC, hS, hP⟩ := isCurve_fieldBaseChange X
  have halg := isAlgebraic_zmod_of_finite k (AlgebraicClosure k) p
  have hℓ' : (ℓ : AlgebraicClosure k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
    exact (map_ne_zero _).mpr hℓ
  have hf : 0 < f := Nat.pos_of_ne_zero (ne_zero_of_card_eq_pow hcard)
  have hY := isInCharacteristic_fieldBaseChange X (AlgebraicClosure k) p
  have hiso := isIso_galoisBaseChange X (AlgebraicClosure k)
    (arithmeticFrobenius k (AlgebraicClosure k) p f hcard)
  let Ψ : fieldBaseChange X (AlgebraicClosure k) ≅ fieldBaseChange X (AlgebraicClosure k) :=
    asIso (galoisBaseChange X (AlgebraicClosure k) (arithmeticFrobenius k (AlgebraicClosure k) p f hcard))
  have hσ : ∀ x : AlgebraicClosure k,
      arithmeticFrobenius k (AlgebraicClosure k) p f hcard x = x ^ p ^ f := fun x => by
    rw [arithmeticFrobenius_apply, hcard]
  have hΨ : Ψ.hom ≫ geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard =
      absoluteFrobeniusPow _ p hY f :=
    galoisBaseChange_comp_geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard _ hσ
  have hΨ' : geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫ Ψ.hom =
      absoluteFrobeniusPow _ p hY f :=
    geometricFrobeniusBaseChange_comp_galoisBaseChange X (AlgebraicClosure k) p f hcard _ hσ
  have h2f : absoluteFrobeniusPow (fieldBaseChange X (AlgebraicClosure k)) p hY f ≫
      absoluteFrobeniusPow (fieldBaseChange X (AlgebraicClosure k)) p hY f =
        absoluteFrobeniusPow (fieldBaseChange X (AlgebraicClosure k)) p hY (2 * f) := by
    rw [absoluteFrobeniusPow_comp_eq_add p _ hY, two_mul]
  have hΨ₂ : (Ψ ≪≫ Ψ).hom ≫ (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
      geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard) =
        absoluteFrobeniusPow _ p hY (2 * f) := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hΨ, ← reassoc_of% (AlgebraicGeometry.absoluteFrobeniusPow_naturality Ψ.hom p hY hY f),
      hΨ, h2f]
  have hΨ₂' : (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
      geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard) ≫ (Ψ ≪≫ Ψ).hom =
        absoluteFrobeniusPow _ p hY (2 * f) := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hΨ', ← reassoc_of% (AlgebraicGeometry.absoluteFrobeniusPow_naturality
      (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard) p hY hY f), hΨ', h2f]
  have hnc : ¬ ∃ y : fieldBaseChange X (AlgebraicClosure k),
      ∀ x, (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
        geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard).base x = y := by
    rintro ⟨y, hy⟩
    obtain ⟨a, -, b, -, hab⟩ := (infinite_closedPoints_of_isCurve
      (f := pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)))).nontrivial
    exact hab (phi_base_injective _ p hY (2 * f) (Ψ ≪≫ Ψ) hΨ₂' ((hy a).trans (hy b).symm))
  have hw : (geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard ≫
      geometricFrobeniusBaseChange X (AlgebraicClosure k) p f hcard) ≫
        pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)) =
      pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k)) := by
    simp only [Category.assoc, geometricFrobeniusBaseChange_comp_snd]
  have h2f0 : 0 < 2 * f := by omega
  have hW := weilTraceInput (AlgebraicClosure k) p halg (fieldBaseChange X (AlgebraicClosure k))
    (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) _ hw hnc (2 * f) h2f0 hY (Ψ ≪≫ Ψ) hΨ₂
    ℓ n hℓ' hn
  rw [natCard_fixedSections_sq X p f hcard k₂ hcard₂,
    degreeOver_eq_pow_of_comp_eq_absoluteFrobeniusPow p
      (pullback.snd X.hom (specAlgebraMap k (AlgebraicClosure k))) hY _ hw hnc (2 * f) h2f0 (Ψ ≪≫ Ψ)
      hΨ₂] at hW
  rw [hcard]
  push_cast at hW ⊢
  rw [← pow_mul, mul_comm f 2]
  linear_combination hW

end Square

/-! ## The fibre `E_y` over a closed point of `U_{𝔽_p}` -/

section Fibre

variable (p : ℕ) [Fact p.Prime]

attribute [local instance] residueAlgebra

/-- The exponent `f` with `#κ(y) = p ^ f`. -/
def residueExp (y : closedPoints (UBase (ZMod p))) : ℕ :=
  letI := fintypeResidue p y
  haveI := charP_residue p y
  ((FiniteField.card ((UBase (ZMod p)).residueField y.1) p).choose : ℕ)

/-- `#κ(y) = p ^ f`. -/
theorem card_residue_eq (y : closedPoints (UBase (ZMod p))) :
    @Fintype.card _ (fintypeResidue p y) = p ^ residueExp p y := by
  letI := fintypeResidue p y
  haveI := charP_residue p y
  exact (FiniteField.card ((UBase (ZMod p)).residueField y.1) p).choose_spec.2

/-- `κ(y)^alg`, the residue field of the geometric point `ȳ = geometricPointAt U y`. -/
abbrev resBar (y : closedPoints (UBase (ZMod p))) : Type :=
  AlgebraicClosure ((UBase (ZMod p)).residueField y.1)

/-- **`π̄ = π_{E_y} × id` on `E_{y, κ̄} = E_y ×_{κ(y)} Spec κ(y)^alg`**: the base change of the geometric
Frobenius of the fibre (the port's `geometricFrobeniusBaseChange`). -/
def fibreBarFrob (y : closedPoints (UBase (ZMod p))) :
    fieldBaseChange (fibreE p y) (resBar p y) ⟶ fieldBaseChange (fibreE p y) (resBar p y) :=
  letI := fintypeResidue p y
  haveI := charP_residue p y
  geometricFrobeniusBaseChange (fibreE p y) (resBar p y) p (residueExp p y) (card_residue_eq p y)

/-- `π̄` lies over `Spec κ̄`. -/
theorem fibreBarFrob_comp_snd (y : closedPoints (UBase (ZMod p))) :
    fibreBarFrob p y ≫ pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y)) =
      pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y)) :=
  letI := fintypeResidue p y
  haveI := charP_residue p y
  geometricFrobeniusBaseChange_comp_snd _ _ _ _ _

/-- **The rational points of `E_y` are the points of `y² = x³ + A(y) x + B(y)` over `κ(y)`**, the point at
infinity included (`fibrePointsEquiv`, `univFibreCount`). -/
theorem natCard_rationalPoints_fibreE (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p))) :
    Nat.card (rationalPoints (fibreE p y).hom) = (curveAtPoint (ZMod p) y.1).card := by
  have := finite_residueField_U p y
  have hs : Spec.map (CommRingCat.ofHom (algebraMap ((UBase (ZMod p)).residueField y.1)
      ((UBase (ZMod p)).residueField y.1))) = 𝟙 (Spec (.of ((UBase (ZMod p)).residueField y.1))) := by
    rw [Algebra.algebraMap_self]
    exact Spec.map_id _
  let e1 : rationalPoints (fibreE p y).hom ≃ (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap ((UBase (ZMod p)).residueField y.1) ((UBase (ZMod p)).residueField y.1)))) ⟶
        fibreE p y) :=
    { toFun := fun x => Over.homMk x.1 (x.2.trans hs.symm)
      invFun := fun h => ⟨h.left, (Over.w h).trans hs⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e1.trans (fibrePointsEquiv (ZMod p) _ _ (evalAlgHom p y))),
    univFibreCount (ZMod p) h2, ← fibre_baseChange, fibre_evalAlgHom]
  simp only [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]
  rfl

/-- `ℓ ≠ 0` in `κ(y)` for primes `ℓ ≠ p`. -/
theorem ell_ne_zero_residue (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (y : closedPoints (UBase (ZMod p))) :
    (ℓ : (UBase (ZMod p)).residueField y.1) ≠ 0 := by
  rw [← map_natCast (algebraMap (ZMod p) ((UBase (ZMod p)).residueField y.1))]
  exact (map_ne_zero_iff _ (algebraMap (ZMod p) _).injective).2 (ell_ne_zero_zmod hℓp)

/-- **Weil's formula on the fibre at level `ℓⁿ`**: the trace of `π̄^*` on `Pic(E_{y,κ̄})[ℓⁿ]` is `a_{E_y}` in
`ℤ/ℓⁿ`, `n ≥ 1`. -/
theorem picardTorsionTrace_fibreBarFrob (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p)))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (n : ℕ) (hn : 1 ≤ n) :
    haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    picardTorsionTrace (fieldBaseChange (fibreE p y) (resBar p y))
        (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y)) ℓ n =
      ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ZMod (ℓ ^ n)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  letI := fintypeResidue p y
  haveI := charP_residue p y
  haveI : GeometricallyIrreducible (fibreE p y).hom := univFibreGeomIrred (ZMod p) _ (evalAlgHom p y)
  haveI := smooth_fibre (ZMod p) (univSmooth_of_two_ne_zero (ZMod p) h2) _ (evalAlgHom p y)
  have h := picardTorsionTrace_geometricFrobeniusBaseChange (fibreE p y) p (residueExp p y)
    (card_residue_eq p y) ℓ n (ell_ne_zero_residue p ℓ hℓp y) hn
  refine h.trans ?_
  rw [natCard_rationalPoints_fibreE p h2 y, WeierstrassCurve.traceOfFrobenius,
    Nat.card_eq_fintype_card]
  push_cast
  ring

/-- **The `κ₂`-points of `E_y`** over the quadratic extension `κ₂ = FiniteField.Extension κ(y) p 2`: as many as
the points of `y² = x³ + A(y) x + B(y)` over `κ₂` (`fibrePointsEquiv`, `univFibreCount`, `fibre_baseChange`). -/
theorem natCard_fieldValuedPoints_fibreE_sq (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p))) :
    haveI := finite_residueField_U p y
    haveI := charP_residue p y
    Nat.card (fieldValuedPoints (fibreE p y).hom
        (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2)) =
      Nat.card ((curveAtPoint (ZMod p) y.1).baseChange
        (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2)).toAffine.Point := by
  haveI := finite_residueField_U p y
  haveI := charP_residue p y
  let e1 : fieldValuedPoints (fibreE p y).hom
      (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2) ≃
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ((UBase (ZMod p)).residueField y.1)
        (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2)))) ⟶ fibreE p y) :=
    { toFun := fun x => Over.homMk x.1 x.2
      invFun := fun h => ⟨h.left, Over.w h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e1.trans (fibrePointsEquiv (ZMod p) _ _ (evalAlgHom p y))),
    univFibreCount (ZMod p) h2, ← fibre_baseChange, fibre_evalAlgHom]

/-- **`#E_y(κ₂) = q² + 1 − (a² − 2q)`**, `a = a_{E_y}`, `q = #κ(y)` (the power sums of the roots of `x² − a x + q`,
`RH.WeilHodge.curveRoots_count`). -/
theorem natCard_point_baseChange_sq (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p))) :
    haveI := finite_residueField_U p y
    haveI := charP_residue p y
    (Nat.card ((curveAtPoint (ZMod p) y.1).baseChange
        (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2)).toAffine.Point : ℤ) =
      (Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) ^ 2 + 1 -
        ((curveAtPoint (ZMod p) y.1).traceOfFrobenius ^ 2 -
          2 * (Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ)) := by
  haveI := finite_residueField_U p y
  haveI := charP_residue p y
  have h2' : (2 : (UBase (ZMod p)).residueField y.1) ≠ 0 := by
    have : (2 : (UBase (ZMod p)).residueField y.1) = algebraMap (ZMod p) _ 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) _).injective).2 h2
  haveI := fibre_isElliptic (ZMod p) _ h2' (evalAlgHom p y)
  have h := RH.WeilHodge.curveRoots_count (p := p) (fibre (ZMod p) _ (evalAlgHom p y)) 2
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots
    (fibre (ZMod p) _ (evalAlgHom p y)).traceOfFrobenius (Nat.card ((UBase (ZMod p)).residueField y.1))
  rw [RH.WeilHodge.curveRoots, RH.WeilHodge.frobRoots_eq hs hm, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton] at h
  rw [fibre_evalAlgHom] at h hs
  have h' : ((Nat.card ((curveAtPoint (ZMod p) y.1).baseChange
      (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2)).toAffine.Point : ℤ) : ℂ) =
      (((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) ^ 2 + 1 -
        ((curveAtPoint (ZMod p) y.1).traceOfFrobenius ^ 2 -
          2 * (Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ)) : ℤ) : ℂ) := by
    push_cast
    rw [h, ← hs]
    push_cast at hm
    linear_combination 2 * hm
  exact_mod_cast h'

/-- **Weil's formula for `π̄²` on the fibre**: the trace of `(π̄²)^*` on `Pic(E_{y,κ̄})[ℓⁿ]` is `a² − 2q`. -/
theorem picardTorsionTrace_fibreBarFrob_sq (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p)))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (n : ℕ) (hn : 1 ≤ n) :
    haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    picardTorsionTrace (fieldBaseChange (fibreE p y) (resBar p y))
        (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y ≫ fibreBarFrob p y)) ℓ n =
      ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ZMod (ℓ ^ n)) ^ 2 -
        2 * (Nat.card ((UBase (ZMod p)).residueField y.1) : ZMod (ℓ ^ n)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  letI := fintypeResidue p y
  haveI := charP_residue p y
  haveI : GeometricallyIrreducible (fibreE p y).hom := univFibreGeomIrred (ZMod p) _ (evalAlgHom p y)
  haveI := smooth_fibre (ZMod p) (univSmooth_of_two_ne_zero (ZMod p) h2) _ (evalAlgHom p y)
  letI : Fintype (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2) := Fintype.ofFinite _
  have hcard₂ : Fintype.card (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2) =
      p ^ (2 * residueExp p y) := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card,
      card_residue_eq p y, ← pow_mul, mul_comm]
  have : Algebra.IsAlgebraic ((UBase (ZMod p)).residueField y.1)
      (FiniteField.Extension ((UBase (ZMod p)).residueField y.1) p 2) :=
    Algebra.IsAlgebraic.of_finite _ _
  have h := picardTorsionTrace_geometricFrobeniusBaseChange_sq (fibreE p y) p (residueExp p y)
    (card_residue_eq p y) _ hcard₂ ℓ n (ell_ne_zero_residue p ℓ hℓp y) hn
  refine h.trans ?_
  have hc := natCard_point_baseChange_sq p h2 y
  rw [natCard_fieldValuedPoints_fibreE_sq p h2 y, ← Nat.card_eq_fintype_card]
  have hc' := congrArg (Int.cast : ℤ → ZMod (ℓ ^ n)) hc
  push_cast at hc'
  rw [hc']
  ring

end Fibre

/-! ## `Ext¹(ℤ/ℓⁿ⁺¹, ℤ/ℓⁿ⁺¹)` on `E_{y,κ̄}` with `π̄^*` -/

section Ext

variable (p : ℕ) [Fact p.Prime]

attribute [local instance] residueAlgebra neZero_pow_succ
  Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-- `Submodule.torsionBy ℤ G c` and `AddSubgroup.torsionBy G c` are the same group. -/
def torsionBySubmoduleEquiv (G : Type*) [AddCommGroup G] (c : ℤ) :
    Submodule.torsionBy ℤ G c ≃+ AddSubgroup.torsionBy G c where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

set_option maxHeartbeats 400000 in
/-- **`H¹(E_{y,κ̄}, ℤ/ℓⁿ⁺¹)` with `π̄^*` is `Pic(E_{y,κ̄})[ℓⁿ⁺¹]` with `π̄^*`, a free `ℤ/ℓⁿ⁺¹`-module**, read on any
group `S` with an additive bijection to `Ext¹(ℤ/ℓⁿ⁺¹, ℤ/ℓⁿ⁺¹)` on `E_{y,κ̄}` carrying `g` to `π̄^*`: the port's
`exists_ext_one_addEquiv_torsionBy` (Kummer, compatibly with pullback along maps over `κ̄`) and
`Pic(E_{y,κ̄})[ℓⁿ⁺¹] ≅ (ℤ/ℓⁿ⁺¹)^{2g}` (`nonempty_picardTorsion_addEquiv`). -/
theorem exists_picardTorsion_conj (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p))) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓp : ℓ ≠ p) (n : ℕ) {S : Type*} [AddCommGroup S] (g : S →+ S)
    (e : S ≃+ CategoryTheory.Abelian.Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
          (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
          (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology) 1)
    (he : ∀ v, e (g v) = constantExtRestriction (ZMod (ℓ ^ (n + 1))) (fibreBarFrob p y) 1 (e v)) :
    haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    ∃ E' : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
        ((ℓ : ℤ) ^ (n + 1)) ≃+ S,
      Module.Free (ZMod (ℓ ^ (n + 1)))
          (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
            ((ℓ : ℤ) ^ (n + 1))) ∧
        Module.Finite (ZMod (ℓ ^ (n + 1)))
          (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
            ((ℓ : ℤ) ^ (n + 1))) ∧
        ∀ v, E' (Stacks.Picard.torsionByRestrict
          (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
          (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y)) ((ℓ : ℤ) ^ (n + 1)) v) = g (E' v) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  letI := fintypeResidue p y
  haveI := charP_residue p y
  haveI : GeometricallyIrreducible (fibreE p y).hom := univFibreGeomIrred (ZMod p) _ (evalAlgHom p y)
  haveI := smooth_fibre (ZMod p) (univSmooth_of_two_ne_zero (ZMod p) h2) _ (evalAlgHom p y)
  obtain ⟨hC, hS, hP⟩ := isCurve_fieldBaseChange (fibreE p y)
  have hN : IsUnit (((ℓ ^ (n + 1) : ℕ)) : resBar p y) := by
    rw [Nat.cast_pow]
    refine IsUnit.pow _ (isUnit_iff_ne_zero.2 ?_)
    rw [← map_natCast (algebraMap ((UBase (ZMod p)).residueField y.1) (resBar p y))]
    exact (map_ne_zero _).mpr (ell_ne_zero_residue p ℓ hℓp y)
  -- `Ext¹ ≅ Pic[ℓⁿ⁺¹]`, with `π̄^*` on both sides
  have key : ∀ c : ℤ, ((ℓ ^ (n + 1) : ℕ) : ℤ) = c →
      ∃ κe : CategoryTheory.Abelian.Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf
          (ZMod (ℓ ^ (n + 1))) (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
          (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology) 1 ≃+
          Submodule.torsionBy ℤ (Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y))) c,
        ∀ z, κe (constantExtRestriction (ZMod (ℓ ^ (n + 1))) (fibreBarFrob p y) 1 z) =
          Stacks.Picard.torsionByRestrict
            (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
            (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y)) c (κe z) := by
    rintro c rfl
    obtain ⟨κe, hκe⟩ := Stacks.Picard.exists_ext_one_addEquiv_torsionBy
      (pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y))) hN
    exact ⟨κe, fun z => hκe _ (fibreBarFrob_comp_snd p y) z⟩
  have key2 : ∀ c : ℤ, ((ℓ ^ (n + 1) : ℕ) : ℤ) = c →
      Nonempty (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y))) c ≃+
        (Fin (2 * genus (pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y)))) →
          ZMod (ℓ ^ (n + 1)))) := by
    rintro c rfl
    obtain ⟨E0⟩ := nonempty_picardTorsion_addEquiv
      (pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y))) (ℓ ^ (n + 1)) hN
    exact ⟨(torsionBySubmoduleEquiv _ _).trans E0⟩
  obtain ⟨κe, hκe⟩ := key ((ℓ : ℤ) ^ (n + 1)) (by push_cast; rfl)
  obtain ⟨E⟩ := key2 ((ℓ : ℤ) ^ (n + 1)) (by push_cast; rfl)
  have : Module.Free (ZMod (ℓ ^ (n + 1)))
      (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
        ((ℓ : ℤ) ^ (n + 1))) := Module.Free.of_equiv (zmodLinearEquiv (N := ℓ ^ (n + 1)) E.symm)
  have : Module.Finite (ZMod (ℓ ^ (n + 1)))
      (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
        ((ℓ : ℤ) ^ (n + 1))) := Module.Finite.equiv (zmodLinearEquiv (N := ℓ ^ (n + 1)) E.symm)
  have hcomm : ∀ v, (κe.symm.trans e.symm) ((Stacks.Picard.torsionByRestrict
      (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
      (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y)) ((ℓ : ℤ) ^ (n + 1))) v) =
        g ((κe.symm.trans e.symm) v) := by
    intro v
    have h1 : κe.symm ((Stacks.Picard.torsionByRestrict
        (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
        (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y)) ((ℓ : ℤ) ^ (n + 1))) v) =
          constantExtRestriction (ZMod (ℓ ^ (n + 1))) (fibreBarFrob p y) 1 (κe.symm v) := by
      refine κe.injective ?_
      refine (κe.apply_symm_apply _).trans ?_
      refine Eq.trans ?_ (hκe (κe.symm v)).symm
      rw [κe.apply_symm_apply]
    have h2 : e.symm (constantExtRestriction (ZMod (ℓ ^ (n + 1))) (fibreBarFrob p y) 1 (κe.symm v)) =
        g (e.symm (κe.symm v)) := by
      refine e.injective ?_
      refine (e.apply_symm_apply _).trans ?_
      refine Eq.trans ?_ (he (e.symm (κe.symm v))).symm
      exact congrArg _ (e.apply_symm_apply _).symm
    exact (congrArg e.symm h1).trans h2
  exact ⟨κe.symm.trans e.symm, ‹_›, ‹_›, hcomm⟩

/-- **The level trace of `π̄^*` on `H¹(E_{y,κ̄}, ℤ/ℓⁿ⁺¹)` is `a_{E_y}`**, read on any `S` carried to `Ext¹` with
`g ↦ π̄^*` (`exists_picardTorsion_conj`, Weil's formula `picardTorsionTrace_fibreBarFrob`). -/
theorem zmodTrace_eq_of_ext (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p))) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓp : ℓ ≠ p) (n : ℕ) {S : Type*} [AddCommGroup S] (g : S →+ S)
    (e : S ≃+ CategoryTheory.Abelian.Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
          (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
          (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology) 1)
    (he : ∀ v, e (g v) = constantExtRestriction (ZMod (ℓ ^ (n + 1))) (fibreBarFrob p y) 1 (e v)) :
    zmodTrace (ℓ ^ (n + 1)) g = ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ZMod (ℓ ^ (n + 1))) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨E', hfree, hfin, hcomm⟩ := exists_picardTorsion_conj p h2 y ℓ hℓp n g e he
  rw [zmodTrace_eq_of_addEquiv E'
    ((Stacks.Picard.torsionByRestrict
      (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
      (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y)) ((ℓ : ℤ) ^ (n + 1))).toZModLinearMap
        (ℓ ^ (n + 1))) g hcomm]
  exact picardTorsionTrace_fibreBarFrob p h2 y ℓ hℓp (n + 1) (by omega)

/-- **The level trace of `(π̄²)^*` on `H¹(E_{y,κ̄}, ℤ/ℓⁿ⁺¹)` is `a_{E_y}² − 2q`**, read on any `S` carried to `Ext¹`
with `g ↦ π̄^*` (so `g² ↦ (π̄²)^*`), by Weil's formula for `π̄²` (`picardTorsionTrace_fibreBarFrob_sq`). -/
theorem zmodTrace_sq_eq_of_ext (h2 : (2 : ZMod p) ≠ 0) (y : closedPoints (UBase (ZMod p))) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓp : ℓ ≠ p) (n : ℕ) {S : Type*} [AddCommGroup S] (g : S →+ S)
    (e : S ≃+ CategoryTheory.Abelian.Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
          (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
          (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology) 1)
    (he : ∀ v, e (g v) = constantExtRestriction (ZMod (ℓ ^ (n + 1))) (fibreBarFrob p y) 1 (e v)) :
    zmodTrace (ℓ ^ (n + 1)) (g.comp g) =
      ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ZMod (ℓ ^ (n + 1))) ^ 2 -
        2 * (Nat.card ((UBase (ZMod p)).residueField y.1) : ZMod (ℓ ^ (n + 1))) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨E', hfree, hfin, hcomm⟩ := exists_picardTorsion_conj p h2 y ℓ hℓp n g e he
  have hT : ∀ v, Stacks.Picard.torsionByRestrict
      (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
      (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y ≫ fibreBarFrob p y)) ((ℓ : ℤ) ^ (n + 1)) v =
        Stacks.Picard.torsionByRestrict
          (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
          (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y)) ((ℓ : ℤ) ^ (n + 1))
          (Stacks.Picard.torsionByRestrict
            (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
            (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y)) ((ℓ : ℤ) ^ (n + 1)) v) := fun v =>
    Subtype.ext (Stacks.Picard.schemePullbackClass_comp _ _ _).symm
  have hcomm₂ : ∀ v, E' (Stacks.Picard.torsionByRestrict
      (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
      (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y ≫ fibreBarFrob p y)) ((ℓ : ℤ) ^ (n + 1)) v) =
        (g.comp g) (E' v) := fun v => by
    rw [hT, hcomm, hcomm]
    rfl
  rw [zmodTrace_eq_of_addEquiv E'
    ((Stacks.Picard.torsionByRestrict
      (A := Stacks.Picard.ofScheme (fieldBaseChange (fibreE p y) (resBar p y)))
      (Stacks.Picard.schemePullbackClassHom (fibreBarFrob p y ≫ fibreBarFrob p y))
        ((ℓ : ℤ) ^ (n + 1))).toZModLinearMap (ℓ ^ (n + 1))) (g.comp g) hcomm₂]
  exact picardTorsionTrace_fibreBarFrob_sq p h2 y ℓ hℓp (n + 1) (by omega)

end Ext

/-! ## The remaining link and the Frobenius traces of `τ`'s monodromy -/

section Link

variable (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (h2 : (2 : ZMod p) ≠ 0) (hℓ : (ℓ : ZMod p) ≠ 0)

attribute [local instance] neZero_pow_succ
  Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-- **Proper base change at `ȳ` with its Frobenius, one level, degree one** (named input, the remaining link): at
every closed point `y` and level `n`, the stalk of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ = geometricPointAt U y` is additively
`Ext¹(ℤ/ℓⁿ⁺¹, ℤ/ℓⁿ⁺¹) = H¹(E_{y,κ̄}, ℤ/ℓⁿ⁺¹)`, `κ̄ = κ(y)^alg`, carrying the stalk map of `frobeniusPointHom U y`
(`r1StalkFrob`) to pullback along `π̄ = π_{E_y} × id`. -/
def StalkLevelExt : Prop :=
  ∀ (y : closedPoints (UBase (ZMod p))) (n : ℕ),
    ∃ e : r1Stalk p ℓ h2 hℓ y n ≃+
        CategoryTheory.Abelian.Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
            (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology)
          (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
            (fieldBaseChange (fibreE p y) (resBar p y)).smallEtaleTopology) 1,
      ∀ v, e (r1StalkFrob p ℓ h2 hℓ y n v) =
        constantExtRestriction (ZMod (ℓ ^ (n + 1))) (fibreBarFrob p y) 1 (e v)

/-- **The link gives `StalkFibreH1`** with `t = a_{E_y}`: the level traces of the stalk Frobenius are `a_{E_y}`
(`zmodTrace_eq_of_ext`) and the port's `H¹` Frobenius of the fibre has trace `a_{E_y}`
(`fibreFrobenius_trace_det`). -/
theorem stalkFibreH1_of_stalkLevelExt (hℓp : ℓ ≠ p) (h : StalkLevelExt p ℓ h2 hℓ) :
    StalkFibreH1 p ℓ h2 hℓ := by
  intro y
  refine ⟨((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ℤ_[ℓ]), ?_, fun n => ?_⟩
  · rw [PadicInt.coe_intCast, (fibreFrobenius_trace_det p ℓ hℓp h2 y).1]
  · obtain ⟨e, he⟩ := h y n
    rw [zmodTrace_eq_of_ext p h2 y ℓ hℓp n _ e he, map_intCast]

/-- **`MonodromyFrobeniusTrace` from the link**: `Tr σ(F_y) = a_{E_y}` at every closed point, for every `σ` lifting
the level actions. -/
theorem monodromyFrobeniusTrace_of_stalkLevelExt (hℓp : ℓ ≠ p) (h : StalkLevelExt p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j) :
    MonodromyFrobeniusTrace p ℓ x σ :=
  monodromyFrobeniusTrace_of_stalkFibreH1 p ℓ h2 hℓ hℓp (stalkFibreH1_of_stalkLevelExt p ℓ h2 hℓ hℓp h) x τ σ hσ

/-- **The level trace of the square of the stalk Frobenius is `a_{E_y}² − 2q`**, from the link. -/
theorem zmodTrace_r1StalkFrob_sq_of_stalkLevelExt (hℓp : ℓ ≠ p) (h : StalkLevelExt p ℓ h2 hℓ)
    (y : closedPoints (UBase (ZMod p))) (n : ℕ) :
    zmodTrace (ℓ ^ (n + 1)) ((r1StalkFrob p ℓ h2 hℓ y n).comp (r1StalkFrob p ℓ h2 hℓ y n)) =
      ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ZMod (ℓ ^ (n + 1))) ^ 2 -
        2 * (Nat.card ((UBase (ZMod p)).residueField y.1) : ZMod (ℓ ^ (n + 1))) := by
  obtain ⟨e, he⟩ := h y n
  exact zmodTrace_sq_eq_of_ext p h2 y ℓ hℓp n _ e he

/-- **`Tr σ(F_y)² = a_{E_y}² − 2q`** for every `σ` lifting the level actions, from the link: the level matrices of
`F_y²` are the squares of those of `F_y`, carried by `frobStalkIso` to the square of the stalk Frobenius. -/
theorem trace_monodromy_frobenius_sq_of_stalkLevelExt (hℓp : ℓ ≠ p) (h : StalkLevelExt p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j)
    (y : closedPoints (UBase (ZMod p))) :
    ((σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) *
        (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ])).trace =
      (((curveAtPoint (ZMod p) y.1).traceOfFrobenius ^ 2 -
        2 * (Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℤ) : ℚ_[ℓ]) := by
  have hmul : (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) *
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) =
      (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y *
        geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) := by
    rw [map_mul, Units.val_mul]
  rw [hmul]
  refine trace_eq_of_levels _ _ (hσ _) _ fun n => ?_
  have := Module.Free.of_basis (τ.basis n)
  have := Module.Finite.of_basis (τ.basis n)
  rw [trace_levelRep, ← zmodTrace_eq_of_addEquiv (frobStalkIso p ℓ h2 hℓ x y n) _
    ((r1StalkFrob p ℓ h2 hℓ y n).comp (r1StalkFrob p ℓ h2 hℓ y n)) (fun v => ?_),
    zmodTrace_r1StalkFrob_sq_of_stalkLevelExt p ℓ h2 hℓ hℓp h y n]
  · push_cast
    ring
  · rw [map_mul]
    exact (frobStalkIso_frobenius p ℓ h2 hℓ x y n _).trans
      (congrArg (r1StalkFrob p ℓ h2 hℓ y n) (frobStalkIso_frobenius p ℓ h2 hℓ x y n v))

/-- **`det σ(F_y) = #κ(y)` from the link**, for every `ℓ ≠ p` (`ℓ = 2` included): on `2 × 2` matrices
`2 det M = (Tr M)² − Tr M²`, with `Tr σ(F_y) = a` and `Tr σ(F_y)² = a² − 2q`, and `2` is invertible in `ℚ_ℓ`. -/
theorem det_monodromy_frobenius_of_stalkLevelExt (hℓp : ℓ ≠ p) (h : StalkLevelExt p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j)
    (y : closedPoints (UBase (ZMod p))) :
    (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
      ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]) := by
  have ht := monodromyFrobeniusTrace_of_stalkLevelExt p ℓ h2 hℓ hℓp h x τ σ hσ y
  have ht2 := trace_monodromy_frobenius_sq_of_stalkLevelExt p ℓ h2 hℓ hℓp h x τ σ hσ y
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℚ_[ℓ], M.trace ^ 2 - (M * M).trace = 2 * M.det := fun M => by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hk := key (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ])
  rw [ht, ht2] at hk
  push_cast at hk ⊢
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℚ_[ℓ]) ≠ 0)
  linear_combination -hk

/-- **The link gives `StalkFibreH1Det`** with `t = #κ(y)`, for every `ℓ ≠ p`: the level determinants of the stalk
Frobenius are the reductions of `det σ(F_y) = #κ(y)` (`det_monodromy_frobenius_of_stalkLevelExt`, for the `σ` of
`exists_monodromy_rep_univ` at `x̄ = ȳ`), and the port's `H¹` Frobenius of the fibre has determinant `#κ(y)`. -/
theorem stalkFibreH1Det_of_stalkLevelExt (hℓp : ℓ ≠ p) (h : StalkLevelExt p ℓ h2 hℓ) :
    StalkFibreH1Det p ℓ h2 hℓ := by
  intro y
  refine ⟨((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℤ_[ℓ]), ?_, fun n => ?_⟩
  · rw [PadicInt.coe_intCast, (fibreFrobenius_trace_det p ℓ hℓp h2 y).2, Int.cast_natCast]
  · obtain ⟨τ, σ, -, hσ⟩ := exists_monodromy_rep_univ (ZMod p) h2 ℓ hℓ
      (geometricPointAt (UBase (ZMod p)) y.1)
    have hd := det_monodromy_frobenius_of_stalkLevelExt p ℓ h2 hℓ hℓp h _ τ σ hσ y
    rw [← det_frobenius_level_eq_stalkDet p ℓ h2 hℓ _ τ y n]
    have hA : ∀ i j, ‖(σ (geometricFrobeniusFamily (UToSpec (ZMod p))
        (geometricPointAt (UBase (ZMod p)) y.1) y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1 :=
      fun i j => (hσ _ i j).1
    have hred : (intMatrix _ hA).map (PadicInt.toZModPow (n + 1)) =
        (levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 (geometricPointAt (UBase (ZMod p)) y.1))
          (τ.basis n) (geometricFrobeniusFamily (UToSpec (ZMod p))
            (geometricPointAt (UBase (ZMod p)) y.1) y) : Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) := by
      ext i j
      exact (hσ _ i j).2 n
    have hdet : (intMatrix _ hA).det = ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℤ_[ℓ]) := by
      apply Subtype.ext
      change PadicInt.Coe.ringHom (intMatrix _ hA).det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply, intMatrix_map, hd, PadicInt.coe_intCast]
    rw [← hred, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]

/-- **The monodromy of `τ`'s universal curve with its Frobenius traces and determinants, from the link alone**:
the continuous `σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` of `exists_monodromy_rep_univ` has `Tr σ(F_y) = a_{E_y}` and
`det σ(F_y) = #κ(y)` at every closed point `y`. -/
theorem exists_monodromy_rep_frobenius_of_stalkLevelExt (hℓp : ℓ ≠ p) (h : StalkLevelExt p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p))) :
    ∃ σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
      MonodromyFrobeniusTrace p ℓ x σ ∧
      ∀ y : closedPoints (UBase (ZMod p)),
        (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
          ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]) := by
  obtain ⟨τ, σ, hc, hσ⟩ := exists_monodromy_rep_univ (ZMod p) h2 ℓ hℓ x
  exact ⟨σ, hc, monodromyFrobeniusTrace_of_stalkLevelExt p ℓ h2 hℓ hℓp h x τ σ hσ,
    det_monodromy_frobenius_of_stalkLevelExt p ℓ h2 hℓ hℓp h x τ σ hσ⟩

end Link

end RH.WeilFamily
