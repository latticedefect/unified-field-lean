import Vendor.Whole.Jan01.CuspBridge.Completions

/-!
# The cusp bridge, part B2: OpenAI's adeles and `GL_n` are constantterm/gln's

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B2).

OpenAI's adeles `Adeles C = Πʳ v : Place F, [C.K v, C.ring v]` (restricted product over all places, with `C.ring v = ⊤` at the
infinite places) and gln's `Ad F = AdeleRing (𝓞 F) F = InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F`.

What is proved here, for every number field `F` and every `C : Completions F`, with no hypothesis:
* `adeleEquiv C : Adeles C ≃+* Ad F`, built place by place from part B1 (`finEquiv`, `infEquiv`), with
  `continuous_adeleEquiv` and `continuous_adeleEquiv_symm`: an isomorphism of topological rings, the restricted-product topology
  on OpenAI's side (Mathlib's `RestrictedProduct.topologicalSpace`), the product of Mathlib's on gln's.
* `glEquiv C n : MGL n (Adeles C) ≃ₜ* G F n`, the induced isomorphism of topological groups.
And for every `A : Atlas C n` with `A.Sound`:
* `glEquiv_rational`: OpenAI's rational points `A.rational γ` go to gln's `GeneralLinearGroup.map (algebraMap F (Ad F)) γ`
  (from `Sound.diagonal`); `adeleEquiv_diag`: `A.diag = algebraMap F (Ad F)` after the iso.
* `glEquiv_single`: `A.single v g` goes to gln's `finitePlaceEmbedding v (g read through finEquiv)` (from `Sound.single`).
* `mem_K_iff`: `k ∈ A.K v ↔ (k read through finEquiv) ∈ KO v n` (from `Sound.integral`), and `map_K_eq`: the image of `A.K v` is `KO v n`.

Not here: the Hecke cells (B3), the cusp forms (B4), the Satake parameters (B5).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg
open scoped RestrictedProduct

variable {F : Type} [Field F] [NumberField F] (C : Completions F)

/-! ## 1. The adeles -/

lemma tendsto_finite : Tendsto (Place.finite : FinPlace F → Place F) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (f := (Place.finite : FinPlace F → Place F))
    (fun _ _ h => Place.finite.inj h)

lemma finMaps : ∀ᶠ v : FinPlace F in cofinite, Set.MapsTo (finEquiv C v)
    (C.ring (Place.finite v)) (v.adicCompletionIntegers F) :=
  Eventually.of_forall fun v y hy => (mem_ring_iff C v y).1 hy

/-- The finite part of OpenAI's adeles, read in Mathlib's finite adeles. -/
def finPart : Adeles C →+* FiniteAdeleRing (𝓞 F) F :=
  RestrictedProduct.mapAlongRingHom (fun v : Place F => C.K v)
    (fun v : FinPlace F => v.adicCompletion F) Place.finite tendsto_finite
    (fun v => (finEquiv C v).toRingHom) (finMaps C)

/-- The infinite part. -/
def infPart : Adeles C →+* InfiniteAdeleRing F :=
  RingHom.pi fun w => (infEquiv C w).toRingHom.comp
    (RestrictedProduct.evalRingHom (fun v : Place F => C.K v) (Place.infinite w))

/-- OpenAI's adeles to gln's, as a ring map. -/
def toAd : Adeles C →+* Ad F := RingHom.prod (infPart C) (finPart C)

lemma toAd_fst (x : Adeles C) (w : InfinitePlace F) :
    (toAd C x).1 w = infEquiv C w (x (Place.infinite w)) := rfl

lemma toAd_snd (x : Adeles C) (v : FinPlace F) :
    (toAd C x).2 v = finEquiv C v (x (Place.finite v)) := rfl

/-- The components of the inverse map. -/
def ofParts (y : InfiniteAdeleRing F) (z : (v : FinPlace F) → v.adicCompletion F) :
    (v : Place F) → C.K v
  | .finite v => (finEquiv C v).symm (z v)
  | .infinite w => (infEquiv C w).symm (y w)

lemma ofParts_mem (x : Ad F) : ∀ᶠ v in cofinite, ofParts C x.1 x.2 v ∈ C.ring v := by
  have hx : ∀ᶠ v in cofinite, x.2 v ∈ v.adicCompletionIntegers F := x.2.eventually
  rw [eventually_cofinite] at hx ⊢
  refine (hx.image Place.finite).subset ?_
  rintro (v | w) h
  · refine ⟨v, fun hv => h ?_, rfl⟩
    change (finEquiv C v).symm (x.2 v) ∈ C.ring v
    rw [mem_ring_iff, RingEquiv.apply_symm_apply]
    exact hv
  · exact absurd (Subring.mem_top _) h

/-- gln's adeles to OpenAI's, on the product form of `Ad F`. -/
def ofAdR (x : InfiniteAdeleRing F × Πʳ v : FinPlace F, [v.adicCompletion F, v.adicCompletionIntegers F]) :
    Adeles C := ⟨ofParts C x.1 x.2, ofParts_mem C x⟩

/-- gln's adeles to OpenAI's. -/
def ofAd (x : Ad F) : Adeles C := ofAdR C x

/-- **B2, the adeles.** OpenAI's `Adeles C` is gln's `Ad F = AdeleRing (𝓞 F) F`. -/
def adeleEquiv : Adeles C ≃+* Ad F where
  toFun := toAd C
  invFun := ofAd C
  left_inv x := by
    refine RestrictedProduct.ext _ _ fun v => ?_
    rcases v with v | w
    · exact (finEquiv C v).symm_apply_apply _
    · exact (infEquiv C w).symm_apply_apply _
  right_inv x := by
    refine Prod.ext (funext fun w => ?_) (FiniteAdeleRing.ext _ fun v => ?_)
    · exact (infEquiv C w).apply_symm_apply _
    · exact (finEquiv C v).apply_symm_apply _
  map_mul' := map_mul (toAd C)
  map_add' := map_add (toAd C)

lemma adeleEquiv_apply (x : Adeles C) : adeleEquiv C x = toAd C x := rfl

lemma continuous_finPart : Continuous (finPart C) :=
  RestrictedProduct.mapAlong_continuous (fun v : Place F => C.K v)
    (fun v : FinPlace F => v.adicCompletion F) Place.finite tendsto_finite
    (fun v => ⇑(finEquiv C v)) (finMaps C) (fun v => continuous_finEquiv C v)

lemma continuous_infPart : Continuous (infPart C) :=
  continuous_pi fun w => (continuous_infEquiv C w).comp (RestrictedProduct.continuous_eval _)

lemma continuous_adeleEquiv : Continuous (adeleEquiv C) :=
  (continuous_infPart C).prodMk (continuous_finPart C)

lemma continuous_adeleEquiv_symm : Continuous (adeleEquiv C).symm := by
  suffices key : Continuous (ofAdR C) from key
  refine (RestrictedProduct.continuous_dom_prod_left
    (A := fun v : FinPlace F => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (fun v => Valued.isOpen_valuationSubring _) (f := ofAdR C)).2 fun S hS => ?_
  -- the places where the finite part is integral, together with all infinite places
  let T : Set (Place F) := {v | match v with | .finite u => u ∈ S | .infinite _ => True}
  have hT : cofinite ≤ 𝓟 T := by
    rw [le_principal_iff, mem_cofinite]
    have hS' : Sᶜ.Finite := by rwa [le_principal_iff, mem_cofinite] at hS
    refine (hS'.image Place.finite).subset ?_
    rintro (u | w) h
    · exact ⟨u, h, rfl⟩
    · exact absurd trivial h
  let g : InfiniteAdeleRing F × Πʳ v : FinPlace F, [v.adicCompletion F, v.adicCompletionIntegers F]_[𝓟 S] →
      Πʳ v : Place F, [C.K v, C.ring v]_[𝓟 T] := fun p =>
    ⟨ofParts C p.1 p.2, by
      rw [eventually_principal]
      rintro (u | w) hu
      · change (finEquiv C u).symm (p.2 u) ∈ C.ring u
        rw [mem_ring_iff, RingEquiv.apply_symm_apply]
        exact (eventually_principal.1 p.2.eventually) u hu
      · exact Subring.mem_top _⟩
  have hg : Continuous g := by
    rw [RestrictedProduct.continuous_rng_of_principal]
    refine continuous_pi fun v => ?_
    rcases v with u | w
    · exact (continuous_finEquiv_symm C u).comp
        ((RestrictedProduct.continuous_eval u).comp continuous_snd)
    · exact (continuous_infEquiv_symm C w).comp ((continuous_apply w).comp continuous_fst)
  exact (RestrictedProduct.continuous_inclusion hT).comp hg

/-- Rational points: after the iso, OpenAI's diagonal embedding is `algebraMap F (Ad F)`. -/
lemma adeleEquiv_diag {n : ℕ} (A : Atlas C n) (hA : A.Sound) (x : F) :
    adeleEquiv C (A.diag x) = algebraMap F (Ad F) x := by
  refine Prod.ext (funext fun w => ?_) (FiniteAdeleRing.ext _ fun v => ?_)
  · change infEquiv C w (A.diag x (Place.infinite w)) = _
    rw [hA.diagonal, infEquiv_emb]
    rfl
  · change finEquiv C v (A.diag x (Place.finite v)) = _
    rw [hA.diagonal, finEquiv_emb]
    rfl

/-! ## 2. `GL_n` -/

variable (n : ℕ)

/-- **B2, `GL_n`.** `GL_n(Adeles C) ≃ₜ* GL_n(Ad F)`, continuous both ways. -/
def glEquiv : MGL n (Adeles C) ≃ₜ* RH.GLnGalois.RamanujanSelberg.G F n where
  toMulEquiv := MonoidHom.toMulEquiv
    (Matrix.GeneralLinearGroup.map (adeleEquiv C).toRingHom)
    (Matrix.GeneralLinearGroup.map (adeleEquiv C).symm.toRingHom)
    (MonoidHom.ext fun g => Matrix.GeneralLinearGroup.ext fun i j => by simp)
    (MonoidHom.ext fun g => Matrix.GeneralLinearGroup.ext fun i j => by simp)
  continuous_toFun := Continuous.units_map _
    (Continuous.matrix_map continuous_id (continuous_adeleEquiv C))
  continuous_invFun := Continuous.units_map _
    (Continuous.matrix_map continuous_id (continuous_adeleEquiv_symm C))

variable {n}

lemma glEquiv_apply (g : MGL n (Adeles C)) (i j : Fin n) :
    (glEquiv C n g : Matrix (Fin n) (Fin n) (Ad F)) i j = adeleEquiv C ((g : Matrix _ _ _) i j) := rfl

/-- OpenAI's rational points are gln's rational points. -/
theorem glEquiv_rational (A : Atlas C n) (hA : A.Sound) (γ : MGL n F) :
    glEquiv C n (A.rational γ) = Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    rw [glEquiv_apply]
    exact adeleEquiv_diag C A hA _

/-- `GL_n` at a finite place read through `finEquiv`. -/
abbrev locMap (v : FinPlace F) : MGL n (C.K v) →* GL (Fin n) (v.adicCompletion F) :=
  Matrix.GeneralLinearGroup.map (finEquiv C v).toRingHom

open scoped Classical in
lemma fpe_apply (v : FinPlace F) (h : GL (Fin n) (v.adicCompletion F)) (i j : Fin n) :
    (finitePlaceEmbedding v h).val i j = (1 : Matrix (Fin n) (Fin n) (Ad F)) i j +
      (show Ad F from ((0 : InfiniteAdeleRing F), RestrictedProduct.single (fun w : FinPlace F => w.adicCompletionIntegers F) v
        (h.val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j))) := rfl

lemma one_fst (i j : Fin n) (w : InfinitePlace F) :
    ((1 : Matrix (Fin n) (Fin n) (Ad F)) i j).1 w = (1 : Matrix (Fin n) (Fin n) w.Completion) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

lemma one_snd (i j : Fin n) (u : FinPlace F) :
    ((1 : Matrix (Fin n) (Fin n) (Ad F)) i j).2 u = (1 : Matrix (Fin n) (Fin n) (u.adicCompletion F)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

open scoped Classical in
/-- OpenAI's local inclusion `A.single v` is gln's `finitePlaceEmbedding v`. -/
theorem glEquiv_single (A : Atlas C n) (hA : A.Sound) (v : FinPlace F) (g : MGL n (C.K v)) :
    glEquiv C n (A.single v g) = finitePlaceEmbedding v (locMap C v g) := by
  have hs := hA.single (Place.finite v) g
  have hv : ∀ i j, (A.single v g).val i j (Place.finite v) = g.val i j := fun i j => by
    have := congrArg (fun m : MGL n (C.K (Place.finite v)) => m.val i j) hs.1
    exact this
  have hw : ∀ w, w ≠ Place.finite v → ∀ i j,
      (A.single v g).val i j w = (1 : Matrix (Fin n) (Fin n) (C.K w)) i j :=
    fun w hw i j => by
      have := congrArg (fun m : MGL n (C.K w) => m.val i j) (hs.2 w hw)
      exact this
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [glEquiv_apply, fpe_apply]
  refine Prod.ext (funext fun w => ?_) (FiniteAdeleRing.ext _ fun u => ?_)
  · change infEquiv C w ((A.single v g).val i j (Place.infinite w)) =
      ((1 : Matrix (Fin n) (Fin n) (Ad F)) i j).1 w + 0
    rw [hw _ (by simp) i j, add_zero, one_fst, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · change finEquiv C u ((A.single v g).val i j (Place.finite u)) =
      ((1 : Matrix (Fin n) (Fin n) (Ad F)) i j).2 u +
        RestrictedProduct.single (fun w : FinPlace F => w.adicCompletionIntegers F) v
          ((locMap C v g).val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) u
    rw [one_snd]
    by_cases hu : u = v
    · subst hu
      rw [hv, RestrictedProduct.single_eq_same]
      change _ = _ + (finEquiv C u (g.val i j) - _)
      ring
    · rw [hw _ (by simpa using hu) i j, RestrictedProduct.single_eq_of_ne _ _ hu, add_zero,
        Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp

/-- A matrix over a field lies in `GL_n` of a valuation subring iff its entries and those of its inverse are integral. -/
lemma mem_range_map_subtype {L : Type} [Field L] (O : ValuationSubring L) (k : GL (Fin n) L) :
    k ∈ (Matrix.GeneralLinearGroup.map O.subtype).range ↔
      (∀ i j, (k : Matrix (Fin n) (Fin n) L) i j ∈ O) ∧
        ∀ i j, ((k⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j ∈ O := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => ((h : Matrix (Fin n) (Fin n) O) i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact ((h⁻¹ : GL (Fin n) O) : Matrix (Fin n) (Fin n) O) i j |>.2
  · rintro ⟨h1, h2⟩
    let M : Matrix (Fin n) (Fin n) O := fun i j => ⟨_, h1 i j⟩
    let M' : Matrix (Fin n) (Fin n) O := fun i j => ⟨_, h2 i j⟩
    have hM : M.map O.subtype = (k : Matrix (Fin n) (Fin n) L) := rfl
    have hM' : M'.map O.subtype = ((k⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) := rfl
    have hinj : Function.Injective (fun m : Matrix (Fin n) (Fin n) O => m.map O.subtype) :=
      Matrix.map_injective Subtype.val_injective
    refine ⟨⟨M, M', hinj ?_, hinj ?_⟩, Matrix.GeneralLinearGroup.ext fun i j => rfl⟩
    · change (M * M').map O.subtype = (1 : Matrix (Fin n) (Fin n) O).map O.subtype
      rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
      exact Units.mul_inv k
    · change (M' * M).map O.subtype = (1 : Matrix (Fin n) (Fin n) O).map O.subtype
      rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
      exact Units.inv_mul k

/-- OpenAI's maximal compact `A.K v` is gln's `KO v n`. -/
theorem mem_K_iff (A : Atlas C n) (hA : A.Sound) (v : FinPlace F) (k : MGL n (C.K v)) :
    k ∈ A.K v ↔ locMap C v k ∈ KO v n := by
  rw [hA.integral, KO, mem_range_map_subtype, ← map_inv]
  simp only [Matrix.GeneralLinearGroup.map_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, mem_adicCompletionIntegers_iff_norm, ← norm_le_one_finEquiv]

lemma locMap_bijective (v : FinPlace F) : Function.Bijective (locMap (n := n) C v) := by
  refine ⟨fun a b h => Matrix.GeneralLinearGroup.ext fun i j => ?_, fun g => ?_⟩
  · have := congrArg (fun m : GL (Fin n) (v.adicCompletion F) => m.val i j) h
    simpa using this
  · refine ⟨Matrix.GeneralLinearGroup.map (finEquiv C v).symm.toRingHom g,
      Matrix.GeneralLinearGroup.ext fun i j => by simp⟩

/-- The image of `A.K v` is exactly `KO v n`. -/
theorem map_K_eq (A : Atlas C n) (hA : A.Sound) (v : FinPlace F) :
    (A.K v).map (locMap C v) = KO v n := by
  ext g
  obtain ⟨k, rfl⟩ := (locMap_bijective C v).2 g
  rw [Subgroup.mem_map, ← mem_K_iff C A hA]
  constructor
  · rintro ⟨k', hk', h⟩
    rwa [← (locMap_bijective C v).1 h]
  · exact fun hk => ⟨k, hk, rfl⟩

end RH.CuspBridge

#print axioms RH.CuspBridge.adeleEquiv
#print axioms RH.CuspBridge.continuous_adeleEquiv
#print axioms RH.CuspBridge.continuous_adeleEquiv_symm
#print axioms RH.CuspBridge.adeleEquiv_diag
#print axioms RH.CuspBridge.glEquiv
#print axioms RH.CuspBridge.glEquiv_rational
#print axioms RH.CuspBridge.glEquiv_single
#print axioms RH.CuspBridge.mem_K_iff
#print axioms RH.CuspBridge.map_K_eq
