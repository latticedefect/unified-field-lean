import Vendor.Whole.Jan01.CuspBridge.Adeles
import GroundTheory.GlobalFields.Adele.Compact
import GroundTheory.GlobalFields.Adele.Topology

/-!
# The cusp bridge, part B4: gln's cuspidality gives OpenAI's

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4, the transfer of cuspidality).

OpenAI's `Atlas.Cuspidal` asks that the integral of a function over the unipotent radical `A.unip l r h` of the `(l, r)`
parabolic, against OpenAI's measure `A.period l r h`, vanish; gln's `IsCuspForm.cusp` asks that the integral over a
fundamental domain `D` of `Fⁱˣ⁽ⁿ⁻ⁱ⁾` in `(Ad F)ⁱˣ⁽ⁿ⁻ⁱ⁾`, against a Haar measure, vanish. OpenAI's `(l, r)` is gln's `i = l`:
both are the upper right `l × r` block (`Sound.unip`, gln's `Blk n i`).

What is proved here, for every number field `F`, `C : Completions F`, `A : Atlas C n` with `A.Sound`, and every `φ` with
gln's `IsCuspForm φ`, with no hypothesis:
* `period_integral_eq_zero`: for `0 < l`, `0 < r`, `l + r = n` and **every** `g`,
  `∫ u, φ (glEquiv C n (u * g)) ∂(A.period l r h) = 0`;
* `period_integral_twist_eq_zero`: the same for `g ↦ (A.norm g : ℂ) ^ s * φ (glEquiv C n g)`, any `s : ℂ`, since
  `A.norm (u * g) = A.norm g` on the unipotent radical (`norm_unip_mul`, from `Sound.total`: the radical has determinant 1
  at every place);
* `cuspidal_of_isCuspForm`: every `f : A.Space → ℂ` with `f (A.project g) = (A.norm g : ℂ) ^ s * φ (glEquiv C n g)` for all
  `g` is `A.Cuspidal` (pointwise, so `A.haar`-a.e.).

The argument. `Sound.period` says `A.period` is invariant under right translation by the radical, for functions invariant
on the left by its rational points; `φ` is (gln's `inv`), so `I(g) = ∫ φ(u g) dP(u)` has `I(u' g) = I(g)`. The radical is
abelian, so with a Haar measure `μ` and Alpöge's fundamental set `D` (`GroundTheory.Global.fundamentalSet`, in every
coordinate), Fubini gives `μ(D) · I(g) = ∫_D I(uni x · g) dμ(x) = ∫_P ∫_D φ(uni x · u g) dμ dP = 0` by gln's `cusp` at
`u g`; and `0 < μ(D) < ∞` (`D` is a fundamental domain of a countable group, inside a compact set). No uniqueness of Haar
measure is needed.

Used from Levent Alpöge's tree (`Ports/AlpogeRow0b`, by name): `fundamentalSet`, `existsUnique_sub_mem_fundamentalSet`,
`isCompact_closure_fundamentalSetInfinite`, `isCompact_integralFiniteAdeles`, `locallyCompactSpace_adeleRing`,
`exists_sub_mem_integralFiniteAdeles`. His second countability of the adeles (`ReductionMeasure.lean`, with measurable
structures this file must not import) is copied by hand in §1.

Not here: the Hilbert representation built from a gln `CuspidalRep` and the descent of `φ` to `A.Space` (Twist.lean); here
the descent is a hypothesis of `cuspidal_of_isCuspForm` only in the form "`f` is a function on `A.Space` whose lift is the
transported form", which is what `Atlas.Cusp.spectral` asks of the vectors.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg

/-! ## 1. The adeles are second countable (Alpöge's proof, copied by hand) -/

section SecondCountable

variable (K : Type) [Field K] [NumberField K]

lemma countable_numberField' : Countable K :=
  (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.2 inferInstance

/-- Alpöge, `IdeleMeasure.lean`, `countable_ringOfIntegers`. -/
instance countable_ringOfIntegers' : Countable (𝓞 K) :=
  (RingOfIntegers.basis K).repr.toEquiv.injective.countable

/-- Alpöge, `IdeleMeasure.lean`, `countable_heightOneSpectrum`. -/
instance countable_heightOneSpectrum' : Countable (HeightOneSpectrum (𝓞 K)) := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → Finset (𝓞 K) := fun v ↦
    (IsNoetherian.noetherian v.asIdeal).choose
  refine Function.Injective.countable (f := f) fun v w h ↦ ?_
  have hv := (IsNoetherian.noetherian v.asIdeal).choose_spec
  have hw := (IsNoetherian.noetherian w.asIdeal).choose_spec
  ext1
  rw [← hv, ← hw]
  exact congrArg (fun s : Finset (𝓞 K) ↦ Submodule.span (𝓞 K) (s : Set (𝓞 K))) h

/-- Alpöge, `AdeleMeasurable.lean`, `secondCountableTopology_infinitePlaceCompletion`. -/
instance secondCountable_completion (w : InfinitePlace K) : SecondCountableTopology w.Completion :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology

instance secondCountable_infiniteAdeleRing : SecondCountableTopology (InfiniteAdeleRing K) :=
  inferInstanceAs (SecondCountableTopology (∀ w : InfinitePlace K, w.Completion))

/-- Alpöge, `ReductionMeasure.lean`, `secondCountableTopology_finiteAdeleRing`. -/
instance secondCountable_finiteAdeleRing : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) := by
  have := countable_numberField' K
  have : ∀ v : HeightOneSpectrum (𝓞 K),
      SecondCountableTopology ↥(v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun v =>
    inferInstanceAs (SecondCountableTopology (v.adicCompletionIntegers K))
  have hemb := RestrictedProduct.isOpenEmbedding_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (fun v => Valued.isOpen_valuationSubring (v.adicCompletion K))
  set O : Set (FiniteAdeleRing (𝓞 K) K) :=
    Set.range (RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) cofinite) with hO
  have hOsc : SecondCountableTopology O :=
    hemb.toIsEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have hOopen : IsOpen O := hemb.isOpen_range
  have hOmem : ∀ x : FiniteAdeleRing (𝓞 K) K, x ∈ O ↔
      x ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K := fun x => by
    constructor
    · rintro ⟨y, rfl⟩ v
      exact (y v).2
    · intro h
      exact ⟨fun v => ⟨x v, h v⟩, rfl⟩
  let U : K → Set (FiniteAdeleRing (𝓞 K) K) := fun k => (· - algebraMap K _ k) ⁻¹' O
  have hU : ∀ k, SecondCountableTopology (U k) := fun k => by
    have he : IsEmbedding (Set.codRestrict
        ((Homeomorph.subRight (algebraMap K (FiniteAdeleRing (𝓞 K) K) k)) ∘
          (Subtype.val : U k → FiniteAdeleRing (𝓞 K) K)) O fun x => x.2) :=
      ((Homeomorph.subRight (algebraMap K (FiniteAdeleRing (𝓞 K) K) k)).isEmbedding.comp
        IsEmbedding.subtypeVal).codRestrict _ _
    exact he.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun k => hOopen.preimage (continuous_sub_right _)) ?_
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := GroundTheory.Global.exists_sub_mem_integralFiniteAdeles x
    exact ⟨k, (hOmem _).2 hk⟩

instance secondCountable_ad : SecondCountableTopology (Ad K) :=
  inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))

end SecondCountable

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

instance secondCountable_matrixAd : SecondCountableTopology (Matrix (Fin n) (Fin n) (Ad F)) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Ad F))

instance secondCountable_G : SecondCountableTopology (G F n) := by
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) (Ad F))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- OpenAI's `GL_n` of the adeles is a topological monoid, through `glEquiv`. -/
instance continuousMul_MGL : ContinuousMul (MGL n (Adeles C)) := by
  refine ⟨?_⟩
  have e : (fun p : MGL n (Adeles C) × MGL n (Adeles C) => p.1 * p.2) =
      fun p => (glEquiv C n).symm (glEquiv C n p.1 * glEquiv C n p.2) := by
    funext p
    rw [← map_mul, ContinuousMulEquiv.symm_apply_apply]
  rw [e]
  exact (glEquiv C n).symm.continuous.comp
    (((glEquiv C n).continuous.comp continuous_fst).mul ((glEquiv C n).continuous.comp continuous_snd))

lemma secondCountable_MGL (C : Completions F) : SecondCountableTopology (MGL n (Adeles C)) :=
  (glEquiv C n).toHomeomorph.isEmbedding.secondCountableTopology

/-! ## 2. A Haar measure and a fundamental domain on gln's block -/

section Block

variable (F) (n) (i : ℕ)

instance borelSpace_blk : @BorelSpace (Blk n i → Ad F) _ (instMeasurableSpaceForallBlkAd F n i) :=
  @BorelSpace.mk _ _ (instMeasurableSpaceForallBlkAd F n i) rfl

/-- A Haar measure on gln's block, for gln's (Borel) measurable structure. -/
def blkHaar : @Measure (Blk n i → Ad F) (instMeasurableSpaceForallBlkAd F n i) :=
  @Measure.addHaar (Blk n i → Ad F) _ _ _ (instMeasurableSpaceForallBlkAd F n i) (borelSpace_blk F n i) _

instance isAddHaar_blkHaar : (blkHaar F n i).IsAddHaarMeasure :=
  by
    letI := instMeasurableSpaceForallBlkAd F n i
    haveI := borelSpace_blk F n i
    unfold blkHaar
    infer_instance

/-- Alpöge's fundamental set in every coordinate. -/
def blkDom : Set (Blk n i → Ad F) := Set.univ.pi fun _ => GroundTheory.Global.fundamentalSet F

open NumberField.mixedEmbedding in
open scoped Classical in
lemma measurableSet_fundamentalSet_borel :
    MeasurableSet[borel (Ad F)] (GroundTheory.Global.fundamentalSet F) := by
  letI : MeasurableSpace (InfiniteAdeleRing F) := borel _
  haveI : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩
  letI : MeasurableSpace (FiniteAdeleRing (𝓞 F) F) := borel _
  haveI : BorelSpace (FiniteAdeleRing (𝓞 F) F) := ⟨rfl⟩
  have h1 : MeasurableSet (GroundTheory.Global.fundamentalSetInfinite F) :=
    (GroundTheory.Global.homeomorphMixedSpace F).continuous.measurable
      (ZSpan.fundamentalDomain_measurableSet _)
  have h2 : MeasurableSet
      (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) :=
    GroundTheory.Global.isOpen_integralFiniteAdeles.measurableSet
  have hf : @Measurable (Ad F) (InfiniteAdeleRing F) (borel _) (borel _) Prod.fst :=
    continuous_fst.borel_measurable
  have hs : @Measurable (Ad F) (FiniteAdeleRing (𝓞 F) F) (borel _) (borel _) Prod.snd :=
    continuous_snd.borel_measurable
  show @MeasurableSet (Ad F) (borel (Ad F)) (_ ×ˢ _)
  rw [Set.prod_eq]
  exact @MeasurableSet.inter (Ad F) (borel _) _ _ (hf h1) (hs h2)

lemma measurableSet_blkDom : MeasurableSet (blkDom F n i) := by
  have e : blkDom F n i =
      ⋂ p : Blk n i, (fun x : Blk n i → Ad F => x p) ⁻¹' GroundTheory.Global.fundamentalSet F := by
    ext x
    simp [blkDom, Set.mem_pi]
  rw [e]
  exact MeasurableSet.iInter fun p =>
    (continuous_apply p).borel_measurable (measurableSet_fundamentalSet_borel F)

/-- gln's lattice in the block. -/
abbrev blkLattice : AddSubgroup (Blk n i → Ad F) :=
  AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F

/-- Alpöge's set is a fundamental domain of gln's lattice, as gln's `cusp` asks. -/
theorem isFundDom : IsAddFundamentalDomain (blkLattice F n i) (blkDom F n i) (blkHaar F n i) := by
  classical
  refine IsAddFundamentalDomain.mk' (measurableSet_blkDom F n i).nullMeasurableSet fun X => ?_
  choose k hk huniq using fun p => GroundTheory.Global.existsUnique_sub_mem_fundamentalSet F (X p)
  refine ⟨⟨fun p => algebraMap F (Ad F) (-k p), fun p _ => ⟨-k p, rfl⟩⟩, ?_, ?_⟩
  · intro p _
    change algebraMap F (Ad F) (-k p) + X p ∈ _
    rw [map_neg, neg_add_eq_sub]
    exact hk p
  · rintro ⟨y, hy⟩ hyX
    refine Subtype.ext (funext fun p => ?_)
    obtain ⟨ξ, hξ⟩ := hy p (Set.mem_univ p)
    have hp : y p + X p ∈ GroundTheory.Global.fundamentalSet F := hyX p (Set.mem_univ p)
    have hk' : -ξ = k p := huniq p (-ξ) (by
      show X p - algebraMap F (Ad F) (-ξ) ∈ _
      rw [map_neg, sub_neg_eq_add, add_comm]
      change y p + X p ∈ _ at hp
      rw [← hξ] at hp
      exact hp)
    change y p = algebraMap F (Ad F) (-k p)
    rw [← hk', neg_neg]
    exact hξ.symm

theorem blkHaar_dom_lt_top : blkHaar F n i (blkDom F n i) < ⊤ := by
  have hc : IsCompact (X := Blk n i → Ad F) (Set.univ.pi fun _ : Blk n i =>
      (closure (GroundTheory.Global.fundamentalSetInfinite F) ×ˢ
        (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) : Set (Ad F))) :=
    isCompact_univ_pi fun _ => (GroundTheory.Global.isCompact_closure_fundamentalSetInfinite F).prod
      (GroundTheory.Global.isCompact_integralFiniteAdeles F)
  haveI := isAddHaar_blkHaar F n i
  refine lt_of_le_of_lt (measure_mono ?_) (hc.measure_lt_top (μ := blkHaar F n i))
  intro X hX p _
  exact ⟨subset_closure (hX p (Set.mem_univ p)).1, (hX p (Set.mem_univ p)).2⟩

theorem blkHaar_dom_ne_zero : blkHaar F n i (blkDom F n i) ≠ 0 := by
  intro h0
  haveI := countable_numberField' F
  have hcov : (Set.univ : Set (Blk n i → Ad F)) ⊆ ⋃ k : Blk n i → F,
      (fun X => (fun p => algebraMap F (Ad F) (k p)) + X) ⁻¹' blkDom F n i := by
    intro X _
    choose k hk using fun p => (GroundTheory.Global.existsUnique_sub_mem_fundamentalSet F (X p)).exists
    refine Set.mem_iUnion.2 ⟨fun p => -k p, fun p _ => ?_⟩
    change algebraMap F (Ad F) (-k p) + X p ∈ _
    rw [map_neg, neg_add_eq_sub]
    exact hk p
  have hu : blkHaar F n i Set.univ = 0 :=
    measure_mono_null hcov (measure_iUnion_null fun k => by rw [measure_preimage_add]; exact h0)
  exact (isOpen_univ.measure_pos (blkHaar F n i) Set.univ_nonempty).ne' hu

end Block

/-! ## 3. The unipotent radical is gln's `uni` -/

section Unip

lemma blk_add {R : Type} [CommRing R] {i : ℕ} (X Y : Blk n i → R) :
    (blk (X + Y) : Matrix (Fin n) (Fin n) R) = blk X + blk Y := by
  ext a b
  simp only [blk, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

lemma uni_add {R : Type} [CommRing R] {i : ℕ} (X Y : Blk n i → R) :
    (uni (X + Y) : GL (Fin n) R) = uni X * uni Y := by
  refine Units.ext ?_
  change 1 + blk (X + Y) = (1 + blk X) * (1 + blk Y)
  rw [blk_add, add_mul, one_mul, mul_add, mul_one, blk_mul, add_zero]
  abel

lemma uni_comm {R : Type} [CommRing R] {i : ℕ} (X Y : Blk n i → R) :
    (uni X : GL (Fin n) R) * uni Y = uni Y * uni X := by
  rw [← uni_add, ← uni_add, add_comm]

lemma continuous_blk {i : ℕ} :
    Continuous (fun X : Blk n i → Ad F => (blk X : Matrix (Fin n) (Fin n) (Ad F))) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [blk, Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

lemma continuous_uni {i : ℕ} : Continuous (fun X : Blk n i → Ad F => (uni X : G F n)) :=
  Units.continuous_iff.2 ⟨continuous_const.add continuous_blk, continuous_const.sub continuous_blk⟩

variable (C)

/-- The block entries of an OpenAI matrix, read in gln's adeles. -/
def coord (l : ℕ) (y : MGL n (Adeles C)) : Blk n l → Ad F :=
  fun p => adeleEquiv C ((y : Matrix (Fin n) (Fin n) (Adeles C)) p.1.1 p.1.2)

/-- On OpenAI's unipotent radical of type `(l, r)`, `glEquiv` is gln's `uni` on the block `Blk n l`. -/
theorem glEquiv_of_mem (A : Atlas C n) (hA : A.Sound) {l r : ℕ} (h : l + r = n)
    {y : MGL n (Adeles C)} (hy : y ∈ A.unip l r h) : glEquiv C n y = uni (coord C l y) := by
  have hy' := (hA.unip l r h y).1 hy
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [glEquiv_apply]
  change _ = (1 + blk (coord C l y)) a b
  rw [Matrix.add_apply, Matrix.one_apply]
  simp only [blk, Matrix.of_apply]
  by_cases hab : a.val < l ∧ l ≤ b.val
  · rw [dif_pos hab, if_neg (by intro e; subst e; omega), zero_add]
    rfl
  · rw [dif_neg hab, add_zero, hy' a b (by omega)]
    split_ifs <;> simp

/-- gln's `uni` on the block `Blk n l` comes from OpenAI's unipotent radical of type `(l, r)`. -/
theorem symm_uni_mem (A : Atlas C n) (hA : A.Sound) {l r : ℕ} (h : l + r = n) (X : Blk n l → Ad F) :
    (glEquiv C n).symm (uni X) ∈ A.unip l r h := by
  refine (hA.unip l r h _).2 fun a b hab => ?_
  change (adeleEquiv C).symm ((1 + blk X : Matrix (Fin n) (Fin n) (Ad F)) a b) = _
  rw [Matrix.add_apply, Matrix.one_apply]
  simp only [blk, Matrix.of_apply]
  rw [dif_neg (by omega), add_zero]
  split_ifs <;> simp

/-- The radical has determinant one at every place. -/
lemma det_project_unip (A : Atlas C n) (hA : A.Sound) {l r : ℕ} (h : l + r = n)
    {u : MGL n (Adeles C)} (hu : u ∈ A.unip l r h) (v : Place F) :
    ((Atlas.projectMatrix C v u : MGL n (C.K v)) : Matrix (Fin n) (Fin n) (C.K v)).det = 1 := by
  have hu' := (hA.unip l r h u).1 hu
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    change (RestrictedProduct.evalRingHom _ v) ((u : Matrix (Fin n) (Fin n) (Adeles C)) a a) = 1
    rw [hu' a a (by omega), if_pos rfl, map_one]
  · intro a b hba
    have hba' : b.val < a.val := hba
    change (RestrictedProduct.evalRingHom _ v) ((u : Matrix (Fin n) (Fin n) (Adeles C)) a b) = 0
    rw [hu' a b (by omega), if_neg (fun e => by subst e; omega), map_zero]

/-- OpenAI's norm is constant along the radical. -/
theorem norm_unip_mul (A : Atlas C n) (hA : A.Sound) {l r : ℕ} (h : l + r = n)
    {u : MGL n (Adeles C)} (hu : u ∈ A.unip l r h) (g : MGL n (Adeles C)) :
    A.norm (u * g) = A.norm g := by
  rw [(hA.total (u * g)).2, (hA.total g).2]
  congr 1
  funext v
  simp only [Atlas.localNorm, map_mul, Units.val_mul, Matrix.det_mul, det_project_unip C A hA h hu v,
    one_mul]

end Unip

/-! ## 4. OpenAI's period measure is right invariant on left invariant functions -/

section Period

variable (A : Atlas C n) (hA : A.Sound) (l r : ℕ) (h : l + r = n)
include hA

lemma integral_right_invariant_real (f : A.unip l r h → ℝ) (hf : Continuous f) (B : ℝ)
    (hB : ∀ y, |f y| ≤ B)
    (hinv : ∀ x : A.unip l r h, x.val ∈ A.rational.range → ∀ y, f (x * y) = f y) (u : A.unip l r h) :
    ∫ y, f (y * u) ∂A.period l r h = ∫ y, f y ∂A.period l r h := by
  haveI := hA.borel
  haveI := hA.prob l r h
  have hint : ∀ g : A.unip l r h → ℝ, Continuous g → (∀ y, |g y| ≤ B) →
      Integrable g (A.period l r h) := fun g hg hgB =>
    Integrable.of_bound hg.aestronglyMeasurable B
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hgB y)
  have hfu : Continuous fun y => f (y * u) := hf.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint _ hfu fun y => hB _),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint f hf hB)]
  have e1 := hA.period l r h (fun y => ENNReal.ofReal (f y))
    (ENNReal.measurable_ofReal.comp hf.measurable) (fun x hx y => by simp only [hinv x hx y]) u
  have e2 := hA.period l r h (fun y => ENNReal.ofReal (-f y))
    (ENNReal.measurable_ofReal.comp hf.measurable.neg) (fun x hx y => by simp only [hinv x hx y]) u
  rw [e1, e2]

/-- `Sound.period`, for bounded continuous complex functions. -/
theorem integral_right_invariant (f : A.unip l r h → ℂ) (hf : Continuous f) (B : ℝ)
    (hB : ∀ y, ‖f y‖ ≤ B)
    (hinv : ∀ x : A.unip l r h, x.val ∈ A.rational.range → ∀ y, f (x * y) = f y) (u : A.unip l r h) :
    ∫ y, f (y * u) ∂A.period l r h = ∫ y, f y ∂A.period l r h := by
  haveI := hA.borel
  haveI := hA.prob l r h
  have hint : ∀ g : A.unip l r h → ℂ, Continuous g → (∀ y, ‖g y‖ ≤ B) →
      Integrable g (A.period l r h) := fun g hg hgB =>
    Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hgB)
  have hfu : Continuous fun y => f (y * u) := hf.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
  have hre := integral_right_invariant_real A hA l r h (fun y => RCLike.re (f y))
    (RCLike.continuous_re.comp hf) B (fun y => (RCLike.abs_re_le_norm _).trans (hB y))
    (fun x hx y => by simp only [hinv x hx y]) u
  have him := integral_right_invariant_real A hA l r h (fun y => RCLike.im (f y))
    (RCLike.continuous_im.comp hf) B (fun y => (RCLike.abs_im_le_norm _).trans (hB y))
    (fun x hx y => by simp only [hinv x hx y]) u
  rw [integral_re (hint _ hfu fun y => hB _), integral_re (hint f hf hB)] at hre
  rw [integral_im (hint _ hfu fun y => hB _), integral_im (hint f hf hB)] at him
  exact RCLike.ext hre him

end Period

/-! ## 5. gln's cusp forms are OpenAI's cusp forms -/

/-- **B4, the transfer of cuspidality.** For a gln cusp form `φ`, the integral of `g ↦ φ (glEquiv C n g)` over OpenAI's
unipotent radical of every type `(l, r)`, `0 < l`, `0 < r`, against OpenAI's `A.period`, vanishes at every `g`. -/
theorem period_integral_eq_zero (A : Atlas C n) (hA : A.Sound) {φ : G F n → ℂ} (hφ : IsCuspForm φ)
    (l r : ℕ) (h : l + r = n) (hl : 0 < l) (hr : 0 < r) (g : MGL n (Adeles C)) :
    ∫ u : A.unip l r h, φ (glEquiv C n (u.val * g)) ∂A.period l r h = 0 := by
  haveI := hA.borel
  haveI := hA.prob l r h
  haveI : SecondCountableTopology (MGL n (Adeles C)) := secondCountable_MGL C
  obtain ⟨B, hB⟩ := hφ.bdd
  have hD := isFundDom F n l
  have hDtop := blkHaar_dom_lt_top F n l
  have hD0 := blkHaar_dom_ne_zero F n l
  haveI : IsFiniteMeasure ((blkHaar F n l).restrict (blkDom F n l)) :=
    isFiniteMeasure_restrict.2 hDtop.ne
  let f : A.unip l r h → ℂ := fun y => φ (glEquiv C n (y.val * g))
  have hfc : Continuous f :=
    hφ.cont.comp ((glEquiv C n).continuous.comp (continuous_subtype_val.mul continuous_const))
  have hinv : ∀ x : A.unip l r h, x.val ∈ A.rational.range → ∀ y, f (x * y) = f y := by
    rintro x ⟨γ, hγ⟩ y
    simp only [f, Subgroup.coe_mul, mul_assoc]
    rw [map_mul (glEquiv C n), ← hγ, glEquiv_rational C A hA γ]
    exact hφ.inv γ _
  have hcusp : ∀ y : A.unip l r h,
      ∫ X in blkDom F n l, φ (uni X * glEquiv C n (y.val * g)) ∂blkHaar F n l = 0 := fun y =>
    hφ.cusp l hl (by omega) (blkHaar F n l) (blkDom F n l) hD _
  let H : A.unip l r h → (Blk n l → Ad F) → ℂ := fun y X => φ (uni X * glEquiv C n (y.val * g))
  have hHc : Continuous (Function.uncurry H) :=
    hφ.cont.comp ((continuous_uni.comp continuous_snd).mul ((glEquiv C n).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
  have hHi : Integrable (Function.uncurry H)
      ((A.period l r h).prod ((blkHaar F n l).restrict (blkDom F n l))) :=
    Integrable.of_bound hHc.aestronglyMeasurable B (Eventually.of_forall fun _ => hB _)
  have hswap := integral_integral_swap hHi
  have hL : ∫ y, ∫ X, H y X ∂((blkHaar F n l).restrict (blkDom F n l)) ∂A.period l r h = 0 := by
    simp only [H, hcusp, integral_zero]
  have hR : ∀ X, ∫ y, H y X ∂A.period l r h = ∫ y, f y ∂A.period l r h := fun X => by
    have hmem := symm_uni_mem C A hA h X
    rw [← integral_right_invariant A hA l r h f hfc B (fun y => hB _) hinv ⟨_, hmem⟩]
    congr 1
    funext y
    simp only [H, f, Subgroup.coe_mul, map_mul (glEquiv C n), glEquiv_of_mem C A hA h y.2,
      ContinuousMulEquiv.apply_symm_apply]
    rw [uni_comm, mul_assoc]
  rw [hL] at hswap
  simp only [hR] at hswap
  rw [integral_const, Complex.real_smul] at hswap
  have hne : ((blkHaar F n l).restrict (blkDom F n l)).real Set.univ ≠ 0 := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.2 ⟨hD0, hDtop.ne⟩
  exact (mul_eq_zero.1 hswap.symm).resolve_left (Complex.ofReal_ne_zero.2 hne)

/-- The same with OpenAI's twist by a power of the norm, which is constant along the radical. -/
theorem period_integral_twist_eq_zero (A : Atlas C n) (hA : A.Sound) {φ : G F n → ℂ}
    (hφ : IsCuspForm φ) (s : ℂ) (l r : ℕ) (h : l + r = n) (hl : 0 < l) (hr : 0 < r)
    (g : MGL n (Adeles C)) :
    ∫ u : A.unip l r h, (A.norm (u.val * g) : ℂ) ^ s * φ (glEquiv C n (u.val * g)) ∂A.period l r h = 0 := by
  have e : ∀ u : A.unip l r h, (A.norm (u.val * g) : ℂ) ^ s * φ (glEquiv C n (u.val * g)) =
      (A.norm g : ℂ) ^ s * φ (glEquiv C n (u.val * g)) := fun u => by
    rw [norm_unip_mul C A hA h u.2]
  simp_rw [e]
  rw [integral_const_mul, period_integral_eq_zero A hA hφ l r h hl hr g, mul_zero]

/-- **B4, OpenAI's `Cuspidal`.** A function on OpenAI's quotient whose lift is the transported gln cusp form, twisted by
any power of the norm, is `A.Cuspidal`. -/
theorem cuspidal_of_isCuspForm (A : Atlas C n) (hA : A.Sound) {φ : G F n → ℂ} (hφ : IsCuspForm φ)
    (s : ℂ) (f : A.Space → ℂ) (hf : ∀ g, f (A.project g) = (A.norm g : ℂ) ^ s * φ (glEquiv C n g)) :
    A.Cuspidal f := by
  intro l r h hl hr
  refine Eventually.of_forall fun g => ?_
  simp_rw [hf]
  exact period_integral_twist_eq_zero A hA hφ s l r h hl hr g

/-- Untwisted. -/
theorem cuspidal_of_isCuspForm' (A : Atlas C n) (hA : A.Sound) {φ : G F n → ℂ} (hφ : IsCuspForm φ)
    (f : A.Space → ℂ) (hf : ∀ g, f (A.project g) = φ (glEquiv C n g)) : A.Cuspidal f :=
  cuspidal_of_isCuspForm A hA hφ 0 f fun g => by rw [hf, Complex.cpow_zero, one_mul]

end RH.CuspBridge

#print axioms RH.CuspBridge.period_integral_eq_zero
#print axioms RH.CuspBridge.period_integral_twist_eq_zero
#print axioms RH.CuspBridge.cuspidal_of_isCuspForm
#print axioms RH.CuspBridge.cuspidal_of_isCuspForm'
#print axioms RH.CuspBridge.isFundDom
#print axioms RH.CuspBridge.integral_right_invariant
#print axioms RH.CuspBridge.norm_unip_mul
#print axioms RH.CuspBridge.glEquiv_of_mem
