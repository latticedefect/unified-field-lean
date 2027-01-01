import Vendor.Whole.Jan01.CuspBridge.Global

/-!
# The cusp bridge, part B4 (closure, first piece): OpenAI's period measure is the fundamental domain

Tom, 2027-01-01: "keep going" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4, cuspidality on the closure).

`Sound.period` says OpenAI's probability measure `A.period l r h` on the unipotent radical is invariant under right
translation, on functions invariant on the left under the rational points. Proved here, for every measurable
`q : A.unip l r h → ℝ≥0∞` with that left invariance, with no hypothesis (`period_lintegral`):

  `μ(D) · ∫⁻ q ∂(A.period l r h) = ∫⁻ X in D, q (uniU X) ∂μ`,

where `μ = blkHaar F n l`, `D = blkDom F n l` is Alpöge's fundamental domain of `F^{l×r}` in `𝔸^{l×r}` (`CuspTransfer.lean`,
`0 < μ D < ∞`), and `uniU X` is the unipotent matrix with block `X`. So on left invariant functions `A.period` is the normalised
Haar measure of the compact `D`. The argument: average `Sound.period` over `X ∈ D`, swap (Tonelli), and translate the
fundamental domain inside each inner integral (the radical is abelian; `translate_setLIntegral`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

/-- Translating inside a fundamental domain of the block lattice, for lattice-periodic functions. -/
lemma translate_setLIntegral (l : ℕ) (k : (Blk n l → Ad F) → ℝ≥0∞)
    (hk : ∀ (lam : blkLattice F n l) (X : Blk n l → Ad F), k ((lam : Blk n l → Ad F) + X) = k X)
    (Y : Blk n l → Ad F) :
    ∫⁻ X in blkDom F n l, k (Y + X) ∂blkHaar F n l = ∫⁻ X in blkDom F n l, k X ∂blkHaar F n l := by
  letI := instMeasurableSpaceForallBlkAd F n l
  haveI := borelSpace_blk F n l
  haveI := isAddHaar_blkHaar F n l
  haveI : Countable (blkLattice F n l) := by
    haveI := countable_numberField' F
    have hs : (blkLattice F n l : Set (Blk n l → Ad F)).Countable :=
      (Set.countable_range (fun k : Blk n l → F => fun p => algebraMap F (Ad F) (k p))).mono fun x hx => by
        choose k hk using fun p => hx p (Set.mem_univ p)
        exact ⟨k, funext hk⟩
    exact hs.to_subtype
  have hD := isFundDom F n l
  have hmp : MeasurePreserving (fun X : Blk n l → Ad F => Y + X) (blkHaar F n l) (blkHaar F n l) :=
    measurePreserving_add_left _ Y
  have hemb : MeasurableEmbedding (fun X : Blk n l → Ad F => Y + X) :=
    (MeasurableEquiv.addLeft Y).measurableEmbedding
  rw [hmp.setLIntegral_comp_emb hemb k, Set.image_add_left]
  have ht : IsAddFundamentalDomain (blkLattice F n l)
      ((fun Z : Blk n l → Ad F => -Y + Z) ⁻¹' blkDom F n l) (blkHaar F n l) :=
    hD.preimage_of_equiv (measurePreserving_add_left _ (-Y)).quasiMeasurePreserving
      (e := id) bijective_id fun g Z => by
        change -Y + ((g : Blk n l → Ad F) + Z) = (g : Blk n l → Ad F) + (-Y + Z)
        abel
  exact (ht.setLIntegral_eq hD k fun g X => hk g X)

variable (A : Atlas C n) (hA : A.Sound) (l r : ℕ) (h : l + r = n)

/-- The element of OpenAI's radical with block `X`. -/
def uniU (X : Blk n l → Ad F) : A.unip l r h := ⟨(glEquiv C n).symm (uni X), symm_uni_mem C A hA h X⟩

lemma continuous_uniU : Continuous (uniU A hA l r h) :=
  ((glEquiv C n).symm.continuous.comp continuous_uni).subtype_mk _

lemma uniU_add (X Y : Blk n l → Ad F) : uniU A hA l r h (X + Y) = uniU A hA l r h X * uniU A hA l r h Y :=
  Subtype.ext (by simp only [uniU, Subgroup.coe_mul, uni_add, map_mul])

lemma uniU_coord (u : A.unip l r h) : uniU A hA l r h (coord C l u.val) = u :=
  Subtype.ext (by
    change (glEquiv C n).symm (uni (coord C l u.val)) = u.val
    rw [← glEquiv_of_mem C A hA h u.2, ContinuousMulEquiv.symm_apply_apply])

lemma map_uni {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X : Blk n l → R) :
    Matrix.GeneralLinearGroup.map f (uni X : GL (Fin n) R) = uni (fun p => f (X p)) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  change f ((1 + blk X : Matrix (Fin n) (Fin n) R) a b) = (1 + blk fun p => f (X p) : Matrix (Fin n) (Fin n) S) a b
  simp only [Matrix.add_apply, Matrix.one_apply, blk, Matrix.of_apply]
  split_ifs <;> simp

lemma uniU_lattice (lam : blkLattice F n l) : (uniU A hA l r h (lam : Blk n l → Ad F)).val ∈ A.rational.range := by
  choose k hk using fun p => lam.2 p (Set.mem_univ p)
  refine ⟨uni k, ?_⟩
  change A.rational (uni k) = (glEquiv C n).symm (uni (lam : Blk n l → Ad F))
  apply (glEquiv C n).injective
  rw [ContinuousMulEquiv.apply_symm_apply, glEquiv_rational C A hA, map_uni]
  congr 1
  funext p
  exact hk p

/-- **OpenAI's period measure is the normalised Haar measure of the fundamental domain, on left invariant functions.** -/
theorem period_lintegral (q : A.unip l r h → ℝ≥0∞) (hq : Measurable q)
    (hinv : ∀ x : A.unip l r h, x.val ∈ A.rational.range → ∀ y, q (x * y) = q y) :
    blkHaar F n l (blkDom F n l) * ∫⁻ u, q u ∂A.period l r h =
      ∫⁻ X in blkDom F n l, q (uniU A hA l r h X) ∂blkHaar F n l := by
  haveI := hA.borel
  haveI := hA.prob l r h
  haveI : SecondCountableTopology (MGL n (Adeles C)) := secondCountable_MGL C
  letI := instMeasurableSpaceForallBlkAd F n l
  haveI := borelSpace_blk F n l
  have hU : Continuous (uniU A hA l r h) := continuous_uniU A hA l r h
  -- `Sound.period`, averaged over `D`
  have h1 : ∀ X, ∫⁻ y, q (y * uniU A hA l r h X) ∂A.period l r h = ∫⁻ u, q u ∂A.period l r h :=
    fun X => hA.period l r h q hq hinv _
  have hL : blkHaar F n l (blkDom F n l) * ∫⁻ u, q u ∂A.period l r h =
      ∫⁻ X in blkDom F n l, ∫⁻ y, q (y * uniU A hA l r h X) ∂A.period l r h ∂blkHaar F n l := by
    simp only [h1]
    rw [setLIntegral_const, mul_comm]
  have hmeas : Measurable (Function.uncurry fun (X : Blk n l → Ad F) (y : A.unip l r h) => q (y * uniU A hA l r h X)) :=
    hq.comp (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp (hU.comp continuous_fst)))
      (fun p : (Blk n l → Ad F) × A.unip l r h => (p.2 * uniU A hA l r h p.1).2)).measurable
  rw [hL, lintegral_lintegral_swap hmeas.aemeasurable]
  -- translate the fundamental domain
  have hk : ∀ y : A.unip l r h,
      ∫⁻ X in blkDom F n l, q (y * uniU A hA l r h X) ∂blkHaar F n l =
        ∫⁻ X in blkDom F n l, q (uniU A hA l r h X) ∂blkHaar F n l := by
    intro y
    have e : ∀ X, q (y * uniU A hA l r h X) = q (uniU A hA l r h (coord C l y.val + X)) := fun X => by
      rw [uniU_add, uniU_coord]
    simp_rw [e]
    refine translate_setLIntegral l (fun X => q (uniU A hA l r h X)) (fun lam X => ?_) _
    change q (uniU A hA l r h ((lam : Blk n l → Ad F) + X)) = q (uniU A hA l r h X)
    rw [uniU_add]
    exact hinv _ (uniU_lattice A hA l r h lam) _
  simp_rw [hk]
  rw [lintegral_const, measure_univ, mul_one]

end RH.CuspBridge

#print axioms RH.CuspBridge.translate_setLIntegral
#print axioms RH.CuspBridge.period_lintegral
