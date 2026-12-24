import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.Tactic

/-!
# Concrete lattice bricks, part 1: integrating out one link of `latticeHaar`

TASK-011 Stage 2a (seam `O-IR`, strong coupling) on the official objects of `StatementsV3`
(`lean/src/Statements.lean`): `LatticeConfig` (`:230`, links are pairs `(x, μ)` of a site and a
direction, there is no separate link type), `latticeHaar` (`:274`, a `Measure.pi` over sites of a
`Measure.pi` over `Fin 4` of `sunHaar N`). Nothing is redefined.

* `measurePreserving_update_pi`, `integral_pi_update`: for a finite product of probability
  measures, resampling one coordinate from its own law preserves the product measure
  (`(U, v) ↦ Function.update U i₀ v`), hence `∫ F = ∫ ∫ F (update U i₀ v) dμ_{i₀}(v)`.
* `uncurryEquiv`, `measurePreserving_uncurry`: `latticeHaar N L` is the flat product of
  `sunHaar N` over the links `LatticeSite L × Fin 4`.
* `linkUpdate U x μ V = Function.update U x (Function.update (U x) μ V)` (replace the single link
  `(x, μ)` by `V`), and `integral_linkUpdate`:
  `∫ F d(latticeHaar) = ∫ (∫ F (linkUpdate U x μ V) d(sunHaar N)(V)) d(latticeHaar)(U)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMIRBasin.ConcreteLink

open StatementsV3 MeasureTheory

/-! ## 1. Resampling one coordinate of a finite product of probability measures -/

theorem measurePreserving_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι) :
    MeasurePreserving (fun p : (∀ i, α i) × α i₀ => Function.update p.1 i₀ p.2)
      ((Measure.pi μ).prod (μ i₀)) (Measure.pi μ) := by
  have hm : Measurable (fun p : (∀ i, α i) × α i₀ => Function.update p.1 i₀ p.2) :=
    measurable_update'
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ i, α i) × α i₀ => Function.update p.1 i₀ p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i₀ Set.univ) ×ˢ s i₀ := by
    ext ⟨U, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h i₀⟩
      by_cases hi : i = i₀
      · subst hi
        simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h, hv⟩ i
      by_cases hi : i = i₀
      · subst hi
        simpa using hv
      · simpa [Function.update_of_ne hi] using h i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have e : (fun i => μ i (Function.update s i₀ Set.univ i)) =
      Function.update (fun i => μ i (s i)) i₀ 1 := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  rw [e, Finset.prod_update_of_mem (Finset.mem_univ _), one_mul,
    ← Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ i₀),
    Finset.sdiff_singleton_eq_erase, mul_comm]

theorem integral_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (∀ i, α i) → E)
    (hF : Integrable F (Measure.pi μ)) (i₀ : ι) :
    ∫ U, F U ∂(Measure.pi μ) =
      ∫ U, (∫ v, F (Function.update U i₀ v) ∂(μ i₀)) ∂(Measure.pi μ) := by
  have hΦ := measurePreserving_update_pi μ i₀
  have h1 : ∫ U, F U ∂(Measure.pi μ) =
      ∫ p, F (Function.update p.1 i₀ p.2) ∂((Measure.pi μ).prod (μ i₀)) := by
    have hm : AEStronglyMeasurable F (Measure.map
        (fun p : (∀ i, α i) × α i₀ => Function.update p.1 i₀ p.2) ((Measure.pi μ).prod (μ i₀))) := by
      rw [hΦ.map_eq]
      exact hF.aestronglyMeasurable
    rw [← integral_map hΦ.measurable.aemeasurable hm, hΦ.map_eq]
  rw [h1, integral_prod]
  exact hΦ.integrable_comp_of_integrable hF

/-! ## 2. `latticeHaar` is the flat product over links -/

/-- A link `(x, μ)`: the edge from site `x` to `x + e_μ`. -/
abbrev Link (L : ℕ) : Type := LatticeSite L × Fin 4

/-- The flat product of `sunHaar N` over all links. -/
def flatHaar (N L : ℕ) [NeZero L] : Measure (Link L → SUN N) :=
  Measure.pi fun _ : Link L => sunHaar N

instance (N L : ℕ) [NeZero L] : IsProbabilityMeasure (flatHaar N L) := by
  unfold flatHaar
  infer_instance

/-- `U ↦ Function.uncurry U`, `LatticeConfig N L ≃ᵐ (Link L → SUN N)`. -/
def uncurryEquiv (N L : ℕ) : LatticeConfig N L ≃ᵐ (Link L → SUN N) :=
  (MeasurableEquiv.curry (LatticeSite L) (Fin 4) (SUN N)).symm

theorem uncurryEquiv_apply (N L : ℕ) (U : LatticeConfig N L) :
    uncurryEquiv N L U = Function.uncurry U := rfl

theorem uncurryEquiv_symm_apply (N L : ℕ) (W : Link L → SUN N) :
    (uncurryEquiv N L).symm W = Function.curry W := rfl

theorem measurePreserving_uncurry (N L : ℕ) [NeZero L] :
    MeasurePreserving (uncurryEquiv N L) (latticeHaar N L) (flatHaar N L) := by
  refine ⟨(uncurryEquiv N L).measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [(uncurryEquiv N L).map_apply]
  have hpre : (uncurryEquiv N L) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x => Set.univ.pi (fun μ => s (x, μ))) := by
    ext U
    simp [uncurryEquiv_apply, Prod.forall]
  rw [hpre, latticeHaar, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-! ## 3. Replacing one link and integrating it out -/

/-- Replace the single link `(x, μ)` of `U` by `V`. -/
def linkUpdate {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ : Fin 4) (V : SUN N) :
    LatticeConfig N L :=
  Function.update U x (Function.update (U x) μ V)

@[simp] theorem linkUpdate_same {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L)
    (μ : Fin 4) (V : SUN N) : linkUpdate U x μ V x μ = V := by
  simp [linkUpdate]

theorem linkUpdate_of_ne {N L : ℕ} (U : LatticeConfig N L) {x y : LatticeSite L} {μ ν : Fin 4}
    (V : SUN N) (h : (y, ν) ≠ (x, μ)) : linkUpdate U x μ V y ν = U y ν := by
  by_cases hy : y = x
  · subst hy
    have hν : ν ≠ μ := fun hν => h (by rw [hν])
    simp [linkUpdate, Function.update_of_ne hν]
  · simp [linkUpdate, Function.update_of_ne hy]

theorem uncurry_linkUpdate {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ : Fin 4)
    (V : SUN N) :
    Function.uncurry (linkUpdate U x μ V) = Function.update (Function.uncurry U) (x, μ) V := by
  funext ⟨y, ν⟩
  by_cases h : (y, ν) = (x, μ)
  · rw [h, Function.update_self]
    simp
  · rw [Function.update_of_ne h]
    exact linkUpdate_of_ne U V h

theorem linkUpdate_eq_symm {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ : Fin 4)
    (V : SUN N) :
    linkUpdate U x μ V =
      (uncurryEquiv N L).symm (Function.update (uncurryEquiv N L U) (x, μ) V) := by
  rw [uncurryEquiv_apply, ← uncurry_linkUpdate, ← uncurryEquiv_apply,
    MeasurableEquiv.symm_apply_apply]

/-- **Integrating out one link.** For every link `(x, μ)` and integrable `F`,
`∫ F d(latticeHaar) = ∫ (∫ F (linkUpdate U x μ V) d(sunHaar N)(V)) d(latticeHaar)(U)`. -/
theorem integral_linkUpdate {N L : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : LatticeConfig N L → E) (hF : Integrable F (latticeHaar N L))
    (x : LatticeSite L) (μ : Fin 4) :
    ∫ U, F U ∂(latticeHaar N L) =
      ∫ U, (∫ V, F (linkUpdate U x μ V) ∂(sunHaar N)) ∂(latticeHaar N L) := by
  have he : MeasurePreserving (uncurryEquiv N L) (latticeHaar N L)
      (Measure.pi fun _ : Link L => sunHaar N) := measurePreserving_uncurry N L
  have hsymm := MeasurePreserving.symm (uncurryEquiv N L) he
  have hF' : Integrable (fun W => F ((uncurryEquiv N L).symm W))
      (Measure.pi fun _ : Link L => sunHaar N) :=
    hsymm.integrable_comp_of_integrable hF
  have h1 : ∫ U, F U ∂(latticeHaar N L) =
      ∫ W, F ((uncurryEquiv N L).symm W) ∂(Measure.pi fun _ : Link L => sunHaar N) := by
    rw [← he.integral_comp' (fun W => F ((uncurryEquiv N L).symm W))]
    simp
  rw [h1, integral_pi_update (fun _ : Link L => sunHaar N)
    (fun W => F ((uncurryEquiv N L).symm W)) hF' (x, μ)]
  rw [← he.integral_comp' (fun W => ∫ v, F ((uncurryEquiv N L).symm
    (Function.update W (x, μ) v)) ∂(sunHaar N))]
  simp_rw [← linkUpdate_eq_symm]

/-- Integrability of continuous functions on the compact configuration space. -/
theorem integrable_config_of_continuous {N L : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E]
    {F : LatticeConfig N L → E} (hF : Continuous F) : Integrable F (latticeHaar N L) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end YMIRBasin.ConcreteLink

/-! ## PORT: two statements the later modules of the project apply

-- PORT: `measurePreserving_pi_update` and `measurePreserving_linkUpdate` are applied by the December modules of the project
-- (R35, R36, Asterism) and are not in its snapshot of 2026-11-23, from which the rest of this file is taken unchanged.
-- Their statements are the ones those modules apply; the proofs were written in this tree.
-/

namespace YMIRBasin.ConcreteLink

open StatementsV3 MeasureTheory

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Overwriting coordinate `a` by an independent draw preserves a product probability measure. -/
theorem measurePreserving_pi_update (a : ι) :
    MeasurePreserving (fun q : (∀ i, α i) × α a => Function.update q.1 a q.2)
      ((Measure.pi μ).prod (μ a)) (Measure.pi μ) := by
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have he : (fun q : (∀ i, α i) × α a => Function.update q.1 a q.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s a Set.univ)) ×ˢ s a := by
    ext ⟨x, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h a⟩
      by_cases hi : i = a
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h, hv⟩ i
      by_cases hi : i = a
      · subst hi; simpa using hv
      · simpa [hi] using h i
  rw [he, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ a),
    Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

end Pi

variable {N L : ℕ} [NeZero L]

/-- Overwriting one link by an independent Haar draw preserves the product Haar law. -/
theorem measurePreserving_linkUpdate (x : LatticeSite L) (ρ : Fin 4) :
    MeasurePreserving (fun q : LatticeConfig N L × SUN N => linkUpdate q.1 x ρ q.2)
      ((latticeHaar N L).prod (sunHaar N)) (latticeHaar N L) := by
  let ms : Measure (Fin 4 → SUN N) := Measure.pi fun _ => sunHaar N
  have hin : MeasurePreserving (fun q : (Fin 4 → SUN N) × SUN N => Function.update q.1 ρ q.2)
      (ms.prod (sunHaar N)) ms := measurePreserving_pi_update (fun _ : Fin 4 => sunHaar N) ρ
  have hout : MeasurePreserving
      (fun q : LatticeConfig N L × (Fin 4 → SUN N) => Function.update q.1 x q.2)
      ((latticeHaar N L).prod ms) (latticeHaar N L) :=
    measurePreserving_pi_update (fun _ : LatticeSite L => ms) x
  have hA := hout.prod (MeasurePreserving.id (sunHaar N))
  have hB := hout.comp (((MeasurePreserving.id (latticeHaar N L)).prod hin).comp
    (measurePreserving_prodAssoc (latticeHaar N L) ms (sunHaar N)))
  have hm : Measurable (fun q : LatticeConfig N L × SUN N => linkUpdate q.1 x ρ q.2) := by
    have h1 : Measurable (fun q : LatticeConfig N L × SUN N => (q.1 x, q.2)) :=
      ((measurable_pi_apply x).comp measurable_fst).prodMk measurable_snd
    have h2 : Measurable (fun q : LatticeConfig N L × SUN N => Function.update (q.1 x) ρ q.2) :=
      hin.measurable.comp h1
    exact hout.measurable.comp (measurable_fst.prodMk h2)
  refine ⟨hm, ?_⟩
  rw [← hA.map_eq, Measure.map_map hm hA.measurable]
  refine Eq.trans (congrArg (fun F => Measure.map F _) ?_) hB.map_eq
  funext q
  simp [linkUpdate, MeasurableEquiv.prodAssoc]

end YMIRBasin.ConcreteLink
