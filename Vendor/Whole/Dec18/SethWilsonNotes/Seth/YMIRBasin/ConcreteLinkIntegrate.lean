import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements

/-!
# Resampling one link of the product Haar law

PORT: rebuilt here. Seth Wilson's `YMIRBasin/ConcreteLinkIntegrate.lean` is not on disk; the names and
statements below are the ones the `AsterismR35*` modules apply, and the proofs were written for this tree.

Replacing one coordinate of a product probability measure by an independent draw leaves the integral of
every integrable function unchanged; the same for one link of a four-dimensional lattice configuration.
The one-link comparison of the Wilson law (`R35.wilson_link_upper`) integrates over a link this way.
-/

set_option autoImplicit false

noncomputable section

namespace YMIRBasin.ConcreteLink

open MeasureTheory StatementsV3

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

/-- The integral over a product probability measure, with coordinate `a` drawn again. -/
theorem integral_pi_update (f : (∀ i, α i) → ℝ) (hf : Integrable f (Measure.pi μ)) (a : ι) :
    (∫ x, f x ∂(Measure.pi μ)) =
      ∫ x, ∫ v, f (Function.update x a v) ∂(μ a) ∂(Measure.pi μ) := by
  have h := measurePreserving_pi_update μ a
  have hi := h.integrable_comp_of_integrable hf
  have hm := integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [h.map_eq] at hm
  exact hm.trans (integral_prod _ hi)

end Pi

variable {N L : ℕ}

/-- The configuration `U` with the link `(x, ρ)` replaced by `g`. -/
def linkUpdate (U : LatticeConfig N L) (x : LatticeSite L) (ρ : Fin 4) (g : SUN N) :
    LatticeConfig N L :=
  Function.update U x (Function.update (U x) ρ g)

theorem linkUpdate_same (U : LatticeConfig N L) (x : LatticeSite L) (ρ : Fin 4) (g : SUN N) :
    linkUpdate U x ρ g x ρ = g := by
  simp [linkUpdate]

theorem linkUpdate_of_ne (U : LatticeConfig N L) {x y : LatticeSite L} {ρ ν : Fin 4} (g : SUN N)
    (h : (y, ν) ≠ (x, ρ)) : linkUpdate U x ρ g y ν = U y ν := by
  unfold linkUpdate
  by_cases hy : y = x
  · subst hy
    have hν : ν ≠ ρ := fun e => h (by rw [e])
    simp [hν]
  · simp [hy]

variable [NeZero L]

/-- Every continuous real function of the configuration is integrable for product Haar. -/
theorem integrable_config_of_continuous {f : LatticeConfig N L → ℝ} (hf : Continuous f) :
    Integrable f (latticeHaar N L) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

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
    unfold linkUpdate
    exact measurable_update'.comp (measurable_fst.prodMk
      (measurable_update'.comp (((measurable_pi_apply x).comp measurable_fst).prodMk measurable_snd)))
  refine ⟨hm, ?_⟩
  rw [← hA.map_eq, Measure.map_map hm hA.measurable]
  refine Eq.trans (congrArg (fun F => Measure.map F _) ?_) hB.map_eq
  funext q
  simp [linkUpdate, MeasurableEquiv.prodAssoc]

/-- The product Haar integral with the link `(x, ρ)` drawn again. -/
theorem integral_linkUpdate (f : LatticeConfig N L → ℝ) (hf : Integrable f (latticeHaar N L))
    (x : LatticeSite L) (ρ : Fin 4) :
    (∫ U, f U ∂(latticeHaar N L)) =
      ∫ U, ∫ g, f (linkUpdate U x ρ g) ∂(sunHaar N) ∂(latticeHaar N L) := by
  have h := measurePreserving_linkUpdate (N := N) x ρ
  have hi := h.integrable_comp_of_integrable hf
  have hm := integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [h.map_eq] at hm
  exact hm.trans (integral_prod _ hi)

end YMIRBasin.ConcreteLink
