import Vendor.Whole.Dec25.RootIILimit.BilliardSpeed
import Vendor.Whole.Dec25.RootIILimit.BilliardClassical
import Vendor.Whole.Dec25.RootIILimit.SliceCore
import Vendor.Whole.Dec25.RootIILimit.TimesLimit

/-!
# What stands between the tree and `RootIIRen`, and what it forces on the renormalisation

* `LatticeInputs`, `LatticeCore T`: the named properties of the Gowdy lattices that are left, after the modules `Times*`, `Causal*`, `Seed*`, `Slice*` and `Billiard*`. Against `GowdyCore'` (`Existence.lean`): `tests` is gone (bounded
  insertions, `SliceCore.lean`), `times` is replaced by the bound of the commutator `UniformSpeed` (`TimesEnergy.lean`), the four properties are asked along subsequences only, where they are equivalent to the
  clauses (`SliceSharp.lean`), and `ClassicalOfLimits`, which speaks of fields, by `LatticeClassical`, which speaks of the lattices.
* **`rootIIRen_of_latticeCore`**: `CircleExistence` and `LatticeCore` give `RootIIRen`. **Conditional**: neither is proved, and no instance of `LatticeInputs` is known.
* **`ceiling_of_limits`**: if along every sequence of lattices some further subsequence has a limit with the clauses, then `ħ Z ħ n ≤ K log² (n + 1)` for all large `n`. **`latticeCore_ceiling`**: so for every choice that meets
  `LatticeCore`. **`root_ceiling`**: and for every choice `f, Z, A, V` that proves `GowdyExistenceWith`, when its insertions have `Slope` uniformly in `n`. This is proved with nothing else assumed.

What the ceiling excludes is every renormalisation for which `billiards` is proved in the tree (`BilliardDecouple.lean`, `SeedFast.lean`). So `billiards` is open for every renormalisation that is left.

Used by name: `clauses_ceiling` (`BilliardSpeed.lean`), `classicalOfLimits_of_lattice` (`BilliardClassical.lean`), `rootIIRen_of_coreAlong`, `exists_field_all_along`, `CoreAlong'` (`SliceCore.lean`), `uniformTimes_of_speed`
(`TimesEnergy.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ} (T : WaveSystem ℕ)

/-! ## 1. The ceiling -/

/-- **If every sequence of lattices has a further subsequence with a limit with the clauses, the coupling factor is `O(log² n)`.** -/
theorem ceiling_of_limits (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
    {A : ℝ → ℕ → ℕ → Obs} (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v))
    (H : ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (gRen Z ħ) A V (p ∘ q) ∧ Q.Clauses) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ħ * Z ħ n ≤ K * Real.log ((n : ℝ) + 1) ^ 2 := by
  by_contra hc
  push Not at hc
  have h1 : ∀ k : ℕ, ∃ᶠ n : ℕ in atTop, ((k : ℝ) + 1) * Real.log ((n : ℝ) + 1) ^ 2 < ħ * Z ħ n := fun k => hc _ (by positivity)
  obtain ⟨p, hp, h2⟩ := extraction_forall_of_frequently h1
  obtain ⟨q, hq, Q, h3, h4⟩ := H p hp
  obtain ⟨K, hK, h5⟩ := clauses_ceiling T hL hV hA (hp.comp hq).tendsto_atTop h3 h4
  obtain ⟨n, a, b⟩ := (h5.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop K)).exists
  have h6 := h2 (q n)
  have h7 : (n : ℝ) ≤ q n := by exact_mod_cast hq.id_le n
  have h8 : K * Real.log ((p (q n) : ℝ) + 1) ^ 2 ≤ ((q n : ℝ) + 1) * Real.log ((p (q n) : ℝ) + 1) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith
  exact absurd (a.trans h8) (not_le.2 h6)

/-- **Every choice that proves the repaired statement, with insertions of a slope bounded in `n`, has a coupling factor `O(log² n)` at every `ħ`.** The hypothesis `H` is the last conjunct of `GowdyExistenceWith`. -/
theorem root_ceiling (hL : 0 < L) {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) (hA : ∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, Slope C (A ħ n v))
    (H : ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).Clauses ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          Decouples T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧ ClassicalLimit L f Q) {ħ : ℝ} (hħ : 0 < ħ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ħ * Z ħ n ≤ K * Real.log ((n : ℝ) + 1) ^ 2 :=
  ceiling_of_limits T hL (hV ħ hħ) (fun _ => hA ħ hħ) fun p hp => by
    obtain ⟨Q, h1, -⟩ := H p hp
    obtain ⟨q, hq, a, b, -⟩ := h1 ħ hħ
    exact ⟨q, hq, Q ħ, a, b⟩

/-! ## 2. What is left -/

variable (L) in
/-- The properties of the lattices at one `ħ` that are left. -/
structure LatticeInputs (g c : ℕ → ℝ → ℝ) (A : ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) : Prop where
  phase_zero : ∀ n, θ n 0 = 0
  speed : UniformSpeed L g c (fun _ => A) V (seed T g V θ)
  seeds : UniformSeeds (seed T g V θ)
  folium : OneFolium L (fun _ => A) V (seed T g V θ)
  equalTime : EqualTimeCyclic L (fun _ => A) V (seed T g V θ)
  four : FourSubseq T L g (fun _ => A) V
  billiards : UniformDecoupling T L g (fun _ => A) V ρ

/-- **What is left of the repaired statement**: observables, a renormalisation, bounded insertions with a slope bounded in `n`, and lattice evolutions with `LatticeInputs` and the classical limit of the lattices. -/
def LatticeCore : Prop := ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
  Separating f ∧ Renormalised' Z A f ∧ (∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, ‖(A ħ n v).1‖ ≤ C) ∧ (∀ ħ, 0 < ħ → ∀ v, ∃ C, ∀ n, Slope C (A ħ n v)) ∧
    (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧ (∀ ħ, 0 < ħ → ∃ θ, LatticeInputs L T (gRen Z ħ) (cCl ħ) (A ħ) (V ħ) (freeRate L Z ħ) θ) ∧
      ∀ r : ℝ → ℕ → ℕ, (∀ ħ, 0 < ħ → StrictMono (r ħ)) → LatticeClassical L T f Z A V r

variable {T}

theorem LatticeInputs.along (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : ∀ n, 0 < ħ * Z ħ n) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hB : ∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    (I : LatticeInputs L T (gRen Z ħ) (cCl ħ) A V ρ θ) : CoreAlong' T L (gRen Z ħ) (fun _ => A) V ρ θ where
  bounded _ := hB
  phase_zero := I.phase_zero
  times := uniformTimes_of_speed T (fun n => ⟨_, (gRen_data n (hn n) hL).1, (gRen_data n (hn n) hL).2.1⟩) (fun n => (gRen_data n (hn n) hL).2.2) hV
    (fun n σ => by rw [seed, LinearIsometryEquiv.norm_map, norm_latRef]) (fun n v => (hA v).imp fun _ h => h n) I.speed
  seeds := I.seeds
  folium := I.folium
  equalTime := I.equalTime
  four := I.four
  billiards := I.billiards

theorem LatticeCore.gowdyCoreAlong (H : LatticeCore T) : GowdyCoreAlong' T Renormalised' := fun L hL => by
  obtain ⟨f, Z, A, V, h1, h2, h3, h4, h5, h6, h7⟩ := H L hL
  refine ⟨f, Z, A, V, h1, h2, h2.Z_pos, h5, fun ħ hħ => ?_, classicalOfLimits_of_lattice h7⟩
  obtain ⟨θ, I⟩ := h6 ħ hħ
  exact ⟨θ, I.along hL (fun n => mul_pos hħ (h2.Z_pos ħ hħ n)) (h5 ħ hħ) (h3 ħ hħ) (h4 ħ hħ)⟩

/-- **`RootIIRen` from the circle at a constant coupling and the named properties of the Gowdy lattices.** Conditional on both. -/
theorem rootIIRen_of_latticeCore (H1 : ∀ T : WaveSystem ℕ, CircleExistence T) (H2 : ∀ T : WaveSystem ℕ, LatticeCore T) : RootIIRen :=
  rootIIRen_of_coreAlong H1 fun T => (H2 T).gowdyCoreAlong

/-- **What `LatticeInputs` forces on the coupling factor.** -/
theorem latticeCore_ceiling (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : ∀ n, 0 < ħ * Z ħ n) {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hB : ∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) (hA : ∀ v, ∃ C, ∀ n, Slope C (A n v)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    (I : LatticeInputs L T (gRen Z ħ) (cCl ħ) A V ρ θ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ħ * Z ħ n ≤ K * Real.log ((n : ℝ) + 1) ^ 2 :=
  ceiling_of_limits T hL hV (fun _ => hA) fun p hp => by
    obtain ⟨q, hq, Q, a, b, -⟩ := exists_field_all_along hL (laws_of_flow hV) (fun n => by
      have d := gRen_data n (hn n) hL
      exact flow_translation T d.1 d.2.1 d.2.2 (hV n)) (I.along hL hn hV hB hA) hp
    exact ⟨q, hq, Q, a, b⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.ceiling_of_limits
#print axioms RH.GravityLaw.RootIILimit.root_ceiling
#print axioms RH.GravityLaw.RootIILimit.rootIIRen_of_latticeCore
#print axioms RH.GravityLaw.RootIILimit.latticeCore_ceiling
