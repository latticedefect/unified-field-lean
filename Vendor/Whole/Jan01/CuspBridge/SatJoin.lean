import Vendor.Whole.Jan01.CuspBridge.Satake
import Vendor.Whole.Jan01.CuspBridge.IrredGen
import Vendor.Whole.Jan01.CuspBridge.LFactorTate
import Vendor.Whole.Jan01.CuspBridge.WaveVector

/-!
# Cusp bridge, part B5 (the join): gln's `Sat` gives OpenAI's `SatakeMatch`

Tom, 2027-01-01: "keep going". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

For a number field `F`, `C : Completions F`, gln `π : CuspidalRep F`, `A : Atlas C π.n` with `A.Sound`, a form `φ ∈ π.forms`
and a finite place `v` with gln's `Sat v φ a`:

* `gen_ne_zero`: the vector `gen φ ∈ L²(A.space)` is nonzero. `ff φ` is continuous and nonzero, so `{ff φ ≠ 0}` is a nonempty open
  set; if it were null, its `G`-translates (null by `Sound.invariant`) would cover `A.Space`, and a countable subcover
  (second countability, `secondCountable_MGL`) would make `A.space = 0`, against `Sound.nonzero`.
* `genX_fixed`: `gen φ` is fixed by `A.single v (A.K v)`, from `rho0_gen`, `glEquiv_single`, `map_K_eq` and the invariance clause
  of `Sat`.
* `genX_cells`: the cell sums on `gen φ` are `(√q)^{r(n−r)} e_r(a) gen φ`. The cell sum of translates is `genL` of gln's
  `hecke` (`cells_eq_gln_hecke`, with a uniformizer of `C.K v` transported from gln's `exists_unif` by `finEquiv`), then the
  eigen clause of `Sat` and `eigenvalue_normalisation`.
* **`satakeMatch_of_sat`** (main): `A.SatakeMatch (globalRep π A hA) v a`, for every `C` and every `A` with `A.Sound`.
* **`wave_satakeMatch`**: for a billiard wave, the `σ` of `wave_vector` has `A.SatakeMatch (globalRep σ A hA) v (wavePhases lam v)`
  at every finite `v`, for every `C` and `A` with `A.Sound`. It rests on the named statements `EigenformRepresentationVector` and
  `RepresentationRamanujan` of constantterm/gln, as `wave_vector` does.

The twist needs no correction: `rho0` divides by the same `‖g‖^{it}` that `twist` multiplies by (`rho0_gen`), so OpenAI's
Satake parameters are gln's `a`. No `sorry`, no `axiom`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.SatJoin

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open RH.CuspBridge

variable {F : Type} [Field F] [NumberField F] {C : Completions F}

section

variable (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound)

theorem gen_congr {φ ψ : G F π.n → ℂ} (h : ψ = φ) (hψ : ψ ∈ π.vectors) (hφ : φ ∈ π.vectors) :
    gen π A hA ψ hψ = gen π A hA φ hφ := by
  subst h; rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- **The vector of a gln form is nonzero in `L²(A.space)`.** -/
theorem gen_ne_zero {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : gen π A hA φ hφ ≠ 0 := by
  intro h0
  have hB := hA.quotientBorel
  haveI : OpensMeasurableSpace A.Space := @BorelSpace.opensMeasurable _ _ _ hB
  haveI : SecondCountableTopology (MGL π.n (Adeles C)) := secondCountable_MGL C
  have hae : ff π A hA φ hφ =ᵐ[A.space] 0 := by
    have h1 := (memLp_ff (hA := hA) hφ).coeFn_toLp
    have h2 : ((gen π A hA φ hφ : Lp ℂ 2 A.space) : A.Space → ℂ) =ᵐ[A.space] 0 := by
      rw [h0]; exact Lp.coeFn_zero _ _ _
    exact h1.symm.trans h2
  let Z : Set A.Space := {x | ff π A hA φ hφ x ≠ 0}
  have hZo : IsOpen Z := isOpen_ne_fun (continuous_ff hφ) continuous_const
  have hZ0 : A.space Z = 0 := by
    have := ae_iff.1 hae
    simpa [Z] using this
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact (isCuspForm_of_mem π hφ).ne (funext h)
  let k := (glEquiv C π.n).symm g₀
  have hk : A.project k ∈ Z := by
    show ff π A hA φ hφ (A.project k) ≠ 0
    rw [ff_project, twist]
    have : glEquiv C π.n k = g₀ := (glEquiv C π.n).apply_symm_apply g₀
    rw [this]
    exact mul_ne_zero (cpow_I_mul_ne_zero (anorm_pos A hA k) _) hg₀
  let U : MGL π.n (Adeles C) → Set A.Space := fun g => (fun x => g⁻¹ • x) ⁻¹' Z
  have hUo : ∀ g, IsOpen (U g) := fun g => hZo.preimage (continuous_const_smul g⁻¹)
  have hUnull : ∀ g, A.space (U g) = 0 := fun g => by
    rw [(hA.invariant g⁻¹).measure_preimage hZo.measurableSet.nullMeasurableSet, hZ0]
  have hcover : (⋃ g, U g) = univ := by
    apply eq_univ_of_forall
    intro x
    induction x using QuotientGroup.induction_on with
    | H h =>
      rw [mem_iUnion]
      refine ⟨h * k, ?_⟩
      show ((h * k)⁻¹ • (h : A.Space)) ∈ Z
      have e : ((h * k)⁻¹ • (h : A.Space)) = A.project k := by
        show (QuotientGroup.mk ((h * k)⁻¹ * h) : A.Space) = QuotientGroup.mk k⁻¹
        congr 1; group
      rw [e]; exact hk
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have huniv : A.space univ = 0 := by
    rw [← hcover, ← hTU]
    exact (measure_biUnion_null_iff hT).2 fun g _ => hUnull g
  exact hA.nonzero (Measure.measure_univ_eq_zero.1 huniv)

/-- The vector `gen φ` in OpenAI's representation. -/
def genX {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) : globalRep π A hA :=
  ⟨gen π A hA φ hφ, span_le_space π A hA (gen_mem_span π A hA hφ)⟩

/-- **`gen φ` is fixed by `A.single v (A.K v)`.** -/
theorem genX_fixed {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) {v : OAI.NumberTheory.Langlands.FinPlace F} {a : Multiset ℂ} (hS : Sat v φ a) :
    ∀ k ∈ A.K v, (globalRep π A hA).ρ (A.single v k) (genX π A hA hφ) = genX π A hA hφ := by
  intro k hk
  apply Subtype.ext
  change rho0 A hA (tw π A hA) (A.single v k) (gen π A hA φ hφ) = gen π A hA φ hφ
  rw [rho0_gen π A hA hφ]
  apply gen_congr
  funext g
  rw [glEquiv_single C A hA v k]
  have hmem : locMap C v k ∈ KO v π.n := by
    rw [← map_K_eq C A hA v]; exact Subgroup.mem_map_of_mem _ hk
  exact hS.2.1 _ hmem g

theorem one_lt_q (v : OAI.NumberTheory.Langlands.FinPlace F) : 1 < q v := by
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by omega
  show (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ)
  exact_mod_cast h2

/-- A uniformizer of `C.K v`, transported from gln's. -/
theorem exists_isUnif (v : OAI.NumberTheory.Langlands.FinPlace F) :
    ∃ ϖ : (C.K v.toPlace)ˣ, IsUnif ϖ ∧ Unif v (Units.map (finEquiv C v : C.K v.toPlace →* v.adicCompletion F) ϖ) := by
  obtain ⟨ϖ', hϖ'⟩ := LFactor.exists_unif v
  set e := finEquiv C v
  let ϖ : (C.K v.toPlace)ˣ := Units.map (e.symm : v.adicCompletion F →* C.K v.toPlace) ϖ'
  have heϖ : Units.map (e : C.K v.toPlace →* v.adicCompletion F) ϖ = ϖ' :=
    Units.ext (e.apply_symm_apply _)
  have hq := one_lt_q v
  have hc := expo_pos C v
  have hn' : ‖(ϖ' : v.adicCompletion F)‖ = (q v)⁻¹ := LFactor.norm_unif v hϖ'
  have hϖn : ‖((ϖ : (C.K v.toPlace)ˣ) : C.K v.toPlace)‖ = ‖(ϖ' : v.adicCompletion F)‖ ^ expo C v := by
    rw [norm_finEquiv C v]
    congr 2
    exact e.apply_symm_apply _
  have hqinv : (q v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hdisc : ∀ z : v.adicCompletion F, ‖z‖ < 1 → ‖z‖ ≤ (q v)⁻¹ := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]; exact (inv_pos.2 (by linarith)).le
    obtain ⟨k, hk⟩ := LFactor.norm_eq_zpow v hz0
    rw [hk] at hz ⊢
    have hk0 : k ≤ -1 := by
      by_contra hk1
      push_neg at hk1
      have : 1 ≤ q v ^ k := one_le_zpow₀ hq.le (by omega)
      linarith
    calc q v ^ k ≤ q v ^ (-1 : ℤ) := zpow_le_zpow_right₀ hq.le hk0
      _ = (q v)⁻¹ := zpow_neg_one _
  refine ⟨ϖ, ⟨?_, fun y hy => ?_⟩, by rw [heϖ]; exact hϖ'⟩
  · rw [hϖn, hn']
    exact Real.rpow_lt_one (inv_nonneg.2 (by linarith)) hqinv hc
  · rw [norm_finEquiv C v] at hy ⊢
    rw [hϖn, hn']
    have hey : ‖e y‖ < 1 := by
      by_contra hge
      push_neg at hge
      have := Real.one_le_rpow hge hc.le
      linarith
    exact Real.rpow_le_rpow (norm_nonneg _) (hdisc _ hey) hc.le

/-- **The cell sums on `gen φ`.** -/
theorem genX_cells {φ : G F π.n → ℂ} (hφ : φ ∈ π.vectors) {v : OAI.NumberTheory.Langlands.FinPlace F} {a : Multiset ℂ} (hS : Sat v φ a)
    {r : ℕ} (hr : r ≤ π.n) :
    ∑ W : Satake.Cell π.n (C.K v.toPlace) r, (globalRep π A hA).ρ (A.single v W.rep) (genX π A hA hφ) =
      ((Real.sqrt v.q : ℂ) ^ (r * (π.n - r)) * a.esymm r) • genX π A hA hφ := by
  obtain ⟨ϖ, hϖ, hU⟩ := exists_isUnif (C := C) v
  set c : ℂ := (Real.sqrt v.q : ℂ) ^ (r * (π.n - r)) * a.esymm r with hcdef
  have heig : ∀ g, ∑ W : Satake.Cell π.n (C.K v.toPlace) r,
      φ (g * finitePlaceEmbedding v (locMap C v W.rep)) = c * φ g := by
    intro g
    have h1 := cells_eq_gln_hecke v (finEquiv C v) (fun x => mem_ring_iff C v x) hr ϖ hϖ φ hS.2.1 g
    rw [hS.2.2 _ hU r hr g, ← eigenvalue_normalisation] at h1
    exact h1
  apply (incl π A hA).injective
  rw [map_sum, map_smul]
  change ∑ W : Satake.Cell π.n (C.K v.toPlace) r,
      rho0 A hA (tw π A hA) (A.single v W.rep) (gen π A hA φ hφ) = c • gen π A hA φ hφ
  simp_rw [rho0_gen π A hA hφ]
  let Ψ : Satake.Cell π.n (C.K v.toPlace) r → Irred.TI A (tw π A hA) := fun W =>
    ⟨fun k => φ (k * glEquiv C π.n (A.single v W.rep)), Irred.mem_TI π A hA (translate_mem π hφ _)⟩
  have h1 : ∑ W : Satake.Cell π.n (C.K v.toPlace) r,
      gen π A hA (fun k => φ (k * glEquiv C π.n (A.single v W.rep))) (translate_mem π hφ _) =
        Irred.genL A hA (tw π A hA) (∑ W, Ψ W) := by
    rw [map_sum]; rfl
  have h2 : (∑ W, Ψ W) = c • (⟨φ, Irred.mem_TI π A hA hφ⟩ : Irred.TI A (tw π A hA)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_smul]
    funext g
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← heig g]
    refine Finset.sum_congr rfl fun W _ => ?_
    show φ (g * glEquiv C π.n (A.single v W.rep)) = _
    rw [glEquiv_single C A hA v]
  rw [h1, h2, map_smul]
  rfl

/-- **(3) gln's `Sat` gives OpenAI's `SatakeMatch`.** For `φ ∈ π.forms` with `Sat v φ a` at a finite place `v`:
`A.SatakeMatch (globalRep π A hA) v a`, for every `C` and every `A` with `A.Sound`. -/
theorem satakeMatch_of_sat {φ : G F π.n → ℂ} (hφ : φ ∈ π.forms) (v : OAI.NumberTheory.Langlands.FinPlace F) {a : Multiset ℂ}
    (hS : Sat v φ a) : A.SatakeMatch (globalRep π A hA) v a :=
  satakeMatch_of_cells A hA (globalRep π A hA) (globalRep_unitary π A hA) v (genX π A hA hφ.1)
    (genX_fixed π A hA hφ.1 hS)
    (fun h => gen_ne_zero π A hA hφ.1 (by have h' := congrArg Subtype.val h; exact h'))
    a hS.1 fun r hr => genX_cells π A hA hφ.1 hS hr

end

open RH.GLnGalois RH.BilliardBound RH.PrimeLayer in
/-- **The billiard's waves: OpenAI's `SatakeMatch` at every finite place, with the wave's phases.** -/
theorem wave_satakeMatch (hR : EigenformRepresentationVector) (hT : RepresentationRamanujan) {ψ : ℂ → ℂ} {s : ℂ}
    {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ σ : CuspidalRep ℚ, σ.n = 2 ∧ σ.roots = wavePhases lam ∧
      ∀ (C : Completions ℚ) (A : Atlas C σ.n) (hA : A.Sound) (v : OAI.NumberTheory.Langlands.FinPlace ℚ),
        A.SatakeMatch (globalRep σ A hA) v (wavePhases lam v) := by
  obtain ⟨σ, hn, hroots, -, φ', hφ', hsat⟩ := wave_vector hR hT h
  exact ⟨σ, hn, hroots, fun C A hA v => satakeMatch_of_sat σ A hA hφ' v (hsat v)⟩

end RH.CuspBridge.SatJoin

#print axioms RH.CuspBridge.SatJoin.gen_ne_zero
#print axioms RH.CuspBridge.SatJoin.genX_fixed
#print axioms RH.CuspBridge.SatJoin.exists_isUnif
#print axioms RH.CuspBridge.SatJoin.genX_cells
#print axioms RH.CuspBridge.SatJoin.satakeMatch_of_sat
#print axioms RH.CuspBridge.SatJoin.wave_satakeMatch
