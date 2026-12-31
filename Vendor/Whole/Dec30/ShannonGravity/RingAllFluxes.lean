import Vendor.Whole.Dec30.ShannonGravity.RingQuantum
import Vendor.Whole.Dec24.GravityLaw.WallCrossing

/-!
# The ring over all fluxes: turns appear and vanish

Tom, 2026-12-30: "Build the ring that sums over all fluxes, so turns can appear and vanish"; while it was built: "its gravitation waves", "its is tiny and only when we get to a real blackhole the
fronbiues chain collaposes to maxmium flat", "no it goes to Phi^214".

`RingQuantum.lean` has one quantum ring for each flux, and there the flux cannot change. Here all the fluxes are one system.

**What can change a flux.** Every relabelling of the torus is a product of the three mirrors of the table (`swaps_generate`). So a link may gain or lose one mirror, taken in the copy of the table where the point
at its end is: `turnAt i z` is the mirror `i` of the copy that holds `z`. This does not depend on how the shapes are labelled (`turnAt_smul`, `coupling_relabel`).
* **`half_mirrors`**: one turn of the half loop is each of the three mirrors once.
* **`wave_keeps_flux`**: a gravitational wave does not do it. A ring that moves continuously keeps its flux, as long as it does not lie wholly on the walls. So the change is put in here as a term of its own.

**The theory.** `K n`: a state for each flux, with the squares of the norms summed. `hop κ`: the energy `κ` of the change, `(κ/2) ∑_i ∑_g ∫ |Ψ_g(y) − Ψ_{s g}(y)|²`, `s` the mirror `i` at the first point; it is
bounded and not negative.
* **`ringT`**, **`ringT_isSelfAdjoint`**: the Hamiltonian; **`ringT_core`**: on a smooth state with one flux it is the Hamiltonian of that ring plus the change.
* **`hop_out`**: the change takes a state with the flux `g` to the flux `s g`, with amplitude `−κ` at least. **`nothing_kept`**: no set of fluxes is kept but none and all.
* **`collapse`**: the turns do not have to come off one by one. The golden line meets the wall `Re z = ½` head-on, and that one mirror runs the winding backwards (**`mirror_reverses`**). A ring with `r` turns at the least
  it can cost, with its first point on that wall, takes the mirror at no cost to the springs, and then some shape brings it to `0` (**`one_mirror`**, **`change_free`**), whatever `r` is.
* **`turn_down`**: the slow way, from `r + 1` turns to `r` in three changes. **`flat_end`**: at the foot, the golden hole of rung `0` is the hole at full spin: its two horizons are one.
  **`chain_ratio`**: at `r` turns the ratio of the areas is `φ^(2r)`, so the chain runs from `1` to `φ^214` at 107 turns.

**How often.** `P d` is the probability of a flux that moves every shape by at least `d`.
* **`turns_bound`**: in a state of energy `E`, `ε (d²/N) · P d ≤ E − N/4`.
* **`groundT_le`**, **`groundT_ge`**: the lowest energy is at least the least of the rings' lowest energies and at most `3κ` above each. **`groundT_over`**: over `ε` it tends to `0`.
* **`turns_rare`**: at a fixed `κ`, in the states within a fixed energy of the lowest, the probability of any flux that cannot be let go of tends to `0` as the springs get stiff.

**What it teaches.** The turns stand or fall together. However many there are, one mirror at the right wall takes them all, and the springs do not resist it. So nothing protects them but the price `κ` of the change, and
stiff springs make them rare. The chain of the golden rungs goes from `φ^(2r)` to flat in one step, or down rung by rung by the slow way.

**Used by name.** `swaps_generate`, `swaps_sq`, `chi_swaps` (the mirrors), `eq_one_of_mem_tile` (a copy of the table is met once), `op`, `op_isSelfAdjoint` (`ManyPoints/FormOperator`), Mathlib's
`OrthogonalFamily.linearIsometry`, `MeasurePreserving.skew_product`; `half_loop_cost`, `cost_ge` (`RingFlux`).

**Triviality check.** `turns_bound` is Markov's inequality on the energy, and `turns_rare` follows with the lowest energy of the ring without flux. `nothing_kept` is that three mirrors generate the group. What was
not there: a Hamiltonian in which the flux moves, and that a turn is three mirrors and no wave moves it.

What is not here: a reason for the term `hop κ` or a value for `κ`: it is put in by hand, and the wave equation does not give it (`wave_keeps_flux`). `RingNeighbours.lean` does without it: there each
spring takes the nearest image of its neighbour, and no turn is left. The common relabellings are symmetries and are not divided out.
`collapse` is about
the springs: that one change is allowed and that the least energy after it is `0`, not a motion in time. That a hole in nature reaches the flat end is not claimed: `flat_end` is the hole at full spin.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.FluxSum

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.UnfoldedLattice RH.FluxQuantum RH.RingFlux
open RH.GravityLaw.WallCrossing (halfW unitW chi_swaps swaps_sq swaps_generate shearZ swapZ rho_swapZ)
open RH.GravityLaw.HoleLimit (reflW)
open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

variable {n : ℕ}

local instance : MeasurableSpace W := ⊤
local instance : DiscreteMeasurableSpace W := ⟨fun _ => trivial⟩
local instance : DecidableEq W := Classical.decEq _

/-! ## 1. The mirrors -/

/-- **The three mirrors of the table**: `Re z = 0`, `Re z = ½`, `|z| = 1`. -/
def mir : Fin 3 → W := ![reflW, halfW, unitW]

theorem mir_sq (i : Fin 3) : mir i * mir i = 1 := by
  fin_cases i
  exacts [swaps_sq.1, swaps_sq.2.1, swaps_sq.2.2]

theorem chi_mir (i : Fin 3) : chi (mir i) = -1 := by
  fin_cases i
  exacts [chi_swaps.1, chi_swaps.2.1, chi_swaps.2.2]

theorem mir_ne (i : Fin 3) : mir i ≠ 1 := fun h => by
  have := chi_mir i
  rw [h, chi_one] at this
  norm_num at this

/-- **One turn of the half loop is each of the three mirrors once.** -/
theorem half_mirrors : half = mir 1 * (mir 0 * mir 2) := by
  refine Subtype.ext ?_
  show rho (shearZ 1 * swapZ) = rho (RH.GravityLaw.BianchiNine.glZ ModularGroup.T * JZ) * (rho JZ * rho (RH.GravityLaw.BianchiNine.glZ ModularGroup.S * JZ))
  rw [← map_mul, ← map_mul, ← rho_neg (shearZ 1 * swapZ)]
  congr 1
  refine Units.ext ?_
  decide

/-! ## 2. The mirrors at a point -/

open Classical in
/-- The relabelling that brings a shape into the open table (`1` for the shapes on a wall). -/
def copy (z : ℍ) : W := if h : ∃ g : W, g • z ∈ tile then Classical.choose h else 1

theorem copy_eq {g : W} {z : ℍ} (h : g • z ∈ tile) : copy z = g := by
  have h' : ∃ g : W, g • z ∈ tile := ⟨g, h⟩
  have h1 : copy z • z ∈ tile := by
    rw [copy, dif_pos h']
    exact Classical.choose_spec h'
  have h2 : (copy z * g⁻¹) • g • z ∈ tile := by rwa [mul_smul, inv_smul_smul]
  exact mul_inv_eq_one.1 (eq_one_of_mem_tile h h2)

/-- **The mirror `i` at the shape `z`**: that of the copy of the table that holds `z`. -/
def turnAt (i : Fin 3) (z : ℍ) : W := (copy z)⁻¹ * mir i * copy z

theorem turnAt_sq (i : Fin 3) (z : ℍ) : turnAt i z * turnAt i z = 1 := by
  have := mir_sq i
  calc turnAt i z * turnAt i z = (copy z)⁻¹ * (mir i * mir i) * copy z := by unfold turnAt; group
    _ = 1 := by rw [this]; group

theorem turnAt_ne (i : Fin 3) (z : ℍ) : turnAt i z ≠ 1 := fun h => mir_ne i (by
  have : mir i = copy z * turnAt i z * (copy z)⁻¹ := by unfold turnAt; group
  rw [this, h]; group)

/-- **It does not depend on the labels**: at the relabelled shape it is the relabelled mirror. -/
theorem turnAt_smul (i : Fin 3) (h : W) {z : ℍ} (hz : ∃ g : W, g • z ∈ tile) : turnAt i (h • z) = h * turnAt i z * h⁻¹ := by
  obtain ⟨g, hg⟩ := hz
  have h1 : copy (h • z) = g * h⁻¹ := copy_eq (by rwa [mul_smul, inv_smul_smul])
  rw [turnAt, turnAt, h1, copy_eq hg]
  group

theorem measurable_copy : Measurable copy := by
  refine measurable_to_countable' fun g => ?_
  have hO : ∀ g : W, MeasurableSet {z : ℍ | g • z ∈ tile} := fun g => (isOpen_tile.preimage (continuous_const_smul g)).measurableSet
  have hU : MeasurableSet (⋃ g : W, {z : ℍ | g • z ∈ tile}) := MeasurableSet.iUnion hO
  have e : copy ⁻¹' {g} = {z : ℍ | g • z ∈ tile} ∪ ((⋃ g : W, {z : ℍ | g • z ∈ tile})ᶜ ∩ {_z : ℍ | (1 : W) = g}) := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion]
    by_cases hz : ∃ g : W, g • z ∈ tile
    · constructor
      · rintro rfl
        obtain ⟨g, hg⟩ := hz
        exact Or.inl (by rwa [copy_eq hg])
      · rintro (h | h)
        · exact copy_eq h
        · exact absurd hz h.1
    · have h1 : copy z = 1 := by rw [copy, dif_neg hz]
      rw [h1]
      exact ⟨fun h => Or.inr ⟨hz, h⟩, fun h => h.elim (fun h => absurd ⟨g, h⟩ hz) fun h => h.2⟩
  rw [e]
  exact (hO g).union (hU.compl.inter (MeasurableSet.const _))

theorem measurable_turnAt (i : Fin 3) : Measurable (turnAt i) := (Measurable.of_discrete (f := fun c : W => c⁻¹ * mir i * c)).comp measurable_copy

/-! ## 3. A wave keeps the flux -/

/-- **A gravitational wave carries a flux and does not change it.** The shapes `γ t θ` of a circle of length `L` close up to the relabelling `g t`; if they move continuously, and at no time does the whole circle lie
on the walls, `g` is constant. -/
theorem wave_keeps_flux {γ : ℝ → ℝ → ℍ} (hγ : ∀ θ, Continuous fun t => γ t θ) {L : ℝ} {g : ℝ → W} (h : ∀ t θ, γ t (θ + L) = g t • γ t θ)
    (hw : ∀ t, ∃ (θ : ℝ) (k : W), k • γ t θ ∈ tile) (t t' : ℝ) : g t = g t' := by
  have hl : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨θ, k, hk⟩ := hw t₀
    have h1 : ∀ᶠ s in 𝓝 t₀, k • γ s θ ∈ tile := ((continuous_const_smul k).comp (hγ θ)).continuousAt.eventually (isOpen_tile.mem_nhds hk)
    have h2 : ∀ᶠ s in 𝓝 t₀, (k * (g t₀)⁻¹) • γ s (θ + L) ∈ tile :=
      ((continuous_const_smul (k * (g t₀)⁻¹)).comp (hγ (θ + L))).continuousAt.eventually (isOpen_tile.mem_nhds (by
        show (k * (g t₀)⁻¹) • γ t₀ (θ + L) ∈ tile
        rwa [h, mul_smul, inv_smul_smul]))
    filter_upwards [h1, h2] with s a b
    rw [h] at b
    have c : (k * (g t₀)⁻¹ * g s * k⁻¹) • k • γ s θ ∈ tile := by rwa [mul_smul, inv_smul_smul, mul_smul]
    have e := eq_one_of_mem_tile a c
    have e2 : g s = g t₀ * k⁻¹ * (k * (g t₀)⁻¹ * g s * k⁻¹) * k := by group
    rw [e2, e]; group
  exact hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ t')

/-! ## 4. The links of a flux -/

/-- The links with the flux `g` on the first one. -/
def close (n : ℕ) (g : W) : Fin (n + 1) → W := Fin.cons g fun _ => 1

theorem flux_close (g : W) : RH.RingFlux.flux (close n g) = g := by
  rw [RH.RingFlux.flux, close, List.ofFn_succ, List.prod_cons]
  simp

/-- **A common relabelling does not change the energy of the springs.** -/
theorem coupling_relabel (h g : W) (y : Fin (n + 1) → ℍ) : couplingLink (close n (h * g * h⁻¹)) (fun i => h • y i) = couplingLink (close n g) y := by
  rw [← couplingLink_gauge (fun _ => h) (close n g) y]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · show (1 : W) = h * 1 * h⁻¹
    group

/-! ## 5. A state for each flux -/

/-- **The states**: one for each flux, with the squares of the norms summed. -/
abbrev K (n : ℕ) : Type := lp (fun _ : W => HS (n + 1)) 2

/-- The springs of the ring with the flux `g`. -/
abbrev pot (n : ℕ) (ε : ℝ) (g : W) : C(Fin (n + 1) → ℍ, ℝ) := scale ε (springs (close n g))

/-- The form domain: one for each flux. -/
abbrev Q (n : ℕ) (ε : ℝ) : Type := lp (fun g : W => QV (pot n ε g)) 2

theorem hasSum_sq {G : W → Type*} [∀ g, NormedAddCommGroup (G g)] (f : lp G 2) : HasSum (fun g => ‖f g‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simpa using h

theorem mem_emb {ε : ℝ} (u : Q n ε) : Memℓp (fun g => emb (pot n ε g) (u g)) 2 := by
  refine memℓp_gen (Summable.of_nonneg_of_le (fun g => by positivity) (fun g => ?_) ((lp.memℓp u).summable (by norm_num)))
  exact Real.rpow_le_rpow (norm_nonneg _) (emb_contr (u g)) (by norm_num)

/-- The form domain embedded in the states. -/
def embT (n : ℕ) (ε : ℝ) : Q n ε →L[ℂ] K n :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun g => emb (pot n ε g) (u g), mem_emb u⟩
      map_add' := fun u v => by ext1; funext g; exact map_add (emb (pot n ε g)) (u g) (v g)
      map_smul' := fun c u => by ext1; funext g; exact map_smul (emb (pot n ε g)) c (u g) } 1 fun u => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    exact hasSum_le (fun g => pow_le_pow_left₀ (norm_nonneg _) (emb_contr (u g)) 2) (hasSum_sq (⟨fun g => emb (pot n ε g) (u g), mem_emb u⟩ : K n)) (hasSum_sq u)

theorem embT_apply {ε : ℝ} (u : Q n ε) (g : W) : embT n ε u g = emb (pot n ε g) (u g) := rfl

theorem embT_contr {ε : ℝ} (u : Q n ε) : ‖embT n ε u‖ ≤ ‖u‖ := by
  have := (embT n ε).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u
  rwa [one_mul] at this

theorem embT_single {ε : ℝ} (g : W) (u : QV (pot n ε g)) : embT n ε (lp.single 2 g u) = lp.single 2 g (emb (pot n ε g) u) := by
  ext1
  funext k
  rw [embT_apply]
  by_cases h : k = g
  · subst h
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

theorem embT_dense (n : ℕ) (ε : ℝ) : DenseRange (embT n ε) := by
  have key : ∀ (g : W) (x : HS (n + 1)), (lp.single 2 g x : K n) ∈ (LinearMap.range (embT n ε : Q n ε →ₗ[ℂ] K n)).topologicalClosure := fun g x => by
    have hc : IsClosed {x : HS (n + 1) | (lp.single 2 g x : K n) ∈ (LinearMap.range (embT n ε : Q n ε →ₗ[ℂ] K n)).topologicalClosure} :=
      (Submodule.isClosed_topologicalClosure _).preimage (lp.isometry_single (p := 2) (E := fun _ : W => HS (n + 1)) g).continuous
    have hd := (form (pot n ε g)).dense
    refine (hd.closure_range.symm ▸ mem_univ x : x ∈ closure (range (form (pot n ε g)).emb)) |> fun h => closure_minimal ?_ hc h
    rintro _ ⟨u, rfl⟩
    exact Submodule.le_topologicalClosure _ ⟨lp.single 2 g u, embT_single g u⟩
  have h2 : (LinearMap.range (embT n ε : Q n ε →ₗ[ℂ] K n)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro f _
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (lp.hasSum_single (by norm_num) f) (Eventually.of_forall fun s => Submodule.sum_mem _ fun g _ => key g (f g))
  exact (Submodule.dense_iff_topologicalClosure_eq_top).2 h2

/-- The form domain of all the fluxes in the states. -/
def formT (n : ℕ) (ε : ℝ) : FormEmb (Q n ε) (K n) where
  emb := embT n ε
  inj := fun u v h => by
    ext1
    funext g
    exact emb_injective _ (congrFun (congrArg (fun f : K n => (f : W → HS (n + 1))) h) g)
  dense := embT_dense n ε
  contr := embT_contr

/-! ## 6. The change of the flux -/

/-- The ring and its flux as one point: the measure is the area for each flux. -/
abbrev nu (n : ℕ) : Measure ((Fin (n + 1) → ℍ) × W) := (volN (n + 1)).prod Measure.count

/-- The square-integrable functions of the ring and its flux. -/
abbrev HB (n : ℕ) : Type := Lp ℂ 2 (nu n)

/-- The rings with the flux `g`. -/
def slab (n : ℕ) (g : W) : Set ((Fin (n + 1) → ℍ) × W) := univ ×ˢ {g}

theorem measurableSet_slab (g : W) : MeasurableSet (slab n g) := MeasurableSet.univ.prod (measurableSet_singleton g)

theorem nu_slab (g : W) : (volN (n + 1)).prod (Measure.dirac g) = (nu n).restrict (slab n g) := by
  rw [slab, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton, Measure.count_singleton, one_smul]

/-- A state with the flux `g` as a function of the ring and its flux. -/
def lay (g : W) : HS (n + 1) →ₗᵢ[ℂ] HB n :=
  (zeroExt (measurableSet_slab g) (nu_slab g)).comp (Lp.compMeasurePreservingₗᵢ ℂ Prod.fst (measurePreserving_fst (μ := volN (n + 1)) (ν := Measure.dirac g)))

theorem lay_ae (g : W) (Ψ : HS (n + 1)) : (lay g Ψ : (Fin (n + 1) → ℍ) × W → ℂ) =ᵐ[nu n] (slab n g).indicator fun p => Ψ p.1 := by
  refine (zeroExt_ae (measurableSet_slab g) (nu_slab g) _).trans ((ae_eq_restrict_iff_indicator_ae_eq (measurableSet_slab g)).1 ?_)
  rw [← nu_slab]
  exact Lp.coeFn_compMeasurePreserving Ψ (measurePreserving_fst (μ := volN (n + 1)) (ν := Measure.dirac g))

theorem lay_orth : OrthogonalFamily ℂ (fun _ : W => HS (n + 1)) fun g => lay (n := n) g := by
  intro g g' hne Φ Ψ
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [lay_ae g Φ, lay_ae g' Ψ] with p a b
  rw [a, b]
  by_cases h : p ∈ slab n g
  · have h' : p ∉ slab n g' := fun h' => hne ((mem_singleton_iff.1 h.2).symm.trans (mem_singleton_iff.1 h'.2))
    rw [indicator_of_notMem h', inner_zero_right]; rfl
  · rw [indicator_of_notMem h, inner_zero_left]; rfl

/-- All the fluxes as one function. -/
def layT (n : ℕ) : K n →ₗᵢ[ℂ] HB n := (lay_orth (n := n)).linearIsometry

theorem layT_single (g : W) (Ψ : HS (n + 1)) : layT n (lp.single 2 g Ψ) = lay g Ψ := (lay_orth (n := n)).linearIsometry_apply_single Ψ

/-- **The change**: the link gains the mirror `i` at the first point. -/
def change (n : ℕ) (i : Fin 3) (p : (Fin (n + 1) → ℍ) × W) : (Fin (n + 1) → ℍ) × W := (p.1, turnAt i (p.1 0) * p.2)

theorem change_mp (i : Fin 3) : MeasurePreserving (change n i) (nu n) (nu n) := by
  have h1 : Measurable (Function.uncurry fun (y : Fin (n + 1) → ℍ) (w : W) => turnAt i (y 0) * w) := measurable_from_prod_countable_left fun w =>
    (Measurable.of_discrete (f := fun s : W => s * w)).comp ((measurable_turnAt i).comp (measurable_pi_apply 0))
  have h2 : ∀ y : Fin (n + 1) → ℍ, Measure.map (fun w : W => turnAt i (y 0) * w) Measure.count = Measure.count := fun y =>
    (measurePreserving_mul_left (Measure.count : Measure W) (turnAt i (y 0))).map_eq
  exact (MeasurePreserving.id (volN (n + 1))).skew_product (μc := (Measure.count : Measure W)) (μd := (Measure.count : Measure W)) h1 (ae_of_all _ h2)

/-- The change on the states. -/
def chg (n : ℕ) (i : Fin 3) : HB n →ₗᵢ[ℂ] HB n := Lp.compMeasurePreservingₗᵢ ℂ (change n i) (change_mp i)

theorem chg_lay_ae (i : Fin 3) (g : W) (Ψ : HS (n + 1)) : (chg n i (lay g Ψ) : (Fin (n + 1) → ℍ) × W → ℂ) =ᵐ[nu n] fun p => if turnAt i (p.1 0) * p.2 = g then Ψ p.1 else 0 := by
  refine (Lp.coeFn_compMeasurePreserving (lay g Ψ) (change_mp i)).trans (((change_mp i).quasiMeasurePreserving.ae_eq_comp (lay_ae g Ψ)).trans (ae_of_all _ fun p => ?_))
  show (slab n g).indicator (fun p => Ψ p.1) (change n i p) = if turnAt i (p.1 0) * p.2 = g then Ψ p.1 else 0
  by_cases h : turnAt i (p.1 0) * p.2 = g
  · rw [if_pos h, indicator_of_mem (show change n i p ∈ slab n g from ⟨trivial, h⟩)]; rfl
  · rw [if_neg h, indicator_of_notMem fun h' => h h'.2]

/-- **The amplitude from the flux `g` to the flux `g'`.** -/
theorem amplitude (i : Fin 3) (g g' : W) (Φ Ψ : HS (n + 1)) :
    ⟪lay g' Φ, chg n i (lay g Ψ)⟫_ℂ = ∫ y, (if turnAt i (y 0) * g' = g then conj (Φ y) * Ψ y else 0) ∂volN (n + 1) := by
  rw [L2.inner_def]
  have e : (fun p => ⟪(lay g' Φ : (Fin (n + 1) → ℍ) × W → ℂ) p, (chg n i (lay g Ψ) : (Fin (n + 1) → ℍ) × W → ℂ) p⟫_ℂ) =ᵐ[nu n]
      (slab n g').indicator fun p => if turnAt i (p.1 0) * p.2 = g then conj (Φ p.1) * Ψ p.1 else 0 := by
    filter_upwards [lay_ae g' Φ, chg_lay_ae i g Ψ] with p a b
    rw [a, b]
    by_cases h : p ∈ slab n g'
    · rw [indicator_of_mem h, indicator_of_mem h, RCLike.inner_apply]
      split_ifs
      · exact mul_comm _ _
      · rw [zero_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left]
  rw [integral_congr_ae e, integral_indicator (measurableSet_slab g'), ← nu_slab, Measure.prod_dirac, (measurableEmbedding_prod_mk_right g').integral_map]

theorem amplitude_self (i : Fin 3) (g : W) (Φ Ψ : HS (n + 1)) : ⟪lay g Φ, chg n i (lay g Ψ)⟫_ℂ = 0 := by
  rw [amplitude]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  show (if turnAt i (y 0) * g = g then _ else _) = _
  rw [if_neg fun h => turnAt_ne i (y 0) (mul_eq_right.1 h)]; rfl

/-- A state minus the state with its link changed. -/
def diff (n : ℕ) (i : Fin 3) : K n →L[ℂ] HB n := (layT n).toContinuousLinearMap - ((chg n i).comp (layT n)).toContinuousLinearMap

theorem diff_apply (i : Fin 3) (Ψ : K n) : diff n i Ψ = layT n Ψ - chg n i (layT n Ψ) := rfl

/-- **The energy of the change**: `(κ/2) ∑_i ‖Ψ − (Ψ with the mirror i in its link)‖²`, as an operator. -/
def hop (n : ℕ) (κ : ℝ) : K n →L[ℂ] K n := ((κ / 2 : ℝ) : ℂ) • ∑ i, (ContinuousLinearMap.adjoint (diff n i)) ∘L diff n i

theorem hop_pos {κ : ℝ} (hκ : 0 ≤ κ) : (hop n κ).IsPositive :=
  (ContinuousLinearMap.isPositive_sum _ fun i _ => ContinuousLinearMap.isPositive_adjoint_comp_self (diff n i)).smul_of_nonneg (by exact_mod_cast (by positivity : 0 ≤ κ / 2))

theorem inner_hop (κ : ℝ) (Φ Ψ : K n) : ⟪Φ, hop n κ Ψ⟫_ℂ = ((κ / 2 : ℝ) : ℂ) * ∑ i, ⟪diff n i Φ, diff n i Ψ⟫_ℂ := by
  rw [hop, smul_apply, inner_smul_right, sum_apply, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The energy of the change in a state. -/
theorem hop_energy (κ : ℝ) (Ψ : K n) : (⟪Ψ, hop n κ Ψ⟫_ℂ).re = κ / 2 * ∑ i, ‖diff n i Ψ‖ ^ 2 := by
  rw [inner_hop, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (diff n i Ψ)

theorem inner_diff_single (i : Fin 3) (g g' : W) (Φ Ψ : HS (n + 1)) : ⟪diff n i (lp.single 2 g' Φ), diff n i (lp.single 2 g Ψ)⟫_ℂ =
    2 * ⟪(lp.single 2 g' Φ : K n), lp.single 2 g Ψ⟫_ℂ - (⟪lay g' Φ, chg n i (lay g Ψ)⟫_ℂ + conj ⟪lay g Ψ, chg n i (lay g' Φ)⟫_ℂ) := by
  have h1 : ⟪lay g' Φ, lay g Ψ⟫_ℂ = ⟪(lp.single 2 g' Φ : K n), lp.single 2 g Ψ⟫_ℂ := by rw [← layT_single, ← layT_single, LinearIsometry.inner_map_map]
  rw [diff_apply, diff_apply, layT_single, layT_single, inner_sub_left, inner_sub_right, inner_sub_right, LinearIsometry.inner_map_map, h1, inner_conj_symm]
  ring

/-- The energy of the change in a state with one flux is `3κ`. -/
theorem hop_single (κ : ℝ) (g : W) (Ψ : HS (n + 1)) : (⟪(lp.single 2 g Ψ : K n), hop n κ (lp.single 2 g Ψ)⟫_ℂ).re = 3 * κ * ‖Ψ‖ ^ 2 := by
  have h1 : (⟪(lp.single 2 g Ψ : K n), lp.single 2 g Ψ⟫_ℂ).re = ‖Ψ‖ ^ 2 := by
    rw [lp.inner_single_left, lp.single_apply_self]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) Ψ
  rw [inner_hop, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [inner_diff_single, amplitude_self, map_zero, add_zero, sub_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, h1]
  push_cast
  ring

/-! ## 7. The Hamiltonian -/

/-- `1 +` the change, on the form domain. -/
def MT (n : ℕ) (κ ε : ℝ) : Q n ε →L[ℂ] Q n ε := 1 + (ContinuousLinearMap.adjoint (embT n ε)) ∘L hop n κ ∘L embT n ε

theorem one_le_MT {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) : 1 ≤ MT n κ ε := by
  rw [ContinuousLinearMap.le_def, MT, add_sub_cancel_left]
  exact (hop_pos hκ).adjoint_conj (embT n ε)

theorem inner_MT (κ : ℝ) {ε : ℝ} (u v : Q n ε) : ⟪u, MT n κ ε v⟫_ℂ = ⟪u, v⟫_ℂ + ⟪embT n ε u, hop n κ (embT n ε v)⟫_ℂ := by
  show ⟪u, v + ContinuousLinearMap.adjoint (embT n ε) (hop n κ (embT n ε v))⟫_ℂ = _
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right]

/-- **The Hamiltonian of the ring over all fluxes**: the points move, the springs pull, and the link may gain or lose a mirror at the price `κ`. -/
def ringT (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) : K n →ₗ.[ℂ] K n := op (formT n ε) (one_le_MT hκ ε)

/-- **It is self-adjoint.** -/
theorem ringT_isSelfAdjoint {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) : IsSelfAdjoint (ringT n hκ ε) := op_isSelfAdjoint _ _

/-- **On a smooth state with the flux `g`** it is the Hamiltonian of that ring plus the change. -/
theorem ringT_core {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 ≤ ε) (g : W) (F : Fun (n + 1)) : ∃ h : (lp.single 2 g (st F) : K n) ∈ (ringT n hκ ε).domain,
    ringT n hκ ε ⟨lp.single 2 g (st F), h⟩ = lp.single 2 g (hv (pot n ε g) F) + hop n κ (lp.single 2 g (st F)) := by
  have hu : embT n ε (lp.single 2 g (toQV (pot n ε g) F)) = lp.single 2 g (st F) := by rw [embT_single, emb_toQV]
  refine (mem_op_iff (formT n ε) (one_le_MT hκ ε) _ _).2 ⟨lp.single 2 g (toQV (pot n ε g) F), hu, fun v => ?_⟩
  have h1 := inner_toQV (V := pot n ε g) (fun z => mul_nonneg hε (springs_nonneg _ z)) (v g) F
  have e1 : (formT n ε).emb v = embT n ε v := rfl
  have e2 : (formT n ε).emb (lp.single 2 g (toQV (pot n ε g) F)) = lp.single 2 g (st F) := hu
  rw [inner_MT, e1, e2, hu, lp.inner_single_right, h1, inner_add_right, inner_add_right, lp.inner_single_right, lp.inner_single_right, embT_apply]
  ring

/-- **The energy** of a state. -/
def enT (κ : ℝ) {ε : ℝ} (u : Q n ε) : ℝ := (⟪u, MT n κ ε u⟫_ℂ).re - ‖embT n ε u‖ ^ 2

theorem hasSum_energy {ε : ℝ} (u : Q n ε) : HasSum (fun g => energy (u g)) (‖u‖ ^ 2 - ‖embT n ε u‖ ^ 2) := by
  refine ((hasSum_sq u).sub (hasSum_sq (embT n ε u))).congr_fun fun g => ?_
  show energy (u g) = ‖u g‖ ^ 2 - ‖emb _ (u g)‖ ^ 2
  rw [norm_QV]; ring

/-- It is the sum of the energies of the rings plus the energy of the change. -/
theorem enT_eq (κ : ℝ) {ε : ℝ} (u : Q n ε) : enT κ u = ∑' g, energy (u g) + κ / 2 * ∑ i, ‖diff n i (embT n ε u)‖ ^ 2 := by
  have h : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [enT, inner_MT, Complex.add_re, h, hop_energy, (hasSum_energy u).tsum_eq]
  ring

/-! ## 8. Turns appear and vanish -/

/-- The inner product of two states at different fluxes is `0`, so the only amplitude between them is that of the change. -/
theorem hop_between (κ : ℝ) {g g' : W} (hne : g' ≠ g) (Φ Ψ : HS (n + 1)) : ⟪(lp.single 2 g' Φ : K n), hop n κ (lp.single 2 g Ψ)⟫_ℂ =
    -(((κ / 2 : ℝ) : ℂ) * ∑ i, (⟪lay g' Φ, chg n i (lay g Ψ)⟫_ℂ + conj ⟪lay g Ψ, chg n i (lay g' Φ)⟫_ℂ)) := by
  have h0 : ⟪(lp.single 2 g' Φ : K n), lp.single 2 g Ψ⟫_ℂ = 0 := by rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hne, inner_zero_right]
  rw [inner_hop]
  simp only [inner_diff_single, h0, mul_zero, zero_sub]
  rw [Finset.sum_neg_distrib, mul_neg]

/-- **The change takes the flux `g` to `s g`**, `s` the mirror `i` of the copy `c`: in a state whose first point is in that copy the amplitude is at least `κ` in size, and negative. -/
theorem hop_out {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin 3) (g c : W) {F : Fun (n + 1)} (hF : ∀ y, F.1 y ≠ 0 → c • y 0 ∈ tile) :
    (⟪(lp.single 2 (c⁻¹ * mir i * c * g) (st F) : K n), hop n κ (lp.single 2 g (st F))⟫_ℂ).re ≤ -(κ * ‖st F‖ ^ 2) := by
  set s := c⁻¹ * mir i * c with hs
  have hss : s * s = 1 := by
    calc s * s = c⁻¹ * (mir i * mir i) * c := by rw [hs]; group
      _ = 1 := by rw [mir_sq]; group
  have hs1 : s ≠ 1 := fun h => mir_ne i (by
    have : mir i = c * s * c⁻¹ := by rw [hs]; group
    rw [this, h]; group)
  have hne : s * g ≠ g := fun h => hs1 (mul_eq_right.1 h)
  have hr : ∀ (j : Fin 3) (a b : W), 0 ≤ (⟪lay a (st F), chg n j (lay b (st F))⟫_ℂ).re := fun j a b => by
    have e : ∀ᵐ y ∂volN (n + 1), (if turnAt j (y 0) * a = b then conj ((st F : (Fin (n + 1) → ℍ) → ℂ) y) * (st F : (Fin (n + 1) → ℍ) → ℂ) y else 0) =
        ((if turnAt j (y 0) * a = b then ‖(st F : (Fin (n + 1) → ℍ) → ℂ) y‖ ^ 2 else 0 : ℝ) : ℂ) := ae_of_all _ fun y => by
      split_ifs
      · rw [Complex.conj_mul']; push_cast; rfl
      · simp
    rw [amplitude, integral_congr_ae e, integral_complex_ofReal, Complex.ofReal_re]
    exact integral_nonneg fun y => by positivity
  have hf : ∀ a b : W, s * a = b → (⟪lay a (st F), chg n i (lay b (st F))⟫_ℂ).re = ‖st F‖ ^ 2 := fun a b hab => by
    have e : ∀ᵐ y ∂volN (n + 1), (if turnAt i (y 0) * a = b then conj ((st F : (Fin (n + 1) → ℍ) → ℂ) y) * (st F : (Fin (n + 1) → ℍ) → ℂ) y else 0) = ((‖F.1 y‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [st_ae F] with y hy
      by_cases h0 : F.1 y = 0
      · rw [hy, h0]; simp
      · have : turnAt i (y 0) = s := by rw [turnAt, copy_eq (hF y h0)]
        rw [if_pos (by rw [this, hab]), hy, Complex.conj_mul']; push_cast; rfl
    rw [amplitude, integral_congr_ae e, integral_complex_ofReal, Complex.ofReal_re, norm_sq_of_ae (st_ae F)]
  rw [hop_between κ hne, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_sum]
  have h1 : 2 * ‖st F‖ ^ 2 ≤ ∑ j, (⟪lay (s * g) (st F), chg n j (lay g (st F))⟫_ℂ + conj ⟪lay g (st F), chg n j (lay (s * g) (st F))⟫_ℂ).re := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
    · rw [Complex.add_re, Complex.conj_re, hf (s * g) g (by rw [← mul_assoc, hss, one_mul]), hf g (s * g) rfl]; ring
    · rw [Complex.add_re, Complex.conj_re]
      exact add_nonneg (hr _ _ _) (hr _ _ _)
  nlinarith

/-- In every copy of the table there is a ring's first point. -/
theorem exists_first (n : ℕ) (c : W) : ∃ F : Fun (n + 1), st F ≠ 0 ∧ ∀ y, F.1 y ≠ 0 → c • y 0 ∈ tile := by
  have hO : IsOpen {y : Fin (n + 1) → ℍ | c • y 0 ∈ tile} := isOpen_tile.preimage ((continuous_const_smul c).comp (continuous_apply 0))
  exact exists_in hO (y₀ := fun _ => c⁻¹ • zA) (by show c • c⁻¹ • zA ∈ tile; rw [smul_inv_smul]; exact zA_mem)

/-- **No set of fluxes is kept**: if the change has no amplitude out of the set `A`, then `A` is empty or all. -/
theorem nothing_kept {κ : ℝ} (hκ : 0 < κ) {A : Set W} (h : ∀ g ∈ A, ∀ g' ∉ A, ∀ Φ Ψ : HS (n + 1), ⟪(lp.single 2 g' Φ : K n), hop n κ (lp.single 2 g Ψ)⟫_ℂ = 0) : A = ∅ ∨ A = univ := by
  have h1 : ∀ i, ∀ g ∈ A, mir i * g ∈ A := fun i g hg => by
    by_contra hn
    obtain ⟨F, hF, h2⟩ := exists_first n 1
    have h3 := hop_out hκ.le i g 1 h2
    rw [inv_one, one_mul, mul_one, h g hg _ hn, Complex.zero_re] at h3
    have := mul_pos hκ (pow_pos (norm_pos_iff.2 hF) 2)
    linarith
  have h2 : ∀ i g, g ∈ A ↔ mir i * g ∈ A := fun i g => ⟨h1 i g, fun hg => by
    have := h1 i _ hg
    rwa [← mul_assoc, mir_sq, one_mul] at this⟩
  have h3 : ∀ x ∈ Subgroup.closure {RH.GravityLaw.BianchiNine.zeroRefl, RH.GravityLaw.BianchiNine.halfRefl, RH.GravityLaw.BianchiNine.unitRefl}, ∃ w : W, (w : Equiv.Perm ℍ) = x ∧ ∀ g, g ∈ A ↔ w * g ∈ A := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨mir 0, rfl, h2 0⟩
      · exact ⟨mir 1, rfl, h2 1⟩
      · exact ⟨mir 2, rfl, h2 2⟩
    | one => exact ⟨1, rfl, fun g => by rw [one_mul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨b, rfl, hb⟩ := hy
      exact ⟨a * b, rfl, fun g => by rw [mul_assoc, ← ha, ← hb]⟩
    | inv x _ hx =>
      obtain ⟨a, rfl, ha⟩ := hx
      exact ⟨a⁻¹, rfl, fun g => by rw [ha (a⁻¹ * g), mul_inv_cancel_left]⟩
  rcases A.eq_empty_or_nonempty with h4 | ⟨g, hg⟩
  · exact Or.inl h4
  · refine Or.inr (eq_univ_of_forall fun k => ?_)
    obtain ⟨w, hw, h5⟩ := h3 ((k * g⁻¹ : W) : Equiv.Perm ℍ) (by rw [swaps_generate]; exact (k * g⁻¹).2)
    have h6 := (h5 g).1 hg
    rwa [Subtype.ext hw, inv_mul_cancel_right] at h6

/-- **From `r + 1` turns to `r` in three changes**: the three mirrors, one after another. -/
theorem turn_down (r : ℕ) : mir 2 * (mir 0 * (mir 1 * half ^ (r + 1))) = half ^ r := by
  rw [pow_succ', half_mirrors]
  simp only [mul_assoc]
  rw [← mul_assoc (mir 1) (mir 1), mir_sq, one_mul, ← mul_assoc (mir 0) (mir 0), mir_sq, one_mul, ← mul_assoc (mir 2) (mir 2), mir_sq, one_mul]

/-- **The mirror `Re z = ½` runs the winding backwards**: a turn, the mirror, a turn is the mirror alone. -/
theorem mirror_reverses : half * (mir 1 * half) = mir 1 := by
  have h02 : (mir 0 * mir 2) * (mir 0 * mir 2) = 1 := by
    refine Subtype.ext ?_
    show rho JZ * rho (RH.GravityLaw.BianchiNine.glZ ModularGroup.S * JZ) * (rho JZ * rho (RH.GravityLaw.BianchiNine.glZ ModularGroup.S * JZ)) = 1
    rw [← map_mul, ← map_mul, ← rho_neg, ← map_one rho]
    congr 1
    refine Units.ext ?_
    decide
  have h1 := mir_sq 1
  calc half * (mir 1 * half) = mir 1 * (mir 0 * mir 2) * (mir 1 * mir 1) * (mir 0 * mir 2) := by rw [half_mirrors]; simp only [mul_assoc]
    _ = mir 1 * ((mir 0 * mir 2) * (mir 0 * mir 2)) := by rw [h1, mul_one, mul_assoc]
    _ = mir 1 := by rw [h02, mul_one]

/-- The top of the golden line is on the wall `Re z = ½`. -/
theorem mir_top : mir 1 • top = top := (RH.GravityLaw.WallCrossing.swaps_fix top).2.1.2 rfl

/-- The corner `i` is on the other two walls. -/
theorem mir_corner : (mir 0 * mir 2) • UpperHalfPlane.I = UpperHalfPlane.I := by
  have h0 : mir 0 • UpperHalfPlane.I = UpperHalfPlane.I := (RH.GravityLaw.WallCrossing.swaps_fix _).1.2 (by simp)
  have h2 : mir 2 • UpperHalfPlane.I = UpperHalfPlane.I := (RH.GravityLaw.WallCrossing.swaps_fix _).2.2.2 (by simp)
  rw [mul_smul, h2, h0]

/-- **One mirror undoes every turn**: `r` turns with the mirror `Re z = ½` leave some shape where it is, for every `r`. -/
theorem one_mirror (r : ℕ) : ∃ z : ℍ, (mir 1 * half ^ r) • z = z := by
  induction r using Nat.twoStepInduction with
  | zero => exact ⟨top, by rw [pow_zero, mul_one, mir_top]⟩
  | one =>
    refine ⟨UpperHalfPlane.I, ?_⟩
    rw [pow_one, half_mirrors, ← mul_assoc, mir_sq, one_mul, mir_corner]
  | more r ih _ =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨half⁻¹ • z, ?_⟩
    have h1 : mir 1 * half ^ (r + 2) = half⁻¹ * (mir 1 * half ^ r) * half := by
      have h2 : half⁻¹ * mir 1 = mir 1 * half := by rw [inv_mul_eq_iff_eq_mul, mirror_reverses]
      rw [← mul_assoc, h2, pow_succ, pow_succ', mul_assoc, mul_assoc, mul_assoc]
    rw [h1, mul_smul, smul_inv_smul, mul_smul, hz]

/-- **A mirror costs the springs nothing at its own wall**: if it leaves the first point where it is, the ring has the same energy with it and without it. -/
theorem change_free {k : W} (g : W) {y : Fin (n + 1) → ℍ} (h : k • y 0 = y 0) : couplingLink (close n (k * g)) y = couplingLink (close n g) y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fin.cases ?_ (fun j => rfl) i
  show dist (y 0) ((k * g) • y (finRotate (n + 1) 0)) ^ 2 = dist (y 0) (g • y (finRotate (n + 1) 0)) ^ 2
  rw [mul_smul]
  conv_lhs => rw [← h, dist_smul]

/-- **The collapse.** A ring with `r` turns, at the least it can cost, can have its first point on the wall `Re z = ½`. There one mirror costs the springs nothing, and it leaves a ring that some shape brings to `0`: all
`r` turns are gone in one change. -/
theorem collapse (n r : ℕ) : ∃ y : Fin (n + 1) → ℍ, couplingLink (close n (half ^ r)) y = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) ∧
    couplingLink (close n (mir 1 * half ^ r)) y = couplingLink (close n (half ^ r)) y ∧ ∃ y' : Fin (n + 1) → ℍ, couplingLink (close n (mir 1 * half ^ r)) y' = 0 := by
  obtain ⟨y, h0, hy⟩ := (flux_cost (close n (half ^ r)) top).1
  rw [flux_close, half_moves_top] at hy
  obtain ⟨z, hz⟩ := one_mirror r
  obtain ⟨y', -, hy'⟩ := (flux_cost (close n (mir 1 * half ^ r)) z).1
  rw [flux_close, hz, dist_self] at hy'
  exact ⟨y, hy, change_free _ (by rw [h0, mir_top]), y', by rw [hy']; simp⟩

open RH.FabricEntropy RH.KerrComplexTime RH.StateCount in
/-- **The flat end**: the golden hole of rung `0` is the hole at full spin, and its two horizons are one: the two areas are equal. -/
theorem flat_end : goldM 0 = goldA 0 ∧ rp (goldM 0) (goldA 0) = rm (goldM 0) (goldA 0) ∧ area (goldM 0) (goldA 0) = innerArea (goldM 0) (goldA 0) := by
  have h : goldM 0 = goldA 0 := by unfold goldM goldA; norm_num
  have h2 : rp (goldM 0) (goldA 0) = rm (goldM 0) (goldA 0) := by unfold rp rm D; rw [h, sub_self, Real.sqrt_zero]; ring
  exact ⟨h, h2, by unfold area innerArea; rw [h2]⟩

open RH.FabricEntropy RH.StateCount in
/-- **The two ends of the chain**: at `r` turns the outer area is `φ^(2r)` times the inner. It is `1` at the foot, and `φ^214` at 107 turns. -/
theorem chain_ratio (r : ℕ) : area (goldM r) (goldA r) / innerArea (goldM r) (goldA r) = Real.goldenRatio ^ (2 * r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨h, h2, h3⟩ := flat_end
    have ha : 0 < goldA 0 := by unfold goldA; norm_num
    have h4 : 0 < innerArea (goldM 0) (goldA 0) := by unfold innerArea; have := Real.pi_pos; positivity
    rw [h3, div_self h4.ne', mul_zero, pow_zero]
  · obtain ⟨h, ha⟩ := gold_sub hr
    have h1 := log_areas h ha
    have h2 : 0 < area (goldM r) (goldA r) / innerArea (goldM r) (goldA r) := by
      rw [RH.HoleComplexTime.area_ratio h ha]
      exact div_pos (RH.HoleComplexTime.rp_pos'' h ha) (RH.KerrComplexTime.rm_pos h ha)
    rw [(golden_rap hr).2] at h1
    rw [← Real.exp_log h2, h1, ← Real.exp_log (pow_pos Real.goldenRatio_pos (2 * r)), Real.log_pow]
    congr 1
    push_cast
    ring

/-! ## 9. How often -/

/-- The fluxes that move every shape by at least `d`. -/
def heldBy (d : ℝ) : Set W := {g | ∀ z : ℍ, d ≤ dist z (g • z)}

theorem half_held (r : ℕ) : half ^ r ∈ heldBy (2 * r * Real.log Real.goldenRatio) := half_moves r

/-- **The probability of a flux that moves every shape by at least `d`.** -/
def P (d : ℝ) (Ψ : K n) : ℝ := ∑' g, (heldBy d).indicator (fun g => ‖Ψ g‖ ^ 2) g

theorem P_nonneg (d : ℝ) (Ψ : K n) : 0 ≤ P d Ψ := tsum_nonneg fun g => indicator_nonneg (fun _ _ => by positivity) g

/-- **The price of the turns**: `ε (d²/N) · P d ≤ E − N/4` in a unit state of energy `E`. -/
theorem turns_bound {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 ≤ ε) {d : ℝ} (hd : 0 ≤ d) (u : Q n ε) (hu : ‖embT n ε u‖ = 1) :
    ((n : ℝ) + 1) / 4 + ε * (d ^ 2 / (n + 1)) * P d (embT n ε u) ≤ enT κ u := by
  have hs := hasSum_sq (embT n ε u)
  rw [hu, one_pow] at hs
  have hi : Summable ((heldBy d).indicator fun g => ‖embT n ε u g‖ ^ 2) := hs.summable.indicator _
  have h1 : ∀ g, ((n : ℝ) + 1) / 4 * ‖embT n ε u g‖ ^ 2 + ε * (d ^ 2 / (n + 1)) * (heldBy d).indicator (fun g => ‖embT n ε u g‖ ^ 2) g ≤ energy (u g) := fun g => by
    have hV : ∀ z, 0 ≤ pot n ε g z := fun z => mul_nonneg hε (springs_nonneg _ z)
    by_cases hg : g ∈ heldBy d
    · have h2 := energy_ge hV (c := ε * (d ^ 2 / (n + 1))) (fun y => mul_le_mul_of_nonneg_left (?_ : _ ≤ springs (close n g) y) hε) (u g)
      · rw [indicator_of_mem hg, embT_apply]
        push_cast at h2
        linarith
      · have h3 := cost_ge (close n g) y
        rw [flux_close] at h3
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd (hg (y 0)) 2) (by positivity)).trans h3
    · have h2 := energy_ge hV (c := 0) hV (u g)
      rw [indicator_of_notMem hg, embT_apply]
      push_cast at h2
      linarith
  have h2 := hasSum_le h1 ((hs.mul_left (((n : ℝ) + 1) / 4)).add (hi.hasSum.mul_left (ε * (d ^ 2 / (n + 1))))) (hasSum_energy u)
  rw [mul_one, ← (hasSum_energy u).tsum_eq] at h2
  rw [enT_eq]
  have h3 : 0 ≤ κ / 2 * ∑ i, ‖diff n i (embT n ε u)‖ ^ 2 := by positivity
  exact h2.trans (le_add_of_nonneg_right h3)

/-- **The lowest energy of the ring over all fluxes.** -/
def groundT (n : ℕ) (κ ε : ℝ) : ℝ := sInf {e | ∃ u : Q n ε, ‖embT n ε u‖ = 1 ∧ enT κ u = e}

theorem enT_single (κ : ℝ) {ε : ℝ} (g : W) (u : QV (pot n ε g)) : enT κ (lp.single 2 g u : Q n ε) = energy u + 3 * κ * ‖emb _ u‖ ^ 2 := by
  have h1 : ∑' k, energy ((lp.single 2 g u : Q n ε) k) = energy u := by
    rw [tsum_eq_single g fun k hk => by
      rw [lp.single_apply_ne _ _ _ hk]
      simpa using energy_smul (V := pot n ε k) 0 0]
    rw [lp.single_apply_self]
  rw [enT_eq, h1, ← hop_energy, embT_single, hop_single]

theorem unit_single {ε : ℝ} (g : W) {u : QV (pot n ε g)} (hu : ‖emb _ u‖ = 1) : ‖embT n ε (lp.single 2 g u)‖ = 1 := by
  rw [embT_single, lp.norm_single (by norm_num), hu]

theorem enT_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ} (u : Q n ε) : 0 ≤ enT κ u := by
  rw [enT_eq]
  exact add_nonneg (tsum_nonneg fun g => energy_nonneg _) (by positivity)

/-- **It is at most `3κ` above the lowest energy of the ring with any one flux.** -/
theorem groundT_le {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) (g : W) : groundT n κ ε ≤ ringE (close n g) ε + 3 * κ := by
  rw [← sub_le_iff_le_add]
  obtain ⟨v, hv⟩ := exists_unit (pot n ε g) fun _ => UpperHalfPlane.I
  refine le_csInf ⟨_, v, hv, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [sub_le_iff_le_add]
  refine csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact enT_nonneg hκ w⟩ ⟨lp.single 2 g u, unit_single g hu, ?_⟩
  rw [enT_single, hu, one_pow, mul_one]

theorem exists_unitT (n : ℕ) (ε : ℝ) : ∃ u : Q n ε, ‖embT n ε u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_unit (pot n ε 1) fun _ => UpperHalfPlane.I
  exact ⟨_, unit_single 1 hv⟩

/-- **It is at least the least of the rings' lowest energies.** -/
theorem groundT_ge {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) {c : ℝ} (hc : ∀ g, c ≤ ringE (close n g) ε) : c ≤ groundT n κ ε := by
  obtain ⟨v, hv⟩ := exists_unitT n ε
  refine le_csInf ⟨_, v, hv, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hs := hasSum_sq (embT n ε u)
  rw [hu, one_pow] at hs
  have h1 : ∀ g, c * ‖embT n ε u g‖ ^ 2 ≤ energy (u g) := fun g => by
    by_cases h0 : emb (pot n ε g) (u g) = 0
    · rw [embT_apply, h0, norm_zero]
      simpa using energy_nonneg (u g)
    · have h2 := (hc g).trans (ground_le h0)
      rwa [le_div_iff₀ (pow_pos (norm_pos_iff.2 h0) 2)] at h2
  have h2 := hasSum_le h1 (hs.mul_left c) (hasSum_energy u)
  rw [mul_one, ← (hasSum_energy u).tsum_eq] at h2
  rw [enT_eq]
  exact h2.trans (le_add_of_nonneg_right (by positivity))

theorem groundT_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) : 0 ≤ groundT n κ ε := by
  obtain ⟨v, hv⟩ := exists_unitT n ε
  exact le_csInf ⟨_, v, hv, rfl⟩ (by rintro _ ⟨u, -, rfl⟩; exact enT_nonneg hκ u)

/-- **Over the strength of the springs it tends to `0`**: the ring can always be without a flux. -/
theorem groundT_over {κ : ℝ} (hκ : 0 ≤ κ) : Tendsto (fun ε => groundT n κ ε / ε) atTop (𝓝 0) := by
  have h1 := quantum_cost (ℓ := close n 1) (r := 0) (by rw [flux_close, pow_zero])
  simp only [Nat.cast_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h1
  have h2 := h1.add ((tendsto_id (α := ℝ)).const_div_atTop (3 * κ))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with ε hε using div_nonneg (groundT_nonneg hκ ε) hε.le
  · filter_upwards [eventually_gt_atTop 0] with ε hε
    show _ ≤ _ / ε + 3 * κ / ε
    rw [← add_div]
    exact div_le_div_of_nonneg_right (groundT_le hκ ε 1) hε.le

/-- **Stiff springs make the turns rare**: in the states within `e₀` of the lowest energy the probability of a flux that cannot be let go of is below any `η` once the springs are stiff. -/
theorem turns_rare {κ : ℝ} (hκ : 0 ≤ κ) (e₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in atTop, ∀ u : Q n ε, ‖embT n ε u‖ = 1 → enT κ u ≤ groundT n κ ε + e₀ → P (2 * Real.log Real.goldenRatio) (embT n ε u) ≤ η := by
  have hl : 0 < 2 * Real.log Real.goldenRatio := mul_pos two_pos (Real.log_pos Real.one_lt_goldenRatio)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : 0 < (2 * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1) := by positivity
  have h1 := (groundT_over (n := n) hκ).add ((tendsto_id (α := ℝ)).const_div_atTop e₀)
  rw [add_zero] at h1
  filter_upwards [eventually_gt_atTop 0, h1.eventually (gt_mem_nhds (mul_pos hc hη))] with ε hε h2 u hu hE
  have h3 := turns_bound hκ hε.le hl.le u hu
  have h4 : groundT n κ ε / ε + e₀ / ε < (2 * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1) * η := h2
  rw [← add_div, div_lt_iff₀ hε] at h4
  have h5 : ε * ((2 * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1)) * P (2 * Real.log Real.goldenRatio) (embT n ε u) ≤ ε * ((2 * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1)) * η := by
    have : 0 < ((n : ℝ) + 1) / 4 := by positivity
    linarith
  exact le_of_mul_le_mul_left h5 (mul_pos hε hc)

/-- Every flux is counted or can be let go of. -/
theorem held_or_free (g : W) : g ∈ heldBy (2 * Real.log Real.goldenRatio) ∨ ∀ ε : ℝ, 0 < ε → ∃ y : Fin (n + 1) → ℍ, couplingLink (close n g) y < ε := by
  rcases floor_or_unit g with h | h
  · refine Or.inr fun ε hε => ?_
    obtain ⟨z, hz⟩ := h ε hε
    obtain ⟨y, -, hy⟩ := (flux_cost (close n g) z).1
    refine ⟨y, ?_⟩
    rw [hy, flux_close]
    exact (div_le_self (sq_nonneg _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans_lt hz
  · exact Or.inl h

end RH.FluxSum
