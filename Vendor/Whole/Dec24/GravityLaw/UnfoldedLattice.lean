import Vendor.Whole.Dec24.GravityLaw.WallCrossing
import Vendor.Whole.Dec24.GravityLaw.CoverPlanck
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Bumps
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.StateSymmetry

/-!
# The lattice whose points are in the half-plane

The lattice of `ManyPoints/` and `Root/` keeps every point of the circle in the table by itself. A relabelling of the torus is one element of the group `W` for the
whole space-time (`WallCrossing.lean`). So here the points are in `ℍ`, coupled by their distance in `ℍ`, the function `coupling` of the tree as it stands, and two
configurations are the same only when one element of `W` carries all the points of one to the points of the other.

**The configurations.**
* `coupling_smul`: a common relabelling does not change the coupling. `exists_gauge`: some relabelling carries the point `j` into the closed table; one that carries it
  into the open table is the only one that carries it into the closed table. **`isFundamentalDomain_gset`**, `ae_exists_unique`: the table gauge `gset j`, the point `j` in the
  open table and the others anywhere, meets almost every orbit once.
* `couplingLink ℓ y`: the coupling `∑_i d(y_i, ℓ_i y_{i+1})²` through links. **`coupling_eq_link`**: the coupling of a configuration folded point by point.
  `couplingLink_gauge`: the gauge law. `couplingLink_one`: the tree's coupling has all links `1`. `prod_links`: the product of the links of a folding around the circle is
  `1`. **`exists_unfold`**, `unfold_unique`: links with product `1` come from a configuration in `ℍ`, unique up to a common relabelling. `fold_changes_coupling`: folding the points
  and leaving out the links changes the coupling.

**The states.**
* `muU N`, `muU_eq_pi`: the area of the table for the point `0` and of `ℍ` for the others. `HU N`: the square-integrable functions. **`muN_eq_restrict`**: the measure of the table
  lattice is the restriction. **`extZ`**: extension by zero, an isometry of the states of the table lattice into `HU N`. `extZ_surjective`: for one point it is onto.

**The energy.**
* `IsCoreU`, `CoreU`: the `C²` functions of the points of `ℍ` that a common relabelling multiplies by its sign (`DiagOdd` of the tree), with compact support up to common
  relabellings. **`no_wall`**: for two or more points they need not vanish when the point `0` is on a wall of the table. `wall_one`: for one point they do.
* **`IsCoreU.green`**: Green's identity at every point in every gauge, the point held in the table included. `green_inside`: for functions with compact support inside the table gauge,
  `∫ Ū hamH ε U = ∑_i ∫ |∇_i U|² + ε ∫ coupling |U|²`. `energy_relabel`, `energy_gauge`: a common relabelling, or another choice of the point held in the table, does not
  change the energy.
* `QU N ε`, `energyU ε`: the form domain and the closed form. `embU_injective`: the form is closable. `energyU_eq`: it is `∑_i ‖∇_i u‖² + ε ∫ coupling |u|²`.
  **`hamU N ε`**: its operator. `hamU_isSelfAdjoint`: self-adjoint. **`hamU_core`**: on the core it is `hamH ε`, the differential expression of `ManyPoints/Symmetry.lean`.
* **`tabQ`**, **`energyU_tabQ`**: extension by zero carries the form domain of the table lattice into `QU N ε`, and the unfolded energy of the extension is `energyN (N + 1) ε`. So the table
  lattice is the unfolded lattice with walls added, for every point, the point `0` included. `botU_le`: its lowest energy is not below that of the unfolded lattice.

**The evolutions.**
* `IsUnfoldedFlow`: the definition `IsLatticeFlow` of `Root/Wave.lean` for `hamU`, with the same `eps` and `rate`. `schrodinger_iff`: the same with the differential expression.
  **`unfolded_cover`**, `unfolded_degree`: the evolution of `(e^c L, e^c ħ)` is that of `(L, ħ)` read `c` later. `relU`, `relU_ae`, **`flow_relabel`**: a common relabelling
  carries an evolution to an evolution; on the states it is multiplication by its sign, so it is the same evolution.
* `coupling_path`: the coupling of `n + 1` samples of a path in `ℍ` with Lipschitz constant `C` and period `L` is at most `(C L)²/(n + 1)`, whatever walls the path crosses.

**What is lost.**
* `quarter`, **`energyU_gt`**: for two or more points every point has energy at least `1/4`, the point held in the table included, and the energy of a state is more than
  `(N + 1)/4` times its norm squared, at every coupling. **`isGLB_zero`**, `botU_zero`: at coupling `0` the lowest energy is `(N + 1)/4`. **`no_ground_state`**, `no_bottom_eigenvector`: it is
  not attained. The table lattice has a Hilbert basis of eigenvectors at every coupling (`exists_ham_eigenbasis`).

Definitions and propositions about the quantum theory, not theorems: `IsUnfoldedFlow`, `IsFreeU`, `IsUnfoldedLimit` are definitions; `DecouplesU`, the statement that corresponds to
`flow_decouples` of `Root/LatticeFlow.lean`, and **`UnfoldedLimitClause`**, the clause `ClassicalLimitWalls` for fields that are limits of the unfolded lattices, are propositions.

What is not here: a proof of `UnfoldedLimitClause` or of `DecouplesU`; the existence of an evolution with `IsUnfoldedFlow` or of a group with `IsFreeU` (`exists_latticeFlow` of the tree uses
the eigenvectors of the table lattice); whether the unfolded lattice has a lowest state at a positive coupling. For that reason the products of insertions `latStateU` start from a
state that is given.

On the proof path: the lattice on which a solution whose neighbouring points have a wall between them can be followed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `WallCrossing.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedLattice

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open RH.GravityLaw.WallCrossing (exists_smul_mem_closure copy_unique ClassicalLimitWalls closure_tile)
open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real MatrixGroups

variable {M N : ℕ}

/-! ## 1. The configurations -/

/-- **A common relabelling does not change the coupling.** -/
theorem coupling_smul (g : W) (z : Fin M → ℍ) : coupling (fun i => g • z i) = coupling z := by
  simp only [coupling, gap, dist_smul]

theorem gap_smul (g : W) (i : Fin M) (z : Fin M → ℍ) : gap i (fun k => g • z k) = gap i z := by
  simp only [gap, dist_smul]

/-- **The table gauge.** Every configuration has a relabelling that carries the point `j` into the closed table; if one carries it into the
open table, that one is the only one, among all those that carry it into the closed table. -/
theorem exists_gauge (j : Fin M) (z : Fin M → ℍ) : (∃ g : W, g • z j ∈ closure tile) ∧
    ∀ g : W, g • z j ∈ tile → ∀ h : W, h • z j ∈ closure tile → h = g :=
  ⟨exists_smul_mem_closure _, fun _ hg _ hh => copy_unique hg hh⟩

/-! ## 2. The links -/

/-- **The coupling through links** `∑_i d(y_i, ℓ_i y_{i+1})²`, indices modulo `N`. -/
def couplingLink (ℓ : Fin M → W) (y : Fin M → ℍ) : ℝ := ∑ i, dist (y i) (ℓ i • y (finRotate M i)) ^ 2

/-- The links of a choice of a relabelling at each point: `ℓ_i = h_i h_{i+1}⁻¹`. -/
def links (h : Fin M → W) (i : Fin M) : W := h i * (h (finRotate M i))⁻¹

/-- **The tree's coupling is the one with all links `1`.** -/
theorem couplingLink_one (y : Fin M → ℍ) : couplingLink (fun _ => 1) y = coupling y := by
  simp only [couplingLink, coupling, gap, one_smul]

/-- **The gauge law**: a relabelling at each point, with the links changed to `k_i ℓ_i k_{i+1}⁻¹`, does not change the coupling. -/
theorem couplingLink_gauge (k ℓ : Fin M → W) (y : Fin M → ℍ) :
    couplingLink (fun i => k i * ℓ i * (k (finRotate M i))⁻¹) (fun i => k i • y i) = couplingLink ℓ y := by
  simp only [couplingLink, mul_smul, inv_smul_smul, dist_smul]

/-- **The coupling of a configuration, folded point by point**, is the coupling through the links of the folding. -/
theorem coupling_eq_link (h : Fin M → W) (z : Fin M → ℍ) : couplingLink (links h) (fun i => h i • z i) = coupling z := by
  simp only [couplingLink, links, mul_smul, inv_smul_smul, dist_smul, coupling, gap]

theorem snoc_rot {n : ℕ} (h : Fin (n + 1) → W) (i : Fin (n + 1)) :
    (Fin.snoc h (h 0) : Fin (n + 2) → W) i.succ = h (finRotate (n + 1) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.succ_last, Fin.snoc_last, finRotate_last]
  · rw [Fin.succ_castSucc, Fin.snoc_castSucc, finRotate_apply, Fin.coeSucc_eq_succ]

/-- The product of the first links of a folding telescopes. -/
theorem partialProd_links {n : ℕ} (h : Fin (n + 1) → W) (i : Fin (n + 2)) :
    Fin.partialProd (links h) i = h 0 * ((Fin.snoc h (h 0) : Fin (n + 2) → W) i)⁻¹ := by
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, mul_inv_cancel]
  | succ i ih => rw [Fin.partialProd_succ, ih, Fin.snoc_castSucc, snoc_rot, links, mul_assoc, inv_mul_cancel_left]

theorem partialProd_last {n : ℕ} (ℓ : Fin n → W) : Fin.partialProd ℓ (Fin.last n) = (List.ofFn ℓ).prod := by
  rw [Fin.partialProd]
  congr 1
  exact List.take_of_length_le (by simp)

/-- **The product of the links of a folding around the circle is `1`.** -/
theorem prod_links (h : Fin M → W) : (List.ofFn (links h)).prod = 1 := by
  obtain _ | n := M
  · simp
  · rw [← partialProd_last, partialProd_links, Fin.snoc_last, mul_inv_cancel]

/-- **Links whose product around the circle is `1` come from a configuration in `ℍ`.** -/
theorem exists_unfold {ℓ : Fin M → W} (hℓ : (List.ofFn ℓ).prod = 1) (y : Fin M → ℍ) :
    ∃ (h : Fin M → W) (z : Fin M → ℍ), ℓ = links h ∧ (y = fun i => h i • z i) ∧ couplingLink ℓ y = coupling z := by
  obtain ⟨h, hh⟩ : ∃ h : Fin M → W, ℓ = links h := by
    obtain _ | n := M
    · exact ⟨fun _ => 1, funext fun i => i.elim0⟩
    · refine ⟨fun i => (Fin.partialProd ℓ i.castSucc)⁻¹, funext fun i => ?_⟩
      have e : Fin.partialProd ℓ (finRotate (n + 1) i).castSucc = Fin.partialProd ℓ i.succ := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [finRotate_last, Fin.succ_last, partialProd_last, hℓ, Fin.castSucc_zero, Fin.partialProd_zero]
        · rw [finRotate_apply, Fin.coeSucc_eq_succ, Fin.succ_castSucc]
      rw [links, e, Fin.partialProd_succ, inv_inv, inv_mul_cancel_left]
  have e : y = fun i => h i • (h i)⁻¹ • y i := funext fun i => (smul_inv_smul _ _).symm
  refine ⟨h, fun i => (h i)⁻¹ • y i, hh, e, ?_⟩
  conv_lhs => rw [hh, e]
  exact coupling_eq_link h _

/-- **The configuration of given links is unique up to a common relabelling.** -/
theorem unfold_unique {h h' : Fin (M + 1) → W} {z z' : Fin (M + 1) → ℍ} (hl : links h = links h')
    (hz : (fun i => h i • z i) = fun i => h' i • z' i) : ∃ g : W, ∀ i, h' i = h i * g⁻¹ ∧ z' i = g • z i := by
  have key : ∀ i, (h' i)⁻¹ * h i = (h' 0)⁻¹ * h 0 := fun i => by
    have e := partialProd_links h i.castSucc
    rw [hl, partialProd_links h' i.castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc] at e
    have e2 : (h' i)⁻¹ = (h' 0)⁻¹ * (h 0 * (h i)⁻¹) := by rw [← e, inv_mul_cancel_left]
    rw [e2]
    group
  refine ⟨(h' 0)⁻¹ * h 0, fun i => ⟨?_, ?_⟩⟩
  · rw [← key i]; group
  · rw [← key i, mul_smul, congrFun hz i, inv_smul_smul]

/-- **A link cannot be dropped**: the coupling of the folded points is not in general that of the configuration. -/
theorem fold_changes_coupling : ∃ (h : Fin 2 → W) (z : Fin 2 → ℍ), (∀ i, h i • z i ∈ tile) ∧
    coupling (fun i => h i • z i) ≠ coupling z := by
  obtain ⟨g, -, hg⟩ := exists_W_J
  refine ⟨![1, g⁻¹], ![zA, g • zA], fun i => ?_, ?_⟩
  · fin_cases i
    · simpa using zA_mem
    · simpa using zA_mem
  · have h1 : g • zA ≠ zA := fun h => by
      have := congrArg UpperHalfPlane.re h
      rw [hg, J_re, zA_re] at this
      norm_num at this
    have h2 : 0 < dist zA (g • zA) := dist_pos.2 h1.symm
    have h3 : (finRotate 2) 0 = 1 := by decide
    have h4 : (finRotate 2) 1 = 0 := by decide
    refine ne_of_lt ?_
    simp only [coupling, gap, Fin.sum_univ_two, h3, h4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, inv_smul_smul, dist_self, dist_comm (g • zA) zA]
    nlinarith [pow_pos h2 2]

/-! ## 3. The measures and the state space -/

/-- The product of the hyperbolic areas on `M` points of `ℍ`. -/
abbrev volN (M : ℕ) : Measure (Fin M → ℍ) := Measure.pi fun _ => (volume : Measure ℍ)

/-- **The table gauge at the point `j`**: the configurations with the point `j` in the open table. -/
def gset (j : Fin M) : Set (Fin M → ℍ) := {z | z j ∈ tile}

theorem isOpen_gset (j : Fin M) : IsOpen (gset j) := isOpen_tile.preimage (continuous_apply j)

theorem smul_mem_gset {j : Fin M} {g : W} {z : Fin M → ℍ} (h : z ∈ gset j) (hg : g • z ∈ gset j) : g = 1 :=
  eq_one_of_mem_tile h hg

theorem mp_smul (g : W) : MeasurePreserving (fun z : Fin M → ℍ => g • z) (volN M) (volN M) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_smul g (volume : Measure ℍ)

instance : SMulInvariantMeasure W (Fin M → ℍ) (volN M) :=
  ⟨fun g _ hs => (mp_smul g).measure_preimage hs.nullMeasurableSet⟩

/-- **The table gauge meets almost every orbit of the common relabellings once**: it is a fundamental domain of the diagonal action of `W`
on `M` points of `ℍ`, whichever point is held in the table. -/
theorem isFundamentalDomain_gset (j : Fin M) : IsFundamentalDomain W (gset j) (volN M) := by
  refine IsFundamentalDomain.mk'' (isOpen_gset j).measurableSet.nullMeasurableSet ?_ (fun g hg => ?_)
    fun g => (mp_smul g).quasiMeasurePreserving
  · exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin M => (volume : Measure ℍ)) j).ae
      isFundamentalDomain_tile.ae_covers
  · refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ h
    exact hg (smul_mem_gset hz h)

/-- **Almost every configuration has exactly one relabelling that carries the point `j` into the open table.** -/
theorem ae_exists_unique (j : Fin M) : ∀ᵐ z ∂volN M, ∃! g : W, g • z ∈ gset j := by
  filter_upwards [(isFundamentalDomain_gset j).ae_covers] with z hz
  obtain ⟨g, hg⟩ := hz
  exact ⟨g, hg, fun h hh => copy_unique hg (subset_closure hh)⟩

/-- The measure of the gauge at the point `j`. -/
abbrev muG (j : Fin M) : Measure (Fin M → ℍ) := (volN M).restrict (gset j)

/-- **The measure of the unfolded lattice** of `N + 1` points: the area of the table for the point `0`, the area of `ℍ` for the others
(`muU_eq_pi`). -/
abbrev muU (N : ℕ) : Measure (Fin (N + 1) → ℍ) := muG 0

theorem restrict_pi (A : Fin M → Set ℍ) :
    (volN M).restrict (Set.pi univ A) = Measure.pi fun i => (volume : Measure ℍ).restrict (A i) :=
  Measure.restrict_pi_pi _ _

/-- The factors of the gauge at the point `j`. -/
def gfac (j : Fin M) (i : Fin M) : Set ℍ := if i = j then tile else univ

theorem gset_eq_pi (j : Fin M) : gset j = Set.pi univ (gfac j) := by
  ext z
  simp only [gset, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, gfac]
  constructor
  · intro h i
    by_cases hi : i = j
    · subst hi; simpa using h
    · simp [hi]
  · intro h; simpa using h j

theorem muG_eq_pi (j : Fin M) : muG j = Measure.pi fun i => (volume : Measure ℍ).restrict (gfac j i) := by
  rw [muG, gset_eq_pi, restrict_pi]

/-- **It is the product of `muT` at the point `0` and the hyperbolic area at the others.** -/
theorem muU_eq_pi (N : ℕ) : muU N = Measure.pi (Fin.cons muT fun _ => volume : Fin (N + 1) → Measure ℍ) := by
  rw [muU, muG_eq_pi]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [gfac]
  · simp [gfac, Fin.succ_ne_zero]

/-- The configurations with every point in the open table. -/
def allTile (M : ℕ) : Set (Fin M → ℍ) := {z | ∀ i, z i ∈ tile}

theorem allTile_eq_pi : allTile M = Set.pi univ fun _ => tile := by ext z; simp [allTile]

theorem measurableSet_allTile : MeasurableSet (allTile M) := by
  rw [allTile_eq_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_tile

/-- **The measure of the table lattice is the restriction of that of the unfolded lattice** to the configurations with every point in the
table. -/
theorem muN_eq_restrict (j : Fin M) : muN M = (muG j).restrict (allTile M) := by
  rw [muG, Measure.restrict_restrict measurableSet_allTile, inter_eq_left.2 (show allTile M ⊆ gset j from fun z hz => hz j), allTile_eq_pi,
    restrict_pi]

/-- With one point the two measures are the same. -/
theorem muN_one : muN 1 = muU 0 := by
  rw [muN_eq_restrict 0, Measure.restrict_eq_self_of_ae_mem]
  refine (ae_restrict_mem (isOpen_gset 0).measurableSet).mono fun z hz i => ?_
  rw [Subsingleton.elim i 0]; exact hz

/-- **The state space of the unfolded lattice** of `N + 1` points. -/
abbrev HU (N : ℕ) : Type := Lp ℂ 2 (muU N)

theorem memLp_zeroExt {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    (hν : ν = μ.restrict s) (F : Lp ℂ 2 ν) : MemLp (s.indicator F) 2 μ := by
  subst hν
  exact (memLp_indicator_iff_restrict hs).2 (Lp.memLp F)

/-- Extension by zero of a square-integrable function on a measurable set. -/
def zeroExt {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    (hν : ν = μ.restrict s) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun F := (memLp_zeroExt hs hν F).toLp _
  map_add' F G := by
    subst hν
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have h := (ae_restrict_iff' hs).1 (Lp.coeFn_add F G)
    filter_upwards [h] with z hz
    by_cases h' : z ∈ s
    · simp only [Pi.add_apply, indicator_of_mem h']; exact hz h'
    · simp only [Pi.add_apply, indicator_of_notMem h', add_zero]
  map_smul' c F := by
    subst hν
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have h := (ae_restrict_iff' hs).1 (Lp.coeFn_smul c F)
    filter_upwards [h] with z hz
    by_cases h' : z ∈ s
    · simp only [Pi.smul_apply, indicator_of_mem h']; exact hz h'
    · simp only [Pi.smul_apply, indicator_of_notMem h', smul_zero]
  norm_map' F := by
    subst hν
    show ‖(memLp_zeroExt hs rfl F).toLp _‖ = _
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs, ← Lp.norm_def]

theorem zeroExt_ae {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    (hν : ν = μ.restrict s) (F : Lp ℂ 2 ν) : (zeroExt hs hν F : α → ℂ) =ᵐ[μ] s.indicator F :=
  (memLp_zeroExt hs hν F).coeFn_toLp

/-- **Extension by zero, from the states of the table lattice to those of the unfolded lattice.** -/
def extZ (N : ℕ) : HN (N + 1) →ₗᵢ[ℂ] HU N := zeroExt measurableSet_allTile (muN_eq_restrict 0)

theorem extZ_ae (N : ℕ) (F : HN (N + 1)) :
    (extZ N F : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] (allTile (N + 1)).indicator F := zeroExt_ae _ _ F

/-- **With one point the two state spaces are the same**: the extension by zero is onto. -/
theorem extZ_surjective : Function.Surjective (extZ 0) := fun F => by
  have hF : MemLp F 2 (muN 1) := by rw [muN_one]; exact Lp.memLp F
  refine ⟨hF.toLp _, Lp.ext ((extZ_ae 0 _).trans ?_)⟩
  have h1 := (Measure.absolutelyContinuous_of_eq muN_one.symm).ae_le hF.coeFn_toLp
  filter_upwards [h1, ae_restrict_mem (isOpen_gset (0 : Fin 1)).measurableSet] with z a b
  rw [indicator_of_mem (show z ∈ allTile 1 from fun i => by rw [Subsingleton.elim i 0]; exact b)]
  exact a

/-! ## 4. Derivatives at one point -/

/-- An integral over `ℍ` in the complex coordinate. -/
theorem integral_H (G : ℂ → ℂ) : ∫ z : ℍ, G z = ∫ w in upper, (((w.im ^ 2)⁻¹ : ℝ) : ℂ) * G w := by
  have h0 : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le := (continuous_im.subtype_mk _).measurable
  have hm : Measurable fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : NNReal) := (measurable_const.div h0).pow_const 2
  have h : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) := ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  have hr : range UpperHalfPlane.coe = upper := by
    ext w
    exact ⟨by rintro ⟨z, rfl⟩; exact z.im_pos, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  rw [← hr, ← h.integral_comp measurableEmbedding_coe, volume_def]
  refine (integral_withDensity_eq_integral_smul hm _).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  show ((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : NNReal) • G z = _
  rw [NNReal.smul_def, Complex.real_smul]
  congr 2
  push_cast
  rw [one_div, inv_pow]
  rfl

/-- **Integration by parts on `ℍ`**: `∫ (y ∂_v φ − Im v · φ) dx dy/y² = 0` for `φ` of class `C¹` with compact support. -/
theorem ibp_one {φ : ℂ → ℂ} (h : ContDiffOn ℝ 1 φ upper) {K : Set ℍ} (hK : IsCompact K) (h0 : ∀ z : ℍ, z ∉ K → φ z = 0) (v : ℂ) :
    ∫ z : ℍ, ((z.im : ℂ) * fderiv ℝ φ z v - v.im * φ z) = 0 := by
  classical
  let Ψ : ℂ → ℂ := fun w => if w ∈ upper then φ w * ((w.im⁻¹ : ℝ) : ℂ) else 0
  have hK' : IsCompact (UpperHalfPlane.coe '' K) := hK.image continuous_coe
  have hΨ0 : ∀ w, w ∉ UpperHalfPlane.coe '' K → Ψ w = 0 := fun w hw => by
    by_cases hu : w ∈ upper
    · have := h0 ⟨w, hu⟩ fun hk => hw ⟨_, hk, rfl⟩
      simp only [Ψ, if_pos hu]
      rw [show φ w = 0 from this, zero_mul]
    · simp only [Ψ, if_neg hu]
  have hinv : ∀ w ∈ upper, HasFDerivAt (fun w : ℂ => ((w.im⁻¹ : ℝ) : ℂ))
      (Complex.ofRealCLM ∘L ((-(w.im ^ 2)⁻¹) • Complex.imCLM)) w := fun w hw => by
    have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(w.im ^ 2)⁻¹) w.im := hasDerivAt_inv (ne_of_gt hw)
    exact Complex.ofRealCLM.hasFDerivAt.comp w (h1.comp_hasFDerivAt w Complex.imCLM.hasFDerivAt)
  have hs : ContDiff ℝ 1 Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hu : w ∈ upper
    · have h1 : ContDiffAt ℝ 1 (fun w : ℂ => φ w * ((w.im⁻¹ : ℝ) : ℂ)) w := by
        refine (h.contDiffAt (isOpen_upper.mem_nhds hu)).mul ?_
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp w (Complex.imCLM.contDiff.contDiffAt.inv (ne_of_gt hu))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_upper.mem_nhds hu] with a ha
      simp only [Ψ, if_pos ha]
    · have hn : w ∉ UpperHalfPlane.coe '' K := by rintro ⟨z, -, rfl⟩; exact hu z.im_pos
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hn] with a ha
      exact hΨ0 a ha
  have hc : HasCompactSupport Ψ := HasCompactSupport.intro hK' hΨ0
  have hd : Continuous fun w => fderiv ℝ Ψ w v := (hs.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport fun w => fderiv ℝ Ψ w v := hc.fderiv_apply ℝ v
  have key : ∫ w, fderiv ℝ Ψ w v = 0 := by
    have h1 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℂ)) (𝕜 := ℝ) (f := fun _ => (1 : ℝ))
      (g := Ψ) (v := v) (by simp) (by simpa using hd.integrable_of_hasCompactSupport hdc)
      (by simpa using hs.continuous.integrable_of_hasCompactSupport hc) (fun _ _ => by fun_prop) (fun x _ => hs.differentiable one_ne_zero x)
    simpa using h1
  have hval : ∀ w ∈ upper, fderiv ℝ Ψ w v = (((w.im ^ 2)⁻¹ : ℝ) : ℂ) * ((w.im : ℂ) * fderiv ℝ φ w v - v.im * φ w) := fun w hu => by
    have h1 := ((h.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hu)).hasFDerivAt.mul (hinv w hu)
    have h2 : HasFDerivAt Ψ _ w := h1.congr_of_eventuallyEq (by
      filter_upwards [isOpen_upper.mem_nhds hu] with a ha
      simp only [Ψ, if_pos ha]; rfl)
    rw [h2.fderiv]
    have hy : (w.im : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hu : w.im ≠ 0)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  show ∫ z : ℍ, (((z : ℂ).im : ℂ) * fderiv ℝ φ z v - v.im * φ z) = 0
  rw [integral_H fun w => (w.im : ℂ) * fderiv ℝ φ w v - v.im * φ w, ← setIntegral_congr_fun isOpen_upper.measurableSet hval,
    setIntegral_eq_integral_of_forall_compl_eq_zero, key]
  intro w hw
  have hn : w ∉ UpperHalfPlane.coe '' K := by rintro ⟨z, -, rfl⟩; exact hw z.im_pos
  have : Ψ =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hn] with a ha
    exact hΨ0 a ha
  rw [this.fderiv_eq]
  simp

/-! ## 5. Functions of `M` points -/

/-- A function of `M` points of class `C¹`. -/
def C1N (G : (Fin M → ℍ) → ℂ) : Prop := ContDiffOn ℝ 1 (exN G) (upN M)

theorem _root_.RH.GravityLaw.ManyPoints.C2N.c1 {G : (Fin M → ℍ) → ℂ} (h : C2N G) : C1N G := h.of_le (by norm_num)

/-- **The derivative at the point `i` in the direction `v`, in hyperbolic length**: `y_i ∂_v`. -/
def DD (v : ℂ) (i : Fin M) (G : (Fin M → ℍ) → ℂ) (z : Fin M → ℍ) : ℂ :=
  ((z i).im : ℂ) * fderiv ℝ (exN G) (cz z) (Pi.single i v)

theorem exN_cz (G : (Fin M → ℍ) → ℂ) (z : Fin M → ℍ) : exN G (cz z) = G z := by
  show G _ = G z
  congr 1
  funext k
  exact ofComplex_apply (z k)

theorem Dx_exN {G : (Fin M → ℍ) → ℂ} (h : C1N G) (i : Fin M) (z : Fin M → ℍ) : Dx i (exN G) z = DD 1 i G z := Dx_eq h i z

theorem Dy_exN {G : (Fin M → ℍ) → ℂ} (h : C1N G) (i : Fin M) (z : Fin M → ℍ) : Dy i (exN G) z = DD Complex.I i G z := Dy_eq h i z

theorem upN_cases {ζ : Fin M → ℂ} (h : ζ ∈ upN M) : ∃ z : Fin M → ℍ, ζ = cz z := ⟨fun k => ⟨ζ k, h k⟩, rfl⟩

theorem C1N.diffAt {G : (Fin M → ℍ) → ℂ} (h : C1N G) (z : Fin M → ℍ) : HasFDerivAt (exN G) (fderiv ℝ (exN G) (cz z)) (cz z) :=
  ((h.differentiableOn one_ne_zero).differentiableAt (isOpen_upN.mem_nhds (cz_mem z))).hasFDerivAt

theorem C1N.continuous {G : (Fin M → ℍ) → ℂ} (h : C1N G) : Continuous G := by
  have := continuous_F h
  simpa only [exN_cz] using this

theorem C1N.continuous_DD {G : (Fin M → ℍ) → ℂ} (h : C1N G) (v : ℂ) (i : Fin M) : Continuous (DD v i G) := continuous_fderiv h i v

theorem C1N.mul {G H : (Fin M → ℍ) → ℂ} (hG : C1N G) (hH : C1N H) : C1N fun z => G z * H z := ContDiffOn.mul hG hH

theorem C1N.star {G : (Fin M → ℍ) → ℂ} (hG : C1N G) : C1N fun z => conj (G z) := Complex.conjCLE.contDiff.comp_contDiffOn hG

theorem C2N.mul' {G H : (Fin M → ℍ) → ℂ} (hG : C2N G) (hH : C2N H) : C2N fun z => G z * H z := ContDiffOn.mul hG hH

theorem DD_mul {G H : (Fin M → ℍ) → ℂ} (hG : C1N G) (hH : C1N H) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    DD v i (fun z => G z * H z) z = DD v i G z * H z + G z * DD v i H z := by
  have h : HasFDerivAt (exN fun z => G z * H z) _ (cz z) := (hG.diffAt z).mul (hH.diffAt z)
  rw [DD, h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, exN_cz, DD]
  rw [show (H fun k => ofComplex (cz z k)) = H z from exN_cz H z]
  ring

theorem DD_star {G : (Fin M → ℍ) → ℂ} (hG : C1N G) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    DD v i (fun z => conj (G z)) z = conj (DD v i G z) := by
  have h : HasFDerivAt (exN fun z => conj (G z)) _ (cz z) := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _ (hG.diffAt z)
  rw [DD, h.fderiv, DD, map_mul, Complex.conj_ofReal]
  rfl

theorem DD_add {G H : (Fin M → ℍ) → ℂ} (hG : C1N G) (hH : C1N H) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    DD v i (fun z => G z + H z) z = DD v i G z + DD v i H z := by
  have h : HasFDerivAt (exN fun z => G z + H z) _ (cz z) := (hG.diffAt z).add (hH.diffAt z)
  rw [DD, h.fderiv]
  simp only [add_apply, DD]
  ring

theorem DD_smul (c : ℂ) {G : (Fin M → ℍ) → ℂ} (hG : C1N G) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    DD v i (fun z => c * G z) z = c * DD v i G z := by
  have h : HasFDerivAt (exN fun z => c * G z) _ (cz z) := (hG.diffAt z).const_mul c
  rw [DD, h.fderiv]
  simp only [smul_apply, smul_eq_mul, DD]
  ring

theorem exN_eventually {G H : (Fin M → ℍ) → ℂ} {z : Fin M → ℍ} (h : G =ᶠ[𝓝 z] H) : exN G =ᶠ[𝓝 (cz z)] exN H := by
  have h1 : Tendsto (fun ζ : Fin M → ℂ => fun k => ofComplex (ζ k)) (𝓝 (cz z)) (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro k
    have h2 : Tendsto (fun w : ℂ => ofComplex w) (𝓝 (z k : ℂ)) (𝓝 (ofComplex (z k : ℂ))) :=
      (contMDiffAt_ofComplex (n := 0) (z k).im_pos).continuousAt
    rw [ofComplex_apply] at h2
    exact h2.comp ((continuous_apply k).tendsto (cz z))
  exact h1.eventually h

/-- The derivative depends only on the function near the point. -/
theorem DD_congr {G H : (Fin M → ℍ) → ℂ} {z : Fin M → ℍ} (h : G =ᶠ[𝓝 z] H) (v : ℂ) (i : Fin M) : DD v i G z = DD v i H z := by
  rw [DD, DD, (exN_eventually h).fderiv_eq]

theorem DD_const (c : ℂ) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) : DD v i (fun _ => c) z = 0 := by
  have : exN (fun _ : Fin M → ℍ => c) = fun _ => c := rfl
  rw [DD, this]; simp

theorem c1_DD {G : (Fin M → ℍ) → ℂ} (h : C2N G) (v : ℂ) (i : Fin M) : C1N (DD v i G) := by
  have h1 : ContDiffOn ℝ 1 (fun ζ : Fin M → ℂ => ((ζ i).im : ℂ) * fderiv ℝ (exN G) ζ (Pi.single i v)) (upN M) := by
    refine ContDiffOn.mul ?_ ((h.fderiv_of_isOpen isOpen_upN (m := 1) (by norm_num)).clm_apply contDiffOn_const)
    exact ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).comp (contDiff_apply ℝ ℂ i)).contDiffOn
  refine h1.congr fun ζ hζ => ?_
  obtain ⟨z, rfl⟩ := upN_cases hζ
  rw [exN_cz]; rfl

/-- The Laplacian through the derivatives in hyperbolic length: `−y²Δ = −(D₁D₁ + D_iD_i − D_i)`. -/
theorem lapH_eq {G : (Fin M → ℍ) → ℂ} (h : C2N G) (i : Fin M) (z : Fin M → ℍ) :
    lapH i G z = -(DD 1 i (DD 1 i G) z + DD Complex.I i (DD Complex.I i G) z - DD Complex.I i G z) := by
  have e0 : lapH i G z = lapAt i (exN G) z := by
    rw [lapAt_eq_lapH]
    simp only [exN_cz]
  have hv : ∀ v : ℂ, ContDiffOn ℝ 1 (fun ζ => fderiv ℝ (exN G) ζ (Pi.single i v)) (upN M) := fun v =>
    (h.fderiv_of_isOpen isOpen_upN (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have k : ∀ v : ℂ, DD v i (DD v i G) z = ((z i).im : ℂ) * (((z i).im : ℂ) *
      fderiv ℝ (fun ζ => fderiv ℝ (exN G) ζ (Pi.single i v)) (cz z) (Pi.single i v) +
        (v.im : ℂ) * fderiv ℝ (exN G) (cz z) (Pi.single i v)) := fun v => by
    have e : exN (DD v i G) =ᶠ[𝓝 (cz z)] fun ζ : Fin M → ℂ => ((ζ i).im : ℂ) * fderiv ℝ (exN G) ζ (Pi.single i v) := by
      filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ
      obtain ⟨w, rfl⟩ := upN_cases hζ
      rw [exN_cz]; rfl
    have h1 : HasFDerivAt (fun ζ : Fin M → ℂ => ((ζ i).im : ℂ))
        (Complex.ofRealCLM ∘L Complex.imCLM ∘L ContinuousLinearMap.proj (R := ℝ) i) (cz z) :=
      (Complex.ofRealCLM ∘L Complex.imCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℂ) i).hasFDerivAt
    have h2 := (((hv v).differentiableOn one_ne_zero).differentiableAt (isOpen_upN.mem_nhds (cz_mem z))).hasFDerivAt
    have h3 := h1.mul h2
    conv_lhs => rw [DD, e.fderiv_eq]
    erw [h3.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Complex.imCLM_apply, Complex.ofRealCLM_apply]
    have : ((cz z i).im : ℂ) = ((z i).im : ℂ) := rfl
    rw [this]
    ring
  rw [e0, lapAt_eq h, k, k, DD]
  simp only [Complex.one_im, Complex.I_im, Complex.ofReal_zero, Complex.ofReal_one]
  ring

/-- The part of the energy density at the point `i`: `y_i² (|∂_{x_i} G|² + |∂_{y_i} G|²)`. -/
def gden (i : Fin M) (G : (Fin M → ℍ) → ℂ) (z : Fin M → ℍ) : ℝ := ‖DD 1 i G z‖ ^ 2 + ‖DD Complex.I i G z‖ ^ 2

/-- **Green's identity in differential form.** -/
theorem green_point {G : (Fin M → ℍ) → ℂ} (h : C2N G) (i : Fin M) (z : Fin M → ℍ) :
    conj (G z) * lapH i G z - gden i G z = -(DD 1 i (fun z => conj (G z) * DD 1 i G z) z +
      (DD Complex.I i (fun z => conj (G z) * DD Complex.I i G z) z - conj (G z) * DD Complex.I i G z)) := by
  rw [lapH_eq h, DD_mul h.c1.star (c1_DD h _ _), DD_mul h.c1.star (c1_DD h _ _), DD_star h.c1, DD_star h.c1, gden]
  push_cast
  rw [← Complex.conj_mul', ← Complex.conj_mul']
  ring

/-! ## 6. One point at a time -/

/-- If the integral over the point `i` vanishes for all positions of the others, the whole integral does. -/
theorem integral_slice_zero {A : Fin M → Set ℍ} {i : Fin M} (hAi : A i = univ)
    (hA : ∀ k, MeasurableSet (A k)) {P : (Fin M → ℍ) → ℂ}
    (hP : Integrable P (Measure.pi fun k => (volume : Measure ℍ).restrict (A k)))
    (h : ∀ z : Fin M → ℍ, (∀ k, k ≠ i → z k ∈ A k) → ∫ w : ℍ, P (Function.update z i w) = 0) :
    ∫ z, P z ∂(Measure.pi fun k => (volume : Measure ℍ).restrict (A k)) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by have := i.pos; omega⟩
  let μ : Fin (n + 1) → Measure ℍ := fun k => (volume : Measure ℍ).restrict (A k)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℍ) i
  have hmp : MeasurePreserving e (Measure.pi μ) ((μ i).prod (Measure.pi fun k => μ (i.succAbove k))) :=
    measurePreserving_piFinSuccAbove μ i
  have hsymm := hmp.symm e
  have h1 : Integrable (fun p : ℍ × (Fin n → ℍ) => P (e.symm p)) ((μ i).prod (Measure.pi fun k => μ (i.succAbove k))) :=
    (hsymm.integrable_comp_emb e.symm.measurableEmbedding).2 hP
  rw [← hsymm.integral_comp e.symm.measurableEmbedding P]
  refine (integral_prod_symm _ h1).trans ?_
  refine integral_eq_zero_of_ae ?_
  have h3 : ∀ᵐ r ∂(Measure.pi fun k => μ (i.succAbove k)), ∀ k, r k ∈ A (i.succAbove k) :=
    ae_all_iff.2 fun k => (Measure.quasiMeasurePreserving_eval (μ := fun k => μ (i.succAbove k)) k).ae (ae_restrict_mem (hA _))
  filter_upwards [h3] with r hr
  let z₀ : Fin (n + 1) → ℍ := Fin.insertNth i UpperHalfPlane.I r
  have hu : ∀ w, e.symm (w, r) = Function.update z₀ i w := fun w => by
    show (Fin.insertNth i w r : Fin (n + 1) → ℍ) = Function.update z₀ i w
    exact (Fin.update_insertNth (α := fun _ => ℍ) i UpperHalfPlane.I w r).symm
  simp only [hu, μ, hAi, Measure.restrict_univ, Pi.zero_apply]
  refine h z₀ fun k hk => ?_
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
  show (Fin.insertNth i UpperHalfPlane.I r : Fin (n + 1) → ℍ) (i.succAbove k') ∈ _
  rw [Fin.insertNth_apply_succAbove]
  exact hr k'

/-- **Integration by parts at the point `i`**, when that point moves in all of `ℍ` and the function has compact support in it. -/
theorem ibp_pi {A : Fin M → Set ℍ} {i : Fin M} (hAi : A i = univ) (hA : ∀ k, MeasurableSet (A k))
    {P : (Fin M → ℍ) → ℂ} (hP : C1N P) (v : ℂ)
    (hc : ∀ z : Fin M → ℍ, (∀ k, k ≠ i → z k ∈ A k) → ∃ K : Set ℍ, IsCompact K ∧ ∀ w ∉ K, P (Function.update z i w) = 0)
    (hi : Integrable (fun z => DD v i P z - v.im * P z) (Measure.pi fun k => (volume : Measure ℍ).restrict (A k))) :
    ∫ z, (DD v i P z - v.im * P z) ∂(Measure.pi fun k => (volume : Measure ℍ).restrict (A k)) = 0 := by
  refine integral_slice_zero hAi hA hi fun z hz => ?_
  obtain ⟨K, hK, h0⟩ := hc z hz
  have h1 := ibp_one (sl_contDiffOn hP (cz_mem z) i) hK (fun w hw => by
    rw [← F_update, exN_cz]; exact h0 w hw) v
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have h2 := fderiv_sl hP (Function.update z i w) i v
  rw [sl_update, Function.update_self] at h2
  simp only [DD, Function.update_self]
  rw [← h2, ← F_update, exN_cz]

/-! ## 7. A common relabelling and the energy density -/

/-- An element of `W` in the complex coordinate. -/
def cW (g : W) (w : ℂ) : ℂ := ((g • ofComplex w : ℍ) : ℂ)

theorem cW_coe (g : W) (z : ℍ) : cW g z = (g • z : ℍ) := by rw [cW, ofComplex_apply]

theorem cW_smooth (g : W) : ContDiffOn ℝ 2 (cW g) upper := by
  have h : C2 fun z : ℍ => (z : ℂ) := contDiffOn_id.congr fun w hw => ofComplex_apply_of_im_pos hw ▸ rfl
  exact C2_W h g

/-- **An element of `SL₂(ℤ)` is conformal**, with the factor that preserves the hyperbolic length. -/
theorem conformal_SL (s : SL(2, ℤ)) (z : ℍ) : ∃ d : ℂ, (s • z).im = z.im * ‖d‖ ∧
    HasDerivAt (fun w : ℂ => ((s • ofComplex w : ℍ) : ℂ)) d z := by
  set g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) s) with hgd
  have hg : 0 < g.det.val := det_SL_pos s
  have hs : ∀ w : ℍ, s • w = g • w := fun w => rfl
  have hd : ∀ w ∈ upper, denom g w ≠ 0 := fun w hw => denom_ne_zero_of_im g (ne_of_gt hw)
  have hder : HasDerivAt (fun w : ℂ => num g w / denom g w) ((g.det.val : ℂ) / denom g z ^ 2) z := by
    have h1 : HasDerivAt (fun w : ℂ => num g w) (g 0 0 : ℂ) z := by
      simpa [num] using ((hasDerivAt_id (z : ℂ)).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => denom g w) (g 1 0 : ℂ) z := by
      simpa [denom] using ((hasDerivAt_id (z : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
    refine (h1.div h2 (hd z z.im_pos)).congr_deriv ?_
    congr 1
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simp only [num, denom]
    push_cast
    ring
  refine ⟨_, ?_, hder.congr_of_eventuallyEq ?_⟩
  · rw [hs, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hg.le,
      im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, abs_of_pos hg]
    ring
  · filter_upwards [isOpen_upper.mem_nhds (show (z : ℂ) ∈ upper from z.im_pos)] with w hw
    rw [ofComplex_apply_of_im_pos hw, hs]
    exact coe_smul_of_det_pos hg ⟨w, hw⟩

/-- The two derivatives of a composition with a conformal map. -/
theorem sum_sq_conformal (L : ℂ →L[ℝ] ℂ) (d : ℂ) (T : ℂ → ℂ) (h : (∀ v, T v = d * v) ∨ ∀ v, T v = -conj (d * v)) :
    ‖L (T 1)‖ ^ 2 + ‖L (T Complex.I)‖ ^ 2 = ‖d‖ ^ 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
  have hL : ∀ a b : ℝ, L (a + b * Complex.I) = a * L 1 + b * L Complex.I := fun a b => by
    rw [show (a + b * Complex.I : ℂ) = a • (1 : ℂ) + b • Complex.I by simp, map_add, map_smul, map_smul]
    simp
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, d = a + b * Complex.I := ⟨d.re, d.im, (Complex.re_add_im d).symm⟩
  rcases h with h | h
  · have e1 : T 1 = (a : ℂ) + (b : ℂ) * Complex.I := by rw [h, mul_one]
    have e2 : T Complex.I = ((-b : ℝ) : ℂ) + (a : ℂ) * Complex.I := by
      rw [h]; push_cast; linear_combination (b : ℂ) * Complex.I_mul_I
    rw [e1, e2, hL, hL]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  · have e1 : T 1 = ((-a : ℝ) : ℂ) + (b : ℂ) * Complex.I := by
      rw [h, mul_one]; simp; ring
    have e2 : T Complex.I = ((b : ℝ) : ℂ) + (a : ℂ) * Complex.I := by
      rw [h]; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; linear_combination (b : ℂ) * (-Complex.I_mul_I)
    rw [e1, e2, hL, hL]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring

/-- **Every element of `W` is conformal or anticonformal**, with the factor that preserves the hyperbolic length. -/
theorem conformal_W (g : W) (z : ℍ) : ∃ (d : ℂ) (T : ℂ →L[ℝ] ℂ), (g • z).im = z.im * ‖d‖ ∧ HasFDerivAt (cW g) T z ∧
    ((∀ v, T v = d * v) ∨ ∀ v, T v = -conj (d * v)) := by
  obtain ⟨s, hs⟩ := W_cases g
  obtain ⟨d, h1, h2⟩ := conformal_SL s z
  have h3 := h2.hasFDerivAt.restrictScalars ℝ
  rcases hs with hs | hs
  · refine ⟨d, _, by rw [hs.2, h1], h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_), Or.inl fun v => ?_⟩
    · show ((g • ofComplex w : ℍ) : ℂ) = _
      rw [hs.2]
    · simp [mul_comm]
  · have h4 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (z : ℂ) h3).neg
    refine ⟨d, _, by rw [hs.2, J_im, h1], h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_), Or.inr fun v => ?_⟩
    · show ((g • ofComplex w : ℍ) : ℂ) = _
      rw [hs.2, coe_J_smul]
      rfl
    · simp [mul_comm]

/-- An element of `W` on all the points in complex coordinates. -/
def cWN (g : W) (ζ : Fin M → ℂ) : Fin M → ℂ := fun k => cW g (ζ k)

theorem exN_smul (g : W) (G : (Fin M → ℍ) → ℂ) (ζ : Fin M → ℂ) : exN (fun z => G (g • z)) ζ = exN G (cWN g ζ) := by
  show G _ = G _
  congr 1
  funext k
  show g • ofComplex (ζ k) = ofComplex (cW g (ζ k))
  rw [cW, ofComplex_apply]

theorem cWN_cz (g : W) (z : Fin M → ℍ) : cWN g (cz z) = cz (g • z) := funext fun k => cW_coe g (z k)

/-- A function of class `C²` stays one after a common relabelling. -/
theorem _root_.RH.GravityLaw.ManyPoints.C2N.smul {G : (Fin M → ℍ) → ℂ} (h : C2N G) (g : W) : C2N fun z => G (g • z) := by
  have h1 : ContDiffOn ℝ 2 (cWN g) (upN M) := contDiffOn_pi.2 fun k =>
    (cW_smooth g).comp (contDiff_apply ℝ ℂ k).contDiffOn fun ζ hζ => hζ k
  refine (h.comp h1 fun ζ _ k => (g • ofComplex (ζ k)).im_pos).congr fun ζ _ => exN_smul g G ζ

theorem DD_comp {G : (Fin M → ℍ) → ℂ} (h : C2N G) (g : W) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) {T : ℂ →L[ℝ] ℂ}
    (hT : HasFDerivAt (cW g) T (z i)) :
    DD v i (fun z => G (g • z)) z = ((z i).im : ℂ) * fderiv ℝ (exN G) (cz (g • z)) (Pi.single i (T v)) := by
  have h1 : HasFDerivAt (cWN (M := M) g) (ContinuousLinearMap.pi fun k =>
      (fderiv ℝ (cW g) (z k)) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℂ) k) (cz z) := by
    refine hasFDerivAt_pi.2 fun k => ?_
    have h2 : HasFDerivAt (cW g) (fderiv ℝ (cW g) (z k)) (cz z k) :=
      (((cW_smooth g).differentiableOn two_ne_zero).differentiableAt (isOpen_upper.mem_nhds (z k).im_pos)).hasFDerivAt
    exact h2.comp (cz z) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℂ) k).hasFDerivAt
  have h2 := h.c1.diffAt (g • z)
  rw [← cWN_cz] at h2
  have h3 := h2.comp (cz z) h1
  rw [DD, show exN (fun z => G (g • z)) = exN G ∘ cWN g from funext (exN_smul g G), h3.fderiv, ContinuousLinearMap.comp_apply, cWN_cz]
  congr 2
  funext k
  simp only [ContinuousLinearMap.coe_pi', ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  by_cases hk : k = i
  · subst hk; rw [Pi.single_eq_same, Pi.single_eq_same, hT.fderiv]
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero]

/-- **The energy density at each point moves with a common relabelling.** -/
theorem gden_smul {G : (Fin M → ℍ) → ℂ} (h : C2N G) (g : W) (i : Fin M) (z : Fin M → ℍ) :
    gden i (fun z => G (g • z)) z = gden i G (g • z) := by
  obtain ⟨d, T, h1, h2, h3⟩ := conformal_W g (z i)
  let L : ℂ →L[ℝ] ℂ := (fderiv ℝ (exN G) (cz (g • z))) ∘L ContinuousLinearMap.single ℝ (fun _ : Fin M => ℂ) i
  have k := sum_sq_conformal L d T h3
  have hL : ∀ v, L v = fderiv ℝ (exN G) (cz (g • z)) (Pi.single i v) := fun v => rfl
  have hi : (((g • z) i).im : ℝ) = (z i).im * ‖d‖ := h1
  rw [gden, gden, DD_comp h g _ i z h2, DD_comp h g _ i z h2, DD, DD, hi, ← hL, ← hL, ← hL, ← hL]
  simp only [norm_mul, Complex.norm_real, norm_norm, Real.norm_of_nonneg (z i).im_pos.le]
  linear_combination ((z i).im) ^ 2 * k

theorem lapH_smul {G : (Fin M → ℍ) → ℂ} (h : C2N G) (g : W) (i : Fin M) (z : Fin M → ℍ) :
    lapH i (fun z => G (g • z)) z = lapH i G (g • z) := lapH_comp (β := fun _ z => g • z) (fun _ => isSym_W g) h i z

/-! ## 8. The core -/

/-- **The functions on which the unfolded Hamiltonian acts**: `C²` functions of `M` points of `ℍ` that a common relabelling multiplies by its
sign, with compact support up to common relabellings. -/
structure IsCoreU (G : (Fin M → ℍ) → ℂ) : Prop where
  smooth : C2N G
  odd : DiagOdd G
  cpt : ∃ K : Set (Fin M → ℍ), IsCompact K ∧ ∀ z, G z ≠ 0 → ∃ g : W, g • z ∈ K

theorem DiagOdd.eq {G : (Fin M → ℍ) → ℂ} (h : DiagOdd G) (g : W) : (fun z => G (g • z)) = fun z => (chi g : ℂ) * G z :=
  funext fun z => h g z

theorem _root_.RH.GravityLaw.ManyPoints.C2N.const_mul {G : (Fin M → ℍ) → ℂ} (h : C2N G) (c : ℂ) : C2N fun z => c * G z :=
  ContDiffOn.mul contDiffOn_const h

theorem lapH_const_mul {G : (Fin M → ℍ) → ℂ} (h : C2N G) (c : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    lapH i (fun z => c * G z) z = c * lapH i G z := by
  have e : ∀ v, DD v i (fun z => c * G z) = fun z => c * DD v i G z := fun v => funext fun z => DD_smul c h.c1 v i z
  rw [lapH_eq (h.const_mul c), lapH_eq h, e, e, DD_smul c (c1_DD h _ _), DD_smul c (c1_DD h _ _)]
  ring

theorem _root_.RH.GravityLaw.ManyPoints.C2N.add' {G H : (Fin M → ℍ) → ℂ} (h : C2N G) (h' : C2N H) : C2N fun z => G z + H z :=
  ContDiffOn.add h h'

theorem lapH_add {G H : (Fin M → ℍ) → ℂ} (h : C2N G) (h' : C2N H) (i : Fin M) (z : Fin M → ℍ) :
    lapH i (fun z => G z + H z) z = lapH i G z + lapH i H z := by
  have e : ∀ v, DD v i (fun z => G z + H z) = fun z => DD v i G z + DD v i H z := fun v => funext fun z => DD_add h.c1 h'.c1 v i z
  rw [lapH_eq (h.add' h'), lapH_eq h, lapH_eq h', e, e, DD_add (c1_DD h _ _) (c1_DD h' _ _),
    DD_add (c1_DD h _ _) (c1_DD h' _ _)]
  ring

/-- **The energy density of a function of the core is the same at relabelled configurations.** -/
theorem IsCoreU.gden_inv {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) (g : W) (i : Fin M) (z : Fin M → ℍ) : gden i G (g • z) = gden i G z := by
  rw [← gden_smul h.smooth, DiagOdd.eq h.odd, gden, gden, DD_smul _ h.smooth.c1, DD_smul _ h.smooth.c1, norm_mul, norm_mul, norm_chi,
    one_mul, one_mul]

theorem IsCoreU.lapH_odd {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) (g : W) (i : Fin M) (z : Fin M → ℍ) :
    lapH i G (g • z) = (chi g : ℂ) * lapH i G z := by
  rw [← lapH_smul h.smooth, DiagOdd.eq h.odd, lapH_const_mul h.smooth]

theorem conj_chi_mul (g : W) (a b : ℂ) : conj ((chi g : ℂ) * a) * ((chi g : ℂ) * b) = conj a * b := by
  rw [map_mul, Complex.conj_ofReal]
  linear_combination (conj a * b) * chi_sq' g

/-- A set of points that only finitely many relabellings of a compact set can reach. -/
def Reach (B : Set ℍ) : Prop := ∀ K : Set ℍ, IsCompact K → {g : W | ∃ z ∈ K, g • z ∈ B}.Finite

theorem reach_compact {B : Set ℍ} (hB : IsCompact B) : Reach B := fun _ hK => finite_meet hK hB

/-- The height of a relabelled point is at most the larger of the height and its inverse. -/
theorem im_smul_le (g : W) (z : ℍ) : (g • z).im ≤ max z.im (1 / z.im) := by
  have key : ∀ s : SL(2, ℤ), (s • z).im ≤ max z.im (1 / z.im) := fun s => by
    have hy := z.im_pos
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
    set c : ℤ := s 1 0 with hc
    set d : ℤ := s 1 1 with hd
    have e : Complex.normSq ((c : ℂ) * z + d) = (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by
      rw [Complex.normSq_apply]
      simp
      ring
    rw [e]
    by_cases h0 : c = 0
    · have h1 : d ≠ 0 := fun h => by
        have := s.det_coe
        rw [Matrix.det_fin_two] at this
        rw [← hc, ← hd, h0, h] at this
        simp at this
      have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        have h3 : 1 ≤ d ^ 2 := by have := Int.one_le_abs h1; nlinarith [sq_abs d, abs_nonneg d]
        exact_mod_cast h3
      refine le_max_of_le_left ?_
      rw [h0]
      simp only [Int.cast_zero, zero_mul, zero_add]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · have h2 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
        have h3 : 1 ≤ c ^ 2 := by have := Int.one_le_abs h0; nlinarith [sq_abs c, abs_nonneg c]
        exact_mod_cast h3
      refine le_max_of_le_right ?_
      rw [div_le_div_iff₀ (by positivity) hy]
      nlinarith [sq_nonneg (c * z.re + d : ℝ), mul_pos hy hy]
  obtain ⟨s, hs | hs⟩ := W_cases g
  · rw [hs.2]; exact key s
  · rw [hs.2, J_im]; exact key s

/-- The part of the closed table up to a height is compact. -/
theorem isCompact_low (C : ℝ) : IsCompact {z : ℍ | 0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq z ∧ z.im ≤ C} := by
  rw [isEmbedding_coe.isInducing.isCompact_iff]
  have e : UpperHalfPlane.coe '' {z : ℍ | 0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq z ∧ z.im ≤ C} =
      (Icc (0 : ℝ) (1 / 2) ×ℂ Icc 0 C) ∩ {w : ℂ | 1 ≤ Complex.normSq w} := by
    ext w
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff, Complex.mem_reProdIm, mem_Icc]
    constructor
    · rintro ⟨z, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨⟨⟨h1, h2⟩, z.im_pos.le, h4⟩, h3⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      rw [Complex.normSq_apply] at h5
      have h6 : 0 < w.im := lt_of_le_of_ne h3 fun h => by rw [← h] at h5; nlinarith
      exact ⟨⟨w, h6⟩, ⟨h1, h2, by rw [Complex.normSq_apply]; exact h5, h4⟩, rfl⟩
  rw [e]
  exact (isCompact_Icc.reProdIm isCompact_Icc).inter_right (isClosed_le continuous_const Complex.continuous_normSq)

/-- **Only finitely many relabellings of a compact set reach the table.** -/
theorem reach_tile : Reach tile := fun K hK => by
  have hc : ContinuousOn (fun z : ℍ => max z.im (1 / z.im)) K :=
    (continuous_im.max (continuous_const.div continuous_im fun z => z.im_pos.ne')).continuousOn
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc
  refine (finite_meet hK (isCompact_low C)).subset ?_
  rintro g ⟨z, hz, h1, h2, h3⟩
  exact ⟨z, hz, h1.le, h2.le, h3.le, (im_smul_le g z).trans (hC ⟨z, hz, rfl⟩)⟩

/-- **The support of a function of the core over such a set of positions of one point is compact.** -/
theorem IsCoreU.cpt_over {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) (j : Fin M) {B : Set ℍ} (hB : Reach B) :
    ∃ K : Set (Fin M → ℍ), IsCompact K ∧ ∀ z, z j ∈ B → z ∉ K → G z = 0 := by
  obtain ⟨K, hK, h1⟩ := h.cpt
  have hf := hB _ (hK.image (continuous_apply j))
  refine ⟨⋃ g ∈ {g : W | ∃ z ∈ (fun z : Fin M → ℍ => z j) '' K, g • z ∈ B}, (fun z => g • z) '' K,
    hf.isCompact_biUnion fun g _ => hK.image (continuous_const_smul g), fun z hz hn => ?_⟩
  by_contra h0
  obtain ⟨g, hg⟩ := h1 z h0
  refine hn (mem_iUnion₂.2 ⟨g⁻¹, ⟨_, ⟨_, hg, rfl⟩, ?_⟩, _, hg, inv_smul_smul g z⟩)
  show g⁻¹ • g • z j ∈ B
  rwa [inv_smul_smul]

/-! ## 9. Functions with a support that its relabellings do not meet -/

section glue

variable (K : Set (Fin M → ℍ)) (U : (Fin M → ℍ) → ℂ)

open Classical in
/-- The function of the core that is `U` on `K` and is carried to the relabelled copies of `K` with the sign. -/
def glue (z : Fin M → ℍ) : ℂ := if h : ∃ g : W, g • z ∈ K then (chi (Classical.choose h) : ℂ) * U (Classical.choose h • z) else 0

variable {K U} (hd : ∀ (g : W) (z : Fin M → ℍ), z ∈ K → g • z ∈ K → g = 1)
include hd

theorem glue_uniq {g h : W} {z : Fin M → ℍ} (hg : g • z ∈ K) (hh : h • z ∈ K) : h = g := by
  have := hd (h * g⁻¹) (g • z) hg (by rwa [mul_smul, inv_smul_smul])
  exact mul_inv_eq_one.1 this

theorem glue_of_mem {g : W} {z : Fin M → ℍ} (hg : g • z ∈ K) : glue K U z = (chi g : ℂ) * U (g • z) := by
  have he : ∃ g : W, g • z ∈ K := ⟨g, hg⟩
  rw [glue, dif_pos he, glue_uniq hd hg (Classical.choose_spec he)]

omit hd in
theorem glue_of_not {z : Fin M → ℍ} (h : ¬∃ g : W, g • z ∈ K) : glue K U z = 0 := by rw [glue, dif_neg h]

theorem glue_odd : DiagOdd (glue K U) := by
  intro g z
  show glue K U (g • z) = _
  by_cases h : ∃ a : W, a • z ∈ K
  · obtain ⟨a, ha⟩ := h
    have h1 : (a * g⁻¹) • g • z ∈ K := by rwa [mul_smul, inv_smul_smul]
    rw [glue_of_mem hd ha, glue_of_mem hd h1, mul_smul, inv_smul_smul]
    have h2 : (chi a : ℂ) = chi (a * g⁻¹) * chi g := by
      rw [← Complex.ofReal_mul, ← chi_mul, inv_mul_cancel_right]
    rw [h2]
    linear_combination (-(chi (a * g⁻¹) : ℂ) * U (a • z)) * chi_sq' g
  · rw [glue_of_not h, glue_of_not, mul_zero]
    rintro ⟨a, ha⟩
    exact h ⟨a * g, by rwa [mul_smul]⟩

variable (hK : IsCompact K) (h0 : ∀ z, z ∉ K → U z = 0) (j : Fin M)
include hK j

omit hd in
/-- Near a configuration only finitely many relabellings reach `K`. -/
theorem finite_near (z : Fin M → ℍ) (P : W → Prop) (hP : ∀ g, P g → g • z ∉ K) : ∀ᶠ w in 𝓝 z, ∀ g, P g → g • w ∉ K := by
  obtain ⟨L, hL, hzL⟩ := exists_compact_mem_nhds z
  have hf := finite_meet (hL.image (continuous_apply j)) (hK.image (continuous_apply j))
  have h1 : ∀ᶠ w in 𝓝 z, ∀ g ∈ {g : W | ∃ x ∈ (fun z : Fin M → ℍ => z j) '' L, g • x ∈ (fun z : Fin M → ℍ => z j) '' K},
      P g → g • w ∉ K := by
    refine (hf.eventually_all).2 fun g _ => ?_
    by_cases hg : P g
    · have h2 : ∀ᶠ w in 𝓝 z, g • w ∈ Kᶜ :=
        (continuous_const_smul g).continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds (hP g hg))
      exact h2.mono fun w hw _ => hw
    · exact Eventually.of_forall fun w h => absurd h hg
  filter_upwards [h1, hzL] with w hw hwL g hg hgK
  exact hw g ⟨_, ⟨w, hwL, rfl⟩, _, hgK, rfl⟩ hg hgK

include h0

theorem glue_near {g : W} {z : Fin M → ℍ} (hg : g • z ∈ K) : glue K U =ᶠ[𝓝 z] fun w => (chi g : ℂ) * U (g • w) := by
  filter_upwards [finite_near hK j z (fun h => h ≠ g) fun h hh hz => hh (glue_uniq hd hg hz)] with w hw
  by_cases h : ∃ a : W, a • w ∈ K
  · obtain ⟨a, ha⟩ := h
    obtain rfl : a = g := by by_contra hne; exact hw a hne ha
    exact glue_of_mem hd ha
  · rw [glue_of_not h, h0 _ fun h' => h ⟨g, h'⟩, mul_zero]

omit hd h0 in
theorem glue_near_zero {z : Fin M → ℍ} (h : ¬∃ g : W, g • z ∈ K) : glue K U =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [finite_near hK j z (fun _ => True) fun g _ hg => h ⟨g, hg⟩] with w hw
  exact glue_of_not fun ⟨g, hg⟩ => hw g trivial hg

/-- **It is in the core.** -/
theorem isCoreU_glue (hU : C2N U) : IsCoreU (glue K U) := by
  refine ⟨fun ζ hζ => ?_, glue_odd hd, K, hK, fun z hz => ?_⟩
  · obtain ⟨z, rfl⟩ := upN_cases hζ
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases h : ∃ g : W, g • z ∈ K
    · obtain ⟨g, hg⟩ := h
      exact (((hU.smul g).const_mul (chi g : ℂ)).contDiffAt (isOpen_upN.mem_nhds hζ)).congr_of_eventuallyEq
        (exN_eventually (glue_near hd hK h0 j hg))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (exN_eventually (glue_near_zero (U := U) hK j h))
  · by_contra h
    exact hz (glue_of_not h)

/-- Its energy density is that of `U`, carried along. -/
theorem gden_glue (hU : C2N U) (i : Fin M) (z : Fin M → ℍ) :
    (∀ g : W, g • z ∈ K → gden i (glue K U) z = gden i U (g • z)) ∧ ((¬∃ g : W, g • z ∈ K) → gden i (glue K U) z = 0) := by
  constructor
  · intro g hg
    have h1 := glue_near hd hK h0 j hg
    rw [gden, DD_congr h1, DD_congr h1, DD_smul _ (hU.smul g).c1, DD_smul _ (hU.smul g).c1, norm_mul, norm_mul, norm_chi, one_mul,
      one_mul]
    exact gden_smul hU g i z
  · intro h
    have h1 := glue_near_zero (U := U) hK j h
    rw [gden, DD_congr h1, DD_congr h1, DD_const, DD_const]
    simp

end glue

/-! ## 10. Integration by parts in a gauge -/

/-- A continuous function that vanishes off a compact set on `S` is square-integrable and integrable on `S`. -/
theorem memLp_cpt {S : Set (Fin M → ℍ)} (hS : MeasurableSet S) {f : (Fin M → ℍ) → ℂ} (hf : Continuous f) {K : Set (Fin M → ℍ)}
    (hK : IsCompact K) (h0 : ∀ z ∈ S, z ∉ K → f z = 0) :
    MemLp f 2 ((volN M).restrict S) ∧ Integrable f ((volN M).restrict S) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ᵐ z ∂(volN M).restrict S, ‖f z‖ ≤ ‖K.indicator (fun _ => C) z‖ := by
    filter_upwards [ae_restrict_mem hS] with z hz
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]; exact (hC z h).trans (le_abs_self C)
    · rw [h0 z hz h, norm_zero]; exact norm_nonneg _
  have hfin : (volN M).restrict S K ≠ ⊤ := ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top).ne
  have h2 : ∀ p : ℝ≥0∞, MemLp f p ((volN M).restrict S) := fun p =>
    (memLp_indicator_const p hK.measurableSet C (Or.inr hfin)).mono hf.aestronglyMeasurable hb
  exact ⟨h2 2, memLp_one_iff_integrable.1 (h2 1)⟩

theorem DD_zero_off {S : Set (Fin M → ℍ)} (hS : IsOpen S) {f : (Fin M → ℍ) → ℂ} {K : Set (Fin M → ℍ)} (hK : IsCompact K)
    (h0 : ∀ z ∈ S, z ∉ K → f z = 0) (v : ℂ) (i : Fin M) : ∀ z ∈ S, z ∉ K → DD v i f z = 0 := fun z hz hn => by
  have h : f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hS.mem_nhds hz, hK.isClosed.isOpen_compl.mem_nhds hn] with w a b using h0 w a b
  rw [DD_congr h, DD_const]

/-- **Integration by parts at the point `i`**, over a product set in which that point is free. -/
theorem ibp_set {A : Fin M → Set ℍ} {i : Fin M} (hAi : A i = univ) (hA : ∀ k, IsOpen (A k)) {P : (Fin M → ℍ) → ℂ} (hP : C1N P)
    (v : ℂ) {K : Set (Fin M → ℍ)} (hK : IsCompact K) (h0 : ∀ z ∈ Set.pi univ A, z ∉ K → P z = 0) :
    ∫ z in Set.pi univ A, (DD v i P z - v.im * P z) ∂(volN M) = 0 := by
  have hS : IsOpen (Set.pi univ A) := isOpen_set_pi finite_univ fun k _ => hA k
  have hi := (memLp_cpt hS.measurableSet (f := fun z => DD v i P z - v.im * P z) ((hP.continuous_DD v i).sub (continuous_const.mul hP.continuous)) hK
    fun z hz hn => by rw [DD_zero_off hS hK h0 v i z hz hn, h0 z hz hn, mul_zero, sub_zero]).2
  rw [restrict_pi] at hi ⊢
  refine ibp_pi hAi (fun k => (hA k).measurableSet) hP v (fun z hz => ?_) hi
  refine ⟨_, hK.image (continuous_apply i), fun w hw => h0 _ (fun k _ => ?_) fun h => hw ⟨_, h, by simp⟩⟩
  by_cases hk : k = i
  · subst hk; rw [hAi]; trivial
  · rw [Function.update_of_ne hk]; exact hz k hk

theorem isOpen_gfac (j i : Fin M) : IsOpen (gfac j i) := by
  unfold gfac; split_ifs; exacts [isOpen_tile, isOpen_univ]

/-- In the gauge at another point. -/
theorem ibp_gauge {i k : Fin M} (hik : i ≠ k) {P : (Fin M → ℍ) → ℂ} (hP : C1N P) (v : ℂ) {K : Set (Fin M → ℍ)} (hK : IsCompact K)
    (h0 : ∀ z ∈ gset k, z ∉ K → P z = 0) : ∫ z, (DD v i P z - v.im * P z) ∂muG k = 0 := by
  have := ibp_set (A := gfac k) (i := i) (by simp [gfac, hik]) (isOpen_gfac k) hP v hK (by rwa [← gset_eq_pi])
  rwa [← gset_eq_pi] at this

/-- For a function with compact support inside the gauge. -/
theorem ibp_inside {j : Fin M} (i : Fin M) {P : (Fin M → ℍ) → ℂ} (hP : C1N P) (v : ℂ) {K : Set (Fin M → ℍ)} (hK : IsCompact K)
    (hKj : K ⊆ gset j) (h0 : ∀ z, z ∉ K → P z = 0) : ∫ z, (DD v i P z - v.im * P z) ∂muG j = 0 := by
  have := ibp_set (A := fun _ : Fin M => univ) (i := i) rfl (fun _ => isOpen_univ) hP v hK fun z _ => h0 z
  rw [Set.pi_univ, Measure.restrict_univ] at this
  rw [← this]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have hn : z ∉ K := fun h => hz (hKj h)
  rw [h0 z hn, DD_zero_off isOpen_univ hK (fun z _ => h0 z) v i z trivial hn, mul_zero, sub_zero]

theorem continuous_lapH {G : (Fin M → ℍ) → ℂ} (h : C2N G) (i : Fin M) : Continuous (lapH i G) := by
  rw [funext (lapH_eq h i)]
  exact (((c1_DD h _ i).continuous_DD _ i).add ((c1_DD h _ i).continuous_DD _ i) |>.sub (h.c1.continuous_DD _ i)).neg

theorem lapH_zero_off {S : Set (Fin M → ℍ)} (hS : IsOpen S) {G : (Fin M → ℍ) → ℂ} (h : C2N G) {K : Set (Fin M → ℍ)} (hK : IsCompact K)
    (h0 : ∀ z ∈ S, z ∉ K → G z = 0) (i : Fin M) : ∀ z ∈ S, z ∉ K → lapH i G z = 0 := fun z hz hn => by
  rw [lapH_eq h, DD_zero_off hS hK (DD_zero_off hS hK h0 _ i) _ i z hz hn, DD_zero_off hS hK (DD_zero_off hS hK h0 _ i) _ i z hz hn,
    DD_zero_off hS hK h0 _ i z hz hn]
  simp

theorem continuous_gden {G : (Fin M → ℍ) → ℂ} (h : C1N G) (i : Fin M) : Continuous (gden i G) :=
  ((h.continuous_DD _ i).norm.pow 2).add ((h.continuous_DD _ i).norm.pow 2)

/-- Green's identity in the gauge at another point. -/
theorem green_gauge {i k : Fin M} (hik : i ≠ k) {G : (Fin M → ℍ) → ℂ} (h : C2N G) {K : Set (Fin M → ℍ)} (hK : IsCompact K)
    (h0 : ∀ z ∈ gset k, z ∉ K → G z = 0) : ∫ z, (conj (G z) * lapH i G z - gden i G z) ∂muG k = 0 := by
  have hP : ∀ v, C1N fun z => conj (G z) * DD v i G z := fun v => h.c1.star.mul (c1_DD h v i)
  have h1 : ∀ v, ∀ z ∈ gset k, z ∉ K → conj (G z) * DD v i G z = 0 := fun v z hz hn => by rw [h0 z hz hn, map_zero, zero_mul]
  have e : ∀ v, Integrable (fun z => DD v i (fun z => conj (G z) * DD v i G z) z - v.im * (conj (G z) * DD v i G z)) (muG k) := fun v =>
    (memLp_cpt (isOpen_gset k).measurableSet
      (f := fun z => DD v i (fun z => conj (G z) * DD v i G z) z - v.im * (conj (G z) * DD v i G z)) (((hP v).continuous_DD v i).sub (continuous_const.mul (hP v).continuous)) hK
      fun z hz hn => by rw [DD_zero_off (isOpen_gset k) hK (h1 v) v i z hz hn, h1 v z hz hn, mul_zero, sub_zero]).2
  have h2 := integral_add (e 1) (e Complex.I)
  rw [ibp_gauge hik (hP 1) 1 hK (h1 1), ibp_gauge hik (hP _) Complex.I hK (h1 _), add_zero] at h2
  rw [← neg_eq_zero, ← integral_neg, ← h2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [green_point h i z]
  simp only [Complex.one_im, Complex.I_im, Complex.ofReal_zero, Complex.ofReal_one]
  ring

/-- **Green's identity on the core, in every gauge and at every point**: `∫ Ḡ (−y_i²Δ_i G) = ∫ |∇_i G|²`. The point held in the table is no
exception: for two or more points the gauge can be moved to another point, for one point it is Green's identity on the table. -/
theorem IsCoreU.green {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) (i j : Fin M) :
    ∫ z, conj (G z) * lapH i G z ∂muG j = ∫ z, (gden i G z : ℂ) ∂muG j := by
  have hint : ∀ j, Integrable (fun z => conj (G z) * lapH i G z) (muG j) ∧ Integrable (fun z => (gden i G z : ℂ)) (muG j) := fun j => by
    obtain ⟨K, hK, h0⟩ := h.cpt_over j reach_tile
    refine ⟨(memLp_cpt (isOpen_gset j).measurableSet (f := fun z => conj (G z) * lapH i G z) (h.smooth.c1.star.continuous.mul (continuous_lapH h.smooth i)) hK fun z hz hn => ?_).2,
      (memLp_cpt (isOpen_gset j).measurableSet (Complex.continuous_ofReal.comp (continuous_gden h.smooth.c1 i)) hK fun z hz hn => ?_).2⟩
    · rw [h0 z hz hn, map_zero, zero_mul]
    · simp only [Function.comp_apply, gden]
      rw [DD_zero_off (isOpen_gset j) hK h0 _ i z hz hn, DD_zero_off (isOpen_gset j) hK h0 _ i z hz hn]
      simp
  by_cases hk : ∃ k, i ≠ k
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨K, hK, h0⟩ := h.cpt_over k reach_tile
    have h1 := green_gauge hk h.smooth hK h0
    rw [integral_sub (hint k).1 (hint k).2, sub_eq_zero] at h1
    have e1 := (isFundamentalDomain_gset j).setIntegral_eq (isFundamentalDomain_gset k) (f := fun z => conj (G z) * lapH i G z) fun g z => by
      show conj (G (g • z)) * lapH i G (g • z) = _
      rw [h.lapH_odd, show G (g • z) = _ from h.odd g z, conj_chi_mul]
    have e2 := (isFundamentalDomain_gset j).setIntegral_eq (isFundamentalDomain_gset k) (f := fun z => (gden i G z : ℂ)) fun g z => by
      show ((gden i G (g • z) : ℝ) : ℂ) = _
      rw [h.gden_inv]
    exact e1.trans (h1.trans e2.symm)
  · push Not at hk
    have hM : muG j = muN M := by
      rw [muN_eq_restrict j, Measure.restrict_eq_self_of_ae_mem]
      exact (ae_restrict_mem (isOpen_gset j).measurableSet).mono fun z hz k => by rw [← hk k, hk j]; exact hz
    have hj := hint j
    rw [hM] at hj ⊢
    refine integral_slice_eq hj.1 hj.2 i fun z _ h1 h2 => ?_
    have e : ∀ w : ℍ, G (Function.update z i w) = sl (exN G) (cz z) i w := fun w => by rw [← F_update, exN_cz]
    have el : ∀ w : ℍ, lapH i G (Function.update z i w) = RH.Paths.Scattering.hypLap (sl (exN G) (cz z) i) w := fun w => by
      have h3 : lapH i G (Function.update z i w) = lapAt i (exN G) (Function.update z i w) := by
        rw [lapAt_eq_lapH]; simp only [exN_cz]
      rw [h3, lapAt, sl_update, Function.update_self]
    have eg : ∀ w : ℍ, gden i G (Function.update z i w) = eden (sl (exN G) (cz z) i) w := fun w => by
      rw [gden, ← Dx_exN h.smooth.c1, ← Dy_exN h.smooth.c1, Dx, Dy, sl_update, Function.update_self, eden, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg w.im_pos.le]
      ring
    simp only [e, el, eg] at h1 h2 ⊢
    refine green_tile (sl_contDiffOn h.smooth (cz_mem z) i) (odd_walls fun g w => ?_) h2 h1
    show sl (exN G) (cz z) i ((g • w : ℍ) : ℂ) = _ * sl (exN G) (cz z) i w
    rw [← e, ← e, ← h.odd g]
    congr 1
    funext k
    rw [← hk k]; simp

/-! ## 11. Tests -/

theorem isOpenEmbedding_cz : Topology.IsOpenEmbedding (cz : (Fin M → ℍ) → Fin M → ℂ) := by
  refine ⟨⟨isInducing_cz, fun a b h => funext fun k => UpperHalfPlane.ext (congrFun h k)⟩, ?_⟩
  have : range (cz : (Fin M → ℍ) → Fin M → ℂ) = upN M := by
    ext ζ
    exact ⟨by rintro ⟨z, rfl⟩; exact cz_mem z, fun h => by obtain ⟨z, rfl⟩ := upN_cases h; exact ⟨z, rfl⟩⟩
  rw [this]; exact isOpen_upN

/-- A test function in the gauge at `j`: real, `C²`, with compact support in the open gauge. -/
structure IsTest (j : Fin M) (K : Set (Fin M → ℍ)) (U : (Fin M → ℍ) → ℂ) : Prop where
  smooth : C2N U
  real : ∀ z, conj (U z) = U z
  cpt : IsCompact K
  inside : K ⊆ gset j
  off : ∀ z, z ∉ K → U z = 0

/-- **A locally integrable function that is orthogonal to all test functions is zero.** -/
theorem ae_zero_of_test (j : Fin M) {f : (Fin M → ℍ) → ℂ} (hf : LocallyIntegrable f (muG j))
    (h : ∀ K U, IsTest j K U → ∫ z, U z * f z ∂muG j = 0) : f =ᵐ[muG j] 0 := by
  have he := isOpenEmbedding_cz (M := M)
  have hm := he.measurableEmbedding
  let O : Set (Fin M → ℂ) := cz '' gset j
  have hO : IsOpen O := he.isOpenMap _ (isOpen_gset j)
  have hf' : ∀ z, f (fun k => ofComplex (cz z k)) = f z := fun z => congrArg f (funext fun k => ofComplex_apply (z k))
  have h1 : LocallyIntegrableOn (fun ζ : Fin M → ℂ => f fun k => ofComplex (ζ k)) O ((muG j).map cz) := by
    rw [locallyIntegrableOn_iff hO.isLocallyClosed]
    intro K hKO hK
    rw [hm.integrableOn_map_iff]
    refine (hf.integrableOn_isCompact ((he.isInducing.isCompact_preimage_iff (hKO.trans (image_subset_range _ _))).2 hK)).congr
      (ae_of_all _ fun z => (hf' z).symm)
  have h2 := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun g hg hgc hgO => by
    rw [hm.integral_map]
    have hK : IsCompact (cz ⁻¹' tsupport g : Set (Fin M → ℍ)) :=
      (he.isInducing.isCompact_preimage_iff (hgO.trans (image_subset_range _ _))).2 hgc
    have h3 := h (cz ⁻¹' tsupport g) (fun z => ((g (cz z) : ℝ) : ℂ)) ⟨?_, fun z => Complex.conj_ofReal _, hK, ?_, fun z hz => ?_⟩
    · rw [← h3]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show g (cz z) • f _ = _
      rw [hf', Complex.real_smul]
    · exact C2N_cz (F := fun ζ => ((g ζ : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp (contDiff_infty.1 hg 2)).contDiffOn
    · intro z hz
      obtain ⟨w, hw, e⟩ := hgO hz
      rwa [he.injective e] at hw
    · rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero]
  rw [hm.ae_map_iff] at h2
  filter_upwards [h2, ae_restrict_mem (isOpen_gset j).measurableSet] with z a b
  rw [← hf']
  exact a ⟨z, b, rfl⟩

/-- **A `C²` function with compact support inside the open gauge**, carried to all the copies of its support, is in the core, and in the gauge it
is the function. -/
theorem core_of_inside {j : Fin M} {K : Set (Fin M → ℍ)} {U : (Fin M → ℍ) → ℂ} (hU : C2N U) (hK : IsCompact K) (hKj : K ⊆ gset j)
    (h0 : ∀ z, z ∉ K → U z = 0) : IsCoreU (glue K U) ∧ ∀ z ∈ gset j, glue K U z = U z := by
  have hd : ∀ (g : W) (z : Fin M → ℍ), z ∈ K → g • z ∈ K → g = 1 := fun g z hz hg => smul_mem_gset (hKj hz) (hKj hg)
  refine ⟨isCoreU_glue hd hK h0 j hU, fun z hz => ?_⟩
  by_cases hk : ∃ g : W, g • z ∈ K
  · obtain ⟨g, hg⟩ := hk
    obtain rfl := smul_mem_gset hz (hKj hg)
    rw [glue_of_mem hd hg, chi_one, one_smul]; simp
  · rw [glue_of_not hk, h0 _ fun hz => hk ⟨1, by rwa [one_smul]⟩]

theorem IsTest.core {j : Fin M} {K : Set (Fin M → ℍ)} {U : (Fin M → ℍ) → ℂ} (h : IsTest j K U) :
    IsCoreU (glue K U) ∧ ∀ z ∈ gset j, glue K U z = U z := core_of_inside h.smooth h.cpt h.inside h.off

/-! ## 12. The energy form -/

/-- **The core of the unfolded lattice** of `M` points. -/
def CoreU (M : ℕ) : Submodule ℂ ((Fin M → ℍ) → ℂ) where
  carrier := {G | IsCoreU G}
  zero_mem' := ⟨contDiffOn_const, fun g z => by simp, ∅, isCompact_empty, fun z hz => absurd rfl hz⟩
  add_mem' := fun {F G} hF hG => by
    obtain ⟨K, hK, h1⟩ := hF.cpt
    obtain ⟨K', hK', h2⟩ := hG.cpt
    refine ⟨hF.smooth.add' hG.smooth, fun g z => ?_, K ∪ K', hK.union hK', fun z hz => ?_⟩
    · show F _ + G _ = _ * (F z + G z)
      rw [hF.odd, hG.odd]; ring
    · by_cases h : F z = 0
      · have h' : G z ≠ 0 := fun h' => hz (by show F z + G z = 0; rw [h, h', add_zero])
        obtain ⟨g, hg⟩ := h2 z h'
        exact ⟨g, Or.inr hg⟩
      · obtain ⟨g, hg⟩ := h1 z h
        exact ⟨g, Or.inl hg⟩
  smul_mem' := fun c F hF => by
    obtain ⟨K, hK, h1⟩ := hF.cpt
    refine ⟨hF.smooth.const_mul c, fun g z => ?_, K, hK, fun z hz => h1 z fun h => hz ?_⟩
    · show c * F _ = _ * (c * F z)
      rw [hF.odd]; ring
    · show c * F z = 0
      rw [h, mul_zero]

/-- The two directions: `∂_x` for `true`, `∂_y` for `false`. -/
def dir (b : Bool) : ℂ := if b then 1 else Complex.I

/-- The components of a function: the function, its derivatives at each point, and its products with the distances of neighbours. -/
abbrev CompU (M : ℕ) := Option (Fin M × Bool) ⊕ Fin M

/-- The components of `(G, ∇G, √ε d(z_i, z_{i+1}) G)`. -/
def compU (ε : ℝ) (G : (Fin M → ℍ) → ℂ) : CompU M → (Fin M → ℍ) → ℂ
  | Sum.inl none => G
  | Sum.inl (some (i, b)) => DD (dir b) i G
  | Sum.inr i => fun z => ((√ε * gap i z : ℝ) : ℂ) * G z

theorem continuous_couplingN : Continuous (coupling : (Fin M → ℍ) → ℝ) := continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2

theorem IsCoreU.memc {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) (ε : ℝ) (j : Fin M) (c : CompU M) : MemLp (compU ε G c) 2 (muG j) := by
  obtain ⟨K, hK, h0⟩ := h.cpt_over j reach_tile
  have hS := (isOpen_gset j).measurableSet
  rcases c with (_ | ⟨i, b⟩) | i
  · exact (memLp_cpt hS h.smooth.c1.continuous hK h0).1
  · exact (memLp_cpt hS (h.smooth.c1.continuous_DD _ _) hK (DD_zero_off (isOpen_gset j) hK h0 _ _)).1
  · exact (memLp_cpt hS (f := fun z => ((√ε * gap i z : ℝ) : ℂ) * G z)
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_gap i))).mul h.smooth.c1.continuous) hK
      fun z hz hn => by rw [h0 z hz hn, mul_zero]).1

theorem continuous_hamH {G : (Fin M → ℍ) → ℂ} (h : C2N G) (ε : ℝ) : Continuous (hamH ε G) :=
  (continuous_finsetSum _ fun i _ => continuous_lapH h i).add
    (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_couplingN).mul h.c1.continuous))

theorem IsCoreU.memH {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) (ε : ℝ) (j : Fin M) : MemLp (hamH ε G) 2 (muG j) := by
  obtain ⟨K, hK, h0⟩ := h.cpt_over j reach_tile
  refine (memLp_cpt (isOpen_gset j).measurableSet (continuous_hamH h.smooth ε) hK fun z hz hn => ?_).1
  rw [hamH, h0 z hz hn, Finset.sum_eq_zero fun i _ => lapH_zero_off (isOpen_gset j) h.smooth hK h0 i z hz hn]
  simp

theorem IsCoreU.memL {G : (Fin (M + 1) → ℍ) → ℂ} (h : IsCoreU G) (i : Fin (M + 1)) : MemLp (lapH i G) 2 (muU M) := by
  obtain ⟨K, hK, h0⟩ := h.cpt_over 0 reach_tile
  exact (memLp_cpt (isOpen_gset 0).measurableSet (continuous_lapH h.smooth i) hK (lapH_zero_off (isOpen_gset 0) h.smooth hK h0 i)).1

theorem compU_add {F G : (Fin M → ℍ) → ℂ} (hF : C1N F) (hG : C1N G) (ε : ℝ) (c : CompU M) (z : Fin M → ℍ) :
    compU ε (F + G) c z = compU ε F c z + compU ε G c z := by
  rcases c with (_ | ⟨i, b⟩) | i
  · rfl
  · exact DD_add hF hG _ _ _
  · exact mul_add _ _ _

theorem compU_smul (a : ℂ) {F : (Fin M → ℍ) → ℂ} (hF : C1N F) (ε : ℝ) (c : CompU M) (z : Fin M → ℍ) :
    compU ε (a • F) c z = a * compU ε F c z := by
  rcases c with (_ | ⟨i, b⟩) | i
  · rfl
  · exact DD_smul a hF _ _ _
  · show _ * (a * F z) = a * (_ * F z); ring


/-- A component as a vector of the state space. -/
def cvU (ε : ℝ) (c : CompU (N + 1)) : CoreU (N + 1) →ₗ[ℂ] HU N where
  toFun F := (IsCoreU.memc F.2 ε 0 c).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => compU_add (IsCoreU.smooth F.2).c1 (IsCoreU.smooth G.2).c1 ε c z)
  map_smul' a F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => compU_smul a (IsCoreU.smooth F.2).c1 ε c z)

theorem cvU_ae (ε : ℝ) (c : CompU (N + 1)) (F : CoreU (N + 1)) : (cvU ε c F : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] compU ε F.1 c :=
  (IsCoreU.memc F.2 ε 0 c).coeFn_toLp

/-- **A function of the core as a state.** -/
def stU : CoreU (N + 1) →ₗ[ℂ] HU N := cvU 0 (Sum.inl none)

theorem stU_ae (F : CoreU (N + 1)) : (stU F : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] F.1 := cvU_ae 0 _ F

theorem cvU_none (ε : ℝ) (F : CoreU (N + 1)) : cvU ε (Sum.inl none) F = stU F := rfl

/-- The differential expression `hamH ε` on a function of the core, as a state. -/
def hvU (ε : ℝ) (F : CoreU (N + 1)) : HU N := (IsCoreU.memH F.2 ε 0).toLp _

theorem hvU_ae (ε : ℝ) (F : CoreU (N + 1)) : (hvU ε F : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] hamH ε F.1 :=
  (IsCoreU.memH F.2 ε 0).coeFn_toLp

/-- The Laplacian at one point on the core. -/
def lvU (i : Fin (N + 1)) : CoreU (N + 1) →ₗ[ℂ] HU N where
  toFun F := (IsCoreU.memL F.2 i).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => lapH_add (IsCoreU.smooth F.2) (IsCoreU.smooth G.2) i z)
  map_smul' a F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => lapH_const_mul (IsCoreU.smooth F.2) a i z)

theorem lvU_ae (i : Fin (N + 1)) (F : CoreU (N + 1)) : (lvU i F : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] lapH i F.1 :=
  (IsCoreU.memL F.2 i).coeFn_toLp

theorem inner_ae {F G : HU N} {f g : (Fin (N + 1) → ℍ) → ℂ} (hF : (F : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] f)
    (hG : (G : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] g) : ⟪F, G⟫_ℂ = ∫ z, conj (f z) * g z ∂muU N := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with z a b
  rw [a, b, RCLike.inner_apply, mul_comm]

/-- **Green's identity for two functions of the core.** -/
theorem green_coreU (ε : ℝ) (i : Fin (N + 1)) (F K : CoreU (N + 1)) : ⟪stU F, lvU i K⟫_ℂ =
    ⟪cvU ε (Sum.inl (some (i, true))) F, cvU ε (Sum.inl (some (i, true))) K⟫_ℂ +
      ⟪cvU ε (Sum.inl (some (i, false))) F, cvU ε (Sum.inl (some (i, false))) K⟫_ℂ := by
  refine polarize stU (lvU i) (cvU ε (Sum.inl (some (i, true)))) (cvU ε (Sum.inl (some (i, false)))) (fun F => ?_) F K
  have hF : IsCoreU F.1 := F.2
  rw [inner_ae (stU_ae F) (lvU_ae i F), inner_ae (cvU_ae ε _ F) (cvU_ae ε _ F), inner_ae (cvU_ae ε _ F) (cvU_ae ε _ F), hF.green i 0]
  have hi : ∀ b, Integrable (fun z => conj (compU ε F.1 (Sum.inl (some (i, b))) z) * compU ε F.1 (Sum.inl (some (i, b))) z) (muU N) :=
    fun b => (hF.memc ε 0 _).star.integrable_mul (hF.memc ε 0 _)
  rw [← integral_add (hi true) (hi false)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [compU, dir, gden, Complex.conj_mul']
  push_cast
  simp

/-- The space of vectors `(f, ∇f, √ε d f)`. -/
abbrev GSU (N : ℕ) : Type := PiLp 2 fun _ : CompU (N + 1) => HU N

/-- `F ↦ (F, ∇F, √ε d(z_i, z_{i+1}) F)` on the core. -/
def grU (ε : ℝ) : CoreU (N + 1) →ₗ[ℂ] GSU N where
  toFun F := WithLp.toLp 2 fun c => cvU ε c F
  map_add' F G := by ext1 c; exact map_add (cvU ε c) F G
  map_smul' a F := by ext1 c; exact map_smul (cvU ε c) a F

/-- **The form domain of the unfolded lattice** at the coupling `ε`: the closure of the core for the norm
`‖F‖² + ∑_i ‖∇_i F‖² + ε ∫ (∑_i d(z_i, z_{i+1})²) |F|²`. -/
def QU (N : ℕ) (ε : ℝ) : Submodule ℂ (GSU N) := (LinearMap.range (grU (N := N) ε)).topologicalClosure

instance (ε : ℝ) : CompleteSpace (QU N ε) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- A function of the core in the form domain. -/
def toQU (ε : ℝ) : CoreU (N + 1) →ₗ[ℂ] QU N ε := (grU ε).codRestrict (QU N ε) fun F => Submodule.le_topologicalClosure _ ⟨F, rfl⟩

theorem toQU_apply (ε : ℝ) (F : CoreU (N + 1)) (c : CompU (N + 1)) : (toQU ε F : GSU N) c = cvU ε c F := rfl

theorem QU_induction {ε : ℝ} {P : GSU N → Prop} (hc : IsClosed {u | P u}) (h : ∀ F : CoreU (N + 1), P (grU ε F)) (u : QU N ε) : P u := by
  have h1 : (QU N ε : Set (GSU N)) ⊆ {u | P u} := by
    rw [QU, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ hc
    rintro _ ⟨F, rfl⟩
    exact h F
  exact h1 u.2

theorem continuous_compU (c : CompU (N + 1)) : Continuous fun u : GSU N => u c :=
  (PiLp.proj 2 (fun _ : CompU (N + 1) => HU N) c : GSU N →L[ℂ] HU N).continuous

/-- The embedding of the form domain in the state space. -/
def embU (N : ℕ) (ε : ℝ) : QU N ε →L[ℂ] HU N :=
  (PiLp.proj 2 (fun _ : CompU (N + 1) => HU N) (Sum.inl none) : GSU N →L[ℂ] HU N) ∘L (QU N ε).subtypeL

theorem embU_apply {ε : ℝ} (u : QU N ε) : embU N ε u = (u : GSU N) (Sum.inl none) := rfl

theorem embU_toQU (ε : ℝ) (F : CoreU (N + 1)) : embU N ε (toQU ε F) = stU F := rfl

/-- **The energy of the unfolded lattice** on its form domain: `∑_i ‖∇_i u‖² + ∑_i ‖√ε d(z_i, z_{i+1}) u‖²`. -/
def energyU (ε : ℝ) (u : QU N ε) : ℝ :=
  ∑ i, (‖(u : GSU N) (Sum.inl (some (i, true)))‖ ^ 2 + ‖(u : GSU N) (Sum.inl (some (i, false)))‖ ^ 2) +
    ∑ i, ‖(u : GSU N) (Sum.inr i)‖ ^ 2

theorem inner_GSU (u v : GSU N) : ⟪u, v⟫_ℂ = ⟪u (Sum.inl none), v (Sum.inl none)⟫_ℂ +
    ∑ i, (⟪u (Sum.inl (some (i, true))), v (Sum.inl (some (i, true)))⟫_ℂ +
      ⟪u (Sum.inl (some (i, false))), v (Sum.inl (some (i, false)))⟫_ℂ) + ∑ i, ⟪u (Sum.inr i), v (Sum.inr i)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

theorem norm_QU {ε : ℝ} (u : QU N ε) : ‖u‖ ^ 2 = ‖embU N ε u‖ ^ 2 + energyU ε u := by
  rw [Submodule.coe_norm, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, energyU, ← add_assoc]
  simp only [Fintype.sum_bool]
  rfl

theorem energyU_nonneg {ε : ℝ} (u : QU N ε) : 0 ≤ energyU ε u := by unfold energyU; positivity

theorem embU_contr {ε : ℝ} (u : QU N ε) : ‖embU N ε u‖ ≤ ‖u‖ := by
  have h := norm_QU u
  exact le_of_sq_le_sq (by linarith [energyU_nonneg u]) (norm_nonneg _)

/-- **On the core the form is the form of `1 + hamH ε`.** -/
theorem inner_grU {ε : ℝ} (hε : 0 ≤ ε) (F K : CoreU (N + 1)) : ⟪grU ε F, grU ε K⟫_ℂ = ⟪stU F, stU K + hvU ε K⟫_ℂ := by
  have hF : IsCoreU F.1 := F.2
  have hK : IsCoreU K.1 := K.2
  have h1 : ∀ i, ⟪cvU ε (Sum.inr i) F, cvU ε (Sum.inr i) K⟫_ℂ = ∫ z, ((ε * gap i z ^ 2 : ℝ) : ℂ) * (conj (F.1 z) * K.1 z) ∂muU N := fun i => by
    rw [inner_ae (cvU_ae ε _ F) (cvU_ae ε _ K)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [compU, map_mul, Complex.conj_ofReal]
    have : ((√ε : ℝ) : ℂ) * ((√ε : ℝ) : ℂ) = ε := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε]
    push_cast
    linear_combination ((gap i z : ℂ) ^ 2 * (conj (F.1 z) * K.1 z)) * this
  have hi1 : ∀ i, Integrable (fun z => ((ε * gap i z ^ 2 : ℝ) : ℂ) * (conj (F.1 z) * K.1 z)) (muU N) := fun i => by
    refine ((hF.memc ε 0 (Sum.inr i)).star.integrable_mul (hK.memc ε 0 (Sum.inr i))).congr (ae_of_all _ fun z => ?_)
    show conj (compU ε F.1 (Sum.inr i) z) * compU ε K.1 (Sum.inr i) z = _
    simp only [compU, map_mul, Complex.conj_ofReal]
    have : ((√ε : ℝ) : ℂ) * ((√ε : ℝ) : ℂ) = ε := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε]
    push_cast
    linear_combination ((gap i z : ℂ) ^ 2 * (conj (F.1 z) * K.1 z)) * this
  have hi2 : ∀ i, Integrable (fun z => conj (F.1 z) * lapH i K.1 z) (muU N) := fun i =>
    (hF.memc 0 0 (Sum.inl none)).star.integrable_mul (hK.memL i)
  have h2 : ⟪stU F, hvU ε K⟫_ℂ = ∑ i, ⟪stU F, lvU i K⟫_ℂ + ∑ i, ⟪cvU ε (Sum.inr i) F, cvU ε (Sum.inr i) K⟫_ℂ := by
    simp only [h1, fun i => inner_ae (stU_ae F) (lvU_ae i K)]
    rw [inner_ae (stU_ae F) (hvU_ae ε K), ← integral_finsetSum _ fun i _ => hi1 i, ← integral_finsetSum _ fun i _ => hi2 i,
      ← integral_add (integrable_finsetSum _ fun i _ => hi2 i) (integrable_finsetSum _ fun i _ => hi1 i)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hamH, coupling]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
    push_cast
    ring
  rw [inner_GSU, inner_add_right, h2]
  simp only [fun i => green_coreU ε i F K]
  rw [← add_assoc]
  rfl

theorem inner_toQU {ε : ℝ} (hε : 0 ≤ ε) (u : QU N ε) (K : CoreU (N + 1)) : ⟪u, toQU ε K⟫_ℂ = ⟪embU N ε u, stU K + hvU ε K⟫_ℂ := by
  refine QU_induction (P := fun u : GSU N => ⟪u, grU ε K⟫_ℂ = ⟪u (Sum.inl none), stU K + hvU ε K⟫_ℂ) ?_ (fun F => inner_grU hε F K) u
  exact isClosed_eq (continuous_id.inner continuous_const) ((continuous_compU _).inner continuous_const)

/-! ## 13. The components are those of the function -/

/-- A test function times a state, integrated. -/
theorem test_pair {K : Set (Fin (N + 1) → ℍ)} {U : (Fin (N + 1) → ℍ) → ℂ} (hU : Continuous U) (hK : IsCompact K) (h0 : ∀ z, z ∉ K → U z = 0) :
    ∃ y : HU N, ∀ x : HU N, ⟪y, x⟫_ℂ = ∫ z, conj (U z) * x z ∂muU N :=
  ⟨(memLp_cpt (isOpen_gset 0).measurableSet hU hK fun z _ => h0 z).1.toLp _, fun _ =>
    inner_ae (memLp_cpt (isOpen_gset 0).measurableSet hU hK fun z _ => h0 z).1.coeFn_toLp (EventuallyEq.refl _ _)⟩

/-- **The derivatives are the weak derivatives**: tested against a function with compact support in the open gauge. -/
theorem weak_DD {ε : ℝ} (u : QU N ε) (i : Fin (N + 1)) (b : Bool) {K : Set (Fin (N + 1) → ℍ)} {U : (Fin (N + 1) → ℍ) → ℂ} (hT : IsTest 0 K U) :
    ∫ z, U z * (u : GSU N) (Sum.inl (some (i, b))) z ∂muU N =
      ∫ z, ((dir b).im * U z - DD (dir b) i U z) * embU N ε u z ∂muU N := by
  have cD : Continuous fun z => ((dir b).im : ℂ) * U z - DD (dir b) i U z :=
    (continuous_const.mul hT.smooth.c1.continuous).sub (hT.smooth.c1.continuous_DD _ _)
  have zD : ∀ z, z ∉ K → ((dir b).im : ℂ) * U z - DD (dir b) i U z = 0 := fun z hz => by
    rw [hT.off z hz, DD_zero_off isOpen_univ hT.cpt (fun z _ => hT.off z) _ i z trivial hz]; simp
  obtain ⟨y1, h1⟩ := test_pair (N := N) hT.smooth.c1.continuous hT.cpt hT.off
  obtain ⟨y2, h2⟩ := test_pair (N := N) cD hT.cpt zD
  have rD : ∀ z, conj (((dir b).im : ℂ) * U z - DD (dir b) i U z) = ((dir b).im : ℂ) * U z - DD (dir b) i U z := fun z => by
    rw [map_sub, map_mul, Complex.conj_ofReal, hT.real, ← DD_star hT.smooth.c1]
    simp only [hT.real]
  have e1 : ∀ x : HU N, ⟪y1, x⟫_ℂ = ∫ z, U z * x z ∂muU N := fun x => by rw [h1]; simp only [hT.real]
  have e2 : ∀ x : HU N, ⟪y2, x⟫_ℂ = ∫ z, ((dir b).im * U z - DD (dir b) i U z) * x z ∂muU N := fun x => by rw [h2]; simp only [rD]
  rw [← e1, ← e2]
  refine QU_induction (P := fun u : GSU N => ⟪y1, u (Sum.inl (some (i, b)))⟫_ℂ = ⟪y2, u (Sum.inl none)⟫_ℂ) ?_ (fun F => ?_) u
  · exact isClosed_eq (continuous_const.inner (continuous_compU _)) (continuous_const.inner (continuous_compU _))
  · have hF : IsCoreU F.1 := F.2
    show ⟪y1, cvU ε (Sum.inl (some (i, b))) F⟫_ℂ = ⟪y2, cvU ε (Sum.inl none) F⟫_ℂ
    rw [e1, e2, ← sub_eq_zero]
    have a1 : ∫ z, U z * cvU ε (Sum.inl (some (i, b))) F z ∂muU N = ∫ z, U z * DD (dir b) i F.1 z ∂muU N :=
      integral_congr_ae (by filter_upwards [cvU_ae ε (Sum.inl (some (i, b))) F] with z hz; rw [hz]; rfl)
    have a2 : ∫ z, ((dir b).im * U z - DD (dir b) i U z) * cvU ε (Sum.inl none) F z ∂muU N =
        ∫ z, ((dir b).im * U z - DD (dir b) i U z) * F.1 z ∂muU N :=
      integral_congr_ae (by filter_upwards [cvU_ae ε (Sum.inl none) F] with z hz; rw [hz]; rfl)
    have hS := (isOpen_gset (0 : Fin (N + 1))).measurableSet
    rw [a1, a2, ← integral_sub
      (memLp_cpt hS (f := fun z => U z * DD (dir b) i F.1 z) (hT.smooth.c1.continuous.mul (hF.smooth.c1.continuous_DD _ _)) hT.cpt
        fun z _ hn => by rw [hT.off z hn, zero_mul]).2
      (memLp_cpt hS (f := fun z => ((dir b).im * U z - DD (dir b) i U z) * F.1 z) (cD.mul hF.smooth.c1.continuous) hT.cpt
        fun z _ hn => by rw [zD z hn, zero_mul]).2,
      ← ibp_inside i (hT.smooth.c1.mul hF.smooth.c1) (dir b) hT.cpt hT.inside fun z hn => by rw [hT.off z hn, zero_mul]]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [DD_mul hT.smooth.c1 hF.smooth.c1]
    ring

/-- The last components are the products with the distances of neighbours. -/
theorem weak_gap {ε : ℝ} (u : QU N ε) (i : Fin (N + 1)) :
    ((u : GSU N) (Sum.inr i) : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] fun z => ((√ε * gap i z : ℝ) : ℂ) * embU N ε u z := by
  have hc : Continuous fun z : Fin (N + 1) → ℍ => ((√ε * gap i z : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_gap i))
  have hl : ∀ x : HU N, LocallyIntegrable x (muU N) := fun x => (Lp.memLp x).locallyIntegrable (by norm_num)
  have hg : LocallyIntegrable (fun z => ((√ε * gap i z : ℝ) : ℂ) * embU N ε u z) (muU N) := by
    rw [locallyIntegrable_iff]
    exact fun K hK => ((hl _).integrableOn_isCompact hK).continuousOn_mul hc.continuousOn hK
  have key := ae_zero_of_test 0 ((hl ((u : GSU N) (Sum.inr i))).sub hg) fun K U hT => by
    have cD : Continuous fun z => U z * ((√ε * gap i z : ℝ) : ℂ) := hT.smooth.c1.continuous.mul hc
    have zD : ∀ z, z ∉ K → U z * ((√ε * gap i z : ℝ) : ℂ) = 0 := fun z hz => by rw [hT.off z hz, zero_mul]
    obtain ⟨y1, h1⟩ := test_pair (N := N) hT.smooth.c1.continuous hT.cpt hT.off
    obtain ⟨y2, h2⟩ := test_pair (N := N) cD hT.cpt zD
    have e1 : ∀ x : HU N, ⟪y1, x⟫_ℂ = ∫ z, U z * x z ∂muU N := fun x => by rw [h1]; simp only [hT.real]
    have e2 : ∀ x : HU N, ⟪y2, x⟫_ℂ = ∫ z, U z * ((√ε * gap i z : ℝ) : ℂ) * x z ∂muU N := fun x => by
      rw [h2]; simp only [map_mul, hT.real, Complex.conj_ofReal]
    have e : ⟪y1, (u : GSU N) (Sum.inr i)⟫_ℂ = ⟪y2, embU N ε u⟫_ℂ := by
      refine QU_induction (P := fun u : GSU N => ⟪y1, u (Sum.inr i)⟫_ℂ = ⟪y2, u (Sum.inl none)⟫_ℂ) ?_ (fun F => ?_) u
      · exact isClosed_eq (continuous_const.inner (continuous_compU _)) (continuous_const.inner (continuous_compU _))
      · show ⟪y1, cvU ε (Sum.inr i) F⟫_ℂ = ⟪y2, cvU ε (Sum.inl none) F⟫_ℂ
        rw [e1, e2]
        refine integral_congr_ae ?_
        filter_upwards [cvU_ae ε (Sum.inr i) F, cvU_ae ε (Sum.inl none) F] with z a b
        rw [a, b]
        simp only [compU]
        ring
    rw [e1, e2] at e
    have i1 : ∀ (V : (Fin (N + 1) → ℍ) → ℂ), Continuous V → (∀ z, z ∉ K → V z = 0) → ∀ x : HU N, Integrable (fun z => V z * x z) (muU N) :=
      fun V hV h0 x => (memLp_cpt (isOpen_gset 0).measurableSet hV hT.cpt fun z _ => h0 z).1.integrable_mul (Lp.memLp x)
    have e3 := integral_sub (i1 _ hT.smooth.c1.continuous hT.off ((u : GSU N) (Sum.inr i))) (i1 _ cD zD (embU N ε u))
    rw [e, sub_self] at e3
    rw [← e3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  filter_upwards [key] with z hz
  exact sub_eq_zero.1 hz

/-- **The energy form is closable.** -/
theorem embU_injective (N : ℕ) (ε : ℝ) : Function.Injective (embU N ε) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h0 : (embU N ε u : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] 0 := by rw [hu]; exact Lp.coeFn_zero _ _ _
  refine Subtype.ext ?_
  ext1 c
  show (u : GSU N) c = 0
  rcases c with (_ | ⟨i, b⟩) | i
  · exact hu
  · refine Lp.ext ((ae_zero_of_test 0 ((Lp.memLp _).locallyIntegrable (by norm_num)) fun K U hT => ?_).trans (Lp.coeFn_zero _ _ _).symm)
    rw [weak_DD u i b hT]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with z hz
    rw [hz]; simp
  · refine Lp.ext ((weak_gap u i).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
    filter_upwards [h0] with z hz
    rw [hz]; simp

/-- The core is dense in the state space. -/
theorem dense_stU : DenseRange (stU : CoreU (N + 1) → HU N) := by
  have h : (LinearMap.range (stU (N := N))).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    refine Lp.ext ((ae_zero_of_test 0 ((Lp.memLp x).locallyIntegrable (by norm_num)) fun K U hT => ?_).trans (Lp.coeFn_zero _ _ _).symm)
    obtain ⟨h1, h2⟩ := hT.core
    have h3 := hx _ ⟨⟨_, h1⟩, rfl⟩
    rw [inner_ae (stU_ae _) (EventuallyEq.refl _ _)] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (isOpen_gset (0 : Fin (N + 1))).measurableSet] with z hz
    show _ = conj (glue K U z) * x z
    rw [h2 z hz, hT.real]
  have h2 := (Submodule.dense_iff_topologicalClosure_eq_top).2 h
  exact h2

/-- **The energy** is `∑_i ‖∇_i u‖² + ε ∫ (∑_i d(z_i, z_{i+1})²) |u|²`. -/
theorem energyU_eq {ε : ℝ} (hε : 0 ≤ ε) (u : QU N ε) : energyU ε u =
    ∑ i, (‖(u : GSU N) (Sum.inl (some (i, true)))‖ ^ 2 + ‖(u : GSU N) (Sum.inl (some (i, false)))‖ ^ 2) +
      ε * ∫ z, coupling z * ‖embU N ε u z‖ ^ 2 ∂muU N := by
  have h1 : ∀ i, ‖(u : GSU N) (Sum.inr i)‖ ^ 2 = ∫ z, ε * (gap i z ^ 2 * ‖embU N ε u z‖ ^ 2) ∂muU N ∧
      Integrable (fun z => ε * (gap i z ^ 2 * ‖embU N ε u z‖ ^ 2)) (muU N) := fun i => by
    have e : (fun z => ‖(u : GSU N) (Sum.inr i) z‖ ^ 2) =ᵐ[muU N] fun z => ε * (gap i z ^ 2 * ‖embU N ε u z‖ ^ 2) := by
      filter_upwards [weak_gap u i] with z hz
      rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (gap_nonneg i z)), mul_pow, mul_pow,
        Real.sq_sqrt hε, mul_assoc]
    have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp ((u : GSU N) (Sum.inr i)))
    refine ⟨?_, h2.congr e⟩
    rw [← integral_congr_ae e]
    have h3 : (⟪(u : GSU N) (Sum.inr i), (u : GSU N) (Sum.inr i)⟫_ℂ).re = ‖(u : GSU N) (Sum.inr i)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← h3, inner_ae (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)]
    simp only [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [energyU, Finset.sum_congr rfl fun i _ => (h1 i).1, ← integral_finsetSum _ fun i _ => (h1 i).2, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [coupling]
  rw [Finset.sum_mul, Finset.mul_sum]

/-! ## 14. The Hamiltonian -/

/-- The form domain embedded in the state space. -/
def formU (N : ℕ) (ε : ℝ) : FormEmb (QU N ε) (HU N) where
  emb := embU N ε
  inj := embU_injective N ε
  dense := dense_stU.mono (by rintro _ ⟨F, rfl⟩; exact ⟨toQU ε F, rfl⟩)
  contr := embU_contr

/-- **The Hamiltonian of the unfolded lattice** of `N + 1` points at the coupling `ε`: the operator of the closed form `energyU ε`. -/
def hamU (N : ℕ) (ε : ℝ) : HU N →ₗ.[ℂ] HU N := op (formU N ε) (le_refl (1 : QU N ε →L[ℂ] QU N ε))

/-- **It is self-adjoint.** -/
theorem hamU_isSelfAdjoint (N : ℕ) (ε : ℝ) : IsSelfAdjoint (hamU N ε) := op_isSelfAdjoint _ _

/-- **On the core it is the differential expression `hamH ε`** of the tree, `∑_i −y_i²Δ_i + ε ∑_i d(z_i, z_{i+1})²`, with the distances in `ℍ`. -/
theorem hamU_core {ε : ℝ} (hε : 0 ≤ ε) (F : CoreU (N + 1)) :
    ∃ h : stU F ∈ (hamU N ε).domain, hamU N ε ⟨stU F, h⟩ = hvU ε F :=
  (mem_op_iff (formU N ε) le_rfl (stU F) (hvU ε F)).2 ⟨toQU ε F, rfl, fun v => by
    have h1 : ⟪v, (1 : QU N ε →L[ℂ] QU N ε) (toQU ε F)⟫_ℂ = _ := inner_toQU hε v F
    have h2 : ⟪(formU N ε).emb v, (formU N ε).emb (toQU ε F)⟫_ℂ = ⟪embU N ε v, stU F⟫_ℂ := rfl
    have h3 : ⟪(formU N ε).emb v, hvU ε F⟫_ℂ = ⟪embU N ε v, hvU ε F⟫_ℂ := rfl
    rw [h1, h2, h3, inner_add_right, add_sub_cancel_left]⟩

/-- **The form of the Hamiltonian is the energy.** -/
theorem hamU_form {ε : ℝ} (x : (hamU N ε).domain) : ∃ u : QU N ε, embU N ε u = x ∧ (⟪(x : HU N), hamU N ε x⟫_ℂ).re = energyU ε u := by
  obtain ⟨u, hu, h⟩ := (mem_op_iff (formU N ε) le_rfl (x : HU N) (hamU N ε x)).1 ⟨x.2, rfl⟩
  have hu' : embU N ε u = x := hu
  refine ⟨u, hu', ?_⟩
  have h1 := congrArg Complex.re (h u)
  rw [hu, Complex.sub_re] at h1
  have h2 : (⟪u, (1 : QU N ε →L[ℂ] QU N ε) u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  have h3 : (⟪(x : HU N), (x : HU N)⟫_ℂ).re = ‖(x : HU N)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h2, h3, norm_QU, hu', add_sub_cancel_left] at h1
  exact h1.symm

/-! ## 15. Multiplication operators -/

theorem intg_conj_mul {μ : Measure (Fin M → ℍ)} {f g : (Fin M → ℍ) → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => conj (f z) * g z) μ := hf.star.integrable_mul hg

theorem memLp_mulU (w : C(Fin (N + 1) → ℍ, ℂ)) (hw : ∀ z, ‖w z‖ ≤ 1) (F : HU N) : MemLp (fun z => w z * F z) 2 (muU N) :=
  (Lp.memLp F).of_le (w.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
    (ae_of_all _ fun z => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw z))

/-- Multiplication by a continuous function bounded by `1`. -/
def mulU (w : C(Fin (N + 1) → ℍ, ℂ)) (hw : ∀ z, ‖w z‖ ≤ 1) : HU N →L[ℂ] HU N :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_mulU w hw F).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add F G] with z h
        rw [h]; simp only [Pi.add_apply]; ring
      map_smul' := fun c F => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c F] with z h
        rw [h]; simp only [Pi.smul_apply, smul_eq_mul]; ring } 1 fun F => by
      rw [one_mul]
      show ‖(memLp_mulU w hw F).toLp _‖ ≤ _
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_mulU w hw F).coeFn_toLp] with z h
      rw [h, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw z)

theorem mulU_ae (w : C(Fin (N + 1) → ℍ, ℂ)) (hw : ∀ z, ‖w z‖ ≤ 1) (F : HU N) :
    (mulU w hw F : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] fun z => w z * F z := (memLp_mulU w hw F).coeFn_toLp

/-! ## 16. The bottom of the energy -/

theorem norm_sq_ae {x : HU N} {f : (Fin (N + 1) → ℍ) → ℂ} (h : (x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] f) :
    ‖x‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂muU N := by
  have h3 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h3, inner_ae h h]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- A function of the height at one point, in the coordinate of the point. -/
theorem DD_height {b b' : ℝ → ℝ} (hb : ∀ y, 0 < y → HasDerivAt b (b' y) y) (i : Fin M) (z : Fin M → ℍ) :
    DD Complex.I i (fun z => ((b (z i).im : ℝ) : ℂ)) z = (((z i).im * b' (z i).im : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun ζ : Fin M → ℂ => (ζ i).im)
      (Complex.imCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℂ) i) (cz z) :=
    (Complex.imCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℂ) i).hasFDerivAt
  have h2 : HasFDerivAt (fun ζ : Fin M → ℂ => ((b (ζ i).im : ℝ) : ℂ)) _ (cz z) :=
    Complex.ofRealCLM.hasFDerivAt.comp (cz z) ((hb (z i).im (z i).im_pos).comp_hasFDerivAt (cz z) h1)
  have e : exN (fun z : Fin M → ℍ => ((b (z i).im : ℝ) : ℂ)) =ᶠ[𝓝 (cz z)] fun ζ : Fin M → ℂ => ((b (ζ i).im : ℝ) : ℂ) := by
    filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ
    obtain ⟨w, rfl⟩ := upN_cases hζ
    rw [exN_cz]; rfl
  rw [DD, e.fderiv_eq, h2.fderiv]
  simp

theorem c1_height {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ioi 0)) (i : Fin M) : C1N fun z : Fin M → ℍ => ((b (z i).im : ℝ) : ℂ) := by
  have h : ContDiffOn ℝ 1 (fun ζ : Fin M → ℂ => ((b (ζ i).im : ℝ) : ℂ)) (upN M) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hb.comp ((Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)).contDiffOn) fun ζ hζ => hζ i)
  refine h.congr fun ζ hζ => ?_
  obtain ⟨w, rfl⟩ := upN_cases hζ
  rw [exN_cz]; rfl

/-- **The identity behind the bound**: `∫ b (Ḡ D_y G + G conj(D_y G)) = ∫ (b − y b') |G|²` for a function `b` of the height of a free point. -/
theorem height_identity {i k : Fin M} (hik : i ≠ k) {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) {b b' : ℝ → ℝ} (hc : ContDiffOn ℝ 1 b (Ioi 0))
    (hb : ∀ y, 0 < y → HasDerivAt b (b' y) y) :
    ∫ z, ((b (z i).im : ℝ) : ℂ) * (conj (G z) * DD Complex.I i G z + conj (DD Complex.I i G z) * G z) ∂muG k =
      ∫ z, ((b (z i).im - (z i).im * b' (z i).im : ℝ) : ℂ) * (conj (G z) * G z) ∂muG k := by
  obtain ⟨K, hK, h0⟩ := h.cpt_over k reach_tile
  have hS := isOpen_gset k
  have hG := h.smooth.c1
  have cb := c1_height hc i
  have cb' : Continuous fun z : Fin M → ℍ => ((b (z i).im - (z i).im * b' (z i).im : ℝ) : ℂ) := by
    have e : (fun z : Fin M → ℍ => ((b (z i).im - (z i).im * b' (z i).im : ℝ) : ℂ)) =
        fun z => ((b (z i).im : ℝ) : ℂ) - DD Complex.I i (fun z => ((b (z i).im : ℝ) : ℂ)) z := funext fun z => by
      rw [DD_height hb]; push_cast; rfl
    rw [e]; exact cb.continuous.sub (cb.continuous_DD _ _)
  have h1 := ibp_gauge hik (cb.mul (hG.star.mul hG)) Complex.I hK fun z hz hn => by rw [h0 z hz hn]; simp
  have i1 := (memLp_cpt hS.measurableSet
    (f := fun z => ((b (z i).im : ℝ) : ℂ) * (conj (G z) * DD Complex.I i G z + conj (DD Complex.I i G z) * G z))
    (cb.continuous.mul ((hG.star.continuous.mul (hG.continuous_DD _ _)).add
      ((Complex.continuous_conj.comp (hG.continuous_DD _ _)).mul hG.continuous))) hK fun z hz hn => by rw [h0 z hz hn]; simp).2
  have i2 := (memLp_cpt hS.measurableSet (f := fun z => ((b (z i).im - (z i).im * b' (z i).im : ℝ) : ℂ) * (conj (G z) * G z))
    (cb'.mul (hG.star.continuous.mul hG.continuous)) hK fun z hz hn => by rw [h0 z hz hn]; simp).2
  rw [← sub_eq_zero, ← integral_sub i1 i2, ← h1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [DD_mul cb (hG.star.mul hG), DD_mul hG.star hG, DD_star hG, DD_height hb, Complex.I_im]
  push_cast
  ring

/-- **A free point has energy at least `1/4`**, on the core. -/
theorem quarter_core {i k : Fin M} (hik : i ≠ k) {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) :
    1 / 4 * ∫ z, ‖G z‖ ^ 2 ∂muG k ≤ ∫ z, gden i G z ∂muG k := by
  obtain ⟨K, hK, h0⟩ := h.cpt_over k reach_tile
  have hS := (isOpen_gset k).measurableSet
  have hG := h.smooth.c1
  have h1 := height_identity hik h (b := fun _ => 1) (b' := fun _ => 0) contDiffOn_const fun y _ => hasDerivAt_const y 1
  have ig := (memLp_cpt hS hG.continuous hK h0).1
  have id := (memLp_cpt hS (hG.continuous_DD Complex.I i) hK (DD_zero_off (isOpen_gset k) hK h0 _ _)).1
  have ix := (memLp_cpt hS (hG.continuous_DD 1 i) hK (DD_zero_off (isOpen_gset k) hK h0 _ _)).1
  have g2 := (memLp_two_iff_integrable_sq_norm ig.1).1 ig
  have d2 := (memLp_two_iff_integrable_sq_norm id.1).1 id
  have x2 := (memLp_two_iff_integrable_sq_norm ix.1).1 ix
  have m1 : Integrable (fun z => conj (G z) * DD Complex.I i G z + conj (DD Complex.I i G z) * G z) (muG k) :=
    (ig.star.integrable_mul id).add (id.star.integrable_mul ig)
  have hre : ∀ z, conj (G z) * DD Complex.I i G z + conj (DD Complex.I i G z) * G z = ((2 * (conj (G z) * DD Complex.I i G z).re : ℝ) : ℂ) := fun z => by
    have := Complex.add_conj (conj (G z) * DD Complex.I i G z)
    rw [map_mul, Complex.conj_conj] at this
    rw [← this]; ring
  have h2 : ∫ z, 2 * (conj (G z) * DD Complex.I i G z).re ∂muG k = ∫ z, ‖G z‖ ^ 2 ∂muG k := by
    have h3 : ((∫ z, 2 * (conj (G z) * DD Complex.I i G z).re ∂muG k : ℝ) : ℂ) = ((∫ z, ‖G z‖ ^ 2 ∂muG k : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_complex_ofReal]
      simp only [← hre]
      simpa [Complex.conj_mul'] using h1
    exact_mod_cast h3
  have m2 : Integrable (fun z => 2 * (conj (G z) * DD Complex.I i G z).re) (muG k) := by
    refine m1.re.congr (ae_of_all _ fun z => ?_)
    show (conj (G z) * DD Complex.I i G z + conj (DD Complex.I i G z) * G z).re = _
    rw [hre, Complex.ofReal_re]
  have h4 : 0 ≤ ∫ z, (‖DD Complex.I i G z‖ ^ 2 - 1 / 2 * (2 * (conj (G z) * DD Complex.I i G z).re) + 1 / 4 * ‖G z‖ ^ 2) ∂muG k := by
    refine integral_nonneg fun z => ?_
    have h5 := Complex.sq_norm (DD Complex.I i G z - (1 / 2 : ℝ) * G z)
    have h6 : ‖DD Complex.I i G z‖ ^ 2 - 1 / 2 * (2 * (conj (G z) * DD Complex.I i G z).re) + 1 / 4 * ‖G z‖ ^ 2 =
        ‖DD Complex.I i G z - (1 / 2 : ℝ) * G z‖ ^ 2 := by
      rw [h5, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    show 0 ≤ _
    rw [h6]; positivity
  have h9 : ∫ z, (‖DD Complex.I i G z‖ ^ 2 - 1 / 2 * (2 * (conj (G z) * DD Complex.I i G z).re) + 1 / 4 * ‖G z‖ ^ 2) ∂muG k =
      ∫ z, (‖DD Complex.I i G z‖ ^ 2 - 1 / 2 * (2 * (conj (G z) * DD Complex.I i G z).re)) ∂muG k + ∫ z, 1 / 4 * ‖G z‖ ^ 2 ∂muG k :=
    integral_add (d2.sub (m2.const_mul (1 / 2))) (g2.const_mul (1 / 4))
  have h10 : ∫ z, 1 / 2 * (2 * (conj (G z) * DD Complex.I i G z).re) ∂muG k = 1 / 2 * ∫ z, 2 * (conj (G z) * DD Complex.I i G z).re ∂muG k :=
    integral_const_mul _ _
  rw [h9, integral_sub d2 (m2.const_mul _), h10, h2, integral_const_mul] at h4
  have h7 : ∫ z, gden i G z ∂muG k = ∫ z, ‖DD 1 i G z‖ ^ 2 ∂muG k + ∫ z, ‖DD Complex.I i G z‖ ^ 2 ∂muG k := integral_add x2 d2
  have h8 : 0 ≤ ∫ z, ‖DD 1 i G z‖ ^ 2 ∂muG k := integral_nonneg fun z => by positivity
  rw [h7]
  linarith

/-- The energy at a point of a function of the core. -/
theorem norm_grad (ε : ℝ) (F : CoreU (N + 1)) (i : Fin (N + 1)) :
    ‖cvU ε (Sum.inl (some (i, true))) F‖ ^ 2 + ‖cvU ε (Sum.inl (some (i, false))) F‖ ^ 2 = ∫ z, gden i F.1 z ∂muU N := by
  have hF : IsCoreU F.1 := F.2
  have h2 : ∀ b, Integrable (fun z => ‖compU ε F.1 (Sum.inl (some (i, b))) z‖ ^ 2) (muU N) := fun b =>
    (memLp_two_iff_integrable_sq_norm (hF.memc ε 0 _).1).1 (hF.memc ε 0 _)
  rw [norm_sq_ae (cvU_ae ε _ F), norm_sq_ae (cvU_ae ε _ F), ← integral_add (h2 true) (h2 false)]
  rfl

/-- **With two points or more every point has energy at least `1/4`**, the point held in the table included: the gauge can be moved. -/
theorem quarter {ε : ℝ} (hN : 1 ≤ N) (u : QU N ε) (i : Fin (N + 1)) : 1 / 4 * ‖embU N ε u‖ ^ 2 ≤
    ‖(u : GSU N) (Sum.inl (some (i, true)))‖ ^ 2 + ‖(u : GSU N) (Sum.inl (some (i, false)))‖ ^ 2 := by
  refine QU_induction (P := fun u : GSU N => 1 / 4 * ‖u (Sum.inl none)‖ ^ 2 ≤
    ‖u (Sum.inl (some (i, true)))‖ ^ 2 + ‖u (Sum.inl (some (i, false)))‖ ^ 2) ?_ (fun F => ?_) u
  · exact isClosed_le (continuous_const.mul ((continuous_compU _).norm.pow 2))
      (((continuous_compU _).norm.pow 2).add ((continuous_compU _).norm.pow 2))
  · have hF : IsCoreU F.1 := F.2
    show 1 / 4 * ‖cvU ε (Sum.inl none) F‖ ^ 2 ≤ ‖cvU ε (Sum.inl (some (i, true))) F‖ ^ 2 + ‖cvU ε (Sum.inl (some (i, false))) F‖ ^ 2
    rw [norm_grad, norm_sq_ae (cvU_ae ε _ F)]
    obtain ⟨k, hk⟩ : ∃ k : Fin (N + 1), i ≠ k := by
      have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨k, hk⟩ := exists_ne i
      exact ⟨k, hk.symm⟩
    have e1 := (isFundamentalDomain_gset (0 : Fin (N + 1))).setIntegral_eq (isFundamentalDomain_gset k) (f := gden i F.1) fun g z =>
      hF.gden_inv g i z
    have e2 := (isFundamentalDomain_gset (0 : Fin (N + 1))).setIntegral_eq (isFundamentalDomain_gset k) (f := fun z => ‖F.1 z‖ ^ 2) fun g z => by
      show ‖F.1 (g • z)‖ ^ 2 = _
      rw [show F.1 (g • z) = _ from hF.odd g z, norm_mul, norm_chi, one_mul]
    exact le_of_eq_of_le (congrArg _ e2) ((quarter_core hk hF).trans e1.symm.le)

/-- `y/(1 + y)`. -/
def bw (y : ℝ) : ℝ := y / (1 + y)

theorem bw_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt bw (1 / (1 + y) ^ 2) y := by
  have := (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) (by simp only [id]; positivity)
  refine this.congr_deriv ?_
  simp only [id]; congr 1; ring

theorem bw_contDiff : ContDiffOn ℝ 1 bw (Ioi 0) :=
  contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun y hy => by have : (0 : ℝ) < y := hy; positivity

/-- The weights `y/(1 + y)` and `y²/(1 + y)²` of the height at the point `i`. -/
def wA (i : Fin (N + 1)) : C(Fin (N + 1) → ℍ, ℂ) where
  toFun z := ((bw (z i).im : ℝ) : ℂ)
  continuous_toFun := (c1_height bw_contDiff i).continuous

def wB (i : Fin (N + 1)) : C(Fin (N + 1) → ℍ, ℂ) := wA i * wA i

theorem wA_le (i : Fin (N + 1)) (z : Fin (N + 1) → ℍ) : ‖wA i z‖ ≤ 1 := by
  have hy := (z i).im_pos
  show ‖((bw (z i).im : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, bw, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

theorem wB_le (i : Fin (N + 1)) (z : Fin (N + 1) → ℍ) : ‖wB i z‖ ≤ 1 := by
  show ‖wA i z * wA i z‖ ≤ 1
  rw [norm_mul]; exact mul_le_one₀ (wA_le i z) (norm_nonneg _) (wA_le i z)

/-- **`1/4` is not attained at a free point.** -/
theorem quarter_strict {ε : ℝ} (u : QU N ε) {i : Fin (N + 1)} (hi : i ≠ 0) (hu : embU N ε u ≠ 0) :
    1 / 4 * ‖embU N ε u‖ ^ 2 < ‖(u : GSU N) (Sum.inl (some (i, false)))‖ ^ 2 := by
  set x := embU N ε u with hx
  set y := (u : GSU N) (Sum.inl (some (i, false))) with hy
  have h1 : ⟪x, y⟫_ℂ + ⟪y, x⟫_ℂ = ⟪x, x⟫_ℂ := by
    refine QU_induction (P := fun u : GSU N => ⟪u (Sum.inl none), u (Sum.inl (some (i, false)))⟫_ℂ +
      ⟪u (Sum.inl (some (i, false))), u (Sum.inl none)⟫_ℂ = ⟪u (Sum.inl none), u (Sum.inl none)⟫_ℂ) ?_ (fun F => ?_) u
    · exact isClosed_eq (((continuous_compU _).inner (continuous_compU _)).add ((continuous_compU _).inner (continuous_compU _)))
        ((continuous_compU _).inner (continuous_compU _))
    · have hF : IsCoreU F.1 := F.2
      show ⟪cvU ε (Sum.inl none) F, cvU ε (Sum.inl (some (i, false))) F⟫_ℂ + ⟪cvU ε (Sum.inl (some (i, false))) F, cvU ε (Sum.inl none) F⟫_ℂ =
        ⟪cvU ε (Sum.inl none) F, cvU ε (Sum.inl none) F⟫_ℂ
      have h := height_identity hi hF (b := fun _ => 1) (b' := fun _ => 0) contDiffOn_const fun y _ => hasDerivAt_const y 1
      rw [inner_ae (cvU_ae ε _ F) (cvU_ae ε _ F), inner_ae (cvU_ae ε _ F) (cvU_ae ε _ F), inner_ae (cvU_ae ε _ F) (cvU_ae ε _ F),
        ← integral_add (intg_conj_mul (hF.memc ε 0 _) (hF.memc ε 0 _)) (intg_conj_mul (hF.memc ε 0 _) (hF.memc ε 0 _))]
      simpa [compU, dir] using h
  have h2 : ⟪mulU (wA i) (wA_le i) x, y⟫_ℂ + ⟪y, mulU (wA i) (wA_le i) x⟫_ℂ = ⟪mulU (wB i) (wB_le i) x, x⟫_ℂ := by
    refine QU_induction (P := fun u : GSU N => ⟪mulU (wA i) (wA_le i) (u (Sum.inl none)), u (Sum.inl (some (i, false)))⟫_ℂ +
      ⟪u (Sum.inl (some (i, false))), mulU (wA i) (wA_le i) (u (Sum.inl none))⟫_ℂ =
        ⟪mulU (wB i) (wB_le i) (u (Sum.inl none)), u (Sum.inl none)⟫_ℂ) ?_ (fun F => ?_) u
    · exact isClosed_eq ((((mulU _ _).continuous.comp (continuous_compU _)).inner (continuous_compU _)).add
        ((continuous_compU _).inner ((mulU _ _).continuous.comp (continuous_compU _))))
        (((mulU _ _).continuous.comp (continuous_compU _)).inner (continuous_compU _))
    · have hF : IsCoreU F.1 := F.2
      show ⟪mulU (wA i) (wA_le i) (cvU ε (Sum.inl none) F), cvU ε (Sum.inl (some (i, false))) F⟫_ℂ +
        ⟪cvU ε (Sum.inl (some (i, false))) F, mulU (wA i) (wA_le i) (cvU ε (Sum.inl none) F)⟫_ℂ =
          ⟪mulU (wB i) (wB_le i) (cvU ε (Sum.inl none) F), cvU ε (Sum.inl none) F⟫_ℂ
      have h := height_identity hi hF bw_contDiff fun y hy => bw_deriv hy
      have m : ∀ (w : C(Fin (N + 1) → ℍ, ℂ)) (hw : ∀ z, ‖w z‖ ≤ 1), (mulU w hw (cvU ε (Sum.inl none) F) : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N]
          fun z => w z * F.1 z := fun w hw => by
        filter_upwards [mulU_ae w hw (cvU ε (Sum.inl none) F), cvU_ae ε (Sum.inl none) F] with z a b
        rw [a, b]; rfl
      have mm : MemLp (fun z => wA i z * F.1 z) 2 (muU N) := (memLp_congr_ae (m (wA i) (wA_le i))).1 (Lp.memLp _)
      rw [inner_ae (m _ _) (cvU_ae ε _ F), inner_ae (cvU_ae ε _ F) (m _ _), inner_ae (m _ _) (cvU_ae ε _ F),
        ← integral_add (intg_conj_mul mm (hF.memc ε 0 _)) (intg_conj_mul (hF.memc ε 0 _) mm)]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (h.trans (integral_congr_ae (ae_of_all _ fun z => ?_)))
      · show conj (((bw (z i).im : ℝ) : ℂ) * F.1 z) * DD (dir false) i F.1 z + conj (DD (dir false) i F.1 z) * (((bw (z i).im : ℝ) : ℂ) * F.1 z) = _
        rw [map_mul, Complex.conj_ofReal]
        simp only [dir, Bool.false_eq_true, if_false]
        ring
      · show _ = conj (((bw (z i).im : ℝ) : ℂ) * ((bw (z i).im : ℝ) : ℂ) * F.1 z) * F.1 z
        have hy := (z i).im_pos
        have e : bw (z i).im - (z i).im * (1 / (1 + (z i).im) ^ 2) = bw (z i).im * bw (z i).im := by
          rw [bw]; field_simp; ring
        simp only
        rw [e, map_mul, map_mul, Complex.conj_ofReal]
        push_cast
        ring
  have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hyy : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 : ‖y - (1 / 2 : ℂ) • x‖ ^ 2 = ‖y‖ ^ 2 - 1 / 4 * ‖x‖ ^ 2 := by
    have h4 : ((‖y - (1 / 2 : ℂ) • x‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ ^ 2 - 1 / 4 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      have h5 : ⟪y - (1 / 2 : ℂ) • x, y - (1 / 2 : ℂ) • x⟫_ℂ = ((‖y - (1 / 2 : ℂ) • x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← h5, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hyy, hxx]
      have : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, Complex.conj_ofNat]
      rw [this, Complex.ofReal_sub, Complex.ofReal_mul]
      push_cast
      rw [hxx] at h1
      push_cast at h1
      linear_combination (-1 / 2 : ℂ) * h1
    exact_mod_cast h4
  by_contra hle
  have h6 : ‖y - (1 / 2 : ℂ) • x‖ ^ 2 = 0 := le_antisymm (by rw [h3]; linarith) (by positivity)
  have h7 : y = (1 / 2 : ℂ) • x := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6))
  rw [h7, inner_smul_left, inner_smul_right, show conj (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, Complex.conj_ofNat]] at h2
  have nA := mulU_ae (wA i) (wA_le i) x
  have nB := mulU_ae (wB i) (wB_le i) x
  have rfl' := EventuallyEq.refl (ae (muU N)) (x : (Fin (N + 1) → ℍ) → ℂ)
  have x2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)
  let ω : (Fin (N + 1) → ℍ) → ℝ := fun z => bw (z i).im * (1 - bw (z i).im) * ‖x z‖ ^ 2
  have hω0 : ∀ z : Fin (N + 1) → ℍ, 0 < bw (z i).im * (1 - bw (z i).im) := fun z => by
    have hy := (z i).im_pos
    have e : bw (z i).im * (1 - bw (z i).im) = (z i).im / (1 + (z i).im) ^ 2 := by rw [bw]; field_simp; ring
    rw [e]; positivity
  have mA : MemLp (fun z => wA i z * x z) 2 (muU N) := (memLp_congr_ae nA).1 (Lp.memLp _)
  have mB : MemLp (fun z => wB i z * x z) 2 (muU N) := (memLp_congr_ae nB).1 (Lp.memLp _)
  have h8 : ∫ z, ((ω z : ℝ) : ℂ) ∂muU N = 0 := by
    rw [inner_ae nA rfl', inner_ae rfl' nA, inner_ae nB rfl'] at h2
    have i1 := intg_conj_mul mA (Lp.memLp x)
    have i2 := intg_conj_mul (Lp.memLp x) mA
    have i3 := intg_conj_mul mB (Lp.memLp x)
    have h9 := integral_sub ((i1.const_mul (1 / 2 : ℂ)).add (i2.const_mul (1 / 2 : ℂ))) i3
    have h9' := integral_add (i1.const_mul (1 / 2 : ℂ)) (i2.const_mul (1 / 2 : ℂ))
    rw [integral_const_mul, integral_const_mul] at h9'
    rw [show ∫ z, ((fun z => (1 / 2 : ℂ) * (conj (wA i z * x z) * x z)) + fun z => (1 / 2 : ℂ) * (conj (x z) * (wA i z * x z))) z ∂muU N = _ from h9'] at h9
    refine Eq.trans ?_ (h9.trans (sub_eq_zero.2 h2))
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ((bw (z i).im * (1 - bw (z i).im) * ‖x z‖ ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) * (conj (((bw (z i).im : ℝ) : ℂ) * x z) * x z) +
      (1 / 2 : ℂ) * (conj (x z) * (((bw (z i).im : ℝ) : ℂ) * x z)) - conj (((bw (z i).im : ℝ) : ℂ) * ((bw (z i).im : ℝ) : ℂ) * x z) * x z
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.conj_mul']
    ring
  have h10 : ∫ z, ω z ∂muU N = 0 := by rw [integral_complex_ofReal] at h8; exact_mod_cast h8
  have iω : Integrable ω (muU N) := by
    have cw : Continuous fun z : Fin (N + 1) → ℍ => bw (z i).im := Complex.continuous_re.comp (wA i).continuous
    refine x2.mono' ((cw.mul (continuous_const.sub cw)).aestronglyMeasurable.mul x2.1) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hω0 z).le (by positivity))]
      refine mul_le_of_le_one_left (by positivity) ?_
      nlinarith [sq_nonneg (bw (z i).im - 1 / 2)]
  have h11 := (integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (hω0 z).le (by positivity)) iω).1 h10
  refine hu (Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
  filter_upwards [h11] with z hz
  have h12 := (mul_eq_zero.1 hz).resolve_left (hω0 z).ne'
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h12)

/-- **For two or more points the energy is strictly above `(N + 1)/4`**, at every coupling. -/
theorem energyU_gt {ε : ℝ} (hN : 1 ≤ N) (u : QU N ε) (hu : embU N ε u ≠ 0) : ((N : ℝ) + 1) / 4 * ‖embU N ε u‖ ^ 2 < energyU ε u := by
  have h1 : ∑ _i : Fin (N + 1), 1 / 4 * ‖embU N ε u‖ ^ 2 <
      ∑ i, (‖(u : GSU N) (Sum.inl (some (i, true)))‖ ^ 2 + ‖(u : GSU N) (Sum.inl (some (i, false)))‖ ^ 2) := by
    refine Finset.sum_lt_sum (fun i _ => quarter hN u i) ⟨Fin.last N, Finset.mem_univ _, ?_⟩
    have h0 : Fin.last N ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this; omega
    exact (quarter_strict u h0 hu).trans_le (le_add_of_nonneg_left (by positivity))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : 0 ≤ ∑ i, ‖(u : GSU N) (Sum.inr i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  rw [energyU]
  push_cast at h1
  linarith

/-! ## 17. One free point: functions with energy near `1/4` -/

/-- An integral over `ℍ` of a function of the logarithm of the height times a function of the real part. -/
theorem integral_split (A B : ℝ → ℝ) : ∫ z : ℍ, z.im * A (Real.log z.im) * B z.re = (∫ t, A t) * ∫ x, B x := by
  have h1 := integral_H fun w => ((w.im * A (Real.log w.im) * B w.re : ℝ) : ℂ)
  have h2 : ∫ w in upper, (((w.im ^ 2)⁻¹ : ℝ) : ℂ) * ((w.im * A (Real.log w.im) * B w.re : ℝ) : ℂ) =
      ((∫ w in upper, B w.re * (w.im⁻¹ * A (Real.log w.im)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun isOpen_upper.measurableSet fun w hw => ?_
    have hy : w.im ≠ 0 := ne_of_gt hw
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have h3 : ∫ w in upper, B w.re * (w.im⁻¹ * A (Real.log w.im)) =
      ∫ p in (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), B p.1 * (p.2⁻¹ * A (Real.log p.2)) := by
    have := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => B p.1 * (p.2⁻¹ * A (Real.log p.2))) (univ ×ˢ Ioi 0)
    rw [← this]
    have e : Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) = upper := by
      ext w; simp [upper, Complex.measurableEquivRealProd_apply]
    rw [e]
    rfl
  have h4 : ∫ y in Ioi (0 : ℝ), y⁻¹ * A (Real.log y) = ∫ t, A t := by
    have h5 := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn fun y => y⁻¹ * A (Real.log y)
    rw [image_univ, Real.range_exp, setIntegral_univ] at h5
    rw [h5]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [abs_of_pos (Real.exp_pos t), Real.log_exp, smul_eq_mul]
    rw [mul_inv_cancel_left₀ (Real.exp_pos t).ne']
  have h7 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) B (fun y => y⁻¹ * A (Real.log y)) univ (Ioi 0)
  rw [h2, h3, Measure.volume_eq_prod, h7, setIntegral_univ, h4] at h1
  have h6 : ((∫ z : ℍ, z.im * A (Real.log z.im) * B z.re : ℝ) : ℂ) = (((∫ x, B x) * ∫ t, A t : ℝ) : ℂ) := by
    rw [← h1, ← integral_complex_ofReal]; rfl
  rw [mul_comm]
  exact_mod_cast h6

theorem integral_scale (f : ℝ → ℝ) (T : ℝ) {R : ℝ} (hR : 0 < R) : ∫ t, f ((t + T) / R) = R * ∫ t, f t := by
  rw [integral_add_right_eq_self (fun t => f (t / R)) T, Measure.integral_comp_div, abs_of_pos hR, smul_eq_mul]

theorem trial_arith {B B' δ s ρ R I : ℝ} (hB : 0 < B) (hB' : 0 ≤ B') (hδ : 0 < δ) (hs : 0 < s) (hR1 : 1 ≤ R)
    (hρ : ρ * (B' + 1) ≤ δ / 2 * B * s ^ 2) (hR : R = 1 + 2 * B' / (B * δ)) (hρ0 : 0 < ρ) (hI : I ≤ ρ * (R * B)) :
    R * (1 / 4 * B + B' / R ^ 2) * (s * B) + I * (B' / s) ≤ (1 / 4 + δ) * (R * B * (s * B)) := by
  have hR0 : 0 < R := by linarith
  have k2 : B' ≤ δ / 2 * B * R ^ 2 := by
    have e : 2 * B' / (B * δ) = R - 1 := by rw [hR]; ring
    rw [div_eq_iff (by positivity)] at e
    have h1 : R - 1 ≤ R ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ B * δ)
    linarith
  have k4 : B' / R ^ 2 ≤ δ / 2 * B := (div_le_iff₀ (by positivity)).2 k2
  have k5 : I * (B' / s) ≤ δ / 2 * B * s * (R * B) := by
    refine (mul_le_mul_of_nonneg_right hI (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hs]
    have k6 : ρ * B' ≤ δ / 2 * B * s ^ 2 := by linarith
    have k7 := mul_le_mul_of_nonneg_left k6 (by positivity : 0 ≤ R * B)
    calc ρ * (R * B) * B' = R * B * (ρ * B') := by ring
      _ ≤ _ := k7
      _ = _ := by ring
  have k8 : R * (1 / 4 * B + B' / R ^ 2) * (s * B) ≤ R * (1 / 4 * B + δ / 2 * B) * (s * B) := by gcongr
  calc _ ≤ _ := add_le_add k8 k5
    _ = _ := by ring

/-- **Functions of one free point with energy near `1/4`, supported near any given real number.** -/
theorem exists_trial (x₀ : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : ∃ (φ : ℂ → ℂ) (K : Set ℍ), ContDiffOn ℝ 2 φ upper ∧ IsCompact K ∧
    (∀ z : ℍ, z ∉ K → φ z = 0) ∧ (∀ z ∈ K, |z.re - x₀| < η ∧ z.im < η) ∧ 0 < ∫ z : ℍ, ‖φ z‖ ^ 2 ∧
    ∫ z : ℍ, z.im ^ 2 * (‖fderiv ℝ φ z 1‖ ^ 2 + ‖fderiv ℝ φ z Complex.I‖ ^ 2) ≤ (1 / 4 + δ) * ∫ z : ℍ, ‖φ z‖ ^ 2 := by
  obtain ⟨α, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := 2) (E := ℝ) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  have hα0 : ∀ t, α t ≠ 0 → |t| < 1 := fun t ht => by
    have := h1 (subset_tsupport α ht)
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
  have hd : ∀ t, HasDerivAt α (deriv α t) t := fun t => (h3.differentiable two_ne_zero t).hasDerivAt
  have cα : Continuous α := h3.continuous
  have cα' : Continuous (deriv α) := h3.continuous_deriv (by norm_num)
  have sα' : HasCompactSupport (deriv α) := h2.deriv
  have iq : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → HasCompactSupport f → Integrable fun t => f t * g t := fun cf cg sf =>
    (cf.mul cg).integrable_of_hasCompactSupport sf.mul_right
  set B := ∫ t, α t ^ 2 with hB
  set B' := ∫ t, deriv α t ^ 2 with hB'
  have iB : Integrable fun t => α t ^ 2 := by simpa only [pow_two] using iq cα cα h2
  have iB' : Integrable fun t => deriv α t ^ 2 := by simpa only [pow_two] using iq cα' cα' sα'
  have hB0 : 0 < B := by
    refine (integral_pos_iff_support_of_nonneg (fun t => sq_nonneg _) iB).2 ?_
    have ho : IsOpen (Function.support fun t => α t ^ 2) := (cα.pow 2).isOpen_support
    exact ho.measure_pos volume ⟨0, by simp [h5]⟩
  have hB'0 : 0 ≤ B' := integral_nonneg fun t => sq_nonneg _
  have hcross : ∫ t, α t * deriv α t = 0 := by
    have h6 := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => α t ^ 2) (f' := fun t => 2 * (α t * deriv α t))
      (fun t => ((hd t).pow 2).congr_deriv (by simp; ring)) ((iq cα cα' h2).const_mul 2) iB
    rw [integral_const_mul] at h6
    linarith
  -- the parameters
  set R := 1 + 2 * B' / (B * δ) with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ 2 * B' / (B * δ) := by positivity
                         linarith
  have hR0 : 0 < R := by linarith
  set s := η / 2 with hs
  have hs0 : 0 < s := by positivity
  set ρ := min (min 1 (η / 2)) (δ / 2 * B * s ^ 2 / (B' + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ * (B' + 1) ≤ δ / 2 * B * s ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set T := R - Real.log ρ with hT
  let a : ℝ → ℝ := fun t => α ((t + T) / R)
  let a' : ℝ → ℝ := fun t => deriv α ((t + T) / R) / R
  let b : ℝ → ℝ := fun x => α ((x + -x₀) / s)
  let b' : ℝ → ℝ := fun x => deriv α ((x + -x₀) / s) / s
  have ha : ∀ t, HasDerivAt a (a' t) t := fun t => by
    have := (hd ((t + T) / R)).comp t (((hasDerivAt_id t).add_const T).div_const R)
    exact this.congr_deriv (by simp only [a']; ring)
  have hb : ∀ t, HasDerivAt b (b' t) t := fun t => by
    have := (hd ((t + -x₀) / s)).comp t (((hasDerivAt_id t).add_const (-x₀)).div_const s)
    exact this.congr_deriv (by simp only [b']; ring)
  have a0 : ∀ t, a t ≠ 0 → -T - R ≤ t ∧ t ≤ -T + R := fun t ht => by
    have := abs_lt.1 (hα0 _ ht)
    rw [lt_div_iff₀ hR0, div_lt_iff₀ hR0] at this
    constructor <;> linarith [this.1, this.2]
  have b0 : ∀ x, b x ≠ 0 → x₀ - s ≤ x ∧ x ≤ x₀ + s := fun t ht => by
    have := abs_lt.1 (hα0 _ ht)
    rw [lt_div_iff₀ hs0, div_lt_iff₀ hs0] at this
    constructor <;> linarith [this.1, this.2]
  let f : ℂ → ℝ := fun w => √w.im * a (Real.log w.im) * b w.re
  let φ : ℂ → ℂ := fun w => ((f w : ℝ) : ℂ)
  have ca : ContDiff ℝ 2 a := h3.comp ((contDiff_id.add contDiff_const).div_const R)
  have cb : ContDiff ℝ 2 b := h3.comp ((contDiff_id.add contDiff_const).div_const s)
  have him : ∀ w ∈ upper, w.im ≠ 0 := fun w hw => ne_of_gt hw
  have ci : ContDiffOn ℝ 2 (fun w : ℂ => w.im) upper := Complex.imCLM.contDiff.contDiffOn
  have cφ : ContDiffOn ℝ 2 φ upper := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (((ci.sqrt him).mul (ca.comp_contDiffOn (ci.log him))).mul (cb.comp Complex.reCLM.contDiff).contDiffOn)
  let K : Set ℍ := {z | (x₀ - s ≤ z.re ∧ z.re ≤ x₀ + s) ∧ Real.exp (-T - R) ≤ z.im ∧ z.im ≤ Real.exp (-T + R)}
  have hK : IsCompact K := by
    rw [isEmbedding_coe.isInducing.isCompact_iff]
    have e : UpperHalfPlane.coe '' K = Icc (x₀ - s) (x₀ + s) ×ℂ Icc (Real.exp (-T - R)) (Real.exp (-T + R)) := by
      ext w
      simp only [mem_image, Complex.mem_reProdIm, mem_Icc]
      constructor
      · rintro ⟨z, h, rfl⟩; exact h
      · intro h; exact ⟨⟨w, (Real.exp_pos _).trans_le h.2.1⟩, h, rfl⟩
    rw [e]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hTR : Real.exp (-T + R) = ρ := by rw [hT, show -(R - Real.log ρ) + R = Real.log ρ by ring, Real.exp_log hρ0]
  have hφ0 : ∀ z : ℍ, z ∉ K → φ z = 0 := fun z hz => by
    by_contra hne
    have hne' : f z ≠ 0 := fun h => hne (by show ((f z : ℝ) : ℂ) = 0; rw [h, Complex.ofReal_zero])
    have k1 := a0 _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne'))
    have k2 := b0 _ (right_ne_zero_of_mul hne')
    refine hz ⟨k2, ?_, ?_⟩
    · exact (Real.le_log_iff_exp_le z.im_pos).1 k1.1
    · exact (Real.log_le_iff_le_exp z.im_pos).1 k1.2
  have hN : ∫ z : ℍ, ‖φ z‖ ^ 2 = (R * B) * (s * B) := by
    have e : (fun z : ℍ => ‖φ z‖ ^ 2) = fun z : ℍ => z.im * (fun t => a t ^ 2) (Real.log z.im) * (fun x => b x ^ 2) z.re := funext fun z => by
      show ‖((f z : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      show (√z.im * a (Real.log z.im) * b z.re) ^ 2 = _
      rw [mul_pow, mul_pow, Real.sq_sqrt z.im_pos.le]
    rw [e]
    refine (integral_split (fun t => a t ^ 2) fun x => b x ^ 2).trans ?_
    rw [integral_scale (fun t => α t ^ 2) T hR0, integral_scale (fun t => α t ^ 2) (-x₀) hs0]
  have hx : ∀ z : ℍ, fderiv ℝ φ z 1 = ((√z.im * a (Real.log z.im) * b' z.re : ℝ) : ℂ) := fun z => by
    have k1 := px_eq (cφ.of_le (by norm_num)) (p := (z.re, z.im)) z.im_pos
    simp only [coe_xy] at k1
    rw [← k1]
    have k2 : HasDerivAt (fun x : ℝ => φ (x + z.im * Complex.I)) ((√z.im * a (Real.log z.im) * b' z.re : ℝ) : ℂ) z.re := by
      have k3 := ((hb z.re).const_mul (√z.im * a (Real.log z.im))).ofReal_comp
      refine k3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp [φ, f]
    exact k2.deriv
  have hy : ∀ z : ℍ, (z.im : ℂ) * fderiv ℝ φ z Complex.I =
      ((√z.im * (1 / 2 * a (Real.log z.im) + a' (Real.log z.im)) * b z.re : ℝ) : ℂ) := fun z => by
    have k1 := py_eq (cφ.of_le (by norm_num)) (p := (z.re, z.im)) z.im_pos
    simp only [coe_xy] at k1
    rw [← k1]
    have hz := z.im_pos
    have k3 := ((((Real.hasDerivAt_sqrt hz.ne').mul ((ha (Real.log z.im)).comp z.im (Real.hasDerivAt_log hz.ne'))).mul_const (b z.re)).ofReal_comp)
    have k2 : HasDerivAt (fun y : ℝ => φ (z.re + y * Complex.I)) _ z.im := k3.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [φ, f])
    rw [show py φ (z.re, z.im) = _ from k2.deriv, ← Complex.ofReal_mul]
    congr 1
    have hq : √z.im * √z.im = z.im := Real.mul_self_sqrt hz.le
    have hq0 : √z.im ≠ 0 := (Real.sqrt_pos.2 hz).ne'
    simp only [Function.comp_apply]
    field_simp
    rw [Real.sq_sqrt hz.le]
    ring
  let A1 : ℝ → ℝ := fun t => (1 / 2 * a t + a' t) ^ 2
  let A2 : ℝ → ℝ := fun t => Real.exp t ^ 2 * a t ^ 2
  have hE : ∀ z : ℍ, z.im ^ 2 * (‖fderiv ℝ φ z 1‖ ^ 2 + ‖fderiv ℝ φ z Complex.I‖ ^ 2) =
      z.im * A1 (Real.log z.im) * (fun x => b x ^ 2) z.re + z.im * A2 (Real.log z.im) * (fun x => b' x ^ 2) z.re := fun z => by
    have k1 : z.im ^ 2 * ‖fderiv ℝ φ z Complex.I‖ ^ 2 = ‖(z.im : ℂ) * fderiv ℝ φ z Complex.I‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le, mul_pow]
    rw [mul_add, k1, hy, hx, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [A1, A2, mul_pow, Real.sq_sqrt z.im_pos.le, Real.exp_log z.im_pos]
    ring
  have iall : ∀ (A C : ℝ → ℝ), Continuous A → Continuous C → (∀ t, A t ≠ 0 → -T - R ≤ t ∧ t ≤ -T + R) → (∀ x, C x ≠ 0 → x₀ - s ≤ x ∧ x ≤ x₀ + s) →
      Integrable (fun z : ℍ => z.im * A (Real.log z.im) * C z.re) := fun A C cA cC hA hC => by
    have hc : Continuous fun z : ℍ => z.im * A (Real.log z.im) * C z.re :=
      (continuous_im.mul (cA.comp (continuous_im.log fun z => z.im_pos.ne'))).mul (cC.comp continuous_re)
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun z hz => ?_)
    by_contra hne
    refine hz ⟨hC _ (right_ne_zero_of_mul hne), ?_, ?_⟩
    · exact (Real.le_log_iff_exp_le z.im_pos).1 (hA _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))).1
    · exact (Real.log_le_iff_le_exp z.im_pos).1 (hA _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))).2
  have hα'0 : ∀ t, deriv α t ≠ 0 → |t| < 1 := fun t ht => by
    have := h1 (support_deriv_subset ht)
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
  have a'0 : ∀ t, a' t ≠ 0 → -T - R ≤ t ∧ t ≤ -T + R := fun t ht => by
    have := abs_lt.1 (hα'0 _ fun h => ht (by simp only [a']; rw [h, zero_div]))
    rw [lt_div_iff₀ hR0, div_lt_iff₀ hR0] at this
    constructor <;> linarith [this.1, this.2]
  have b'0 : ∀ x, b' x ≠ 0 → x₀ - s ≤ x ∧ x ≤ x₀ + s := fun t ht => by
    have := abs_lt.1 (hα'0 _ fun h => ht (by simp only [b']; rw [h, zero_div]))
    rw [lt_div_iff₀ hs0, div_lt_iff₀ hs0] at this
    constructor <;> linarith [this.1, this.2]
  have ca' : Continuous a' := (cα'.comp ((continuous_id.add continuous_const).div_const R)).div_const R
  have cb' : Continuous b' := (cα'.comp ((continuous_id.add continuous_const).div_const s)).div_const s
  have hA1 : ∫ t, A1 t = R * (1 / 4 * B + B' / R ^ 2) := by
    have e := integral_scale (fun u => (1 / 2 * α u + deriv α u / R) ^ 2) T hR0
    refine e.trans ?_
    congr 1
    have e2 : (fun u => (1 / 2 * α u + deriv α u / R) ^ 2) = fun u => (1 / 4 * α u ^ 2 + 1 / R * (α u * deriv α u)) + 1 / R ^ 2 * deriv α u ^ 2 := by
      funext u; field_simp; ring
    have e3 : ∫ u, ((1 / 4 * α u ^ 2 + 1 / R * (α u * deriv α u)) + 1 / R ^ 2 * deriv α u ^ 2) =
        (∫ u, (1 / 4 * α u ^ 2 + 1 / R * (α u * deriv α u))) + ∫ u, 1 / R ^ 2 * deriv α u ^ 2 :=
      integral_add ((iB.const_mul (1 / 4)).add ((iq cα cα' h2).const_mul (1 / R))) (iB'.const_mul (1 / R ^ 2))
    have e4 : ∫ u, (1 / 4 * α u ^ 2 + 1 / R * (α u * deriv α u)) = (∫ u, 1 / 4 * α u ^ 2) + ∫ u, 1 / R * (α u * deriv α u) :=
      integral_add (iB.const_mul _) ((iq cα cα' h2).const_mul _)
    rw [e2, e3, e4, integral_const_mul, integral_const_mul, integral_const_mul, hcross]
    ring
  have hb'2 : ∫ x, b' x ^ 2 = B' / s := by
    have e := integral_scale (fun u => (deriv α u / s) ^ 2) (-x₀) hs0
    refine e.trans ?_
    simp only [div_pow]
    rw [integral_div]
    field_simp
    rfl
  have sa : HasCompactSupport a := HasCompactSupport.intro (isCompact_Icc (a := -T - R) (b := -T + R)) fun t ht => by
    by_contra hne; exact ht (a0 t hne)
  have ia : Integrable fun t => a t ^ 2 := by simpa only [pow_two] using iq ca.continuous ca.continuous sa
  have hA2 : ∫ t, A2 t ≤ ρ * (R * B) := by
    rw [← integral_scale (fun t => α t ^ 2) T hR0, ← integral_const_mul]
    refine integral_mono ?_ (ia.const_mul ρ) fun t => ?_
    · have : A2 = fun t => a t * (Real.exp t ^ 2 * a t) := by funext t; simp only [A2]; ring
      rw [this]
      exact iq ca.continuous (by have := ca.continuous; fun_prop) sa
    · show Real.exp t ^ 2 * a t ^ 2 ≤ ρ * a t ^ 2
      by_cases h : a t = 0
      · rw [h]; simp
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have k1 : Real.exp t ≤ ρ := by rw [← hTR]; exact Real.exp_le_exp.2 (a0 t h).2
        have k2 := Real.exp_pos t
        nlinarith
  refine ⟨φ, K, cφ, hK, hφ0, fun z hz => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]
  · have := hz.2.2; rw [hTR] at this; linarith
  · rw [hN]; positivity
  · have k9 := integral_split A1 fun x => b x ^ 2
    have k10 := integral_split A2 fun x => b' x ^ 2
    have ca0 := ca.continuous
    have cb0 := cb.continuous
    have k12 : ∀ t, A1 t ≠ 0 → -T - R ≤ t ∧ t ≤ -T + R := fun t ht => by
      by_cases h : a t = 0
      · exact a'0 t fun h' => ht (by simp [A1, h, h'])
      · exact a0 t h
    have k11 : ∫ z : ℍ, (z.im * A1 (Real.log z.im) * (fun x => b x ^ 2) z.re + z.im * A2 (Real.log z.im) * (fun x => b' x ^ 2) z.re) =
        (∫ z : ℍ, z.im * A1 (Real.log z.im) * (fun x => b x ^ 2) z.re) + ∫ z : ℍ, z.im * A2 (Real.log z.im) * (fun x => b' x ^ 2) z.re :=
      integral_add (iall A1 (fun x => b x ^ 2) (((continuous_const.mul ca0).add ca').pow 2) (cb0.pow 2) k12 fun x hx => b0 x fun h => hx (by simp [h]))
        (iall A2 (fun x => b' x ^ 2) ((Real.continuous_exp.pow 2).mul (ca0.pow 2)) (cb'.pow 2) (fun t ht => a0 t fun h => ht (by simp [A2, h]))
          fun x hx => b'0 x fun h => hx (by simp [h]))
    rw [integral_congr_ae (ae_of_all _ hE), k11, k9, k10, hN, hA1, hb'2, integral_scale (fun t => α t ^ 2) (-x₀) hs0]
    exact trial_arith hB0 hB'0 hδ hs0 hR1 hρ3 hR hρ0 hA2

/-! ## 18. Points near a transcendental number -/

theorem quad_transcendental {x : ℝ} (hx : Transcendental ℤ x) {c e b : ℤ} (h : (c : ℝ) * x ^ 2 + e * x + b = 0) : c = 0 ∧ e = 0 ∧ b = 0 := by
  have h1 : (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C e * Polynomial.X + Polynomial.C b : Polynomial ℤ) = 0 := by
    by_contra hne
    refine hx ⟨_, hne, ?_⟩
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_int_eq, Int.coe_castRingHom]
    exact h
  have k : ∀ n, Polynomial.coeff (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C e * Polynomial.X + Polynomial.C b : Polynomial ℤ) n = 0 := fun n => by
    rw [h1, Polynomial.coeff_zero]
  have c0 := k 0
  have c1 := k 1
  have c2 := k 2
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at c0 c1 c2
  norm_num at c0 c1 c2
  exact ⟨c2, c1, c0⟩

/-- An integer matrix that fixes a transcendental number is `±1`. -/
theorem fix_transcendental {x : ℝ} (hx : Transcendental ℤ x) {A : GL (Fin 2) ℤ}
    (h : ((A.val 1 0 : ℤ) : ℝ) * x ^ 2 + (((A.val 1 1 : ℤ) : ℝ) - ((A.val 0 0 : ℤ) : ℝ)) * x - ((A.val 0 1 : ℤ) : ℝ) = 0) : rho A = 1 := by
  obtain ⟨c2, c1, c0'⟩ := quad_transcendental hx (c := A.val 1 0) (e := A.val 1 1 - A.val 0 0) (b := -A.val 0 1) (by push_cast; linarith)
  have c0 : A.val 0 1 = 0 := by linarith
  have hdet := det_cases A
  rw [Matrix.det_fin_two, c0, c2] at hdet
  have h2 : A.val 1 1 = A.val 0 0 := by linarith
  rw [h2] at hdet
  have h3 : A.val 0 0 = 1 ∨ A.val 0 0 = -1 := by
    rcases hdet with h | h
    · exact mul_self_eq_one_iff.1 (by linarith)
    · nlinarith [mul_self_nonneg (A.val 0 0)]
  have h4 : A = 1 ∨ A = -1 := by
    rcases h3 with h | h
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [c0, c2, h2, h]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [c0, c2, h2, h]
  rcases h4 with h | h
  · rw [h, map_one]
  · rw [h, rho_neg, map_one]

/-- **Near a transcendental number no given relabelling has room**: `g ≠ 1` carries no point close to it to a point close to it. -/
theorem no_return {x : ℝ} (hx : Transcendental ℤ x) (g : W) (hg : g ≠ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℍ, |z.re - x| < η → z.im < η → |(g • z).re - x| < η → (g • z).im < η → False := by
  obtain ⟨A, hA⟩ := g.2
  set a : ℝ := ((A.val 0 0 : ℤ) : ℝ) with ha
  set b : ℝ := ((A.val 0 1 : ℤ) : ℝ) with hb
  set c : ℝ := ((A.val 1 0 : ℤ) : ℝ) with hc
  set d : ℝ := ((A.val 1 1 : ℤ) : ℝ) with hd
  have hp : c * x ^ 2 + (d - a) * x - b ≠ 0 := fun h => hg (Subtype.ext (by rw [← hA]; exact fix_transcendental hx h))
  set p := |c * x ^ 2 + (d - a) * x - b| with hpd
  have hp0 : 0 < p := abs_pos.2 hp
  set C := |c * x + d| + |c| * (|x| + 2) + |a| with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨min 1 (p / (2 * (C + 1))), by positivity, fun z h1 h2 h3 h4 => ?_⟩
  set η := min 1 (p / (2 * (C + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (2 * (C + 1)) ≤ p := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have near : ∀ w : ℂ, |w.re - x| < η → |w.im| < η → ‖w - x‖ < 2 * η := fun w k1 k2 => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith
  have hz : ‖(z : ℂ) - x‖ < 2 * η := near z h1 (by rw [abs_of_pos (show 0 < (z : ℂ).im from z.im_pos)]; exact h2)
  obtain ⟨w, hw, hrel⟩ : ∃ w : ℂ, ‖w - x‖ < 2 * η ∧ w * (c * z + d) = a * z + b := by
    have hgz : g • z = toR A • z := by rw [W_smul, ← hA]; rfl
    have hden : denom (toR A) z ≠ 0 := denom_ne_zero _ z
    have e1 : num (toR A) z = a * z + b := by simp [num, toR, ha, hb]
    have e2 : denom (toR A) z = c * z + d := by simp [denom, toR, hc, hd]
    have e3 : ((g • z : ℍ) : ℂ) = σ (toR A) (num (toR A) z / denom (toR A) z) := by rw [hgz]; rfl
    have hgp := (g • z).im_pos
    refine ⟨num (toR A) z / denom (toR A) z, ?_, by rw [← e2, div_mul_cancel₀ _ hden, e1]⟩
    unfold σ at e3
    split_ifs at e3 with hs
    · have e4 : ((g • z : ℍ) : ℂ) = num (toR A) z / denom (toR A) z := e3
      rw [← e4]
      exact near _ h3 (by rw [abs_of_pos (show 0 < ((g • z : ℍ) : ℂ).im from hgp)]; exact h4)
    · have e4 : ((g • z : ℍ) : ℂ) = conj (num (toR A) z / denom (toR A) z) := e3
      have e5 : num (toR A) z / denom (toR A) z = conj ((g • z : ℍ) : ℂ) := by rw [e4, Complex.conj_conj]
      rw [e5]
      refine near _ (by rw [Complex.conj_re]; exact h3) (by rw [Complex.conj_im, abs_neg, abs_of_pos (show 0 < ((g • z : ℍ) : ℂ).im from hgp)]; exact h4)
  have hzn : ‖(z : ℂ)‖ ≤ |x| + 2 := by
    have : ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - x‖ + ‖(x : ℂ)‖ := by simpa using norm_add_le ((z : ℂ) - x) x
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hwn : ‖w‖ ≤ |x| + 2 := by
    have : ‖w‖ ≤ ‖w - x‖ + ‖(x : ℂ)‖ := by simpa using norm_add_le (w - x) x
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have key : ((c * x ^ 2 + (d - a) * x - b : ℝ) : ℂ) = ((c * x + d : ℝ) : ℂ) * (x - w) + (c : ℂ) * (x - z) * w + (a : ℂ) * (z - x) := by
    push_cast
    linear_combination hrel
  have h5 : p ≤ |c * x + d| * (2 * η) + |c| * (2 * η) * (|x| + 2) + |a| * (2 * η) := by
    have h6 : p = ‖((c * x ^ 2 + (d - a) * x - b : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h6, key]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, norm_sub_rev (x : ℂ) w, norm_sub_rev (x : ℂ) z]
    gcongr
  have h7 : |c * x + d| * (2 * η) + |c| * (2 * η) * (|x| + 2) + |a| * (2 * η) = η * (2 * C) := by rw [hC]; ring
  rw [h7] at h5
  nlinarith

/-- The same for finitely many relabellings. -/
theorem no_return_finite {x : ℝ} (hx : Transcendental ℤ x) {S : Set W} (hS : S.Finite) :
    ∃ η : ℝ, 0 < η ∧ ∀ g ∈ S, ∀ z : ℍ, |z.re - x| < η → z.im < η → |(g • z).re - x| < η → (g • z).im < η → g = 1 := by
  have h : ∀ g ∈ S, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z : ℍ, |z.re - x| < η → z.im < η → |(g • z).re - x| < η → (g • z).im < η → g = 1 := fun g _ => by
    by_cases hg : g = 1
    · exact Eventually.of_forall fun _ _ _ _ _ _ => hg
    · obtain ⟨η, h0, h1⟩ := no_return hx g hg
      filter_upwards [Ioo_mem_nhdsGT h0] with η' hη' z a b c d
      exact (h1 z (a.trans hη'.2) (b.trans hη'.2) (c.trans hη'.2) (d.trans hη'.2)).elim
  obtain ⟨η, h1, h2⟩ := ((hS.eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨η, h2, h1⟩

/-! ## 19. Products of functions of one point -/

/-- The product of functions of one point. -/
def prodU (Φ : Fin M → ℂ → ℂ) (z : Fin M → ℍ) : ℂ := ∏ k, Φ k (z k)

theorem c2_prodU {Φ : Fin M → ℂ → ℂ} (h : ∀ k, ContDiffOn ℝ 2 (Φ k) upper) : C2N (prodU Φ) := by
  have h1 : ContDiffOn ℝ 2 (fun ζ : Fin M → ℂ => ∏ k, Φ k (ζ k)) (upN M) :=
    contDiffOn_prod fun k _ => (h k).comp (contDiff_apply ℝ ℂ k).contDiffOn fun ζ hζ => hζ k
  refine h1.congr fun ζ hζ => ?_
  obtain ⟨z, rfl⟩ := upN_cases hζ
  rw [exN_cz]; rfl

theorem DD_prodU {Φ : Fin M → ℂ → ℂ} (h : ∀ k, ContDiffOn ℝ 2 (Φ k) upper) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    DD v i (prodU Φ) z = (∏ k ∈ Finset.univ.erase i, Φ k (z k)) * (((z i).im : ℂ) * fderiv ℝ (Φ i) (z i) v) := by
  rw [DD, ← fderiv_sl (c2_prodU h).c1]
  have e : sl (exN (prodU Φ)) (cz z) i =ᶠ[𝓝 (z i : ℂ)] fun w => (∏ k ∈ Finset.univ.erase i, Φ k (z k)) * Φ i w := by
    filter_upwards [isOpen_upper.mem_nhds (show ((z i : ℍ) : ℂ) ∈ upper from (z i).im_pos)] with w hw
    have := F_update (exN (prodU Φ)) z i ⟨w, hw⟩
    refine this.symm.trans ?_
    rw [exN_cz, prodU, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hd := (((h i).differentiableOn two_ne_zero).differentiableAt (isOpen_upper.mem_nhds (z i).im_pos)).hasFDerivAt.const_mul
    (∏ k ∈ Finset.univ.erase i, Φ k (z k))
  rw [e.fderiv_eq, hd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The energy density of a function of one point. -/
def den1 (φ : ℂ → ℂ) (z : ℍ) : ℝ := z.im ^ 2 * (‖fderiv ℝ φ z 1‖ ^ 2 + ‖fderiv ℝ φ z Complex.I‖ ^ 2)

theorem integral_norm_prodU (Φ : Fin M → ℂ → ℂ) : ∫ z, ‖prodU Φ z‖ ^ 2 ∂volN M = ∏ k, ∫ z : ℍ, ‖Φ k z‖ ^ 2 := by
  rw [← integral_fintype_prod_eq_prod (μ := fun _ : Fin M => (volume : Measure ℍ)) (𝕜 := ℝ) (f := fun k (z : ℍ) => ‖Φ k z‖ ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [prodU, norm_prod, Finset.prod_pow]

theorem integral_gden_prodU {Φ : Fin M → ℂ → ℂ} (h : ∀ k, ContDiffOn ℝ 2 (Φ k) upper) (i : Fin M) :
    ∫ z, gden i (prodU Φ) z ∂volN M = (∏ k ∈ Finset.univ.erase i, ∫ z : ℍ, ‖Φ k z‖ ^ 2) * ∫ z : ℍ, den1 (Φ i) z := by
  let f : Fin M → ℍ → ℝ := fun k z => if k = i then den1 (Φ i) z else ‖Φ k z‖ ^ 2
  have h1 : ∀ z : Fin M → ℍ, gden i (prodU Φ) z = ∏ k, f k (z k) := fun z => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), gden, DD_prodU h, DD_prodU h]
    have e2 : ∏ k ∈ Finset.univ.erase i, f k (z k) = ‖∏ k ∈ Finset.univ.erase i, Φ k (z k)‖ ^ 2 := by
      rw [norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
    rw [e2, show f i (z i) = den1 (Φ i) (z i) from if_pos rfl, den1]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (z i).im_pos.le]
    ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_fintype_prod_eq_prod (μ := fun _ : Fin M => (volume : Measure ℍ)) (𝕜 := ℝ) (f := f),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun k hk => by simp only [f, if_neg (Finset.ne_of_mem_erase hk)]
  · simp only [f, if_true]

/-! ## 20. Unfolding -/

/-- **Unfolding**: the integral over the gauge of a function that is `f` on `K`, carried to the relabelled copies of `K` and zero elsewhere, is
the integral of `f` over all configurations. -/
theorem unfold_integral {K : Set (Fin M → ℍ)} (hd : ∀ (g : W) (z : Fin M → ℍ), z ∈ K → g • z ∈ K → g = 1) (j : Fin M) {f h : (Fin M → ℍ) → ℝ}
    (hf : Continuous f) (hh : Continuous h) (f0 : ∀ z, 0 ≤ f z) (h0 : ∀ z, 0 ≤ h z) (hK : ∀ z, z ∉ K → f z = 0)
    (h1 : ∀ z (g : W), g • z ∈ K → h z = f (g • z)) (h2 : ∀ z, (¬∃ g : W, g • z ∈ K) → h z = 0) :
    ∫ z, h z ∂muG j = ∫ z, f z ∂volN M := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hh.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f0) hf.aestronglyMeasurable,
    (isFundamentalDomain_gset j).lintegral_eq_tsum'' fun z => ENNReal.ofReal (f z),
    ← lintegral_tsum (f := fun (g : W) z => ENNReal.ofReal (f (g • z)))
      fun g => (ENNReal.measurable_ofReal.comp (hf.measurable.comp (measurable_const_smul g))).aemeasurable]
  congr 1
  refine lintegral_congr fun z => ?_
  by_cases hz : ∃ g : W, g • z ∈ K
  · obtain ⟨g, hg⟩ := hz
    rw [h1 z g hg, tsum_eq_single g fun g' hg' => ?_]
    rw [hK _ fun h => hg' (glue_uniq hd hg h), ENNReal.ofReal_zero]
  · rw [h2 z hz, ENNReal.ofReal_zero]
    refine (ENNReal.tsum_eq_zero.2 fun g => ?_).symm
    rw [hK _ fun h => hz ⟨g, h⟩, ENNReal.ofReal_zero]

/-! ## 21. There is no lowest state at coupling `0` -/

/-- **Trial states**: for two or more points there are states of the core with energy at coupling `0` as near to `(N + 1)/4` as one likes. -/
theorem exists_low (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) : ∃ u : QU N 0, embU N 0 u ≠ 0 ∧
    energyU 0 u ≤ ((N : ℝ) + 1) * (1 / 4 + δ) * ‖embU N 0 u‖ ^ 2 := by
  have hx := transcendental_liouvilleNumber (m := 2) le_rfl
  set x : ℝ := liouvilleNumber 2 with hxd
  obtain ⟨φ₀, K₀, a1, a2, a3, a4, a5, a6⟩ := exists_trial x hδ one_pos
  obtain ⟨η, hη, hsep⟩ := no_return_finite hx (finite_meet a2 a2)
  obtain ⟨φ₁, K₁, b1, b2, b3, b4, b5, b6⟩ := exists_trial x hδ hη
  let k1 : Fin (N + 1) := Fin.last N
  have hk1 : (0 : Fin (N + 1)) ≠ k1 := fun h => by have := congrArg Fin.val h; simp [k1] at this; omega
  let Φ : Fin (N + 1) → ℂ → ℂ := fun k => if k = k1 then φ₁ else φ₀
  let KK : Fin (N + 1) → Set ℍ := fun k => if k = k1 then K₁ else K₀
  have p1 : ∀ k, ContDiffOn ℝ 2 (Φ k) upper := fun k => by simp only [Φ]; split_ifs; exacts [b1, a1]
  have p2 : ∀ k, IsCompact (KK k) := fun k => by simp only [KK]; split_ifs; exacts [b2, a2]
  have p3 : ∀ k (z : ℍ), z ∉ KK k → Φ k z = 0 := fun k => by simp only [KK, Φ]; split_ifs; exacts [b3, a3]
  have p5 : ∀ k, 0 < ∫ z : ℍ, ‖Φ k z‖ ^ 2 := fun k => by simp only [Φ]; split_ifs; exacts [b5, a5]
  have p6 : ∀ k, ∫ z : ℍ, den1 (Φ k) z ≤ (1 / 4 + δ) * ∫ z : ℍ, ‖Φ k z‖ ^ 2 := fun k => by simp only [Φ]; split_ifs; exacts [b6, a6]
  let K : Set (Fin (N + 1) → ℍ) := Set.pi univ KK
  have hK : IsCompact K := isCompact_univ_pi p2
  have hU := c2_prodU p1
  have hoff : ∀ z, z ∉ K → prodU Φ z = 0 := fun z hz => by
    obtain ⟨k, hk⟩ : ∃ k, z k ∉ KK k := by simpa [K, Set.mem_pi] using hz
    exact Finset.prod_eq_zero (Finset.mem_univ k) (p3 k _ hk)
  have hd : ∀ (g : W) (z : Fin (N + 1) → ℍ), z ∈ K → g • z ∈ K → g = 1 := fun g z hz hg => by
    have z0 : z 0 ∈ K₀ := by have := hz 0 trivial; simpa only [KK, if_neg hk1] using this
    have g0 : g • z 0 ∈ K₀ := by have := hg 0 trivial; simp only [KK, if_neg hk1] at this; exact this
    have z1 : z k1 ∈ K₁ := by have := hz k1 trivial; simpa only [KK, if_true] using this
    have g1 : g • z k1 ∈ K₁ := by have := hg k1 trivial; simp only [KK, if_true] at this; exact this
    exact hsep g ⟨_, z0, g0⟩ (z k1) (b4 _ z1).1 (b4 _ z1).2 (b4 _ g1).1 (b4 _ g1).2
  have hcore := isCoreU_glue hd hK hoff 0 hU
  let F : CoreU (N + 1) := ⟨glue K (prodU Φ), hcore⟩
  have hdoff : ∀ i z, z ∉ K → gden i (prodU Φ) z = 0 := fun i z hz => by
    rw [gden, DD_zero_off isOpen_univ hK (fun z _ => hoff z) _ i z trivial hz, DD_zero_off isOpen_univ hK (fun z _ => hoff z) _ i z trivial hz]
    simp
  have n1 : ‖embU N 0 (toQU 0 F)‖ ^ 2 = ∏ k, ∫ z : ℍ, ‖Φ k z‖ ^ 2 := by
    rw [embU_toQU, norm_sq_ae (stU_ae F), ← integral_norm_prodU]
    refine unfold_integral hd 0 (hU.c1.continuous.norm.pow 2) (hcore.smooth.c1.continuous.norm.pow 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (fun z hz => by rw [hoff z hz]; simp) (fun z g hg => ?_) fun z hz => ?_
    · show ‖glue K (prodU Φ) z‖ ^ 2 = _
      rw [glue_of_mem hd hg, norm_mul, norm_chi, one_mul]
    · show ‖glue K (prodU Φ) z‖ ^ 2 = _
      rw [glue_of_not hz]; simp
  have n2 : ∀ i, ∫ z, gden i F.1 z ∂muU N = (∏ k ∈ Finset.univ.erase i, ∫ z : ℍ, ‖Φ k z‖ ^ 2) * ∫ z : ℍ, den1 (Φ i) z := fun i => by
    rw [← integral_gden_prodU p1]
    exact unfold_integral hd 0 (continuous_gden hU.c1 i) (continuous_gden hcore.smooth.c1 i) (fun _ => by unfold gden; positivity)
      (fun _ => by unfold gden; positivity) (hdoff i) (fun z g hg => (gden_glue hd hK hoff 0 hU i z).1 g hg) fun z hz => (gden_glue hd hK hoff 0 hU i z).2 hz
  have hpos : 0 < ∏ k, ∫ z : ℍ, ‖Φ k z‖ ^ 2 := Finset.prod_pos fun k _ => p5 k
  refine ⟨toQU 0 F, fun h => ?_, ?_⟩
  · rw [h, norm_zero] at n1; simp at n1; linarith
  · have h0 : ∀ i, ‖((toQU 0 F : QU N 0) : GSU N) (Sum.inr i)‖ ^ 2 = 0 := fun i => by
      show ‖cvU 0 (Sum.inr i) F‖ ^ 2 = 0
      rw [norm_sq_ae (cvU_ae 0 _ F)]
      simp [compU]
    rw [energyU, Finset.sum_eq_zero fun i _ => h0 i, add_zero, n1]
    have h1 : ∀ i, ‖((toQU 0 F : QU N 0) : GSU N) (Sum.inl (some (i, true)))‖ ^ 2 + ‖((toQU 0 F : QU N 0) : GSU N) (Sum.inl (some (i, false)))‖ ^ 2 ≤
        (1 / 4 + δ) * ∏ k, ∫ z : ℍ, ‖Φ k z‖ ^ 2 := fun i => by
      refine (norm_grad 0 F i).trans_le ?_
      rw [n2, ← Finset.mul_prod_erase _ (fun k => ∫ z : ℍ, ‖Φ k z‖ ^ 2) (Finset.mem_univ i)]
      have h2 := mul_le_mul_of_nonneg_left (p6 i) (Finset.prod_nonneg fun k (_ : k ∈ Finset.univ.erase i) => (p5 k).le)
      refine h2.trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- The lowest energy of the unfolded lattice: the infimum of the energy of the unit vectors of the form domain. -/
def botU (N : ℕ) (ε : ℝ) : ℝ := sInf {e | ∃ u : QU N ε, ‖embU N ε u‖ = 1 ∧ energyU ε u = e}

theorem energyU_smul {ε : ℝ} (c : ℂ) (u : QU N ε) : energyU ε (c • u) = ‖c‖ ^ 2 * energyU ε u := by
  have h1 := norm_QU (c • u)
  have h2 := norm_QU u
  rw [map_smul, norm_smul, norm_smul, mul_pow, mul_pow, h2] at h1
  linarith

theorem unit_low (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) : ∃ u : QU N 0, ‖embU N 0 u‖ = 1 ∧ energyU 0 u ≤ ((N : ℝ) + 1) * (1 / 4 + δ) := by
  obtain ⟨u, h1, h2⟩ := exists_low hN hδ
  have h3 : ‖embU N 0 u‖ ≠ 0 := norm_ne_zero_iff.2 h1
  refine ⟨((‖embU N 0 u‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h3]
  · rw [energyU_smul, Complex.norm_real, norm_inv, norm_norm, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith

/-- **At coupling `0` the lowest energy of the unfolded lattice of two or more points is `(N + 1)/4`**, the sum of the bottoms `1/4` of the spectrum of
`ℍ`, one for each point, the point held in the table included. -/
theorem isGLB_zero (hN : 1 ≤ N) : IsGLB {e | ∃ u : QU N 0, ‖embU N 0 u‖ = 1 ∧ energyU 0 u = e} (((N : ℝ) + 1) / 4) := by
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    have h := energyU_gt hN u (fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu)
    rw [hu] at h
    linarith
  · intro b hb
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨u, h1, h2⟩ := unit_low hN (show 0 < δ / ((N : ℝ) + 1) by positivity)
    refine (hb ⟨u, h1, rfl⟩).trans (h2.trans (le_of_eq ?_))
    field_simp

theorem botU_zero (hN : 1 ≤ N) : botU N 0 = ((N : ℝ) + 1) / 4 := by
  obtain ⟨u, h1, -⟩ := unit_low hN one_pos
  exact (isGLB_zero hN).csInf_eq ⟨_, u, h1, rfl⟩

/-- **At coupling `0` the unfolded lattice of two or more points has no ground state**: no vector of the form domain has the lowest energy. -/
theorem no_ground_state (hN : 1 ≤ N) : ¬ ∃ u : QU N 0, embU N 0 u ≠ 0 ∧ ∀ v : QU N 0, embU N 0 v ≠ 0 →
    energyU 0 u / ‖embU N 0 u‖ ^ 2 ≤ energyU 0 v / ‖embU N 0 v‖ ^ 2 := by
  rintro ⟨u, hu, hmin⟩
  have h0 : 0 < ‖embU N 0 u‖ ^ 2 := by have := norm_pos_iff.2 hu; positivity
  have h1 := energyU_gt hN u hu
  rw [← lt_div_iff₀ h0] at h1
  suffices hb : energyU 0 u / ‖embU N 0 u‖ ^ 2 ∈ lowerBounds {e | ∃ u : QU N 0, ‖embU N 0 u‖ = 1 ∧ energyU 0 u = e} by
    exact absurd ((isGLB_zero hN).2 hb) (not_le.2 h1)
  rintro _ ⟨v, hv, rfl⟩
  have h2 := hmin v fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
  rwa [hv, one_pow, div_one] at h2

/-- **The Hamiltonian at coupling `0` has no eigenvector at the bottom of its energy.** -/
theorem no_bottom_eigenvector (hN : 1 ≤ N) (x : (hamU N 0).domain) (h : hamU N 0 x = ((botU N 0 : ℝ) : ℂ) • (x : HU N)) : (x : HU N) = 0 := by
  by_contra hx
  obtain ⟨u, hu, h1⟩ := hamU_form x
  have h2 := energyU_gt hN u (by rwa [hu])
  have h3 : (⟪(x : HU N), (x : HU N)⟫_ℂ).re = ‖(x : HU N)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h, inner_smul_right, Complex.re_ofReal_mul, h3, botU_zero hN] at h1
  rw [hu] at h2
  linarith

/-! ## 22. The table lattice inside the unfolded lattice -/

/-- Where a function of one point vanishes its derivative does, almost everywhere. -/
theorem ae_fderiv_zero {φ : ℂ → ℂ} (h : ContDiffOn ℝ 1 φ upper) : ∀ᵐ z : ℍ, φ z = 0 → fderiv ℝ φ z = 0 := by
  let s : Set ℂ := {w | w ∈ upper ∧ φ w = 0}
  have hs : MeasurableSet s := by
    have : s = upper ∩ (upper.indicator φ) ⁻¹' {0} := by
      ext w
      by_cases hw : w ∈ upper <;> simp [s, hw]
    rw [this]
    refine isOpen_upper.measurableSet.inter (?_ : MeasurableSet _)
    have h1 : Measurable (upper.indicator φ) := by
      refine measurable_of_restrict_of_restrict_compl isOpen_upper.measurableSet ?_ ?_
      · have e : upper.domRestrict (upper.indicator φ) = upper.domRestrict φ := by ext w; simp [Set.domRestrict]
        rw [e]; exact (continuousOn_iff_continuous_domRestrict.1 h.continuousOn).measurable
      · have e : upperᶜ.domRestrict (upper.indicator φ) = fun _ => 0 := by
          ext w; exact indicator_of_notMem w.2 _
        rw [e]; exact measurable_const
    exact h1 (measurableSet_singleton 0)
  have h1 : ApproximatesLinearOn φ (0 : ℂ →L[ℝ] ℂ) s 0 := fun x hx y hy => by simp [hx.2, hy.2]
  have h2 := h1.norm_fderiv_sub_le (μ := volume) hs (fderiv ℝ φ) fun x hx =>
    ((h.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hx.1)).hasFDerivAt.hasFDerivWithinAt
  rw [ae_restrict_iff' hs, ae_iff] at h2
  rw [ae_iff]
  refine volume_zero_of_image (measure_mono_null ?_ h2)
  rintro _ ⟨z, hz, rfl⟩
  simp only [mem_ofPred_eq, Classical.not_imp] at hz ⊢
  refine ⟨⟨z.im_pos, hz.1⟩, fun h3 => hz.2 ?_⟩
  simpa using h3

/-- Where a function of `M` points vanishes its derivatives do, almost everywhere. -/
theorem ae_DD_zero {G : (Fin M → ℍ) → ℂ} (h : C1N G) (v : ℂ) (i : Fin M) : ∀ᵐ z ∂muN M, G z = 0 → DD v i G z = 0 := by
  let B : Set (Fin M → ℍ) := {z | G z = 0 ∧ DD v i G z ≠ 0}
  have hB : MeasurableSet B := (h.continuous.measurable (measurableSet_singleton 0)).inter
    ((h.continuous_DD v i).measurable (measurableSet_singleton 0)).compl
  have h1 : ∫⁻ z, B.indicator 1 z ∂muN M ≤ ∫⁻ _z, 0 ∂muN M := by
    refine lintegral_slice_le (measurable_one.indicator hB) measurable_const i fun z _ => ?_
    rw [lintegral_zero, nonpos_iff_eq_zero]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_of_ae (ae_fderiv_zero (sl_contDiffOn h (cz_mem z) i))] with w hw
    refine indicator_of_notMem (fun hm => hm.2 ?_) _
    have e1 : sl (exN G) (cz z) i w = 0 := by rw [← F_update, exN_cz]; exact hm.1
    have h2 := fderiv_sl h (Function.update z i w) i v
    rw [sl_update, Function.update_self] at h2
    rw [DD, ← h2, hw e1]; simp
  rw [lintegral_indicator_one hB, lintegral_zero, nonpos_iff_eq_zero] at h1
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h1
  simp only [mem_ofPred_eq, Classical.not_imp] at hz
  exact hz

/-- Dominated convergence in the state space. -/
theorem tendsto_state {x : ℕ → HU N} {y : HU N} {f : ℕ → (Fin (N + 1) → ℍ) → ℂ} {g : (Fin (N + 1) → ℍ) → ℂ} {b : (Fin (N + 1) → ℍ) → ℝ}
    (hx : ∀ n, (x n : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] f n) (hy : (y : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] g) (hb : MemLp b 2 (muU N))
    (h1 : ∀ n, ∀ᵐ z ∂muU N, ‖f n z‖ ≤ b z) (h2 : ∀ᵐ z ∂muU N, ‖g z‖ ≤ b z) (h3 : ∀ᵐ z ∂muU N, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto x atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ n, ‖x n - y‖ ^ 2 = ∫ z, ‖x n z - y z‖ ^ 2 ∂muU N := fun n => by
    refine norm_sq_ae (f := fun z => x n z - y z) ?_
    exact Lp.coeFn_sub _ _
  have h4 : Tendsto (fun n => ‖x n - y‖ ^ 2) atTop (𝓝 0) := by
    simp only [e]
    have h5 : ∫ z, ((fun _ => 0 : (Fin (N + 1) → ℍ) → ℝ) z) ∂muU N = 0 := integral_zero _ _
    rw [← h5]
    refine tendsto_integral_of_dominated_convergence (fun z => 4 * b z ^ 2) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).norm.pow 2
    · have := (memLp_two_iff_integrable_sq_norm hb.1).1 hb
      refine (this.const_mul 4).congr (ae_of_all _ fun z => ?_)
      simp
    · filter_upwards [hx n, hy, h1 n, h2] with z a a' c c'
      rw [a, a', Real.norm_of_nonneg (sq_nonneg _)]
      have := norm_sub_le (f n z) (g z)
      have h0 := norm_nonneg (f n z - g z)
      nlinarith
    · have hxall : ∀ᵐ z ∂muU N, ∀ n, x n z = f n z := ae_all_iff.2 hx
      filter_upwards [hxall, hy, h3] with z a a' c
      simp only [a, a']
      have := ((c.sub_const (g z)).norm.pow 2)
      simpa using this
  have h6 := h4.sqrt
  simpa [Real.sqrt_sq] using h6

/-- On the closed table product a function of the core of the table lattice vanishes unless every point is in the open table. -/
theorem core_wall {F : (Fin M → ℂ) → ℂ} (h : IsCore F) {z : Fin M → ℍ} (hz : ∀ k, z k ∈ closure tile) {i : Fin M} (hi : z i ∉ tile) :
    F (cz z) = 0 := by
  have hc : Continuous fun w : Fin M → ℍ => F (cz (Function.update w i (z i))) :=
    (continuous_F h.c1).comp (continuous_id.update i continuous_const)
  have hcl : IsClosed {w : Fin M → ℍ | F (cz (Function.update w i (z i))) = 0} := isClosed_eq hc continuous_const
  have h1 : allTile M ⊆ {w : Fin M → ℍ | F (cz (Function.update w i (z i))) = 0} := fun w hw => by
    show F (cz (Function.update w i (z i))) = 0
    rw [F_update F]
    have h2 := h.walls i w fun k _ => hw k
    have h3 := hz i
    rw [closure_tile] at h3
    obtain ⟨a, b, c⟩ := h3
    have hn : Complex.normSq (z i) = (z i).re ^ 2 + (z i).im ^ 2 := by rw [Complex.normSq_apply]; show (z i).re * (z i).re + (z i).im * (z i).im = _; ring
    have hw' : (z i).re = 0 ∨ (z i).re = 1 / 2 ∨ (z i).re ^ 2 + (z i).im ^ 2 = 1 := by
      by_contra hcon
      push Not at hcon
      refine hi ⟨lt_of_le_of_ne a (Ne.symm hcon.1), lt_of_le_of_ne b hcon.2.1, lt_of_le_of_ne c ?_⟩
      rw [hn]; exact Ne.symm hcon.2.2
    have h4 := h2 (z i).re (z i).im a b (z i).im_pos (by rw [← hn]; exact c) hw'
    rwa [coe_xy] at h4
  have h5 : z ∈ closure (allTile M) := by
    rw [allTile_eq_pi, closure_pi_set]
    exact fun k _ => hz k
  have h6 : F (cz (Function.update z i (z i))) = 0 := closure_minimal h1 hcl h5
  rwa [Function.update_eq_self] at h6

/-- The sum of the heights. -/
def hsum (z : Fin M → ℍ) : ℝ := ∑ k, (z k).im

theorem im_le_hsum (i : Fin M) (z : Fin M → ℍ) : (z i).im ≤ hsum z :=
  Finset.single_le_sum (f := fun k => (z k).im) (fun k _ => (z k).im_pos.le) (Finset.mem_univ i)

/-- The cut-off factor: `0` where `(n+1)²|F|² ≤ 1` or the heights add up to `2(n+1)` or more, `1` where `(n+1)²|F|² ≥ 2` and they add up to at most
`n + 1`. -/
def cutq (F : (Fin M → ℂ) → ℂ) (n : ℕ) (ζ : Fin M → ℂ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) ^ 2 * ‖F ζ‖ ^ 2 - 1) * Real.smoothTransition (2 - (∑ k, (ζ k).im) / ((n : ℝ) + 1))

/-- The derivative of the smooth step is bounded and is zero off `[0, 1]`. -/
theorem step_deriv : ∃ C : ℝ, 0 ≤ C ∧ (∀ t, |deriv Real.smoothTransition t| ≤ C) ∧
    ∀ t, deriv Real.smoothTransition t ≠ 0 → 0 ≤ t ∧ t ≤ 1 := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have h0 : ∀ t, deriv Real.smoothTransition t ≠ 0 → 0 ≤ t ∧ t ≤ 1 := fun t ht => by
    constructor
    · by_contra hc
      refine ht ?_
      have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 hc)] with s hs using Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq]; simp
    · by_contra hc
      refine ht ?_
      have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 hc)] with s hs using Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [this.deriv_eq]; simp
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hs.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_, h0⟩
  by_cases ht : deriv Real.smoothTransition t = 0
  · rw [ht, abs_zero]; exact le_max_right _ _
  · exact (hC t (h0 t ht)).trans (le_max_left _ _)

theorem cutq_mem (F : (Fin M → ℂ) → ℂ) (n : ℕ) (ζ : Fin M → ℂ) : 0 ≤ cutq F n ζ ∧ cutq F n ζ ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem cutq_smooth {F : (Fin M → ℂ) → ℂ} (h : ContDiffOn ℝ 2 F (upN M)) (n : ℕ) : ContDiffOn ℝ 2 (cutq F n) (upN M) := by
  have hs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  refine (hs.comp_contDiffOn ((contDiffOn_const.mul (h.norm_sq ℝ)).sub contDiffOn_const)).mul (hs.comp_contDiffOn (ContDiff.contDiffOn ?_))
  exact contDiff_const.sub ((ContDiff.sum fun k _ => Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)).div_const _)

/-- **The bound of the derivatives of the function cut off**, with a constant that does not depend on the cut. -/
theorem cut_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : (Fin M → ℂ) → ℂ), ContDiffOn ℝ 2 F (upN M) → ∀ (n : ℕ) (b : Bool) (i : Fin M) (z : Fin M → ℍ),
    ‖DD (dir b) i (fun z => ((cutq F n (cz z) : ℝ) : ℂ) * F (cz z)) z‖ ≤ C * (‖DD (dir b) i (fun z => F (cz z)) z‖ + ‖F (cz z)‖) := by
  obtain ⟨C, hC0, hC, hCs⟩ := step_deriv
  refine ⟨1 + 4 * C + 2 * C, by positivity, fun F hF n b i z => ?_⟩
  have hs : ∀ t, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t := fun t =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  set r : ℝ := (n : ℝ) + 1 with hr
  have hr0 : 0 < r := by positivity
  set f' := fderiv ℝ F (cz z) with hf'
  have dF : HasFDerivAt F f' (cz z) := ((hF.differentiableOn two_ne_zero).differentiableAt (isOpen_upN.mem_nhds (cz_mem z))).hasFDerivAt
  have eF : ∀ v, DD v i (fun z => F (cz z)) z = ((z i).im : ℂ) * f' (Pi.single i v) := fun v => by
    have e : exN (fun z => F (cz z)) =ᶠ[𝓝 (cz z)] F := by
      filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ
      obtain ⟨w, rfl⟩ := upN_cases hζ
      rw [exN_cz]
    rw [DD, e.fderiv_eq]
  -- the factor
  set a1 := r ^ 2 * ‖F (cz z)‖ ^ 2 - 1 with ha1
  set a2 := 2 - (∑ k, (cz z k).im) / r with ha2
  have d1 : HasFDerivAt (fun ζ => r ^ 2 * ‖F ζ‖ ^ 2 - 1) (r ^ 2 • (2 • (innerSL ℝ (F (cz z))).comp f')) (cz z) :=
    ((dF.norm_sq).const_mul (r ^ 2)).sub_const 1
  let ℓ : (Fin M → ℂ) →L[ℝ] ℝ := ∑ k, Complex.imCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℂ) k
  have hℓ : ∀ ζ, ℓ ζ = ∑ k, (ζ k).im := fun ζ => by simp [ℓ]
  have d2 : HasFDerivAt (fun ζ : Fin M → ℂ => 2 - (∑ k, (ζ k).im) / r) (-(r⁻¹ • ℓ)) (cz z) := by
    have k1 := ((ℓ.hasFDerivAt (x := cz z)).const_mul r⁻¹).const_sub 2
    refine k1.congr_of_eventuallyEq (Eventually.of_forall fun ζ => ?_)
    show 2 - (∑ k, (ζ k).im) / r = 2 - r⁻¹ * ℓ ζ
    rw [hℓ, div_eq_inv_mul]
  have dq := ((hs a1).comp_hasFDerivAt (cz z) d1).mul ((hs a2).comp_hasFDerivAt (cz z) d2)
  have dU : HasFDerivAt (fun ζ => cutq F n ζ • F ζ) _ (cz z) := HasFDerivAt.smul dq dF
  have eU : DD (dir b) i (fun z => ((cutq F n (cz z) : ℝ) : ℂ) * F (cz z)) z = ((z i).im : ℂ) * fderiv ℝ (fun ζ => cutq F n ζ • F ζ) (cz z) (Pi.single i (dir b)) := by
    have e : exN (fun z => ((cutq F n (cz z) : ℝ) : ℂ) * F (cz z)) =ᶠ[𝓝 (cz z)] fun ζ => cutq F n ζ • F ζ := by
      filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ
      obtain ⟨w, rfl⟩ := upN_cases hζ
      rw [exN_cz, Complex.real_smul]
    rw [DD, e.fderiv_eq]
  set v := dir b with hv
  have hvi : 0 ≤ v.im ∧ v.im ≤ 1 := by rw [hv]; cases b <;> simp [dir]
  have hℓv : ℓ (Pi.single i v) = v.im := by
    rw [hℓ, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, Complex.zero_im]
    · intro h; exact absurd (Finset.mem_univ i) h
  set s1 := Real.smoothTransition a1
  set s2 := Real.smoothTransition a2
  set t1 := deriv Real.smoothTransition a1
  set t2 := deriv Real.smoothTransition a2
  set A := inner ℝ (F (cz z)) (f' (Pi.single i v)) with hA
  have hval : fderiv ℝ (fun ζ => cutq F n ζ • F ζ) (cz z) (Pi.single i v) =
      (s1 * s2) • f' (Pi.single i v) + (s1 * (t2 * -(r⁻¹ * v.im)) + s2 * (t1 * (r ^ 2 * (2 * A)))) • F (cz z) := by
    rw [dU.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, neg_apply, hℓv,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    simp only [Function.comp_apply]
    push_cast
    rfl
  have hy := (z i).im_pos
  have q1 : 0 ≤ s1 ∧ s1 ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have q2 : 0 ≤ s2 ∧ s2 ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have qA : |A| ≤ ‖F (cz z)‖ * ‖f' (Pi.single i v)‖ := abs_real_inner_le_norm _ _
  -- the two bounds
  have b1 : |t1| * (r ^ 2 * ‖F (cz z)‖ ^ 2) ≤ 2 * C := by
    by_cases h0 : t1 = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    · have k1 := (hCs a1 h0).2
      have k2 : r ^ 2 * ‖F (cz z)‖ ^ 2 ≤ 2 := by rw [ha1] at k1; linarith
      calc _ ≤ C * 2 := mul_le_mul (hC _) k2 (by positivity) hC0
        _ = _ := by ring
  have b2 : |t2| * (r⁻¹ * (z i).im) ≤ 2 * C := by
    by_cases h0 : t2 = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    · have k1 := (hCs a2 h0).1
      have k2 : (z i).im ≤ ∑ k, (cz z k).im := im_le_hsum i z
      have k3 : r⁻¹ * (z i).im ≤ 2 := by
        rw [ha2] at k1
        have k4 : (∑ k, (cz z k).im) / r ≤ 2 := by linarith
        rw [div_eq_inv_mul] at k4
        exact (mul_le_mul_of_nonneg_left k2 (by positivity)).trans k4
      calc _ ≤ C * 2 := mul_le_mul (hC _) k3 (by positivity) hC0
        _ = _ := by ring
  rw [eU, hval, eF, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
  set y := (z i).im
  set P := ‖f' (Pi.single i v)‖
  set Q := ‖F (cz z)‖
  have hP : 0 ≤ P := norm_nonneg _
  have hQ : 0 ≤ Q := norm_nonneg _
  have n1 : ‖(s1 * s2) • f' (Pi.single i v)‖ ≤ P := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg q1.1 q2.1)]
    exact mul_le_of_le_one_left hP (mul_le_one₀ q1.2 q2.1 q2.2)
  have n2 : ‖(s1 * (t2 * -(r⁻¹ * v.im)) + s2 * (t1 * (r ^ 2 * (2 * A)))) • F (cz z)‖ ≤ (|t2| * r⁻¹ + |t1| * (r ^ 2 * (2 * (Q * P)))) * Q := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hQ
    · rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg q1.1, abs_of_nonneg hvi.1, abs_of_pos (inv_pos.2 hr0)]
      refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (mul_nonneg (inv_pos.2 hr0).le hvi.1)) q1.2).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_pos.2 hr0).le hvi.2) (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg q2.1, abs_of_nonneg (sq_nonneg r), abs_two]
      refine (mul_le_of_le_one_left (by positivity) q2.2).trans ?_
      gcongr
  calc y * ‖_ + _‖ ≤ y * (P + (|t2| * r⁻¹ + |t1| * (r ^ 2 * (2 * (Q * P)))) * Q) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add n1 n2)) hy.le
    _ = y * P + |t2| * (r⁻¹ * y) * Q + |t1| * (r ^ 2 * Q ^ 2) * (2 * (y * P)) := by ring
    _ ≤ y * P + 2 * C * Q + 2 * C * (2 * (y * P)) := by gcongr
    _ ≤ (1 + 4 * C + 2 * C) * (y * P + Q) := by nlinarith [mul_nonneg hC0 (mul_nonneg hy.le hP), mul_nonneg hC0 hQ]

/-- The function cut off, on the configurations with every point in the table. -/
def cutU (F : (Fin M → ℂ) → ℂ) (n : ℕ) : (Fin M → ℍ) → ℂ :=
  (allTile M).indicator fun z => ((cutq F n (cz z) : ℝ) : ℂ) * F (cz z)

/-- The set off which it vanishes. -/
def cutK (F : (Fin M → ℂ) → ℂ) (n : ℕ) : Set (Fin M → ℍ) :=
  {z | (∀ k, z k ∈ closure tile) ∧ 1 ≤ ((n : ℝ) + 1) ^ 2 * ‖F (cz z)‖ ^ 2 ∧ hsum z ≤ 2 * ((n : ℝ) + 1)}

theorem isOpen_allTile : IsOpen (allTile M) := by
  rw [allTile_eq_pi]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_tile

theorem cutK_compact {F : (Fin M → ℂ) → ℂ} (h : IsCore F) (n : ℕ) : IsCompact (cutK F n) := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin M => {z : ℍ | 0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq z ∧ z.im ≤ 2 * ((n : ℝ) + 1)}) :=
    isCompact_univ_pi fun _ => isCompact_low _
  refine h1.of_isClosed_subset ?_ fun z hz k _ => ?_
  · have e : cutK F n = (⋂ k, {z : Fin M → ℍ | z k ∈ closure tile}) ∩ ({z | 1 ≤ ((n : ℝ) + 1) ^ 2 * ‖F (cz z)‖ ^ 2} ∩ {z | hsum z ≤ 2 * ((n : ℝ) + 1)}) := by
      ext z; simp [cutK]
    rw [e]
    refine (isClosed_iInter fun k => isClosed_closure.preimage (continuous_apply k)).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (continuous_const.mul ((continuous_F h.c1).norm.pow 2))
    · exact isClosed_le (continuous_finsetSum _ fun k _ => continuous_im.comp (continuous_apply k)) continuous_const
  · have h2 := hz.1 k
    rw [closure_tile] at h2
    exact ⟨h2.1, h2.2.1, h2.2.2, (im_le_hsum k z).trans hz.2.2⟩

theorem cutK_subset {F : (Fin M → ℂ) → ℂ} (h : IsCore F) (n : ℕ) : cutK F n ⊆ allTile M := fun z hz i => by
  by_contra hi
  have h1 := hz.2.1
  rw [core_wall h hz.1 hi] at h1
  norm_num at h1

theorem cutU_off (F : (Fin M → ℂ) → ℂ) (n : ℕ) (z : Fin M → ℍ) (hz : z ∉ cutK F n) : cutU F n z = 0 := by
  by_cases ht : z ∈ allTile M
  · rw [cutU, indicator_of_mem ht]
    have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : cutq F n (cz z) = 0 := by
      by_cases h1 : 1 ≤ ((n : ℝ) + 1) ^ 2 * ‖F (cz z)‖ ^ 2
      · have h2 : 2 * ((n : ℝ) + 1) < hsum z := by
          by_contra hc
          exact hz ⟨fun k => subset_closure (ht k), h1, not_lt.1 hc⟩
        have h3 : 2 - (∑ k, (cz z k).im) / ((n : ℝ) + 1) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hr]; exact h2.le
        rw [cutq, Real.smoothTransition.zero_of_nonpos h3, mul_zero]
      · rw [cutq, Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h1]), zero_mul]
    rw [this, Complex.ofReal_zero, zero_mul]
  · rw [cutU, indicator_of_notMem ht]

theorem cutU_near (F : (Fin M → ℂ) → ℂ) (n : ℕ) {z : Fin M → ℍ} (hz : z ∈ allTile M) :
    cutU F n =ᶠ[𝓝 z] fun z => ((cutq F n (cz z) : ℝ) : ℂ) * F (cz z) := by
  filter_upwards [isOpen_allTile.mem_nhds hz] with w hw
  rw [cutU, indicator_of_mem hw]

theorem c2_cut {F : (Fin M → ℂ) → ℂ} (h : IsCore F) (n : ℕ) : C2N fun z => ((cutq F n (cz z) : ℝ) : ℂ) * F (cz z) :=
  C2N_cz (F := fun ζ => ((cutq F n ζ : ℝ) : ℂ) * F ζ) ((Complex.ofRealCLM.contDiff.comp_contDiffOn (cutq_smooth h.smooth n)).mul h.smooth)

theorem c2_cutU {F : (Fin M → ℂ) → ℂ} (h : IsCore F) (n : ℕ) : C2N (cutU F n) := fun ζ hζ => by
  obtain ⟨z, rfl⟩ := upN_cases hζ
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hz : z ∈ allTile M
  · exact ((c2_cut h n).contDiffAt (isOpen_upN.mem_nhds hζ)).congr_of_eventuallyEq (exN_eventually (cutU_near F n hz))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (exN_eventually (G := cutU F n) (H := fun _ => 0) ?_)
    filter_upwards [(cutK_compact h n).isClosed.isOpen_compl.mem_nhds fun hk => hz (cutK_subset h n hk)] with w hw
    exact cutU_off F n w hw

/-- **The function cut off and carried to the relabelled copies of the table, as a function of the core of the unfolded lattice.** -/
def cutF (F : Core (N + 1)) (n : ℕ) : CoreU (N + 1) :=
  ⟨glue (cutK F.1 n) (cutU F.1 n), (core_of_inside (j := 0) (c2_cutU F.2 n) (cutK_compact F.2 n)
    ((cutK_subset F.2 n).trans fun _ hz => hz 0) (cutU_off F.1 n)).1⟩

theorem cutF_eq (F : Core (N + 1)) (n : ℕ) {z : Fin (N + 1) → ℍ} (hz : z ∈ gset 0) : (cutF F n).1 =ᶠ[𝓝 z] cutU F.1 n := by
  filter_upwards [(isOpen_gset 0).mem_nhds hz] with w hw
  exact (core_of_inside (j := 0) (c2_cutU F.2 n) (cutK_compact F.2 n) ((cutK_subset F.2 n).trans fun _ hz => hz 0) (cutU_off F.1 n)).2 w hw

theorem compU_congr {G H : (Fin M → ℍ) → ℂ} {z : Fin M → ℍ} (h : G =ᶠ[𝓝 z] H) (ε : ℝ) (c : CompU M) : compU ε G c z = compU ε H c z := by
  rcases c with (_ | ⟨i, b⟩) | i
  · exact h.eq_of_nhds
  · exact DD_congr h _ _
  · show _ * G z = _ * H z; rw [h.eq_of_nhds]

theorem compU_zero (ε : ℝ) (c : CompU M) (z : Fin M → ℍ) : compU ε (fun _ => 0) c z = 0 := by
  rcases c with (_ | ⟨i, b⟩) | i
  · rfl
  · exact DD_const _ _ _ _
  · exact mul_zero _

/-- The components of the function cut off, in the gauge. -/
theorem comp_cutF (ε : ℝ) (F : Core (N + 1)) (n : ℕ) (c : CompU (N + 1)) {z : Fin (N + 1) → ℍ} (hz : z ∈ gset 0) :
    compU ε (cutF F n).1 c z = (allTile (N + 1)).indicator (compU ε (fun z => ((cutq F.1 n (cz z) : ℝ) : ℂ) * F.1 (cz z)) c) z := by
  rw [compU_congr (cutF_eq F n hz)]
  by_cases ht : z ∈ allTile (N + 1)
  · rw [indicator_of_mem ht, compU_congr (cutU_near F.1 n ht)]
  · rw [indicator_of_notMem ht, compU_congr (H := fun _ => 0), compU_zero]
    filter_upwards [(cutK_compact F.2 n).isClosed.isOpen_compl.mem_nhds fun hk => ht (cutK_subset F.2 n hk)] with w hw
    exact cutU_off F.1 n w hw

/-- The components of the extension by zero of a vector of the form domain of the table lattice. -/
def tabC (N : ℕ) (ε : ℝ) : CompU (N + 1) → (QN (N + 1) →L[ℂ] HU N)
  | Sum.inl c => (extZ N).toContinuousLinearMap ∘L (PiLp.proj 2 (fun _ : Comp (N + 1) => HN (N + 1)) c : GS (N + 1) →L[ℂ] HN (N + 1)) ∘L
      (QN (N + 1)).subtypeL
  | Sum.inr i => ((√ε : ℝ) : ℂ) • ((extZ N).toContinuousLinearMap ∘L couple i)

theorem comp_eq_compU {F : (Fin M → ℂ) → ℂ} (h : IsCore F) (ε : ℝ) (c : Comp M) (z : Fin M → ℍ) :
    comp F c z = compU ε (fun z => F (cz z)) (Sum.inl c) z := by
  have e : exN (fun z => F (cz z)) =ᶠ[𝓝 (cz z)] F := by
    filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ
    obtain ⟨w, rfl⟩ := upN_cases hζ
    rw [exN_cz]
  rcases c with _ | ⟨i, _ | _⟩
  · rfl
  · show Dy i F z = DD (dir false) i _ z
    rw [Dy_eq h.c1, DD, e.fderiv_eq]; rfl
  · show Dx i F z = DD (dir true) i _ z
    rw [Dx_eq h.c1, DD, e.fderiv_eq]; rfl

/-- On the core they are the components of the function, extended by zero. -/
theorem tabC_core (ε : ℝ) (F : Core (N + 1)) (c : CompU (N + 1)) : (tabC N ε c (toQ F) : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N]
    (allTile (N + 1)).indicator (compU ε (fun z => F.1 (cz z)) c) := by
  have key : ∀ {x : HN (N + 1)} {f : (Fin (N + 1) → ℍ) → ℂ}, (x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muN (N + 1)] f →
      (extZ N x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] (allTile (N + 1)).indicator f := fun {x f} hx => by
    have h1 : (x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[(muU N).restrict (allTile (N + 1))] f :=
      (Measure.absolutelyContinuous_of_eq (muN_eq_restrict 0).symm).ae_le hx
    filter_upwards [extZ_ae N x, (ae_restrict_iff' measurableSet_allTile).1 h1] with z a b
    rw [a]
    by_cases hz : z ∈ allTile (N + 1)
    · rw [indicator_of_mem hz, indicator_of_mem hz, b hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rcases c with c | i
  · refine key (x := cv c F) ((cv_ae c F).trans (ae_of_all _ fun z => comp_eq_compU F.2 ε c z))
  · have h1 : (couple i (toQ F) : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muN (N + 1)] fun z => ((gap i z : ℝ) : ℂ) * F.1 (cz z) := by
      filter_upwards [couple_ae (toQ F) i, cv_ae none F] with z a b
      rw [a]
      have : embN (N + 1) (toQ F) z = F.1 (cz z) := b
      rw [this]
    have h2 := Lp.coeFn_smul ((√ε : ℝ) : ℂ) (extZ N (couple i (toQ F)))
    filter_upwards [h2, key h1] with z a b
    refine Eq.trans a ?_
    rw [Pi.smul_apply, b, smul_eq_mul]
    by_cases hz : z ∈ allTile (N + 1)
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      simp only [compU]
      push_cast; ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

/-- **The function cut off converges in energy to the function.** -/
theorem tendsto_cutF (ε : ℝ) (F : Core (N + 1)) (c : CompU (N + 1)) :
    Tendsto (fun n => cvU ε c (cutF F n)) atTop (𝓝 (tabC N ε c (toQ F))) := by
  have hF : IsCore F.1 := F.2
  have hG : C2N fun z => F.1 (cz z) := C2N_cz hF.smooth
  have hS := (isOpen_gset (0 : Fin (N + 1))).measurableSet
  obtain ⟨C, hC0, hC⟩ := cut_bound (M := N + 1)
  -- the bound
  have mem : ∀ c, MemLp (compU ε (fun z => F.1 (cz z)) c) 2 (muN (N + 1)) := fun c => by
    rcases c with c | i
    · exact (memLp_congr_ae (ae_of_all _ fun z => comp_eq_compU hF ε c z)).1 (hF.memc c)
    · have h1 := (memLp_couple (toQ F) i).const_mul ((√ε : ℝ) : ℂ)
      refine (memLp_congr_ae ?_).1 h1
      filter_upwards [cv_ae none F] with z b
      have : embN (N + 1) (toQ F) z = F.1 (cz z) := b
      rw [this]
      simp only [compU]
      push_cast; ring
  let b : (Fin (N + 1) → ℍ) → ℝ := fun z => (C + 1) * (‖compU ε (fun z => F.1 (cz z)) c z‖ + ‖F.1 (cz z)‖)
  have hb : MemLp ((allTile (N + 1)).indicator b) 2 (muU N) := by
    rw [memLp_indicator_iff_restrict measurableSet_allTile, ← muN_eq_restrict 0]
    exact ((mem c).norm.add (mem (Sum.inl none)).norm).const_mul (C + 1)
  have q : ∀ n (z : Fin (N + 1) → ℍ), ‖((cutq F.1 n (cz z) : ℝ) : ℂ)‖ ≤ 1 := fun n z => by
    rw [Complex.norm_real, Real.norm_of_nonneg (cutq_mem _ _ _).1]; exact (cutq_mem _ _ _).2
  have bnd : ∀ n z, ‖compU ε (fun z => ((cutq F.1 n (cz z) : ℝ) : ℂ) * F.1 (cz z)) c z‖ ≤ b z := fun n z => by
    have k0 := norm_nonneg (compU ε (fun z => F.1 (cz z)) c z)
    have k1 := norm_nonneg (F.1 (cz z))
    have k2 : ‖compU ε (fun z => F.1 (cz z)) c z‖ ≤ b z := by
      simp only [b]; nlinarith [mul_nonneg hC0 (add_nonneg k0 k1)]
    rcases c with (_ | ⟨i, d⟩) | i
    · refine le_trans ?_ k2
      show ‖_ * F.1 (cz z)‖ ≤ ‖F.1 (cz z)‖
      rw [norm_mul]; exact mul_le_of_le_one_left k1 (q n z)
    · refine (hC F.1 hF.smooth n d i z).trans ?_
      show C * (‖compU ε (fun z => F.1 (cz z)) (Sum.inl (some (i, d))) z‖ + ‖F.1 (cz z)‖) ≤ _
      simp only [b]; nlinarith
    · refine le_trans ?_ k2
      show ‖_ * (_ * F.1 (cz z))‖ ≤ ‖_ * F.1 (cz z)‖
      rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left k1 (q n z)) (norm_nonneg _)
  have ind : ∀ {f : (Fin (N + 1) → ℍ) → ℂ} {z : Fin (N + 1) → ℍ}, ‖f z‖ ≤ b z →
      ‖(allTile (N + 1)).indicator f z‖ ≤ (allTile (N + 1)).indicator b z := fun {f z} h => by
    by_cases hz : z ∈ allTile (N + 1)
    · rwa [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, norm_zero]
  -- the limit
  have hz0 : ∀ᵐ z ∂muU N, z ∈ allTile (N + 1) → F.1 (cz z) = 0 → compU ε (fun z => F.1 (cz z)) c z = 0 := by
    have h1 : ∀ᵐ z ∂muN (N + 1), F.1 (cz z) = 0 → compU ε (fun z => F.1 (cz z)) c z = 0 := by
      rcases c with (_ | ⟨i, d⟩) | i
      · exact ae_of_all _ fun z h => h
      · exact ae_DD_zero hG.c1 (dir d) i
      · exact ae_of_all _ fun z h => by show _ * F.1 (cz z) = 0; rw [h, mul_zero]
    exact (ae_restrict_iff' measurableSet_allTile).1 ((Measure.absolutelyContinuous_of_eq (muN_eq_restrict 0).symm).ae_le h1)
  refine tendsto_state (f := fun n => (allTile (N + 1)).indicator (compU ε (fun z => ((cutq F.1 n (cz z) : ℝ) : ℂ) * F.1 (cz z)) c))
    (b := (allTile (N + 1)).indicator b) (fun n => ?_) (tabC_core ε F c) hb (fun n => ae_of_all _ fun z => ind (bnd n z))
    (ae_of_all _ fun z => ind ?_) ?_
  · filter_upwards [cvU_ae ε c (cutF F n), ae_restrict_mem hS] with z a hz
    rw [a, comp_cutF ε F n c hz]
  · have k0 := norm_nonneg (compU ε (fun z => F.1 (cz z)) c z)
    have k1 := norm_nonneg (F.1 (cz z))
    simp only [b]; nlinarith [mul_nonneg hC0 (add_nonneg k0 k1)]
  · filter_upwards [hz0] with z h0
    by_cases hz : z ∈ allTile (N + 1)
    · simp only [indicator_of_mem hz]
      have cF := continuous_F hF.c1
      by_cases hzF : F.1 (cz z) = 0
      · rw [h0 hz hzF]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [compU_congr (H := fun _ => 0), compU_zero]
        have h1 : ∀ᶠ w in 𝓝 z, ((n : ℝ) + 1) ^ 2 * ‖F.1 (cz w)‖ ^ 2 < 1 :=
          (continuous_const.mul (cF.norm.pow 2)).continuousAt.eventually_lt_const (by
            show ((n : ℝ) + 1) ^ 2 * ‖F.1 (cz z)‖ ^ 2 < 1
            rw [hzF]; norm_num)
        filter_upwards [h1] with w hw
        rw [cutq, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, Complex.ofReal_zero, zero_mul]
      · refine tendsto_const_nhds.congr' ?_
        have p : 0 < ‖F.1 (cz z)‖ ^ 2 := by have := norm_pos_iff.2 hzF; positivity
        obtain ⟨n0, hn0⟩ := exists_nat_gt (max (2 / ‖F.1 (cz z)‖ ^ 2) (hsum z))
        filter_upwards [eventually_ge_atTop n0] with n hn
        have hn' : (n0 : ℝ) ≤ n := by exact_mod_cast hn
        have g1 : 2 / ‖F.1 (cz z)‖ ^ 2 < (n : ℝ) + 1 := by linarith [le_max_left (2 / ‖F.1 (cz z)‖ ^ 2) (hsum z)]
        have g2 : hsum z < (n : ℝ) + 1 := by linarith [le_max_right (2 / ‖F.1 (cz z)‖ ^ 2) (hsum z)]
        have hr : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
        rw [div_lt_iff₀ p] at g1
        have g3 : 2 < ((n : ℝ) + 1) ^ 2 * ‖F.1 (cz z)‖ ^ 2 := by nlinarith
        refine (compU_congr ?_ ε c).symm
        have h1 : ∀ᶠ w in 𝓝 z, 2 < ((n : ℝ) + 1) ^ 2 * ‖F.1 (cz w)‖ ^ 2 :=
          (continuous_const.mul (cF.norm.pow 2)).continuousAt.eventually_const_lt g3
        have ch : Continuous (hsum : (Fin (N + 1) → ℍ) → ℝ) := continuous_finsetSum _ fun k _ => continuous_im.comp (continuous_apply k)
        filter_upwards [h1, ch.continuousAt.eventually_lt_const g2] with w a a'
        have a2 : 1 ≤ 2 - (∑ k, (cz w k).im) / ((n : ℝ) + 1) := by
          have : (∑ k, (cz w k).im) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).2 a'.le
          linarith
        rw [cutq, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le a2, mul_one, Complex.ofReal_one, one_mul]
    · simp only [indicator_of_notMem hz]
      exact tendsto_const_nhds

/-- **The extension by zero carries the form domain of the table lattice into that of the unfolded lattice.** -/
theorem tab_mem (ε : ℝ) (u : QN (N + 1)) : (WithLp.toLp 2 fun c => tabC N ε c u : GSU N) ∈ QU N ε := by
  have hc : Continuous fun u : QN (N + 1) => (WithLp.toLp 2 fun c => tabC N ε c u : GSU N) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => (tabC N ε c).continuous)
  have hcl : IsClosed {u : QN (N + 1) | (WithLp.toLp 2 fun c => tabC N ε c u : GSU N) ∈ QU N ε} :=
    (Submodule.isClosed_topologicalClosure _).preimage hc
  refine dense_toQ.induction_on (p := fun u : QN (N + 1) => (WithLp.toLp 2 fun c => tabC N ε c u : GSU N) ∈ QU N ε) u hcl fun F => ?_
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b := atTop) (f := fun n => grU ε (cutF F n)) ?_
    (Eventually.of_forall fun n => Submodule.le_topologicalClosure _ ⟨_, rfl⟩)
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun c => tendsto_cutF ε F c)

/-- **The form domain of the table lattice in that of the unfolded lattice**: extension by zero. -/
def tabQ (N : ℕ) (ε : ℝ) : QN (N + 1) →ₗ[ℂ] QU N ε where
  toFun u := ⟨_, tab_mem ε u⟩
  map_add' u v := Subtype.ext (by ext1 c; exact map_add (tabC N ε c) u v)
  map_smul' a u := Subtype.ext (by ext1 c; exact map_smul (tabC N ε c) a u)

/-- It is the extension by zero of the function. -/
theorem embU_tabQ (ε : ℝ) (u : QN (N + 1)) : embU N ε (tabQ N ε u) = extZ N (embN (N + 1) u) := rfl

/-- **The energy of the unfolded lattice, on a state of the table lattice extended by zero, is the energy of the table lattice.** -/
theorem energyU_tabQ {ε : ℝ} (hε : 0 ≤ ε) (u : QN (N + 1)) : energyU ε (tabQ N ε u) = energyN (N + 1) ε u := by
  have h1 : (⟪u, coupOp (N + 1) u⟫_ℂ).re = ∑ i, ‖couple i u‖ ^ 2 := by
    rw [inner_coupOp_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h2 := re_inner_formM (N + 1) ε u
  rw [re_inner_pert, norm_QN', h1] at h2
  have h3 : ∀ c, ‖((tabQ N ε u : QU N ε) : GSU N) (Sum.inl c)‖ = ‖(u : GS (N + 1)) c‖ := fun c => (extZ N).norm_map _
  have h4 : ∀ i, ‖((tabQ N ε u : QU N ε) : GSU N) (Sum.inr i)‖ ^ 2 = ε * ‖couple i u‖ ^ 2 := fun i => by
    show ‖((√ε : ℝ) : ℂ) • extZ N (couple i u)‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hε, (extZ N).norm_map]
  rw [energyU]
  simp only [h3, h4]
  rw [← Finset.mul_sum]
  linarith

/-- **The lowest energy of the unfolded lattice is at most that of the table lattice.** -/
theorem botU_le {κ : Type*} (T : WaveSystem κ) {ε : ℝ} (hε : 0 ≤ ε) : botU N ε ≤ lamN T (N + 1) 0 ε := by
  obtain ⟨e, he, -, -⟩ := exists_ham_eigenbasis T (N + 1) hε
  obtain ⟨h, h1⟩ := he 0
  obtain ⟨u, hu, h2⟩ := (mem_op_iff (formE T (N + 1)) (one_le_formM (N + 1) hε) (e 0) _).1 ⟨h, h1⟩
  have hu' : embN (N + 1) u = e 0 := hu
  have h3 := congrArg Complex.re (h2 u)
  have n1 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have h5 : (⟪e 0, e 0⟫_ℂ).re = 1 := by
    have : (⟪e 0, e 0⟫_ℂ).re = ‖e 0‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [this, n1, one_pow]
  rw [hu, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, h5, mul_one] at h3
  have h4 := re_inner_formM (N + 1) ε u
  rw [hu', n1, one_pow, h3] at h4
  rw [h4, ← energyU_tabQ hε]
  refine csInf_le ⟨0, ?_⟩ ⟨tabQ N ε u, ?_, rfl⟩
  · rintro _ ⟨v, -, rfl⟩; exact energyU_nonneg v
  · rw [embU_tabQ, (extZ N).norm_map, hu', n1]

/-! ## 23. The energy of a function -/

/-- The energy `∑_i ∫ |∇_i U|² + ε ∫ (∑_i d(z_i, z_{i+1})²) |U|²` of a function of `M` points, over a measure. -/
def energyOn (μ : Measure (Fin M → ℍ)) (ε : ℝ) (U : (Fin M → ℍ) → ℂ) : ℝ :=
  ∑ i, ∫ z, gden i U z ∂μ + ε * ∫ z, coupling z * ‖U z‖ ^ 2 ∂μ

/-- **The energy of a function of the core is the integral of its energy density over the gauge.** -/
theorem energyU_toQU {ε : ℝ} (hε : 0 ≤ ε) (F : CoreU (N + 1)) : energyU ε (toQU ε F) = energyOn (muU N) ε F.1 := by
  have h0 : ∀ i, ‖((toQU ε F : QU N ε) : GSU N) (Sum.inl (some (i, true)))‖ ^ 2 +
      ‖((toQU ε F : QU N ε) : GSU N) (Sum.inl (some (i, false)))‖ ^ 2 = ∫ z, gden i F.1 z ∂muU N := fun i => norm_grad ε F i
  rw [energyU_eq hε, energyOn, Finset.sum_congr rfl fun i _ => h0 i]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [stU_ae F] with z hz
  rw [embU_toQU, hz]

/-- **Green's identity on the core**: `∫ F̄ (hamH ε F)` is the energy. -/
theorem green_energy {ε : ℝ} (hε : 0 ≤ ε) (F : CoreU (N + 1)) :
    ∫ z, conj (F.1 z) * hamH ε F.1 z ∂muU N = ((energyOn (muU N) ε F.1 : ℝ) : ℂ) := by
  have h1 := inner_toQU hε (toQU ε F) F
  have h2 : ⟪toQU ε F, toQU ε F⟫_ℂ = ((‖toQU ε F‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toQU ε F)).trans (by norm_cast)
  have h3 : ⟪stU F, stU F⟫_ℂ = ((‖stU F‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2, norm_QU, embU_toQU, inner_add_right, h3, Complex.ofReal_add, add_right_inj, energyU_toQU hε,
    inner_ae (stU_ae F) (hvU_ae ε F)] at h1
  exact h1.symm

theorem hamH_congr {G H : (Fin M → ℍ) → ℂ} (hG : C2N G) (hH : C2N H) {S : Set (Fin M → ℍ)} (hS : IsOpen S) (h : EqOn G H S) (ε : ℝ)
    {z : Fin M → ℍ} (hz : z ∈ S) : hamH ε G z = hamH ε H z := by
  have h1 : ∀ v i, EqOn (DD v i G) (DD v i H) S := fun v i w hw => DD_congr (h.eventuallyEq_of_mem (hS.mem_nhds hw)) v i
  have h2 : ∀ i, lapH i G z = lapH i H z := fun i => by
    rw [lapH_eq hG, lapH_eq hH, DD_congr ((h1 1 i).eventuallyEq_of_mem (hS.mem_nhds hz)), h1 _ _ hz,
      DD_congr ((h1 Complex.I i).eventuallyEq_of_mem (hS.mem_nhds hz))]
  rw [hamH, hamH, h hz]
  simp only [h2]

/-- **Green's identity for the unfolded lattice on functions with compact support inside the table gauge**: for `U` of class `C²`,
`∫ Ū (∑_i −y_i²Δ_i U + ε ∑_i d(z_i, z_{i+1})² U) = ∑_i ∫ |∇_i U|² + ε ∫ (∑_i d(z_i, z_{i+1})²) |U|²`. -/
theorem green_inside {ε : ℝ} (hε : 0 ≤ ε) {K : Set (Fin (N + 1) → ℍ)} {U : (Fin (N + 1) → ℍ) → ℂ} (hU : C2N U) (hK : IsCompact K)
    (hK0 : K ⊆ gset 0) (h0 : ∀ z, z ∉ K → U z = 0) :
    ∫ z, conj (U z) * hamH ε U z ∂muU N = ((energyOn (muU N) ε U : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := core_of_inside hU hK hK0 h0
  have hS := isOpen_gset (0 : Fin (N + 1))
  have h3 := green_energy hε ⟨_, h1⟩
  have e1 : ∫ z, conj (U z) * hamH ε U z ∂muU N = ∫ z, conj (glue K U z) * hamH ε (glue K U) z ∂muU N :=
    setIntegral_congr_fun hS.measurableSet fun z hz => by
      show conj (U z) * hamH ε U z = conj (glue K U z) * hamH ε (glue K U) z
      rw [h2 z hz, hamH_congr h1.smooth hU hS h2 ε hz]
  have e2 : energyOn (muU N) ε U = energyOn (muU N) ε (glue K U) := by
    rw [energyOn, energyOn]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun hS.measurableSet fun z hz => ?_
      have h4 : glue K U =ᶠ[𝓝 z] U := EqOn.eventuallyEq_of_mem h2 (hS.mem_nhds hz)
      show gden i U z = gden i (glue K U) z
      rw [gden, gden, DD_congr h4, DD_congr h4]
    · congr 1
      refine setIntegral_congr_fun hS.measurableSet fun z hz => ?_
      show coupling z * ‖U z‖ ^ 2 = coupling z * ‖glue K U z‖ ^ 2
      rw [h2 z hz]
  rw [e1, e2]
  exact h3

/-- **A common relabelling does not change the energy** of a function of `M` points of `ℍ`. -/
theorem energy_relabel (g : W) (ε : ℝ) {U : (Fin M → ℍ) → ℂ} (hU : C2N U) : energyOn (volN M) ε (fun z => U (g • z)) = energyOn (volN M) ε U := by
  rw [energyOn, energyOn]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gden_smul hU]
    exact integral_smul_eq_self (gden i U)
  · congr 1
    rw [← integral_smul_eq_self (g := g) (fun z => coupling z * ‖U z‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show coupling z * _ = coupling (g • z) * _
    rw [show coupling (g • z) = coupling z from coupling_smul g z]

/-- **The energy of a function of the core is the same in every gauge.** -/
theorem energy_gauge (ε : ℝ) {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) (j k : Fin M) : energyOn (muG j) ε G = energyOn (muG k) ε G := by
  rw [energyOn, energyOn]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => (isFundamentalDomain_gset j).setIntegral_eq (isFundamentalDomain_gset k) fun g z => h.gden_inv g i z
  · congr 1
    refine (isFundamentalDomain_gset j).setIntegral_eq (isFundamentalDomain_gset k) fun g z => ?_
    show coupling (g • z) * ‖G (g • z)‖ ^ 2 = _
    rw [show coupling (g • z) = coupling z from coupling_smul g z, show G (g • z) = _ from h.odd g z, norm_mul, norm_chi, one_mul]

/-! ## 24. The point held in the table meets no wall -/

/-- **With one point the functions of the core vanish on the walls.** -/
theorem wall_one (F : CoreU 1) {z : Fin 1 → ℍ} (hz : z 0 ∈ frontier tile) : F.1 z = 0 := by
  obtain ⟨g, hg, hf⟩ := (WallCrossing.noCopy_iff_swap (z 0)).1 ((WallCrossing.noCopy_iff_frontier (z 0)).2 ⟨1, by rwa [one_smul]⟩)
  have h1 := (F.2 : IsCoreU F.1).odd g z
  have h2 : (fun k => g • z k) = z := funext fun k => by rw [Subsingleton.elim k 0]; exact hf
  rw [h2, hg] at h1
  push_cast at h1
  linear_combination (1 / 2 : ℂ) * h1

/-- **With two or more points they do not**: the point `0` is held in the table by the choice of the gauge, not by a wall. -/
theorem no_wall (hN : 1 ≤ N) : ∃ (F : CoreU (N + 1)) (z : Fin (N + 1) → ℍ), z 0 ∈ frontier tile ∧ F.1 z ≠ 0 := by
  let j : Fin (N + 1) := Fin.last N
  have hj : (0 : Fin (N + 1)) ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
  let z : Fin (N + 1) → ℍ := fun k => if k = j then zA else UpperHalfPlane.I
  have hz : z ∈ gset j := by show z j ∈ tile; simp only [z, if_true]; exact zA_mem
  have he := isOpenEmbedding_cz (M := N + 1)
  obtain ⟨f, f1, f2, f3, -, f5⟩ := exists_contDiff_tsupport_subset (n := 2) (E := Fin (N + 1) → ℂ) (s := cz '' gset j) (x := cz z)
    ((he.isOpenMap _ (isOpen_gset j)).mem_nhds ⟨z, hz, rfl⟩)
  have hK : IsCompact (cz ⁻¹' tsupport f : Set (Fin (N + 1) → ℍ)) :=
    (he.isInducing.isCompact_preimage_iff (f1.trans (image_subset_range _ _))).2 f2
  obtain ⟨h1, h2⟩ := core_of_inside (j := j) (U := fun z => ((f (cz z) : ℝ) : ℂ))
    (C2N_cz (F := fun ζ => ((f ζ : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp f3).contDiffOn) hK
    (fun w hw => by obtain ⟨w', hw', e⟩ := f1 hw; rwa [he.injective e] at hw')
    fun w hw => by rw [image_eq_zero_of_notMem_tsupport hw, Complex.ofReal_zero]
  refine ⟨⟨_, h1⟩, z, ?_, ?_⟩
  · have e : z 0 = UpperHalfPlane.I := by simp only [z, if_neg hj]
    rw [e, isOpen_tile.frontier_eq, closure_tile]
    have hre : UpperHalfPlane.I.re = 0 := I_re
    have him : UpperHalfPlane.I.im = 1 := I_im
    have hn : Complex.normSq UpperHalfPlane.I = 1 := by
      rw [Complex.normSq_apply]
      show UpperHalfPlane.I.re * UpperHalfPlane.I.re + UpperHalfPlane.I.im * UpperHalfPlane.I.im = 1
      rw [hre, him]; norm_num
    exact ⟨⟨hre.ge, by rw [hre]; norm_num, hn.ge⟩, fun h => h.1.ne' hre⟩
  · show glue (cz ⁻¹' tsupport f) (fun z => ((f (cz z) : ℝ) : ℂ)) z ≠ 0
    rw [h2 z hz, f5]
    simp

/-! ## 25. The evolutions -/

section flow

variable (L : ℝ) (g c : ℕ → ℝ → ℝ) (n : ℕ)

/-- **A unitary evolution of the unfolded lattice of `n + 1` points on the circle**, the definition `RH.GravityLaw.Root.IsLatticeFlow` with the
states `HU n` for the states of the table and `hamU` for `ham`: `V τ σ` carries states at the time `σ` to states at the time `τ`, and
`i d/dt ⟪F, V t σ x⟫ = ⟪H(t) F, V t σ x⟫` for every state `x` and every `F` of the core, which is in the domain at every coupling (`hamU_core`);
`H(t) = rate · (hamU − λ_0)`, at the coupling `eps g n t`, and `λ_0` is the lowest energy `botU`, which need not be an eigenvalue. -/
structure IsUnfoldedFlow (V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) : Prop where
  refl : ∀ τ, V τ τ = 1
  comp : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ
  continuous : ∀ σ x, Continuous fun τ => V τ σ x
  schrodinger : ∀ (σ : ℝ) (x : HU n) (F : CoreU (n + 1)) (τ : ℝ),
    ∃ h : stU F ∈ (hamU n (eps g n τ)).domain,
      HasDerivAt (fun t => ⟪stU F, V t σ x⟫_ℂ) (-Complex.I * ((rate L g c n τ : ℝ) *
        (⟪hamU n (eps g n τ) ⟨stU F, h⟩, V τ σ x⟫_ℂ - (botU n (eps g n τ) : ℝ) * ⟪stU F, V τ σ x⟫_ℂ))) τ

variable {L g c n}

/-- **The equation with the differential expression** `hamH` of the tree in the place of the operator. -/
theorem schrodinger_iff {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (σ : ℝ) (x : HU n) (F : CoreU (n + 1)) (τ : ℝ) :
    (∃ h : stU F ∈ (hamU n (eps g n τ)).domain, HasDerivAt (fun t => ⟪stU F, V t σ x⟫_ℂ) (-Complex.I * ((rate L g c n τ : ℝ) *
        (⟪hamU n (eps g n τ) ⟨stU F, h⟩, V τ σ x⟫_ℂ - (botU n (eps g n τ) : ℝ) * ⟪stU F, V τ σ x⟫_ℂ))) τ) ↔
      HasDerivAt (fun t => ⟪stU F, V t σ x⟫_ℂ) (-Complex.I * ((rate L g c n τ : ℝ) *
        (∫ z, conj (hamH (eps g n τ) F.1 z) * V τ σ x z ∂muU n - (botU n (eps g n τ) : ℝ) * ⟪stU F, V τ σ x⟫_ℂ))) τ := by
  obtain ⟨h, e⟩ := hamU_core (eps_nonneg g n τ) F
  have e2 : ⟪hvU (eps g n τ) F, V τ σ x⟫_ℂ = ∫ z, conj (hamH (eps g n τ) F.1 z) * V τ σ x z ∂muU n :=
    inner_ae (hvU_ae _ F) (EventuallyEq.refl _ _)
  constructor
  · rintro ⟨h', d⟩; rw [e, e2] at d; exact d
  · intro d; exact ⟨h, by rw [e, e2]; exact d⟩

/-- An evolution read `s` later is an evolution for any couplings with the same `eps` and `rate`, `s` later. -/
theorem unfolded_shift {L' : ℝ} {g' c' : ℕ → ℝ → ℝ} {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (h : IsUnfoldedFlow L g c n V) (s : ℝ)
    (he : ∀ τ, eps g' n τ = eps g n (τ + s)) (hr : ∀ τ, rate L' g' c' n τ = rate L g c n (τ + s)) :
    IsUnfoldedFlow L' g' c' n fun τ σ => V (τ + s) (σ + s) where
  refl τ := h.refl _
  comp ρ σ τ := h.comp _ _ _
  continuous σ x := (h.continuous (σ + s) x).comp (continuous_id.add continuous_const)
  schrodinger σ x F τ := by
    obtain ⟨hd, D⟩ := h.schrodinger (σ + s) x F (τ + s)
    rw [he, hr]
    exact ⟨hd, D.comp_add_const τ s⟩

/-- **The cover law for the unfolded lattice**: the evolution of the theory `(e^c L, e^c ħ)` is that of the theory `(L, ħ)`, read `c` later. -/
theorem unfolded_cover {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) (s : ℝ) {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n}
    (hV : IsUnfoldedFlow L (gCl ħ) (cCl ħ) n V) :
    IsUnfoldedFlow (Real.exp s * L) (gCl (Real.exp s * ħ)) (cCl (Real.exp s * ħ)) n fun τ σ => V (τ + s) (σ + s) :=
  unfolded_shift hV s (CoverPlanck.eps_cover h s n) fun τ => CoverPlanck.rate_cover h hL s n τ _

/-- **The cover of degree `d`** multiplies `ħ` and `L` by `d`: its evolution is read `log d` later. -/
theorem unfolded_degree {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) {d : ℕ} (hd : 0 < d) {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n}
    (hV : IsUnfoldedFlow L (gCl ħ) (cCl ħ) n V) :
    IsUnfoldedFlow (d * L) (gCl (d * ħ)) (cCl (d * ħ)) n fun τ σ => V (τ + Real.log d) (σ + Real.log d) := by
  have h1 := unfolded_cover h hL (Real.log d) hV
  rwa [Real.exp_log (Nat.cast_pos.2 hd)] at h1

/-- **A common relabelling as an operator on the states.** -/
def relU (n : ℕ) (g : W) : HU n ≃ₗᵢ[ℂ] HU n where
  toFun F := (chi g : ℂ) • F
  invFun F := (chi g : ℂ) • F
  map_add' F G := smul_add _ _ _
  map_smul' a F := smul_comm _ _ _
  left_inv F := by show (chi g : ℂ) • (chi g : ℂ) • F = F; rw [smul_smul, chi_sq', one_smul]
  right_inv F := by show (chi g : ℂ) • (chi g : ℂ) • F = F; rw [smul_smul, chi_sq', one_smul]
  norm_map' F := by show ‖(chi g : ℂ) • F‖ = _; rw [norm_smul, norm_chi, one_mul]

/-- **It is the relabelling**: extend a state to all configurations with the sign, relabel all the points at once, and read the result in the
gauge. -/
theorem relU_ae (g : W) (F : HU n) :
    (relU n g F : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muU n] fun z => glue (gset 0) F (g • z) := by
  have hd : ∀ (g : W) (z : Fin (n + 1) → ℍ), z ∈ gset 0 → g • z ∈ gset 0 → g = 1 := fun _ _ h1 h2 => smul_mem_gset h1 h2
  filter_upwards [Lp.coeFn_smul (chi g : ℂ) F, ae_restrict_mem (isOpen_gset (0 : Fin (n + 1))).measurableSet] with z a hz
  have h1 : glue (gset 0) (F : (Fin (n + 1) → ℍ) → ℂ) z = F z := by
    rw [glue_of_mem hd (g := 1) (by rwa [one_smul]), chi_one, one_smul]; simp
  rw [show glue (gset 0) (F : (Fin (n + 1) → ℍ) → ℂ) (g • z) = _ from glue_odd hd g z, h1]
  exact a

/-- **A common relabelling carries an evolution to an evolution**, the same one: it commutes with it. -/
theorem flow_relabel (g₀ : W) {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (h : IsUnfoldedFlow L g c n V) :
    (∀ τ σ x, V τ σ (relU n g₀ x) = relU n g₀ (V τ σ x)) ∧
      IsUnfoldedFlow L g c n fun τ σ => (relU n g₀).symm.trans ((V τ σ).trans (relU n g₀)) := by
  have h1 : ∀ τ σ x, V τ σ (relU n g₀ x) = relU n g₀ (V τ σ x) := fun τ σ x => (V τ σ).map_smul _ _
  refine ⟨h1, ?_⟩
  have h2 : (fun τ σ => (relU n g₀).symm.trans ((V τ σ).trans (relU n g₀))) = V := by
    funext τ σ
    refine LinearIsometryEquiv.ext fun x => ?_
    show relU n g₀ (V τ σ ((relU n g₀).symm x)) = V τ σ x
    rw [← h1, LinearIsometryEquiv.apply_symm_apply]
  rw [h2]; exact h

/-- **The uncoupled evolution of the unfolded lattice** at the rate `ρ`: a unitary group with the Hamiltonian `ρ (hamU n 0 − botU n 0)`. -/
structure IsFreeU (n : ℕ) (ρ : ℝ) (S : ℝ → HU n ≃ₗᵢ[ℂ] HU n) : Prop where
  zero : S 0 = 1
  add : ∀ s t, S (s + t) = S s * S t
  continuous : ∀ x, Continuous fun s => S s x
  schrodinger : ∀ (x : HU n) (F : CoreU (n + 1)) (s : ℝ), HasDerivAt (fun t => ⟪stU F, S t x⟫_ℂ)
    (-Complex.I * ((ρ : ℝ) * (⟪hvU 0 F, S s x⟫_ℂ - (botU n 0 : ℝ) * ⟪stU F, S s x⟫_ℂ))) s

/-- **The statement that corresponds to `flow_decouples`** of `Root/LatticeFlow.lean`: from a late time on every evolution of the unfolded lattice with
the couplings of the Gowdy metric is near the uncoupled evolution, for all later times. It is a proposition, not a theorem. -/
def DecouplesU (n : ℕ) (ħ L : ℝ) : Prop :=
  ∀ (V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (S : ℝ → HU n ≃ₗᵢ[ℂ] HU n), IsUnfoldedFlow L (gCl ħ) (cCl ħ) n V →
    IsFreeU n (ħ * ((n : ℝ) + 1) / (2 * L)) S → ∀ (x : HU n) (η : ℝ), 0 < η → ∃ T0 : ℝ, ∀ τ s : ℝ, T0 ≤ τ → 0 ≤ s →
      ‖V (τ + s) τ x - S s x‖ ≤ η

end flow

/-! ## 26. The limit clause -/

/-- **The coupling of a sampled path is small**: for a path in `ℍ` of period `L` with Lipschitz constant `C`, whatever walls it crosses, the coupling of its
values at `n + 1` equally spaced points is at most `(C L)²/(n + 1)`. -/
theorem coupling_path {L : ℝ} (hL : 0 ≤ L) {C : ℝ≥0} {γ : ℝ → ℍ} (hγ : LipschitzWith C γ) (hp : Function.Periodic γ L) (n : ℕ) :
    coupling (fun i : Fin (n + 1) => γ (i * (L / (n + 1)))) ≤ (C * L) ^ 2 / (n + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ∀ i : Fin (n + 1), gap i (fun i : Fin (n + 1) => γ (i * (L / (n + 1)))) ≤ C * (L / (n + 1)) := fun i => by
    have e : γ (((finRotate (n + 1) i : Fin (n + 1)) : ℕ) * (L / (n + 1))) = γ (((i : ℕ) : ℝ) * (L / (n + 1)) + L / (n + 1)) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [finRotate_last, Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_last]
        rw [show (n : ℝ) * (L / (n + 1)) + L / (n + 1) = 0 + L by field_simp; ring, hp]
      · rw [finRotate_apply, Fin.coeSucc_eq_succ, Fin.val_succ, Fin.val_castSucc]
        congr 1; push_cast; ring
    show dist (γ _) (γ _) ≤ _
    rw [e]
    refine (hγ.dist_le_mul _ _).trans (le_of_eq ?_)
    rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  calc coupling _ ≤ ∑ _i : Fin (n + 1), (C * (L / (n + 1)) : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (gap_nonneg _ _) (h1 i) 2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp

section limit

variable {L : ℝ} (n : ℕ)

/-- Multiplication by `e^{i s(z)}` on the states of the unfolded lattice. -/
def phaseU {n : ℕ} (s : C(Fin (n + 1) → ℍ, ℝ)) : HU n →L[ℂ] HU n :=
  mulU ⟨fun z => Complex.exp ((s z : ℂ) * Complex.I), by fun_prop⟩ fun z => (norm_phase _).le

/-- The exponential of a field at the time `τ` in the Heisenberg picture, as `RH.GravityLaw.Root.latField`. The observables are invariant under `W` at each
point, so the smeared field does not see the links. -/
def latFieldU (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (a : Insertion L) (x : HU n) : HU n :=
  V 0 a.1 (phaseU (smear L (A a.1) n a.2.1 a.2.2) (V a.1 0 x))

/-- A product of insertions applied to a reference state `Ω`. The table lattice takes its lowest state; `no_ground_state` is why this one is given a
state. -/
def latStateU (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (Ω : HU n) : List (Insertion L) → HU n
  | [] => Ω
  | a :: w => latFieldU n A V a (latStateU A V Ω w)

/-- **The field is the limit of the unfolded lattices** along `r 0, r 1, …`: as `RH.GravityLaw.Root.GowdyField.IsLimit`. -/
def IsUnfoldedLimit (Q : GowdyField L) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (Ω : ∀ n, HU n) (r : ℕ → ℕ) : Prop :=
  ∀ w w' : List (Insertion L), Tendsto (fun n => ⟪latStateU (r n) A (V (r n)) (Ω (r n)) w, latStateU (r n) A (V (r n)) (Ω (r n)) w'⟫_ℂ) atTop
    (𝓝 ⟪Q.state w, Q.state w'⟫_ℂ)

/-- **The limit clause for the unfolded lattices.** On every circle there are observables that distinguish the points of the table, a renormalisation without
effect in the classical limit, evolutions of the unfolded lattices with the couplings of the Gowdy metric and unit reference states, such that along every
sequence of lattices there is a family of fields `Q ħ`, each a limit of a further subsequence with the products of insertions dense, whose classical limit is every
vacuum Gowdy metric on every region, **walls or not** (`ClassicalLimitWalls`).

It is a proposition about the quantum theory, not a theorem. The reason that `Root/Wave.lean` gives against it for the table lattice does not apply here. There the
coupling of two neighbours is the distance of their representatives in the table, so when a wall lies between them the configuration it compares is the folded one, which
has a kink at the wall. Here it is the distance in `ℍ` of the two points themselves (`coupling_eq_link`): a wall between two neighbours is a link `ℓ ≠ 1`, and the
coupling of a sampled solution is that of the solution in `ℍ`, which has no kink, and is `O(1/n)` whatever walls it crosses (`coupling_path`). The point held in the table meets no
wall either (`no_wall`), and a common relabelling, which is what a relabelling of the torus is, changes nothing (`energy_relabel`, `flow_relabel`). -/
def UnfoldedLimitClause : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (Ω : ℝ → ∀ n, HU n),
    Separating f ∧ Renormalised Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen Z ħ) (cCl ħ) n (V ħ n) ∧ ‖Ω ħ n‖ = 1) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ IsUnfoldedLimit (Q ħ) (fun _ => A ħ) (V ħ) (Ω ħ) (p ∘ q) ∧
          Dense (Submodule.span ℂ (range (Q ħ).state) : Set ((Q ħ).H 0))) ∧
        ClassicalLimitWalls L f Q

/-- What the clause gives: on every circle a family of fields whose classical limit crosses the walls. -/
theorem UnfoldedLimitClause.walls (H : UnfoldedLimitClause) (hL : 0 < L) :
    ∃ (f : ℕ → Obs) (Q : ℝ → GowdyField L), Separating f ∧ ClassicalLimitWalls L f Q := by
  obtain ⟨f, Z, A, V, Ω, h1, -, -, h2⟩ := H L hL
  obtain ⟨Q, -, h3⟩ := h2 id strictMono_id
  exact ⟨f, Q, h1, h3⟩

end limit

end RH.GravityLaw.UnfoldedLattice
