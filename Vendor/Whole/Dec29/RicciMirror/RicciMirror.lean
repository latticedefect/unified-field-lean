import Vendor.Whole.Dec23.ChemicalPotential.RicciStep
import Vendor.Whole.Dec27.PastExtremal.EntryMult
import Vendor.Whole.Dec18.TurokCmHartnollMp.SheetSwap
import Vendor.FLT.Theorems.Thm_ModularCurve_pow_mem_ssJSet_iff
import Vendor.FLT.Theorems.Thm_ModularCurve_pow_q_sq_eq_self_of_mem_ssJSet

/-!
# The Ricci flow keeps the mirror, at every prime level

Tom, 2026-12-29, on `thesis_final` chapter 12 (§12.5.1, and the audit of 2026-10-02 beside it): "Bounce and Ricci. Add those two as modules".

The chapter's Ricci flow on the supersingular isogeny graph sheds, "on all 76 prime levels below 400", only sets of cells that the Atkin–Lehner
mirror keeps: a computation on the sets of receipt 94, which the thesis left provisional at the 16 primes where the exact surgery of receipt 123 changed them.
Here it is a theorem at every prime level `p ≥ 5` and every step prime `ℓ ≠ p`, whenever one piece of what is left is larger than every other (in receipt 123 it
holds more than half of the cells at all 76 levels), for the tree's own flow (`RH.ChemicalPotential.ricciFlow`, Ollivier's curvature recomputed at each step, the
distances those of the starting graph, as in receipt 123) and the tree's own graph (`RH.FltInputs.ramanujan_every_level`).

**Any walk.**
* `W1_perm`, **`ollivier_perm`**: a permutation that keeps the distance and the walk keeps the transport distance and the curvature.
* `ricciWalk_perm`, **`ricciFlow_perm`**: it is then a symmetry of every step of the flow.
* **`cut_perm`**: at every step, an edge has curvature below a threshold exactly when its image has.
* `hop`, `hop_perm`: the number of steps between two places, the distance the thesis uses, is kept by every symmetry of the walk.

**What is shed.**
* `weight`: the edge weights of the thesis's surgery, multiplied at each step by `1 − hκ`. **`flow_eq_weight`**: the flow of the walk is the flow of these
  weights, each row divided by its sum.
* `live`: the edges whose weight is above a threshold. `largest_perm`: a piece of a graph larger than every other is kept by every symmetry.
* **`shed_perm`**: so at every step and for every threshold a symmetry of the counts keeps the largest piece of what is left, and the set that is shed.

**The mirror.**
* `mirror`: on the supersingular places at level `p`, `j ↦ j^p`. **`mirror_mirror`**: it is an involution (`j^{p²} = j`).
* **`entry_mirror`**: the Hecke matrix of every `ℓ ≠ p` is unchanged by it. The entry is the multiplicity of `j(y)` as a root of `Φ_ℓ(j(x), Y)`
  (`RH.PastExtremal.EntryMult.entry_eq_rootMult`), and `Φ_ℓ` has integer coefficients, so Frobenius carries the root to the root.
* **`ricci_mirror_every_level`**: the flow of the level's network has the mirror as a symmetry at every step, and so has every cut.
  **`ricci_mirror_supplied`**: with the two integrality hypotheses supplied, and with the set that is shed.
* `ricci_mirror_167`, `shed_mirror_167`: the same for the tree's `brandt167` and its explicit swap `(4 6)(7 8)`. `moved_167`: it moves those four cells only.

**Where it was.** At 167 the matrix's own mirror is `RH.CMCorners.mirror` (14 December: `W² = 1`, `W B₂ = B₂ W`, `W B₃ = B₃ W`) and `RH.SheetSwap.frob_commutes`,
with `RH.SupersingularJ.frob_pow` and `brandt_eq_T2`, which say that the swap is `j ↦ j^167` and the table `T₂`. That the flow then keeps it is in prose in
`intake/raw/thesis_other/CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP_2026-09-06.md`. New here: that argument in Lean, what is shed, and every prime level.

**What it teaches.** The flow cannot break the symmetry between the two sheets; it can only be handed one that is already broken. What the surgery sheds is
symmetric because the equation is, not because of anything at level 167. There the seam `(7, 8)` is the edge the mirror turns end for end. At a prime where
every supersingular `j` lies in `𝔽_p` (Ogg's, the Monster's) the mirror is the identity and nothing is said.

**Not here.** Which cells are shed: that they are cells of complex multiplication is the thesis's computation. The case of two largest pieces of one size,
where the mirror may exchange them. That the flow converges: the statement is for every step. The receipts read each edge in one direction and rescale all
the weights at each step; `live` reads both directions, and the scale is in the threshold. The golden eigenvalue: the symmetry splits the odd part off at
every step, but the odd block's own numbers move.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.RicciMirror

open Finset YangMills RH.ChemicalPotential

/-! ## 1. Any walk with a symmetry -/

section Walk

variable {ι : Type*} [Fintype ι] {d P : ι → ι → ℝ} (σ : Equiv.Perm ι)

theorem W1_perm (hd : ∀ i j, d (σ i) (σ j) = d i j) (m n : ι → ℝ) :
    RH.ChemicalPotential.W1 d (m ∘ σ) (n ∘ σ) = RH.ChemicalPotential.W1 d m n := by
  have key : ∀ (τ : Equiv.Perm ι), (∀ i j, d (τ i) (τ j) = d i j) → ∀ m n : ι → ℝ,
      {c | ∃ T, IsPlan T m n ∧ ∑ i, ∑ j, T i j * d i j = c} ⊆
        {c | ∃ T, IsPlan T (m ∘ τ) (n ∘ τ) ∧ ∑ i, ∑ j, T i j * d i j = c} := by
    rintro τ ht m n c ⟨T, hT, rfl⟩
    refine ⟨fun i j => T (τ i) (τ j), ⟨fun i j => hT.nonneg _ _, fun i => ?_, fun j => ?_⟩, ?_⟩
    · rw [Equiv.sum_comp τ (fun j => T (τ i) j)]; exact hT.fst _
    · rw [Equiv.sum_comp τ (fun i => T i (τ j))]; exact hT.snd _
    · rw [← Equiv.sum_comp τ (fun i => ∑ j, T i j * d i j)]
      refine sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp τ (fun j => T (τ i) j * d (τ i) j)]
      exact sum_congr rfl fun j _ => by rw [ht]
  unfold RH.ChemicalPotential.W1
  refine congrArg _ (Set.Subset.antisymm ?_ (key σ hd m n))
  have h := key σ.symm (fun i j => by simpa using (hd (σ.symm i) (σ.symm j)).symm) (m ∘ σ) (n ∘ σ)
  simpa [Function.comp_def] using h

variable [DecidableEq ι]

/-- **Ollivier's curvature is kept by every symmetry of the walk and its distance.** -/
theorem ollivier_perm (hd : ∀ i j, d (σ i) (σ j) = d i j) (hP : ∀ i j, P (σ i) (σ j) = P i j) (i j : ι) :
    ollivier d P (σ i) (σ j) = ollivier d P i j := by
  unfold ollivier
  have e : ∀ i, P (σ i) ∘ σ = P i := fun i => funext fun j => hP i j
  rw [← W1_perm σ hd (P (σ i)) (P (σ j)), e, e, hd]
  simp [σ.injective.eq_iff]

variable (hd0 : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (w : Walk ι)

theorem ricciWalk_perm (hd : ∀ i j, d (σ i) (σ j) = d i j) (hP : ∀ i j, w.P (σ i) (σ j) = w.P i j) (i j : ι) :
    (ricciWalk d hd0 hs h h0 h1 w).P (σ i) (σ j) = (ricciWalk d hd0 hs h h0 h1 w).P i j := by
  show lawStep h (ollivier d w.P (σ i)) (w.P (σ i)) (σ j) = lawStep h (ollivier d w.P i) (w.P i) j
  unfold lawStep
  rw [← Equiv.sum_comp σ]
  simp only [ollivier_perm σ hd hP, hP]

/-- **Every step of the Ricci flow keeps every symmetry of the walk it starts from.** -/
theorem ricciFlow_perm (hd : ∀ i j, d (σ i) (σ j) = d i j) (hP : ∀ i j, w.P (σ i) (σ j) = w.P i j) (n : ℕ) :
    ∀ i j, (ricciFlow d hd0 hs h h0 h1 n w).P (σ i) (σ j) = (ricciFlow d hd0 hs h h0 h1 n w).P i j := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    have e : ricciFlow d hd0 hs h h0 h1 (n + 1) w = ricciWalk d hd0 hs h h0 h1 (ricciFlow d hd0 hs h h0 h1 n w) := by
      unfold ricciFlow; rw [Function.iterate_succ_apply']
    rw [e]; exact ricciWalk_perm σ hd0 hs h0 h1 _ hd ih

/-- **Whatever a curvature threshold cuts, it cuts with its image**, at every step. -/
theorem cut_perm (hd : ∀ i j, d (σ i) (σ j) = d i j) (hP : ∀ i j, w.P (σ i) (σ j) = w.P i j) (n : ℕ) (c : ℝ) (i j : ι) :
    ollivier d (ricciFlow d hd0 hs h h0 h1 n w).P (σ i) (σ j) < c ↔ ollivier d (ricciFlow d hd0 hs h h0 h1 n w).P i j < c := by
  rw [ollivier_perm σ hd (ricciFlow_perm σ hd0 hs h0 h1 w hd hP n)]

end Walk

/-! ## 2. The number of steps between two places -/

section Hop

variable {ι : Type*}

/-- The graph of a walk: two places are joined when a step leads from one to the other. -/
def graph (P : ι → ι → ℝ) : SimpleGraph ι := SimpleGraph.fromRel fun i j => 0 < P i j

/-- The number of steps between two places. -/
def hop (P : ι → ι → ℝ) (i j : ι) : ℝ := ((graph P).dist i j : ℝ)

theorem hop_nonneg (P : ι → ι → ℝ) (i j : ι) : 0 ≤ hop P i j := Nat.cast_nonneg _

theorem hop_symm (P : ι → ι → ℝ) (i j : ι) : hop P i j = hop P j i := by unfold hop; rw [SimpleGraph.dist_comm]

theorem dist_iso_le {G : SimpleGraph ι} (f : G ≃g G) (i j : ι) : G.dist (f i) (f j) ≤ G.dist i j := by
  by_cases hr : G.Reachable i j
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hp, ← SimpleGraph.Walk.length_map f.toHom p]
    exact SimpleGraph.dist_le _
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable (fun h => hr (f.reachable_iff.1 h))]
    exact Nat.zero_le _

/-- **A symmetry of the walk keeps the number of steps.** -/
theorem hop_perm {P : ι → ι → ℝ} (σ : Equiv.Perm ι) (hP : ∀ i j, P (σ i) (σ j) = P i j) (i j : ι) : hop P (σ i) (σ j) = hop P i j := by
  let f : graph P ≃g graph P := ⟨σ, by intro a b; simp [graph, SimpleGraph.fromRel_adj, hP]⟩
  have h1 := dist_iso_le f i j
  have h2 := dist_iso_le f.symm (f i) (f j)
  rw [f.symm_apply_apply, f.symm_apply_apply] at h2
  unfold hop
  exact_mod_cast le_antisymm h1 h2

end Hop

/-! ## 3. A half-step family with a symmetry -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι) (σ : Equiv.Perm ι)

theorem walk_perm (hF : ∀ i j, F.count (σ i) (σ j) = F.count i j) (i j : ι) : F.walk.P (σ i) (σ j) = F.walk.P i j := by
  show (F.count (σ i) (σ j) : ℝ) / _ = (F.count i j : ℝ) / _
  rw [hF]

/-- The Ricci flow of a family, for the number of steps on its own graph. -/
def flow (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (n : ℕ) : Walk ι :=
  ricciFlow (hop F.walk.P) (hop_nonneg _) (hop_symm _) h h0 h1 n F.walk

/-- **A symmetry of the counts is a symmetry of the flow and of its cuts.** -/
theorem family_perm (hF : ∀ i j, F.count (σ i) (σ j) = F.count i j) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (i j : ι) :
    (flow F h h0 h1 n).P (σ i) (σ j) = (flow F h h0 h1 n).P i j ∧
      ∀ c, ollivier (hop F.walk.P) (flow F h h0 h1 n).P (σ i) (σ j) < c ↔ ollivier (hop F.walk.P) (flow F h h0 h1 n).P i j < c :=
  ⟨ricciFlow_perm σ _ _ h0 h1 _ (hop_perm σ (walk_perm F σ hF)) (walk_perm F σ hF) n i j,
    fun c => cut_perm σ _ _ h0 h1 _ (hop_perm σ (walk_perm F σ hF)) (walk_perm F σ hF) n c i j⟩

end Family

/-! ## 3b. What is shed

The thesis's surgery (`123_exact_surgery_all_primes.sage`): every edge weight is multiplied by `1 − hκ`, `κ` Ollivier's curvature of the row-normalised
weights for the steps on the starting graph; the edges of weight above a threshold stay; the cells outside the largest connected piece are shed. -/

section Shed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι) (σ : Equiv.Perm ι)

/-- The weights of the flow: the counts, multiplied at each step by `1 − hκ`. -/
def weight (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (i j : ι) : ℝ :=
  F.count i j * ∏ m ∈ range n, (1 - h * ollivier (hop F.walk.P) (flow F h h0 h1 m).P i j)

theorem flow_succ {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (n : ℕ) :
    flow F h h0 h1 (n + 1) = ricciWalk (hop F.walk.P) (hop_nonneg _) (hop_symm _) h h0 h1 (flow F h h0 h1 n) := by
  unfold flow ricciFlow; rw [Function.iterate_succ_apply']

theorem weight_succ {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (i j : ι) :
    weight F h h0 h1 (n + 1) i j = (1 - h * ollivier (hop F.walk.P) (flow F h h0 h1 n).P i j) * weight F h h0 h1 n i j := by
  unfold weight; rw [prod_range_succ]; ring

/-- **The flow of the walk is the flow of the weights**, each row divided by its sum. -/
theorem flow_eq_weight {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (n : ℕ) : ∀ i, 0 < ∑ k, weight F h h0 h1 n i k ∧
    ∀ j, (flow F h h0 h1 n).P i j = weight F h h0 h1 n i j / ∑ k, weight F h h0 h1 n i k := by
  induction n with
  | zero =>
    intro i
    have e : ∀ j, weight F h h0 h1 0 i j = F.count i j := fun j => by simp [weight]
    have hs : ∑ k, (F.count i k : ℝ) = F.q + 1 := by exact_mod_cast F.ward i
    simp only [e, hs]
    exact ⟨by positivity, fun j => rfl⟩
  | succ n ih =>
    intro i
    obtain ⟨hs, hP⟩ := ih i
    have hw : ∀ j, (1 - h * ollivier (hop F.walk.P) (flow F h h0 h1 n).P i j) * (flow F h h0 h1 n).P i j =
        weight F h h0 h1 (n + 1) i j / ∑ k, weight F h h0 h1 n i k := fun j => by rw [weight_succ, hP, mul_div_assoc]
    have hpos := step_mass_pos (one_sub_pos (hop_nonneg F.walk.P) (flow F h h0 h1 n).P h0 h1 i) ((flow F h h0 h1 n).P_nonneg i) ((flow F h h0 h1 n).ward i)
    have e1 : ∑ j, RH.Thesis.RicciFlow.flowStep h (ollivier (hop F.walk.P) (flow F h h0 h1 n).P i j) ((flow F h h0 h1 n).P i j) =
        (∑ j, weight F h h0 h1 (n + 1) i j) / ∑ k, weight F h h0 h1 n i k := by
      rw [sum_div]; exact sum_congr rfl fun j _ => hw j
    have h3 : 0 < ∑ j, weight F h h0 h1 (n + 1) i j := by
      have h4 : 0 < (∑ j, weight F h h0 h1 (n + 1) i j) / ∑ k, weight F h h0 h1 n i k := e1 ▸ hpos
      exact (div_pos_iff_of_pos_right hs).1 h4
    refine ⟨h3, fun j => ?_⟩
    rw [flow_succ]
    show RH.Thesis.RicciFlow.flowStep h _ _ / ∑ f, RH.Thesis.RicciFlow.flowStep h _ _ = _
    rw [e1]
    refine (congrArg (· / _) (hw j)).trans ?_
    exact div_div_div_cancel_right₀ hs.ne' _ _

theorem weight_perm (hF : ∀ i j, F.count (σ i) (σ j) = F.count i j) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (i j : ι) :
    weight F h h0 h1 n (σ i) (σ j) = weight F h h0 h1 n i j := by
  unfold weight
  rw [hF]
  congr 1
  exact prod_congr rfl fun m _ => by
    rw [ollivier_perm σ (hop_perm σ (walk_perm F σ hF)) fun i j => (family_perm F σ hF h0 h1 m i j).1]

/-- The edges that are left: those whose weight, one way or the other, is above the threshold `t`. -/
def live (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (t : ℝ) : SimpleGraph ι := SimpleGraph.fromRel fun i j => t < weight F h h0 h1 n i j

omit [Fintype ι] [DecidableEq ι] in
/-- **The largest piece of a graph is kept by every symmetry of the graph**, when it is larger than every other. -/
theorem largest_perm [Finite ι] {G : SimpleGraph ι} (f : G ≃g G) (C : G.ConnectedComponent)
    (hC : ∀ D : G.ConnectedComponent, D ≠ C → D.supp.ncard < C.supp.ncard) (i : ι) : f i ∈ C.supp ↔ i ∈ C.supp := by
  have himg : (C.map f.toHom).supp = f '' C.supp := by
    ext x
    constructor
    · intro hx
      refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
      have h1 := congrArg (SimpleGraph.ConnectedComponent.map f.symm.toHom) hx
      rw [SimpleGraph.ConnectedComponent.map_comp] at h1
      have e : f.symm.toHom.comp f.toHom = SimpleGraph.Hom.id := by ext y; exact f.symm_apply_apply y
      rw [e, SimpleGraph.ConnectedComponent.map_id] at h1
      exact h1
    · rintro ⟨y, hy, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
      rw [← hy]; rfl
  have hcard : (C.map f.toHom).supp.ncard = C.supp.ncard := by rw [himg]; exact Set.ncard_image_of_injective _ f.injective
  have hmap : C.map f.toHom = C := by
    by_contra hne
    exact absurd (hC _ hne) (by rw [hcard]; exact lt_irrefl _)
  rw [hmap] at himg
  constructor
  · intro h
    rw [himg] at h
    obtain ⟨y, hy, e⟩ := h
    rwa [← f.injective e]
  · intro h
    rw [himg]; exact ⟨i, h, rfl⟩

/-- **What the surgery sheds is symmetric.** At every step of the flow and for every threshold, if one piece of what is left is larger than every other, a
symmetry of the counts keeps it, and so it keeps the set of the cells that are shed. -/
theorem shed_perm (hF : ∀ i j, F.count (σ i) (σ j) = F.count i j) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (t : ℝ)
    (C : (live F h h0 h1 n t).ConnectedComponent) (hC : ∀ D : (live F h h0 h1 n t).ConnectedComponent, D ≠ C → D.supp.ncard < C.supp.ncard) (i : ι) :
    σ i ∈ C.supp ↔ i ∈ C.supp :=
  largest_perm (⟨σ, by intro a b; simp [live, SimpleGraph.fromRel_adj, weight_perm F σ hF]⟩ : live F h h0 h1 n t ≃g live F h h0 h1 n t) C hC i

end Shed

/-- **Level 167**: the tree's Brandt matrix and its swap `(4 6)(7 8)`. -/
theorem ricci_mirror_167 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (i j : Fin 15) :
    (flow level167_two h h0 h1 n).P (RH.Connect.BrandtGolden.frob167 i) (RH.Connect.BrandtGolden.frob167 j) = (flow level167_two h h0 h1 n).P i j ∧
      ∀ c, ollivier (hop level167_two.walk.P) (flow level167_two h h0 h1 n).P (RH.Connect.BrandtGolden.frob167 i) (RH.Connect.BrandtGolden.frob167 j) < c ↔
        ollivier (hop level167_two.walk.P) (flow level167_two h h0 h1 n).P i j < c :=
  family_perm level167_two _ (by decide +kernel) h0 h1 n i j

attribute [-instance] Classical.decEq Classical.propDecidable in
/-- At level 167 the mirror moves four cells, `4 ↔ 6` and `7 ↔ 8`. -/
theorem moved_167 : ∀ i, RH.Connect.BrandtGolden.frob167 i ≠ i ↔ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide

/-- **What is shed at level 167 is symmetric**, at every step and for every threshold. -/
theorem shed_mirror_167 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (t : ℝ) (C : (live level167_two h h0 h1 n t).ConnectedComponent)
    (hC : ∀ D : (live level167_two h h0 h1 n t).ConnectedComponent, D ≠ C → D.supp.ncard < C.supp.ncard) (i : Fin 15) :
    RH.Connect.BrandtGolden.frob167 i ∈ C.supp ↔ i ∈ C.supp := shed_perm level167_two _ (by decide +kernel) h0 h1 n t C hC i

/-! ## 4. The mirror at a prime level -/

section Mirror

open ModularCurve AlgebraicCurve Polynomial RH.PastExtremal RH.PastExtremal.HeckeMatrix

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p]

theorem jv_injective (hp5 : 5 ≤ p) : Function.Injective (jv : ↥(ssPlaces p 1 K) → K) := fun x y h =>
  Subtype.ext (TraceBound.ss_evalAt_injOn hp5 x.2 y.2 h)

theorem exists_mirror (hp5 : 5 ≤ p) (x : ↥(ssPlaces p 1 K)) : ∃ y : ↥(ssPlaces p 1 K), jv y = jv x ^ p :=
  exists_ssPlace hp5 ((ModularCurve.pow_mem_ssJSet_iff p (jv x)).2 (jv_mem x))

/-- The mirror as a map: the place whose `j` is `j(x)^p`. -/
def mirrorMap (hp5 : 5 ≤ p) (x : ↥(ssPlaces p 1 K)) : ↥(ssPlaces p 1 K) := Classical.choose (exists_mirror hp5 x)

theorem jv_mirrorMap (hp5 : 5 ≤ p) (x : ↥(ssPlaces p 1 K)) : jv (mirrorMap hp5 x) = jv x ^ p := Classical.choose_spec (exists_mirror hp5 x)

theorem mirrorMap_mirrorMap (hp5 : 5 ≤ p) (x : ↥(ssPlaces p 1 K)) : mirrorMap hp5 (mirrorMap hp5 x) = x := by
  apply jv_injective hp5
  rw [jv_mirrorMap, jv_mirrorMap, ← pow_mul, ← sq]
  exact ModularCurve.pow_q_sq_eq_self_of_mem_ssJSet p (jv_mem x)

/-- **The mirror**, `j ↦ j^p` on the supersingular places. -/
def mirror (hp5 : 5 ≤ p) : Equiv.Perm ↥(ssPlaces p 1 K) := ⟨mirrorMap hp5, mirrorMap hp5, mirrorMap_mirrorMap hp5, mirrorMap_mirrorMap hp5⟩

theorem jv_mirror (hp5 : 5 ≤ p) (x : ↥(ssPlaces p 1 K)) : jv (mirror hp5 x) = jv x ^ p := jv_mirrorMap hp5 x

/-- **It is an involution.** -/
theorem mirror_mirror (hp5 : 5 ≤ p) (x : ↥(ssPlaces p 1 K)) : mirror hp5 (mirror hp5 x) = x := mirrorMap_mirrorMap hp5 x

/-- Frobenius carries the roots of `Φ(a, Y)` to those of `Φ(a^p, Y)`, multiplicities included. -/
theorem rootMult_frobenius (Φ : ℤ[X][X]) (a b : K) :
    (fibrePoly Φ (a ^ p)).rootMultiplicity (b ^ p) = (fibrePoly Φ a).rootMultiplicity b := by
  have e : fibrePoly Φ (a ^ p) = (fibrePoly Φ a).map (frobenius K p) := by
    unfold fibrePoly
    rw [Polynomial.map_map]
    congr 1
    refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
    simp [frobenius_def]
  rw [e, ← frobenius_def, ← Polynomial.eq_rootMultiplicity_map (frobenius_inj K p)]

end Mirror

/-! ## 5. Every prime level -/

section Level

open ModularCurve AlgebraicCurve RH.PastExtremal RH.PastExtremal.HeckeMatrix

variable {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
  [DecidableEq (IsLocalRing.ResidueField A)]

include hp hp5 hA

/-- **The mirror keeps every Hecke matrix**: at a level `p ≥ 5` over a valuation ring of `ℚ̄`, for every prime `ℓ ≠ p`. -/
theorem entry_mirror [Fact p.Prime] [IsAlgClosed (IsLocalRing.ResidueField A)] [CharP (IsLocalRing.ResidueField A) p]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓp : ℓ ≠ p)
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) (x y : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) :
    ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ (mirror hp5 y) (mirror hp5 x) =
      ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ y x := by
  obtain ⟨d⟩ := nonempty_modularPolynomialData ℓ
  rw [EntryMult.entry_eq_rootMult hp A hA hℓp hα hβ d, EntryMult.entry_eq_rootMult hp A hA hℓp hα hβ d]
  have h1 := jv_mirror hp5 x
  have h2 := jv_mirror hp5 y
  unfold jv at h1 h2
  rw [h1, h2, rootMult_frobenius]

/-- **The Ricci flow keeps the mirror at every prime level.** At every prime `p ≥ 5` and every prime `ℓ ≠ p`, the level's Ramanujan network `F`
(its counts the FLT body's Hecke matrix) has an involution `σ` of its places, `j(σ x) = j(x)^p`, and at every step `n` of the flow, for the number of
steps on the network as distance, the transition law and every curvature cut are the same at `(σ x, σ y)` as at `(x, y)`. -/
theorem ricci_mirror_every_level [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ (F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) (σ : Equiv.Perm ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))),
      F.q = ℓ ∧ (∀ x y, (F.count x y : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ y x) ∧ F.Ramanujan ∧
      (∀ x, (σ x).1.evalAt (jGeomGen _ 1) = x.1.evalAt (jGeomGen _ 1) ^ p) ∧ (∀ x, σ (σ x) = x) ∧
      ∀ (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (n : ℕ) (x y : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))),
        (flow F h h0 h1 n).P (σ x) (σ y) = (flow F h h0 h1 n).P x y ∧
          ∀ c, ollivier (hop F.walk.P) (flow F h h0 h1 n).P (σ x) (σ y) < c ↔ ollivier (hop F.walk.P) (flow F h h0 h1 n).P x y < c := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have : IsAlgClosed (IsLocalRing.ResidueField A) := RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hα hβ
  have hF : ∀ x y, F.count (mirror hp5 x) (mirror hp5 y) = F.count x y := fun x y => by
    have := entry_mirror hp hp5 A hA hℓp hα hβ x y
    rw [← hc, ← hc] at this
    exact_mod_cast this
  exact ⟨F, mirror hp5, hq, hc, hR, jv_mirror hp5, mirror_mirror hp5, fun h h0 h1 n x y => family_perm F _ hF h0 h1 n x y⟩

/-- **What is shed is symmetric at every prime level, with nothing left to supply.** At every prime `p ≥ 5` and every prime `ℓ ≠ p` there is a network `F` on the
supersingular places whose counts are the Hecke matrix of `ℓ` (`heckeAlphaC` and `heckeBetaC` are integral over every residue field,
`RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional`, `…BetaC…`) and whose involution `σ`, `j(σ x) = j(x)^p`, keeps at every step of the flow the
transition law, every curvature cut, and, for every threshold, the largest piece of what is left: so the set of the cells that are shed. -/
theorem ricci_mirror_supplied [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ (F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) (σ : Equiv.Perm ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))),
      F.q = ℓ ∧ (∀ x y, (F.count x y : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ) (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) y x) ∧
      F.Ramanujan ∧ (∀ x, (σ x).1.evalAt (jGeomGen _ 1) = x.1.evalAt (jGeomGen _ 1) ^ p) ∧ (∀ x, σ (σ x) = x) ∧
      ∀ (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (n : ℕ),
        (∀ x y, (flow F h h0 h1 n).P (σ x) (σ y) = (flow F h h0 h1 n).P x y ∧
          ∀ c, ollivier (hop F.walk.P) (flow F h h0 h1 n).P (σ x) (σ y) < c ↔ ollivier (hop F.walk.P) (flow F h h0 h1 n).P x y < c) ∧
        ∀ (t : ℝ) (C : (live F h h0 h1 n t).ConnectedComponent),
          (∀ D : (live F h h0 h1 n t).ConnectedComponent, D ≠ C → D.supp.ncard < C.supp.ncard) → ∀ x, σ x ∈ C.supp ↔ x ∈ C.supp := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have : IsAlgClosed (IsLocalRing.ResidueField A) := RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ) (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  have hF : ∀ x y, F.count (mirror hp5 x) (mirror hp5 y) = F.count x y := fun x y => by
    have := entry_mirror hp hp5 A hA hℓp (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
      (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) x y
    rw [← hc, ← hc] at this
    exact_mod_cast this
  exact ⟨F, mirror hp5, hq, hc, hR, jv_mirror hp5, mirror_mirror hp5, fun h h0 h1 n =>
    ⟨fun x y => family_perm F _ hF h0 h1 n x y, fun t C hC x => shed_perm F _ hF h0 h1 n t C hC x⟩⟩

end Level

end RH.RicciMirror

#print axioms RH.RicciMirror.ollivier_perm
#print axioms RH.RicciMirror.ricciFlow_perm
#print axioms RH.RicciMirror.cut_perm
#print axioms RH.RicciMirror.hop_perm
#print axioms RH.RicciMirror.ricci_mirror_167
#print axioms RH.RicciMirror.mirror_mirror
#print axioms RH.RicciMirror.entry_mirror
#print axioms RH.RicciMirror.ricci_mirror_every_level
#print axioms RH.RicciMirror.ricci_mirror_supplied
#print axioms RH.RicciMirror.shed_perm
#print axioms RH.RicciMirror.flow_eq_weight
#print axioms RH.RicciMirror.shed_mirror_167
