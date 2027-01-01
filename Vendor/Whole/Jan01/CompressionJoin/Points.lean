import Vendor.Whole.Jan01.CompressionJoin.Fold
import Vendor.Whole.Dec24.GravityLaw.UnfoldedLattice

/-!
# What the points of space keep when their labels are forgotten

Tom, 2027-01-01: "the points that compression gravity,, but also information compression".

**In plain words.** A point of the lattice of gravity is a place in the modular table and a label that says which copy of the table it is in. Forget the label at each point by itself, and up to `log` of the number of labels is lost at every
point. Forget only one common label for all of space, and that much is lost once. The difference is carried by the links between neighbours (`RH.GravityLaw.UnfoldedLattice.links`). Forgetting the common label costs nothing that the
neighbours' pull depends on: two configurations with the same folded points and the same links have the same coupling (`coupling_read`). Without the links that fails (`fold_changes_coupling` of the tree).

* **`apart_le`**: `M` points with labels in a finite set `S`: folding each by itself loses at most `M log |S|`. **`together_le`**: keeping the links as well, at most `log |S|`, however many points. **`links_carry`**: what the links add is the
  difference of the two losses.
* **`uniform_labels`**: for a finite group `G` and equally likely places and labels both bounds are attained, and the links carry exactly `n log |G|` for `n + 1` points.
* **`gravity_labels`**: the same with the tree's group `W` of the modular table, which is infinite, and any finite set of its labels: the folded points lose all of `(n + 1) log |S|` and the links give back at least `n log |S|`.
* **`one_gauge_lossless`**: if no two configurations that occur are common relabellings of one another, the folded points with their links lose nothing.

**What it says about gravity.** The labels of a space-time are one for all of space (`RH.LatticeWork.axes_fixed`, `labels_fixed`). So only the common label has no meaning, and the `n` labels relative to a neighbour are facts.
A lattice that puts each point in the table by itself drops them; the unfolded lattice keeps them.

**Triviality check.** `|G|^(n+1)` labels and `|G|` common relabellings, and the chain rule of `Fold.lean`. That the links determine the labels up to a common one is `unfold_unique` for the tree's group; here it is needed for every group
(`link_determines`). In the tree before: `links`, `prod_links`, `coupling_eq_link`, `unfold_unique`, with no count and no entropy.

**What it is not.** It is not the compression of a hole (`Squeeze.lean`). There the entropy is multiplied by `e^{−s}`, a number of the hole; here a fixed amount is subtracted, a number of the labels. The two share the rule that what a map
keeps and what it loses add up, and nothing else is claimed. The laws here are on finitely many configurations, chosen freely: they are not the states of the quantised lattice, and since `W` is infinite there is no largest loss. The links go
round a circle, so their product is `1`: `n` of the `n + 1` are free.

Used by name: `links`, `coupling_eq_link`, `unfold_unique` (`UnfoldedLattice.lean`); `coupling` (`ManyPoints`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CompressionJoin

open Finset RH.ShannonGravity
open scoped Classical

/-! ## Links of labels in any group -/

section group

variable {G : Type*} [Group G] {n : ℕ}

/-- The links `h_i h_{i+1}⁻¹` of labels round a circle, in any group. For the tree's group it is `links` (`link_eq_links`). -/
def link {M : ℕ} (h : Fin M → G) (i : Fin M) : G := h i * (h (finRotate M i))⁻¹

/-- **The links and one label determine all the labels.** -/
theorem link_determines {h k : Fin (n + 1) → G} (hl : link h = link k) (h0 : h 0 = k 0) : h = k := by
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    have e := congrFun hl j.castSucc
    have r : finRotate (n + 1) j.castSucc = j.succ := by rw [finRotate_apply, Fin.coeSucc_eq_succ]
    rw [link, link, r, ih] at e
    exact inv_injective (mul_left_cancel e)

theorem link_common (h : Fin (n + 1) → G) (g : G) : link (fun i => h i * g) = link h := by
  funext i
  simp [link, mul_assoc]

/-- The labels with given links are one common relabelling each: as many as there are labels. -/
theorem card_same_links [Fintype G] (h : Fin (n + 1) → G) : (univ.filter fun k : Fin (n + 1) → G => link k = link h).card = Fintype.card G := by
  rw [← card_univ]
  refine (card_bij (fun g _ i => h i * g) (fun g _ => mem_filter.2 ⟨mem_univ _, link_common h g⟩) (fun g _ g' _ e => mul_left_cancel (congrFun e 0)) fun k hk => ?_).symm
  refine ⟨(h 0)⁻¹ * k 0, mem_univ _, link_determines ?_ (by simp)⟩
  rw [link_common]
  exact (mem_filter.1 hk).2.symm

variable {Ω T : Type*} [Fintype Ω] {p : Ω → ℝ} {M : ℕ}

omit [Group G] in
/-- **Folding each point by itself loses at most `log |S|` a point.** -/
theorem apart_le (hp : Law p) (y : Ω → Fin M → T) (h : Ω → Fin M → G) {S : Finset G} (hS : ∀ ω i, h ω i ∈ S) (hi : ∀ ω ω', y ω = y ω' → h ω = h ω' → ω = ω') :
    lost y p ≤ M * Real.log S.card := by
  have k := lost_le_log y hp h (s := Fintype.piFinset fun _ => S) (fun ω => Fintype.mem_piFinset.2 (hS ω)) hi
  have e : (Fintype.piFinset fun _ : Fin M => S).card = S.card ^ M := by convert Fintype.card_piFinset_const S M
  rwa [e, Nat.cast_pow, Real.log_pow] at k

/-- **Folding with the links kept loses at most `log |S|`, once for all the points.** -/
theorem together_le (hp : Law p) (y : Ω → Fin (n + 1) → T) (h : Ω → Fin (n + 1) → G) {S : Finset G} (hS : ∀ ω, h ω 0 ∈ S) (hi : ∀ ω ω', y ω = y ω' → h ω = h ω' → ω = ω') :
    lost (fun ω => (y ω, link (h ω))) p ≤ Real.log S.card :=
  lost_le_log _ hp (fun ω => h ω 0) hS fun ω ω' e e0 => hi ω ω' (congrArg Prod.fst e) (link_determines (congrArg Prod.snd e) e0)

/-- **What the links add to the folded points is the difference of the two losses.** -/
theorem links_carry (hp : Law p) (y : Ω → Fin M → T) (h : Ω → Fin M → G) :
    kept (fun ω => (y ω, link (h ω))) p - kept y p = lost y p - lost (fun ω => (y ω, link (h ω))) p := by
  have h1 := shannon_eq_kept_add_lost y hp.nonneg
  have h2 := shannon_eq_kept_add_lost (fun ω => (y ω, link (h ω))) hp.nonneg
  linarith

end group

/-- **Equally likely places and labels, `n + 1` points, a finite group `G`**: each point by itself loses `(n + 1) log |G|`, one label for all of space loses `log |G|`, and the links carry the `n log |G|` between them. -/
theorem uniform_labels {G T : Type*} [Group G] [Fintype G] [Fintype T] [Nonempty T] (n : ℕ) :
    lost (fun ω : (Fin (n + 1) → T) × (Fin (n + 1) → G) => ω.1) (unif _) = (n + 1) * Real.log (Fintype.card G) ∧
    lost (fun ω : (Fin (n + 1) → T) × (Fin (n + 1) → G) => (ω.1, link ω.2)) (unif _) = Real.log (Fintype.card G) ∧
    kept (fun ω : (Fin (n + 1) → T) × (Fin (n + 1) → G) => (ω.1, link ω.2)) (unif _) - kept (fun ω : (Fin (n + 1) → T) × (Fin (n + 1) → G) => ω.1) (unif _) = n * Real.log (Fintype.card G) := by
  have h1 : lost (fun ω : (Fin (n + 1) → T) × (Fin (n + 1) → G) => ω.1) (unif _) = (n + 1) * Real.log (Fintype.card G) := by
    rw [lost_unif _ (c := Fintype.card G ^ (n + 1)) fun ω => ?_, Nat.cast_pow, Real.log_pow]
    · push_cast; ring
    · have e : (univ.filter fun k : (Fin (n + 1) → T) × (Fin (n + 1) → G) => k.1 = ω.1) = {ω.1} ×ˢ univ := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
      rw [e, card_product, card_singleton, one_mul, card_univ]; simp
  have h2 : lost (fun ω : (Fin (n + 1) → T) × (Fin (n + 1) → G) => (ω.1, link ω.2)) (unif _) = Real.log (Fintype.card G) := by
    refine lost_unif _ fun ω => ?_
    have e : (univ.filter fun k : (Fin (n + 1) → T) × (Fin (n + 1) → G) => (k.1, link k.2) = (ω.1, link ω.2)) = {ω.1} ×ˢ (univ.filter fun k => link k = link ω.2) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, Prod.mk.injEq]
    rw [e, card_product, card_singleton, one_mul, card_same_links]
  exact ⟨h1, h2, by rw [links_carry law_unif (fun ω : (Fin (n + 1) → T) × (Fin (n + 1) → G) => ω.1) fun ω => ω.2, h1, h2]; ring⟩

/-! ## The lattice of gravity -/

open UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice

theorem link_eq_links {M : ℕ} (h : Fin M → W) : link h = links h := rfl

/-- **The folded points and the links give the coupling**: whatever the folding forgets besides, the neighbours' pull does not depend on it. -/
theorem coupling_read {M : ℕ} {h h' : Fin M → W} {z z' : Fin M → ℍ} (hy : (fun i => h i • z i) = fun i => h' i • z' i) (hl : links h = links h') : coupling z = coupling z' := by
  rw [← coupling_eq_link h z, ← coupling_eq_link h' z', hy, hl]

/-- **With one representative of each space nothing is lost**: if no two configurations that occur are common relabellings of one another, the folded points with their links tell the configuration. -/
theorem one_gauge_lossless {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : Law p) {n : ℕ} (z : Ω → Fin (n + 1) → ℍ) (h : Ω → Fin (n + 1) → W)
    (hz : ∀ ω ω', 0 < p ω → 0 < p ω' → (∃ g : W, ∀ i, z ω' i = g • z ω i) → ω = ω') : lost (fun ω => ((fun i => h ω i • z ω i), links (h ω))) p = 0 := by
  rw [lost_eq_zero_iff _ hp.nonneg]
  intro ω hω ω' hω' e
  obtain ⟨g, hg⟩ := unfold_unique (congrArg Prod.snd e) (congrArg Prod.fst e)
  exact hz ω ω' hω hω' ⟨g, fun i => (hg i).2⟩

/-- **The labels of the modular table.** Take any finite set `S` of them, `n + 1` points that all lie over one place of the table, and every choice of labels in `S` equally likely. The folded points lose everything, `(n + 1) log |S|`; with the
links at most `log |S|` is lost; so the links hold at least `n log |S|`. -/
theorem gravity_labels {S : Finset W} (hS : S.Nonempty) (n : ℕ) (y : ℍ) :
    let z : (Fin (n + 1) → S) → Fin (n + 1) → ℍ := fun ω i => (ω i : W)⁻¹ • y
    let h : (Fin (n + 1) → S) → Fin (n + 1) → W := fun ω i => ω i
    lost (fun ω i => h ω i • z ω i) (unif _) = (n + 1) * Real.log S.card ∧ lost (fun ω => ((fun i => h ω i • z ω i), links (h ω))) (unif _) ≤ Real.log S.card ∧
      n * Real.log S.card ≤ kept (fun ω => ((fun i => h ω i • z ω i), links (h ω))) (unif _) := by
  intro z h
  have : Nonempty S := hS.to_subtype
  have hc : (Fintype.card (Fin (n + 1) → S) : ℝ) = (S.card : ℝ) ^ (n + 1) := by simp
  have e : (fun (ω : Fin (n + 1) → S) i => h ω i • z ω i) = fun _ _ => y := by funext ω i; exact smul_inv_smul _ _
  have h1 : lost (fun ω i => h ω i • z ω i) (unif _) = (n + 1) * Real.log S.card := by
    rw [lost_unif _ (c := Fintype.card (Fin (n + 1) → S)) fun ω => ?_, hc, Real.log_pow]
    · push_cast; ring
    · rw [filter_true_of_mem fun k _ => (congrFun e k).trans (congrFun e ω).symm, card_univ]
  have h2 : lost (fun ω => ((fun i => h ω i • z ω i), links (h ω))) (unif _) ≤ Real.log S.card :=
    together_le law_unif (fun ω i => h ω i • z ω i) h (fun ω => (ω 0).2) fun ω ω' _ e' => funext fun i => Subtype.ext (congrFun e' i)
  refine ⟨h1, h2, ?_⟩
  have h3 := shannon_eq_kept_add_lost (fun ω => ((fun i => h ω i • z ω i), links (h ω))) (law_unif (ι := Fin (n + 1) → S)).nonneg
  rw [shannon_unif, hc, Real.log_pow] at h3
  push_cast at h3
  linarith

end RH.CompressionJoin
