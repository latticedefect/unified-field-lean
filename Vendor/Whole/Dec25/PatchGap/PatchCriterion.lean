import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCEnergy

/-!
# A gap from patches charged as units, and the contraction of one sweep

`lossMap K i` is the projection `D_i` off the closed subspace `K i` (Seth Schultz's `BCEnergy.lean`), `generator K = ∑ D_i`.

* **`signedBound_of_patches`**: let patches `S p` cover each interacting pair of indices once, and let the pairs that share no patch
  have `⟪D_i x, D_j x⟫ ≥ 0`. If on each patch `‖∑_{i ∈ p} D_i x‖² ≥ (1 - δ p) ∑_{i ∈ p} ‖D_i x‖²`, then
  `∑_{i j} ⟪D_i x, D_j x⟫ ≥ (1 - s) ∑ ‖D_i x‖²`, `s` the largest sum of the losses `δ p` of the patches through one index.
  A patch is charged once, for all its pairs together, and not pair by pair at the worst case of each.
* **`patch_energy`**: so `(1 - s) ‖x‖² ≤ ∑ ‖D_i x‖²` off the common kernel (`energy_floor`).
* **`sweep_le`**, **`sweep_contract`**: one ordered sweep `x ↦ E_{i₁} ⋯ E_{i_M} x`, `E_i = 1 - D_i`, over a list with every index
  multiplies the square of the norm by at most `1/(1 + γ/g²)`, where `γ` is the constant of `patch_energy` and every index fails to commute
  with at most `g` indices. The number of indices does not enter.

Where the idea is from: in the Navier–Stokes blow-up paper of Alpöge and Buckmaster (Appendix B.2, `stretch_mean_bound` in their Lean) the
stretching term has no sign at a point; it is averaged first and then absorbed by the diffusion. Here the pairs of a patch are the stretching
term, and the patch inequality is where the average over the other links of the patch is taken. No code of theirs is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open Finset R35.Block
open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (K : ι → Submodule ℝ E)

/-- The square of a partial sum of losses, split into its diagonal and its pairs. -/
theorem patch_square (S : Finset ι) (x : E) :
    ‖∑ i ∈ S, lossMap K i x‖ ^ 2 = ∑ i ∈ S, ‖lossMap K i x‖ ^ 2 +
      ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪lossMap K i x, lossMap K j x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum, ← add_sum_erase S _ hi, real_inner_self_eq_norm_sq]

/-- **Patches charged as units.** -/
theorem signedBound_of_patches {P : Type*} [DecidableEq P] (Q : Finset P) (S : P → Finset ι) (δ : P → ℝ)
    (hone : ∀ i j, i ≠ j → (Q.filter fun p => i ∈ S p ∧ j ∈ S p).card ≤ 1)
    (hfar : ∀ i j, i ≠ j → (∀ p ∈ Q, ¬(i ∈ S p ∧ j ∈ S p)) → ∀ x : E, 0 ≤ ⟪lossMap K i x, lossMap K j x⟫_ℝ)
    (hpatch : ∀ p ∈ Q, ∀ x : E, (1 - δ p) * ∑ i ∈ S p, ‖lossMap K i x‖ ^ 2 ≤ ‖∑ i ∈ S p, lossMap K i x‖ ^ 2)
    {s : ℝ} (hs : ∀ i, ∑ p ∈ Q.filter (fun p => i ∈ S p), δ p ≤ s) : SignedBound K (1 - s) := by
  intro x
  set a : ι → ι → ℝ := fun i j => ⟪lossMap K i x, lossMap K j x⟫_ℝ with ha
  set d : ι → ℝ := fun i => ‖lossMap K i x‖ ^ 2 with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => sq_nonneg _
  -- the pairs, patch by patch, are at most all the pairs
  have h1 : ∑ p ∈ Q, ∑ i ∈ S p, ∑ j ∈ (S p).erase i, a i j ≤ ∑ i, ∑ j ∈ univ.erase i, a i j := by
    have e1 : ∀ p ∈ Q, ∑ i ∈ S p, ∑ j ∈ (S p).erase i, a i j =
        ∑ i, ∑ j ∈ univ.erase i, if i ∈ S p ∧ j ∈ S p then a i j else 0 := fun p _ => by
      rw [← sum_subset (subset_univ (S p))]
      · refine sum_congr rfl fun i hi => ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext j; simp [hi, and_comm]
      · intro i _ hi
        exact sum_eq_zero fun j _ => if_neg fun h => hi h.1
    rw [sum_congr rfl e1, sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hone i j hij) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]
      refine hfar i j hij (fun p hp h => ?_) x
      exact absurd (mem_filter.2 ⟨hp, h⟩) (by rw [card_eq_zero.1 h0]; exact notMem_empty _)
    · rw [h0, Nat.cast_one, one_mul]
  -- each patch pays its loss
  have h2 : -∑ p ∈ Q, δ p * ∑ i ∈ S p, d i ≤ ∑ p ∈ Q, ∑ i ∈ S p, ∑ j ∈ (S p).erase i, a i j := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := hpatch p hp x
    rw [patch_square] at h
    linarith
  have h3 : ∑ p ∈ Q, δ p * ∑ i ∈ S p, d i ≤ s * ∑ i, d i := by
    have e : ∀ p ∈ Q, δ p * ∑ i ∈ S p, d i = ∑ i, if i ∈ S p then δ p * d i else 0 := fun p _ => by
      rw [mul_sum, ← sum_filter]; simp
    rw [sum_congr rfl e, sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hs i) (hd0 i)
  have h4 : ∑ i, ∑ j, a i j = ∑ i, d i + ∑ i, ∑ j ∈ univ.erase i, a i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_sum_erase univ _ (mem_univ i)]
    simp only [ha, hd, real_inner_self_eq_norm_sq]
  show (1 - s) * ∑ i, d i ≤ ∑ i, ∑ j, a i j
  rw [h4]
  linarith

/-- **The gap from patches.** -/
theorem patch_energy {P : Type*} [DecidableEq P] (Q : Finset P) (S : P → Finset ι) (δ : P → ℝ)
    (hone : ∀ i j, i ≠ j → (Q.filter fun p => i ∈ S p ∧ j ∈ S p).card ≤ 1)
    (hfar : ∀ i j, i ≠ j → (∀ p ∈ Q, ¬(i ∈ S p ∧ j ∈ S p)) → ∀ x : E, 0 ≤ ⟪lossMap K i x, lossMap K j x⟫_ℝ)
    (hpatch : ∀ p ∈ Q, ∀ x : E, (1 - δ p) * ∑ i ∈ S p, ‖lossMap K i x‖ ^ 2 ≤ ‖∑ i ∈ S p, lossMap K i x‖ ^ 2)
    {s : ℝ} (hs : ∀ i, ∑ p ∈ Q.filter (fun p => i ∈ S p), δ p ≤ s) (hs1 : s < 1) {x : E}
    (hx : x ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ) : (1 - s) * ‖x‖ ^ 2 ≤ ∑ i, ‖lossMap K i x‖ ^ 2 :=
  energy_floor K (by linarith) (signedBound_of_patches K Q S δ hone hfar hpatch hs) hx

/-! ## One sweep -/

/-- `E_i = 1 - D_i`. -/
def keep (i : ι) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - lossMap K i

theorem keep_apply (i : ι) (x : E) : keep K i x = x - lossMap K i x := rfl

/-- The sweep over a list: the last index acts first. -/
def sweepL : List ι → E → E
  | [], x => x
  | i :: l, x => keep K i (sweepL l x)

theorem loss_idem (i : ι) (x : E) : lossMap K i (lossMap K i x) = lossMap K i x :=
  (K i)ᗮ.starProjection_eq_self_iff.2 ((K i)ᗮ.starProjection_apply_mem x)

theorem loss_keep (i : ι) (x : E) : lossMap K i (keep K i x) = 0 := by
  rw [keep_apply, map_sub, loss_idem, sub_self]

theorem norm_loss_le (i : ι) (x : E) : ‖lossMap K i x‖ ≤ ‖x‖ := (K i)ᗮ.norm_starProjection_apply_le x

theorem inner_loss (i : ι) (x : E) : ⟪x, lossMap K i x⟫_ℝ = ‖lossMap K i x‖ ^ 2 := by
  rw [real_inner_comm]; exact (K i)ᗮ.re_inner_starProjection_eq_normSq x

theorem norm_keep_sq (i : ι) (x : E) : ‖keep K i x‖ ^ 2 = ‖x‖ ^ 2 - ‖lossMap K i x‖ ^ 2 := by
  rw [keep_apply, norm_sub_sq_real, inner_loss]; ring

theorem norm_keep_le (i : ι) (x : E) : ‖keep K i x‖ ≤ ‖x‖ := by
  have h := norm_keep_sq K i x
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖lossMap K i x‖]) (norm_nonneg _)

/-- What a sweep has lost, step by step. -/
def lost : List ι → E → ι → ℝ
  | [], _, _ => 0
  | i :: l, x, j => lost l x j + if j = i then ‖lossMap K i (sweepL K l x)‖ else 0

theorem lost_cons (i : ι) (l : List ι) (x : E) (j : ι) :
    lost K (i :: l) x j = lost K l x j + if j = i then ‖lossMap K i (sweepL K l x)‖ else 0 := rfl

theorem lost_nonneg (l : List ι) (x : E) (j : ι) : 0 ≤ lost K l x j := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => rw [lost_cons]; split_ifs <;> positivity

theorem lost_notMem (l : List ι) (x : E) {j : ι} (hj : j ∉ l) : lost K l x j = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.mem_cons, not_or] at hj
    rw [lost_cons, ih hj.2, if_neg hj.1, add_zero]

theorem norm_sweep_sq {l : List ι} (hl : l.Nodup) (x : E) : ‖sweepL K l x‖ ^ 2 = ‖x‖ ^ 2 - ∑ j, lost K l x j ^ 2 := by
  induction l with
  | nil => simp [sweepL, lost]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have h0 := lost_notMem K l x hl.1
    have e : ∑ j, lost K (i :: l) x j ^ 2 = ∑ j, lost K l x j ^ 2 + ‖lossMap K i (sweepL K l x)‖ ^ 2 := by
      have e1 : ∀ j, lost K (i :: l) x j ^ 2 = lost K l x j ^ 2 + if j = i then ‖lossMap K i (sweepL K l x)‖ ^ 2 else 0 := fun j => by
        rw [lost_cons]
        split_ifs with h
        · rw [h, h0]; ring
        · ring
      simp only [e1]
      rw [sum_add_distrib, sum_ite_eq' univ i, if_pos (mem_univ i)]
    show ‖keep K i (sweepL K l x)‖ ^ 2 = _
    rw [norm_keep_sq, ih hl.2, e]; ring

/-- After a sweep the loss at `j` is at most the sum of what was lost at the indices that do not commute with `j`. -/
theorem loss_sweep_le (R : ι → ι → Prop) [DecidableRel R]
    (hcomm : ∀ i j, ¬ R i j → ∀ x : E, lossMap K j (lossMap K i x) = lossMap K i (lossMap K j x)) :
    ∀ (l : List ι), l.Nodup → ∀ (x : E) (j : ι), j ∈ l →
      ‖lossMap K j (sweepL K l x)‖ ≤ ∑ i ∈ univ.filter (fun i => R i j), lost K l x i := by
  intro l
  induction l with
  | nil => intro _ x j hj; simp at hj
  | cons i l ih =>
    intro hl x j hj
    rw [List.nodup_cons] at hl
    have hmono : ∑ k ∈ univ.filter (fun k => R k j), lost K l x k ≤ ∑ k ∈ univ.filter (fun k => R k j), lost K (i :: l) x k := by
      refine sum_le_sum fun k _ => ?_
      show _ ≤ lost K l x k + _
      split_ifs <;> simp
    show ‖lossMap K j (keep K i (sweepL K l x))‖ ≤ _
    by_cases hji : j = i
    · subst hji
      rw [loss_keep, norm_zero]
      exact sum_nonneg fun k _ => lost_nonneg K _ x k
    · have hjl : j ∈ l := (List.mem_cons.1 hj).resolve_left hji
      have h1 := ih hl.2 x j hjl
      by_cases hR : R i j
      · have e : ∑ k ∈ univ.filter (fun k => R k j), lost K (i :: l) x k =
            ∑ k ∈ univ.filter (fun k => R k j), lost K l x k + ‖lossMap K i (sweepL K l x)‖ := by
          have e1 : ∀ k, lost K (i :: l) x k = lost K l x k + if k = i then ‖lossMap K i (sweepL K l x)‖ else 0 := fun _ => rfl
          simp only [e1]
          rw [sum_add_distrib, sum_ite_eq' _ i, if_pos (mem_filter.2 ⟨mem_univ i, hR⟩)]
        rw [e, keep_apply, map_sub]
        exact (norm_sub_le _ _).trans (add_le_add h1 (norm_loss_le K j _))
      · have e : lossMap K j (keep K i (sweepL K l x)) = keep K i (lossMap K j (sweepL K l x)) := by
          rw [keep_apply, keep_apply, map_sub, hcomm i j hR]
        rw [e]
        exact (norm_keep_le K i _).trans (h1.trans hmono)

/-- **The energy after a sweep** is at most `g²` times what the sweep has lost. -/
theorem sweep_le (R : ι → ι → Prop) [DecidableRel R]
    (hcomm : ∀ i j, ¬ R i j → ∀ x : E, lossMap K j (lossMap K i x) = lossMap K i (lossMap K j x))
    {g : ℕ} (hg1 : ∀ j, (univ.filter fun i => R i j).card ≤ g) (hg2 : ∀ i, (univ.filter fun j => R i j).card ≤ g)
    {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l) (x : E) :
    ∑ j, ‖lossMap K j (sweepL K l x)‖ ^ 2 ≤ (g : ℝ) ^ 2 * (‖x‖ ^ 2 - ‖sweepL K l x‖ ^ 2) := by
  rw [norm_sweep_sq K hl, sub_sub_cancel]
  have h1 : ∀ j, ‖lossMap K j (sweepL K l x)‖ ^ 2 ≤ g * ∑ i, if R i j then lost K l x i ^ 2 else 0 := fun j => by
    have h := loss_sweep_le K R hcomm l hl x j (hall j)
    calc _ ≤ (∑ i ∈ univ.filter (fun i => R i j), lost K l x i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ (univ.filter fun i => R i j).card * ∑ i ∈ univ.filter (fun i => R i j), lost K l x i ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ g * ∑ i ∈ univ.filter (fun i => R i j), lost K l x i ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hg1 j) (sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by rw [sum_filter]
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg g)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg2 i) (sq_nonneg _)

/-- **One sweep contracts** off the common kernel. -/
theorem sweep_contract (R : ι → ι → Prop) [DecidableRel R]
    (hcomm : ∀ i j, ¬ R i j → ∀ x : E, lossMap K j (lossMap K i x) = lossMap K i (lossMap K j x))
    {g : ℕ} (hg1 : ∀ j, (univ.filter fun i => R i j).card ≤ g) (hg2 : ∀ i, (univ.filter fun j => R i j).card ≤ g)
    {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l) {γ : ℝ} {x : E}
    (hγ : γ * ‖sweepL K l x‖ ^ 2 ≤ ∑ j, ‖lossMap K j (sweepL K l x)‖ ^ 2) :
    ((g : ℝ) ^ 2 + γ) * ‖sweepL K l x‖ ^ 2 ≤ (g : ℝ) ^ 2 * ‖x‖ ^ 2 := by
  have h := sweep_le K R hcomm hg1 hg2 hl hall x
  linarith

end RH.PatchGap

#print axioms RH.PatchGap.signedBound_of_patches
#print axioms RH.PatchGap.patch_energy
#print axioms RH.PatchGap.sweep_contract
