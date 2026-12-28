import Mathlib

/-!
# The part of a set that hangs on a root

Tom, 2026-12-27: "Go for one β₀ for all N on every thickness; weak coupling stays open".

`P` is a finite set (the faces of a box), `Adj` a relation on it (two faces share a link), `Q` a set of roots (the faces of the seam).

* `reach Adj Q S`: the points of `S` that a path inside `S` joins to a root in `S`. `out Adj Q Y`: the points that are not in `Y`, not adjacent to it, and not roots.
* **`sum_rooted`**: every set is once `Y ∪ R` with `Y` rooted, `reach Y = Y`, and `R` in `out Y`. So a sum over all sets is a sum over the rooted ones and, for each, over all sets outside it.
* **`rooted_weight`**: `∑ (g (1 - g)^D)^|Y| ≤ (1 - g)^(-|Q|)` over the rooted sets, `D` the largest number of neighbours. It is the statement that in percolation the cluster of the roots is some set with probability one; no counting of animals.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourClimb

open Finset Relation

section rooted

variable {P : Type*} [Fintype P] [DecidableEq P] (Adj : P → P → Prop) (Q : Finset P)

/-- One step of a path inside `S`. -/
def Hop (S : Finset P) (a b : P) : Prop := Adj a b ∧ a ∈ S ∧ b ∈ S

open Classical in
/-- The points of `S` joined to a root by a path inside `S`. -/
def reach (S : Finset P) : Finset P := S.filter fun p => ∃ q ∈ Q, q ∈ S ∧ ReflTransGen (Hop Adj S) q p

open Classical in
/-- The points that neither belong to `Y` nor touch it nor are roots. -/
def out (Y : Finset P) : Finset P := univ.filter fun p => p ∉ Y ∧ p ∉ Q ∧ ∀ y ∈ Y, ¬Adj y p

variable {Adj Q}

theorem mem_reach {S : Finset P} {p : P} : p ∈ reach Adj Q S ↔ p ∈ S ∧ ∃ q ∈ Q, q ∈ S ∧ ReflTransGen (Hop Adj S) q p := by simp [reach]

theorem mem_out {Y : Finset P} {p : P} : p ∈ out Adj Q Y ↔ p ∉ Y ∧ p ∉ Q ∧ ∀ y ∈ Y, ¬Adj y p := by simp [out]

theorem reach_sub (S : Finset P) : reach Adj Q S ⊆ S := fun _ h => (mem_reach.1 h).1

theorem hop_mono {S T : Finset P} (h : S ⊆ T) {a b : P} (hab : ReflTransGen (Hop Adj S) a b) : ReflTransGen (Hop Adj T) a b := by
  induction hab with
  | refl => exact ReflTransGen.refl
  | tail _ hh ih => exact ih.tail ⟨hh.1, h hh.2.1, h hh.2.2⟩

/-- The rooted part of the rooted part is itself. -/
theorem reach_reach (S : Finset P) : reach Adj Q (reach Adj Q S) = reach Adj Q S := by
  refine Subset.antisymm (reach_sub _) fun p hp => ?_
  obtain ⟨hpS, q, hq, hqS, hc⟩ := mem_reach.1 hp
  have hqr : q ∈ reach Adj Q S := mem_reach.2 ⟨hqS, q, hq, hqS, ReflTransGen.refl⟩
  refine mem_reach.2 ⟨hp, q, hq, hqr, ?_⟩
  clear hp hpS
  induction hc with
  | refl => exact ReflTransGen.refl
  | tail hab hbc ih => exact ih.tail ⟨hbc.1, mem_reach.2 ⟨hbc.2.1, q, hq, hqS, hab⟩, mem_reach.2 ⟨hbc.2.2, q, hq, hqS, hab.tail hbc⟩⟩

/-- What is left of a set does not touch its rooted part. -/
theorem sdiff_out (S : Finset P) : S \ reach Adj Q S ⊆ out Adj Q (reach Adj Q S) := fun p hp => by
  obtain ⟨hpS, hpr⟩ := mem_sdiff.1 hp
  refine mem_out.2 ⟨hpr, fun hq => hpr (mem_reach.2 ⟨hpS, p, hq, hpS, ReflTransGen.refl⟩), fun y hy h => hpr ?_⟩
  obtain ⟨hyS, q, hq, hqS, hc⟩ := mem_reach.1 hy
  exact mem_reach.2 ⟨hpS, q, hq, hqS, hc.tail ⟨h, hyS, hpS⟩⟩

/-- Points outside a rooted set do not change its rooted part. -/
theorem reach_union {Y R : Finset P} (hY : reach Adj Q Y = Y) (hR : R ⊆ out Adj Q Y) : reach Adj Q (Y ∪ R) = Y := by
  refine Subset.antisymm (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨-, q, hq, hqS, hc⟩ := mem_reach.1 hp
    have hqY : q ∈ Y := (mem_union.1 hqS).resolve_right fun h => (mem_out.1 (hR h)).2.1 hq
    clear hp
    induction hc with
    | refl => exact hqY
    | tail _ hbc ih => exact (mem_union.1 hbc.2.2).resolve_right fun h => (mem_out.1 (hR h)).2.2 _ ih hbc.1
  · rw [← hY] at hp
    obtain ⟨hpS, q, hq, hqS, hc⟩ := mem_reach.1 hp
    exact mem_reach.2 ⟨mem_union_left _ hpS, q, hq, mem_union_left _ hqS, hop_mono subset_union_left hc⟩

variable (Adj Q)

open Classical in
/-- The rooted sets. -/
def rooted : Finset (Finset P) := univ.filter fun Y => reach Adj Q Y = Y

variable {Adj Q}

theorem mem_rooted {Y : Finset P} : Y ∈ rooted Adj Q ↔ reach Adj Q Y = Y := by simp [rooted]

theorem disjoint_out (Y : Finset P) : Disjoint Y (out Adj Q Y) := disjoint_left.2 fun _ h h' => (mem_out.1 h').1 h

/-- **Every set is a rooted set and a set outside it**, in one way. -/
theorem sum_rooted (F : Finset P → ℝ) : ∑ S : Finset P, F S = ∑ Y ∈ rooted Adj Q, ∑ R ∈ (out Adj Q Y).powerset, F (Y ∪ R) := by
  rw [sum_sigma']
  refine sum_bij' (fun S _ => ⟨reach Adj Q S, S \ reach Adj Q S⟩) (fun x _ => x.1 ∪ x.2) (fun S _ => ?_) (fun _ _ => mem_univ _) (fun S _ => ?_) (fun x hx => ?_) (fun S _ => ?_)
  · exact mem_sigma.2 ⟨mem_rooted.2 (reach_reach S), mem_powerset.2 (sdiff_out S)⟩
  · exact union_sdiff_of_subset (reach_sub S)
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    have h3 := reach_union (mem_rooted.1 h1) (mem_powerset.1 h2)
    have h4 : Disjoint x.1 x.2 := (disjoint_out x.1).mono_right (mem_powerset.1 h2)
    refine Sigma.ext h3 (heq_of_eq ?_)
    simp only
    rw [h3, union_sdiff_cancel_left h4]
  · simp only
    rw [union_sdiff_of_subset (reach_sub S)]

/-- The points that are neither in `Y` nor outside it: neighbours and roots. -/
theorem card_rim {D : ℕ} (hD : ∀ p, ∀ T : Finset P, (∀ x ∈ T, Adj p x) → T.card ≤ D) (Y : Finset P) : Fintype.card P ≤ Y.card + (out Adj Q Y).card + (D * Y.card + Q.card) := by
  classical
  have h : (univ : Finset P) ⊆ (Y ∪ out Adj Q Y) ∪ ((Y.biUnion fun y => univ.filter fun x => Adj y x) ∪ Q) := fun p _ => by
    by_cases h1 : p ∈ Y
    · exact mem_union_left _ (mem_union_left _ h1)
    by_cases h2 : p ∈ Q
    · exact mem_union_right _ (mem_union_right _ h2)
    by_cases h3 : ∃ y ∈ Y, Adj y p
    · obtain ⟨y, hy, hyp⟩ := h3
      exact mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨mem_univ _, hyp⟩⟩))
    · push Not at h3
      exact mem_union_left _ (mem_union_right _ (mem_out.2 ⟨h1, h2, h3⟩))
  have h1 : (Y.biUnion fun y => univ.filter fun x => Adj y x).card ≤ D * Y.card := by
    rw [mul_comm]
    exact card_biUnion_le_card_mul _ _ _ fun y _ => hD y _ fun x hx => (mem_filter.1 hx).2
  calc Fintype.card P = (univ : Finset P).card := card_univ.symm
    _ ≤ _ := card_le_card h
    _ ≤ (Y ∪ out Adj Q Y).card + ((Y.biUnion fun y => univ.filter fun x => Adj y x) ∪ Q).card := card_union_le _ _
    _ ≤ _ := add_le_add (card_union_le _ _) ((card_union_le _ _).trans (Nat.add_le_add_right h1 _))

/-- **The rooted sets against a small weight per point**: the cluster of the roots in percolation is some set. -/
theorem rooted_weight {D : ℕ} (hD : ∀ p, ∀ T : Finset P, (∀ x ∈ T, Adj p x) → T.card ≤ D) {g : ℝ} (h0 : 0 < g) (h1 : g < 1) :
    ∑ Y ∈ rooted Adj Q, (g * (1 - g) ^ D) ^ Y.card ≤ ((1 - g) ^ Q.card)⁻¹ := by
  have hg : 0 < 1 - g := by linarith
  have hb : ∀ T : Finset P, ∑ R ∈ T.powerset, g ^ R.card * (1 - g) ^ (T.card - R.card) = 1 := fun T => by
    rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  have key : ∑ Y ∈ rooted Adj Q, g ^ Y.card * (1 - g) ^ (Fintype.card P - Y.card - (out Adj Q Y).card) = 1 := by
    have e := hb univ
    rw [powerset_univ, card_univ, sum_rooted (Adj := Adj) (Q := Q)] at e
    refine Eq.trans (sum_congr rfl fun Y _ => ?_) e
    have e1 : g ^ Y.card * (1 - g) ^ (Fintype.card P - Y.card - (out Adj Q Y).card) =
        ∑ R ∈ (out Adj Q Y).powerset, g ^ Y.card * (1 - g) ^ (Fintype.card P - Y.card - (out Adj Q Y).card) * (g ^ R.card * (1 - g) ^ ((out Adj Q Y).card - R.card)) := by
      rw [← mul_sum, hb, mul_one]
    rw [e1]
    refine sum_congr rfl fun R hR => ?_
    have hR' := mem_powerset.1 hR
    have hd : Disjoint Y R := (disjoint_out Y).mono_right hR'
    have c1 : (Y ∪ out Adj Q Y).card ≤ Fintype.card P := card_le_univ _
    rw [card_union_of_disjoint (disjoint_out Y)] at c1
    have c2 := card_le_card hR'
    rw [card_union_of_disjoint hd, pow_add, show Fintype.card P - (Y.card + R.card) = (Fintype.card P - Y.card - (out Adj Q Y).card) + ((out Adj Q Y).card - R.card) by omega, pow_add]
    ring
  rw [← one_div, le_div_iff₀ (pow_pos hg _), sum_mul]
  refine le_trans (sum_le_sum fun Y _ => ?_) key.le
  have h2 := card_rim (Q := Q) hD Y
  have h3 : (1 - g) ^ (D * Y.card + Q.card) ≤ (1 - g) ^ (Fintype.card P - Y.card - (out Adj Q Y).card) := pow_le_pow_of_le_one hg.le (by linarith) (by omega)
  calc (g * (1 - g) ^ D) ^ Y.card * (1 - g) ^ Q.card = g ^ Y.card * (1 - g) ^ (D * Y.card + Q.card) := by rw [mul_pow, ← pow_mul, pow_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (pow_nonneg h0.le _)

end rooted

end RH.ColourClimb

end
