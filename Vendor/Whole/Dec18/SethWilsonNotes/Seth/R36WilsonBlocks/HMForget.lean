import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMCoin
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMRefresh

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- Residual density after removing the constant Haar part of each
single-link conditional. This is a function of the original field. -/
def miss (β : ℝ) (s : Finset (Link L)) : C(Ω, ℝ) :=
  ∏ e ∈ s, (1 - coin β e)

theorem miss_pos (β : ℝ) (s : Finset (Link L)) (u : Ω) : 0 ≤ miss β s u := by
  rw [miss, ContinuousMap.prod_apply]
  exact Finset.prod_nonneg fun e _ => sub_nonneg.mpr (coin_bounds β e u).2

theorem miss_fixed (β : ℝ) (s : Finset (Link L)) (e : Link L)
    (hd : ∀ f ∈ s, ¬ coface f e) :
    Supports ({e} : Finset (Link L))ᶜ (miss β s) := by
  intro x y hxy
  rw [miss, ContinuousMap.prod_apply, ContinuousMap.prod_apply]
  exact Finset.prod_congr rfl fun f hf =>
    congrArg (fun a : ℝ => 1 - a) (coin_fixed β f e (hd f hf) x y hxy)

theorem miss_step (β : ℝ) (S : Finset (Link L)) (x : Ω) (s : Finset (Link L))
    (e : Link L) (he : e ∈ S) (hn : e ∉ s) (hd : ∀ f ∈ s, ¬ coface f e)
    (F : C(Ω, ℝ)) :
    total β S x (miss β (insert e s)*F) = total β S x (miss β s * F) -
      floorRatio β * total β S x (miss β s * refresh {e} F) := by
  have hi : miss β (insert e s) = (1 - coin β e) * miss β s :=
    Finset.prod_insert hn
  rw [hi, mul_assoc, sub_mul, one_mul, map_sub, haar_coin_identity β S x e he _
    (coin_mass β e), pull _ _ _ (miss_fixed β s e hd)]

def leftOver (β : ℝ) : ℝ := 1 - floorRatio β

theorem leftOver_bounds (β : ℝ) : 0 ≤ leftOver β ∧ leftOver β < 1 := by
  have hq : 0 < floorRatio β := Real.exp_pos _
  have hq' : floorRatio β ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact ⟨sub_nonneg.mpr hq', sub_lt_self _ hq⟩

/-- An exact identity, including the field where no Haar part was used.
Every tested link gives the same average G. No Haar-independence of
different Wilson conditionals is assumed. -/
theorem miss_identity (β : ℝ) (S : Finset (Link L)) (x : Ω) (s : Finset (Link L))
    (hs : s ⊆ S) (hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ coface e f)
    (F G : C(Ω, ℝ)) (ha : ∀ e ∈ s, refresh {e} F = G) :
    total β S x (miss β s * F) =
      total β S x F - (1 - leftOver β ^ s.card) * total β S x G := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [miss]
  | @insert e s he ih =>
    have hi := Finset.mem_insert_self e s
    have hj : s ⊆ insert e s := Finset.subset_insert _ _
    have hd' : ∀ f ∈ s, ¬ coface f e :=
      fun f hf => hd f (hj hf) e hi (fun h => he (h ▸ hf))
    have ih' := ih (hj.trans hs) (fun a ha b hb => hd a (hj ha) b (hj hb))
    have hg (f : Link L) (hf : f ∈ s) : refresh {f} G = G := by
      have ht := ha f (hj hf)
      exact haar_keep _ _ (ht ▸ refresh_support {f} F)
    rw [miss_step β S x s e (hs hi) he hd' F, ha e hi, ih' F (fun f hf => ha f (hj hf)),
      ih' G hg, Finset.card_insert_of_notMem he, pow_succ]
    unfold leftOver
    ring

/-- Averaging any one of the coordinates gives the same answer as
averaging the whole group when all single-coordinate averages agree. -/
theorem same_haar (s : Finset (Link L)) (F G : C(Ω, ℝ)) (hn : s.Nonempty)
    (ha : ∀ e ∈ s, refresh {e} F = G) : refresh s F = G := by
  obtain ⟨e,he⟩ := hn
  have hg (t : Finset (Link L)) (ht : t ⊆ s) : refresh t G = G := by
    induction t using Finset.induction_on with
    | empty =>
      apply haar_keep
      intro x y h
      exact congrArg G (show x = y by
        funext v d
        exact h (v,d) (by simp))
    | @insert f t hf ih =>
      rw [← Finset.singleton_union, ← haar_union, ih ((Finset.subset_insert _ _).trans ht)]
      have h := ha f (ht (Finset.mem_insert_self _ _))
      exact haar_keep _ _ (h ▸ refresh_support {f} F)
  calc
    refresh s F = refresh s (refresh {e} F) := by
      rw [haar_union, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr he)]
    _ = G := by rw [ha e he, hg s (Finset.Subset.refl _)]

theorem strand_lower (β : ℝ) (S : Finset (Link L)) (x : Ω) (s : Finset (Link L))
    (hs : s ⊆ S) (hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ coface e f)
    (F : C(Ω, ℝ)) (hf : ∀ u, 0 ≤ F u)
    (ha : ∀ e ∈ s, refresh {e} F = refresh s F) :
    (1 - leftOver β ^ s.card) * total β S x (refresh s F) ≤ total β S x F := by
  have hp := total_nonneg β S x (miss β s * F) (fun u => mul_nonneg (miss_pos β s u) (hf u))
  rwa [miss_identity β S x s hs hd F _ ha, sub_nonneg] at hp

theorem refresh_comm (A B : Finset (Link L)) (F : C(Ω, ℝ)) :
    refresh A (refresh B F) = refresh B (refresh A F) := by
  rw [haar_union, haar_union, Finset.union_comm]

def retained (β : ℝ) (n : ℕ) : ℝ := 1 - leftOver β ^ n

theorem retained_nonneg (β : ℝ) (n : ℕ) : 0 ≤ retained β n :=
  sub_nonneg.mpr (pow_le_one₀ (leftOver_bounds β).1 (leftOver_bounds β).2.le)

/-- Iterated comparison for the original joint Wilson law. Only links
in the same group must avoid common faces. -/
theorem family_lower {ι : Type} (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (k : ℕ) (D : ι → Finset (Link L)) (t : Finset ι)
    (hs : ∀ i ∈ t, D i ⊆ S) (hl : ∀ i ∈ t, (D i).card = k)
    (hd : ∀ i ∈ t, ∀ e ∈ D i, ∀ f ∈ D i, e ≠ f → ¬ coface e f)
    (F : C(Ω, ℝ)) (hf : ∀ u, 0 ≤ F u)
    (ha : ∀ i ∈ t, ∀ e ∈ D i, refresh {e} F = refresh (D i) F) :
    retained β k ^ t.card * total β S x (refresh (t.biUnion D) F) ≤ total β S x F := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have he : Supports (∅ : Finset (Link L))ᶜ F := by
      intro u v h
      exact congrArg F (show u = v by funext a b; exact h (a,b) (by simp))
    simp only [Finset.biUnion_empty, haar_keep ∅ F he, Finset.card_empty, pow_zero, one_mul, le_refl]
  | @insert i t hi ih =>
    have h₁ := Finset.mem_insert_self i t
    have h₂ : t ⊆ insert i t := Finset.subset_insert _ _
    have h₃ := ih (fun j hj => hs j (h₂ hj)) (fun j hj => hl j (h₂ hj))
      (fun j hj => hd j (h₂ hj)) (fun j hj => ha j (h₂ hj))
    have he (e : Link L) (he : e ∈ D i) :
        refresh {e} (refresh (t.biUnion D) F) = refresh (D i) (refresh (t.biUnion D) F) := by
      rw [refresh_comm {e}, ha i h₁ e he, refresh_comm (D i)]
    have hp := strand_lower β S x (D i) (hs i h₁) (hd i h₁) _ (haar_positive _ F hf) he
    rw [hl i h₁, haar_union] at hp
    rw [Finset.card_insert_of_notMem hi, pow_succ, Finset.biUnion_insert, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg (retained_nonneg β k) _)).trans h₃

end R35.Twist
