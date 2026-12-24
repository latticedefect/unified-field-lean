import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchProfile
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPlacement

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace R35.Cross

/-- Unquotiented choices in the placement loop of 46B. The fourth count
ranges over 0 to the size of A34, including forests. -/
structure Placement where
  A : Finset V
  A2 : Finset V
  k4 : ℕ
  sub : A2 ⊆ A
  live : 3 ≤ A.card
  size : k4 ≤ (A \ A2).card

namespace Placement

variable (R : Placement)

def A34 : Finset V := R.A \ R.A2
def k1 : ℕ := 6 - R.A.card
def k2 : ℕ := R.A2.card
def k3 : ℕ := R.A34.card - R.k4
def d : ℕ := R.k2 + 2 * R.k3 + 3 * R.k4

theorem counts :
    R.k1 + R.k2 + R.k3 + R.k4 = 6 ∧ R.k1 ≤ 3 ∧
    R.A.card = R.k2 + R.k3 + R.k4 ∧ R.A.card ≤ R.d ∧ 3 ≤ R.d := by
  have hi := R.live
  have hn : R.A.card ≤ 6 := (Finset.card_le_univ _).trans (by decide : Fintype.card V ≤ 6)
  have he := Finset.card_sdiff_add_card_eq_card R.sub
  have hs := R.size
  unfold d k1 k2 k3 A34
  omega

/-- A nonredundant triple, k4 is determined by the other three counts. -/
abbrev Code := Σ _ : ℕ, Σ _ : ℕ, ℕ

def codes : Finset Code :=
  (Finset.range 4).sigma (fun a => (Finset.range (7-a)).sigma (fun b => Finset.range (7-a-b)))

theorem count_codes : codes.card = 74 := by
  simp only [codes, Finset.card_sigma, Finset.card_range]
  decide

theorem mem_codes (a b c j : ℕ) :
    (⟨a,b,c⟩ : Code) ∈ codes ∧ j = 6-a-b-c ↔ a+b+c+j = 6 ∧ a ≤ 3 := by
  simp only [codes, Finset.mem_sigma, Finset.mem_range]
  omega

private theorem choose_vertices (A : Finset V) (n : ℕ) (h : n ≤ A.card) :
    ∃ B : Finset V, B ⊆ A ∧ B.card = n := by
  have hn : 0 < (Finset.powersetCard n A).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos h
  obtain ⟨B,hB⟩ := Finset.card_pos.mp hn
  exact ⟨B,Finset.mem_powersetCard.mp hB⟩

theorem realizable (a b c j : ℕ) :
    (⟨a,b,c⟩ : Code) ∈ codes ∧ j = 6-a-b-c ↔
      ∃ Q : Placement, Q.k1 = a ∧ Q.k2 = b ∧ Q.k3 = c ∧ Q.k4 = j := by
  rw [mem_codes]
  constructor
  · rintro ⟨hs,ha⟩
    obtain ⟨A,_,hA⟩ := choose_vertices Finset.univ (b+c+j)
      (by rw [show (Finset.univ : Finset V).card = 6 by decide]; omega)
    obtain ⟨B,hB,hb⟩ := choose_vertices A b (by omega)
    have hc : (A \ B).card = c+j := by rw [Finset.card_sdiff_of_subset hB]; omega
    exact ⟨⟨A,B,j,hB,by omega,by omega⟩, by change 6-A.card = a; omega,
      hb, by change (A \ B).card - j = c; omega, rfl⟩
  · rintro ⟨Q,rfl,rfl,rfl,rfl⟩
    exact ⟨Q.counts.1,Q.counts.2.1⟩

def edges : Finset E := oct.filter (fun e => left e ∈ R.A ∧ right e ∈ R.A)

abbrev Times := V → Fin 3

def wt (ω : Draw) (a : Fin 4) : ℤ :=
  (if ω.2 a then -1 else 1) * 2 ^ (ω.1 a).val

def incoming (τ : Times) (ω : Draw) (v : V) : Bool :=
  let wa := (if v.2 then -1 else 1) * wt ω v.1.castSucc
  let dt := if τ v = 0 then 2 * wa else if τ v = 1 then wa + wt ω 3 else wa - wt ω 3
  decide (dt < 0)

def io (τ : Times) (ω : Draw) : Finset E :=
  R.edges.filter (fun e => left e ∈ R.A2 ∧ right e ∈ R.A2 ∧
    incoming τ ω (left e) ≠ incoming τ ω (right e))

def tilted (ω : Draw) (v w : V) : Prop := v ∈ R.A2 ∧ ω.1 w.1.castSucc = 3

instance (ω : Draw) (v w : V) : Decidable (R.tilted ω v w) := by
  unfold tilted
  infer_instance

def sign (τ : Times) (ω : Draw) (v w : V) : ℤ :=
  if incoming τ ω v = (w.2 != ω.2 w.1.castSucc) then 1 else -1

def label (τ : Times) (ω : Draw) (e : E) : ℤ :=
  if R.k2 < 2 then 0 else
  if R.tilted ω (right e) (left e) then sign τ ω (right e) (left e) else
  if R.tilted ω (left e) (right e) then sign τ ω (left e) (right e) else 0

theorem label_range (τ : Times) (ω : Draw) (e : E) :
    R.label τ ω e = -1 ∨ R.label τ ω e = 0 ∨ R.label τ ω e = 1 := by
  unfold label sign
  split_ifs <;> simp

noncomputable def patch (τ : Times) (ω : Draw) : Patch :=
  ⟨R.edges, R.io τ ω, fun e => (41/50 : ℝ) ^ R.label τ ω e,
    Finset.filter_subset _ _, Finset.filter_subset _ _, by
      intro e
      rcases R.label_range τ ω e with h | h | h <;> rw [h] <;> norm_num⟩

theorem supported (τ : Times) (ω : Draw) : (R.patch τ ω).On R.A :=
  fun _ h => (Finset.mem_filter.mp h).2

/-- A concrete nontriangle with core 012, extras 345. -/
def pathCore : Placement := ⟨Finset.univ, {v3,v4,v5}, 0, Finset.subset_univ _, by decide, by decide⟩

theorem pathCore_data :
    pathCore.k1 = 0 ∧ pathCore.k2 = 3 ∧ pathCore.k3 = 3 ∧ pathCore.k4 = 0 ∧
    pathCore.d = 9 ∧ pathCore.A34 = {v0,v1,v2} ∧
    pathCore.io (fun _ => 0) (1, fun _ => false) = {(v3,v4)} ∧
    ¬IsTriangle pathCore.A34 := by
  refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide, ?_⟩
  intro h
  obtain ⟨b,hb,_⟩ := h 2
  exact (by decide : ∀ b : Bool, ((2 : Axis),b) ∉ pathCore.A34) b hb

end Placement
end R35.Cross
