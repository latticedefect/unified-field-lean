import Mathlib
import Vendor.Whole.Dec24.WittRoots.RootBound
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder

/-!
# The exact number of roots of `A_k`, `D_k`, `E₆`, `E₇`, `E₈`

Tom, 2026-12-24 (the Niemeier job, item 4). The tree has the upper bounds (`RH.WittRoots.Diagram.roots_aDiag`,
`roots_dDiag`, `roots_eDiag6/7/8`, through the models `aVec`, `dVec`, `roots_bound_E`) and the 240 roots of `E₈`
(`RH.E8Hodge.e8_roots_card_vendored`). Here the lower bounds, through the same models:

* `roots_ge_of_model`: norm-2 vectors of the model that are integer combinations of the model vectors give as many roots.
* `sp_sub_single_aVec`, `sp_sub_single_dVec`, `sp_add_single_dVec`: `eₚ − e_q` (and `eₚ + e_q` for `D_k`) are such
  combinations.
* **`roots_aDiag_eq`** (`k(k+1)`), **`roots_dDiag_eq`** (`2k(k−1)`), **`roots_eDiag8_eq`**, `7`, `6` (`240, 126, 72`), and
  **`roots_compDiag`**: the diagram `compDiag c` of a component has `c.roots` roots (`RH.Rank24Ladder.RootComp.roots`).
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix Finset RH.WittRoots RH.WittRoots.Diagram

variable {k N : ℕ}

/-- Integer combinations of the model vectors. -/
def Sp {k N : ℕ} (V : Fin k → Fin N → ℤ) (y : Fin N → ℤ) : Prop := ∃ c : Fin k → ℤ, ∑ i, c i • V i = y

theorem Sp.zero (V : Fin k → Fin N → ℤ) : Sp V 0 := ⟨0, by simp⟩

theorem Sp.add {V : Fin k → Fin N → ℤ} {y z : Fin N → ℤ} (hy : Sp V y) (hz : Sp V z) : Sp V (y + z) := by
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨d, rfl⟩ := hz
  exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩

theorem Sp.neg {V : Fin k → Fin N → ℤ} {y : Fin N → ℤ} (hy : Sp V y) : Sp V (-y) := by
  obtain ⟨c, rfl⟩ := hy
  exact ⟨-c, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem Sp.of_mem {V : Fin k → Fin N → ℤ} (i : Fin k) : Sp V (V i) :=
  ⟨Pi.single i 1, by simp [Pi.single_apply, ite_smul]⟩

/-- **Lower bound through a model.** -/
theorem roots_ge_of_model (D : Diagram k) (B : Matrix (Fin N) (Fin N) ℤ) (V : Fin k → Fin N → ℤ)
    (hV : ∀ i j, V i ⬝ᵥ (B *ᵥ V j) = D.cartan i j) (Y : Set (Fin N → ℤ)) (hfin : D.roots.Finite)
    (h2 : ∀ y ∈ Y, y ⬝ᵥ (B *ᵥ y) = 2) (hsp : ∀ y ∈ Y, Sp V y) : Y.ncard ≤ D.roots.ncard := by
  classical
  let f : (Fin N → ℤ) → (Fin k → ℤ) := fun y => if h : Sp V y then Classical.choose h else 0
  have hf : ∀ y ∈ Y, ∑ i, f y i • V i = y := fun y hy => by
    simp only [f, dif_pos (hsp y hy)]
    exact Classical.choose_spec (hsp y hy)
  refine Set.ncard_le_ncard_of_injOn f (fun y hy => ?_) (fun y hy y' hy' h => ?_) hfin
  · show f y ⬝ᵥ (D.cartan *ᵥ f y) = 2
    rw [← bilin B V D.cartan hV, hf y hy]
    exact h2 y hy
  · rw [← hf y hy, ← hf y' hy', h]

theorem single_sub_dot {p q : Fin N} (h : p ≠ q) :
    (Pi.single p 1 - Pi.single q 1 : Fin N → ℤ) ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℤ) *ᵥ (Pi.single p 1 - Pi.single q 1)) = 2 := by
  rw [one_mulVec]
  simp [sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply, h, Ne.symm h]

theorem card_shellA_eq : (shellA N).card = N * (N - 1) := by
  rw [shellA, Finset.card_image_of_injOn, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' h
  simp only [Finset.coe_offDiag, Set.mem_offDiag, Finset.coe_univ, Set.mem_univ, true_and] at hpq hpq'
  have h1 := congrFun h p
  have h2 := congrFun h q
  simp only [Pi.sub_apply, Pi.single_apply] at h1 h2
  rw [if_pos trivial, if_neg hpq] at h1
  rw [if_neg (Ne.symm hpq), if_pos trivial] at h2
  have hp : p = p' := by split_ifs at h1 <;> first | assumption | omega
  have hq : q = q' := by split_ifs at h2 <;> first | assumption | omega
  rw [hp, hq]

/-! ## `A_k` -/

theorem aVec_eq (i : Fin k) : aVec k i = Pi.single i.castSucc 1 - Pi.single i.succ 1 := by
  simp [aVec, sub_eq_add_neg]

theorem sp_sub_single_aVec_le : ∀ n p : ℕ, (hp : p + n < k + 1) →
    Sp (aVec k) (Pi.single (⟨p, by omega⟩ : Fin (k + 1)) 1 - Pi.single ⟨p + n, hp⟩ 1) := by
  intro n
  induction n with
  | zero => intro p hp; simpa using Sp.zero (aVec k)
  | succ n ih =>
    intro p hp
    have h1 := ih p (by omega)
    have h2 : Sp (aVec k) (Pi.single (⟨p + n, by omega⟩ : Fin (k + 1)) 1 - Pi.single ⟨p + (n + 1), hp⟩ 1) := by
      have := Sp.of_mem (V := aVec k) ⟨p + n, by omega⟩
      rw [aVec_eq] at this
      convert this using 3 <;> (ext; simp; try omega)
    have := h1.add h2
    convert this using 1
    abel

theorem sp_sub_single_aVec (p q : Fin (k + 1)) : Sp (aVec k) (Pi.single p 1 - Pi.single q 1) := by
  rcases le_total p.val q.val with h | h
  · have := sp_sub_single_aVec_le (k := k) (q.val - p.val) p.val (by omega)
    convert this using 3 <;> ext <;> simp <;> omega
  · have := (sp_sub_single_aVec_le (k := k) (p.val - q.val) q.val (by omega)).neg
    convert this using 1
    · rw [neg_sub]
      congr 2 <;> ext <;> simp <;> omega

/-- **`A_k` has exactly `k(k + 1)` roots.** -/
theorem roots_aDiag_eq (hA : (aDiag k).PosDef) : (aDiag k).roots.Finite ∧ (aDiag k).roots.ncard = k * (k + 1) := by
  obtain ⟨hf, hle⟩ := roots_aDiag k hA
  refine ⟨hf, le_antisymm hle ?_⟩
  have h := roots_ge_of_model (aDiag k) 1 (aVec k) (aVec_gram k) (↑(shellA (k + 1))) hf
    (fun y hy => by
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact single_sub_dot (Finset.mem_offDiag.1 hpq).2.2)
    (fun y hy => by
      obtain ⟨⟨p, q⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact sp_sub_single_aVec p q)
  rw [Set.ncard_coe_finset, card_shellA_eq, Nat.add_sub_cancel, mul_comm] at h
  exact h

/-! ## `D_k` -/

theorem dVec_lt (i : Fin k) (h : i.val + 1 < k) :
    dVec k i = Pi.single (⟨i.val, by omega⟩ : Fin k) 1 - Pi.single ⟨i.val + 1, h⟩ 1 := by
  simp only [dVec, dA, dB, dS, if_pos h, neg_smul, one_smul, sub_eq_add_neg]

theorem dVec_last (hk : 2 ≤ k) :
    dVec k ⟨k - 1, by omega⟩ = Pi.single (⟨k - 2, by omega⟩ : Fin k) 1 + Pi.single ⟨k - 1, by omega⟩ 1 := by
  have h : ¬ (k - 1 + 1 < k) := by omega
  simp only [dVec, dA, dB, dS, if_neg h, one_smul]

theorem sp_sub_single_dVec_le : ∀ n p : ℕ, (hp : p + n < k) →
    Sp (dVec k) (Pi.single (⟨p, by omega⟩ : Fin k) 1 - Pi.single ⟨p + n, hp⟩ 1) := by
  intro n
  induction n with
  | zero => intro p hp; simpa using Sp.zero (dVec k)
  | succ n ih =>
    intro p hp
    have h1 := ih p (by omega)
    have h2 : Sp (dVec k) (Pi.single (⟨p + n, by omega⟩ : Fin k) 1 - Pi.single ⟨p + (n + 1), hp⟩ 1) := by
      have := Sp.of_mem (V := dVec k) ⟨p + n, by omega⟩
      rw [dVec_lt _ (by simp; omega)] at this
      convert this using 3 <;> (ext; simp; try omega)
    have := h1.add h2
    convert this using 1
    abel

theorem sp_sub_single_dVec (p q : Fin k) : Sp (dVec k) (Pi.single p 1 - Pi.single q 1) := by
  rcases le_total p.val q.val with h | h
  · have := sp_sub_single_dVec_le (k := k) (q.val - p.val) p.val (by omega)
    convert this using 3 <;> ext <;> simp <;> omega
  · have := (sp_sub_single_dVec_le (k := k) (p.val - q.val) q.val (by omega)).neg
    convert this using 1
    · rw [neg_sub]
      congr 2 <;> ext <;> simp <;> omega

theorem sp_add_single_dVec (hk : 2 ≤ k) (p q : Fin k) : Sp (dVec k) (Pi.single p 1 + Pi.single q 1) := by
  have h := ((sp_sub_single_dVec p ⟨k - 2, by omega⟩).add (sp_sub_single_dVec q ⟨k - 1, by omega⟩)).add
    (Sp.of_mem (V := dVec k) ⟨k - 1, by omega⟩)
  rw [dVec_last hk] at h
  convert h using 1
  abel

/-- `±(eₚ + e_q)`, the sign by the order of `p`, `q`. -/
def plusVec (pq : Fin k × Fin k) : Fin k → ℤ :=
  if pq.1 < pq.2 then Pi.single pq.1 1 + Pi.single pq.2 1 else -(Pi.single pq.1 1 + Pi.single pq.2 1)

def shellP (k : ℕ) : Finset (Fin k → ℤ) := (univ : Finset (Fin k)).offDiag.image plusVec

theorem sum_single (p : Fin k) : ∑ i, (Pi.single p (1 : ℤ) : Fin k → ℤ) i = 1 := by simp

theorem pair_eq {p q p' q' : Fin k} (hpq : p < q) (hpq' : p' < q')
    (h : (Pi.single p 1 + Pi.single q 1 : Fin k → ℤ) = Pi.single p' 1 + Pi.single q' 1) : p = p' ∧ q = q' := by
  have h1 := congrFun h p
  have h2 := congrFun h q
  simp only [Pi.add_apply, Pi.single_apply] at h1 h2
  rw [if_pos trivial, if_neg hpq.ne] at h1
  rw [if_neg hpq.ne', if_pos trivial] at h2
  clear h
  rw [Fin.ext_iff, Fin.ext_iff]
  split_ifs at h1 h2 <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega

theorem sum_plusVec (p q : Fin k) (h : p ≠ q) : ∑ i, plusVec (p, q) i = if p < q then 2 else -2 := by
  simp only [plusVec]
  split_ifs <;> simp [Finset.sum_add_distrib, Finset.sum_neg_distrib] <;> norm_num

theorem card_shellP : (shellP k).card = k * (k - 1) := by
  rw [shellP, Finset.card_image_of_injOn, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' h
  simp only [Finset.coe_offDiag, Set.mem_offDiag, Finset.coe_univ, Set.mem_univ, true_and] at hpq hpq'
  have hs := congrArg (fun y : Fin k → ℤ => ∑ i, y i) h
  simp only [sum_plusVec p q hpq, sum_plusVec p' q' hpq'] at hs
  simp only [Prod.mk.injEq]
  by_cases a : p < q <;> by_cases b : p' < q'
  · have h' : (Pi.single p 1 + Pi.single q 1 : Fin k → ℤ) = Pi.single p' 1 + Pi.single q' 1 := by
      simpa [plusVec, a, b] using h
    exact pair_eq a b h'
  · simp [a, b] at hs
  · simp [a, b] at hs
  · have h' : (Pi.single q 1 + Pi.single p 1 : Fin k → ℤ) = Pi.single q' 1 + Pi.single p' 1 := by
      have := h
      simp only [plusVec, a, b, if_false, neg_inj] at this
      rw [add_comm, this, add_comm]
    have := pair_eq (lt_of_le_of_ne (not_lt.1 a) (Ne.symm hpq)) (lt_of_le_of_ne (not_lt.1 b) (Ne.symm hpq')) h'
    exact ⟨this.2, this.1⟩

theorem disj_shellA_P : Disjoint (shellA k) (shellP k) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨⟨p, q⟩, -, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨⟨p', q'⟩, -, h⟩ := Finset.mem_image.1 hy'
  have := congrArg (fun y : Fin k → ℤ => ∑ i, y i) h
  simp only [plusVec] at this
  split_ifs at this <;> simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at this

theorem plusVec_dot {p q : Fin k} (h : p ≠ q) :
    plusVec (p, q) ⬝ᵥ ((1 : Matrix (Fin k) (Fin k) ℤ) *ᵥ plusVec (p, q)) = 2 := by
  rw [one_mulVec]
  have : (Pi.single p 1 + Pi.single q 1 : Fin k → ℤ) ⬝ᵥ (Pi.single p 1 + Pi.single q 1) = 2 := by
    simp [add_dotProduct, dotProduct_add, single_dotProduct, Pi.single_apply, h, Ne.symm h]
  simp only [plusVec]
  split_ifs
  · exact this
  · rw [neg_dotProduct_neg]; exact this

/-- **`D_k` has exactly `2k(k − 1)` roots.** -/
theorem roots_dDiag_eq (hk : 2 ≤ k) (hD : (dDiag k).PosDef) :
    (dDiag k).roots.Finite ∧ (dDiag k).roots.ncard = 2 * k * (k - 1) := by
  obtain ⟨hf, hle⟩ := roots_dDiag k hk hD
  refine ⟨hf, le_antisymm hle ?_⟩
  have h := roots_ge_of_model (dDiag k) 1 (dVec k) (dVec_gram k hk) (↑(shellA k ∪ shellP k)) hf
    (fun y hy => by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hy
        exact single_sub_dot (Finset.mem_offDiag.1 hpq).2.2
      · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hy
        exact plusVec_dot (Finset.mem_offDiag.1 hpq).2.2)
    (fun y hy => by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · obtain ⟨⟨p, q⟩, -, rfl⟩ := Finset.mem_image.1 hy
        exact sp_sub_single_dVec p q
      · obtain ⟨⟨p, q⟩, -, rfl⟩ := Finset.mem_image.1 hy
        simp only [plusVec]
        split_ifs
        · exact sp_add_single_dVec hk p q
        · exact (sp_add_single_dVec hk p q).neg)
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint disj_shellA_P, card_shellA_eq, card_shellP] at h
  linarith

/-! ## `E₆`, `E₇`, `E₈` -/

theorem sum_single_tau {m : ℕ} (τ : Fin m → Fin 8) (hτ : Function.Injective τ) (v : Fin 8 → ℤ)
    (hz : ∀ x, (∀ i, τ i ≠ x) → v x = 0) : ∑ i, v (τ i) • (Pi.single (τ i) 1 : Fin 8 → ℤ) = v := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hx : ∃ i, τ i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg]; exact fun h => hj (hτ h).symm) (by simp)]
    simp
  · push Not at hx
    rw [Finset.sum_eq_zero fun i _ => by rw [if_neg]; exact fun h => hx i h.symm, hz x hx]

theorem roots_ge_E {m : ℕ} (D : Diagram m) (τ : Fin m → Fin 8) (hτ : Function.Injective τ)
    (hc : ∀ i j, CartanMatrix.E₈ (τ i) (τ j) = D.cartan i j) (hfin : D.roots.Finite) (p : (Fin 8 → ℤ) → Prop)
    [DecidablePred p] (hp : ∀ v, p v → ∀ x, (∀ i, τ i ≠ x) → v x = 0) :
    {v | v ∈ RH.E8Hodge.rootList ∧ p v}.ncard ≤ D.roots.ncard := by
  refine roots_ge_of_model D CartanMatrix.E₈ (fun i => Pi.single (τ i) 1) (fun i j => ?_) _ hfin
    (fun v hv => ?_) (fun v hv => ⟨fun i => v (τ i), sum_single_tau τ hτ v (hp v hv.2)⟩)
  · rw [single_dotProduct, one_mul, ← hc]
    simp [mulVec, dotProduct_single]
  · have := Set.ext_iff.1 RH.E8Hodge.roots_eq_rootList v
    exact this.2 hv.1

theorem rootList_length : RH.E8Hodge.rootList.length = 240 := by decide +kernel

/-- **`E₈` has exactly 240 roots.** -/
theorem roots_eDiag8_eq (hD : (eDiag 8).PosDef) : (eDiag 8).roots.Finite ∧ (eDiag 8).roots.ncard = 240 := by
  obtain ⟨hf, hle⟩ := roots_eDiag8 hD
  refine ⟨hf, le_antisymm hle ?_⟩
  have h := roots_ge_E (eDiag 8) tau8 (by decide) tau8_cartan hf (fun _ => True)
    (fun v _ x hx => absurd (hx (match x with
      | 0 => 0 | 1 => 7 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6)) (by revert x; decide))
  rw [ncard_filter_rootList] at h
  simpa [rootList_length] using h

/-- **`E₇` has exactly 126 roots.** -/
theorem roots_eDiag7_eq (hD : (eDiag 7).PosDef) : (eDiag 7).roots.Finite ∧ (eDiag 7).roots.ncard = 126 := by
  obtain ⟨hf, hle⟩ := roots_eDiag7 hD
  refine ⟨hf, le_antisymm hle ?_⟩
  have h := roots_ge_E (eDiag 7) tau7 (by decide) tau7_cartan hf (fun v => v 7 = 0) (fun v hv x hx => by
    have : x = 7 := by revert x; decide
    rw [this]; exact hv)
  rw [ncard_filter_rootList, e7_count] at h
  exact h

/-- **`E₆` has exactly 72 roots.** -/
theorem roots_eDiag6_eq (hD : (eDiag 6).PosDef) : (eDiag 6).roots.Finite ∧ (eDiag 6).roots.ncard = 72 := by
  obtain ⟨hf, hle⟩ := roots_eDiag6 hD
  refine ⟨hf, le_antisymm hle ?_⟩
  have h := roots_ge_E (eDiag 6) tau6 (by decide) tau6_cartan hf (fun v => v 6 = 0 ∧ v 7 = 0) (fun v hv x hx => by
    have : x = 6 ∨ x = 7 := by revert x; decide
    rcases this with rfl | rfl
    · exact hv.1
    · exact hv.2)
  rw [ncard_filter_rootList, e6_count] at h
  exact h

/-! ## Components -/

open RH.Rank24Ladder RH.Rank24Ladder.RootComp

/-- The diagram of a component. -/
def compDiag : (c : RootComp) → Diagram c.rank
  | A n => aDiag n
  | D n => dDiag n
  | E6 => eDiag 6
  | E7 => eDiag 7
  | E8 => eDiag 8

/-- **A component's diagram has `c.roots` roots.** -/
theorem roots_compDiag (c : RootComp) (hv : c ≠ D 0 ∧ c ≠ D 1) (hD : (compDiag c).PosDef) :
    (compDiag c).roots.Finite ∧ (compDiag c).roots.ncard = c.roots := by
  cases c with
  | A n => exact roots_aDiag_eq hD
  | D n =>
    have hn : 2 ≤ n := by
      rcases n with _ | _ | n
      · exact absurd rfl hv.1
      · exact absurd rfl hv.2
      · omega
    exact roots_dDiag_eq hn hD
  | E6 => exact roots_eDiag6_eq hD
  | E7 => exact roots_eDiag7_eq hD
  | E8 => exact roots_eDiag8_eq hD

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.roots_ge_of_model
#print axioms RH.NiemeierClasses.card_shellA_eq
#print axioms RH.NiemeierClasses.roots_aDiag_eq
#print axioms RH.NiemeierClasses.card_shellP
#print axioms RH.NiemeierClasses.roots_dDiag_eq
#print axioms RH.NiemeierClasses.roots_eDiag8_eq
#print axioms RH.NiemeierClasses.roots_eDiag7_eq
#print axioms RH.NiemeierClasses.roots_eDiag6_eq
#print axioms RH.NiemeierClasses.roots_compDiag
