import Mathlib
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder

/-!
# Root systems of rank 24 with one Coxeter number are the table's

Tom, 2026-12-24 (the Niemeier job, item 4, the arithmetic). A list of components `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E₆`,
`E₇`, `E₈` of total rank 24, all with one Coxeter number `h`, is (up to order) the root system of one of the 23 classes of
`RH.Rank24Ladder.niemeier` with roots, and has `24 h` roots.

* `comp_of_coxeter`: a component with Coxeter number `h` is `A_{h−1}`, `D_{h/2+1}` or the `E` with that `h`.
* `perm_cand`: so the list is `cand h a d e`, `a` copies of `A_{h−1}`, `d` of `D_{h/2+1}`, `e` of the `E`.
* `cand_table`: the kernel's check over `h ≤ 46`, `a ≤ 24`, `d ≤ 6`, `e ≤ 4`.
* **`coxeter_list`**: the statement.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.Rank24Ladder RH.Rank24Ladder.RootComp

/-- The components of a root system: `A_n` with `n ≥ 1`, `D_n` with `n ≥ 4`, and `E₆`, `E₇`, `E₈`. -/
def compValid : RootComp → Prop
  | A n => 1 ≤ n
  | D n => 4 ≤ n
  | _ => True

/-- The `E` component with Coxeter number `h` (`E₆` when there is none). -/
def eComp (h : ℕ) : RootComp := if h = 18 then E7 else if h = 30 then E8 else E6

/-- `a` copies of `A_{h−1}`, `d` of `D_{h/2+1}`, `e` of `eComp h`. -/
def cand (h a d e : ℕ) : List RootComp :=
  List.replicate a (A (h - 1)) ++ List.replicate d (D (h / 2 + 1)) ++ List.replicate e (eComp h)

theorem comp_of_coxeter {c : RootComp} (hv : compValid c) {h : ℕ} (hc : c.coxeter = h) :
    c = A (h - 1) ∨ c = D (h / 2 + 1) ∨ c = eComp h := by
  cases c with
  | A n => left; simp only [coxeter] at hc; subst hc; rfl
  | D n =>
    right; left
    simp only [coxeter] at hc
    simp only [compValid] at hv
    congr 1
    omega
  | E6 => right; right; simp only [coxeter] at hc; subst hc; rfl
  | E7 => right; right; simp only [coxeter] at hc; subst hc; rfl
  | E8 => right; right; simp only [coxeter] at hc; subst hc; rfl

theorem perm_cand {cs : List RootComp} {h : ℕ} (hv : ∀ c ∈ cs, compValid c) (hh : ∀ c ∈ cs, c.coxeter = h) :
    cs.Perm (cand h (cs.count (A (h - 1))) (cs.count (D (h / 2 + 1))) (cs.count (eComp h))) := by
  have hE : ∀ x, eComp h ≠ A x ∧ eComp h ≠ D x := fun x => by
    unfold eComp; split_ifs <;> exact ⟨nofun, nofun⟩
  have e1 := (hE (h - 1)).1
  have e2 := (hE (h / 2 + 1)).2
  have e3 : D (h / 2 + 1) ≠ A (h - 1) := nofun
  refine List.perm_iff_count.2 fun x => ?_
  simp only [cand, List.count_append, List.count_replicate]
  by_cases h1 : x = A (h - 1)
  · subst h1
    simp [e1, e3]
  by_cases h2 : x = D (h / 2 + 1)
  · subst h2
    simp [e2]
  by_cases h3 : x = eComp h
  · subst h3
    simp [Ne.symm e1, Ne.symm e2]
  · rw [List.count_eq_zero.2 fun hx => by
      rcases comp_of_coxeter (hv x hx) (hh x hx) with h' | h' | h' <;> contradiction]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- The admissible numbers of copies, and the kernel's check. -/
def CandOk (h a d e : ℕ) : Prop :=
  ((cand h a d e).map rank).sum = 24 ∧ (a = 0 ∨ 2 ≤ h) ∧ (d = 0 ∨ (h % 2 = 0 ∧ 6 ≤ h)) ∧
    (e = 0 ∨ h = 12 ∨ h = 18 ∨ h = 30)

instance (h a d e : ℕ) : Decidable (CandOk h a d e) := by unfold CandOk; infer_instance

theorem rank_cand (h a d e : ℕ) :
    ((cand h a d e).map rank).sum = a * (h - 1) + d * (h / 2 + 1) + e * (eComp h).rank := by
  simp [cand, List.map_replicate, List.sum_replicate, rank, smul_eq_mul]
  ring

/-- The number of copies of `A_{h−1}` that the rank leaves. -/
def aOf (h d e : ℕ) : ℕ := if 2 ≤ h then (24 - d * (h / 2 + 1) - e * (eComp h).rank) / (h - 1) else 0

theorem a_eq {h a d e : ℕ} (hok : CandOk h a d e) : a = aOf h d e := by
  have hr := hok.1
  rw [rank_cand] at hr
  unfold aOf
  split_ifs with h2
  · have hpos : 0 < h - 1 := by omega
    have : 24 - d * (h / 2 + 1) - e * (eComp h).rank = a * (h - 1) := by omega
    rw [this, Nat.mul_div_cancel _ hpos]
  · rcases hok.2.1 with h0 | h0
    · exact h0
    · omega

theorem cand_table : ∀ h ∈ List.range 47, ∀ d ∈ List.range 7, ∀ e ∈ List.range 5, CandOk h (aOf h d e) d e →
    ∃ i : Fin 24, i ≠ 23 ∧ (cand h (aOf h d e) d e).isPerm (niemeier.get i).comps = true ∧
      ((cand h (aOf h d e) d e).map RootComp.roots).sum = 24 * h := by
  decide +kernel

theorem rank_pos {c : RootComp} (hv : compValid c) : 1 ≤ c.rank := by
  cases c <;> simp only [compValid, rank] at hv ⊢ <;> omega

theorem count_le_of_rank {cs : List RootComp} (x : RootComp) :
    cs.count x * x.rank ≤ (cs.map rank).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons]
    split_ifs with hc
    · simp only [beq_iff_eq] at hc
      subst hc
      rw [add_mul, one_mul]
      omega
    · rw [Nat.add_zero]
      omega

/-- **A root system of rank 24 with one Coxeter number `h` is the table's**, with `24 h` roots. -/
theorem coxeter_list (cs : List RootComp) (hv : ∀ c ∈ cs, compValid c) (h : ℕ) (hh : ∀ c ∈ cs, c.coxeter = h)
    (hr : (cs.map rank).sum = 24) :
    ∃ i : Fin 24, i ≠ 23 ∧ cs.Perm (niemeier.get i).comps ∧ (cs.map RootComp.roots).sum = 24 * h := by
  have hp := perm_cand hv hh
  set a := cs.count (A (h - 1))
  set d := cs.count (D (h / 2 + 1))
  set e := cs.count (eComp h)
  obtain ⟨c, hc⟩ : ∃ c, c ∈ cs := by
    rcases cs with _ | ⟨c, cs⟩
    · simp at hr
    · exact ⟨c, List.mem_cons_self⟩
  have hcr : c.rank ≤ 24 := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := rank) hc)
    omega
  have hh47 : h < 47 := by
    have := hh c hc
    cases c <;> simp_all [rank, coxeter] <;> omega
  have mem_of : ∀ x, 0 < cs.count x → x ∈ cs := fun x hx => List.count_pos_iff.1 hx
  have ha : a < 25 := by
    by_cases h0 : a = 0
    · omega
    · have h1 := rank_pos (hv _ (mem_of _ (Nat.pos_of_ne_zero h0)))
      have := count_le_of_rank (cs := cs) (A (h - 1))
      nlinarith
  have hd : d < 7 := by
    by_cases h0 : d = 0
    · omega
    · have h1 := hv _ (mem_of _ (Nat.pos_of_ne_zero h0))
      simp only [compValid] at h1
      have := count_le_of_rank (cs := cs) (D (h / 2 + 1))
      simp only [rank] at this
      nlinarith
  have he : e < 5 := by
    have h1 : 6 ≤ (eComp h).rank := by unfold eComp; split_ifs <;> simp [rank]
    have := count_le_of_rank (cs := cs) (eComp h)
    nlinarith
  have hok : CandOk h a d e := by
    refine ⟨by rw [← hp.map rank |>.sum_eq]; exact hr, ?_, ?_, ?_⟩
    · by_cases h0 : a = 0
      · exact Or.inl h0
      · have h1 := hv _ (mem_of _ (Nat.pos_of_ne_zero h0))
        simp only [compValid] at h1
        right; omega
    · by_cases h0 : d = 0
      · exact Or.inl h0
      · have hm := mem_of _ (Nat.pos_of_ne_zero h0)
        have h1 := hv _ hm
        have h2 := hh _ hm
        simp only [compValid, coxeter] at h1 h2
        right; omega
    · by_cases h0 : e = 0
      · exact Or.inl h0
      · have h2 := hh _ (mem_of _ (Nat.pos_of_ne_zero h0))
        right
        unfold eComp at h2
        split_ifs at h2 with h3 h4 <;> simp only [coxeter] at h2 <;> omega
  have haa := a_eq hok
  rw [haa] at hok hp
  obtain ⟨i, hi, hperm, hroots⟩ := cand_table h (List.mem_range.2 hh47) d (List.mem_range.2 hd) e
    (List.mem_range.2 he) hok
  exact ⟨i, hi, hp.trans (List.isPerm_iff.1 hperm), by rw [hp.map RootComp.roots |>.sum_eq]; exact hroots⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.comp_of_coxeter
#print axioms RH.NiemeierClasses.perm_cand
#print axioms RH.NiemeierClasses.rank_cand
#print axioms RH.NiemeierClasses.a_eq
#print axioms RH.NiemeierClasses.cand_table
#print axioms RH.NiemeierClasses.count_le_of_rank
#print axioms RH.NiemeierClasses.coxeter_list
