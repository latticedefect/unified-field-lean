import Vendor.Whole.Dec29.GapStrip.Lattice

/-!
# The plaquettes of a four-dimensional torus

Sites `X`, an abelian group with four steps `e μ`; the box `t × a × b × c` with its sides at least three is one (`Torus.lean` is stated for any). Links `X × Fin 4`, plaquettes `X × Pl`, `lkS` and `trS` as in `GapStrip/Lattice.lean`.

* `Tor X e T`: small combinations of the steps vanish only trivially, the steps generate, and `T` is the period in time.
* `eP p : Fin 4 → X × Fin 4`: the four links of a plaquette in the order of its holonomy, all different (`eP_injective`).
* **`one_plaquette`**: two different links lie in at most one common plaquette.
* `far a b`: the distance of the sites of two links, the least `n` with every coordinate within `n`. `far_step`: links of one plaquette are at most one apart. **`card_far`**: at most `4 (2R + 1)⁴` links lie within `R`.
* `far_time`: two links `m` steps apart in time are at distance `≥ min m (T − m)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

noncomputable section

namespace RH.GapToStrip

open StatementsV3 Finset RH.GapStrip RH.OneBox

/-- The site of the slot `k`, in steps. -/
def off (pl : Pl) (k : Fin 4) (r : Fin 4) : ℤ := if k = 1 then (if r = pl.1.1 then 1 else 0) else if k = 2 then (if r = pl.1.2 then 1 else 0) else 0

/-- The direction of the slot `k`. -/
def dirP (pl : Pl) (k : Fin 4) : Fin 4 := if k = 0 ∨ k = 2 then pl.1.1 else pl.1.2

theorem off_diff (pl : Pl) (k m : Fin 4) (r : Fin 4) : |off pl m r - off pl k r| ≤ 1 := by
  unfold off; split_ifs <;> simp

theorem slot_inj : ∀ (pl : Pl) (k m : Fin 4), dirP pl k = dirP pl m → (∀ r, off pl k r = off pl m r) → k = m := by decide +kernel

theorem slot_unique : ∀ (pl pl' : Pl) (k m k' m' : Fin 4), k ≠ m → dirP pl k = dirP pl' k' → dirP pl m = dirP pl' m' → (∀ r, off pl m r - off pl k r = off pl' m' r - off pl' k' r) → pl = pl' ∧ k = k' := by decide +kernel

/-- A torus with four steps, of period `T` in time. -/
structure Tor (X : Type) [AddCommGroup X] (e : Fin 4 → X) (T : ℕ) : Prop where
  indep : ∀ c : Fin 4 → ℤ, (∀ μ, |c μ| ≤ 2) → ∑ μ, c μ • e μ = 0 → c = 0
  gen : ∀ x : X, ∃ c : Fin 4 → ℤ, x = ∑ μ, c μ • e μ
  per : ∀ c : Fin 4 → ℤ, ∑ μ, c μ • e μ = 0 → (T : ℤ) ∣ c 0

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T : ℕ}

/-- The steps. -/
def shA (e : Fin 4 → X) (μ : Fin 4) (x : X) : X := x + e μ

theorem shA_injective (μ : Fin 4) : Function.Injective (shA e μ) := fun _ _ h => add_right_cancel h

/-- The links of a plaquette, in the order of the holonomy. -/
def eP (e : Fin 4 → X) (p : X × Pl) (k : Fin 4) : X × Fin 4 := (p.1 + ∑ r, off p.2 k r • e r, dirP p.2 k)

theorem eP_eq (p : X × Pl) : eP e p 0 = (p.1, p.2.1.1) ∧ eP e p 1 = (shA e p.2.1.1 p.1, p.2.1.2) ∧ eP e p 2 = (shA e p.2.1.2 p.1, p.2.1.1) ∧ eP e p 3 = (p.1, p.2.1.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eP, off, dirP, shA]

theorem lk_eP (p : X × Pl) : lkS (shA e) p = univ.image (eP e p) := by
  obtain ⟨h0, h1, h2, h3⟩ := eP_eq (e := e) p
  ext i
  simp only [lkS, mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact mem_image.2 ⟨0, mem_univ _, h0.trans h.symm⟩
    · exact mem_image.2 ⟨1, mem_univ _, h1.trans h.symm⟩
    · exact mem_image.2 ⟨2, mem_univ _, h2.trans h.symm⟩
    · exact mem_image.2 ⟨3, mem_univ _, h3.trans h.symm⟩
  · intro h
    obtain ⟨k, -, rfl⟩ := mem_image.1 h
    fin_cases k
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h3))

theorem mem_lk {p : X × Pl} {i : X × Fin 4} : i ∈ lkS (shA e) p ↔ ∃ k, eP e p k = i := by rw [lk_eP]; simp

section geometry

variable (hT : Tor X e T)
include hT

theorem steps_eq {c c' : Fin 4 → ℤ} (h1 : ∀ μ, |c μ| ≤ 1) (h2 : ∀ μ, |c' μ| ≤ 1) (h : ∑ μ, c μ • e μ = ∑ μ, c' μ • e μ) : c = c' := by
  have := hT.indep (fun μ => c μ - c' μ) (fun μ => (abs_sub _ _).trans (by linarith [h1 μ, h2 μ])) (by simp only [sub_smul]; rw [sum_sub_distrib, h, sub_self])
  exact funext fun μ => sub_eq_zero.1 (congrFun this μ)

omit [Fintype X] [DecidableEq X] hT in
theorem eP_diff (p : X × Pl) (k m : Fin 4) : (eP e p m).1 = (eP e p k).1 + ∑ r, (off p.2 m r - off p.2 k r) • e r := by
  simp only [eP, sub_smul]
  rw [sum_sub_distrib]; abel

theorem eP_injective (p : X × Pl) : Function.Injective (eP e p) := fun k m h => by
  have h1 := eP_diff (e := e) p k m
  rw [h, left_eq_add] at h1
  have h2 := steps_eq hT (c := fun r => off p.2 m r - off p.2 k r) (c' := 0) (fun r => off_diff p.2 k m r) (by simp) (by simpa using h1)
  exact slot_inj p.2 k m (congrArg Prod.snd h) fun r => (sub_eq_zero.1 (congrFun h2 r)).symm

/-- **Two links lie in at most one common plaquette.** -/
theorem one_plaquette {i j : X × Fin 4} (hij : i ≠ j) {p p' : X × Pl} (h1 : i ∈ lkS (shA e) p) (h2 : j ∈ lkS (shA e) p) (h1' : i ∈ lkS (shA e) p') (h2' : j ∈ lkS (shA e) p') : p = p' := by
  obtain ⟨k, rfl⟩ := mem_lk.1 h1
  obtain ⟨m, rfl⟩ := mem_lk.1 h2
  obtain ⟨k', hk'⟩ := mem_lk.1 h1'
  obtain ⟨m', hm'⟩ := mem_lk.1 h2'
  have hkm : k ≠ m := fun h => hij (h ▸ rfl)
  have d1 := eP_diff (e := e) p k m
  have d2 := eP_diff (e := e) p' k' m'
  rw [hk', hm', d1, add_right_inj] at d2
  have hs := steps_eq hT (fun r => off_diff p.2 k m r) (fun r => off_diff p'.2 k' m' r) d2
  obtain ⟨hpl, hk⟩ := slot_unique p.2 p'.2 k m k' m' hkm (congrArg Prod.snd hk').symm (congrArg Prod.snd hm').symm fun r => congrFun hs r
  refine Prod.ext ?_ hpl
  have := congrArg Prod.fst hk'
  simp only [eP, ← hpl, ← hk] at this
  exact (add_right_cancel this).symm

/-! ## Distance -/

omit [Fintype X] [DecidableEq X] hT in
theorem far_ex (x y : X) (h : ∃ c : Fin 4 → ℤ, y - x = ∑ μ, c μ • e μ) : ∃ n : ℕ, ∃ c : Fin 4 → ℤ, (∀ μ, |c μ| ≤ n) ∧ y = x + ∑ μ, c μ • e μ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨∑ μ, (c μ).natAbs, c, fun μ => ?_, by rw [← hc]; abel⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast single_le_sum (f := fun μ => (c μ).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ μ)

/-- The distance of two links: every coordinate of the sites within `n`. -/
def far (e : Fin 4 → X) (a b : X × Fin 4) : ℕ := sInf {n : ℕ | ∃ c : Fin 4 → ℤ, (∀ μ, |c μ| ≤ n) ∧ b.1 = a.1 + ∑ μ, c μ • e μ}

theorem far_spec (a b : X × Fin 4) : ∃ c : Fin 4 → ℤ, (∀ μ, |c μ| ≤ far e a b) ∧ b.1 = a.1 + ∑ μ, c μ • e μ :=
  Nat.sInf_mem (s := {n : ℕ | ∃ c : Fin 4 → ℤ, (∀ μ, |c μ| ≤ n) ∧ b.1 = a.1 + ∑ μ, c μ • e μ}) (far_ex _ _ (hT.gen _))

omit [Fintype X] [DecidableEq X] hT in
theorem far_le {a b : X × Fin 4} {n : ℕ} (c : Fin 4 → ℤ) (h : ∀ μ, |c μ| ≤ n) (hb : b.1 = a.1 + ∑ μ, c μ • e μ) : far e a b ≤ n := Nat.sInf_le ⟨c, h, hb⟩

omit [Fintype X] [DecidableEq X] hT in
theorem far_self (a : X × Fin 4) : far e a a = 0 := Nat.le_zero.1 (far_le 0 (by simp) (by simp))

theorem far_step (a : X × Fin 4) (p : X × Pl) {i j : X × Fin 4} (hi : i ∈ lkS (shA e) p) (hj : j ∈ lkS (shA e) p) : far e a i ≤ far e a j + 1 := by
  obtain ⟨k, rfl⟩ := mem_lk.1 hi
  obtain ⟨m, rfl⟩ := mem_lk.1 hj
  obtain ⟨c, h1, h2⟩ := far_spec hT a (eP e p m)
  refine far_le (fun μ => c μ + (off p.2 k μ - off p.2 m μ)) (fun μ => ?_) ?_
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (h1 μ) (off_diff p.2 m k μ))
  · rw [eP_diff p m k, h2]
    simp only [add_smul]
    rw [sum_add_distrib, add_assoc]

theorem far_one (p : X × Pl) {a j : X × Fin 4} (ha : a ∈ lkS (shA e) p) (hj : j ∈ lkS (shA e) p) : far e a j ≤ 1 := by
  have := far_step hT a p hj ha
  rwa [far_self] at this

/-- **The links within `R`.** -/
theorem card_far (a : X × Fin 4) (R : ℕ) : (univ.filter fun j => far e a j ≤ R).card ≤ 4 * (2 * R + 1) ^ 4 := by
  classical
  set S := (Fintype.piFinset fun _ : Fin 4 => Icc (-(R : ℤ)) R) ×ˢ (univ : Finset (Fin 4)) with hS
  have h1 : (univ.filter fun j => far e a j ≤ R) ⊆ S.image fun q => (a.1 + ∑ μ, q.1 μ • e μ, q.2) := fun j hj => by
    obtain ⟨c, h1, h2⟩ := far_spec hT a j
    have h3 : (far e a j : ℤ) ≤ R := by exact_mod_cast (mem_filter.1 hj).2
    refine mem_image.2 ⟨(c, j.2), mem_product.2 ⟨Fintype.mem_piFinset.2 fun μ => ?_, mem_univ _⟩, Prod.ext h2.symm rfl⟩
    have := abs_le.1 ((h1 μ).trans h3)
    exact mem_Icc.2 ⟨by linarith [this.1], this.2⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [hS, card_product, Fintype.card_piFinset, card_univ, Fintype.card_fin]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [this, mul_comm]

/-- **Links far apart in time are far apart.** -/
theorem far_time {a b : X × Fin 4} {m n : ℕ} (hb : b.1 = a.1 + (m : ℤ) • e 0) (h1 : n < m) (h2 : m + n < T) : n < far e a b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, c1, c2⟩ := far_spec hT a b
  rw [hb, add_right_inj] at c2
  have h3 : ∑ μ, (c μ - if μ = 0 then (m : ℤ) else 0) • e μ = 0 := by
    simp only [sub_smul]
    rw [sum_sub_distrib, ← c2]
    simp [Fin.sum_univ_four]
  obtain ⟨q, hq⟩ := hT.per _ h3
  simp only [if_true] at hq
  have h4 : |c 0| ≤ n := (c1 0).trans (by exact_mod_cast hcon)
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  have hT0 : (0 : ℤ) < T := by omega
  have h7 : c 0 - m < 0 := by omega
  have h8 : -(T : ℤ) < c 0 - m := by omega
  rw [hq] at h7 h8
  have q1 : q < 0 := by by_contra h; push Not at h; nlinarith
  have q2 : -1 < q := by by_contra h; push Not at h; nlinarith
  omega

end geometry

end RH.GapToStrip

end

#print axioms RH.GapToStrip.one_plaquette
#print axioms RH.GapToStrip.card_far
#print axioms RH.GapToStrip.far_time
