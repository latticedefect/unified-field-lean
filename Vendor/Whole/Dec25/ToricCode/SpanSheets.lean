import Vendor.Whole.Dec25.ToricCode.OddSheets
import Vendor.Whole.Dec25.ToricCode.TwistDeletion

/-!
# Surfaces that span two parallel lines of the lattice: they exist, they are connected, they have the area, and they are few

`bd A l` is the boundary modulo 2 of a set `A` of faces, a word on the links. For a pair of directions `q`, `pairWord q x R` is the word of two lines
that run round the torus in the second direction of `q`, one through `x` and one a distance `R` away in the first direction of `q`.

* **`exists_span`**: for any word `γ` on the links and any set `S` of faces, either signs on the links that no face of `S` sees change the sign of `γ`, or
  `S` contains a set of faces with boundary `γ` (the code's duality `perp_perp`).
* `exists_spanSheet_subset`: for the two lines that set can be taken connected (`pairWord_irr`: no part of it can end on one line alone).
* **`area_le_card`**: a set of faces with the two lines as boundary has at least `min R (L - R) · L` faces.
* **`sum_spanSheets_le`**: with a weight `ε` per face and `576 ε ≤ ½`, all the connected ones weigh at most `(576 ε)^{min R (L-R) · L}`.

It is `OddSheets.lean` with a boundary: there the sheets are closed. Used by name: `perp_perp`, `card_conn_through_le`, `cobd_step_fst`,
`cobd_step_snd`, `zmod_eq_of_step`, `exists_faceAt`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue Finset
open YangMills.Animals (Conn)
open YMCentre.Twist.ElectricRP (cobd)

variable {L : ℕ} [NeZero L]

theorem two_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

theorem two_eq_of_add : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

/-! ## The boundary -/

/-- The boundary modulo 2 of a set of faces. -/
def bd (A : Finset (Face L)) (l : Link L) : ZMod 2 := ∑ p, (meets p l : ZMod 2) * ind A p

/-- Pairing the boundary with signs on the links is pairing the set with what the signs do to its faces. -/
theorem sum_mul_bd (z : Link L → ZMod 2) (A : Finset (Face L)) :
    ∑ l, z l * bd A l = ∑ p ∈ A, ∑ l, (meets p l : ZMod 2) * z l := by
  rw [← sum_mul_ind]
  simp only [bd, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun l _ => by ring

theorem bd_sdiff {A K : Finset (Face L)} (h : K ⊆ A) (l : Link L) : bd (A \ K) l = bd A l - bd K l := by
  have hsub : ind (A \ K) = ind A - ind K := by
    funext q
    by_cases h1 : q ∈ K
    · simp [ind, h1, h h1]
    · simp [ind, h1]
  simp only [bd, hsub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- A part of `A` that contains every face of `A` sharing a link with it has, at each link, the boundary of `A` or none. -/
theorem bd_part {A K : Finset (Face L)} (hKA : K ⊆ A) (hK : ∀ q ∈ K, ∀ q' ∈ A, LinkAdj q q' → q' ∈ K) (l : Link L) :
    bd K l = bd A l ∨ bd K l = 0 := by
  by_cases h : ∃ q ∈ K, meets q l ≠ 0
  · left
    obtain ⟨q, hq, hl⟩ := h
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : meets p l = 0
    · simp [hp]
    · have : p ∈ K ↔ p ∈ A := ⟨fun h => hKA h, fun h => hK q hq p h ⟨l, hl, hp⟩⟩
      simp only [ind, this]
  · right
    push Not at h
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p ∈ K
    · simp [h p hp]
    · simp [ind, hp]

/-- **Duality with a boundary.** If no signs that every face of `S` ignores change the sign of `γ`, then `S` contains a set of faces with boundary `γ`. -/
theorem exists_span (γ : Link L → ZMod 2) (S : Finset (Face L))
    (h : ¬∃ z : Link L → ZMod 2, (∀ p ∈ S, ∑ l, (meets p l : ZMod 2) * z l = 0) ∧ ∑ l, γ l * z l = 1) : ∃ A ⊆ S, ∀ l, bd A l = γ l := by
  classical
  let D : Submodule (ZMod 2) (Link L → ZMod 2) :=
    { carrier := {y | ∃ a : Face L → ZMod 2, (∀ p, p ∉ S → a p = 0) ∧ ∀ l, y l = ∑ p, (meets p l : ZMod 2) * a p}
      zero_mem' := ⟨0, fun _ _ => rfl, fun l => by simp⟩
      add_mem' := by
        rintro x y ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
        exact ⟨a + b, fun p hp => by simp [ha p hp, hb p hp], fun l => by simp [ha' l, hb' l, mul_add, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro c x ⟨a, ha, ha'⟩
        exact ⟨c • a, fun p hp => by simp [ha p hp], fun l => by simp [ha' l, Finset.mul_sum, mul_left_comm]⟩ }
  have hD : γ ∈ D := by
    rw [← perp_perp D, mem_perp]
    intro z hz
    by_contra hne
    rw [mem_perp] at hz
    refine h ⟨z, fun p hp => ?_, ?_⟩
    · refine hz (fun l => (meets p l : ZMod 2)) ⟨Pi.single p 1, fun q hq => ?_, fun l => by simp [Pi.single_apply]⟩
      have : q ≠ p := fun e => hq (e ▸ hp)
      simp [this]
    · rw [Finset.sum_congr rfl fun l _ => mul_comm (γ l) (z l)]
      exact (two_cases _).resolve_left hne
  obtain ⟨a, ha, ha'⟩ := hD
  have hind : ind (univ.filter fun p => a p ≠ 0) = a := by
    funext p
    rcases two_cases (a p) with h0 | h0 <;> simp [ind, h0]
  refine ⟨univ.filter fun p => a p ≠ 0, fun p hp => ?_, fun l => ?_⟩
  · by_contra hn
    exact (Finset.mem_filter.1 hp).2 (ha p hn)
  · rw [bd, hind, ← ha' l]

open Classical in
/-- The connected sets of faces with boundary `γ`. -/
def spanSheets (γ : Link L → ZMod 2) : Finset (Finset (Face L)) := univ.filter fun A => Conn LinkAdj A ∧ ∀ l, bd A l = γ l

theorem mem_spanSheets {γ : Link L → ZMod 2} {A : Finset (Face L)} : A ∈ spanSheets γ ↔ Conn LinkAdj A ∧ ∀ l, bd A l = γ l := by
  simp [spanSheets]

/-- For a word no part of which is a boundary by itself, the spanning set can be taken connected. -/
theorem exists_spanSheet_subset (γ : Link L → ZMod 2)
    (hirr : ∀ K : Finset (Face L), (∀ l, γ l = 0 → bd K l = 0) → (∀ l, bd K l = 0) ∨ ∀ l, bd K l = γ l) (S : Finset (Face L))
    (h : ¬∃ z : Link L → ZMod 2, (∀ p ∈ S, ∑ l, (meets p l : ZMod 2) * z l = 0) ∧ ∑ l, γ l * z l = 1) : ∃ A ∈ spanSheets γ, A ⊆ S := by
  classical
  obtain ⟨A₀, hA₀S, hA₀⟩ := exists_span γ S h
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (S.powerset.filter fun A => ∀ l, bd A l = γ l) Finset.card
    ⟨A₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hA₀S, hA₀⟩⟩
  obtain ⟨hAS, hAb⟩ := Finset.mem_filter.1 hA
  rw [Finset.mem_powerset] at hAS
  refine ⟨A, mem_spanSheets.2 ⟨fun p hp p' hp' => ?_, hAb⟩, hAS⟩
  set K := A.filter fun q => Relation.ReflTransGen (fun a b => LinkAdj a b ∧ a ∈ A ∧ b ∈ A) p q with hK
  have hKA : K ⊆ A := Finset.filter_subset _ _
  have hpK : p ∈ K := Finset.mem_filter.2 ⟨hp, Relation.ReflTransGen.refl⟩
  have hpart := bd_part hKA fun q hq q' hq' hadj => Finset.mem_filter.2 ⟨hq', (Finset.mem_filter.1 hq).2.tail ⟨hadj, hKA hq, hq'⟩⟩
  rcases hirr K fun l hl => (hpart l).elim (fun e => e.trans ((hAb l).trans hl)) id with h0 | h1
  · have := hmin (A \ K) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.sdiff_subset.trans hAS),
      fun l => by rw [bd_sdiff hKA, h0 l, sub_zero, hAb l]⟩)
    have hlt : (A \ K).card < A.card := Finset.card_lt_card ⟨Finset.sdiff_subset, fun hs => (Finset.mem_sdiff.1 (hs hp)).2 hpK⟩
    omega
  · have := hmin K (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hKA.trans hAS), h1⟩)
    have hKe : K = A := Finset.eq_of_subset_of_card_le hKA this
    exact (Finset.mem_filter.1 (hKe ▸ hp' : p' ∈ K)).2

/-! ## What a boundary has to satisfy -/

/-- At every site the boundary has an even number of ends. -/
theorem bd_vertex (K : Finset (Face L)) (v : LatticeSite L) : ∑ i, bd K (v, i) + ∑ i, bd K (back v i, i) = 0 := by
  let z : Link L → ZMod 2 := fun l => (if l.1 = v then 1 else 0) + if latticeShift l.1 l.2 = v then 1 else 0
  have h0 : ∑ l, z l * bd K l = 0 := by
    rw [sum_mul_bd]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← cobd_eq_sum_meets]
    simp only [cobd, z]
    rw [shift_comm p.1 p.2.1.2 p.2.1.1]
    have : ∀ a b c d : ZMod 2, a + b + (b + c) + (d + c) + (a + d) = 0 := by decide
    exact this _ _ _ _
  have h1 : ∑ l : Link L, (if l.1 = v then (1 : ZMod 2) else 0) * bd K l = ∑ i, bd K (v, i) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have h2 : ∑ l : Link L, (if latticeShift l.1 l.2 = v then (1 : ZMod 2) else 0) * bd K l = ∑ i, bd K (back v i, i) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (back v i)]
    · simp [(shift_eq_iff v (back v i) i).2 rfl]
    · intro x _ hx
      have : latticeShift x i ≠ v := fun e => hx (by rw [← e, back_shift])
      simp [this]
    · simp
  simp only [z, add_mul, Finset.sum_add_distrib] at h0
  rwa [h1, h2] at h0

/-- A boundary that uses only links in the direction `ν` is constant along the lines in that direction. -/
theorem bd_line (K : Finset (Face L)) (ν : Fin 4) (h : ∀ l : Link L, l.2 ≠ ν → bd K l = 0) {x y : LatticeSite L} (hxy : ∀ i, i ≠ ν → y i = x i) :
    bd K (y, ν) = bd K (x, ν) := by
  have step : ∀ v : LatticeSite L, bd K (v, ν) = bd K (latticeShift v ν, ν) := fun v => by
    have h1 := bd_vertex K (latticeShift v ν)
    rw [Finset.sum_eq_single ν (fun i _ hi => h _ hi) (by simp), Finset.sum_eq_single ν (fun i _ hi => h _ hi) (by simp), back_shift] at h1
    exact (two_eq_of_add _ _ h1).symm
  have e : ∀ t : ZMod L, latticeShift (Function.update x ν t) ν = Function.update x ν (t + 1) := fun t => by
    funext i
    by_cases hi : i = ν
    · subst hi; simp [shift_apply]
    · simp [shift_apply, hi]
  have h2 := zmod_eq_of_step (f := fun t => bd K (Function.update x ν t, ν)) (fun t => by rw [step, e]) (y ν) (x ν)
  have e1 : Function.update x ν (y ν) = y := by
    funext i
    by_cases hi : i = ν
    · subst hi; simp
    · simp [hi, hxy i hi]
  simpa [e1] using h2

/-- A boundary crosses every slice an even number of times. -/
theorem bd_slice (K : Finset (Face L)) (ν : Fin 4) (b : ZMod L) : ∑ y : LatticeSite L, (if y ν = b then bd K (y, ν) else 0) = 0 := by
  let z : Link L → ZMod 2 := fun l => if l.2 = ν ∧ l.1 ν = b then 1 else 0
  have h0 : ∑ l, z l * bd K l = 0 := by
    rw [sum_mul_bd]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← cobd_eq_sum_meets]
    obtain ⟨x, ⟨⟨m, n⟩, h⟩⟩ := p
    have h' : m < n := h
    simp only [cobd, z, shift_apply]
    by_cases hm : m = ν
    · subst hm
      simp [h'.ne, h'.ne', CharTwo.add_self_eq_zero]
    · by_cases hn : n = ν
      · subst hn
        simp [h'.ne, h'.ne', CharTwo.add_self_eq_zero]
      · simp [hm, hn]
  rw [Fintype.sum_prod_type] at h0
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single ν (fun i _ hi => by simp [z, hi]) (by simp)]
  by_cases hy : y ν = b <;> simp [z, hy]

/-! ## Two lines -/

/-- The line through `x` in the direction `ν`, as a word on the links. -/
def lineWord (ν : Fin 4) (x : LatticeSite L) (l : Link L) : ZMod 2 := if l.2 = ν ∧ ∀ i, i ≠ ν → l.1 i = x i then 1 else 0

/-- The site a distance `R` from `x` in the first direction of `q`. -/
def far (q : Pair) (x : LatticeSite L) (R : ℕ) : LatticeSite L := Function.update x q.1.1 (x q.1.1 + (R : ZMod L))

/-- Two lines in the second direction of `q`, a distance `R` apart in the first. -/
def pairWord (q : Pair) (x : LatticeSite L) (R : ℕ) (l : Link L) : ZMod 2 := lineWord q.1.2 x l + lineWord q.1.2 (far q x R) l

omit [NeZero L] in
theorem pairWord_off {q : Pair} {x : LatticeSite L} {R : ℕ} {l : Link L} (h : l.2 ≠ q.1.2) : pairWord q x R l = 0 := by
  simp [pairWord, lineWord, h]

omit [NeZero L] in
theorem cast_ne_zero {R : ℕ} (h0 : 0 < R) (hL : R < L) : (R : ZMod L) ≠ 0 := fun h =>
  absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)

/-- **No part of two lines is a boundary by itself.** -/
theorem pairWord_irr (q : Pair) (x : LatticeSite L) {R : ℕ} (h0 : 0 < R) (hL : R < L) (K : Finset (Face L))
    (hK : ∀ l, pairWord q x R l = 0 → bd K l = 0) : (∀ l, bd K l = 0) ∨ ∀ l, bd K l = pairWord q x R l := by
  have hne : q.1.1 ≠ q.1.2 := q.2.ne
  have hoff : ∀ l : Link L, l.2 ≠ q.1.2 → bd K l = 0 := fun l hl => hK l (pairWord_off hl)
  set x' := far q x R with hx'
  have hμ : x' q.1.1 ≠ x q.1.1 := by simp [hx', far, cast_ne_zero h0 hL]
  have hν : x' q.1.2 = x q.1.2 := by simp [hx', far, hne.symm]
  have hxx : x ≠ x' := fun e => hμ (by rw [← e])
  have hnot : ∀ y : LatticeSite L, (∀ i, i ≠ q.1.2 → y i = x i) → ¬∀ i, i ≠ q.1.2 → y i = x' i := fun y h1 h2 =>
    hμ ((h2 _ hne).symm.trans (h1 _ hne))
  -- off the two lines there is nothing
  have hout : ∀ y : LatticeSite L, ¬(∀ i, i ≠ q.1.2 → y i = x i) → ¬(∀ i, i ≠ q.1.2 → y i = x' i) → bd K (y, q.1.2) = 0 := fun y h1 h2 =>
    hK _ (by simp only [pairWord, lineWord]; rw [if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.2), add_zero])
  have hslice := bd_slice K q.1.2 (x q.1.2)
  rw [Finset.sum_eq_add x x' hxx (fun y _ hy => ?_) (by simp) (by simp)] at hslice
  · rw [if_pos rfl, if_pos hν] at hslice
    have hab := two_eq_of_add _ _ hslice
    rcases two_cases (bd K (x, q.1.2)) with ha | ha
    · left
      rintro ⟨y, i⟩
      by_cases hi : i = q.1.2
      · subst hi
        by_cases h1 : ∀ i, i ≠ q.1.2 → y i = x i
        · rw [bd_line K _ hoff h1, ha]
        · by_cases h2 : ∀ i, i ≠ q.1.2 → y i = x' i
          · rw [bd_line K _ hoff h2, ← hab, ha]
          · exact hout y h1 h2
      · exact hoff _ hi
    · right
      rintro ⟨y, i⟩
      by_cases hi : i = q.1.2
      · subst hi
        by_cases h1 : ∀ i, i ≠ q.1.2 → y i = x i
        · rw [bd_line K _ hoff h1, ha]
          simp only [pairWord, lineWord]
          rw [if_pos ⟨trivial, h1⟩, if_neg (fun h => hnot y h1 h.2), add_zero]
        · by_cases h2 : ∀ i, i ≠ q.1.2 → y i = x' i
          · rw [bd_line K _ hoff h2, ← hab, ha]
            simp only [pairWord, lineWord]
            rw [if_neg (fun h => h1 h.2), if_pos ⟨trivial, h2⟩, zero_add]
          · rw [hout y h1 h2]
            simp only [pairWord, lineWord]
            rw [if_neg (fun h => h1 h.2), if_neg (fun h => h2 h.2), add_zero]
      · rw [hoff _ hi, pairWord_off hi]
  · by_cases hb : y q.1.2 = x q.1.2
    · rw [if_pos hb]
      refine hout y (fun h => hy.1 (funext fun i => ?_)) fun h => hy.2 (funext fun i => ?_)
      · by_cases hi : i = q.1.2
        · rw [hi, hb]
        · exact h i hi
      · by_cases hi : i = q.1.2
        · rw [hi, hb, hν]
        · exact h i hi
    · rw [if_neg hb]

/-! ## The area -/

/-- A line crosses the links of `cobd_step_fst` once, if it is at that place. -/
theorem sum_line (q : Pair) (x : LatticeSite L) (a b : ZMod L) :
    ∑ l : Link L, (if l.2 = q.1.2 ∧ l.1 q.1.1 = a ∧ l.1 q.1.2 = b then (1 : ZMod 2) else 0) * lineWord q.1.2 x l = if x q.1.1 = a then 1 else 0 := by
  have hne : q.1.1 ≠ q.1.2 := q.2.ne
  rw [Finset.sum_eq_single (Function.update x q.1.2 b, q.1.2)]
  · have e : ∀ i, i ≠ q.1.2 → Function.update x q.1.2 b i = x i := fun i hi => Function.update_of_ne hi _ _
    simp only [lineWord, true_and, Function.update_self, and_true, e _ hne]
    rw [if_pos e, mul_one]
  · rintro ⟨y, i⟩ _ hy
    simp only [lineWord]
    by_cases h1 : i = q.1.2 ∧ y q.1.1 = a ∧ y q.1.2 = b
    · by_cases h2 : i = q.1.2 ∧ ∀ j, j ≠ q.1.2 → y j = x j
      · refine absurd (Prod.ext (funext fun j => ?_) h1.1) hy
        by_cases hj : j = q.1.2
        · subst hj; simp [h1.2.2]
        · simp [hj, h2.2 j hj]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · simp

/-- **A surface that spans the two lines has the area between them**, on one side of the torus or the other. -/
theorem area_le_card (q : Pair) (x : LatticeSite L) {R : ℕ} (hL : R < L) {A : Finset (Face L)}
    (hA : ∀ l, bd A l = pairWord q x R l) : min R (L - R) * L ≤ A.card := by
  classical
  have hne : q.1.1 ≠ q.1.2 := q.2.ne
  set N : ZMod L → ZMod L → ZMod 2 := fun a b => ∑ p ∈ A, planeSeam q a b p with hN
  have hsnd : ∀ a b, N a b = N a (b + 1) := fun a b => by
    have h := sum_mul_bd (fun l : Link L => if l.2 = q.1.1 ∧ l.1 q.1.1 = a ∧ l.1 q.1.2 = b + 1 then (1 : ZMod 2) else 0) A
    have e1 : ∑ p ∈ A, ∑ l : Link L, (meets p l : ZMod 2) * (if l.2 = q.1.1 ∧ l.1 q.1.1 = a ∧ l.1 q.1.2 = b + 1 then (1 : ZMod 2) else 0) =
        N a b - N a (b + 1) := by
      simp only [hN]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [← cobd_eq_sum_meets]; exact cobd_step_snd q a b p
    have e2 : ∑ l : Link L, (if l.2 = q.1.1 ∧ l.1 q.1.1 = a ∧ l.1 q.1.2 = b + 1 then (1 : ZMod 2) else 0) * bd A l = 0 :=
      Finset.sum_eq_zero fun l _ => by
        by_cases hl : l.2 = q.1.1
        · rw [hA, pairWord_off (by rw [hl]; exact hne), mul_zero]
        · rw [if_neg (fun h => hl h.1), zero_mul]
    exact sub_eq_zero.1 (e1.symm.trans (h.symm.trans e2))
  have hfst : ∀ a b, N a b - N (a + 1) b = (if x q.1.1 = a + 1 then 1 else 0) + if x q.1.1 + (R : ZMod L) = a + 1 then 1 else 0 := fun a b => by
    have h := sum_mul_bd (fun l : Link L => if l.2 = q.1.2 ∧ l.1 q.1.1 = a + 1 ∧ l.1 q.1.2 = b then (1 : ZMod 2) else 0) A
    have e1 : ∑ p ∈ A, ∑ l : Link L, (meets p l : ZMod 2) * (if l.2 = q.1.2 ∧ l.1 q.1.1 = a + 1 ∧ l.1 q.1.2 = b then (1 : ZMod 2) else 0) =
        N a b - N (a + 1) b := by
      simp only [hN]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [← cobd_eq_sum_meets]; exact cobd_step_fst q a b p
    rw [← e1, ← h]
    simp only [hA, pairWord, mul_add, Finset.sum_add_distrib, sum_line]
    simp [far]
  -- the flux through the places between the lines, and beyond them
  have hcast : ∀ {s t : ℕ}, s < L → t < L → (x q.1.1 + (s : ZMod L) = x q.1.1 + (t : ZMod L) ↔ s = t) := fun {s t} hs ht => by
    rw [add_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]
  have hstep : ∀ (t : ℕ) (b : ZMod L), t + 1 < L → N (x q.1.1 + ((t + 1 : ℕ) : ZMod L)) b = N (x q.1.1 + (t : ZMod L)) b + if R = t + 1 then 1 else 0 :=
    fun t b ht => by
      have h := hfst (x q.1.1 + (t : ZMod L)) b
      have e : x q.1.1 + (t : ZMod L) + 1 = x q.1.1 + ((t + 1 : ℕ) : ZMod L) := by push_cast; ring
      have e0 : ¬(x q.1.1 = x q.1.1 + ((t + 1 : ℕ) : ZMod L)) := fun h => by
        have := (hcast (s := 0) (t := t + 1) (by omega) ht).1 (by simpa using h)
        omega
      rw [e, if_neg e0, zero_add] at h
      simp only [hcast hL ht] at h
      rw [← h]
      have : ∀ u v : ZMod 2, u = v + (v - u) := by decide
      exact this _ _
  have hplace : ∀ (a b b' : ZMod L), N a b = N a b' := fun a b b' => zmod_eq_of_step (f := fun b => N a b) (hsnd a) b b'
  have hin : ∀ t : ℕ, t < R → ∀ b, N (x q.1.1 + (t : ZMod L)) b = N (x q.1.1) 0 := fun t => by
    induction t with
    | zero => intro _ b; simpa using hplace (x q.1.1) b 0
    | succ t ih =>
      intro ht b
      rw [hstep t b (by omega), if_neg (by omega), add_zero]
      exact ih (by omega) b
  have hbeyond : ∀ t : ℕ, R ≤ t → t < L → 0 < R → ∀ b, N (x q.1.1 + (t : ZMod L)) b = N (x q.1.1) 0 + 1 := fun t => by
    induction t with
    | zero => intro h1 _ h3; omega
    | succ t ih =>
      intro h1 h2 h3 b
      rw [hstep t b h2]
      by_cases hR : R = t + 1
      · rw [if_pos hR, hin t (by omega) b]
      · rw [if_neg hR, add_zero]
        exact ih (by omega) (by omega) h3 b
  -- places with odd flux are covered
  have hcover : ∀ T : Finset ℕ, (∀ t ∈ T, t < L) → (∀ t ∈ T, ∀ b, N (x q.1.1 + (t : ZMod L)) b = 1) → T.card * L ≤ A.card := fun T hT hT1 => by
    have hex : ∀ s ∈ T ×ˢ (univ : Finset (ZMod L)), ∃ p ∈ A, p.1 q.1.1 = x q.1.1 + (s.1 : ZMod L) ∧ p.1 q.1.2 = s.2 := fun s hs => by
      have h1 : ∑ p ∈ A, planeSeam q (x q.1.1 + (s.1 : ZMod L)) s.2 p = 1 := hT1 s.1 (Finset.mem_product.1 hs).1 s.2
      obtain ⟨p, hp, hp1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero)
      have h2 : p.2 = q ∧ p.1 q.1.1 = x q.1.1 + (s.1 : ZMod L) ∧ p.1 q.1.2 = s.2 := by
        by_contra hn
        exact hp1 (if_neg hn)
      exact ⟨p, hp, h2.2⟩
    have : Nonempty (Face L) := ⟨(x, q)⟩
    choose! g hg using hex
    have h1 := Finset.card_le_card_of_injOn (s := T ×ˢ (univ : Finset (ZMod L))) (t := A) g (fun s hs => (hg s hs).1) fun s hs s' hs' e => by
      have h1 := (hg s hs).2
      have h2 := (hg s' hs').2
      rw [e] at h1
      refine Prod.ext ((hcast (hT _ (Finset.mem_product.1 hs).1) (hT _ (Finset.mem_product.1 hs').1)).1 (h1.1.symm.trans h2.1)) (h1.2.symm.trans h2.2)
    rwa [Finset.card_product, Finset.card_univ, ZMod.card] at h1
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR; simp
  rcases two_cases (N (x q.1.1) 0) with h | h
  · have h1 := hcover (Finset.Ico R L) (fun t ht => (Finset.mem_Ico.1 ht).2) fun t ht b => by
      rw [hbeyond t (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2 hR b, h, zero_add]
    rw [Nat.card_Ico] at h1
    exact (Nat.mul_le_mul_right L (min_le_right _ _)).trans h1
  · have h1 := hcover (Finset.range R) (fun t ht => (Finset.mem_range.1 ht).trans hL) fun t ht b => by
      rw [hin t (Finset.mem_range.1 ht) b, h]
    rw [Finset.card_range] at h1
    exact (Nat.mul_le_mul_right L (min_le_left _ _)).trans h1

/-! ## The count -/

/-- Six faces meet a link, so at most `6 · 576^{n-1}` connected surfaces with `n` faces span the two lines. -/
theorem card_spanSheets_le (q : Pair) (x : LatticeSite L) {R : ℕ} (h0 : 0 < R) (hL : R < L) (n : ℕ) :
    ((spanSheets (pairWord q x R)).filter fun A => A.card = n).card ≤ 6 * sheetBase ^ (n - 1) := by
  classical
  let T : Finset (Face L) := univ.image fun i : Fin 3 × Bool => faceAt (x, q.1.2) i.1 i.2
  have hT : T.card ≤ 6 := Finset.card_image_le.trans (by simp)
  refine (card_conn_through_le _ T (fun A hA => ?_) n).trans (Nat.mul_le_mul_right _ hT)
  obtain ⟨h1, h2⟩ := mem_spanSheets.1 hA
  refine ⟨h1, ?_⟩
  have hne : q.1.1 ≠ q.1.2 := q.2.ne
  have h3 : bd A (x, q.1.2) ≠ 0 := by
    rw [h2]
    simp only [pairWord, lineWord]
    rw [if_pos (by simp), if_neg fun h => cast_ne_zero h0 hL (by simpa [far] using h.2 _ hne)]
    simp
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  have hpA : p ∈ A := by
    by_contra hn
    exact hp (by simp [ind, hn])
  have hm : meets p (x, q.1.2) ≠ 0 := fun h => hp (by simp [h])
  obtain ⟨k, b, hkb⟩ := exists_faceAt hm
  exact ⟨p, Finset.mem_image.2 ⟨(k, b), Finset.mem_univ _, hkb⟩, hpA⟩

/-- `sum_pow_card_le` with any least size `m ≥ 1` in place of `L²`. -/
theorem sum_pow_card_ge_le {F : Finset (Finset (Face L))} {N m : ℕ} (hm : 1 ≤ m) (hsize : ∀ A ∈ F, m ≤ A.card)
    (hcount : ∀ n, (F.filter fun A => A.card = n).card ≤ N * sheetBase ^ (n - 1)) {ε : ℝ} (h0 : 0 ≤ ε) (h : (sheetBase : ℝ) * ε ≤ 1 / 2) :
    ∑ A ∈ F, ε ^ A.card ≤ (N : ℝ) / 288 * ((sheetBase : ℝ) * ε) ^ m := by
  classical
  set r : ℝ := (sheetBase : ℝ) * ε with hr
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) h0
  have hmaps : ∀ A ∈ F, A.card ∈ Finset.Ico m (6 * L ^ 4 + 1) := fun A hA =>
    Finset.mem_Ico.2 ⟨hsize A hA, Nat.lt_succ_of_le (card_face (L := L) ▸ Finset.card_le_univ A)⟩
  have hterm : ∀ n ∈ Finset.Ico m (6 * L ^ 4 + 1), ∑ A ∈ F.filter (fun A => A.card = n), ε ^ A.card ≤ (N : ℝ) / 576 * r ^ n := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := (Finset.mem_Ico.1 hn).1; omega⟩
    rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2], Finset.sum_const, nsmul_eq_mul]
    have hc : ((F.filter fun A => A.card = j + 1).card : ℝ) ≤ (N : ℝ) * (sheetBase : ℝ) ^ j := by exact_mod_cast hcount (j + 1)
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg h0 _)).trans (le_of_eq ?_)
    rw [hr, mul_pow, pow_succ (sheetBase : ℝ) j, show (sheetBase : ℝ) = 576 by norm_num [sheetBase]]
    ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hg : ∑ n ∈ Finset.Ico m (6 * L ^ 4 + 1), r ^ n ≤ 2 * r ^ m := by
    refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hr0 m]
  calc (N : ℝ) / 576 * ∑ n ∈ Finset.Ico m (6 * L ^ 4 + 1), r ^ n ≤ (N : ℝ) / 576 * (2 * r ^ m) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (N : ℝ) / 288 * r ^ m := by ring

/-- **All the connected surfaces that span the two lines, against a small weight per face.** -/
theorem sum_spanSheets_le (q : Pair) (x : LatticeSite L) {R : ℕ} (h0 : 0 < R) (hL : R < L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (sheetBase : ℝ) * ε ≤ 1 / 2) : ∑ A ∈ spanSheets (pairWord q x R), ε ^ A.card ≤ ((sheetBase : ℝ) * ε) ^ (min R (L - R) * L) := by
  have hm : 1 ≤ min R (L - R) * L := Nat.mul_pos (lt_min h0 (by omega)) (by omega)
  refine (sum_pow_card_ge_le hm (fun A hA => area_le_card q x hL (mem_spanSheets.1 hA).2) (card_spanSheets_le q x h0 hL) hε h).trans ?_
  have hr : 0 ≤ ((sheetBase : ℝ) * ε) ^ (min R (L - R) * L) := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) _
  push_cast
  linarith

end RH.ToricCode

#print axioms RH.ToricCode.exists_span
#print axioms RH.ToricCode.pairWord_irr
#print axioms RH.ToricCode.area_le_card
#print axioms RH.ToricCode.sum_spanSheets_le
