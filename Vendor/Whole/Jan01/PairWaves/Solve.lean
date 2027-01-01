import Vendor.Whole.Jan01.PairWaves.SolveOne

/-!
# The equation of the lattice, solved for every load that is kept

Tom, 2027-01-01: "Prove it". The curvature of the lengths on the 24 ways is a rule of 29 lengths (`RH.ThesisDirac.wayCurv`, Regge's). Given a load on the links, which field has it as its curvature?

* `pc`: a rule on the links that reaches 205 of them, with whole numbers over 256 that depend only on the scalar products of the two ways and the line between their middles. **`solveR`**, `solveC`: a load put through it.
* **`solved`**: for every load that is the same from both ends of a link and is kept, `Σ v t(x, v) = 0` at every site, the curvature of `solveR t` is `wide t`: 192 times the load itself, less 12 times its sum over the 24 ways, plus its sum over the 96 vectors of the next odd shell, all over 256. No other condition, and nothing about waves.
* **`wide_wave`**: on a wave with the numbers `K` that is multiplication by Cayley's cubic of `CellWaves.lean`. So **`256 · cayley = 192 − 12 S₁ + S₃`** (`cubic_is_shells`), with `S₁`, `S₃` the sums of the phases over the ways from a site to the 24 and to the 96: turned by `1 + i`, Hurwitz's quaternions of norm 1 and of norm 3.
* **`every_kept_load`**: so off the cubic every kept load that is a wave is the curvature of a field, `solveC t / cayley`.

**How.** One identity of whole numbers on one link (`one_link`), which the kernel checks; the signed permutations of the four axes carry it to all 24 ways. What is left over in it is a move of 62 sites, and a kept load does not feel a move.

**What it teaches.** The free waves are where the sum over the 24 and the sum over the 96 balance: Hecke's step at 3 against the units.

**Triviality check.** The rule was found by computer, as the one of least reach that commutes with the 1152 symmetries of the lattice; the proof does not use how.
**What it is not.** That it is the only rule: there are others of the same reach, which differ by moves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open RH.ThesisDirac RH.WaysJoins RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

attribute [local irreducible] siteL rowN rowF moveF

/-! ## 1. The identity, on a load -/

/-- The value of a list of links on a field. -/
def evL (t : V4 → V4 → ℝ) (x : V4) (L : List ((V4 × V4) × ℤ)) : ℝ := (L.map fun e => (e.2 : ℝ) * t (x + e.1.1) e.1.2).sum

theorem sum_flat {α : Type*} (L : List α) (f : α → List ℝ) : (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem link_fst (n : ℕ) (k : Fin 4) : (WaysJoins.link n).1 k = ((n / 9 ^ (k : ℕ) % 9 : ℕ) : ℤ) - 4 := by fin_cases k <;> rfl
theorem link_snd (n : ℕ) (k : Fin 4) : (WaysJoins.link n).2 k = ((n / 9 ^ ((k : ℕ) + 4) % 9 : ℕ) : ℤ) - 4 := by fin_cases k <;> rfl

/-- A term of the curvature as it stands in `itemL`. -/
def itemOf (e : (V4 × V4) × ℤ) : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) × ℤ :=
  let g : Fin 4 → ℕ × Bool × ℕ := fun i => ((perm4 e.1.2 i : ℕ), decide (sign4 e.1.2 i = -1), (e.1.1 i + 4).toNat)
  (g 0, g 1, g 2, g 3, 2 * e.2)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem item_table : (shortForm v0).map itemOf = itemL := by decide +kernel
theorem short_near : ∀ e ∈ shortForm v0, e.1.2 ∈ ways ∧ ∀ i, -1 ≤ e.1.1 i ∧ e.1.1 i ≤ 1 := by decide +kernel
unseal rowN in
theorem row_near : ∀ r ∈ rowN, ∀ i, (-3 ≤ (WaysJoins.link r.1).1 i ∧ (WaysJoins.link r.1).1 i ≤ 3) ∧ -1 ≤ (WaysJoins.link r.1).2 i ∧ (WaysJoins.link r.1).2 i ≤ 1 := by decide +kernel
unseal siteL in
theorem wide_near : ∀ e ∈ wideL, Small e.1 := by unfold Small; decide +kernel
unseal moveF in
theorem move_near : ∀ m ∈ moveF, ∀ i, -2 ≤ m.1 i ∧ m.1 i ≤ 2 := by decide +kernel
theorem ways_near : ∀ w ∈ ways, ∀ i, -1 ≤ w i ∧ w i ≤ 1 := by decide +kernel

theorem sign_or {w : V4} (hw : w ∈ ways) (i : Fin 4) : sign4 w i = 1 ∨ sign4 w i = -1 := by
  have h := (turn_table w hw).2.1 i
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h) with h | h
  exacts [Or.inl h, Or.inr h]

theorem code_turned {e : (V4 × V4) × ℤ} (he : e ∈ shortForm v0) {r : ℕ × ℤ} (hr : r ∈ rowN) :
    codeI (itemOf e).1 (itemOf e).2.1 (itemOf e).2.2.1 (itemOf e).2.2.2.1 r.1 = enc (e.1.1 + turnTo e.1.2 (WaysJoins.link r.1).1, turnTo e.1.2 (WaysJoins.link r.1).2) ∧
      Small (e.1.1 + turnTo e.1.2 (WaysJoins.link r.1).1, turnTo e.1.2 (WaysJoins.link r.1).2) := by
  obtain ⟨hw, hp⟩ := short_near e he
  have hr := row_near r hr
  have sg := sign_or hw
  have a : ∀ i, ((cI (decide (sign4 e.1.2 i = -1)) (e.1.1 i + 4).toNat (r.1 / 9 ^ (perm4 e.1.2 i : ℕ) % 9) : ℕ) : ℤ) = (e.1.1 + turnTo e.1.2 (WaysJoins.link r.1).1) i + 4 := fun i => by
    have h1 := (hr (perm4 e.1.2 i)).1
    rw [link_fst] at h1
    rw [Pi.add_apply, show turnTo e.1.2 (WaysJoins.link r.1).1 i = sign4 e.1.2 i * (WaysJoins.link r.1).1 (perm4 e.1.2 i) from rfl, link_fst]
    have := hp i
    generalize r.1 / 9 ^ (perm4 e.1.2 i : ℕ) % 9 = d at h1 ⊢
    rcases sg i with h | h <;> rw [h, cI]
    · rw [if_neg (by decide)]; omega
    · rw [if_pos (by decide)]; omega
  have b : ∀ i, ((cW (decide (sign4 e.1.2 i = -1)) (r.1 / 9 ^ ((perm4 e.1.2 i : ℕ) + 4) % 9) : ℕ) : ℤ) = turnTo e.1.2 (WaysJoins.link r.1).2 i + 1 := fun i => by
    have h1 := (hr (perm4 e.1.2 i)).2
    rw [link_snd] at h1
    rw [show turnTo e.1.2 (WaysJoins.link r.1).2 i = sign4 e.1.2 i * (WaysJoins.link r.1).2 (perm4 e.1.2 i) from rfl, link_snd]
    generalize r.1 / 9 ^ ((perm4 e.1.2 i : ℕ) + 4) % 9 = d at h1 ⊢
    rcases sg i with h | h <;> rw [h, cW]
    · rw [if_neg (by decide)]; omega
    · rw [if_pos (by decide)]; omega
  constructor
  · rw [enc]
    simp only [← a, ← b, itemOf, codeI]
    norm_cast
  · refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := (hr (perm4 e.1.2 i)).1
      have := hp i
      show -4 ≤ e.1.1 i + sign4 e.1.2 i * (WaysJoins.link r.1).1 (perm4 e.1.2 i) ∧ e.1.1 i + sign4 e.1.2 i * (WaysJoins.link r.1).1 (perm4 e.1.2 i) ≤ 4
      rcases sg i with h | h <;> rw [h] <;> omega
    · have h1 := (hr (perm4 e.1.2 i)).2
      show -1 ≤ sign4 e.1.2 i * (WaysJoins.link r.1).2 (perm4 e.1.2 i) ∧ sign4 e.1.2 i * (WaysJoins.link r.1).2 (perm4 e.1.2 i) ≤ 1
      rcases sg i with h | h <;> rw [h] <;> omega

theorem evL_enc (t : V4 → V4 → ℝ) (x : V4) (L : List ((V4 × V4) × ℤ)) (h : ∀ e ∈ L, Small e.1) : evF (fun n => t (x + (dec n).1) (dec n).2) (L.map fun e => (enc e.1, e.2)) = evL t x L := by
  rw [evF, evL, List.map_map]; congr 1
  refine List.map_congr_left fun e he => ?_
  simp only [Function.comp]; rw [dec_enc (h e he)]

theorem shift_near : ∀ e ∈ shiftL, Small e.1 := fun e he => by
  rw [shiftL, List.mem_flatMap] at he
  obtain ⟨m, hm, he⟩ := he
  rw [List.mem_flatMap] at he
  obtain ⟨w, hw, he⟩ := he
  have a := move_near m hm
  have b := ways_near w (mem_wayL.1 hw)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨fun i => by have := a i; constructor <;> linarith, b⟩
  · refine ⟨fun i => ?_, fun i => ?_⟩
    · have := a i; have := b i; show -4 ≤ m.1 i + w i ∧ m.1 i + w i ≤ 4; constructor <;> linarith
    · have := b i; show -1 ≤ -w i ∧ -w i ≤ 1; constructor <;> linarith

/-- The three parts of the identity add up to nothing on every field. -/
theorem three_parts (t : V4 → V4 → ℝ) (x : V4) :
    ((shortForm v0).map fun e => (2 * (e.2 : ℝ)) * (rowN.map fun r => (r.2 : ℝ) * t (x + e.1.1 + turnTo e.1.2 (WaysJoins.link r.1).1) (turnTo e.1.2 (WaysJoins.link r.1).2)).sum).sum + (evL t x wideL + evL t x shiftL) = 0 := by
  have h := one_link fun n => t (x + (dec n).1) (dec n).2
  rw [oneL, evF_append, List.map_append, evF_append, evL_enc t x _ wide_near, evL_enc t x _ shift_near] at h
  rw [← h]; congr 1
  rw [bigL, ← item_table, evF, List.map_flatMap, sum_flat, List.map_map]
  congr 1; refine List.map_congr_left fun e he => ?_
  simp only [Function.comp, List.map_map]
  rw [← List.sum_map_mul_left]; congr 1
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨c, s⟩ := code_turned he hr
  simp only [Function.comp]
  rw [c, dec_enc s, show (itemOf e).2.2.2.2 = 2 * e.2 from rfl]; push_cast; rw [add_assoc]; ring

/-! ## 2. The rule, as the list -/

unseal siteL in
theorem sites_nodup : siteL.Nodup := by decide +kernel
theorem ways_nodup : wayL.Nodup := ways_list.2

theorem sum_wayL {M : Type*} [AddCommMonoid M] (f : V4 → M) : ∑ w ∈ ways, f w = (wayL.map f).sum := by rw [ways_list.1, List.sum_toFinset _ ways_list.2]

unseal rowF in
theorem row_list : rowF = rowN.map fun e : ℕ × ℤ => (WaysJoins.link e.1, e.2) := rfl

/-- The rule at `v0`, as the list. -/
theorem solve_row (t : V4 → V4 → ℝ) (x : V4) : 512 * solveR t x v0 = eval t x rowF := by
  have drop : ∀ L : Form, eval t x (L.filter fun e => decide (e.2 ≠ 0)) = eval t x L := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih =>
      have c : ∀ M, eval t x (a :: M) = a.2 * t (x + a.1.1) a.1.2 + eval t x M := fun _ => by simp [eval]
      by_cases h : a.2 = 0
      · rw [List.filter_cons_of_neg (by simp [h]), ih, c, h]; simp
      · rw [List.filter_cons_of_pos (by simpa using h), c, c, ih]
  rw [← row_table, eval_flatMap, solveR, mul_div_cancel₀ _ (by norm_num : (512 : ℝ) ≠ 0), near12, List.sum_toFinset _ sites_nodup]
  congr 1; refine List.map_congr_left fun s _ => ?_
  rw [drop, eval, List.map_map, sum_wayL]; rfl

section turned
variable {σ : Fin 4 → Fin 4} {ε : Fin 4 → ℤ} (hσ : Function.Injective σ) (hε : ∀ i, ε i * ε i = 1)
include hσ hε

theorem act_ways (x : V4) : x ∈ ways ↔ act σ ε x ∈ ways := by rw [mem_ways_iff, mem_ways_iff, gram_act hσ hε]

/-- **The rule turns with the lattice.** -/
theorem solve_turn (t : V4 → V4 → ℝ) (x v : V4) : solveR (fun x v => t (act σ ε x) (act σ ε v)) x v = solveR t (act σ ε x) (act σ ε v) := by
  rw [solveR, solveR]; congr 1
  refine Eq.trans ?_ (sum_act hσ hε (S := near12) (fun s => by rw [mem_near, mem_near, gram_act hσ hε]) fun s => ∑ w ∈ ways, (pc (act σ ε v) w (s + s + w - act σ ε v) : ℝ) * t (act σ ε x + s) w)
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Eq.trans ?_ (sum_act hσ hε (act_ways hσ hε) fun w => (pc (act σ ε v) w (act σ ε s + act σ ε s + w - act σ ε v) : ℝ) * t (act σ ε x + act σ ε s) w)
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : act σ ε s + act σ ε s + act σ ε w - act σ ε v = act σ ε (s + s + w - v) := by rw [act_sub, act_add, act_add]
  rw [e, pc, pc, gram_act hσ hε, gram_act hσ hε, gram_act hσ hε, gram_act hσ hε, act_add]

theorem wide_turn (t : V4 → V4 → ℝ) (x v : V4) : wide (fun x v => t (act σ ε x) (act σ ε v)) x v = wide t (act σ ε x) (act σ ε v) := by
  rw [wide, wide]
  rw [← sum_act hσ hε (act_ways hσ hε) fun w => t (act σ ε x + w) (act σ ε v), ← sum_act hσ hε (S := six) (fun s => by rw [mem_six, mem_six, gram_act hσ hε]) fun w => t (act σ ε x + w) (act σ ε v)]
  simp only [act_add]

/-- **The curvature turns with the lattice.** -/
theorem curv_turn (t : V4 → V4 → ℝ) (x v : V4) : wayCurv (fun x v => t (act σ ε x) (act σ ε v)) x v = wayCurv t (act σ ε x) (act σ ε v) := by
  have g : ∀ a b : V4, RH.ThesisDirac.gram (act σ ε a) (act σ ε b) = RH.ThesisDirac.gram a b := fun a b => by
    have := gram_act hσ hε a b; rwa [gramL_sum, gramL_sum] at this
  obtain ⟨τ, h1, h2, -⟩ := act_back hσ hε
  have inj : ∀ a b : V4, act σ ε a = act σ ε b ↔ a = b := fun a b => ⟨fun h => by rw [← h2 a, h, h2], fun h => by rw [h]⟩
  rw [wayCurv, wayCurv]
  refine congrArg₂ (· / ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · refine Eq.trans ?_ (sum_act hσ hε (act_ways hσ hε) fun w => (spoke (act σ ε v) w : ℝ) * t (act σ ε x) w)
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [spoke, g, inj]
  · symm
    refine Finset.sum_nbij' (fun p => (τ p.1, τ p.2)) (fun p => (act σ ε p.1, act σ ε p.2)) (fun p hp => ?_) (fun p hp => ?_) (fun p _ => by simp only [h1]) (fun p _ => by simp only [h2]) fun p _ => ?_
    · rw [corners, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨(act_ways hσ hε _).2 (by rw [h1]; exact hp.1.1), (act_ways hσ hε _).2 (by rw [h1]; exact hp.1.2)⟩, (act_ways hσ hε _).2 (by rw [act_sub, h1, h1]; exact hp.2)⟩
    · rw [corners, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨(act_ways hσ hε _).1 hp.1.1, (act_ways hσ hε _).1 hp.1.2⟩, by rw [← act_sub]; exact (act_ways hσ hε _).1 hp.2⟩
    · have r : rim (act σ ε v) p = rim v (τ p.1, τ p.2) := by
        have e1 : RH.ThesisDirac.gram (act σ ε v) p.1 = RH.ThesisDirac.gram v (τ p.1) := by rw [← g v, h1]
        have e2 : RH.ThesisDirac.gram (act σ ε v) p.2 = RH.ThesisDirac.gram v (τ p.2) := by rw [← g v, h1]
        have e3 : (p.2 = act σ ε v) = (τ p.2 = v) := by rw [← inj (τ p.2) v, h1]
        simp only [rim, e1, e2, e3]
      rw [r, act_add, act_sub, h1, h1]

end turned

/-- What a load has to be: the same from both ends of a link, and kept at every site. -/
structure KeptR (t : V4 → V4 → ℝ) : Prop where
  back : ∀ x v, t (x + v) (-v) = t x v
  kept : ∀ x μ, ∑ v ∈ ways, (v μ : ℝ) * t x v = 0

/-- The rule at any way, as the list, turned. -/
theorem solve_at (t : V4 → V4 → ℝ) (y : V4) {w : V4} (hw : w ∈ ways) : 512 * solveR t y w = (rowN.map fun r => (r.2 : ℝ) * t (y + turnTo w (WaysJoins.link r.1).1) (turnTo w (WaysJoins.link r.1).2)).sum := by
  obtain ⟨a, b, c⟩ := turn_table w hw
  have hσ : Function.Injective (perm4 w) := fun i j h => a i j h
  obtain ⟨τ, h1, -, -⟩ := act_back hσ b
  have s := solve_turn hσ b t (τ y) v0
  rw [h1, show act (perm4 w) (sign4 w) v0 = w from c] at s
  rw [← s, solve_row, row_list, eval, List.map_map]
  congr 1; refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp]
  rw [act_add, h1]; rfl

theorem six_nodup : sixL.Nodup := sites_nodup.filter _

/-- At `v0`. -/
theorem solved_one {t : V4 → V4 → ℝ} (h : KeptR t) (x : V4) : wayCurv (solveR t) x v0 = wide t x v0 := by
  have v0w : v0 ∈ ways := by decide +kernel
  have e := three_parts t x
  have a : ((shortForm v0).map fun e => (2 * (e.2 : ℝ)) * (rowN.map fun r => (r.2 : ℝ) * t (x + e.1.1 + turnTo e.1.2 (WaysJoins.link r.1).1) (turnTo e.1.2 (WaysJoins.link r.1).2)).sum).sum = 4096 * wayCurv (solveR t) x v0 := by
    have s := eval_short (solveR t) x v0w
    have : 4096 * wayCurv (solveR t) x v0 = 1024 * eval (solveR t) x (shortForm v0) := by rw [s]; ring
    rw [this, eval, ← List.sum_map_mul_left]; congr 1
    refine List.map_congr_left fun e he => ?_
    rw [← solve_at t (x + e.1.1) (short_near e he).1]; ring
  have two : ∀ (L : List V4) (f : V4 → ℝ), (L.flatMap fun w => [f w, f w]).sum = 2 * (L.map f).sum := fun L f => by
    induction L with
    | nil => simp
    | cons a L ih => rw [List.flatMap_cons, List.sum_append, ih]; simp; ring
  have b : evL t x wideL = -4096 * wide t x v0 := by
    have w1 : evL t x (wayL.flatMap fun w => [((w, v0), (96 : ℤ)), ((w + v0, -v0), 96)]) = 2 * (96 * ∑ w ∈ ways, t (x + w) v0) := by
      rw [evL, List.map_flatMap, sum_wayL, ← List.sum_map_mul_left, ← two]
      congr 1; refine List.flatMap_congr fun w _ => ?_
      simp only [List.map_cons, List.map_nil]; rw [← add_assoc, h.back]; push_cast; rfl
    have w2 : evL t x (sixL.flatMap fun s => [((s, v0), (-8 : ℤ)), ((s + v0, -v0), -8)]) = 2 * (-8 * ∑ s ∈ six, t (x + s) v0) := by
      rw [evL, List.map_flatMap, six, List.sum_toFinset _ six_nodup, ← List.sum_map_mul_left, ← two]
      congr 1; refine List.flatMap_congr fun w _ => ?_
      simp only [List.map_cons, List.map_nil]; rw [← add_assoc, h.back]; push_cast; rfl
    have p : evL t x wideL = -1536 * t x v0 + (-1536 * t x v0 + (evL t x (wayL.flatMap fun w => [((w, v0), (96 : ℤ)), ((w + v0, -v0), 96)]) + evL t x (sixL.flatMap fun s => [((s, v0), (-8 : ℤ)), ((s + v0, -v0), -8)]))) := by
      simp only [wideL, evL, List.cons_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      rw [h.back, add_zero]; push_cast; rfl
    rw [p, w1, w2, wide]; ring
  have c : evL t x shiftL = 0 := by
    have o : ∀ m ∈ moveF, evL t x (wayL.flatMap fun w => [((m.1, w), -gramL m.2 w), ((m.1 + w, -w), -gramL m.2 w)]) = 0 := fun m _ => by
      have : evL t x (wayL.flatMap fun w => [((m.1, w), -gramL m.2 w), ((m.1 + w, -w), -gramL m.2 w)]) = 2 * (wayL.map fun w => -(gramL m.2 w : ℝ) * t (x + m.1) w).sum := by
        rw [evL, List.map_flatMap, ← two]
        congr 1; refine List.flatMap_congr fun w _ => ?_
        simp only [List.map_cons, List.map_nil]; rw [← add_assoc, h.back]; push_cast; rfl
      rw [this, ← sum_wayL]
      have q : ∑ w ∈ ways, -(gramL m.2 w : ℝ) * t (x + m.1) w = -∑ μ, (m.2 μ : ℝ) * ∑ w ∈ ways, (w μ : ℝ) * t (x + m.1) w := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [gramL_sum]; push_cast; rw [neg_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [q, Finset.sum_eq_zero fun μ _ => by rw [h.kept, mul_zero]]; simp
    rw [shiftL, evL, List.map_flatMap, sum_flat]
    exact List.sum_eq_zero fun y hy => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy; exact o m hm
  rw [a, b, c] at e; linarith

/-- **The equation of the lattice, solved for every kept load.** -/
theorem solved {t : V4 → V4 → ℝ} (h : KeptR t) (x : V4) {v : V4} (hv : v ∈ ways) : wayCurv (solveR t) x v = wide t x v := by
  obtain ⟨a, b, c⟩ := turn_table v hv
  have hσ : Function.Injective (perm4 v) := fun i j h => a i j h
  obtain ⟨τ, h1, h2, s, hs⟩ := act_back hσ b
  have k : KeptR fun x v' => t (act (perm4 v) (sign4 v) x) (act (perm4 v) (sign4 v) v') := by
    refine ⟨fun x w => ?_, fun x μ => ?_⟩
    · have n : act (perm4 v) (sign4 v) (-w) = -act (perm4 v) (sign4 v) w := by funext i; simp [act]
      simp only [act_add, n]; exact h.back _ _
    · have e := sum_act hσ b (act_ways hσ b) fun w => ((τ w) μ : ℝ) * t (act (perm4 v) (sign4 v) x) w
      simp only [h2] at e
      rw [e]
      have f : ∀ w : V4, ((τ w) μ : ℝ) * t (act (perm4 v) (sign4 v) x) w = (sign4 v (s μ) : ℝ) * ((w (s μ) : ℝ) * t (act (perm4 v) (sign4 v) x) w) := fun w => by rw [hs]; push_cast; ring
      simp only [f, ← Finset.mul_sum, h.kept, mul_zero]
  have e := solved_one k (τ x)
  rw [show solveR (fun x v' => t (act (perm4 v) (sign4 v) x) (act (perm4 v) (sign4 v) v')) = fun x v' => solveR t (act (perm4 v) (sign4 v) x) (act (perm4 v) (sign4 v) v') from funext fun x => funext fun v' => solve_turn hσ b t x v',
    curv_turn hσ b, wide_turn hσ b, h1, show act (perm4 v) (sign4 v) v0 = v from c] at e
  exact e

/-! ## 3. Complex loads, and waves -/

/-- A load of complex numbers put through the rule. -/
def solveC (t : V4 → V4 → ℂ) (x v : V4) : ℂ := (∑ s ∈ near12, ∑ w ∈ ways, (pc v w (s + s + w - v) : ℂ) * t (x + s) w) / 512

def wideC (t : V4 → V4 → ℂ) (x v : V4) : ℂ := (192 * t x v - 12 * ∑ w ∈ ways, t (x + w) v + ∑ s ∈ six, t (x + s) v) / 256

/-- A load that is the same from both ends of a link, and kept. -/
structure KeptC (t : V4 → V4 → ℂ) : Prop where
  back : BothWays t
  kept : ∀ x μ, ∑ v ∈ ways, (v μ : ℂ) * t x v = 0

theorem div_re' (z : ℂ) (n : ℝ) : (z / (n : ℂ)).re = z.re / n := Complex.div_ofReal_re z n
theorem div_im' (z : ℂ) (n : ℝ) : (z / (n : ℂ)).im = z.im / n := Complex.div_ofReal_im z n

theorem int_re (n : ℤ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by simp
theorem int_im (n : ℤ) (z : ℂ) : ((n : ℂ) * z).im = n * z.im := by simp

theorem solve_re (t : V4 → V4 → ℂ) (x v : V4) : (solveC t x v).re = solveR (fun x v => (t x v).re) x v := by
  rw [solveC, show (512 : ℂ) = ((512 : ℝ) : ℂ) by norm_num, div_re', Complex.re_sum, solveR]
  congr 1; refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.re_sum]; exact Finset.sum_congr rfl fun w _ => int_re _ _

theorem solve_im (t : V4 → V4 → ℂ) (x v : V4) : (solveC t x v).im = solveR (fun x v => (t x v).im) x v := by
  rw [solveC, show (512 : ℂ) = ((512 : ℝ) : ℂ) by norm_num, div_im', Complex.im_sum, solveR]
  congr 1; refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.im_sum]; exact Finset.sum_congr rfl fun w _ => int_im _ _

theorem wide_re (t : V4 → V4 → ℂ) (x v : V4) : (wideC t x v).re = wide (fun x v => (t x v).re) x v := by
  rw [wideC, show (256 : ℂ) = ((256 : ℝ) : ℂ) by norm_num, show (192 : ℂ) = ((192 : ℝ) : ℂ) by norm_num, show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num, div_re', Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum, wide]

theorem wide_im (t : V4 → V4 → ℂ) (x v : V4) : (wideC t x v).im = wide (fun x v => (t x v).im) x v := by
  rw [wideC, show (256 : ℂ) = ((256 : ℝ) : ℂ) by norm_num, show (192 : ℂ) = ((192 : ℝ) : ℂ) by norm_num, show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num, div_im', Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_sum, Complex.im_sum, wide]

theorem neg_way {v : V4} : v ∈ ways ↔ -v ∈ ways := by
  rw [mem_ways_iff, mem_ways_iff, gramL_sum, gramL_sum]
  have : ∑ i, (-v) i * (-v) i = ∑ i, v i * v i := Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply]; ring
  rw [this]

/-- **The equation of the lattice, solved for every kept load of complex numbers.** -/
theorem solvedC {t : V4 → V4 → ℂ} (h : KeptC t) (x : V4) {v : V4} (hv : v ∈ ways) : curvC (solveC t) x v = wideC t x v := by
  -- only the ways count
  let u : V4 → V4 → ℂ := fun x v => if v ∈ ways then t x v else 0
  have ub : ∀ x v, u (x + v) (-v) = u x v := fun x v => by
    by_cases hv : v ∈ ways
    · simp only [u, if_pos hv, if_pos (neg_way.1 hv)]; exact h.back x v hv
    · simp only [u, if_neg hv, if_neg fun h' => hv (neg_way.2 h')]
  have uk : ∀ x μ, ∑ v ∈ ways, (v μ : ℂ) * u x v = 0 := fun x μ => by
    rw [← h.kept x μ]; exact Finset.sum_congr rfl fun v hv => by simp only [u, if_pos hv]
  have us : solveC t = solveC u := funext fun x => funext fun v => by
    rw [solveC, solveC]
    exact congrArg (· / 512) (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w hw => by simp only [u, if_pos hw])
  have uw : wideC t x v = wideC u x v := by simp only [wideC, u, if_pos hv]
  have kr : KeptR fun x v => (u x v).re := ⟨fun x v => by rw [ub], fun x μ => by
    have := congrArg Complex.re (uk x μ); rw [Complex.re_sum, Complex.zero_re] at this; rw [← this]; exact Finset.sum_congr rfl fun v _ => (int_re _ _).symm⟩
  have ki : KeptR fun x v => (u x v).im := ⟨fun x v => by rw [ub], fun x μ => by
    have := congrArg Complex.im (uk x μ); rw [Complex.im_sum, Complex.zero_im] at this; rw [← this]; exact Finset.sum_congr rfl fun v _ => (int_im _ _).symm⟩
  rw [us, uw]
  apply Complex.ext
  · rw [curvC_re, wide_re, ← solved kr x hv]; simp only [solve_re]
  · rw [curvC_im, wide_im, ← solved ki x hv]; simp only [solve_im]

/-- Where the numbers of the rule are not 0 the site is near, and of the same kind. -/
theorem pcK_table : ∀ a ∈ Finset.Icc (0 : ℤ) 16, ∀ b ∈ Finset.Icc (-2 : ℤ) 2, ∀ c ∈ Finset.Icc (-5 : ℤ) 5, ∀ d ∈ Finset.Icc (-5 : ℤ) 5, c ^ 2 ≤ a * 2 → pcK a b c d ≠ 0 → d ^ 2 ≤ a * 2 → (a - 2 * d + 2 * c + 4 - 2 * b) % 8 = 0 ∧ a - 2 * d + 2 * c + 4 - 2 * b ≤ 48 := by decide +kernel

theorem gram_sq_le (v w : V4) : gramL v w ^ 2 ≤ gramL v v * gramL w w := by
  rw [gramL_sum, gramL_sum, gramL_sum]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  simpa only [sq] using this

theorem gram_nonneg (v : V4) : 0 ≤ gramL v v := by rw [gramL_sum]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- **What the rule reaches.** -/
theorem pc_near {v w s : V4} (hv : v ∈ ways) (hw : w ∈ ways) (h : pc v w (s + s + w - v) ≠ 0) : s ∈ near12 := by
  have hv := (mem_ways_iff v).1 hv
  have hw := (mem_ways_iff w).1 hw
  rw [pc] at h
  have e : 4 * gramL s s = gramL (s + s + w - v) (s + s + w - v) - 2 * gramL (s + s + w - v) w + 2 * gramL (s + s + w - v) v + 4 - 2 * gramL v w := by
    have a : gramL (s + s + w - v) (s + s + w - v) - 2 * gramL (s + s + w - v) w + 2 * gramL (s + s + w - v) v = 4 * gramL s s - gramL w w - gramL v v + 2 * gramL v w := by
      simp only [gramL, Pi.add_apply, Pi.sub_apply]; ring
    rw [a, hv, hw]; ring
  have n := gram_nonneg (s + s + w - v)
  have cv := gram_sq_le (s + s + w - v) v
  have cw := gram_sq_le (s + s + w - v) w
  have cb := gram_sq_le v w
  rw [hv] at cv cb; rw [hw] at cw cb
  generalize gramL (s + s + w - v) (s + s + w - v) = a at *
  generalize gramL (s + s + w - v) v = c at *
  generalize gramL (s + s + w - v) w = d at *
  generalize gramL v w = b at *
  have a16 : a ≤ 16 := by
    by_contra hc
    apply h
    rw [pcK, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have c5 : -5 ≤ c ∧ c ≤ 5 := by constructor <;> nlinarith
  have d5 : -5 ≤ d ∧ d ≤ 5 := by constructor <;> nlinarith
  have b2 : -2 ≤ b ∧ b ≤ 2 := by constructor <;> nlinarith
  obtain ⟨p, q⟩ := pcK_table a (Finset.mem_Icc.2 ⟨n, a16⟩) b (Finset.mem_Icc.2 b2) c (Finset.mem_Icc.2 c5) d (Finset.mem_Icc.2 d5) cv h cw
  rw [mem_near]; omega

theorem gram_neg (v w : V4) : gramL (-v) w = -gramL v w ∧ gramL w (-v) = -gramL w v := by constructor <;> (simp only [gramL, Pi.neg_apply]; ring)

theorem pc_neg (v w m : V4) : pc (-v) w m = pc v w m := by
  rw [pc, pc, (gram_neg v w).1, (gram_neg v m).2]
  simp only [pcK, Int.natAbs_neg, neg_eq_zero, neg_mul_neg]

/-- **What the rule makes is the same from both ends of a link**, as lengths are. -/
theorem solve_back (t : V4 → V4 → ℂ) : BothWays (solveC t) := fun x v hv => by
  rw [solveC, solveC, Finset.sum_comm, Finset.sum_comm (s := near12)]
  congr 1; refine Finset.sum_congr rfl fun w hw => ?_
  have shift : ∀ s : V4, s + s + w - -v = (s + v) + (s + v) + w - v := fun s => by abel
  have nz : ∀ {n : ℤ} {z : ℂ}, (n : ℂ) * z ≠ 0 → n ≠ 0 := fun h h0 => h (by rw [h0]; simp)
  refine Finset.sum_bij_ne_zero (fun s _ _ => s + v) (fun s _ h => ?_) (fun a _ _ b _ _ h => add_right_cancel h) (fun s _ h => ?_) (fun s _ _ => ?_)
  · have := nz h; rw [pc_neg, shift] at this; exact pc_near hv hw this
  · have h' := nz h
    have e : pc (-v) w ((s - v) + (s - v) + w - -v) ≠ 0 := by rw [pc_neg, shift, sub_add_cancel]; exact h'
    refine ⟨s - v, pc_near (neg_way.1 hv) hw e, ?_, sub_add_cancel s v⟩
    rw [pc_neg, shift, sub_add_cancel, show x + v + (s - v) = x + s by abel]; exact h
  · rw [pc_neg, shift, show x + v + s = x + (s + v) by abel]

/-! ## 4. Cayley's cubic is two shells -/

/-- The products of the three mean phases, 1, and the two shells, as whole numbers. -/
def eightL : Fin 3 → List V4 := ![[![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2]],
  [![1, 1, 1, 1], ![-1, -1, -1, -1], ![1, 1, -1, -1], ![-1, -1, 1, 1], ![1, -1, 1, -1], ![-1, 1, -1, 1], ![1, -1, -1, 1], ![-1, 1, 1, -1]],
  [![1, 1, 1, -1], ![-1, -1, -1, 1], ![1, 1, -1, 1], ![-1, -1, 1, -1], ![1, -1, 1, 1], ![-1, 1, -1, -1], ![-1, 1, 1, 1], ![1, -1, -1, -1]]]

theorem eight_sum {M : Type*} [AddCommMonoid M] (d : Fin 3) (f : V4 → M) : ∑ z ∈ eight d, f z = ((eightL d).map f).sum := by
  obtain ⟨a, b, c⟩ := eight_lists
  fin_cases d
  · show ∑ z ∈ q8, f z = _; rw [a, List.sum_toFinset _ (by decide)]; rfl
  · show ∑ z ∈ spinE, f z = _; rw [b, List.sum_toFinset _ (by decide)]; rfl
  · show ∑ z ∈ spinO, f z = _; rw [c, List.sum_toFinset _ (by decide)]; rfl

def shellL : List (V4 × ℤ) := (0, 64) :: ((List.finRange 3).flatMap fun d => (eightL d).flatMap fun z => (eightL d).map fun y => (z + y, -4)) ++ (((eightL 0).flatMap fun z => (eightL 1).flatMap fun y => (eightL 2).map fun u => (z + y + u, 1)) ++ ((wayL.map fun w => (w + w, 12)) ++ sixL.map fun s => (s + s, -1)))

unseal siteL in
theorem shell_table : (∀ e ∈ shellL, Small (e.1, 0)) ∧ nil2 20 (shellL.map fun e => (enc (e.1, 0), e.2)) = true := by
  constructor
  · unfold Small; decide +kernel
  · decide +kernel

attribute [local irreducible] shellL eightL

theorem sum_flatC {α : Type*} (L : List α) (f : α → List ℂ) : (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- **Cayley's cubic is two shells of the lattice**: `256` times it is 192, less 12 times the sum of the phases over the 24 ways, plus their sum over the 96. -/
theorem cubic_is_shells (K : Fin 4 → ℂ) : 256 * cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2) = 192 - 12 * ∑ w ∈ ways, phase K (w + w) + ∑ s ∈ six, phase K (s + s) := by
  have h := evF_nil2 (fun n => phase K (dec n).1) 20 _ shell_table.2
  have e : evF (fun n => phase K (dec n).1) (shellL.map fun e => (enc (e.1, 0), e.2)) = (shellL.map fun e => (e.2 : ℂ) * phase K e.1).sum := by
    rw [evF, List.map_map]; congr 1; refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]; rw [dec_enc (shell_table.1 e he)]
  rw [e] at h
  have sq : ∀ d, (((eightL d).flatMap fun z => (eightL d).map fun y => (z + y, (-4 : ℤ))).map fun e : V4 × ℤ => (e.2 : ℂ) * phase K e.1).sum = -4 * (∑ z ∈ eight d, phase K z) ^ 2 := fun d => by
    rw [List.map_flatMap, sum_flatC, sq, eight_sum, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun z _ => ?_
    rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp]; rw [phase_add]; push_cast; ring
  have cu : (((eightL 0).flatMap fun z => (eightL 1).flatMap fun y => (eightL 2).map fun u => (z + y + u, (1 : ℤ))).map fun e : V4 × ℤ => (e.2 : ℂ) * phase K e.1).sum = (∑ z ∈ eight 0, phase K z) * (∑ z ∈ eight 1, phase K z) * ∑ z ∈ eight 2, phase K z := by
    rw [List.map_flatMap, sum_flatC, eight_sum 0, eight_sum 1, eight_sum 2, mul_assoc, ← List.sum_map_mul_right]
    congr 1; refine List.map_congr_left fun z _ => ?_
    rw [List.map_flatMap, sum_flatC, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun y _ => ?_
    rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp]; rw [phase_add, phase_add]; push_cast; ring
  have s1 : ((wayL.map fun w => (w + w, (12 : ℤ))).map fun e : V4 × ℤ => (e.2 : ℂ) * phase K e.1).sum = 12 * ∑ w ∈ ways, phase K (w + w) := by
    rw [List.map_map, sum_wayL, ← List.sum_map_mul_left]; exact congrArg List.sum (List.map_congr_left fun w _ => by simp)
  have s2 : ((sixL.map fun w => (w + w, (-1 : ℤ))).map fun e : V4 × ℤ => (e.2 : ℂ) * phase K e.1).sum = -∑ w ∈ six, phase K (w + w) := by
    rw [List.map_map, six, List.sum_toFinset _ six_nodup, show ∀ z : ℂ, -z = (-1) * z from fun z => (neg_one_mul z).symm, ← List.sum_map_mul_left]; exact congrArg List.sum (List.map_congr_left fun w _ => by simp)
  have three : (((List.finRange 3).flatMap fun d => (eightL d).flatMap fun z => (eightL d).map fun y => (z + y, (-4 : ℤ))).map fun e : V4 × ℤ => (e.2 : ℂ) * phase K e.1).sum = ∑ d, -4 * (∑ z ∈ eight d, phase K z) ^ 2 := by
    rw [List.map_flatMap, sum_flatC, list_sum_fin]; exact Finset.sum_congr rfl fun d _ => sq d
  rw [shellL, List.cons_append, List.map_cons, List.sum_cons, List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append, List.sum_append, three, cu, s1, s2, phase_zero, Fin.sum_univ_three] at h
  have m : ∀ d, ∑ z ∈ eight d, phase K z = 8 * meanPhase K d := fun d => by rw [meanPhase]; ring
  rw [m, m, m] at h
  rw [cayley]; push_cast at h; linear_combination h

/-- **On a wave the shells are multiplication by Cayley's cubic.** -/
theorem wide_wave {K : Fin 4 → ℂ} {t : V4 → V4 → ℂ} (h : IsWave K t) (x v : V4) : wideC t x v = cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2) * t x v := by
  have e : ∀ s, t (x + s) v = phase K (s + s) * t x v := fun s => by rw [add_comm, wave_at h]
  rw [wideC]; simp only [e, ← Finset.sum_mul]
  linear_combination (-(1 / 256 : ℂ) * t x v) * cubic_is_shells K

/-- **Off the cubic every kept load that is a wave is the curvature of a field of lengths**: the load put through the rule, over the cubic. -/
theorem every_kept_load {K : Fin 4 → ℂ} (hK : cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2) ≠ 0) {t : V4 → V4 → ℂ} (w : IsWave K t) (h : KeptC t) :
    BothWays (fun x v => solveC t x v / cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2)) ∧ ∀ x, ∀ v ∈ ways, curvC (fun x v => solveC t x v / cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2)) x v = t x v := by
  refine ⟨fun x v hv => congrArg (· / cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2)) (solve_back t x v hv), fun x v hv => ?_⟩
  have e : ∀ c : ℂ, curvC (fun x v => solveC t x v / c) x v = curvC (solveC t) x v / c := fun c => by
    simp only [curvC, mul_div_assoc', ← Finset.sum_div, ← add_div]; rw [div_right_comm]
  rw [e, solvedC h x hv, wide_wave w, mul_div_cancel_left₀ _ hK]

end RH.PairWaves

end

#print axioms RH.PairWaves.solved
#print axioms RH.PairWaves.solvedC
#print axioms RH.PairWaves.solve_back
#print axioms RH.PairWaves.cubic_is_shells
#print axioms RH.PairWaves.every_kept_load
