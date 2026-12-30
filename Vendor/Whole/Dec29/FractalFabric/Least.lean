import Vendor.Whole.Dec29.FractalFabric.Blocks

/-!
# The cheapest clog does not bunch up

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

Two crossed units on a block of side `L`, drawn on the block of side `2L`: half way round the field comes back, with the sign of a crossed unit on one row of links (`Crossed`). There the faces carry no signs.

* `Crossed.mid`: the half-way field is again one of these.
* `coarse`, **`Crossed.coarse`**: taking the links of each arc together makes such a field on a coarser block.
* **`spread`**: in the mean over the places to begin, the coarse field costs at most what the field costs outside a cube, and a small part of what it costs inside.
* `low`, `exists_least`: the least cost, and a field that has it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset

/-- The places of a block of side `M`. -/
abbrev Site (M : ℕ) := Fin 4 → ZMod M

/-- One step. -/
def stp (M : ℕ) (i : Fin 4) : Site M := Pi.single i 1

lemma nstp {M : ℕ} (n : ℕ) (i k : Fin 4) : (n • stp M i) k = if k = i then (n : ZMod M) else 0 := by
  unfold stp
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma stp_ne {M : ℕ} {i k : Fin 4} (h : k ≠ i) (x : Site M) : (x + stp M i) k = x k := by simp [stp, h]

/-- The place on the half circle. -/
def hf (L : ℕ) : ZMod (2 * L) →+* ZMod L := ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod L)

/-- The sign that a field gets half way round in the direction `ν`. -/
def dk {L : ℕ} (w w' : ZMod L) (ν μ : Fin 4) (x : Site (2 * L)) : ℝ := sgn ((ν = 0 ∧ μ = 1 ∧ hf L (x μ) = w) ∨ (ν = 2 ∧ μ = 3 ∧ hf L (x μ) = w'))

/-- **A unit field with two crossed units**, on the double of the block. -/
structure Crossed (L : ℕ) (w w' : ZMod L) (U : Site (2 * L) → Fin 4 → Q) : Prop where
  unit : ∀ x μ, ‖U x μ‖ = 1
  deck : ∀ ν x μ, U (x + L • stp (2 * L) ν) μ = dk w w' ν μ x • U x μ

section dk

variable {L : ℕ} (w w' : ZMod L)

lemma dk_sq (ν μ : Fin 4) (x : Site (2 * L)) : dk w w' ν μ x * dk w w' ν μ x = 1 := sgn_sq _

lemma dk_far {ν μ ρ : Fin 4} (h : μ ≠ ρ) (x : Site (2 * L)) : dk w w' ν μ (x + stp (2 * L) ρ) = dk w w' ν μ x := by
  unfold dk; rw [stp_ne h]

lemma dk_close (ν μ ρ : Fin 4) (x : Site (2 * L)) : dk w w' ν ρ x * dk w w' ν μ (x + stp (2 * L) ρ) * dk w w' ν ρ (x + stp (2 * L) μ) = dk w w' ν μ x := by
  by_cases h : μ = ρ
  · subst h; rw [mul_assoc, dk_sq, mul_one]
  · rw [dk_far w w' h, dk_far w w' (Ne.symm h), mul_right_comm, dk_sq, one_mul]

lemma dk_inv (ν μ : Fin 4) (x : Site (2 * L)) : (dk w w' ν μ x)⁻¹ = dk w w' ν μ x := inv_eq_of_mul_eq_one_left (dk_sq w w' ν μ x)

lemma dk_abs (ν μ : Fin 4) (x : Site (2 * L)) : |dk w w' ν μ x| = 1 := sgn_abs _

end dk

lemma nrm_sign {s : ℝ} (hs : |s| = 1) (q : Q) : nrm (s • q) = s • nrm q := by
  unfold nrm
  rw [norm_smul, Real.norm_eq_abs, hs, one_mul, smul_comm]

/-! ## The half-way field -/

section mid

variable {L : ℕ} {w w' : ZMod L} {U : Site (2 * L) → Fin 4 → Q}

lemma Crossed.near (h : Crossed L w w' U) (ρ ν : Fin 4) (x : Site (2 * L)) (μ : Fin 4) :
    ClogLimit.near (stp (2 * L)) ρ U (x + L • stp (2 * L) ν) μ = dk w w' ν μ x • ClogLimit.near (stp (2 * L)) ρ U x μ := by
  show U (x + L • stp (2 * L) ν) ρ * U (x + L • stp (2 * L) ν + stp (2 * L) ρ) μ * (U (x + L • stp (2 * L) ν + stp (2 * L) μ) ρ)⁻¹ = dk w w' ν μ x • (U x ρ * U (x + stp (2 * L) ρ) μ * (U (x + stp (2 * L) μ) ρ)⁻¹)
  rw [add_right_comm x _ (stp (2 * L) ρ), add_right_comm x _ (stp (2 * L) μ), h.deck, h.deck, h.deck, smul_inv₀, dk_inv, smul_mul_smul_comm, smul_mul_smul_comm, dk_close]

/-- **The half-way field has the same two units.** -/
theorem Crossed.mid (h : Crossed L w w' U) (hs : ∀ μ ν x, ‖curl (stp (2 * L)) U μ ν x‖ ≤ 1 / 2) (ρ : Fin 4) : Crossed L w w' (ClogLimit.mid (stp (2 * L)) ρ U) where
  unit x μ := mid_unit _ h.unit hs ρ x μ
  deck ν x μ := by
    unfold ClogLimit.mid
    rw [← nrm_sign (dk_abs w w' ν μ x)]
    congr 1
    unfold half
    rw [h.near, h.deck, smul_add, smul_comm (dk w w' ν μ x), smul_comm (dk w w' ν μ x)]

end mid

/-! ## Taking the links of an arc together -/

section coarse

variable {L K : ℕ}

/-- The place where the arcs `y` begin, the first at `o`. -/
def pos (L K : ℕ) (o : Site (2 * L)) (y : Site (2 * K)) : Site (2 * L) := fun i => o i + ((cut L K (y i).val : ℕ) : ZMod (2 * L))

/-- The links of each arc, together. -/
def coarse (L K : ℕ) (U : Site (2 * L) → Fin 4 → Q) (o : Site (2 * L)) : Site (2 * K) → Fin 4 → Q := fun y μ => run (stp (2 * L)) U μ (len L K (y μ).val) (pos L K o y)

lemma two_cast (L : ℕ) : ((L * 2 : ℕ) : ZMod (2 * L)) = 0 := by rw [mul_comm]; exact ZMod.natCast_self _

lemma cut_two (hK : 0 < K) : cut L K (2 * K) = L * 2 := by
  have := cut_add (L := L) hK 0 2
  rw [show 2 * K = 0 + K * 2 by ring, this]; simp [cut]

lemma pos_step (hK : 0 < K) (o : Site (2 * L)) (y : Site (2 * K)) (μ : Fin 4) : pos L K o (y + stp (2 * K) μ) = pos L K o y + len L K (y μ).val • stp (2 * L) μ := by
  haveI : NeZero (2 * K) := ⟨by omega⟩
  funext k
  rw [Pi.add_apply, nstp]
  unfold pos
  by_cases h : k = μ
  · subst h
    rw [if_pos rfl, add_assoc, show (y + stp (2 * K) k) k = y k + 1 by simp [stp], ← Nat.cast_add, ← cut_len]
    congr 1
    have hv := ZMod.val_lt (y k)
    rcases Nat.lt_or_ge ((y k).val + 1) (2 * K) with h1 | h1
    · have h2 : y k + 1 = (((y k).val + 1 : ℕ) : ZMod (2 * K)) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
    · have h2 : (y k).val + 1 = 2 * K := by omega
      have h3 : y k + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val (y k)]
        have : (((y k).val + 1 : ℕ) : ZMod (2 * K)) = 0 := by rw [h2]; exact ZMod.natCast_self _
        exact_mod_cast this
      rw [h3, h2, ZMod.val_zero, cut_two hK, two_cast]; simp [cut]
  · rw [if_neg h, stp_ne h, add_zero]

lemma val_half (hK : 0 < K) (a : ZMod (2 * K)) : (a + (K : ZMod (2 * K))).val = if a.val < K then a.val + K * 1 else a.val - K := by
  haveI : NeZero (2 * K) := ⟨by omega⟩
  have hv := ZMod.val_lt a
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (show K < 2 * K by omega)]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega), mul_one]
  · rw [show a.val + K = a.val - K + 2 * K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma pos_half (hK : 0 < K) (o : Site (2 * L)) (y : Site (2 * K)) (ν : Fin 4) : pos L K o (y + K • stp (2 * K) ν) = pos L K o y + L • stp (2 * L) ν := by
  funext k
  rw [Pi.add_apply, nstp]
  unfold pos
  rw [Pi.add_apply, nstp]
  by_cases h : k = ν
  · rw [if_pos h, if_pos h, add_assoc, val_half hK]
    congr 1
    split_ifs with h1
    · rw [cut_add hK]; push_cast; ring
    · have := cut_add (L := L) hK ((y k).val - K) 1
      rw [show (y k).val - K + K * 1 = (y k).val by omega] at this
      have h2 := two_cast L
      rw [this]; push_cast at h2 ⊢; linear_combination -h2
  · rw [if_neg h, if_neg h, add_zero, add_zero]

lemma len_half (hK : 0 < K) (y : Site (2 * K)) (ν μ : Fin 4) : len L K ((y + K • stp (2 * K) ν) μ).val = len L K (y μ).val := by
  rw [Pi.add_apply, nstp]
  by_cases h : μ = ν
  · rw [if_pos h, val_half hK]
    split_ifs with h1
    · rw [len_add hK]
    · have := len_add (L := L) hK ((y μ).val - K) 1
      rw [show (y μ).val - K + K * 1 = (y μ).val by omega] at this
      exact this.symm
  · rw [if_neg h, add_zero]

variable {w w' : ZMod L} {U : Site (2 * L) → Fin 4 → Q}

lemma Crossed.run (h : Crossed L w w' U) (ν μ : Fin 4) (n : ℕ) (x : Site (2 * L)) :
    ClogLimit.run (stp (2 * L)) U μ n (x + L • stp (2 * L) ν) = (∏ i ∈ range n, dk w w' ν μ (x + i • stp (2 * L) μ)) • ClogLimit.run (stp (2 * L)) U μ n x := by
  induction n generalizing x with
  | zero => simp [ClogLimit.run]
  | succ n ih =>
    rw [ClogLimit.run, ClogLimit.run, h.deck, add_right_comm, ih, smul_mul_smul_comm, prod_range_succ', zero_smul, add_zero, mul_comm]
    congr 2
    refine prod_congr rfl fun i _ => ?_
    rw [succ_nsmul]; congr 1; abel

/-- **The coarse field has the same two units.** -/
theorem Crossed.coarse (h : Crossed L w w' U) (hL : 0 < L) (hK : 0 < K) (o : Site (2 * L)) :
    Crossed K (arc L K (w - hf L (o 1)).val : ZMod K) (arc L K (w' - hf L (o 3)).val : ZMod K) (ClogLimit.coarse L K U o) where
  unit y μ := run_unit _ h.unit _ _ _
  deck ν y μ := by
    haveI : NeZero L := ⟨by omega⟩
    haveI : NeZero (2 * K) := ⟨by omega⟩
    show ClogLimit.run _ U μ (len L K ((y + K • stp (2 * K) ν) μ).val) (pos L K o (y + K • stp (2 * K) ν)) = _
    rw [len_half hK, pos_half hK, h.run]
    congr 1
    have e1 : ∀ i : ℕ, hf L ((pos L K o y + i • stp (2 * L) μ) μ) = hf L (o μ) + ((cut L K (y μ).val + i : ℕ) : ZMod L) := fun i => by
      rw [Pi.add_apply, nstp, if_pos rfl]; unfold pos
      rw [map_add, map_add, map_natCast, map_natCast]; push_cast; ring
    have e2 : hf K (y μ) = ((y μ).val : ZMod K) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (y μ)]
      rw [map_natCast]
    unfold dk
    simp only [e1, e2]
    by_cases h1 : ν = 0 ∧ μ = 1
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [true_and, show ((0 : Fin 4) = 2) = False by decide, false_and, or_false]
      exact arc_sign hL hK w _ _
    · by_cases h2 : ν = 2 ∧ μ = 3
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [true_and, show ((2 : Fin 4) = 0) = False by decide, false_and, false_or]
        exact arc_sign hL hK w' _ _
      · rw [sgn_false (by tauto)]
        exact prod_eq_one fun i _ => sgn_false (by tauto)

/-- One coarse face. -/
lemma coarse_curl (hU : ∀ x μ, ‖U x μ‖ = 1) (hK : 0 < K) (o : Site (2 * L)) {μ ν : Fin 4} (hμν : μ ≠ ν) (y : Site (2 * K)) : ‖curl (stp (2 * K)) (ClogLimit.coarse L K U o) μ ν y‖ ≤
    ∑ p ∈ range (len L K (y ν).val) ×ˢ range (len L K (y μ).val), ‖curl (stp (2 * L)) U μ ν (pos L K o y + p.1 • stp (2 * L) ν + p.2 • stp (2 * L) μ)‖ := by
  rw [sum_product]
  refine le_trans (le_of_eq ?_) (run_run (stp (2 * L)) hU μ ν (len L K (y μ).val) (len L K (y ν).val) (pos L K o y))
  unfold curl ClogLimit.coarse
  rw [pos_step hK, pos_step hK, stp_ne hμν, stp_ne hμν.symm]

/-! ## A cube, and the mean over the beginnings -/

/-- In the cube of side `R` at `z`. -/
def InCube (R : ℕ) (z x : Site (2 * L)) : Prop := ∀ i, (x i - z i).val < R

instance (R : ℕ) (z : Site (2 * L)) : DecidablePred (InCube R z) := fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- Few places of a rectangle fit in a cube. -/
lemma rect_cube (hL : 0 < L) {a b : ℕ} (ha : a ≤ 2 * L) (hb : b ≤ 2 * L) {μ ν : Fin 4} (hμν : μ ≠ ν) (R : ℕ) (z x : Site (2 * L)) :
    (((range b ×ˢ range a).filter fun p => InCube R z (x + p.1 • stp (2 * L) ν + p.2 • stp (2 * L) μ)).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  haveI : NeZero (2 * L) := ⟨by omega⟩
  have e1 : ∀ p : ℕ × ℕ, (x + p.1 • stp (2 * L) ν + p.2 • stp (2 * L) μ) ν = x ν + (p.1 : ZMod (2 * L)) := fun p => by
    rw [Pi.add_apply, Pi.add_apply, nstp, nstp, if_pos rfl, if_neg hμν.symm, add_zero]
  have e2 : ∀ p : ℕ × ℕ, (x + p.1 • stp (2 * L) ν + p.2 • stp (2 * L) μ) μ = x μ + (p.2 : ZMod (2 * L)) := fun p => by
    rw [Pi.add_apply, Pi.add_apply, nstp, nstp, if_pos rfl, if_neg hμν, add_zero]
  have back : ∀ (c d : ZMod (2 * L)) (i j : ℕ), i < 2 * L → j < 2 * L → (c + (i : ZMod (2 * L)) - d).val = (c + (j : ZMod (2 * L)) - d).val → i = j := fun c d i j hi hj h => by
    have h1 := ZMod.val_injective _ h
    have h2 : (i : ZMod (2 * L)) = (j : ZMod (2 * L)) := by linear_combination h1
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2; exact h2
  have := card_le_card_of_injOn (s := (range b ×ˢ range a).filter fun p => InCube R z (x + p.1 • stp (2 * L) ν + p.2 • stp (2 * L) μ)) (t := range R ×ˢ range R)
    (fun p => ((x ν + (p.1 : ZMod (2 * L)) - z ν).val, (x μ + (p.2 : ZMod (2 * L)) - z μ).val)) (fun p hp => by
      have h := (mem_filter.1 hp).2
      have h1 := h ν
      have h2 := h μ
      rw [e1] at h1; rw [e2] at h2
      exact mem_product.2 ⟨mem_range.2 h1, mem_range.2 h2⟩) (fun p hp q hq h => by
      have hp' := mem_product.1 (mem_filter.1 hp).1
      have hq' := mem_product.1 (mem_filter.1 hq).1
      have h1 := mem_range.1 hp'.1; have h2 := mem_range.1 hp'.2; have h3 := mem_range.1 hq'.1; have h4 := mem_range.1 hq'.2
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (back _ _ _ _ (by omega) (by omega) h.1) (back _ _ _ _ (by omega) (by omega) h.2))
  rw [card_product, card_range] at this
  calc _ ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

end coarse

/-! ## In the mean over the beginnings -/

section spread

variable {L K : ℕ} {U : Site (2 * L) → Fin 4 → Q}

/-- What the field costs in the cube of side `R` at `z`, four times over. -/
def enIn [NeZero (2 * L)] (R : ℕ) (z : Site (2 * L)) (U : Site (2 * L) → Fin 4 → Q) : ℝ := ∑ x, if InCube R z x then size (stp (2 * L)) U x ^ 2 else 0

lemma pos_add (o : Site (2 * L)) (y : Site (2 * K)) (v : Site (2 * L)) : pos L K o y + v = o + (pos L K 0 y + v) := by
  funext i; simp only [pos, Pi.add_apply, Pi.zero_apply]; ring

/-- One coarse face, in the mean. -/
lemma face_mean [NeZero (2 * L)] (hU : ∀ x μ, ‖U x μ‖ = 1) (hL : 0 < L) (hK : 0 < K) (hKL : K ≤ L) {κ : ℝ} (hκ : 0 < κ) (R : ℕ) (z : Site (2 * L)) (μ ν : Fin 4) (y : Site (2 * K)) :
    ∑ o, ‖curl (stp (2 * K)) (coarse L K U o) μ ν y‖ ^ 2 ≤ (1 + κ) * ((L / K + 1 : ℝ) ^ 4 * ∑ x, (if InCube R z x then 0 else ‖curl (stp (2 * L)) U μ ν x‖ ^ 2)) +
      (1 + 1 / κ) * ((R : ℝ) ^ 2 * ((L / K + 1 : ℝ) ^ 2 * ∑ x, (if InCube R z x then ‖curl (stp (2 * L)) U μ ν x‖ ^ 2 else 0))) := by
  have p1 : 0 ≤ ∑ x, (if InCube R z x then 0 else ‖curl (stp (2 * L)) U μ ν x‖ ^ 2) := sum_nonneg fun x _ => by split_ifs <;> positivity
  have p2 : 0 ≤ ∑ x, (if InCube R z x then ‖curl (stp (2 * L)) U μ ν x‖ ^ 2 else 0) := sum_nonneg fun x _ => by split_ifs <;> positivity
  by_cases hμν : μ = ν
  · subst hμν
    simp only [curl_self, norm_zero]
    simp
  set a := len L K (y μ).val with ha
  set b := len L K (y ν).val with hb
  set P := range b ×ˢ range a with hP
  set g : ℕ × ℕ → Site (2 * L) := fun p => pos L K 0 y + (p.1 • stp (2 * L) ν + p.2 • stp (2 * L) μ) with hg
  have hL1 : L / K + 1 ≤ 2 * L := by have := Nat.div_le_self L K; omega
  have ha2 : a ≤ 2 * L := (len_nat hK _).trans hL1
  have hb2 : b ≤ 2 * L := (len_nat hK _).trans hL1
  have hal : (a : ℝ) ≤ L / K + 1 := len_le hK _
  have hbl : (b : ℝ) ≤ L / K + 1 := len_le hK _
  have hab : (P.card : ℝ) ≤ (L / K + 1 : ℝ) ^ 2 := by
    rw [hP, card_product, card_range, card_range]; push_cast; rw [sq]; gcongr
  set F : Site (2 * L) → ℝ := fun x => ‖curl (stp (2 * L)) U μ ν x‖ with hF
  have one : ∀ o, ‖curl (stp (2 * K)) (coarse L K U o) μ ν y‖ ^ 2 ≤ (1 + κ) * ((P.card : ℝ) * ∑ p ∈ P, (if InCube R z (o + g p) then 0 else F (o + g p) ^ 2)) +
      (1 + 1 / κ) * ((R : ℝ) ^ 2 * ∑ p ∈ P, (if InCube R z (o + g p) then F (o + g p) ^ 2 else 0)) := fun o => by
    have h1 := coarse_curl hU hK o hμν y
    have e1 : ∀ p : ℕ × ℕ, pos L K o y + p.1 • stp (2 * L) ν + p.2 • stp (2 * L) μ = o + g p := fun p => by rw [add_assoc, pos_add]
    simp only [e1] at h1
    have h2 := rect_split P (fun p => F (o + g p)) (fun p => norm_nonneg _) (fun p => InCube R z (o + g p)) hκ (N := (R : ℝ) ^ 2) (by
      have := rect_cube hL ha2 hb2 hμν R z (pos L K o y)
      simp only [e1] at this; exact this)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  refine (sum_le_sum fun o _ => one o).trans ?_
  have sh : ∀ f : Site (2 * L) → ℝ, ∑ o, ∑ p ∈ P, f (o + g p) = P.card * ∑ x, f x := fun f => by
    rw [sum_comm]; simp only [shift_sum f]; rw [sum_const, nsmul_eq_mul]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, sh fun x => if InCube R z x then 0 else F x ^ 2, sh fun x => if InCube R z x then F x ^ 2 else 0]
  have hc : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab p2) (sq_nonneg _)) (by positivity))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ p1
  calc (P.card : ℝ) * P.card ≤ (L / K + 1 : ℝ) ^ 2 * (L / K + 1 : ℝ) ^ 2 := mul_le_mul hab hab hc (by positivity)
    _ = _ := by ring

/-- **In the mean over the beginnings the coarse field costs at most what the field costs outside a cube, and a small part of what it costs inside.** -/
theorem spread [NeZero (2 * L)] [NeZero (2 * K)] (hU : ∀ x μ, ‖U x μ‖ = 1) (hL : 0 < L) (hK : 0 < K) (hKL : K ≤ L) {κ m : ℝ} (hκ : 0 < κ) (R : ℕ) (z : Site (2 * L))
    (hm : ∀ o, m ≤ en (stp (2 * K)) (coarse L K U o)) :
    m ≤ (1 + κ) * ((1 + K / L : ℝ) ^ 4 * (en (stp (2 * L)) U - enIn R z U)) + (1 + 1 / κ) * ((1 + K / L : ℝ) ^ 2 * (K * R / L : ℝ) ^ 2 * enIn R z U) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hin : ∑ μ, ∑ ν, ∑ x, (if InCube R z x then ‖curl (stp (2 * L)) U μ ν x‖ ^ 2 else 0) = enIn R z U := by
    unfold enIn
    rw [sum_congr rfl fun μ _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [size_sq]
    split_ifs <;> simp
  have hout : ∑ μ, ∑ ν, ∑ x, (if InCube R z x then 0 else ‖curl (stp (2 * L)) U μ ν x‖ ^ 2) = en (stp (2 * L)) U - enIn R z U := by
    rw [← hin, eq_sub_iff_add_eq]
    unfold en
    rw [sum_comm (s := (univ : Finset (Site (2 * L)))), ← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_comm (s := (univ : Finset (Site (2 * L)))), ← sum_add_distrib]
    refine sum_congr rfl fun ν _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  set Eo := en (stp (2 * L)) U - enIn R z U with hEo
  set Ei := enIn R z U with hEi
  have h1 : ∑ o, en (stp (2 * K)) (coarse L K U o) ≤ (2 * K : ℝ) ^ 4 * ((1 + κ) * ((L / K + 1 : ℝ) ^ 4 * Eo) + (1 + 1 / κ) * ((R : ℝ) ^ 2 * ((L / K + 1 : ℝ) ^ 2 * Ei))) := by
    unfold en
    rw [sum_comm]
    calc _ ≤ ∑ _y : Site (2 * K), ((1 + κ) * ((L / K + 1 : ℝ) ^ 4 * Eo) + (1 + 1 / κ) * ((R : ℝ) ^ 2 * ((L / K + 1 : ℝ) ^ 2 * Ei))) := by
          refine sum_le_sum fun y _ => ?_
          rw [sum_comm]
          rw [← hout, ← hin]
          simp only [mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun μ _ => ?_
          rw [sum_comm]
          refine sum_le_sum fun ν _ => ?_
          refine (face_mean hU hL hK hKL hκ R z μ ν y).trans_eq ?_
          simp only [mul_sum, sum_add_distrib]
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h2 : (2 * L : ℝ) ^ 4 * m ≤ ∑ o, en (stp (2 * K)) (coarse L K U o) := by
    have := card_nsmul_le_sum univ (fun o => en (stp (2 * K)) (coarse L K U o)) m fun o _ => hm o
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; exact this
  have h3 : (2 * L : ℝ) ^ 4 * m ≤ (2 * L : ℝ) ^ 4 * ((1 + κ) * ((1 + K / L : ℝ) ^ 4 * Eo) + (1 + 1 / κ) * ((1 + K / L : ℝ) ^ 2 * (K * R / L : ℝ) ^ 2 * Ei)) := by
    refine (h2.trans h1).trans_eq ?_
    field_simp
  exact le_of_mul_le_mul_left h3 (by positivity)

end spread

/-! ## A cheapest field -/

section least

variable (L : ℕ) [NeZero (2 * L)]

/-- The fields with two crossed units. -/
def kin : Set (Site (2 * L) → Fin 4 → Q) := {U | ∃ w w' : ZMod L, Crossed L w w' U}

lemma continuous_en : Continuous fun U : Site (2 * L) → Fin 4 → Q => en (stp (2 * L)) U := by
  unfold en curl
  fun_prop

lemma kin_compact (hL : 0 < L) : IsCompact (kin L) := by
  haveI : NeZero L := ⟨by omega⟩
  have h : kin L = ⋃ w : ZMod L, ⋃ w' : ZMod L, {U | Crossed L w w' U} := by ext U; simp [kin]
  rw [h]
  refine isCompact_iUnion fun w => isCompact_iUnion fun w' => ?_
  have hc : IsCompact {U : Site (2 * L) → Fin 4 → Q | ∀ x μ, U x μ ∈ Metric.sphere (0 : Q) 1} := by
    have := isCompact_univ_pi fun _ : Site (2 * L) => isCompact_univ_pi fun _ : Fin 4 => isCompact_sphere (0 : Q) 1
    convert this using 1
    ext U; simp [Set.mem_pi]
  refine hc.of_isClosed_subset ?_ fun U hU x μ => by simpa using hU.unit x μ
  have : {U : Site (2 * L) → Fin 4 → Q | Crossed L w w' U} = {U | ∀ x μ, ‖U x μ‖ = 1} ∩ {U | ∀ ν x μ, U (x + L • stp (2 * L) ν) μ = dk w w' ν μ x • U x μ} := by
    ext U; exact ⟨fun h => ⟨h.unit, h.deck⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  refine IsClosed.inter ?_ ?_
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun μ => isClosed_eq (by fun_prop) continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun ν => isClosed_iInter fun x => isClosed_iInter fun μ => isClosed_eq (by fun_prop) (by fun_prop)

/-- Four times the least cost, on the double of the block. -/
def low : ℝ := sInf ((fun U => en (stp (2 * L)) U) '' kin L)

variable {L}

lemma en_nonneg (U : Site (2 * L) → Fin 4 → Q) : 0 ≤ en (stp (2 * L)) U := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma low_le {U : Site (2 * L) → Fin 4 → Q} (h : U ∈ kin L) : low L ≤ en (stp (2 * L)) U := csInf_le ⟨0, by rintro _ ⟨V, _, rfl⟩; exact en_nonneg V⟩ ⟨U, h, rfl⟩

lemma low_nonneg : 0 ≤ low L := Real.sInf_nonneg (by rintro _ ⟨V, _, rfl⟩; exact en_nonneg V)

lemma exists_least (hL : 0 < L) (hne : (kin L).Nonempty) : ∃ U ∈ kin L, en (stp (2 * L)) U = low L := by
  obtain ⟨U, hU, h⟩ := (kin_compact L hL).exists_isMinOn hne (continuous_en L).continuousOn
  exact ⟨U, hU, le_antisymm (le_csInf (hne.image _) (by rintro _ ⟨V, hV, rfl⟩; exact h hV)) (low_le hU)⟩

end least

end RH.ClogLimit

end

#print axioms RH.ClogLimit.Crossed.mid
#print axioms RH.ClogLimit.Crossed.coarse
#print axioms RH.ClogLimit.spread
#print axioms RH.ClogLimit.exists_least
