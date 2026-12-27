import Vendor.Whole.Dec26.LightCoupling.OneUnit
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# The round of twelve, and the twelve contacts ringing into the neighbours

Tom, 2026-12-26, to "why does the count stop at the eleventh harmonic": "it doesn't stop but it doubles every 12"; "because it resonating into its neighboars". `RH.OneUnit` had `144 − 7 = 137` with the stop put in by hand. Both sentences can be
checked, and both hold in the form below.

**The round.** A cube has turns by a half, a third and a quarter, and twelve is the first number all three divide.
* `twoCos_add_twelve`: no turn of the cube tells the wave `m` around its axis from the wave `m + 12`.
* `closes_iff`: the harmonics below `L` make up whole copies of the cube's 24 turns, with every turn's trace zero, exactly when `12 ∣ L`. So `0 … 11`, 144 modes, six copies, is the first full round.
* `mult_add_twelve`: twelve degrees further on, every pattern of signs comes back with one more mode, the parity allowing. It goes on without end.
* `symmetric_is_modular`: the number of modes of degree `ℓ` that no move of the cube changes is the dimension of the modular forms of weight `ℓ` for `SL₂(ℤ)`, at every `ℓ`. `doubles_at_twelve`: it is at most one all through the first round and becomes
  two at twelve, where the first cusp form, the discriminant, comes in. That is what doubles at twelve.
* `left_after_rounds`: after `n` rounds the count that leaves out the signed modes is `135 n² + 2 n`: `137`, `544`, `1221`, …; for each `n²` it is `137, 136, 135⅔, …`, down to `135`. So `137` belongs to the first round only.

**The ringing: no stop is needed.** A cell of the close packing touches twelve neighbours. A ripple that comes in at one contact and rings out at another is a number for each pair, `12 × 12 = 144`.
* `ringing_seven`: by the same rule as in `RH.OneUnit`, the patterns that the cube's 48 moves send to plus or minus themselves, five carry no sign and seven do: `144 − 7 = 137` (`ringing_137`), with no harmonic and no cap in it.
* `ringing_five`: the five are the five angles between two contacts, `0°, 60°, 90°, 120°, 180°`.
* `signed_never_straight`: a signed pattern is zero from a contact to itself and from a contact to the opposite one. It never goes back and never goes straight through; it always turns off to another neighbour.
* `other_packings`: eight neighbours leave `64 − 4 = 60`, six leave `36 − 1 = 35`. Only the twelve give `137`.
The 144 as pairs of twelve is in the tree since 2026-11-17 on another set of twelve, the links of the coarse loop (`YMGap.CoarseLoopPairs`, Tom: "Pairs of its 12 links"), where the seven are plaquettes. Whether those seven are these seven is not
checked.

**What is still put in.** Why a pattern that carries a sign holds no share of the unit. And the two counts are not two witnesses: 144 modes on which the twelve turns of the tetrahedron move freely have twelve one-fold patterns in either
picture (`144/12`); only the split of the twelve into five and seven is counted twice. The `1/240` and the hopping by `B₂(167)` are as in `RH.OneUnit`, and so is the miss, `3.35·10⁻⁵`.

**Not the running of `α`.** Doubling the round takes the count for each cell from `137` to `136` to `135½`, half as much each time. The inverse coupling of light falls by the same amount
at every doubling of the energy, as long as no new charged particle comes in. The rounds are not that.

**Triviality check.** The counts are the character formula over the 48 moves, by `decide`; that the formula counts the patterns is the standard fact and is not proved here. `symmetric_is_modular` is two generating functions being equal,
`1/((1 − t⁴)(1 − t⁶))`, met here as two counts with period twelve.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwelveRound

open RH.OneUnit Finset
open scoped MatrixGroups

/-! ### The round -/

/-- **No turn of the cube tells the wave `m` from the wave `m + 12`.** -/
theorem twoCos_add_twelve (k : ℕ) (m : ℤ) : twoCos k (m + 12) = twoCos k m := by
  rcases k with _ | _ | _ | _ | _ | k
  · rfl
  · rfl
  · have h : (m + 12) % 2 = m % 2 := by omega
    simp [twoCos, h]
  · have h : (m + 12) % 3 = m % 3 := by omega
    simp [twoCos, h]
  · have h : (m + 12) % 4 = m % 4 := by omega
    simp [twoCos, h]
  · rfl

lemma turn_succ (k ℓ : ℕ) : turn k (ℓ + 1) = turn k ℓ + twoCos k (ℓ + 1) + twoCos k (-(ℓ + 1)) := by
  unfold turn
  have e : Finset.Icc (-((ℓ + 1 : ℕ) : ℤ)) ((ℓ + 1 : ℕ) : ℤ) = insert ((ℓ : ℤ) + 1) (insert (-((ℓ : ℤ) + 1)) (Finset.Icc (-(ℓ : ℤ)) ℓ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
  rw [e, Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma turn_one (ℓ : ℕ) : turn 1 ℓ = 4 * ℓ + 2 := by
  induction ℓ with
  | zero => decide
  | succ n ih => rw [turn_succ, ih]; simp only [twoCos]; push_cast; ring

lemma turn_two (ℓ : ℕ) : turn 2 ℓ = if ℓ % 2 = 0 then 2 else -2 := by
  induction ℓ with
  | zero => decide
  | succ n ih => rw [turn_succ, ih]; simp only [twoCos]; split_ifs <;> omega

lemma turn_three (ℓ : ℕ) : turn 3 ℓ = if ℓ % 3 = 0 then 2 else if ℓ % 3 = 1 then 0 else -2 := by
  induction ℓ with
  | zero => decide
  | succ n ih => rw [turn_succ, ih]; simp only [twoCos]; split_ifs <;> omega

lemma turn_four (ℓ : ℕ) : turn 4 ℓ = if ℓ % 4 = 0 ∨ ℓ % 4 = 1 then 2 else -2 := by
  induction ℓ with
  | zero => decide
  | succ n ih => rw [turn_succ, ih]; simp only [twoCos]; split_ifs <;> omega

lemma sum_two (L : ℕ) : ∑ ℓ ∈ range L, turn 2 ℓ = if L % 2 = 0 then 0 else 2 := by
  induction L with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih, turn_two]; split_ifs <;> omega

lemma sum_three (L : ℕ) : ∑ ℓ ∈ range L, turn 3 ℓ = if L % 3 = 0 then 0 else 2 := by
  induction L with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih, turn_three]; split_ifs <;> omega

lemma sum_four (L : ℕ) : ∑ ℓ ∈ range L, turn 4 ℓ = if L % 4 = 0 then 0 else if L % 4 = 2 then 4 else 2 := by
  induction L with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih, turn_four]; split_ifs <;> omega

/-- **The round closes at twelve**: the harmonics below `L` make up whole copies of the cube's turns, with the total trace of every half, third and quarter turn zero, exactly when `12` divides `L`. -/
theorem closes_iff (L : ℕ) : (∑ ℓ ∈ range L, turn 2 ℓ = 0 ∧ ∑ ℓ ∈ range L, turn 3 ℓ = 0 ∧ ∑ ℓ ∈ range L, turn 4 ℓ = 0) ↔ 12 ∣ L := by
  rw [sum_two, sum_three, sum_four]
  constructor
  · rintro ⟨h2, h3, h4⟩
    split_ifs at h2 h3 h4 <;> omega
  · intro h
    refine ⟨if_pos (by omega), if_pos (by omega), if_pos (by omega)⟩

lemma count_add_twelve (ε δ : ℤ) (ℓ : ℕ) : count96 ε δ (ℓ + 12) = count96 ε δ ℓ + 48 * (1 + ε * (-1) ^ ℓ) := by
  have h2 : turn 2 (ℓ + 12) = turn 2 ℓ := by rw [turn_two, turn_two, show (ℓ + 12) % 2 = ℓ % 2 by omega]
  have h3 : turn 3 (ℓ + 12) = turn 3 ℓ := by rw [turn_three, turn_three, show (ℓ + 12) % 3 = ℓ % 3 by omega]
  have h4 : turn 4 (ℓ + 12) = turn 4 ℓ := by rw [turn_four, turn_four, show (ℓ + 12) % 4 = ℓ % 4 by omega]
  have h1 : turn 1 (ℓ + 12) = turn 1 ℓ + 48 := by rw [turn_one, turn_one]; push_cast; ring
  unfold count96
  rw [h1, h2, h3, h4, pow_add]; ring

/-- **It does not stop**: twelve degrees on, every pattern of signs has one more mode, where the parity allows it. -/
theorem mult_add_twelve (ε δ : ℤ) (ℓ : ℕ) : (ε * (-1) ^ ℓ = 1 → mult ε δ (ℓ + 12) = mult ε δ ℓ + 1) ∧ (ε * (-1) ^ ℓ = -1 → mult ε δ (ℓ + 12) = mult ε δ ℓ) := by
  unfold mult
  rw [count_add_twelve]
  constructor <;> intro h <;> rw [h] <;> omega

/-- The modes no move of the cube changes, in closed form. -/
lemma symmetric_closed (ℓ : ℕ) : mult 1 1 ℓ = if ℓ % 2 = 1 then 0 else if ℓ % 12 = 2 then (ℓ / 12 : ℕ) else (ℓ / 12 : ℕ) + 1 := by
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    rcases lt_or_ge ℓ 12 with h | h
    · interval_cases ℓ <;> decide +kernel
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
      have := ih n (by omega)
      rcases Nat.even_or_odd n with hn | hn
      · rw [(mult_add_twelve 1 1 n).1 (by rw [hn.neg_one_pow]; norm_num), this]
        have := Nat.even_iff.1 hn
        split_ifs <;> omega
      · rw [(mult_add_twelve 1 1 n).2 (by rw [hn.neg_one_pow]; norm_num), this]
        have := Nat.odd_iff.1 hn
        split_ifs <;> omega

/-- **The modes the cube leaves alone are counted by modular forms**: at every degree `ℓ` there are as many as the dimension of the forms of weight `ℓ` for `SL₂(ℤ)`. -/
theorem symmetric_is_modular (ℓ : ℕ) : mult 1 1 ℓ = Module.finrank ℂ (ModularForm 𝒮ℒ (ℓ : ℤ)) := by
  rw [symmetric_closed]
  rcases Nat.even_or_odd ℓ with h | h
  · have h0 := Nat.even_iff.1 h
    have hr := ModularForm.dimension_level_one ℓ h
    have hf : Module.finrank ℂ (ModularForm 𝒮ℒ (ℓ : ℤ)) = if ℓ % 12 = 2 then ℓ / 12 else ℓ / 12 + 1 := by
      apply Module.finrank_eq_of_rank_eq
      rw [hr]
      by_cases h2 : ℓ % 12 = 2
      · rw [if_pos h2, if_pos (by simpa [Nat.ModEq] using h2)]
      · rw [if_neg h2, if_neg (by simpa [Nat.ModEq] using h2)]
    rw [hf, if_neg (by omega)]
  · have hr := ModularForm.levelOne_odd_weight_rank_zero (k := (ℓ : ℤ)) (by exact_mod_cast h)
    rw [if_pos (Nat.odd_iff.1 h), Module.finrank, hr]; simp

/-- **What doubles at twelve**: all through the first round a degree has at most one mode the cube leaves alone; at twelve it has two. -/
theorem doubles_at_twelve : (∀ ℓ < 12, mult 1 1 ℓ ≤ 1) ∧ mult 1 1 12 = 2 := by
  constructor
  · intro ℓ h; rw [symmetric_closed]; split_ifs <;> omega
  · rw [symmetric_closed]; norm_num

/-- The modes of degree `ℓ` that carry a sign. -/
def signed (ℓ : ℕ) : ℤ := mult 1 (-1) ℓ + mult (-1) 1 ℓ + mult (-1) (-1) ℓ

lemma signed_add_twelve (ℓ : ℕ) : signed (ℓ + 12) = signed ℓ + if ℓ % 2 = 0 then 1 else 2 := by
  unfold signed
  rcases Nat.even_or_odd ℓ with h | h
  · rw [(mult_add_twelve 1 (-1) ℓ).1 (by rw [h.neg_one_pow]; norm_num), (mult_add_twelve (-1) 1 ℓ).2 (by rw [h.neg_one_pow]; norm_num), (mult_add_twelve (-1) (-1) ℓ).2 (by rw [h.neg_one_pow]; norm_num),
      if_pos (Nat.even_iff.1 h)]; ring
  · rw [(mult_add_twelve 1 (-1) ℓ).2 (by rw [h.neg_one_pow]; norm_num), (mult_add_twelve (-1) 1 ℓ).1 (by rw [h.neg_one_pow]; norm_num), (mult_add_twelve (-1) (-1) ℓ).1 (by rw [h.neg_one_pow]; norm_num),
      if_neg (by have := Nat.odd_iff.1 h; omega)]; ring

lemma signed_round (n : ℕ) : ∑ ℓ ∈ range 12, signed (12 * n + ℓ) = 7 + 18 * n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have e : ∀ ℓ ∈ range 12, signed (12 * (n + 1) + ℓ) = signed (12 * n + ℓ) + if ℓ % 2 = 0 then 1 else 2 := fun ℓ _ => by
      rw [show 12 * (n + 1) + ℓ = (12 * n + ℓ) + 12 by ring, signed_add_twelve, show (12 * n + ℓ) % 2 = ℓ % 2 by omega]
    rw [sum_congr rfl e, sum_add_distrib, ih]
    have : ∑ ℓ ∈ range 12, (if ℓ % 2 = 0 then (1 : ℤ) else 2) = 18 := by decide
    rw [this]; push_cast; ring

/-- **After `n` rounds**: `(12 n)²` modes, of which `135 n² + 2 n` carry no sign or are not one-fold. `137` is the first round's. -/
theorem left_after_rounds (n : ℕ) : ∑ ℓ ∈ range (12 * n), ((2 * ℓ + 1 : ℤ) - signed ℓ) = 135 * n ^ 2 + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 12 * (n + 1) = 12 * n + 12 by ring, sum_range_add, ih, sum_sub_distrib, signed_round]
    simp only [sum_range_succ, sum_range_zero]; push_cast; ring

/-! ### The ringing -/

/-- The cube's 48 moves: a permutation of the three axes and a sign on each. -/
abbrev Move := Equiv.Perm (Fin 3) × (Fin 3 → ℤˣ)

/-- A move applied to a direction. -/
def move (g : Move) (v : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => (g.2 i : ℤ) * v (g.1 i)

/-- The one-fold patterns: `a` for a sign in the mirrors `z → −z`, `b` for a sign in the mirrors `x ↔ y`. -/
def sgn (a b : ℕ) (g : Move) : ℤ := (∏ i, (g.2 i : ℤ)) ^ a * (Equiv.Perm.sign g.1 : ℤ) ^ b

/-- The directions with entries `0, ±1` and `k` entries not zero: `k = 1` the six faces, `2` the twelve contacts of the close packing, `3` the eight corners. -/
def contacts (k : ℕ) : Finset (Fin 3 → ℤ) := (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter fun v => ∑ i, v i * v i = k

/-- 48 times the number of ringing patterns, a number for each ordered pair of contacts, that the moves change by the sign `sgn a b`: by the character formula, a move counts the pairs it leaves in place. -/
def ring48 (k a b : ℕ) : ℤ := ∑ g : Move, sgn a b g * (((contacts k).filter fun v => move g v = v).card : ℤ) ^ 2

/-- **Twelve contacts ringing into twelve**: of the `144` one-fold patterns five carry no sign and seven do: three flip in the mirrors `x ↔ y` only, two in the mirrors `z → −z` only, two in both. -/
theorem ringing_seven : (contacts 2).card = 12 ∧ ring48 2 0 0 = 48 * 5 ∧ ring48 2 0 1 = 48 * 3 ∧ ring48 2 1 0 = 48 * 2 ∧ ring48 2 1 1 = 48 * 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`137` with no cap**: the pairs of contacts, less the signed patterns. -/
theorem ringing_137 : ((contacts 2).card : ℤ) ^ 2 - (ring48 2 0 1 + ring48 2 1 0 + ring48 2 1 1) / 48 = 137 := by
  obtain ⟨h, -, h1, h2, h3⟩ := ringing_seven
  rw [h, h1, h2, h3]; norm_num

/-- The five patterns without a sign are the five angles between two contacts. -/
theorem ringing_five : ((contacts 2 ×ˢ contacts 2).image fun p => ∑ i, p.1 i * p.2 i) = {-2, -1, 0, 1, 2} := by decide +kernel

/-- **The other packings**: eight neighbours leave `60`, six leave `35`. -/
theorem other_packings :
    ((contacts 3).card : ℤ) ^ 2 - (ring48 3 0 1 + ring48 3 1 0 + ring48 3 1 1) / 48 = 60 ∧ ((contacts 1).card : ℤ) ^ 2 - (ring48 1 0 1 + ring48 1 1 0 + ring48 1 1 1) / 48 = 35 := by
  constructor <;> decide +kernel

/-- **A signed pattern never goes back and never goes straight through.** The two mirrors that hold the contact `(1, 1, 0)` hold the opposite one too; if either flips the pattern, the pattern is its own negative on both pairs. -/
theorem signed_never_straight (F : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (ε δ : ℝ) (hz : ∀ u v, F ![u 0, u 1, -u 2] ![v 0, v 1, -v 2] = ε * F u v) (hs : ∀ u v, F ![u 1, u 0, u 2] ![v 1, v 0, v 2] = δ * F u v)
    (h : ε = -1 ∨ δ = -1) : F ![1, 1, 0] ![1, 1, 0] = 0 ∧ F ![1, 1, 0] ![-1, -1, 0] = 0 := by
  have z1 := hz ![1, 1, 0] ![1, 1, 0]
  have z2 := hz ![1, 1, 0] ![-1, -1, 0]
  have s1 := hs ![1, 1, 0] ![1, 1, 0]
  have s2 := hs ![1, 1, 0] ![-1, -1, 0]
  simp at z1 z2 s1 s2
  rcases h with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith

end RH.TwelveRound

end
