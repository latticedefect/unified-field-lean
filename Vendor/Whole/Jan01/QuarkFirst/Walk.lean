import Mathlib

/-!
# The walk on the colours of `SU(3)` keeps the order

The colours of `SU(3)` are the pairs `(p, q)`; the quark is `(1, 0)`, the antiquark `(0, 1)`, and `(p, q)` has `(p+1)(q+1)(p+q+2)/2` components. Joining a
quark to `(p, q)` gives `(p+1, q)`, `(p-1, q+1)`, `(p, q-1)`, and an antiquark the mirror of these. `st f (p, q)` is `f` at `(p, q)` plus one sixth of its sum over
these six, each with the number of its components over that of `(p, q)`.

* **`anti_st`**: if `f` falls in `p` and in `q`, so does `st f`. It is two inequalities: the weight of the neighbours with more `q` grows with `p` (`raise_le`), and that
  of the neighbours with less `q` falls (`lower_le`).
* `walk`: the walk from the empty colour; **`walk_le_quark`**: after any number of steps no colour but the empty one has more than the quark.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QuarkFirst

/-- The weights of the three neighbours that a quark gives. -/
def w1 (p q : ℕ) : ℝ := (p + 2) * (p + q + 3) / ((p + 1) * (p + q + 2))
def w2 (p q : ℕ) : ℝ := p * (q + 2) / ((p + 1) * (q + 1))
def w3 (p q : ℕ) : ℝ := q * (p + q + 1) / ((q + 1) * (p + q + 2))

theorem w1_nonneg (p q : ℕ) : 0 ≤ w1 p q := by unfold w1; positivity
theorem w2_nonneg (p q : ℕ) : 0 ≤ w2 p q := by unfold w2; positivity
theorem w3_nonneg (p q : ℕ) : 0 ≤ w3 p q := by unfold w3; positivity

/-- What a quark gives. -/
def up (f : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ := w1 p q * f (p + 1) q + w2 p q * f (p - 1) (q + 1) + w3 p q * f p (q - 1)
/-- What an antiquark gives. -/
def dn (f : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ := w1 q p * f p (q + 1) + w2 q p * f (p + 1) (q - 1) + w3 q p * f (p - 1) q

/-- One step of the walk, with a rest. -/
def st (f : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ := f p q + (up f p q + dn f p q) / 6

/-- It falls in both directions. -/
def Anti (f : ℕ → ℕ → ℝ) : Prop := (∀ p q, f (p + 1) q ≤ f p q) ∧ ∀ p q, f p (q + 1) ≤ f p q

theorem raise_le (p q : ℕ) : w2 p q + w1 q p ≤ w2 (p + 1) q + w1 q (p + 1) := by
  have e : w2 (p + 1) q + w1 q (p + 1) - (w2 p q + w1 q p) =
      (q + 2) / (q + 1) * (1 / ((p + 1) * (p + 2)) - 1 / ((p + q + 2) * (p + q + 3))) := by
    unfold w1 w2; push_cast; field_simp; ring
  have h : (1 : ℝ) / ((p + q + 2) * (p + q + 3)) ≤ 1 / ((p + 1) * (p + 2)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith [mul_nonneg hp hq]
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (q + 2) / (q + 1)) (sub_nonneg.2 h)
  linarith

theorem lower_le (p q : ℕ) : w3 (p + 1) q + w2 q (p + 1) ≤ w3 p q + w2 q p := by
  have e : w3 p q + w2 q p - (w3 (p + 1) q + w2 q (p + 1)) =
      q / (q + 1) * (1 / ((p + 1) * (p + 2)) - 1 / ((p + q + 2) * (p + q + 3))) := by
    unfold w2 w3; push_cast; field_simp; ring
  have h : (1 : ℝ) / ((p + q + 2) * (p + q + 3)) ≤ 1 / ((p + 1) * (p + 2)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith [mul_nonneg hp hq]
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ q / (q + 1)) (sub_nonneg.2 h)
  linarith

theorem w3_le_one (p q : ℕ) : w3 p q ≤ 1 := by
  unfold w3
  rw [div_le_one (by positivity)]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

/-- The weights add up to six. -/
theorem w_sum (p q : ℕ) : w1 p q + w2 p q + w3 p q = 3 := by unfold w1 w2 w3; field_simp; ring

theorem anti_st_left {f : ℕ → ℕ → ℝ} (hf : Anti f) (p q : ℕ) : st f (p + 1) q ≤ st f p q := by
  have a1 : f p (q + 1) ≤ f (p - 1) (q + 1) := by
    rcases p with _ | p
    · exact le_rfl
    · exact hf.1 p (q + 1)
  have a2 := hf.1 p (q + 1)
  have a3 : f (p + 1) (q - 1) ≤ f p (q - 1) := hf.1 p (q - 1)
  have a4 := hf.1 (p + 1) (q - 1)
  have a5 : f p q ≤ f (p - 1) q := by
    rcases p with _ | p
    · exact le_rfl
    · exact hf.1 p q
  have a6 := hf.1 p q
  have a7 := hf.1 (p + 1) q
  have b1 : f (p + 1) q ≤ f (p + 1) (q - 1) := by
    rcases q with _ | q
    · exact le_rfl
    · exact hf.2 (p + 1) q
  have b2 : f p (q + 1) ≤ f p q := hf.2 p q
  have hr := raise_le p q
  have hl := lower_le p q
  have hv : w3 q (p + 1) ≤ 1 := w3_le_one q (p + 1)
  have s1 := w_sum p q
  have s2 := w_sum (p + 1) q
  have s3 := w_sum q p
  have s4 := w_sum q (p + 1)
  have n1 := w1_nonneg p q
  have n2 := w2_nonneg p q
  have n3 := w3_nonneg p q
  have n4 := w1_nonneg q p
  have n5 := w2_nonneg q p
  have n6 := w3_nonneg q p
  have m1 := w1_nonneg (p + 1) q
  have m2 := w2_nonneg (p + 1) q
  have m3 := w3_nonneg (p + 1) q
  have m4 := w1_nonneg q (p + 1)
  have m5 := w2_nonneg q (p + 1)
  have m6 := w3_nonneg q (p + 1)
  -- the row above, the row below, the row itself
  have R1 : w2 p q * f p (q + 1) ≤ w2 p q * f (p - 1) (q + 1) := mul_le_mul_of_nonneg_left a1 n2
  have R2 : w1 q (p + 1) * f (p + 1) (q + 1) ≤ w1 q (p + 1) * f p (q + 1) := mul_le_mul_of_nonneg_left a2 m4
  have L1 : w3 p q * f (p + 1) (q - 1) ≤ w3 p q * f p (q - 1) := mul_le_mul_of_nonneg_left a3 n3
  have L2 : w2 q (p + 1) * f (p + 1 + 1) (q - 1) ≤ w2 q (p + 1) * f (p + 1) (q - 1) := mul_le_mul_of_nonneg_left a4 m5
  have M1 : w3 q p * f p q ≤ w3 q p * f (p - 1) q := mul_le_mul_of_nonneg_left a5 n6
  have M2 : w1 (p + 1) q * f (p + 1 + 1) q ≤ w1 (p + 1) q * f (p + 1) q := mul_le_mul_of_nonneg_left a7 m1
  set r := w2 (p + 1) q + w1 q (p + 1) - (w2 p q + w1 q p) with hrd
  set s := w3 p q + w2 q p - (w3 (p + 1) q + w2 q (p + 1)) with hsd
  have hr0 : 0 ≤ r := by rw [hrd]; linarith
  have hs0 : 0 ≤ s := by rw [hsd]; linarith
  have E1 : r * f p (q + 1) ≤ r * f p q := mul_le_mul_of_nonneg_left b2 hr0
  have E2 : s * f (p + 1) q ≤ s * f (p + 1) (q - 1) := mul_le_mul_of_nonneg_left b1 hs0
  -- what is left is a multiple of `f p q - f (p+1) q`
  have hk : 0 ≤ 6 + w3 q p - w3 q (p + 1) - r := by
    have h1 : w1 q (p + 1) ≤ 3 := by linarith
    have h2 : w2 (p + 1) q ≤ 3 := by linarith
    have h3 : w2 (p + 1) q + w1 q (p + 1) ≤ 5 := by
      have e1 : w2 (p + 1) q ≤ 2 := by
        unfold w2; rw [div_le_iff₀ (by positivity)]; push_cast
        have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        nlinarith [mul_nonneg hp hq]
      linarith
    rw [hrd]; linarith
  have E3 : (6 + w3 q p - w3 q (p + 1) - r) * f (p + 1) q ≤ (6 + w3 q p - w3 q (p + 1) - r) * f p q := mul_le_mul_of_nonneg_left a6 hk
  have key : 0 ≤ 6 * (st f p q - st f (p + 1) q) := by
    have e : 6 * (st f p q - st f (p + 1) q) =
        6 * f p q + (w1 p q * f (p + 1) q + w2 p q * f (p - 1) (q + 1) + w3 p q * f p (q - 1)) + (w1 q p * f p (q + 1) + w2 q p * f (p + 1) (q - 1) + w3 q p * f (p - 1) q)
        - (6 * f (p + 1) q + (w1 (p + 1) q * f (p + 1 + 1) q + w2 (p + 1) q * f p (q + 1) + w3 (p + 1) q * f (p + 1) (q - 1)) +
            (w1 q (p + 1) * f (p + 1) (q + 1) + w2 q (p + 1) * f (p + 1 + 1) (q - 1) + w3 q (p + 1) * f p q)) := by
      unfold st up dn; simp only [Nat.add_sub_cancel]; ring
    rw [e]
    have t1 : w2 p q * f p (q + 1) + w1 q p * f p (q + 1) - w2 (p + 1) q * f p (q + 1) - w1 q (p + 1) * f p (q + 1) = -(r * f p (q + 1)) := by rw [hrd]; ring
    have t2 : w3 p q * f (p + 1) (q - 1) + w2 q p * f (p + 1) (q - 1) - w3 (p + 1) q * f (p + 1) (q - 1) - w2 q (p + 1) * f (p + 1) (q - 1) =
        s * f (p + 1) (q - 1) := by rw [hsd]; ring
    have t3 : 6 * f p q + w3 q p * f p q - w3 q (p + 1) * f p q - r * f p q + s * f (p + 1) q + w1 p q * f (p + 1) q - w1 (p + 1) q * f (p + 1) q - 6 * f (p + 1) q =
        (6 + w3 q p - w3 q (p + 1) - r) * f p q - (6 + w3 q p - w3 q (p + 1) - r) * f (p + 1) q := by
      have : w1 p q - w1 (p + 1) q = w3 q (p + 1) - w3 q p + r - s := by rw [hrd, hsd]; linarith
      linear_combination (f (p + 1) q) * this
    linarith
  linarith

/-- The mirror. -/
def sw (f : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ := f q p

theorem st_sw (f : ℕ → ℕ → ℝ) (p q : ℕ) : st (sw f) q p = st f p q := by unfold st up dn sw; ring

/-- **The walk keeps the order.** -/
theorem anti_st {f : ℕ → ℕ → ℝ} (hf : Anti f) : Anti (st f) := by
  refine ⟨anti_st_left hf, fun p q => ?_⟩
  have h := anti_st_left (f := sw f) ⟨fun a b => hf.2 b a, fun a b => hf.1 b a⟩ q p
  rwa [st_sw, st_sw] at h

/-- The walk from the empty colour. -/
def walk : ℕ → ℕ → ℕ → ℝ
  | 0 => fun p q => if p = 0 ∧ q = 0 then 1 else 0
  | m + 1 => st (walk m)

theorem walk_anti (m : ℕ) : Anti (walk m) := by
  induction m with
  | zero =>
    refine ⟨fun p q => ?_, fun p q => ?_⟩
    · show (if p + 1 = 0 ∧ q = 0 then (1 : ℝ) else 0) ≤ if p = 0 ∧ q = 0 then 1 else 0
      rw [if_neg (by omega)]; split_ifs <;> norm_num
    · show (if p = 0 ∧ q + 1 = 0 then (1 : ℝ) else 0) ≤ if p = 0 ∧ q = 0 then 1 else 0
      rw [if_neg (by omega)]; split_ifs <;> norm_num
  | succ m ih => exact anti_st ih

theorem walk_nonneg (m p q : ℕ) : 0 ≤ walk m p q := by
  induction m generalizing p q with
  | zero => show (0 : ℝ) ≤ if p = 0 ∧ q = 0 then 1 else 0; split_ifs <;> norm_num
  | succ m ih =>
    show 0 ≤ st (walk m) p q
    unfold st up dn
    have := w1_nonneg p q; have := w2_nonneg p q; have := w3_nonneg p q
    have := w1_nonneg q p; have := w2_nonneg q p; have := w3_nonneg q p
    have := ih p q; have := ih (p + 1) q; have := ih (p - 1) (q + 1); have := ih p (q - 1)
    have := ih p (q + 1); have := ih (p + 1) (q - 1); have := ih (p - 1) q
    positivity

theorem walk_symm (m p q : ℕ) : walk m p q = walk m q p := by
  induction m generalizing p q with
  | zero => show (if p = 0 ∧ q = 0 then (1 : ℝ) else 0) = if q = 0 ∧ p = 0 then 1 else 0; simp only [and_comm]
  | succ m ih =>
    show st (walk m) p q = st (walk m) q p
    have : sw (walk m) = walk m := funext fun a => funext fun b => ih b a
    rw [← st_sw, this]

theorem anti_le {f : ℕ → ℕ → ℝ} (hf : Anti f) {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') : f p' q' ≤ f p q :=
  (antitone_nat_of_succ_le (f := fun a => f a q') (fun a => hf.1 a q') hp).trans (antitone_nat_of_succ_le (f := fun b => f p b) (fun b => hf.2 p b) hq)

/-- **No colour but the empty one is ahead of the quark.** -/
theorem walk_le_quark (m : ℕ) {p q : ℕ} (h : ¬ (p = 0 ∧ q = 0)) : walk m p q ≤ walk m 1 0 := by
  by_cases hp : p = 0
  · rw [walk_symm m 1 0]
    exact anti_le (walk_anti m) (Nat.zero_le _) (by omega)
  · exact anti_le (walk_anti m) (by omega) (Nat.zero_le _)

end RH.QuarkFirst
