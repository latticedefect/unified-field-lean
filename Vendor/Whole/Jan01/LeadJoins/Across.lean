import Vendor.Whole.Dec31.CascadeBoxes.TwentyNumbers

/-!
# Einstein's equation: every plane bends as much as the plane across from it

**In plain words.** In four dimensions every plane has one plane across from it. The curvature takes a plane and gives a turn in planes. Einstein's equation with some `Λ` says exactly that it does not matter whether one goes across
before or after. In particular the plane of two directions bends as much as the plane of the other two.

* `lc`: the sign of four different directions, `0` if two agree. `acrossL`, `acrossR`: the curvature with its first, or its second, pair of directions taken across.
* **`across_iff`**: for a curvature `R` and any signs `ε` of the metric, `acrossL = acrossR` iff Ricci's tensor is `λ` times the metric for some `λ`.
* `planes_across`: then `ε₀ε₁ R₀₁₀₁ = ε₂ε₃ R₂₃₂₃`, and so for the other two pairs.
* `Nine`: the nine equations that both sides come to.

At one point, in a frame where the metric is the signs `ε`; `RH.CascadeBoxes.ricL` is Ricci's tensor there. The two hands of `Dec26/DiracTwistor/TwoHands.lean` are the two halves that going across keeps apart. The question is that of
`PatchConnection.dual_iff` (github.com/emad-ii/physics). Used by name: `Curv`, `ricL`, `dec`, `rd`, `rd_dec`, `rd_inj`, `dec_mem`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeadJoins

open RH.CascadeBoxes

/-- The sign of four directions. -/
def lc (a b c d : Fin 4) : ℝ := ((b : ℕ) - (a : ℕ) : ℝ) * ((c : ℕ) - (a : ℕ)) * ((d : ℕ) - (a : ℕ)) * ((c : ℕ) - (b : ℕ)) * ((d : ℕ) - (b : ℕ)) * ((d : ℕ) - (c : ℕ)) / 12

/-- The curvature with its first pair of directions taken across. -/
def acrossL (ε : Fin 4 → ℝ) (R : T4) : T4 := fun a b c d => 1 / 2 * ∑ e, ∑ f, ε e * ε f * lc a b e f * R e f c d

/-- The curvature with its second pair of directions taken across. -/
def acrossR (ε : Fin 4 → ℝ) (R : T4) : T4 := fun a b c d => 1 / 2 * ∑ e, ∑ f, ε e * ε f * lc c d e f * R a b e f

/-- Every curvature is written by its twenty numbers. -/
theorem exists_dec (R : Curv) : ∃ c, R.1 = dec c := by
  refine ⟨rd R.1, ?_⟩
  have h := rd_inj (Curv.sub_mem R.2 (dec_mem (rd R.1))) (by rw [map_sub, rd_dec, sub_self])
  exact sub_eq_zero.1 h

/-- **The nine equations**: three for the planes, six for the turns from one plane into another. -/
structure Nine (ε : Fin 4 → ℝ) (c : Fin 20 → ℝ) : Prop where
  p1 : ε 2 * ε 3 * c 19 = ε 0 * ε 1 * c 0
  p2 : ε 1 * ε 3 * c 17 = ε 0 * ε 2 * c 6
  p3 : ε 1 * ε 2 * c 14 = ε 0 * ε 3 * c 11
  t1 : ε 2 * ε 3 * c 10 = -(ε 1 * ε 3 * c 4)
  t2 : ε 2 * ε 3 * c 13 = ε 1 * ε 2 * c 3
  t3 : -(ε 1 * ε 3 * c 12) = ε 1 * ε 2 * c 8
  t4 : ε 2 * ε 3 * c 16 = ε 0 * ε 3 * c 2
  t5 : ε 2 * ε 3 * c 18 = -(ε 0 * ε 2 * c 1)
  t6 : -(ε 1 * ε 3 * c 15) = ε 0 * ε 3 * c 7

/-- The signs of the pairs, written out. -/
theorem sn_val : (sn 0 0 : ℝ) = 0 ∧ (sn 0 1 : ℝ) = 1 ∧ (sn 0 2 : ℝ) = 1 ∧ (sn 0 3 : ℝ) = 1 ∧ (sn 1 0 : ℝ) = -1 ∧ (sn 1 1 : ℝ) = 0 ∧ (sn 1 2 : ℝ) = 1 ∧ (sn 1 3 : ℝ) = 1 ∧ (sn 2 0 : ℝ) = -1 ∧ (sn 2 1 : ℝ) = -1 ∧ (sn 2 2 : ℝ) = 0 ∧ (sn 2 3 : ℝ) = 1 ∧ (sn 3 0 : ℝ) = -1 ∧ (sn 3 1 : ℝ) = -1 ∧ (sn 3 2 : ℝ) = -1 ∧ (sn 3 3 : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [show sn 0 0 = 0 from rfl, show sn 0 1 = 1 from rfl, show sn 0 2 = 1 from rfl, show sn 0 3 = 1 from rfl, show sn 1 0 = -1 from rfl, show sn 1 1 = 0 from rfl, show sn 1 2 = 1 from rfl, show sn 1 3 = 1 from rfl, show sn 2 0 = -1 from rfl, show sn 2 1 = -1 from rfl, show sn 2 2 = 0 from rfl, show sn 2 3 = 1 from rfl, show sn 3 0 = -1 from rfl, show sn 3 1 = -1 from rfl, show sn 3 2 = -1 from rfl, show sn 3 3 = 0 from rfl]

/-- The places of the pairs, written out. -/
theorem pl_val : pl 0 0 = 0 ∧ pl 0 1 = 0 ∧ pl 0 2 = 1 ∧ pl 0 3 = 2 ∧ pl 1 0 = 0 ∧ pl 1 1 = 0 ∧ pl 1 2 = 3 ∧ pl 1 3 = 4 ∧ pl 2 0 = 1 ∧ pl 2 1 = 3 ∧ pl 2 2 = 0 ∧ pl 2 3 = 5 ∧ pl 3 0 = 2 ∧ pl 3 1 = 4 ∧ pl 3 2 = 5 ∧ pl 3 3 = 0 := by decide

/-- The table, written out. -/
theorem tab_val (c : Fin 20 → ℝ) : tab c 0 0 = c 0 ∧ tab c 0 1 = c 1 ∧ tab c 0 2 = c 2 ∧ tab c 0 3 = c 3 ∧ tab c 0 4 = c 4 ∧ tab c 0 5 = c 5 ∧ tab c 1 0 = c 1 ∧ tab c 1 1 = c 6 ∧ tab c 1 2 = c 7 ∧ tab c 1 3 = c 8 ∧ tab c 1 4 = c 9 ∧ tab c 1 5 = c 10 ∧ tab c 2 0 = c 2 ∧ tab c 2 1 = c 7 ∧ tab c 2 2 = c 11 ∧ tab c 2 3 = c 9 - c 5 ∧ tab c 2 4 = c 12 ∧ tab c 2 5 = c 13 ∧ tab c 3 0 = c 3 ∧ tab c 3 1 = c 8 ∧ tab c 3 2 = c 9 - c 5 ∧ tab c 3 3 = c 14 ∧ tab c 3 4 = c 15 ∧ tab c 3 5 = c 16 ∧ tab c 4 0 = c 4 ∧ tab c 4 1 = c 9 ∧ tab c 4 2 = c 12 ∧ tab c 4 3 = c 15 ∧ tab c 4 4 = c 17 ∧ tab c 4 5 = c 18 ∧ tab c 5 0 = c 5 ∧ tab c 5 1 = c 10 ∧ tab c 5 2 = c 13 ∧ tab c 5 3 = c 16 ∧ tab c 5 4 = c 18 ∧ tab c 5 5 = c 19 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write out one entry. -/
local macro "entry" : tactic => `(tactic| (simp only [acrossL, acrossR, Fin.sum_univ_four, lc, dec]; norm_num [sn_val, pl_val, tab_val]; try ring))

theorem nine_of_across {ε : Fin 4 → ℝ} {c : Fin 20 → ℝ} (h : acrossL ε (dec c) = acrossR ε (dec c)) : Nine ε c := by
  have k : ∀ a b x y, acrossL ε (dec c) a b x y = acrossR ε (dec c) a b x y := fun a b x y => by rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have l : acrossL ε (dec c) 0 1 2 3 = ε 2 * ε 3 * c 19 := by entry
    have r : acrossR ε (dec c) 0 1 2 3 = ε 0 * ε 1 * c 0 := by entry
    rw [← l, ← r, k]
  · have l : acrossL ε (dec c) 0 2 1 3 = -(ε 1 * ε 3 * c 17) := by entry
    have r : acrossR ε (dec c) 0 2 1 3 = -(ε 0 * ε 2 * c 6) := by entry
    have := k 0 2 1 3; rw [l, r] at this; linarith
  · have l : acrossL ε (dec c) 0 3 1 2 = ε 1 * ε 2 * c 14 := by entry
    have r : acrossR ε (dec c) 0 3 1 2 = ε 0 * ε 3 * c 11 := by entry
    rw [← l, ← r, k]
  · have l : acrossL ε (dec c) 0 1 0 2 = ε 2 * ε 3 * c 10 := by entry
    have r : acrossR ε (dec c) 0 1 0 2 = -(ε 1 * ε 3 * c 4) := by entry
    rw [← l, ← r, k]
  · have l : acrossL ε (dec c) 0 1 0 3 = ε 2 * ε 3 * c 13 := by entry
    have r : acrossR ε (dec c) 0 1 0 3 = ε 1 * ε 2 * c 3 := by entry
    rw [← l, ← r, k]
  · have l : acrossL ε (dec c) 0 2 0 3 = -(ε 1 * ε 3 * c 12) := by entry
    have r : acrossR ε (dec c) 0 2 0 3 = ε 1 * ε 2 * c 8 := by entry
    rw [← l, ← r, k]
  · have l : acrossL ε (dec c) 0 1 1 2 = ε 2 * ε 3 * c 16 := by entry
    have r : acrossR ε (dec c) 0 1 1 2 = ε 0 * ε 3 * c 2 := by entry
    rw [← l, ← r, k]
  · have l : acrossL ε (dec c) 0 1 1 3 = ε 2 * ε 3 * c 18 := by entry
    have r : acrossR ε (dec c) 0 1 1 3 = -(ε 0 * ε 2 * c 1) := by entry
    rw [← l, ← r, k]
  · have l : acrossL ε (dec c) 0 2 1 2 = -(ε 1 * ε 3 * c 15) := by entry
    have r : acrossR ε (dec c) 0 2 1 2 = ε 0 * ε 3 * c 7 := by entry
    rw [← l, ← r, k]

/-- An entry of Ricci's tensor in the twenty numbers. -/
def ric (ε : Fin 4 → ℝ) (c : Fin 20 → ℝ) (b d : Fin 4) : ℝ := ∑ a, ε a * dec c a b a d

/-- Ricci's tensor is `l` times the metric. -/
def RicIs (ε : Fin 4 → ℝ) (c : Fin 20 → ℝ) (l : ℝ) : Prop := ∀ b d, ric ε c b d = if b = d then l * ε b else 0

theorem nine_iff {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) (c : Fin 20 → ℝ) : Nine ε c ↔ ∃ l, RicIs ε c l := by
  have r00 : ric ε c 0 0 = ε 1 * c 0 + ε 2 * c 6 + ε 3 * c 11 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]
  have r11 : ric ε c 1 1 = ε 0 * c 0 + ε 2 * c 14 + ε 3 * c 17 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]
  have r22 : ric ε c 2 2 = ε 0 * c 6 + ε 1 * c 14 + ε 3 * c 19 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]
  have r33 : ric ε c 3 3 = ε 0 * c 11 + ε 1 * c 17 + ε 2 * c 19 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]
  have r01 : ric ε c 0 1 = ε 2 * c 8 + ε 3 * c 12 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]
  have r02 : ric ε c 0 2 = -(ε 1 * c 3) + ε 3 * c 13 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]
  have r03 : ric ε c 0 3 = -(ε 1 * c 4) - ε 2 * c 10 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]; try ring
  have r12 : ric ε c 1 2 = ε 0 * c 1 + ε 3 * c 18 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]
  have r13 : ric ε c 1 3 = ε 0 * c 2 - ε 2 * c 16 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]; try ring
  have r23 : ric ε c 2 3 = ε 0 * c 7 + ε 1 * c 15 := by simp only [ric, Fin.sum_univ_four, dec]; norm_num [sn_val, pl_val, tab_val]
  have sy : ∀ b d, ric ε c b d = ric ε c d b := fun b d => Finset.sum_congr rfl fun a _ => by rw [pair_symm (dec_mem c) a b a d]
  constructor
  · rintro ⟨p1, p2, p3, t1, t2, t3, t4, t5, t6⟩
    have key : ric ε c 0 0 = ε 0 * (ε 1 * c 0 + ε 2 * c 6 + ε 3 * c 11) * ε 0 ∧ ric ε c 1 1 = ε 0 * (ε 1 * c 0 + ε 2 * c 6 + ε 3 * c 11) * ε 1 ∧ ric ε c 2 2 = ε 0 * (ε 1 * c 0 + ε 2 * c 6 + ε 3 * c 11) * ε 2 ∧
        ric ε c 3 3 = ε 0 * (ε 1 * c 0 + ε 2 * c 6 + ε 3 * c 11) * ε 3 ∧ ric ε c 0 1 = 0 ∧ ric ε c 0 2 = 0 ∧ ric ε c 0 3 = 0 ∧ ric ε c 1 2 = 0 ∧ ric ε c 1 3 = 0 ∧ ric ε c 2 3 = 0 := by
      rw [r00, r11, r22, r33, r01, r02, r03, r12, r13, r23]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination -(ε 1 * c 0 + ε 2 * c 6 + ε 3 * c 11) * hε 0
      · linear_combination ε 1 * p2 + ε 1 * p3 - (ε 0 * c 0 + ε 2 * c 14 + ε 3 * c 17) * hε 1
      · linear_combination ε 2 * p1 + ε 2 * p3 - (ε 0 * c 6 + ε 1 * c 14 + ε 3 * c 19) * hε 2
      · linear_combination ε 3 * p1 + ε 3 * p2 - (ε 0 * c 11 + ε 1 * c 17 + ε 2 * c 19) * hε 3
      · linear_combination -ε 1 * t3 - (ε 2 * c 8 + ε 3 * c 12) * hε 1
      · linear_combination ε 2 * t2 - (-(ε 1 * c 3) + ε 3 * c 13) * hε 2
      · linear_combination -ε 3 * t1 - (-(ε 1 * c 4) - ε 2 * c 10) * hε 3
      · linear_combination ε 2 * t5 - (ε 0 * c 1 + ε 3 * c 18) * hε 2
      · linear_combination -ε 3 * t4 - (ε 0 * c 2 - ε 2 * c 16) * hε 3
      · linear_combination -ε 3 * t6 - (ε 0 * c 7 + ε 1 * c 15) * hε 3
    obtain ⟨k0, k1, k2, k3, k01, k02, k03, k12, k13, k23⟩ := key
    refine ⟨ε 0 * (ε 1 * c 0 + ε 2 * c 6 + ε 3 * c 11), fun b d => ?_⟩
    fin_cases b <;> fin_cases d <;> first
      | exact k0 | exact k1 | exact k2 | exact k3 | exact k01 | exact k02 | exact k03 | exact k12 | exact k13 | exact k23
      | exact (sy _ _).trans k01 | exact (sy _ _).trans k02 | exact (sy _ _).trans k03 | exact (sy _ _).trans k12 | exact (sy _ _).trans k13 | exact (sy _ _).trans k23
  · rintro ⟨l, h⟩
    have h00 := r00.symm.trans (h 0 0); have h11 := r11.symm.trans (h 1 1); have h22 := r22.symm.trans (h 2 2); have h33 := r33.symm.trans (h 3 3)
    have h01 := r01.symm.trans (h 0 1); have h02 := r02.symm.trans (h 0 2); have h03 := r03.symm.trans (h 0 3); have h12 := r12.symm.trans (h 1 2); have h13 := r13.symm.trans (h 1 3); have h23 := r23.symm.trans (h 2 3)
    rw [if_pos rfl] at h00 h11 h22 h33
    rw [if_neg (by decide)] at h01 h02 h03 h12 h13 h23
    have g0 := hε 0; have g1 := hε 1; have g2 := hε 2; have g3 := hε 3
    exact
      { p1 := by linear_combination 1 / 2 * (ε 2 * h22 + ε 3 * h33 - ε 0 * h00 - ε 1 * h11) + l / 2 * (g2 + g3 - g0 - g1)
        p2 := by linear_combination 1 / 2 * (ε 1 * h11 + ε 3 * h33 - ε 0 * h00 - ε 2 * h22) + l / 2 * (g1 + g3 - g0 - g2)
        p3 := by linear_combination 1 / 2 * (ε 1 * h11 + ε 2 * h22 - ε 0 * h00 - ε 3 * h33) + l / 2 * (g1 + g2 - g0 - g3)
        t1 := by linear_combination -ε 3 * h03
        t2 := by linear_combination ε 2 * h02
        t3 := by linear_combination -ε 1 * h01
        t4 := by linear_combination -ε 3 * h13
        t5 := by linear_combination ε 2 * h12
        t6 := by linear_combination -ε 3 * h23 }

/-- Both ways across change sign when a pair is turned round. -/
theorem across_anti (ε : Fin 4 → ℝ) {R : T4} (h : R ∈ Curv) (a b x y : Fin 4) :
    (acrossL ε R b a x y = -acrossL ε R a b x y ∧ acrossR ε R b a x y = -acrossR ε R a b x y) ∧ acrossL ε R a b y x = -acrossL ε R a b x y ∧ acrossR ε R a b y x = -acrossR ε R a b x y := by
  have hl : ∀ a b e f, lc b a e f = -lc a b e f := fun a b e f => by rw [lc, lc]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [acrossL, acrossR, ← mul_neg, ← Finset.sum_neg_distrib] <;> congr 1 <;> refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  · rw [hl]; ring
  · rw [h.1, mul_neg]
  · rw [h.2.1, mul_neg]
  · rw [hl]; ring

set_option maxHeartbeats 2000000 in
-- 36 entries, each a sum of 16 terms
theorem across_of_nine {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) {c : Fin 20 → ℝ} (h : Nine ε c) : acrossL ε (dec c) = acrossR ε (dec c) := by
  have an := across_anti ε (dec_mem c)
  obtain ⟨p1, p2, p3, t1, t2, t3, t4, t5, t6⟩ := h
  -- the six turns, seen from the planes across
  have q1 : ε 0 * ε 2 * c 10 = -(ε 0 * ε 1 * c 4) := by linear_combination ε 0 * ε 3 * t1 - (ε 0 * ε 2 * c 10 + ε 0 * ε 1 * c 4) * hε 3
  have q2 : ε 0 * ε 3 * c 13 = ε 0 * ε 1 * c 3 := by linear_combination ε 0 * ε 2 * t2 - (ε 0 * ε 3 * c 13 - ε 0 * ε 1 * c 3) * hε 2
  have q3 : ε 0 * ε 3 * c 12 = -(ε 0 * ε 2 * c 8) := by linear_combination -(ε 0 * ε 1) * t3 - (ε 0 * ε 3 * c 12 + ε 0 * ε 2 * c 8) * hε 1
  have q4 : ε 1 * ε 2 * c 16 = ε 0 * ε 1 * c 2 := by linear_combination ε 1 * ε 3 * t4 - (ε 1 * ε 2 * c 16 - ε 0 * ε 1 * c 2) * hε 3
  have q5 : ε 1 * ε 3 * c 18 = -(ε 0 * ε 1 * c 1) := by linear_combination ε 1 * ε 2 * t5 - (ε 1 * ε 3 * c 18 + ε 0 * ε 1 * c 1) * hε 2
  have q6 : ε 1 * ε 2 * c 15 = -(ε 0 * ε 2 * c 7) := by linear_combination -(ε 2 * ε 3) * t6 - (ε 1 * ε 2 * c 15 + ε 0 * ε 2 * c 7) * hε 3
  have base : ∀ a b x y : Fin 4, a < b → x < y → acrossL ε (dec c) a b x y = acrossR ε (dec c) a b x y := fun a b x y hab hxy => by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | (beta_reduce; simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]; simp only [acrossL, acrossR, Fin.sum_univ_four, lc, dec]; norm_num [sn_val, pl_val, tab_val]; try linarith))
  have h0 : ∀ a b x y : Fin 4, a < b → acrossL ε (dec c) a b x y = acrossR ε (dec c) a b x y := fun a b x y hab => by
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact base a b x y hab hxy
    · have := (an a b x x).2; linarith [this.1, this.2]
    · rw [(an a b y x).2.1, (an a b y x).2.2, base a b y x hab hxy]
  funext a b x y
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact h0 a b x y hab
  · have := (an a a x y).1; linarith [this.1, this.2]
  · rw [(an b a x y).1.1, (an b a x y).1.2, h0 b a x y hab]

/-- **Einstein's equation with some `Λ` says that going across before the curvature is going across after it.** -/
theorem across_iff {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) (R : Curv) :
    acrossL ε R.1 = acrossR ε R.1 ↔ ∃ l : ℝ, ∀ b d, (ricL ε R).1 b d = if b = d then l * ε b else 0 := by
  obtain ⟨c, hc⟩ := exists_dec R
  have e : ∀ b d, (ricL ε R).1 b d = ric ε c b d := fun b d => by
    show ∑ a, ε a * R.1 a b a d = _
    rw [hc]; rfl
  simp only [e]
  rw [hc]
  exact (⟨nine_of_across, across_of_nine hε⟩ : _ ↔ Nine ε c).trans (nine_iff hε c)

/-- **Every plane bends as much as the plane across from it.** -/
theorem planes_across {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) (R : Curv) {l : ℝ} (h : ∀ b d, (ricL ε R).1 b d = if b = d then l * ε b else 0) :
    ε 0 * ε 1 * R.1 0 1 0 1 = ε 2 * ε 3 * R.1 2 3 2 3 ∧ ε 0 * ε 2 * R.1 0 2 0 2 = ε 1 * ε 3 * R.1 1 3 1 3 ∧ ε 0 * ε 3 * R.1 0 3 0 3 = ε 1 * ε 2 * R.1 1 2 1 2 := by
  obtain ⟨c, hc⟩ := exists_dec R
  have n := nine_of_across (hc ▸ (across_iff hε R).2 ⟨l, h⟩)
  have v : ∀ i, rd R.1 i = c i := fun i => by rw [hc, rd_dec]
  exact ⟨((congrArg _ (v 0)).trans n.p1.symm).trans (congrArg _ (v 19)).symm, ((congrArg _ (v 6)).trans n.p2.symm).trans (congrArg _ (v 17)).symm, ((congrArg _ (v 11)).trans n.p3.symm).trans (congrArg _ (v 14)).symm⟩

end RH.LeadJoins

#print axioms RH.LeadJoins.across_iff
#print axioms RH.LeadJoins.planes_across
