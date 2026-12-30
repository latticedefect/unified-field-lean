import Vendor.Whole.Dec29.CentreDuality.SixTwists

/-!
# Hard twists weigh no more than soft ones, on average: `Z̄_hard ≤ Z̄_soft` for the `SU(2)` torus

Tom, 2026-12-29: "Hard ≤ soft. Prove Z̄_hard ≤ Z̄_soft for the real SU(2) torus from dualityAll and S₄".

The 64 twist classes `n ∈ ℤ₂⁶` are the graphs on the four axes; `S₄` has eleven orbits on them. The cup square
`q(n) = n₀₁n₂₃ + n₀₂n₁₃ + n₀₃n₁₂` counts the perfect matchings of the graph modulo 2. It is ym_gap's 't Hooft form
`κ` (`RH.TwinObjects.kappa_eq_q`), invariant under the axes (`kappa_act`), with 36 soft and 28 hard classes
(`card_soft`, `card_hard`, `hard_eq_seven_times_four`: four hard over each point of the coarse plaquette's Fano plane). Seth's `YMCentre.Twist` has the averages `zSoft`, `zHard` (Tom's v2-10:360) and
imports a file `SoftHardFarkas` for `Z̄_hard ≤ Z̄_soft` under thm:duality and `S₄`; that file is not on disk.

* **`zHard_le_zSoft`**: for every spectrum `Z : ℤ₂⁶ → ℝ` with `S4Symm Z`, `Duality Z` and `Z[0] > 0`,
  `Z̄_hard ≤ Z̄_soft`. Nothing else is assumed: neither `Z ≥ 0` nor `Z ≤ Z[0]`.
* **`twisted_hard_le_soft`**: so for Wilson's `SU(2)` on `(ℤ/L)⁴`, `L ≥ 2`, `β ≥ 0`, by `RH.CentreDuality.duality` and
  `RH.TwinObjects.twistedZ_symm`.
* **`witten`**: for fixed spatial twist `m_s` the cup square is a character of the temporal twist,
  `q(m_t, m_s) = m̃_s · m_t` with `m̃_s` the spatial twist read through the complementary axes (`q_tw`). So
  `∑_n (−1)^{q(n)} Z[n] = ∑_{m_s} Z_e[m_s, m̃_s]`, and **`witten_nonneg`**: it is `≥ 0` for the torus.

How it goes. `orbit_value`: with `S₄` symmetry `Z` is constant on the orbits (a relabelling to a representative for
each class, `exists_act_orbRep`, decided on all 64 as `RH.ToricCode.exists_act_single` decides the six planes). The inequality is a nonnegative combination of eight of the 64
sums `Z_e[m_s, k] ≥ 0` (`lam`, `cert_nonneg`): on every orbit the weights `112` on the soft classes and `−140` on the
hard ones add up to the same as the combination's (`fiber_zero`, checked over ℤ). The combination was found by the
linear programme on the eleven orbit values, whose maximum of `Z̄_hard − Z̄_soft` under the duality is exactly `0`.

Test for triviality: the bound is attained: at `β = 0` every twisted partition function is `1`, and
`Z̄_hard = Z̄_soft = 1`. Without the symmetry it fails: in one slicing the classes with `m_s = 0` are all soft, and the
duality alone puts no weight across orbits.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.CentreDuality

open Finset YMCentre.Twist

/-! ## The eleven orbits -/

/-- The index of a class: its six bits, plane `i` at `2^i`. -/
def classIdx (n : Tw) : ℕ :=
  (n 0).val + 2 * (n 1).val + 4 * (n 2).val + 8 * (n 3).val + 16 * (n 4).val + 32 * (n 5).val

/-- A representative of each orbit: the empty graph, an edge, two edges meeting, a triangle, a star, a matching, a path
of three edges, a triangle with a tail, a square, all but one edge, all six. -/
def orbReps : List Tw := [![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 1],
  ![0, 0, 1, 0, 1, 1], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 1], ![0, 0, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1]]

/-- The orbit of each class, by index. -/
def orbL : List (Fin 11) := [0, 1, 1, 2, 1, 2, 2, 4, 1, 2, 2, 3, 5, 6, 6, 7, 1, 2, 5, 6, 2, 3, 6, 7, 2, 4, 6, 7, 6, 7,
  8, 9, 1, 5, 2, 6, 2, 6, 3, 7, 2, 6, 4, 7, 6, 8, 7, 9, 2, 6, 6, 8, 4, 7, 7, 9, 3, 7, 7, 9, 7, 9, 9, 10]

/-- The orbit of a class. -/
def orbIdx (n : Tw) : Fin 11 := orbL.getD (classIdx n) 0

/-- The representative of an orbit. -/
def orbRep (i : Fin 11) : Tw := orbReps.getD i 0

/-- **Each class is carried to the representative of its orbit by a relabelling of the axes** (checked on all 64, as
`RH.ToricCode.exists_act_single` checks the six planes). -/
theorem exists_act_orbRep : ∀ n : Tw, ∃ σ : Equiv.Perm (Fin 4), act σ n = orbRep (orbIdx n) := by
  decide +kernel

/-- **With the `S₄` symmetry a spectrum is constant on the orbits.** -/
theorem orbit_value {Z : Tw → ℝ} (hS : S4Symm Z) (n : Tw) : Z n = Z (orbRep (orbIdx n)) := by
  obtain ⟨σ, hσ⟩ := exists_act_orbRep n
  rw [← hσ, hS]

/-! ## The certificate -/

/-- The weights of `112 · (sum over the soft classes) − 140 · (sum over the hard ones)`. -/
def cw (n : Tw) : ℤ := if n = 0 then 0 else if q n = 0 then 112 else -140

/-- The multipliers of the eight sums `Z_e[m_s, k]` used. -/
def lam (ms k : Fin 3 → ZMod 2) : ℤ :=
  if ms = ![1, 0, 0] then
    (if k = ![0, 0, 1] then 469 else if k = ![1, 0, 0] then 126 else if k = ![1, 0, 1] then 56 else
      if k = ![1, 1, 1] then 21 else 0)
  else if ms = ![1, 1, 0] then (if k = ![0, 1, 0] then 56 else if k = ![0, 1, 1] then 392 else 0)
  else if ms = ![1, 1, 1] then (if k = ![1, 0, 0] then 21 else if k = ![1, 1, 1] then 119 else 0)
  else 0

theorem lam_nonneg (ms k : Fin 3 → ZMod 2) : 0 ≤ lam ms k := by
  unfold lam
  split_ifs <;> norm_num

/-- The combination `∑ λ · Z_e`, as weights on the classes. -/
def cc (n : Tw) : ℤ :=
  ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, lam (sPart n) ![a, b, c] * (-1) ^ (dot ![a, b, c] (tPart n)).val

/-- **On every orbit the two weightings add up to the same.** -/
theorem fiber_zero (i : Fin 11) : ∑ n : Tw, (if orbIdx n = i then cw n - cc n else 0) = 0 := by
  rw [sum_tw]
  revert i
  decide +kernel

theorem tPart_tw (mt ms : Fin 3 → ZMod 2) : tPart (tw mt ms) = mt := by
  funext i; fin_cases i <;> rfl

theorem sPart_tw (mt ms : Fin 3 → ZMod 2) : sPart (tw mt ms) = ms := by
  funext i; fin_cases i <;> rfl

/-- With the symmetry, the two weightings give the same sum. -/
theorem sum_cw_eq_cc {Z : Tw → ℝ} (hS : S4Symm Z) : ∑ n, (cw n : ℝ) * Z n = ∑ n, (cc n : ℝ) * Z n := by
  have hfib : ∀ i : Fin 11, ∑ n : Tw, (if orbIdx n = i then ((cw n : ℝ) - cc n) else 0) = 0 := fun i => by
    have h := congrArg (Int.cast : ℤ → ℝ) (fiber_zero i)
    push_cast [apply_ite (Int.cast : ℤ → ℝ)] at h
    exact h
  have e : ∀ n, ((cw n : ℝ) - cc n) * Z n =
      ∑ i : Fin 11, if orbIdx n = i then ((cw n : ℝ) - cc n) * Z (orbRep i) else 0 := fun n => by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← orbit_value hS n]
  have h0 : ∑ n, ((cw n : ℝ) - cc n) * Z n = 0 := by
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ n : Tw, (if orbIdx n = i then ((cw n : ℝ) - cc n) * Z (orbRep i) else 0) =
        (∑ n : Tw, if orbIdx n = i then ((cw n : ℝ) - cc n) else 0) * Z (orbRep i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    rw [this, hfib i, zero_mul]
  have : ∑ n, ((cw n : ℝ) - cc n) * Z n = ∑ n, (cw n : ℝ) * Z n - ∑ n, (cc n : ℝ) * Z n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  linarith

/-- The combination is the sum of the eight `Z_e` with their multipliers. -/
theorem sum_cc (Z : Tw → ℝ) : ∑ n, (cc n : ℝ) * Z n =
    ∑ ms : Fin 3 → ZMod 2, ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, (lam ms ![a, b, c] : ℝ) * Ze Z ms ![a, b, c] := by
  rw [sum_split, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ms _ => ?_
  simp only [cc, tPart_tw, sPart_tw, Ze]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_congr rfl fun mt _ => by ring

theorem cert_nonneg {Z : Tw → ℝ} (hD : Duality Z) : 0 ≤ ∑ n, (cc n : ℝ) * Z n := by
  rw [sum_cc]
  exact Finset.sum_nonneg fun ms _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => mul_nonneg (by exact_mod_cast lam_nonneg _ _) (hD ms _)

theorem q_zero : q (0 : Tw) = 0 := by decide

theorem sum_cw (Z : Tw → ℝ) : ∑ n, (cw n : ℝ) * Z n =
    112 * ∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), Z n - 140 * ∑ n ∈ univ.filter (fun n => q n = 1), Z n := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold cw
  by_cases h0 : n = 0
  · subst h0; simp [q_zero]
  · rcases zmod2_cases (q n) with h | h
    · simp [h0, h]
    · simp [h0, h]

/-! ## Hard ≤ soft -/

/-- **thm:duality and `S₄` give `Z̄_hard ≤ Z̄_soft`**, for every spectrum with `Z[0] > 0`. -/
theorem zHard_le_zSoft {Z : Tw → ℝ} (hS : S4Symm Z) (hD : Duality Z) (h0 : 0 < Z 0) : zHard Z ≤ zSoft Z := by
  have h := cert_nonneg hD
  rw [← sum_cw_eq_cc hS, sum_cw] at h
  unfold zHard zSoft
  rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) h0.le

/-- **For Wilson's `SU(2)` on `(ℤ/L)⁴` the hard twists weigh no more than the soft ones, on average**, at every `β ≥ 0`
and `L ≥ 2`. -/
theorem twisted_hard_le_soft (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    zHard (YMCentre.Twist.ElectricRP.twistedZ L β) ≤ zSoft (YMCentre.Twist.ElectricRP.twistedZ L β) :=
  zHard_le_zSoft (RH.TwinObjects.twistedZ_symm L β) (duality L hL hβ) (RH.TwinObjects.twistedZ_pos L β 0)

/-! ## The cup square is an electric flux -/

/-- The spatial twist read through the complementary axes: `(12) ↦ 3`, `(13) ↦ 2`, `(23) ↦ 1`. -/
def dualS (ms : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := ![ms 2, ms 1, ms 0]

/-- **For fixed spatial twist the cup square is a character of the temporal twist.** -/
theorem q_tw (mt ms : Fin 3 → ZMod 2) : q (tw mt ms) = dot (dualS ms) mt := by
  simp only [q, tw, dot, dualS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]
  ring

/-- **The twists summed with the sign of the cup square are the electric sectors `k = m̃_s`.** -/
theorem witten (Z : Tw → ℝ) : ∑ n, (-1 : ℝ) ^ (q n).val * Z n = ∑ ms, Ze Z ms (dualS ms) := by
  rw [sum_split, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ms _ => ?_
  unfold Ze
  exact Finset.sum_congr rfl fun mt _ => by rw [q_tw]

/-- **For the `SU(2)` torus the twists summed with the sign of the cup square are `≥ 0`.** -/
theorem witten_nonneg (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ ∑ n, (-1 : ℝ) ^ (q n).val * YMCentre.Twist.ElectricRP.twistedZ L β n := by
  rw [witten]
  exact Finset.sum_nonneg fun ms _ => duality L hL hβ ms _

end RH.CentreDuality
