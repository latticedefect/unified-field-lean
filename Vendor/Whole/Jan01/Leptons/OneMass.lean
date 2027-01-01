import Mathlib

/-!
# Three readings tell one mass from many

**In plain words.** A field of one mass `m` answers at the scale `t` with `A/(t + m)`; a mixture of masses `s_i` with positive weights `w_i` answers with `∑ w_i/(t + s_i)`. Read the answer at three different scales. If all three are those of one mass, there is one mass.

* `mix_identity`: three readings, with fixed weights, add up to `∑ w_i (s_i − m)² / ((t₀ + s_i)(t₁ + s_i)(t₂ + s_i))`, which is positive unless every `s_i` is `m`.
* **`one_mass`**: so three readings at any three different scales `t ≥ 0` settle it: every `s_i = m`, and the weights add up to `A`.
* **`two_not_enough`**: two readings do not: two masses can answer as one at the scales `0` and `4`, and not at `10`.

**What it teaches.** That the weights are positive is what makes three readings enough; no number of masses has to be known.

**Triviality check.** It is partial fractions and a sum of squares. The case `t = 0, 4, 10`, `m = 2`, `A = 1`, with the example, is `mixture` in `Physics/Cascade/Vacuum.lean` of github.com/emad-ii/physics; any three scales, any `m` and `A` are written here.

**What it is not.** A statement on readings with errors, or on infinitely many masses.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Leptons

open Finset

/-- The answer of a mixture at the scale `t`. -/
def mix {ι : Type} [Fintype ι] (w s : ι → ℝ) (t : ℝ) : ℝ := ∑ i, w i / (t + s i)

/-- Three readings against the mass `m`, for one mass. -/
theorem three_parts {a b c s m : ℝ} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (ha : a + s ≠ 0) (hb : b + s ≠ 0) (hc : c + s ≠ 0) :
    (a + m) ^ 2 / ((b - a) * (c - a)) / (a + s) + (b + m) ^ 2 / ((a - b) * (c - b)) / (b + s) + (c + m) ^ 2 / ((a - c) * (b - c)) / (c + s) =
      (s - m) ^ 2 / ((a + s) * (b + s) * (c + s)) := by
  have h1 := sub_ne_zero.2 ab; have h2 := sub_ne_zero.2 bc; have h3 := sub_ne_zero.2 ac
  have h4 := sub_ne_zero.2 ab.symm; have h5 := sub_ne_zero.2 bc.symm; have h6 := sub_ne_zero.2 ac.symm
  rw [show (b - a) * (c - a) = (a - b) * (a - c) by ring, show (a - b) * (c - b) = -((a - b) * (b - c)) by ring]
  field_simp
  ring

theorem mix_identity {ι : Type} [Fintype ι] {w s : ι → ℝ} {a b c : ℝ} (m : ℝ) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (ha : ∀ i, a + s i ≠ 0) (hb : ∀ i, b + s i ≠ 0) (hc : ∀ i, c + s i ≠ 0) :
    (a + m) ^ 2 / ((b - a) * (c - a)) * mix w s a + (b + m) ^ 2 / ((a - b) * (c - b)) * mix w s b + (c + m) ^ 2 / ((a - c) * (b - c)) * mix w s c =
      ∑ i, w i * ((s i - m) ^ 2 / ((a + s i) * (b + s i) * (c + s i))) := by
  simp only [mix, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← three_parts ab bc ac (ha i) (hb i) (hc i)]; ring

/-- **Three readings settle whether there is one mass.** -/
theorem one_mass {ι : Type} [Fintype ι] {w s : ι → ℝ} (hw : ∀ i, 0 < w i) (hs : ∀ i, 0 < s i) {a b c A m : ℝ} (hm : 0 < m) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (h1 : mix w s a = A / (a + m)) (h2 : mix w s b = A / (b + m)) (h3 : mix w s c = A / (c + m)) : (∀ i, s i = m) ∧ ∑ i, w i = A := by
  have pos : ∀ {t x : ℝ}, 0 ≤ t → 0 < x → 0 < t + x := fun h k => by linarith
  have e := mix_identity (w := w) m ab bc ac (fun i => (pos a0 (hs i)).ne') (fun i => (pos b0 (hs i)).ne') fun i => (pos c0 (hs i)).ne'
  have z := three_parts (s := m) (m := m) ab bc ac (pos a0 hm).ne' (pos b0 hm).ne' (pos c0 hm).ne'
  rw [sub_self, zero_pow two_ne_zero, zero_div] at z
  have k : ∑ i, w i * ((s i - m) ^ 2 / ((a + s i) * (b + s i) * (c + s i))) = 0 := by
    rw [← e, h1, h2, h3]; linear_combination A * z
  have q : ∀ i, 0 < (a + s i) * (b + s i) * (c + s i) := fun i => mul_pos (mul_pos (pos a0 (hs i)) (pos b0 (hs i))) (pos c0 (hs i))
  have all := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i).le (div_nonneg (sq_nonneg _) (q i).le)).1 k
  have eq : ∀ i, s i = m := fun i => by
    have := (mul_eq_zero.1 (all i (mem_univ i))).resolve_left (hw i).ne'
    have := (div_eq_zero_iff.1 this).resolve_right (q i).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  refine ⟨eq, ?_⟩
  simp only [mix, eq, ← sum_div] at h1
  exact (div_left_inj' (pos a0 hm).ne').1 h1

/-- **Two readings do not**: masses `1` and `3` with the weights `5/24` and `7/8` answer as the mass `2` at the scales `0` and `4`, and not at `10`. -/
theorem two_not_enough : ∃ w s : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < s i) ∧ mix w s 0 = 1 / (0 + 2) ∧ mix w s 4 = 1 / (4 + 2) ∧ mix w s 10 ≠ 1 / (10 + 2) := by
  refine ⟨![5 / 24, 7 / 8], ![1, 3], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [mix, Fin.sum_univ_two]
  · norm_num [mix, Fin.sum_univ_two]
  · norm_num [mix, Fin.sum_univ_two]

end RH.Leptons
