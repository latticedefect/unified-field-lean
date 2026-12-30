import Vendor.Whole.Dec29.FractalFabric.Curl

/-!
# Small in every box and slow at every step: then the fourth powers are small

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

Four directions only. A function on a finite commutative group with four steps.

* `line_le`: on a row of `R` places a function is at most the sum of its changes and its mean.
* `rows`: Gagliardo, Nirenberg and Sobolev's inequality for the four families of rows of a cube (Mathlib's, for sums).
* **`four_le`**: on a cube of side `R` the root of the sum of the fourth powers is at most `45` times the squares of the changes and `5/R²` times the squares.
* **`tame`**: if the squares of the changes are at most `C` times the third powers, and the squares on every cube of side `R` are at most `ε²` with `C ε` small, then the fourth powers are at most `100/R⁴` times the square of the squares.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset MeasureTheory

/-! ## One row -/

lemma line_le {R : ℕ} {g : ℕ → ℝ} {k : ℕ} (hk : k < R) : g k ≤ ∑ j ∈ range R, (if j + 1 < R then |g (j + 1) - g j| else 0) + (∑ j ∈ range R, g j) / R := by
  have hR : (0 : ℝ) < R := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨m, hm, hm1⟩ : ∃ m ∈ range R, g m ≤ (∑ j ∈ range R, g j) / R := by
    refine exists_le_of_sum_le (s := range R) ⟨k, mem_range.2 hk⟩ ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hR.ne']
  have hs : ∀ a b : ℕ, a ≤ b → b < R → dist (g a) (g b) ≤ ∑ j ∈ range R, (if j + 1 < R then |g (j + 1) - g j| else 0) := fun a b hab hb => by
    refine (dist_le_Ico_sum_dist g hab).trans ?_
    calc ∑ i ∈ Ico a b, dist (g i) (g (i + 1)) = ∑ j ∈ Ico a b, (if j + 1 < R then |g (j + 1) - g j| else 0) := by
          refine sum_congr rfl fun j hj => ?_
          rw [if_pos (by have := (mem_Ico.1 hj).2; omega), dist_comm, Real.dist_eq]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (by have := (mem_Ico.1 hj).2; omega)) fun j _ _ => by split_ifs <;> positivity
  have h1 : g k - g m ≤ ∑ j ∈ range R, (if j + 1 < R then |g (j + 1) - g j| else 0) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.dist_eq]
    rcases le_total k m with h | h
    · exact hs k m h (mem_range.1 hm)
    · rw [dist_comm]; exact hs m k h hk
  linarith

/-! ## The rows of a cube -/

/-- Mathlib's inequality of the four families of rows, for sums. -/
lemma rows {R : ℕ} (h : (Fin 4 → Fin R) → ℝ) (h0 : ∀ y, 0 ≤ h y) (g : (Fin 4 → Fin R) → ℝ) (g0 : ∀ y, 0 ≤ g y)
    (hg : ∀ y i, g y ^ 3 ≤ ∑ j, h (Function.update y i j)) : (∑ y, g y ^ 4) ^ 3 ≤ (∑ y, h y) ^ 4 := by
  have hp : Real.HolderConjugate (Fintype.card (Fin 4)) (4 / 3 : ℝ) := by
    rw [Fintype.card_fin]; exact Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have key := lintegral_prod_lintegral_pow_le (fun _ : Fin 4 => (Measure.count : Measure (Fin R))) hp (f := fun y => ENNReal.ofReal (h y)) (measurable_of_finite _)
  have sing : ∀ y : Fin 4 → Fin R, Measure.pi (fun _ : Fin 4 => (Measure.count : Measure (Fin R))) {y} = 1 := fun y => by
    rw [Measure.pi_singleton]; simp
  simp only [lintegral_fintype, sing, mul_one, Measure.count_singleton] at key
  have hH : 0 ≤ ∑ y, h y := sum_nonneg fun y _ => h0 y
  have h1 : ENNReal.ofReal (∑ y, g y ^ 4) ≤ ENNReal.ofReal (∑ y, h y) ^ (4 / 3 : ℝ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => pow_nonneg (g0 y) 4, ENNReal.ofReal_sum_of_nonneg fun y _ => h0 y]
    refine (sum_le_sum fun y _ => ?_).trans key
    have h2 : ∀ i : Fin 4, ENNReal.ofReal (g y) ≤ (∑ j, ENNReal.ofReal (h (Function.update y i j))) ^ ((1 : ℝ) / ((Fintype.card (Fin 4) : ℝ) - 1)) := fun i => by
      rw [Fintype.card_fin, show (1 : ℝ) / (((4 : ℕ) : ℝ) - 1) = 1 / 3 by norm_num, ← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 _]
      have h3 : ENNReal.ofReal (g y) = ENNReal.ofReal (g y ^ 3) ^ (1 / 3 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (g0 y) 3) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (g0 y)]; norm_num
      rw [h3]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hg y i)) (by norm_num)
    calc ENNReal.ofReal (g y ^ 4) = ∏ _i : Fin 4, ENNReal.ofReal (g y) := by rw [prod_const, card_univ, Fintype.card_fin, ENNReal.ofReal_pow (g0 y)]
      _ ≤ _ := prod_le_prod' fun i _ => h2 i
  rw [ENNReal.ofReal_rpow_of_nonneg hH (by norm_num)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hH _)).1 h1
  calc (∑ y, g y ^ 4) ^ 3 ≤ ((∑ y, h y) ^ (4 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (sum_nonneg fun y _ => pow_nonneg (g0 y) 4) h2 3
    _ = (∑ y, h y) ^ 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH, ← Real.rpow_natCast]; norm_num

/-! ## One cube -/

section cube

variable {R : ℕ} (f : (Fin 4 → ℕ) → ℝ)

/-- A place of the cube. -/
def at' (y : Fin 4 → Fin R) : Fin 4 → ℕ := fun i => y i

/-- The change of `f` at one step. -/
def chg (i : Fin 4) (y : Fin 4 → ℕ) : ℝ := f (Function.update y i (y i + 1)) - f y

lemma at'_update (y : Fin 4 → Fin R) (i : Fin 4) (j : Fin R) : at' (Function.update y i j) = Function.update (at' y) i (j : ℕ) := by
  funext k
  by_cases h : k = i
  · subst h; simp [at']
  · simp [at', h]

/-- The step inside the cube, where there is one. -/
def nxt (y : Fin 4 → Fin R) (i : Fin 4) (h : (y i : ℕ) + 1 < R) : Fin 4 → Fin R := Function.update y i ⟨y i + 1, h⟩

/-- The squares seen from the next place are among the squares of the cube. -/
lemma sum_nxt (i : Fin 4) {g : (Fin 4 → ℕ) → ℝ} (hg : ∀ y, 0 ≤ g y) : ∑ y : Fin 4 → Fin R, (if (y i : ℕ) + 1 < R then g (Function.update (at' y) i (y i + 1)) else 0) ≤ ∑ y : Fin 4 → Fin R, g (at' y) := by
  rw [← sum_filter]
  set φ : (Fin 4 → Fin R) → Fin 4 → Fin R := fun y => if h : (y i : ℕ) + 1 < R then nxt y i h else y with hφ
  have inj : Set.InjOn φ (univ.filter fun y : Fin 4 → Fin R => (y i : ℕ) + 1 < R) := by
    intro y hy z hz h
    have hy' := (mem_filter.1 hy).2
    have hz' := (mem_filter.1 hz).2
    simp only [hφ, hy', hz', dif_pos] at h
    funext k
    have hk := congrFun h k
    unfold nxt at hk
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self, Fin.mk.injEq] at hk
      exact Fin.ext (by omega)
    · simpa [hki] using hk
  calc _ = ∑ y ∈ univ.filter (fun y : Fin 4 → Fin R => (y i : ℕ) + 1 < R), g (at' (φ y)) := by
        refine sum_congr rfl fun y hy => ?_
        have hy' := (mem_filter.1 hy).2
        simp only [hφ, hy', dif_pos]
        unfold nxt
        rw [at'_update]
    _ = ∑ z ∈ (univ.filter fun y : Fin 4 → Fin R => (y i : ℕ) + 1 < R).image φ, g (at' z) := (sum_image (f := fun z => g (at' z)) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hg _

variable (hf : ∀ y, 0 ≤ f y) (hR : 0 < R)
include hf hR

/-- **One cube.** -/
theorem four_le : √(∑ y : Fin 4 → Fin R, f (at' y) ^ 4) ≤ 45 * ∑ i, ∑ y : Fin 4 → Fin R, chg f i (at' y) ^ 2 + 5 * (∑ y : Fin 4 → Fin R, f (at' y) ^ 2) / (R : ℝ) ^ 2 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  set X := √(∑ y : Fin 4 → Fin R, f (at' y) ^ 4) with hX
  set Y := ∑ y : Fin 4 → Fin R, f (at' y) ^ 2 with hY
  set D : Fin 4 → ℝ := fun i => ∑ y : Fin 4 → Fin R, chg f i (at' y) ^ 2 with hD
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : ∀ i, 0 ≤ D i := fun i => sum_nonneg fun _ _ => sq_nonneg _
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hX2 : X ^ 2 = ∑ y : Fin 4 → Fin R, f (at' y) ^ 4 := Real.sq_sqrt (sum_nonneg fun _ _ => pow_nonneg (hf _) 4)
  set h : (Fin 4 → Fin R) → ℝ := fun y => ∑ i, (if (y i : ℕ) + 1 < R then |f (Function.update (at' y) i (y i + 1)) ^ 3 - f (at' y) ^ 3| else 0) + f (at' y) ^ 3 / R with hh
  have hh0 : ∀ y, 0 ≤ h y := fun y => add_nonneg (sum_nonneg fun i _ => by split_ifs <;> positivity) (div_nonneg (pow_nonneg (hf _) 3) hR'.le)
  have k1 : ∀ (y : Fin 4 → Fin R) i, f (at' y) ^ 3 ≤ ∑ j, h (Function.update y i j) := fun y i => by
    have l := line_le (R := R) (g := fun j => f (Function.update (at' y) i j) ^ 3) (y i).2
    have e1 : Function.update (at' y) i ((y i : Fin R) : ℕ) = at' y := by unfold at'; exact Function.update_eq_self i _
    simp only [e1] at l
    refine l.trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j + 1 < R then |f (Function.update (at' y) i (j + 1)) ^ 3 - f (Function.update (at' y) i j) ^ 3| else 0) R,
      ← Fin.sum_univ_eq_sum_range (fun j => f (Function.update (at' y) i j) ^ 3) R, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [hh]
    simp only [at'_update]
    refine add_le_add_left ?_ _
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if ((Function.update y i j k : Fin R) : ℕ) + 1 < R then |f (Function.update (Function.update (at' y) i (j : ℕ)) k ((Function.update y i j k : Fin R) + 1)) ^ 3 - f (Function.update (at' y) i (j : ℕ)) ^ 3| else 0)
      (fun k _ => by split_ifs <;> positivity) (mem_univ i))
    simp
  have k2 := rows h hh0 (fun y => f (at' y)) (fun y => hf _) k1
  have cs : ∀ (p q : (Fin 4 → Fin R) → ℝ), (∀ y, 0 ≤ p y) → (∀ y, 0 ≤ q y) → ∑ y, p y * q y ≤ √(∑ y, p y ^ 2) * √(∑ y, q y ^ 2) := fun p q _ _ => Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have k3 : ∑ y, h y ≤ X * (3 * ∑ i, √(D i) + √Y / R) := by
    have a1 : ∑ y : Fin 4 → Fin R, f (at' y) ^ 3 / R ≤ X * (√Y / R) := by
      rw [← sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hR'.le
      have := cs (fun y => f (at' y) ^ 2) (fun y => f (at' y)) (fun _ => sq_nonneg _) (fun _ => hf _)
      calc _ = ∑ y : Fin 4 → Fin R, f (at' y) ^ 2 * f (at' y) := sum_congr rfl fun y _ => by ring
        _ ≤ _ := this
        _ = _ := by rw [hX]; congr 2; exact sum_congr rfl fun y _ => by ring
    have a2 : ∀ i, ∑ y : Fin 4 → Fin R, (if (y i : ℕ) + 1 < R then |f (Function.update (at' y) i (y i + 1)) ^ 3 - f (at' y) ^ 3| else 0) ≤ X * (3 * √(D i)) := fun i => by
      have b1 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a ^ 3 - b ^ 3| ≤ 3 / 2 * (a ^ 2 * |a - b|) + 3 / 2 * (b ^ 2 * |a - b|) := fun a b ha hb => by
        rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul, abs_of_nonneg (show 0 ≤ a ^ 2 + a * b + b ^ 2 by positivity)]
        nlinarith [mul_nonneg (abs_nonneg (a - b)) (sq_nonneg (a - b)), abs_nonneg (a - b)]
      have b2 : ∑ y : Fin 4 → Fin R, (if (y i : ℕ) + 1 < R then f (Function.update (at' y) i (y i + 1)) ^ 2 else 0) * |chg f i (at' y)| ≤ X * √(D i) := by
        refine (cs _ _ (fun y => by split_ifs <;> positivity) fun y => abs_nonneg _).trans ?_
        simp only [sq_abs]
        refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        refine le_trans (le_of_eq ?_) (sum_nxt i (g := fun y => f y ^ 4) fun y => pow_nonneg (hf y) 4)
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      have b3 : ∑ y : Fin 4 → Fin R, f (at' y) ^ 2 * |chg f i (at' y)| ≤ X * √(D i) := by
        refine (cs _ _ (fun y => sq_nonneg _) fun y => abs_nonneg _).trans ?_
        simp only [sq_abs]
        refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_of_eq ?_)) (Real.sqrt_nonneg _)
        exact sum_congr rfl fun y _ => by ring
      calc _ ≤ ∑ y : Fin 4 → Fin R, (3 / 2 * ((if (y i : ℕ) + 1 < R then f (Function.update (at' y) i (y i + 1)) ^ 2 else 0) * |chg f i (at' y)|) + 3 / 2 * (f (at' y) ^ 2 * |chg f i (at' y)|)) := by
            refine sum_le_sum fun y _ => ?_
            split_ifs
            · exact b1 _ _ (hf _) (hf _)
            · positivity
        _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith
    rw [hh, sum_add_distrib, sum_comm]
    calc _ ≤ ∑ i, X * (3 * √(D i)) + X * (√Y / R) := add_le_add (sum_le_sum fun i _ => a2 i) a1
      _ = _ := by rw [← mul_sum, ← mul_sum]; ring
  set q := 3 * ∑ i, √(D i) + √Y / R with hq
  have hq0 : 0 ≤ q := add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun i _ => Real.sqrt_nonneg _)) (div_nonneg (Real.sqrt_nonneg _) hR'.le)
  have k4 : X ≤ q ^ 2 := by
    rcases hX0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    have h1 : X ^ 6 ≤ X ^ 4 * q ^ 4 := by
      calc X ^ 6 = (∑ y : Fin 4 → Fin R, f (at' y) ^ 4) ^ 3 := by rw [← hX2]; ring
        _ ≤ (∑ y, h y) ^ 4 := k2
        _ ≤ (X * q) ^ 4 := pow_le_pow_left₀ (sum_nonneg fun y _ => hh0 y) k3 4
        _ = _ := by ring
    have h2 : X ^ 2 ≤ (q ^ 2) ^ 2 := by
      have : X ^ 4 * X ^ 2 ≤ X ^ 4 * (q ^ 2) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    exact (pow_le_pow_iff_left₀ hX0 (sq_nonneg q) two_ne_zero).1 h2
  refine k4.trans ?_
  have s1 : ∀ i, √(D i) ^ 2 = D i := fun i => Real.sq_sqrt (hD0 i)
  have s2 : (√Y / R) ^ 2 = Y / (R : ℝ) ^ 2 := by rw [div_pow, Real.sq_sqrt hY0]
  have s3 : (a b c d t : ℝ) → (3 * (a + b + c + d) + t) ^ 2 ≤ 45 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 5 * t ^ 2 := fun a b c d t => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d), sq_nonneg (3 * a - t), sq_nonneg (3 * b - t), sq_nonneg (3 * c - t), sq_nonneg (3 * d - t)]
  have := s3 (√(D 0)) (√(D 1)) (√(D 2)) (√(D 3)) (√Y / R)
  rw [s1, s1, s1, s1, s2] at this
  rw [hq, Fin.sum_univ_four, Fin.sum_univ_four, mul_div_assoc]
  exact this

end cube

/-! ## A whole group -/

section group

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A)

/-- A place of the cube at `0`. -/
def spot {R : ℕ} (y : Fin 4 → Fin R) : A := ∑ i, (y i : ℕ) • e i

lemma spot_step {R : ℕ} (y : Fin 4 → Fin R) (i : Fin 4) : ∑ k, (Function.update (at' y) i (y i + 1) k) • e k = spot e y + e i := by
  have h : Function.update (at' y) i (y i + 1) = fun k => (y k : ℕ) + if k = i then 1 else 0 := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, at']
  unfold spot
  rw [h]
  simp only [add_smul, sum_add_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true]

lemma cubes {R : ℕ} (g : A → ℝ) : ∑ z, ∑ y : Fin 4 → Fin R, g (z + spot e y) = (R : ℝ) ^ 4 * ∑ x, g x := by
  rw [sum_comm]
  simp only [shift_sum g]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rfl

/-- **Small in every cube and slow at every step.** -/
theorem tame {u : A → ℝ} (hu : ∀ x, 0 ≤ u x) {R : ℕ} (hR : 0 < R) (hinj : Function.Injective fun y : Fin 4 → Fin R => spot e y) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (hs : 360 * C * ε ≤ 1) (hD : ∀ i, ∑ x, (u (x + e i) - u x) ^ 2 ≤ C * ∑ x, u x ^ 3) (hY : ∀ z, ∑ y : Fin 4 → Fin R, u (z + spot e y) ^ 2 ≤ ε ^ 2) :
    ∑ x, u x ^ 4 ≤ 100 * (∑ x, u x ^ 2) ^ 2 / (R : ℝ) ^ 4 := by
  classical
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  set Y := ∑ x, u x ^ 2 with hYd
  set T := ∑ x, u x ^ 3 with hT
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => pow_nonneg (hu _) 3
  set X : A → ℝ := fun z => √(∑ y : Fin 4 → Fin R, u (z + spot e y) ^ 4) with hX
  have hX0 : ∀ z, 0 ≤ X z := fun z => Real.sqrt_nonneg _
  have hX2 : ∀ z, X z ^ 2 = ∑ y : Fin 4 → Fin R, u (z + spot e y) ^ 4 := fun z => Real.sq_sqrt (sum_nonneg fun _ _ => pow_nonneg (hu _) 4)
  have one : ∀ z, X z ≤ 45 * ∑ i, ∑ y : Fin 4 → Fin R, (u (z + spot e y + e i) - u (z + spot e y)) ^ 2 + 5 * (∑ y : Fin 4 → Fin R, u (z + spot e y) ^ 2) / (R : ℝ) ^ 2 := fun z => by
    have h := four_le (R := R) (fun y => u (z + ∑ i, y i • e i)) (fun y => hu _) hR
    have h1 : ∀ (i : Fin 4) (y : Fin 4 → Fin R), chg (fun y => u (z + ∑ i, y i • e i)) i (at' y) = u (z + spot e y + e i) - u (z + spot e y) := fun i y => by
      unfold chg
      have := spot_step e y i
      show u (z + ∑ k, (Function.update (at' y) i (y i + 1) k) • e k) - _ = _
      rw [this, add_assoc]; rfl
    simp only [h1] at h
    exact h
  have inj : ∀ (z : A) (g : A → ℝ), (∀ x, 0 ≤ g x) → ∑ y : Fin 4 → Fin R, g (z + spot e y) ≤ ∑ x, g x := fun z g hg => by
    have hi : Function.Injective fun y : Fin 4 → Fin R => z + spot e y := fun a b h => hinj (add_left_cancel h)
    rw [← sum_image (s := univ) (g := fun y : Fin 4 → Fin R => z + spot e y) (f := g) fun a _ b _ h => hi h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hg x
  set D : Fin 4 → ℝ := fun i => ∑ x, (u (x + e i) - u x) ^ 2 with hDd
  have hD4 : ∑ i, D i ≤ 4 * C * T := by
    refine (sum_le_sum fun i _ => hD i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have sumX : ∑ z, X z ≤ (R : ℝ) ^ 4 * (45 * ∑ i, D i + 5 * Y / (R : ℝ) ^ 2) := by
    refine (sum_le_sum fun z _ => one z).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, sum_comm, ← sum_div, ← mul_sum, cubes e fun x => u x ^ 2, sum_congr rfl fun i _ => cubes e fun x => (u (x + e i) - u x) ^ 2, ← mul_sum]
    ring
  have hT1 : T ≤ ε * (45 * ∑ i, D i + 5 * Y / (R : ℝ) ^ 2) := by
    have h1 : ∀ z, ∑ y : Fin 4 → Fin R, u (z + spot e y) ^ 3 ≤ ε * X z := fun z => by
      have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun y : Fin 4 → Fin R => u (z + spot e y)) fun y => u (z + spot e y) ^ 2
      calc _ = ∑ y : Fin 4 → Fin R, u (z + spot e y) * u (z + spot e y) ^ 2 := sum_congr rfl fun y _ => by ring
        _ ≤ _ := h
        _ ≤ ε * X z := by
            refine mul_le_mul (Real.sqrt_le_iff.2 ⟨hε, hY z⟩) (le_of_eq ?_) (Real.sqrt_nonneg _) hε
            rw [hX]; congr 1; exact sum_congr rfl fun y _ => by ring
    have h2 : (R : ℝ) ^ 4 * T ≤ (R : ℝ) ^ 4 * (ε * (45 * ∑ i, D i + 5 * Y / (R : ℝ) ^ 2)) := by
      rw [← cubes e fun x => u x ^ 3]
      refine (sum_le_sum fun z _ => h1 z).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left sumX hε).trans_eq (by ring)
    exact le_of_mul_le_mul_left h2 (by positivity)
  set W := Y / (R : ℝ) ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  have hW' : 5 * Y / (R : ℝ) ^ 2 = 5 * W := mul_div_assoc _ _ _
  rw [hW'] at hT1 sumX
  have hT2 : T ≤ 10 * ε * W := by
    have h1 : ε * (45 * ∑ i, D i) ≤ T / 2 := by
      calc ε * (45 * ∑ i, D i) ≤ ε * (45 * (4 * C * T)) := by gcongr
        _ = 360 * C * ε * (T / 2) := by ring
        _ ≤ 1 * (T / 2) := mul_le_mul_of_nonneg_right hs (by linarith)
        _ = T / 2 := one_mul _
    nlinarith
  have hD5 : 45 * ∑ i, D i ≤ 5 * W := by
    calc 45 * ∑ i, D i ≤ 45 * (4 * C * (10 * ε * W)) := by gcongr; exact hD4.trans (by gcongr)
      _ = 360 * C * ε * (5 * W) := by ring
      _ ≤ 1 * (5 * W) := mul_le_mul_of_nonneg_right hs (by linarith)
      _ = 5 * W := one_mul _
  have hXz : ∀ z, X z ≤ 10 * W := fun z => by
    refine (one z).trans ?_
    have h1 : ∑ i, ∑ y : Fin 4 → Fin R, (u (z + spot e y + e i) - u (z + spot e y)) ^ 2 ≤ ∑ i, D i := sum_le_sum fun i _ => inj z (fun x => (u (x + e i) - u x) ^ 2) fun _ => sq_nonneg _
    have h2 : 5 * (∑ y : Fin 4 → Fin R, u (z + spot e y) ^ 2) / (R : ℝ) ^ 2 ≤ 5 * W := by
      rw [mul_div_assoc, hW]
      have := inj z (fun x => u x ^ 2) fun _ => sq_nonneg _
      gcongr
    linarith
  have h3 : (R : ℝ) ^ 4 * ∑ x, u x ^ 4 ≤ (R : ℝ) ^ 4 * (100 * W ^ 2) := by
    rw [← cubes e fun x => u x ^ 4]
    calc _ = ∑ z, X z ^ 2 := sum_congr rfl fun z _ => (hX2 z).symm
      _ ≤ ∑ z, 10 * W * X z := sum_le_sum fun z _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hXz z) (hX0 z)
      _ = 10 * W * ∑ z, X z := by rw [mul_sum]
      _ ≤ 10 * W * ((R : ℝ) ^ 4 * (45 * ∑ i, D i + 5 * W)) := by gcongr
      _ ≤ 10 * W * ((R : ℝ) ^ 4 * (5 * W + 5 * W)) := by gcongr
      _ = _ := by ring
  refine (le_of_mul_le_mul_left h3 (by positivity)).trans_eq ?_
  rw [hW]; field_simp

end group

end RH.ClogLimit

end

#print axioms RH.ClogLimit.four_le
#print axioms RH.ClogLimit.tame
