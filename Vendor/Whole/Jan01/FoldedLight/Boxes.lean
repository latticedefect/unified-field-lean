import Vendor.Whole.Jan01.FoldedLight.Fold

/-!
# The crystal's gluons, and the gluons of a box of any side, as light

* **`crystal_light`**: on the one-point crystal of `RH.CrystalStep` the four links together do to the gluon `c` what the four moves `±1, ±i` do to the wave `c` of light on the nine points of `F₉`: `1` for the four
  fast, `−2` for the four slow, and `4` for the wave without colour.
* **`gluon_wave`**: on `ℤ⁴`, with the walls `l` steps apart in the directions 2 and 3 and one unit of flux through them, there is a gluon field with the level `∑ (2 − 2 cos p_i)`,
  `p = (p₀, p₁, 2π n₂/3l, 2π n₃/3l)`, for any `p₀`, `p₁` and any whole `n₂`, `n₃` that are not both divisible by three.
* **`lowest_closes`**: so the least of them on the side `l` is at most `(2π/3l)²`: folded light is still light, and has no mass of its own as the box grows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FoldedLight

open Finset Matrix RH.CrystalStep RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

/-! ## The crystal -/

/-- **The gluons of the crystal are the waves of light on nine points.** -/
theorem crystal_light (c x : F9) : ∑ i, wave c (x + mv i) = (∑ i, wave c (mv i)) * wave c x ∧ avg (gl c) = (∑ i, wave c (mv i)) • gl c ∧
    ∑ i, wave c (mv i) = if c = 0 then 4 else if IsSquare c then 1 else -2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [AddChar.map_add_eq_mul, mul_comm]
  · unfold avg; simp only [link_gl]; rw [← sum_smul]
  · by_cases h : c = 0
    · rw [if_pos h, h]
      have : ∀ i, wave 0 (mv i) = 1 := fun i => by rw [wave_apply]; simp [wedge]
      simp [this]
    · rw [if_neg h, fast_slow h]

/-! ## A box of any side -/

abbrev L4 := Fin 4 → ℤ

/-- The step in the direction `i`. -/
def e4 (i : Fin 4) : L4 := Pi.single i 1

/-- A wave of light with the turn `p i` at each step in the direction `i`. -/
def pw (p : Fin 4 → ℝ) (x : L4) : ℂ := Complex.exp ((∑ i, p i * x i : ℝ) * Complex.I)

theorem pw_add (p : Fin 4 → ℝ) (x y : L4) : pw p (x + y) = pw p x * pw p y := by
  unfold pw
  rw [← Complex.exp_add]; congr 1
  have : ∑ i, p i * ((x + y) i : ℝ) = ∑ i, p i * (x i : ℝ) + ∑ i, p i * (y i : ℝ) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [Pi.add_apply]; push_cast; ring
  rw [this]; push_cast; ring

theorem pw_ne (p : Fin 4 → ℝ) (x : L4) : pw p x ≠ 0 := Complex.exp_ne_zero _

theorem pw_step (p : Fin 4 → ℝ) (i : Fin 4) (n : ℤ) : pw p (n • e4 i) = Complex.exp ((p i * n : ℝ) * Complex.I) := by
  unfold pw e4
  congr 3
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) fun h => absurd (mem_univ i) h]; simp

/-- The level of a wave. -/
theorem pw_lap (p : Fin 4 → ℝ) : lap e4 (pw p) = fun x => ((∑ i, (2 - 2 * Real.cos (p i)) : ℝ) : ℂ) * pw p x := by
  funext x
  unfold lap
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h1 : pw p (e4 i) = Complex.exp (p i * Complex.I) := by have := pw_step p i 1; rw [one_smul] at this; rw [this]; push_cast; rw [mul_one]
  have h2 : pw p (-e4 i) = Complex.exp (-(p i * Complex.I)) := by have := pw_step p i (-1); rw [neg_one_smul] at this; rw [this]; congr 1; push_cast; ring
  rw [pw_add, pw_add, h1, h2, Complex.cos, smul_eq_mul, smul_eq_mul, show -(p i : ℂ) * Complex.I = -(p i * Complex.I) by ring]; ring

/-- The walls, `l` steps apart in the directions 2 and 3. -/
def wallU (l : ℕ) : L4 := (l : ℤ) • e4 2
def wallV (l : ℕ) : L4 := (l : ℤ) • e4 3

/-- The turns of the wave: any two in the directions 0 and 1, and whole numbers of turns round the wide box in the others. -/
def turns (l : ℕ) (p₀ p₁ : ℝ) (n₂ n₃ : ℤ) : Fin 4 → ℝ := ![p₀, p₁, 2 * Real.pi * n₂ / (3 * l), 2 * Real.pi * n₃ / (3 * l)]

theorem om_exp (n : ℤ) : Complex.exp ((2 * Real.pi * n / 3 : ℝ) * Complex.I) = om ^ (n : ZMod 3).val := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n = (n : ZMod 3).val + 3 * k := by
    have h1 : ((n - (n : ZMod 3).val : ℤ) : ZMod 3) = 0 := by push_cast; rw [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h1
    exact ⟨k, by push_cast at hk; linarith⟩
  have h2 : om = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl
  rw [h2, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  have h3 : (n : ℂ) = ((n : ZMod 3).val : ℂ) + 3 * k := by exact_mod_cast congrArg (fun m : ℤ => (m : ℂ)) hk
  push_cast
  linear_combination (2 * Real.pi * Complex.I / 3) * h3

theorem pw_wall {l : ℕ} (hl : 0 < l) (p₀ p₁ : ℝ) (n₂ n₃ : ℤ) : pw (turns l p₀ p₁ n₂ n₃) (wallU l) = om ^ (n₂ : ZMod 3).val ∧ pw (turns l p₀ p₁ n₂ n₃) (wallV l) = om ^ (n₃ : ZMod 3).val := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  constructor
  · rw [wallU, pw_step, ← om_exp]; congr 3
    show 2 * Real.pi * n₂ / (3 * l) * ((l : ℤ) : ℝ) = _; push_cast; field_simp
  · rw [wallV, pw_step, ← om_exp]; congr 3
    show 2 * Real.pi * n₃ / (3 * l) * ((l : ℤ) : ℝ) = _; push_cast; field_simp

theorem pw_nsmul (p : Fin 4 → ℝ) (w : L4) (n : ℕ) : pw p (n • w) = pw p w ^ n := by
  induction n with
  | zero => simp [pw]
  | succ n ih => rw [add_smul, one_smul, pw_add, ih, pow_succ]

/-- Across the walls the wave of light is one of the nine. -/
theorem pw_tr {l : ℕ} (hl : 0 < l) (p₀ p₁ : ℝ) (n₂ n₃ : ℤ) (y : F9) : pw (turns l p₀ p₁ n₂ n₃) (tr (wallU l) (wallV l) y) = wave ⟨-(n₃ : ZMod 3), (n₂ : ZMod 3)⟩ y := by
  obtain ⟨h1, h2⟩ := pw_wall hl p₀ p₁ n₂ n₃
  unfold tr
  rw [pw_add, pw_nsmul, pw_nsmul, h1, h2, wave_apply, ← pow_mul, ← pow_mul, ← pow_add, pow_eq_pow_mod _ om_cube]
  have key : ∀ (a b : ZMod 3) (y : F9), (a.val * y.re.val + b.val * y.im.val) % 3 = (wedge y ⟨-b, a⟩).val := by decide
  rw [key]

/-- **The gluon waves of a box of any side.** -/
theorem gluon_wave {l : ℕ} (hl : 0 < l) (p₀ p₁ : ℝ) {n₂ n₃ : ℤ} (hn : ¬ ((3 : ℤ) ∣ n₂ ∧ (3 : ℤ) ∣ n₃)) :
    ∃ X : L4 → M3, IsGlue (wallU l) (wallV l) X ∧ (∀ x, Matrix.trace (X x) = 0) ∧ X ≠ 0 ∧ lap e4 X = fun x => ((∑ i, (2 - 2 * Real.cos (turns l p₀ p₁ n₂ n₃ i)) : ℝ) : ℂ) • X x := by
  refine (folded_light (u := wallU l) (v := wallV l) e4 _).2 ⟨pw (turns l p₀ p₁ n₂ n₃), ⟨fun x => ?_, fun x => ?_⟩, fun x => ?_, fun h => pw_ne _ 0 (congrFun h 0), pw_lap _⟩
  · rw [pw_add, pw_nsmul, (pw_wall hl p₀ p₁ n₂ n₃).1, ← pow_mul, mul_comm _ 3, pow_mul, om_cube, one_pow, mul_one]
  · rw [pw_add, pw_nsmul, (pw_wall hl p₀ p₁ n₂ n₃).2, ← pow_mul, mul_comm _ 3, pow_mul, om_cube, one_pow, mul_one]
  · have hc : (⟨-(n₃ : ZMod 3), (n₂ : ZMod 3)⟩ : F9) ≠ 0 := fun h => hn (by
      have h1 : (n₂ : ZMod 3) = 0 := congrArg QuadraticAlgebra.im h
      have h2 : (n₃ : ZMod 3) = 0 := neg_eq_zero.1 (congrArg QuadraticAlgebra.re h)
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h2⟩)
    simp only [pw_add, pw_tr hl]
    rw [← mul_sum, wave_sum, if_neg hc, mul_zero]

/-- **Folded light has no mass of its own**: on the side `l` there is a gluon wave with the level at most `(2π/3l)²`. -/
theorem lowest_closes {l : ℕ} (hl : 0 < l) :
    ∃ (E : ℝ) (X : L4 → M3), 0 ≤ E ∧ E ≤ (2 * Real.pi / (3 * l)) ^ 2 ∧ IsGlue (wallU l) (wallV l) X ∧ (∀ x, Matrix.trace (X x) = 0) ∧ X ≠ 0 ∧ lap e4 X = fun x => (E : ℂ) • X x := by
  obtain ⟨X, h1, h2, h3, h4⟩ := gluon_wave hl 0 0 (n₂ := 1) (n₃ := 0) (by norm_num)
  refine ⟨_, X, ?_, ?_, h1, h2, h3, h4⟩
  · exact sum_nonneg fun i _ => by linarith [Real.cos_le_one (turns l 0 0 1 0 i)]
  · rw [Fin.sum_univ_four]
    have t0 : turns l 0 0 1 0 0 = 0 := rfl
    have t1 : turns l 0 0 1 0 1 = 0 := rfl
    have t2 : turns l 0 0 1 0 2 = 2 * Real.pi / (3 * l) := by show 2 * Real.pi * ((1 : ℤ) : ℝ) / (3 * l) = _; push_cast; rw [mul_one]
    have t3 : turns l 0 0 1 0 3 = 0 := by show 2 * Real.pi * ((0 : ℤ) : ℝ) / (3 * l) = _; push_cast; rw [mul_zero, zero_div]
    rw [t0, t1, t2, t3, Real.cos_zero]
    linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / (3 * l))]

end RH.FoldedLight
