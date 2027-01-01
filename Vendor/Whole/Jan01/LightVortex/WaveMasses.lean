import Vendor.Whole.Jan01.LightVortex.ThreeLeptons
import Vendor.Whole.Dec31.FamilyCoupling.Broken

/-!
# The three waves and the masses of the electron, the muon and the tau

Tom, 2027-01-01: "now join the three waves to the masses"; "electron d8, muon d16, tau d24"; "we have the square solution".

**What the tree had**, used by name: the three waves that triality leaves the masses, one for each of the dimensions 8, 16, 24 (`ThreeLeptons.lean`); Koide's rule on the levels of a turn, and that the twelve contacts of the crystal give it (`RH.FamilyCoupling.koide_iff`, `koide_of_contacts`); what the phase of a turn is, and that nothing fair sets it (`Dec31/FamilyCoupling/Phase.lean`).

**The join.** The wave of `8k` dimensions has the level `a + restE μ (2k)`, and its mass is the square of that.
* **`mass_is_square`**: the matrix of the masses is the square of a matrix that triality keeps, so triality keeps it too, and the three waves are its states, with the squares of the levels.
* **`rises_with_dimension`**: the levels rise with the dimension, 8 below 16 below 24, exactly if the phase of `μ` lies between `−60°` and 0. So the order electron, muon, tau is one hand of the turn; the other hand exchanges 8 and 16.
* `level`: with Koide's rule the levels are `a (1 + √2 cos(δ + 120°))`, `a (1 + √2 cos(δ − 120°))`, `a (1 + √2 cos δ)` for 8, 16, 24 (**`level_eq`**). **`koide_all`**: the rule holds for every `δ`. **`three_positive`**: for `0 < δ < 15°` all three are positive and rise.
* **`tau_from_two`**: so the electron and the muon give the tau: `√m_τ = 2(√m_e + √m_μ) + √(3(m_e + m_μ) + 12 √(m_e m_μ))`.
* **`electron_closes`**: at `δ = 15°` the wave of 8 dimensions has no mass at all, and the muon has `(2 − √3)²` of the mass of the tau. The electron is light because the phase is near there.
* **`koide_is_two`**: Koide's rule says that `2μ/a` has the absolute value `√2`, the size of an eigenvalue of Frobenius at the prime two. (Chapter 7, §7.3.4, has this `√2` as the radius of the circle on which the vacuum's modes lie.)

**In numbers, not in Lean.** With `m_e = 0.51099895` and `m_μ = 105.6583755` MeV, `tau_from_two` is 1776.969, against `1776.93 ± 0.09`. Then `δ = 0.2222220`, where `2/9 = 0.2222222`. With `2/9` put in and the electron's mass alone the others are 105.6594 and 1776.985: the muon is 1 part in 100,000 too heavy, some 450 times its error, so `2/9` is not exact as it stands. With the thesis's electron, 107 golden hops (`electron_is_a_wave`), all three are 0.03 % low.

**What is put in, and not derived.** That the mass is the square of the level. Koide's rule: the contacts give it if the part `a²` is the share of them that stay in the layer and `|μ|²` the share that go up, and that is a reading. The phase `δ`. The size `a`. Three masses ask for three numbers; the rule takes one away, and that is what is tested here. Koide's rule is of 1981 and the phase `2/9` is Brannen's of 2006.

**Triviality check.** With three free numbers any three masses are three such waves. The content is the one relation, and that the order of the masses is the order of the dimensions for one hand.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix RH.TurnCost Real

/-! ## The mass is a square -/

/-- **The mass is the square of the level**: a mass matrix that is the square of `a + turn μ` is kept by triality, and its states are the three waves, with the squares of their levels. -/
theorem mass_is_square (a : ℝ) (μ : ℂ) (j : ℕ) :
    let S := (a : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + turn μ
    S * S * RH.TurnHand.carry = RH.TurnHand.carry * (S * S) ∧ (S * S) *ᵥ RH.TurnCost.wave j = (((a + restE μ j) ^ 2 : ℝ) : ℂ) • RH.TurnCost.wave j := by
  intro S
  have hS : Sᴴ = S := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [S, turn, conjTranspose_apply]
  have h : S * RH.TurnHand.carry = RH.TurnHand.carry * S := (kept_iff hS).2 ⟨a, μ, rfl⟩
  refine ⟨by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc], ?_⟩
  have w := (states_are_waves a μ j).1
  rw [← Matrix.mulVec_mulVec, w, Matrix.mulVec_smul, w, smul_smul]; congr 1; push_cast; ring

/-- **The levels rise with the dimension for one hand only**: the wave of 8 below that of 16 below that of 24 exactly if `−√3 Re μ < Im μ < 0`, a phase between `−60°` and 0. -/
theorem rises_with_dimension (a : ℝ) (μ : ℂ) : (a + restE μ (2 * 1) < a + restE μ (2 * 2) ∧ a + restE μ (2 * 2) < a + restE μ (2 * 3)) ↔ μ.im < 0 ∧ -(√3 * μ.re) < μ.im := by
  obtain ⟨-, -, h1, h2, h3⟩ := three_dimensions μ
  have p : 0 < √3 := by positivity
  have q : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  rw [h1, h2, h3]
  constructor
  · rintro ⟨u, v⟩
    refine ⟨by nlinarith, ?_⟩
    have : -(√3 * μ.im) < 3 * μ.re := by linarith
    nlinarith
  · rintro ⟨u, v⟩
    have k : -(√3 * μ.im) < 3 * μ.re := by nlinarith
    exact ⟨by nlinarith, by linarith⟩

/-! ## With Koide's rule -/

/-- The turn that Koide's rule leaves, with the phase `−δ`. -/
def koideTurn (a δ : ℝ) : ℂ := ⟨a / √2 * cos δ, -(a / √2 * sin δ)⟩

/-- The level of the wave of `8k` dimensions. -/
def level (a δ : ℝ) (k : ℕ) : ℝ := a + restE (koideTurn a δ) (2 * k)

theorem two_over : (2 : ℝ) / √2 = √2 := by rw [div_eq_iff (by positivity)]; exact (mul_self_sqrt (by norm_num)).symm

/-- **The three levels.** -/
theorem level_eq (a δ : ℝ) : level a δ 1 = a * (1 + √2 * cos (δ + 2 * π / 3)) ∧ level a δ 2 = a * (1 + √2 * cos (δ - 2 * π / 3)) ∧ level a δ 3 = a * (1 + √2 * cos δ) := by
  obtain ⟨-, -, h1, h2, h3⟩ := three_dimensions (koideTurn a δ)
  have c : cos (2 * π / 3) = -(1 / 2) := by rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have s : sin (2 * π / 3) = √3 / 2 := by rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have t : a / √2 = a * √2 / 2 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; rw [mul_assoc, mul_self_sqrt (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [level, h1, cos_add, c, s]; simp only [koideTurn, t]; ring
  · rw [level, h2, cos_sub, c, s]; simp only [koideTurn, t]; ring
  · rw [level, h3]; simp only [koideTurn, t]; ring

/-- **Koide's rule holds for every phase**: the masses, the squares of the levels, add up to two thirds of the square of the sum of the levels, which is `3a`. -/
theorem koide_all (a δ : ℝ) : level a δ 1 ^ 2 + level a δ 2 ^ 2 + level a δ 3 ^ 2 = 2 / 3 * (level a δ 1 + level a δ 2 + level a δ 3) ^ 2 ∧ level a δ 1 + level a δ 2 + level a δ 3 = 3 * a := by
  obtain ⟨-, -, h1, h2, h3⟩ := three_dimensions (koideTurn a δ)
  have q : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have r : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have t : a / √2 = a * √2 / 2 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; rw [mul_assoc, mul_self_sqrt (by norm_num)]
  have o := sin_sq_add_cos_sq δ
  have N : (koideTurn a δ).re ^ 2 + (koideTurn a δ).im ^ 2 = a ^ 2 / 2 := by
    simp only [koideTurn, t]; linear_combination (a ^ 2 * √2 ^ 2 / 4) * o + (a ^ 2 / 4) * r
  rw [level, level, level, h1, h2, h3]
  generalize (koideTurn a δ).re = R at N
  generalize (koideTurn a δ).im = J at N
  exact ⟨by linear_combination (2 * J ^ 2) * q + 6 * N, by ring⟩

/-- **All three are positive and rise**, for a phase between 0 and `15°`. -/
theorem three_positive {a δ : ℝ} (ha : 0 < a) (h0 : 0 < δ) (h1 : δ < π / 12) : 0 < level a δ 1 ∧ level a δ 1 < level a δ 2 ∧ level a δ 2 < level a δ 3 := by
  have hp := pi_pos
  have r2 : 0 < √2 := by positivity
  obtain ⟨e1, e2, e3⟩ := level_eq a δ
  have c34 : cos (3 * π / 4) = -(√2 / 2) := by rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  have g1 : cos (3 * π / 4) < cos (δ + 2 * π / 3) := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have g2 : cos (δ + 2 * π / 3) < cos (δ - 2 * π / 3) := by
    rw [← cos_neg (δ - 2 * π / 3)]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have g3 : cos (δ - 2 * π / 3) < cos δ := by
    rw [← cos_neg (δ - 2 * π / 3)]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have q : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  rw [e1, e2, e3]
  refine ⟨mul_pos ha (by rw [c34] at g1; nlinarith), ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left (by nlinarith) ha
  · exact mul_lt_mul_of_pos_left (by nlinarith) ha

/-- **Two masses give the third**: if the squares of three numbers obey Koide's rule and the third is more than twice the sum of the two others, it is this. -/
theorem tau_from_two {x y z : ℝ} (hz : 2 * (x + y) ≤ z) (h : x ^ 2 + y ^ 2 + z ^ 2 = 2 / 3 * (x + y + z) ^ 2) : z = 2 * (x + y) + √(3 * (x ^ 2 + y ^ 2) + 12 * (x * y)) := by
  have e : 3 * (x ^ 2 + y ^ 2) + 12 * (x * y) = (z - 2 * (x + y)) ^ 2 := by linear_combination (-3) * h
  rw [e, sqrt_sq (by linarith)]; ring

/-- **Where the electron closes**: at the phase `15°` the wave of 8 dimensions has no mass, and the one of 16 has `(2 − √3)²` of the mass of the one of 24. -/
theorem electron_closes (a : ℝ) : level a (π / 12) 1 = 0 ∧ level a (π / 12) 2 = (2 - √3) * level a (π / 12) 3 := by
  obtain ⟨e1, e2, e3⟩ := level_eq a (π / 12)
  have q : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have q3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have c34 : cos (3 * π / 4) = -(√2 / 2) := by rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  have c15 : cos (π / 12) = √2 / 2 * (√3 / 2) + √2 / 2 * (1 / 2) := by
    rw [show π / 12 = π / 4 - π / 6 by ring, cos_sub, cos_pi_div_four, cos_pi_div_six, sin_pi_div_four, sin_pi_div_six]
  have s15 : sin (π / 12) = √2 / 2 * (√3 / 2) - √2 / 2 * (1 / 2) := by
    rw [show π / 12 = π / 4 - π / 6 by ring, sin_sub, cos_pi_div_four, cos_pi_div_six, sin_pi_div_four, sin_pi_div_six]
  have c : cos (2 * π / 3) = -(1 / 2) := by rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have s : sin (2 * π / 3) = √3 / 2 := by rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  constructor
  · rw [e1, show π / 12 + 2 * π / 3 = 3 * π / 4 by ring, c34]; linear_combination (-(a / 2)) * q
  · rw [e2, e3, cos_sub, c, s, c15, s15]
    generalize √2 = u at q
    generalize √3 = v at q3
    linear_combination (a * (3 * v ^ 2 - 4 * v - 5) / 8) * q + (3 * a / 4) * q3

/-- **Koide's rule is the prime two**: it says that the turn, in units of half the common part, has the absolute value `√2`. -/
theorem koide_is_two {a : ℝ} (ha : a ≠ 0) (μ : ℂ) : ∑ j : Fin 3, (a + restE μ j) ^ 2 = 2 / 3 * (∑ j : Fin 3, (a + restE μ j)) ^ 2 ↔ Complex.normSq (2 * μ / a) = 2 := by
  rw [RH.FamilyCoupling.koide_iff, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
  have : a * a ≠ 0 := mul_ne_zero ha ha
  rw [div_eq_iff this]
  have n : Complex.normSq (2 : ℂ) = 4 := by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
  rw [n]
  constructor <;> intro h <;> linarith

end RH.LightVortex

end

#print axioms RH.LightVortex.mass_is_square
#print axioms RH.LightVortex.rises_with_dimension
#print axioms RH.LightVortex.level_eq
#print axioms RH.LightVortex.koide_all
#print axioms RH.LightVortex.three_positive
#print axioms RH.LightVortex.tau_from_two
#print axioms RH.LightVortex.electron_closes
#print axioms RH.LightVortex.koide_is_two
