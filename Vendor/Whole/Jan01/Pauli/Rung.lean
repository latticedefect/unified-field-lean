import Vendor.Whole.Dec31.ThesisCh5.HeckeTable
import Vendor.Whole.Jan01.ThesisCh12.Numbers
import Vendor.Whole.Jan01.ThesisCh12.Stiffness
import Vendor.Whole.Jan01.TorsionForms.Electron
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Modes

/-!
# The thesis's electron mass, joined: the depth from the network at 197, and what it says of the turn and of a hole

**In plain words.** The thesis puts the electron 107 golden steps below Planck's mass, with the factor `25/27` under the root: `m = m_Pl φ^{−107} √(25/27)` (derivation chain; chapters 7, 12). The pieces were in four places. Here they are one.

* **`depth_is_197`**: the number 107 is a count on the electron's own network, the one at 197: twice its closed walks of two steps and once those of one, `2 · 53 + 1`. Since walks of one and of two steps are `54` together there, and `54` at 167 as well, it is also the derivation chain's `2 · 54 − 1`: the one taken away is the single loop at 197. (`RH.ThesisCh5.HeckeTable.tower_chords`.)
* `rungMass G`: that mass, for Newton's constant `G` in units `ħ = c = 1`. **`rung_coupling`**: `G m² = (25/27) φ^{−214}`, which is `25/27` of the lattice's shear over its squeeze at the golden hole of rung 107 (`RH.ThesisCh12.Stiffness.electron_rung`). `rung_planck`: Planck's mass from it.
* **`rung_turns`**: dust of such electrons turns the universe at the curvature `(400/9) φ^{−214}/G` (`electron_turns`).
* **`rung_hole`**: a hole at rest is as hot as such an electron is heavy exactly if its length `GM` is `φ^{107} √(27/25) √G/8π`.

* **`two_forms`**: the derivation chain has `1/(1 + (4 + φ)/144)²` where chapter 12 has `25/27`. The `4` is the trace of the network at 167. The two differ by less than one part in two thousand.

**Status.** The theorems are exact. That this mass is the electron's is a reading and not derived: nothing here says why the depth is this count, or why `25/27` or `(4 + φ)/144`. Against the measured values (CODATA 2022), in Planck's mass over the electron's: chapter 12's form is `0.031 %` off, the chain's `0.0098 %`, and the error of the measured ratio, which is that of `G`, is `0.0011 %`.
**What is left, and the vacuum.** `Vacuum.lean` says whose the `25` and the `27` are, and gives the one correction that fits. Of what the thesis has already, tried as they stand, with nothing adjusted (2027-01-01, after reading chapter 6 and chapter 7.5 of the September text): the digits of `α`, the electron's magnetic digits at 197, the resolvents at 197 and 167, the first step of the flow at 197 (`RH.ThesisDirac.electron_slope`): none fits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Real RH.TorsionForms RH.TorsionBounce RH.DiracTwistor RH.ThesisCh4.Cascade RH.FillM8
open scoped Matrix

/-- **The depth 107 is a count of closed walks on the network at 197**, and the same as `2 · 54 − 1`. -/
theorem depth_is_197 : (107 : ℤ) = 2 * (Bm c197 ^ 2).trace + (Bm c197).trace ∧ (Bm c197).trace = 1 ∧ (Bm c197 ^ 2).trace = 53 ∧ (Bm c197).trace + (Bm c197 ^ 2).trace = 54 ∧ (107 : ℤ) = 2 * 54 - 1 := by
  have h := RH.ThesisCh5.HeckeTable.tower_chords
  have w := RH.ThesisCh5.HeckeTable.tower_walks.1
  simp only [Prod.mk.injEq] at w
  exact ⟨h.2.1.symm, w.1, w.2.1, h.2.2.2.1, by norm_num⟩

/-- **The chain's factor and chapter 12's** differ by less than one part in two thousand; the `4` is the trace of the step at 2 at 167. -/
theorem two_forms : (1 + (((RH.Thesis.Framework.Brandt.B167.trace : ℤ) : ℝ) + goldenRatio) / 144) ^ 2 < 27 / 25 ∧ 27 / 25 - (1 + (((RH.Thesis.Framework.Brandt.B167.trace : ℤ) : ℝ) + goldenRatio) / 144) ^ 2 < 1 / 2000 := by
  have t : RH.Thesis.Framework.Brandt.B167.trace = 4 := by decide +kernel
  have h1 : (1.618 : ℝ) < goldenRatio := by
    have : (2.236 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [goldenRatio]; linarith
  have h2 : goldenRatio < (1.6181 : ℝ) := by
    have : √5 < (2.2362 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [goldenRatio]; linarith
  rw [t]; push_cast
  constructor <;> nlinarith

/-- **The thesis's electron mass**: 107 golden steps below Planck's, with `25/27` under the root. -/
def rungMass (G : ℝ) : ℝ := (goldenRatio ^ 107)⁻¹ * √(25 / 27) / √G

variable {G : ℝ}

theorem rungMass_pos (hG : 0 < G) : 0 < rungMass G := by
  have := goldenRatio_pos; unfold rungMass; positivity

/-- **Its coupling to gravity** is `(25/27) φ^{−214}`. -/
theorem rung_sq (hG : 0 < G) : G * rungMass G ^ 2 = 25 / 27 * (goldenRatio ^ 214)⁻¹ := by
  have hφ := goldenRatio_pos
  rw [rungMass, div_pow, mul_pow, sq_sqrt hG.le, sq_sqrt (by norm_num), inv_pow, ← pow_mul, mul_div_cancel₀ _ hG.ne', mul_comm]

/-- **It is `25/27` of the lattice's shear over its squeeze**, at the golden hole of rung 107. -/
theorem rung_coupling (hG : 0 < G) {m : ℕ} (i : Fin (m + 2)) :
    ∃ k l : ℝ, RH.LatticeStiffness.Stiff (fun t => RH.GravityLaw.ManyPoints.coupling (RH.LatticeStiffness.ring i (RH.ThesisCh12.Stiffness.goldPt 107 (by norm_num)) (t +ᵥ RH.ThesisCh12.Stiffness.goldPt 107 (by norm_num)))) k ∧
      RH.LatticeStiffness.Stiff (fun t => RH.GravityLaw.ManyPoints.coupling (RH.LatticeStiffness.ring i (RH.ThesisCh12.Stiffness.goldPt 107 (by norm_num)) (RH.LatticeStiffness.squeeze t (RH.ThesisCh12.Stiffness.goldPt 107 (by norm_num))))) l ∧
      G * rungMass G ^ 2 = 25 / 27 * (k / l) := by
  obtain ⟨k, l, hk, hl, -, -, h⟩ := RH.ThesisCh12.Stiffness.electron_rung i
  exact ⟨k, l, hk, hl, by rw [rung_sq hG, h]⟩

/-- Planck's mass is `φ^{107} √(27/25)` of them. -/
theorem rung_planck (hG : 0 < G) : 1 / √G = rungMass G * goldenRatio ^ 107 * √(27 / 25) := by
  refine RH.ThesisCh12.Numbers.planck_from_alphaG (rungMass_pos hG) (by positivity) ?_
  rw [← mul_comm (25 / 27 : ℝ), ← rung_sq hG, div_pow, div_pow, sq_sqrt hG.le]; field_simp

/-- **Where such electrons turn the universe**: the curvature is never more than `(400/9) φ^{−214}/G`, and is that at the turn. -/
theorem rung_turns (hG : 0 < G) {n : ℝ} (hn : 0 < n) {u : Fin 4 → ℂ} (h : gam 0 *ᵥ u = u) (h1 : amount u = 1) :
    let S := 2 * π * G * sq3 (n • spinIn u)
    (∀ p : RH.GravityLaw.Coord 4, |RH.GravityLaw.scalarCurvature (sheared G (rungMass G * n) S fun _ _ => 0) p| ≤ 400 / 9 * (goldenRatio ^ 214)⁻¹ / G) ∧
    ∀ p : RH.GravityLaw.Coord 4, p 0 = 0 → RH.GravityLaw.scalarCurvature (sheared G (rungMass G * n) S fun _ _ => 0) p = 400 / 9 * (goldenRatio ^ 214)⁻¹ / G := by
  have e : 48 * rungMass G ^ 2 = 400 / 9 * (goldenRatio ^ 214)⁻¹ / G := by
    rw [eq_div_iff hG.ne']; linear_combination 48 * rung_sq hG
  have q := electron_turns hG (rungMass_pos hG) hn h h1
  dsimp only at q ⊢
  rw [e] at q
  exact ⟨q.2.2.1, q.2.2.2⟩

/-- **The hole that is as hot as such an electron is heavy**: `L = GM` is its length, `κ/2π` its temperature. -/
theorem rung_hole (hG : 0 < G) {L : ℝ} (hL : 0 < L) : RH.KerrComplexTime.kp L 0 / (2 * π) = rungMass G ↔ L = goldenRatio ^ 107 * √(27 / 25) * √G / (8 * π) := by
  have hπ := pi_pos
  have m0 := rungMass_pos hG
  have sG := sqrt_pos.2 hG
  have hP := rung_planck hG
  have hP' : 1 = rungMass G * (goldenRatio ^ 107 * √(27 / 25) * √G) := by
    rw [div_eq_iff sG.ne'] at hP; rw [hP]; ring
  rw [(RH.GravityLaw.Bogoliubov.rp_zero hL).2.2.1]
  constructor
  · intro h
    have h' : 1 = rungMass G * (8 * π * L) := by rw [← h]; field_simp; norm_num
    rw [eq_div_iff (by positivity)]
    exact mul_left_cancel₀ m0.ne' (by linear_combination hP' - h')
  · intro h
    have h' : 8 * π * L = goldenRatio ^ 107 * √(27 / 25) * √G := by rw [h]; field_simp
    rw [← h'] at hP'
    rw [show 1 / (4 * L) / (2 * π) = 1 / (8 * π * L) by field_simp; norm_num, div_eq_iff (by positivity)]
    exact hP'

end RH.Pauli

#print axioms RH.Pauli.depth_is_197
#print axioms RH.Pauli.rung_coupling
#print axioms RH.Pauli.rung_turns
#print axioms RH.Pauli.rung_hole
#print axioms RH.Pauli.two_forms
