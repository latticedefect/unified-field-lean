import Vendor.Whole.Jan01.LightVortex.Leak
import Vendor.Whole.Jan01.LightVortex.Triangle
import Vendor.Whole.Jan01.FourColours.Legs
import Vendor.Whole.Jan01.Leptons.Fields

/-!
# Triality turns the electron into the muon into the tau, and the three dimensions 8, 16, 24 are its three waves

Tom, 2027-01-01: "doesn't Lisi's work identify the particles", "Prove it", "the extra dimensions: electron d8, muon d16, tau d24".

**What the tree had**, used by name: Lisi's triality on `E₈` (`RH.LisiTriality.tri`) and the isometry that reads it as the turn of the three families and the three quark colours together, keeping the electric charge (`RH.FourColours.hand_tri`, `tri_keeps_charge`); the electron's root (`RH.Leptons.leps`, `lepton_all`); light in `8k` dimensions and its three phases (`rung_phase`, `Twist.lean`); the levels of a turn (`RH.TurnCost.rest_energies`).

**1. Who they are.** **`triality_turns`**: triality takes the root of the electron to that of the muon, that to the tau's, and that back. `lepton_facts`: all three are roots of `E₈`, one in each family, with the charge `−1` and no colour.

**2. What is heavy is a wave and not a root.** Let the masses be a Hermitian matrix on the three roots.
* **`roots_weigh_the_same`**: if triality keeps it and the three roots themselves are its states, they have one mass.
* **`kept_iff`**: triality keeps it exactly if it is a number and a turn of the triangle, `a + turn μ`. **`states_are_waves`**: its states are then the three waves over the three roots, each equally strong on all three, with the levels `a + restE μ j`, which can be three different numbers (`RH.FamilyCoupling.three_masses_iff`).

**3. The dimensions.** **`dimension_is_wave`**: triality multiplies the wave `2k` by the number by which one turn of its time multiplies light on an even self-dual lattice of `8k` dimensions. So the three waves belong to 8, 16 and 24 dimensions, one each; 24 is the one that triality leaves as it is, and 32 is 8 again.

**What it teaches.** The root is the name, and the wave is what has a mass. With triality kept the roots cannot differ in mass and the waves can. One count of three has four faces: the families, the colours of the crystal, the thirds of a turn, and the dimensions 8, 16, 24.

**What does not come out.** The masses: `a` and `μ` are three numbers for three masses. Which wave is which lepton: that the electron is the one of 8 dimensions, the muon of 16 and the tau of 24 is Tom's reading; what is proved is that there are three waves and that they match the three dimensions. That nature's masses keep triality is not known. `E₈`'s own coupling gives the leptons the masses of the down quarks, which is not what is measured (`RH.Leptons.electron_is_down`).

**Triviality check.** `kept_iff` is that a matrix which commutes with a shift of three places is circulant. `triality_turns` is `hand_tri` on one root. The content is that the shift is Lisi's, and that its three numbers are the phases of light in 8, 16 and 24 dimensions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix RH.TurnCost RH.TurnHand RH.LisiTriality RH.FourColours
open RH.FamilyCoupling (V8 Lat root_iff root_of fam)

/-! ## 1. Who they are -/

/-- The electron, the muon and the tau as roots of `E₈`, in doubled coordinates: the family is the place of the one `+1` among the first three. -/
def lepton : Fin 3 → V8 := ![![1, -1, -1, -1, -1, 1, 1, 1], ![-1, 1, -1, -1, -1, 1, 1, 1], ![-1, -1, 1, -1, -1, 1, 1, 1]]

/-- Lisi's triality in the coordinates of the families. -/
def triality (y : V8) : V8 := hand (tri (back y))

theorem lepton_root (k : Fin 3) : lepton k ∈ RH.GluedGenus.e8RootsDbl := by
  fin_cases k <;> exact root_of (by decide) (by decide) (by decide)

/-- **One in each family, with the electron's charge and no colour**; the first is the electron of `RH.Leptons`. -/
theorem lepton_facts (k : Fin 3) : lepton k ∈ RH.GluedGenus.e8RootsDbl ∧ fam k (lepton k) ∧ charge (lepton k) = -1 ∧ digit 1 (lepton k) = 0 ∧ lepton 0 = RH.Leptons.leps 0 := by
  refine ⟨lepton_root k, ?_, ?_, ?_, rfl⟩
  · fin_cases k <;> simp [fam, lepton]
  · have h : ∀ k : Fin 3, 3 * lepton k 3 - (lepton k 5 + lepton k 6 + lepton k 7) = -6 := by decide
    have h' : (3 * (lepton k 3 : ℚ) - (lepton k 5 + lepton k 6 + lepton k 7)) = ((3 * lepton k 3 - (lepton k 5 + lepton k 6 + lepton k 7) : ℤ) : ℚ) := by push_cast; ring
    rw [charge_apply, h', h k]; norm_num
  · rw [(digit_eq _).2.1]; fin_cases k <;> decide

/-- **Triality turns the electron into the muon, the muon into the tau, and the tau into the electron.** -/
theorem triality_turns (k : Fin 3) : triality (lepton k) = lepton (k + 1) := by
  have h : Lat (lepton k) := ((root_iff _).1 (lepton_root k)).1
  rw [triality, hand_tri (back_lat h), hand_back h]
  fin_cases k <;> decide

/-- After three turns each is itself. -/
theorem three_turns (k : Fin 3) : triality (triality (triality (lepton k))) = lepton k := by
  rw [triality_turns, triality_turns, triality_turns]; congr 1; fin_cases k <;> rfl

/-! ## 2. What is heavy is a wave -/

/-- **If the roots themselves are the states of mass, triality makes them equally heavy.** -/
theorem roots_weigh_the_same (d : Fin 3 → ℂ) : diagonal d * RH.TurnHand.carry = RH.TurnHand.carry * diagonal d ↔ d 0 = d 1 ∧ d 1 = d 2 := by
  constructor
  · intro h
    have a := congrFun (congrFun h 0) 1
    have b := congrFun (congrFun h 1) 2
    rw [diagonal_mul, mul_diagonal] at a b
    simp [RH.TurnHand.carry] at a b
    exact ⟨a, b⟩
  · rintro ⟨h1, h2⟩
    have e : ∀ i, d i = d 2 := by intro i; fin_cases i <;> simp [h1, h2]
    ext i j
    rw [diagonal_mul, mul_diagonal, e i, e j, mul_comm]

/-- **What triality keeps is a number and a turn.** -/
theorem kept_iff {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Mᴴ = M) : M * RH.TurnHand.carry = RH.TurnHand.carry * M ↔ ∃ (a : ℝ) (μ : ℂ), M = (a : ℂ) • 1 + turn μ := by
  constructor
  · intro h
    have e : ∀ i j, (M * RH.TurnHand.carry) i j = (RH.TurnHand.carry * M) i j := fun i j => by rw [h]
    have e1 := e 0 1; have e2 := e 1 2; have e3 := e 0 2; have e4 := e 1 0; have e5 := e 1 1
    simp [RH.TurnHand.carry, Matrix.mul_apply, Fin.sum_univ_three] at e1 e2 e3 e4 e5
    have c : ∀ i j, (starRingEnd ℂ) (M j i) = M i j := fun i j => by have := congrFun (congrFun hM i) j; rwa [conjTranspose_apply] at this
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (a : ℂ) = M 0 0 := ⟨_, Complex.conj_eq_iff_re.1 (c 0 0)⟩
    have m11 : M 1 1 = a := by rw [ha]; exact e1.symm
    have m22 : M 2 2 = a := by rw [← m11]; exact e2.symm
    have m12 : M 1 2 = M 0 1 := e3.symm
    have m20 : M 2 0 = M 0 1 := by rw [← m12]; exact e4.symm
    have m10 : M 1 0 = (starRingEnd ℂ) (M 0 1) := (c 1 0).symm
    have m21 : M 2 1 = (starRingEnd ℂ) (M 0 1) := by rw [← m10]; exact e5.symm
    have m02 : M 0 2 = (starRingEnd ℂ) (M 0 1) := by rw [← m20]; exact (c 0 2).symm
    refine ⟨a, M 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, ← ha, m11, m22, m12, m20, m10, m21, m02]
  · rintro ⟨a, μ, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RH.TurnHand.carry, turn, Matrix.mul_apply, Fin.sum_univ_three]

/-- **The states of mass are the three waves over the three leptons**, each equally strong on all three. -/
theorem states_are_waves (a : ℝ) (μ : ℂ) (j : ℕ) : ((a : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + turn μ) *ᵥ RH.TurnCost.wave j = ((a + restE μ j : ℝ) : ℂ) • RH.TurnCost.wave j ∧ ∀ k, ‖RH.TurnCost.wave j k‖ = 1 := by
  constructor
  · have h := rest_energies μ j
    rw [energy_zero] at h
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, ← add_smul]; push_cast; rfl
  · have o : ‖om‖ = 1 := by
      have h : ‖om‖ ^ 3 = 1 := by rw [← norm_pow, om_cube, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
    intro k; fin_cases k <;> simp [RH.TurnCost.wave, o]

/-! ## 3. The dimensions -/

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN in
/-- **The dimension is the wave**: triality multiplies the wave `2k` over the three leptons by one number, and it is the number by which one turn of time multiplies light on an even lattice of `8k` dimensions. In 24 it is one, and in `8(k + 3)` it is that of `8k`. -/
theorem dimension_is_wave {n k : ℕ} (hn : n = 8 * k) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] (hE : EvenNormSq L) (c : ℂ) :
    (RH.TurnHand.carry *ᵥ RH.TurnCost.wave (2 * k) = c • RH.TurnCost.wave (2 * k) ↔ ∀ τ, lightZ L (τ + 1) = c * lightZ L τ) := by
  rw [rung_phase L hn hE c]
  have h := rung_is_colour k
  rw [third_turn] at h
  rw [h]
  constructor
  · intro e
    have := congrFun e 0
    simpa [RH.TurnCost.wave] using this.symm
  · rintro rfl; rfl

/-- **Three dimensions, three waves**: the phases at 8, 16 and 24 are different, 24 is left as it is, and 32 is 8. -/
theorem three_dimensions (μ : ℂ) : (om ^ (2 * 1) ≠ om ^ (2 * 2) ∧ om ^ (2 * 2) ≠ om ^ (2 * 3) ∧ om ^ (2 * 1) ≠ om ^ (2 * 3) ∧ om ^ (2 * 3) = 1 ∧ om ^ (2 * 4) = om ^ (2 * 1)) ∧ restE μ (2 * 4) = restE μ (2 * 1) ∧
    restE μ (2 * 1) = -μ.re + √3 * μ.im ∧ restE μ (2 * 2) = -μ.re - √3 * μ.im ∧ restE μ (2 * 3) = 2 * μ.re := by
  have h1 : om ^ (2 * 2) = om ^ 1 := by linear_combination om * om_cube
  have h2 : om ^ (2 * 3) = om ^ 0 := by rw [pow_mul', om_cube, one_pow, pow_zero]
  refine ⟨eight_sixteen_twentyfour, (level_reset μ).1 1, restE_two μ, ?_, ?_⟩
  · rw [← restE_one, restE, restE, h1]
  · rw [← restE_zero, restE, restE, h2]

end RH.LightVortex

end

#print axioms RH.LightVortex.lepton_facts
#print axioms RH.LightVortex.triality_turns
#print axioms RH.LightVortex.three_turns
#print axioms RH.LightVortex.roots_weigh_the_same
#print axioms RH.LightVortex.kept_iff
#print axioms RH.LightVortex.states_are_waves
#print axioms RH.LightVortex.dimension_is_wave
#print axioms RH.LightVortex.three_dimensions
