import Vendor.Whole.Dec25.AbcStacking.ColourHole
import Vendor.Whole.Dec24.PlaneJoins.LeechTheta

/-!
# Every even self-dual lattice of dimension 24 weighs the handedness of a universe, and its roots are the weight

Tom, 2026-12-25: "yeah its a time crystal and chirality abc stacking", "Push, keep chasing".

`ColourHole.lean`: four crystals, the lattice `E₈`, give the height `|F|²` of a closed universe's stacking peak `F = p + ωq + ω²r` and nothing else. The peak has a phase too, and the imaginary part of `F³` is the
handedness `(p − q)(q − r)(r − p)` of the three faces (`RH.AbcStacking.factor_cube`), which `|F|²` does not show. Lattices of dimension 24 show it. `latHeat L y = ∑ e^{−πy|x|²}` over the vectors of `L`, `N = rR L 1` its number of roots.

* **`lattice_hole`**: for an even self-dual `L` and a hole of mass `M`, spin `a`, half gap `D = √(M² − a²)`, time `y` and scale `c` (the arithmetic–geometric mean of `D` and `M`):
  `c¹² · latHeat L y = (M⁴ − (aD)²)³ + (N − 720)/256 · (M a D)⁴`.
* **`lattice_sees_hand`**: for a universe with the faces `p > q > r`, at the time of its hole: `c¹² · latHeat L y = Re(F³)² + (7/12 + N/1728) · Im(F³)²`. So all these lattices give the same weight to the part of the peak
  that has no hand, and each gives the handed part a weight of its own, set by its number of roots. With `720` roots, three copies of `E₈`, the weight is `1` and the sum is `|F|⁶`, blind to the hand again.
* `leech_sees_hand`: the Leech lattice has no root and gives the least weight, `7/12`.

**Triviality check.** That the theta series is `E₄³ + (N − 720)Δ` is known, and is the tree's `RH.PlaneJoins.lattice_theta` and `theta_leechQ`, used by name; that `Δ` is the square of the product of the three differences
is Jacobi's. The new step is one line of algebra on the two: written with `F³`, `E₄³ + (N − 720)Δ` is `Re² + (7/12 + N/1728) Im²`. New in the tree are the reading, and that it holds for a hole and for a universe.

What is not here: which hand it is. `Im(F³)` enters by its square, so left and right give the same number; a lattice sees how much a universe is handed, not which way.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourStack

open RH.HoleComplexTime RH.HalphenFlow RH.GaussMean RH.AbcStacking SPPort
open SPPort.SpherePacking.Dim24 SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify RH.PlaneJoins
open scoped Real

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-! ## 1. The two modular forms at a hole's time -/

theorem E4_at {y : ℝ} (hy : 0 < y) : ModularForm.E₄ (iy y hy) = ((fourSum y : ℝ) : ℂ) := by
  have h4 := congrFun SPPort.SpherePacking.ModularForms.E₄_eq_thetaE4 (iy y hy)
  simp only [SPPort.SpherePacking.ModularForms.thetaE4, Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at h4
  obtain ⟨e2, e4', e3⟩ := sq_axis hy
  rw [real_eq H₂_imag_axis_real hy, real_eq H₄_imag_axis_real hy, ← e2, ← e4'] at h4
  have ht := triple_axis hy
  have hd : dY y ^ 2 = mY y ^ 2 - aY y ^ 2 := by linarith
  refine Eq.trans h4 ?_
  rw [crystals_axis hy, hd]
  push_cast
  ring

theorem port_delta (z : UpperHalfPlane) : SPPort.Δ z = ModularForm.discriminant z := RH.LadderRing.portDelta_eq_vendored z

/-- The discriminant is the fourth power of mass times spin times gap. -/
theorem disc_at {y : ℝ} (hy : 0 < y) : ModularForm.discriminant (iy y hy) = (((mY y * aY y * dY y) ^ 4 / 256 : ℝ) : ℂ) := by
  obtain ⟨e2, e4', e3⟩ := sq_axis hy
  have rh3 : H₃ (iy y hy) = ((mY y ^ 2 : ℝ) : ℂ) := by
    rw [← congrFun jacobi_identity (iy y hy), Pi.add_apply, real_eq H₂_imag_axis_real hy, real_eq H₄_imag_axis_real hy, ← e2, ← e4', ← triple_axis hy]
    push_cast
    rfl
  have h : SPPort.Delta (iy y hy) = (((mY y * aY y * dY y) ^ 4 / 256 : ℝ) : ℂ) := by
    rw [Delta_eq_H₂_H₃_H₄, rh3, real_eq H₂_imag_axis_real hy, real_eq H₄_imag_axis_real hy, ← e2, ← e4']
    push_cast
    ring
  rw [← port_delta, ← h]
  rfl

/-! ## 2. The heat of a lattice -/

/-- `∑ e^{−πy|x|²}` over the vectors of the lattice. -/
def latHeat (L : Submodule ℤ ℝ²⁴) (y : ℝ) : ℝ := ∑' x : L, Real.exp (-(π * y * ‖(x : ℝ²⁴)‖ ^ 2))

theorem latHeat_coe (L : Submodule ℤ ℝ²⁴) {y : ℝ} (hy : 0 < y) : ((latHeat L y : ℝ) : ℂ) = thetaSeriesUHP L (iy y hy) := by
  show _ = ∑' z : L, thetaTerm L ((iy y hy : UpperHalfPlane) : ℂ) z
  rw [latHeat, Complex.ofReal_tsum]
  refine tsum_congr fun x => ?_
  rw [thetaTerm, Complex.ofReal_exp]
  congr 1
  show _ = (π : ℂ) * Complex.I * ((‖(x : ℝ²⁴)‖ ^ 2 : ℝ) : ℂ) * (Complex.I * y)
  push_cast
  linear_combination (-(π * y * (‖(x : ℝ²⁴)‖ : ℂ) ^ 2)) * Complex.I_sq

theorem latHeat_axis {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) {y : ℝ} (hy : 0 < y) :
    latHeat L y = fourSum y ^ 3 + ((rR L 1 : ℝ) - 720) / 256 * (mY y * aY y * dY y) ^ 4 := by
  have h := lattice_theta hE hU (iy y hy)
  rw [← (theta_leechQ (iy y hy)).1, (theta_leechQ (iy y hy)).2, E4_at hy, disc_at hy, ← latHeat_coe L hy] at h
  have h' : ((latHeat L y : ℝ) : ℂ) = ((fourSum y ^ 3 + ((rR L 1 : ℝ) - 720) / 256 * (mY y * aY y * dY y) ^ 4 : ℝ) : ℂ) := by
    rw [h]
    push_cast
    ring
  exact Complex.ofReal_injective h'

/-! ## 3. The hole -/

theorem gap_scale {M a y c : ℝ} (hy : 0 < y) (hc : 0 < c) (hM : M = c * mY y) (ha : a = c * aY y) : RH.KerrComplexTime.D M a = c * dY y := by
  have hd := (pos_axis hy).2.1
  unfold RH.KerrComplexTime.D
  rw [show M ^ 2 - a ^ 2 = (c * dY y) ^ 2 by rw [hM, ha]; linear_combination (-(c ^ 2)) * triple_axis hy]
  exact Real.sqrt_sq (mul_pos hc hd).le

/-- **The heat of any even self-dual lattice of dimension 24, at a hole's time**: the cube of the four crystals' `M⁴ − (aD)²`, and the fourth power of `MaD` as often as the number of roots says. -/
theorem lattice_hole {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) {M a y : ℝ} (ht : HasTime M a y) :
    mean (RH.KerrComplexTime.D M a) M ^ 12 * latHeat L y =
      (M ^ 4 - (a * RH.KerrComplexTime.D M a) ^ 2) ^ 3 + ((rR L 1 : ℝ) - 720) / 256 * (M * a * RH.KerrComplexTime.D M a) ^ 4 := by
  have h1 := hole_is_four_crystals ht
  obtain ⟨hy, c, hc, hM, ha⟩ := ht
  have hs : mean (RH.KerrComplexTime.D M a) M = c := scale_is_agm hy hc hM ha
  have hD := gap_scale hy hc hM ha
  rw [hs] at h1 ⊢
  have e : M ^ 4 - (a * RH.KerrComplexTime.D M a) ^ 2 = c ^ 4 * fourSum y := by
    rw [← h1, hD, hM, ha]
    linear_combination (-(c ^ 4 * aY y ^ 2)) * triple_axis hy
  rw [e, latHeat_axis hE hU hy, hD, hM, ha]
  ring

/-! ## 4. The universe -/

/-- The cube of the stacking peak: its square is that of the peak, and its imaginary part is the handedness. -/
theorem peak_cube (p q r : ℝ) : (factor p q r ^ 3).re ^ 2 + (factor p q r ^ 3).im ^ 2 = Complex.normSq (factor p q r) ^ 3 ∧
    (factor p q r ^ 3).im ^ 2 = 27 / 4 * hand p q r ^ 2 := by
  have h3 := sqrt_three_sq
  constructor
  · rw [← map_pow, Complex.normSq_apply]
    ring
  · rw [factor_cube]
    show (-(3 * √3 / 2 * hand p q r)) ^ 2 = _
    linear_combination (9 / 4 * hand p q r ^ 2) * h3

theorem hand_hole {p q r : ℝ} (hpq : q < p) (hqr : r < q) : (√(p - r) * √(p - q) * √(q - r)) ^ 4 = hand p q r ^ 2 := by
  have e1 : √(p - r) ^ 2 = p - r := Real.sq_sqrt (by linarith)
  have e2 : √(p - q) ^ 2 = p - q := Real.sq_sqrt (by linarith)
  have e3 : √(q - r) ^ 2 = q - r := Real.sq_sqrt (by linarith)
  have k : (√(p - r) * √(p - q) * √(q - r)) ^ 4 = (√(p - r) ^ 2 * √(p - q) ^ 2 * √(q - r) ^ 2) ^ 2 := by ring
  rw [k, e1, e2, e3]
  unfold hand
  ring

/-- **Every even self-dual lattice of dimension 24 weighs the handedness of a universe, and the weight is `7/12` and `1/1728` for each root.** -/
theorem lattice_sees_hand {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) {p q r y : ℝ} (hpq : q < p) (hqr : r < q)
    (ht : HasTime (√(p - r)) (√(p - q)) y) :
    mean (√(q - r)) (√(p - r)) ^ 12 * latHeat L y =
      (factor p q r ^ 3).re ^ 2 + (7 / 12 + (rR L 1 : ℝ) / 1728) * (factor p q r ^ 3).im ^ 2 := by
  obtain ⟨-, -, g3⟩ := universe_gap hpq hqr
  have h := lattice_hole hE hU ht
  have h1 := hole_is_four_crystals ht
  have h2 := universe_is_four_crystals hpq hqr ht
  obtain ⟨c1, c2⟩ := peak_cube p q r
  have e1 : √(p - r) ^ 2 = p - r := Real.sq_sqrt (by linarith)
  have e2 : √(p - q) ^ 2 = p - q := Real.sq_sqrt (by linarith)
  have e3 : √(q - r) ^ 2 = q - r := Real.sq_sqrt (by linarith)
  have e : √(p - r) ^ 4 - (√(p - q) * √(q - r)) ^ 2 = Complex.normSq (factor p q r) := by
    have k : √(p - r) ^ 4 - (√(p - q) * √(q - r)) ^ 2 = (√(p - r) ^ 2) ^ 2 - √(p - q) ^ 2 * √(q - r) ^ 2 := by ring
    rw [k, e1, e2, e3, peak_eq]
    ring
  rw [g3, e, hand_hole hpq hqr] at h
  rw [h]
  linear_combination (-1) * c1 + (5 / 12 - (rR L 1 : ℝ) / 1728) * c2

/-- The Leech lattice has no root, and the least weight. -/
theorem leech_sees_hand {p q r y : ℝ} (hpq : q < p) (hqr : r < q) (ht : HasTime (√(p - r)) (√(p - q)) y) :
    mean (√(q - r)) (√(p - r)) ^ 12 * latHeat LeechLattice y = (factor p q r ^ 3).re ^ 2 + 7 / 12 * (factor p q r ^ 3).im ^ 2 := by
  rw [lattice_sees_hand leech_evenNormSq leech_unimodular hpq hqr ht, rR_leech_one]
  norm_num

end RH.ColourStack

#print axioms RH.ColourStack.latHeat_axis
#print axioms RH.ColourStack.lattice_hole
#print axioms RH.ColourStack.peak_cube
#print axioms RH.ColourStack.lattice_sees_hand
#print axioms RH.ColourStack.leech_sees_hand
