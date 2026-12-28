import Vendor.Whole.Dec25.PenroseSky.Sky
import Vendor.Whole.Dec25.AeonCurve.Crossover
import Vendor.Whole.Dec14.Jitterbug.Jitterbug
import Vendor.Whole.Dec13.PhaseIndependence.PrimeTouch
import Theorems.Thm_RH_DoorDeBruijn_Li_normSq_wOf
import Theorems.Thm_RH_GluedGenus_golden_swap
import Theorems.Thm_RH_riemann_hypothesis

/-!
# `a ↔ 1/a` is a half-turn of Penrose's sky

Tom, 2026-12-26: "what happens when we use the phi <>1/phi the involution on a mandlebrought set its like the penrose sky
inversion", "and penrose a 1/a its everwhere can you chase", "the jitterbug involuion something is here its the frobiuse frike
involution something is here".

The tree swaps a number with its reciprocal in many places: Penrose's crossover between aeons `a ↦ −1/a`
(`RH.AeonCurve.epochPoint_crossover`), the exchange of Boyle and Turok's two sheets `a ↦ −a` (`epochPoint_sheet`), their duality `m ↦ 1/m`
(`RH.SheetSwap.turokX_inv`), the two horizons of a hole `r ↦ a²/r` (`RH.InversionPath.kerr_inversion`), Frobenius `α ↦ q/α`
(`RH.InversionPath.matter_inversion`), Fricke `τ ↦ −1/(Nτ)`, the functional equation `s ↦ 1 − s`, the jitterbug's mirror
`t ↦ 1/t` (`RH.Jitterbug`), and the Galois swap of `φ` and `ψ = −1/φ` (`RH.GluedGenus.golden_swap`). This file shows that each of
them is one of **three half-turns of the sky** of `RH.PenroseSky`, seen at most through a boost along the axis.

* **The three half-turns** (§1). `crossM = (0 −1; 1 0)` (the element `S` of the modular group), `sheetM = diag(i, −i)` and
  `dualM = (0 i; i 0)` have determinant one and act on the sky by `w ↦ −1/w`, `−w`, `1/w` (`sky_crossM`, `sky_sheetM`,
  `sky_dualM`). On events they keep the time and turn space by `π` about three perpendicular axes, `y`, `z` and `x`
  (`move_crossM`, `move_sheetM`, `move_dualM`): they are rotations, and none is a boost. They square to `−1` and
  `crossM · sheetM = dualM = −sheetM · crossM` (`quaternion_relations`): they are the quaternion units. `sheetM` is the
  boost of complex rapidity `iπ` (`sheetM_eq_boost`): a spinning hole's sky after half of its complex period
  (`sheet_is_half_period`, with `RH.PenroseSky.hole_sky_returns`). On the scale factor `sheetM` is `a ↦ −a`, the exchange of Boyle and
  Turok's two sheets; on events it keeps the time (`move_sheetM`), so it is not their reflection through the bang, `η ↦ −η` with
  an antilinear exchange of left and right (read 2026-12-28, `literature/papers/boyle2022mirrorstrongcp.md`).
* **The same three on the universe's curve** (§2). `Crossover.lean` has the crossover as the translation by the big bang and the
  sheet swap as the translation by `scri`. Their sum is the third point of order two, `(−(2 + K), 0)` (`bang_add_scri`), and the
  translation by it is the duality `(a, a') ↦ (1/a, −a'/a²)` (**`epochPoint_dual`**). So the swaps of the universe are the four
  points of order two of its curve, a Klein four-group, and on the scale factor they are the sky's three half-turns
  (`aeon_swaps_are_half_turns`).
* **Fricke and Frobenius** (§3). Fricke at level `N`, `w ↦ −1/(Nw)`, is the crossover seen from the frame boosted along the
  axis by the rapidity `½ log N` (**`fricke_is_boosted_crossover`**), and its matrix squares to `−N` (`frickeM_sq`), as the
  uniformiser `π` with `π · π = p · u` that `RH.OggShtuka.classSetShift_classSetShift` uses. At a prime that rapidity is the
  prime's touch `½ log p` (`fricke_prime_touch`, from `RH.PhaseIndependence.touch_prime`). Frobenius `α ↦ q/α` is the duality
  boosted by `½ log q` (**`frob_is_boosted_dual`**). Normalised by `√q`, the duality is complex conjugation exactly on the
  circle `|λ| = 1` (`dual_eq_conj_iff`), which is Ramanujan's bound (`RH.PenroseSky.ramanujan_iff_sky_turns`).
* **The functional equation and the Mandelbrot set** (§4). In the Li variable `λ = 1 − 1/s` (`RH.DoorDeBruijn.Li.wOf`) the
  functional equation `s ↦ 1 − s` is the duality `λ ↦ 1/λ` (**`wOf_one_sub`**). `λ` is the multiplier of the fixed point
  `λ/2` of `z ↦ z² + c` with `c = λ/2 − λ²/4 = (1 − s⁻²)/4` (`mandel_fixed`, `mandel_wOf`), so the line `Re s = ½` is the edge of
  the main cardioid. **`zeros_on_cardioid_edge`**: by `RH.riemann_hypothesis`, every nontrivial zero `ρ` of `ζ` has `|λ| = 1`,
  and `(1 − ρ⁻²)/4` lies on the edge of the cardioid.
* **The golden numbers** (§5). The crossover sends `φ` to its Galois conjugate `ψ = −1/φ` (`crossover_golden`), and it is the
  only one of the three that keeps `t² − t − 1` (`crossover_keeps_minpoly`, `sheet_dual_move_minpoly`). The orbit of `φ` under
  the four is the four roots of the jitterbug's seed `t⁴ − 3t² + 1` (**`golden_orbit`**, from `RH.Jitterbug.seed_factor`), whose
  three swaps keep it (`seed_swaps`).
* **The jitterbug** (§6). `t · P(1/t)` is `P(t)` turned by `π` about the axis `(0, 1, −1)` (**`jitterbug_half_turn`**, with
  `halfTurn_axis`, `halfTurn_perp`): the jitterbug's mirror is a rotation, because `P(t)` is antipodal. It carries the
  icosahedron at `φ⁻¹` onto the icosahedron at `φ`, both 5-designs (`golden_icosahedra_half_turn`).

So "`a ↔ 1/a` everywhere" is three statements: there are three such swaps, and they are the half-turns of the sky about three
perpendicular axes; they compose as the points of order two of the universe's curve; and the reciprocals with a level (Fricke at
`N`, Frobenius at `q`) are two of them seen from the frame boosted by `½ log N`, the touch.

**Triviality check.** §1 is matrix arithmetic; what it adds is which swap is which axis and that all three are rotations.
`epochPoint_dual` is the sum of the tree's two translations; what it adds is the duality, which `Crossover.lean` did not have as
a translation. The boosted conjugations of §3 are identities of Möbius maps; the content is that the rapidity is the touch.
`zeros_on_cardioid_edge` is RH written in another coordinate, and all its depth is `RH.riemann_hypothesis`. §5 is arithmetic in
`ℚ(√5)`. `jitterbug_half_turn` is a check of twelve cases.

The map from the FLT tree's uniformiser `π` to `frickeM` is in `Uniformiser.lean` beside this file
(`uniformiser_is_fricke_jB`, `uniformiser_is_fricke_jA`). That the half-turns lift to the quaternion group in `SU(2)` is written
as relations between matrices, not as a group isomorphism.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalfTurns

open Matrix RH.PenroseSky
open scoped ComplexConjugate Real

/-! ## 1. The three half-turns of the sky -/

/-- Penrose's crossover `a ↦ −1/a`: the element `S` of the modular group. -/
def crossM : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The half-turn `w ↦ −w` (`sky_sheetM`). On the scale factor it is `a ↦ −a`, the exchange of Boyle and Turok's two sheets; on
events it turns space by `π` and keeps the time (`move_sheetM`), so it is not their time reversal through the bang. -/
def sheetM : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- The duality `a ↦ 1/a`. -/
def dualM : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

theorem det_crossM : crossM.det = 1 := by
  rw [det2]; simp [crossM]

theorem det_sheetM : sheetM.det = 1 := by
  rw [det2]; simp [sheetM]

theorem det_dualM : dualM.det = 1 := by
  rw [det2]; simp [dualM]

/-- **The crossover on the sky is `w ↦ −1/w`.** -/
theorem sky_crossM (w : ℂ) : sky crossM w = -1 / w := by
  show (0 * w + -1) / (1 * w + 0) = -1 / w
  rw [zero_mul, zero_add, one_mul, add_zero]

/-- **`sheetM` on the sky is `w ↦ −w`.** -/
theorem sky_sheetM (w : ℂ) : sky sheetM w = -w := by
  show (Complex.I * w + 0) / (0 * w + -Complex.I) = -w
  rw [add_zero, zero_mul, zero_add, div_neg, mul_comm, mul_div_assoc, div_self Complex.I_ne_zero, mul_one]

/-- **The duality on the sky is `w ↦ 1/w`.** -/
theorem sky_dualM (w : ℂ) : sky dualM w = 1 / w := by
  show (0 * w + Complex.I) / (Complex.I * w + 0) = 1 / w
  rw [zero_mul, zero_add, add_zero, div_mul_eq_div_div, div_self Complex.I_ne_zero]

theorem move_mul (A B X : Matrix (Fin 2) (Fin 2) ℂ) : move (A * B) X = move A (move B X) := by
  simp only [move, conjTranspose_mul, Matrix.mul_assoc]

/-- **The crossover turns space by `π` about the `y` axis and keeps the time.** -/
theorem move_crossM (t x y z : ℝ) : move crossM (event t x y z) = event t (-x) y (-z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [move, event, crossM, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;> push_cast <;> ring

/-- **`sheetM` is the boost of complex rapidity `iπ`.** -/
theorem sheetM_eq_boost : sheetM = boost (Complex.I * π) := by
  have h1 : Complex.exp (Complex.I * π / 2) = Complex.I := by
    rw [show Complex.I * π / 2 = (π / 2 : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two, zero_add, one_mul]
  have h2 : Complex.exp (-(Complex.I * π / 2)) = -Complex.I := by
    rw [Complex.exp_neg, h1, Complex.inv_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sheetM, boost, h1, h2]

/-- **`sheetM` turns space by `π` about the `z` axis and keeps the time**: on events it is a rotation, not Boyle and Turok's time
reversal. -/
theorem move_sheetM (t x y z : ℝ) : move sheetM (event t x y z) = event t (-x) (-y) z := by
  have h := boost_event 0 π t x y z
  rw [Complex.ofReal_zero, zero_add, ← sheetM_eq_boost] at h
  rw [h]
  simp

/-- **`sheetM` is the sky of a spinning hole after half of its complex period.** -/
theorem sheet_is_half_period {k Ω : ℝ} (h : (k : ℂ) + Complex.I * Ω ≠ 0) (w : ℂ) :
    sky (boost ((k + Complex.I * Ω) * (π * Complex.I / (k + Complex.I * Ω)))) w = sky sheetM w := by
  rw [boost_sky, sky_sheetM, mul_div_cancel₀ _ h, Complex.exp_pi_mul_I, neg_one_mul]

theorem crossM_mul_sheetM : crossM * sheetM = dualM := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossM, sheetM, dualM, Matrix.mul_apply, Fin.sum_univ_two]

theorem sheetM_mul_crossM : sheetM * crossM = -dualM := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossM, sheetM, dualM, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The duality turns space by `π` about the `x` axis and keeps the time.** -/
theorem move_dualM (t x y z : ℝ) : move dualM (event t x y z) = event t x (-y) (-z) := by
  rw [← crossM_mul_sheetM, move_mul, move_sheetM, move_crossM, neg_neg]

/-- **The three half-turns are the quaternion units**: each squares to `−1`, and `crossM · sheetM = dualM = −sheetM · crossM`. -/
theorem quaternion_relations :
    crossM * crossM = -1 ∧ sheetM * sheetM = -1 ∧ dualM * dualM = -1 ∧ crossM * sheetM = dualM ∧
      sheetM * crossM = -dualM := by
  refine ⟨?_, ?_, ?_, crossM_mul_sheetM, sheetM_mul_crossM⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [crossM, sheetM, dualM, Matrix.mul_apply, Fin.sum_univ_two]

/-- The three half-turns, with their fixed points on the sky off `0`: the crossover fixes `±i`, the duality `±1`, and the sheet
swap only `0` and `∞`. -/
theorem fixed_points {w : ℂ} (hw : w ≠ 0) :
    (sky crossM w = w ↔ w ^ 2 = -1) ∧ (sky dualM w = w ↔ w ^ 2 = 1) ∧ sky sheetM w ≠ w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sky_crossM, div_eq_iff hw]
    constructor <;> intro h <;> linear_combination -h
  · rw [sky_dualM, div_eq_iff hw]
    constructor <;> intro h <;> linear_combination -h
  · rw [sky_sheetM]
    intro h
    exact hw (by linear_combination -h / 2)

/-! ## 2. The same three on the universe's curve -/

section Aeon

open RH.AeonCurve WeierstrassCurve WeierstrassCurve.Affine RH.FreyStitch

variable {F : Type*} [Field F] {K x y : F}

/-- The duality `a ↦ 1/a` of an epoch, so `a' ↦ −a'/a²`. -/
theorem epoch_dual (h : Epoch K x y) (hx : x ≠ 0) : Epoch K (1 / x) (-y / x ^ 2) := by
  unfold Epoch at *
  field_simp
  linear_combination h

theorem third_equation (K : F) : (aeonCurve K).toAffine.Equation (-(2 + K)) 0 := by
  rw [equation_iff]; simp only [aeonCurve, freyAB]; ring

variable [(aeonCurve K).IsElliptic]

/-- The third point of order two, `(−(2 + K), 0)`. -/
def third (K : F) [(aeonCurve K).IsElliptic] : (aeonCurve K).toAffine.Point := .mk (third_equation K)

theorem third_add_third : third K + third K = 0 :=
  Point.add_self_of_Y_eq (by simp [negY, aeonCurve, freyAB])

variable [DecidableEq F]

/-- **The big bang plus `scri` is the third point of order two.** -/
theorem bang_add_scri : bang K + scri K = third K := by
  obtain ⟨-, hm, -⟩ := ne_of_isElliptic (K := K)
  refine mk_add_mk hm (l := 0) ?_ ?_ ?_
  · ring
  · simp only [aeonCurve, freyAB]; ring
  · simp only [aeonCurve, freyAB]; ring

/-- **The duality is the translation by the third point of order two**: `(a, a') ↦ (1/a, −a'/a²)` is `P ↦ P + third`, the
crossover followed by the sheet swap. -/
theorem epochPoint_dual (h : Epoch K x y) (hx : x ≠ 0) :
    epochPoint h + third K = epochPoint (epoch_dual h hx) := by
  rw [← bang_add_scri, ← add_assoc, epochPoint_crossover h hx, epochPoint_sheet]
  exact mk_eq (by unfold epX; ring) (by unfold epX; ring)

end Aeon

/-- **The universe's three swaps are the sky's three half-turns.** On the curve of the universe of curvature `K` the crossover,
the sheet swap and the duality are the translations by the three points of order two, and the third is the sum of the other two;
on the scale factor they are `sky crossM`, `sky sheetM` and `sky dualM`, and `crossM · sheetM = dualM`. -/
theorem aeon_swaps_are_half_turns {K x y : ℂ} [(RH.AeonCurve.aeonCurve K).IsElliptic] [DecidableEq ℂ]
    (h : RH.AeonCurve.Epoch K x y) (hx : x ≠ 0) :
    RH.AeonCurve.epochPoint h + RH.AeonCurve.bang K = RH.AeonCurve.epochPoint (h.crossover hx) ∧
      RH.AeonCurve.epochPoint h + RH.AeonCurve.scri K = RH.AeonCurve.epochPoint h.sheet ∧
      RH.AeonCurve.epochPoint h + third K = RH.AeonCurve.epochPoint (epoch_dual h hx) ∧
      RH.AeonCurve.bang K + RH.AeonCurve.scri K = third K ∧
      -1 / x = sky crossM x ∧ -x = sky sheetM x ∧ 1 / x = sky dualM x ∧ crossM * sheetM = dualM :=
  ⟨RH.AeonCurve.epochPoint_crossover h hx, RH.AeonCurve.epochPoint_sheet h, epochPoint_dual h hx, bang_add_scri,
    (sky_crossM x).symm, (sky_sheetM x).symm, (sky_dualM x).symm, crossM_mul_sheetM⟩

/-! ## 3. Fricke and Frobenius are two of them, boosted -/

/-- Fricke's involution at level `N`, `τ ↦ −1/(Nτ)`. -/
def frickeM (N : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; N, 0]

/-- Frobenius on the pair `α, q/α`. -/
def frobM (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, q; 1, 0]

theorem sky_frickeM (N w : ℂ) : sky (frickeM N) w = -1 / (N * w) := by
  show (0 * w + -1) / (N * w + 0) = -1 / (N * w)
  rw [zero_mul, zero_add, add_zero]

theorem sky_frobM (q w : ℂ) : sky (frobM q) w = q / w := by
  show (0 * w + q) / (1 * w + 0) = q / w
  rw [zero_mul, zero_add, one_mul, add_zero]

/-- Fricke's matrix squares to `−N`, as the crossover's squares to `−1`. -/
theorem frickeM_sq (N : ℂ) : frickeM N * frickeM N = -(N • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frickeM, Matrix.mul_apply, Fin.sum_univ_two]

theorem exp_half_log_sq {N : ℝ} (hN : 0 < N) :
    Complex.exp ((Real.log N / 2 : ℝ) : ℂ) * Complex.exp ((Real.log N / 2 : ℝ) : ℂ) = N := by
  rw [← Complex.exp_add, ← Complex.ofReal_add, add_halves, ← Complex.ofReal_exp, Real.exp_log hN]

/-- **Fricke at level `N` is Penrose's crossover seen from the frame boosted by the rapidity `½ log N`.** -/
theorem fricke_is_boosted_crossover {N : ℝ} (hN : 0 < N) (w : ℂ) :
    sky (frickeM N) w = sky (boost ((-(Real.log N / 2) : ℝ) : ℂ)) (sky crossM (sky (boost ((Real.log N / 2 : ℝ) : ℂ)) w)) := by
  rw [boost_sky, boost_sky, sky_crossM, sky_frickeM, ← exp_half_log_sq hN, Complex.ofReal_neg, Complex.exp_neg]
  have ha : Complex.exp ((Real.log N / 2 : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · field_simp

/-- **At a prime the rapidity is the prime's touch**: Fricke at `p` is the crossover boosted by `touch (p + 1) = ½ log p`. -/
theorem fricke_prime_touch (p : Nat.Primes) (w : ℂ) :
    sky (frickeM (p.val : ℝ)) w = sky (boost ((-RH.TouchStep.touch ((p.val : ℝ) + 1) : ℝ) : ℂ))
      (sky crossM (sky (boost ((RH.TouchStep.touch ((p.val : ℝ) + 1) : ℝ) : ℂ)) w)) := by
  rw [RH.PhaseIndependence.touch_prime p]
  exact fricke_is_boosted_crossover (by exact_mod_cast p.2.pos) w

/-- **Frobenius at `q` is the duality boosted by `½ log q`.** -/
theorem frob_is_boosted_dual {q : ℝ} (hq : 0 < q) (w : ℂ) :
    sky (frobM q) w = sky (boost ((Real.log q / 2 : ℝ) : ℂ)) (sky dualM (sky (boost ((-(Real.log q / 2) : ℝ) : ℂ)) w)) := by
  rw [boost_sky, boost_sky, sky_dualM, sky_frobM, ← exp_half_log_sq hq, Complex.ofReal_neg, Complex.exp_neg]
  have ha : Complex.exp ((Real.log q / 2 : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · field_simp

/-- **On the circle the duality is complex conjugation**: `1/λ = λ̄` exactly when `|λ| = 1`. -/
theorem dual_eq_conj_iff {l : ℂ} (hl : l ≠ 0) : sky dualM l = conj l ↔ ‖l‖ = 1 := by
  rw [sky_dualM, div_eq_iff hl, eq_comm, mul_comm, Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj,
    Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    have h0 := norm_nonneg l
    nlinarith
  · intro h
    rw [h]; norm_num

/-! ## 4. The functional equation and the Mandelbrot set -/

section Li

open RH.DoorDeBruijn.Li

/-- **In the Li variable the functional equation is the duality**: `wOf (1 − s) = 1 / wOf s`. -/
theorem wOf_one_sub {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : wOf (1 - s) = sky dualM (wOf s) := by
  rw [sky_dualM]
  unfold wOf
  have h2 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h3 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  field_simp
  ring

/-- A zero and its partner under the functional equation have Li variables of reciprocal size. -/
theorem norm_wOf_one_sub {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : ‖wOf (1 - s)‖ = ‖wOf s‖⁻¹ := by
  rw [wOf_one_sub h0 h1, sky_dualM, norm_div, norm_one, one_div]

/-- The parameter `c` of `z ↦ z² + c` that has a fixed point of multiplier `λ`. -/
def mandel (l : ℂ) : ℂ := l / 2 - l ^ 2 / 4

/-- `λ/2` is a fixed point of `z ↦ z² + mandel λ`, with multiplier `2 · (λ/2) = λ`. -/
theorem mandel_fixed (l : ℂ) : (l / 2) ^ 2 + mandel l = l / 2 ∧ 2 * (l / 2) = l := by
  unfold mandel
  constructor <;> ring

/-- **The Mandelbrot parameter of the Li variable**: `c = (1 − s⁻²)/4`. -/
theorem mandel_wOf {s : ℂ} (hs : s ≠ 0) : mandel (wOf s) = (1 - (s ^ 2)⁻¹) / 4 := by
  unfold mandel wOf
  field_simp
  ring

/-- **Every nontrivial zero of `ζ` sits on the edge of the main cardioid**: its Li variable has `|λ| = 1`, so `(1 − ρ⁻²)/4` is the
parameter of a map `z ↦ z² + c` with a fixed point of multiplier `e^{iθ}`. By `RH.riemann_hypothesis`. -/
theorem zeros_on_cardioid_edge {ρ : ℂ} (hz : riemannZeta ρ = 0) (ht : ¬∃ n : ℕ, ρ = -2 * (n + 1)) (h1 : ρ ≠ 1) :
    ‖wOf ρ‖ = 1 ∧ ∃ θ : ℝ, (1 - (ρ ^ 2)⁻¹) / 4 = mandel (Complex.exp (θ * Complex.I)) := by
  have hre : ρ.re = 1 / 2 := RH.riemann_hypothesis ρ hz ht h1
  have h0 : ρ ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hn : ‖wOf ρ‖ = 1 := by
    have h := normSq_wOf h0
    rw [hre] at h
    have h' : ‖wOf ρ‖ ^ 2 = 1 := by rw [h]; ring
    have hpos := norm_nonneg (wOf ρ)
    nlinarith
  refine ⟨hn, Complex.arg (wOf ρ), ?_⟩
  have he : Complex.exp (Complex.arg (wOf ρ) * Complex.I) = wOf ρ := by
    have := Complex.norm_mul_exp_arg_mul_I (wOf ρ)
    rwa [hn, Complex.ofReal_one, one_mul] at this
  rw [he, mandel_wOf h0]

end Li

/-! ## 5. The golden numbers -/

section Golden

open Real

/-- **The crossover is the Galois swap at `φ`**: `−1/φ = ψ` (`RH.GluedGenus.golden_swap`). -/
theorem crossover_golden : -1 / goldenRatio = goldenConj := by
  rw [RH.GluedGenus.golden_swap.2.2.1, neg_div, one_div]

/-- The crossover keeps the minimal polynomial `t² − t − 1` of `φ`. -/
theorem crossover_keeps_minpoly {t : ℝ} (ht : t ≠ 0) (h : t ^ 2 - t - 1 = 0) : (-1 / t) ^ 2 - (-1 / t) - 1 = 0 := by
  field_simp
  linear_combination -h

/-- The sheet swap and the duality move `φ` off the roots of `t² − t − 1`. -/
theorem sheet_dual_move_minpoly :
    (-goldenRatio) ^ 2 - (-goldenRatio) - 1 ≠ 0 ∧ (1 / goldenRatio) ^ 2 - 1 / goldenRatio - 1 ≠ 0 := by
  have hs := goldenRatio_sq
  have hp := goldenRatio_pos
  constructor
  · intro h
    nlinarith
  · have hi : 1 / goldenRatio = goldenRatio - 1 := by
      rw [one_div, inv_goldenRatio]
      linarith [goldenRatio_add_goldenConj]
    rw [hi]
    nlinarith [one_lt_goldenRatio]

/-- The three swaps keep the jitterbug's seed `t⁴ − 3t² + 1`. -/
theorem seed_swaps {t : ℝ} (ht : t ≠ 0) (h : t ^ 4 - 3 * t ^ 2 + 1 = 0) :
    (-t) ^ 4 - 3 * (-t) ^ 2 + 1 = 0 ∧ (1 / t) ^ 4 - 3 * (1 / t) ^ 2 + 1 = 0 ∧
      (-1 / t) ^ 4 - 3 * (-1 / t) ^ 2 + 1 = 0 := by
  refine ⟨by linear_combination h, ?_, ?_⟩
  · field_simp
    linear_combination h
  · field_simp
    linear_combination h

/-- **The orbit of `φ` under the three swaps is the four roots of the jitterbug's seed.** -/
theorem golden_orbit (t : ℝ) :
    t ^ 4 - 3 * t ^ 2 + 1 = 0 ↔
      t = goldenRatio ∨ t = -goldenRatio ∨ t = 1 / goldenRatio ∨ t = -1 / goldenRatio := by
  rw [RH.Jitterbug.seed_factor, ← crossover_golden, one_div]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

end Golden

/-! ## 6. The jitterbug's mirror is a half-turn -/

section Jitter

open RH.Jitterbug

/-- The half-turn of space about the axis `(0, 1, −1)`. -/
def halfTurn (v : V3) : V3 := ![-v 0, -v 2, -v 1]

theorem halfTurn_halfTurn (v : V3) : halfTurn (halfTurn v) = v := by
  ext i; fin_cases i <;> simp [halfTurn]

/-- It fixes the axis `(0, 1, −1)`. -/
theorem halfTurn_axis : halfTurn ![0, 1, -1] = ![0, 1, -1] := by
  ext i; fin_cases i <;> simp [halfTurn]

/-- It reverses the plane perpendicular to the axis. -/
theorem halfTurn_perp : halfTurn ![1, 0, 0] = -![1, 0, 0] ∧ halfTurn ![0, 1, 1] = -![0, 1, 1] := by
  constructor <;> (ext i; fin_cases i <;> simp [halfTurn])

theorem halfTurn_dot (v w : V3) : halfTurn v ⬝ᵥ halfTurn w = v ⬝ᵥ w := by
  simp [halfTurn, dot_eq]; ring

/-- **The jitterbug's mirror is a half-turn**: `t · P(1/t)` is `P(t)` turned by `π` about `(0, 1, −1)`. -/
theorem jitterbug_half_turn {t : ℝ} (ht : t ≠ 0) {v : V3} (hv : v ∈ P t⁻¹) : halfTurn (t • v) ∈ P t := by
  rw [mem_P] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mem_P, halfTurn, ht]

/-- And back: `t⁻¹ · P(t)` turned by `π` is `P(1/t)`. -/
theorem jitterbug_half_turn_inv {t : ℝ} (ht : t ≠ 0) {v : V3} (hv : v ∈ P t) : halfTurn (t⁻¹ • v) ∈ P t⁻¹ := by
  have h := jitterbug_half_turn (t := t⁻¹) (inv_ne_zero ht) (v := v) (by rwa [inv_inv])
  exact h

/-- **The half-turn carries the icosahedron at `φ⁻¹` onto the icosahedron at `φ`**, both spherical 5-designs. -/
theorem golden_icosahedra_half_turn :
    IsDesign 5 (P Real.goldenRatio) ∧ IsDesign 5 (P Real.goldenRatio⁻¹) ∧
      ∀ v ∈ P Real.goldenRatio⁻¹, halfTurn (Real.goldenRatio • v) ∈ P Real.goldenRatio := by
  have hφ := Real.goldenRatio_pos
  exact ⟨(isDesign_five_iff hφ.le).2 (Or.inr rfl), (isDesign_five_iff (inv_pos.2 hφ).le).2 (Or.inl rfl),
    fun v hv => jitterbug_half_turn hφ.ne' hv⟩

end Jitter

end RH.HalfTurns

#print axioms RH.HalfTurns.sky_crossM
#print axioms RH.HalfTurns.sky_sheetM
#print axioms RH.HalfTurns.sky_dualM
#print axioms RH.HalfTurns.move_crossM
#print axioms RH.HalfTurns.move_sheetM
#print axioms RH.HalfTurns.move_dualM
#print axioms RH.HalfTurns.sheet_is_half_period
#print axioms RH.HalfTurns.quaternion_relations
#print axioms RH.HalfTurns.fixed_points
#print axioms RH.HalfTurns.bang_add_scri
#print axioms RH.HalfTurns.epochPoint_dual
#print axioms RH.HalfTurns.aeon_swaps_are_half_turns
#print axioms RH.HalfTurns.frickeM_sq
#print axioms RH.HalfTurns.fricke_is_boosted_crossover
#print axioms RH.HalfTurns.fricke_prime_touch
#print axioms RH.HalfTurns.frob_is_boosted_dual
#print axioms RH.HalfTurns.dual_eq_conj_iff
#print axioms RH.HalfTurns.wOf_one_sub
#print axioms RH.HalfTurns.norm_wOf_one_sub
#print axioms RH.HalfTurns.mandel_wOf
#print axioms RH.HalfTurns.zeros_on_cardioid_edge
#print axioms RH.HalfTurns.crossover_golden
#print axioms RH.HalfTurns.crossover_keeps_minpoly
#print axioms RH.HalfTurns.sheet_dual_move_minpoly
#print axioms RH.HalfTurns.golden_orbit
#print axioms RH.HalfTurns.jitterbug_half_turn
#print axioms RH.HalfTurns.golden_icosahedra_half_turn
