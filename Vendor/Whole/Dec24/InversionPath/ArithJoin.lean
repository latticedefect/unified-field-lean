import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.Whole.Dec14.AbcRow.AbcHeight
import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec23.QueensKerr.HoleTriple
import Vendor.Whole.Dec13.PhaseIndependence.AngleValuation
import Vendor.Whole.Dec13.PhaseIndependence.PhaseJoins
import Vendor.Whole.Dec18.TurokCmHartnollMp.SupersingularJ

/-!
# The inversion on the arithmetic: Frey curves, abc, Beal and the phases

The sheet-swap quotient of Turok's time torus with modulus `m` is Legendre's curve at `m`, and Legendre's curve at `−B/A`
is the Frey curve `y² = x(x − A)(x + B)` of `A + B = C`. So:

* **The Frey curve is the sheet quotient** (`frey_j`, `frey_is_sheet_quotient`, `frey_time_torus`): its `j`-invariant is
  Legendre's at `m = −B/A`, it satisfies the level-2 modular equation with the time torus of that modulus, and the swap
  `m ↦ 1/m` is the exchange of `A` and `B`, which fixes `Δ` and `c₄` (`frey_swap`).
* **At 167** (`abc_triple_step_167`): for `5 + 27 = 32` the time torus is the cell `j = 1728`, the Frey curve is cell 1,
  and `brandt167 0 1 = 2`.
* **The Frey curve's hole** (`matter_inversion`, `matter_conj`, `frey_hole_inversion`): for a Hecke value `a` at `q` with
  `a² ≤ 4q` the hole of mass `a/4` and spin `√q/2` has the complex horizons `(√q/2) e^{±iθ}`, exchanged by `r ↦ (√q/2)²/r`
  and by complex conjugation; at a prime of good reduction the Frey curve is such a hole, with `a_p² < 4p`.
* **abc does not see the swap** (`abc_height_inv`): Alpöge's height and logarithmic radical of a rational `x ≠ 0, 1` are
  those of `1/x`.
* **The cold hole** (`cold_kerr_fixed_point`): the Kerr surface gravity is `(R − a²/R)/(2(R² + a²))`, zero exactly when the
  inversion fixes the horizon.
* **The phases** (`touch_inversion`, `prime_touch_inversion`, `golden_inversion`): the inversion negates the touch, which
  at the rung of a prime `p` is `½ log p`; the golden ratio is moved by exactly `1`.
* **The Frey angles** (`frey_angles_linearIndependent`, `frey_angles_of_logIndependence`): at distinct primes of good
  ordinary reduction the Frobenius angles of one Frey curve are linearly independent with `π` over `ℚ`, and algebraically
  independent under OpenAI's logarithm statement.

On the proof path: it puts the arithmetic of `a + b = c` on the modulus of the two-sheeted universe, so that Szpiro's
inequality, Beal's theorem and the transcendence statements are read on the hole the inversion acts on.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.FreyStitch RH.CMCorners RH.SheetSwap RH.SupersingularJ RH.PhaseIndependence RH.TouchStep
  RH.Connect.BrandtGolden Alpoge.AbcInequalityFields.AbcStatement
open Complex ComplexConjugate

/-! ## 1. The Frey curve is the sheet-swap quotient -/

/-- Exchanging `A` and `B` fixes the discriminant and `c₄` of the Frey curve. It is the swap `m ↦ 1/m` of the modulus
`m = −B/A` read on the triple. -/
theorem frey_swap {R : Type*} [CommRing R] (A B : R) :
    (freyAB B A).Δ = (freyAB A B).Δ ∧ (freyAB B A).c₄ = (freyAB A B).c₄ := by
  rw [freyAB_Δ, freyAB_Δ, freyAB_c₄, freyAB_c₄]
  constructor <;> ring

section Modulus

variable {K : Type*} [Field K]

/-- An elliptic Frey curve has `A`, `B`, `A + B` and `16` nonzero. -/
theorem frey_ne {A B : K} [(freyAB A B).IsElliptic] : A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 ∧ (16 : K) ≠ 0 := by
  have hΔ : (freyAB A B).Δ ≠ 0 := (WeierstrassCurve.isUnit_Δ (W := freyAB A B)).ne_zero
  rw [freyAB_Δ] at hΔ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp at hΔ
  · rintro rfl; simp at hΔ
  · intro h; rw [h] at hΔ; simp at hΔ
  · intro h; rw [h] at hΔ; simp at hΔ

/-- **The `j`-invariant of the Frey curve of `A + B = C` is Legendre's at the modulus `−B/A`.** It is the identity that
puts the triple on Turok's modulus. -/
theorem frey_j {A B : K} [(freyAB A B).IsElliptic] : (freyAB A B).j = jLegendre (-B / A) := by
  obtain ⟨hA, hB, hAB, h16⟩ := frey_ne (A := A) (B := B)
  have hBA : -B - A ≠ 0 := fun h => hAB (by linear_combination -h)
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', freyAB_Δ, freyAB_c₄]
  unfold jLegendre
  field_simp
  ring

/-- The modulus `−B/A` of an elliptic Frey curve is neither `0` nor `1`. -/
theorem frey_modulus_ne {A B : K} [(freyAB A B).IsElliptic] : -B / A ≠ 0 ∧ -B / A ≠ 1 := by
  obtain ⟨hA, hB, hAB, -⟩ := frey_ne (A := A) (B := B)
  refine ⟨div_ne_zero (neg_ne_zero.2 hB) hA, fun h => ?_⟩
  rw [div_eq_one_iff_eq hA] at h
  exact hAB (by rw [← h]; ring)

/-- **The Frey curve is the sheet-swap quotient of Turok's time torus.** With `x` Turok's `(1 + m)²/m` at the modulus
`m = −B/A`, the time torus's `j`-invariant `jSn x` and the Frey curve's satisfy the level-2 modular equation, and the swap
`m ↦ 1/m`, which is `−A/B`, has the same `x`. So the two orders of `A, B` are the two sheets. -/
theorem frey_is_sheet_quotient {A B : K} [(freyAB A B).IsElliptic] :
    phi2 (jSn (turokX (-B / A))) (freyAB A B).j = 0 ∧ turokX (-A / B) = turokX (-B / A) := by
  obtain ⟨hA, hB, -, -⟩ := frey_ne (A := A) (B := B)
  obtain ⟨hm0, hm1⟩ := frey_modulus_ne (A := A) (B := B)
  constructor
  · rw [frey_j, jLegendre_eq_jTurok hm0 hm1]
    apply sheet_quotient_isogenous
    intro h
    have h4 := turokX_sub_four hm0
    rw [h, sub_self] at h4
    have h5 : (-B / A - 1) ^ 2 = 0 := by
      have := h4.symm
      rw [div_eq_zero_iff] at this
      tauto
    exact hm1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
  · rw [show -A / B = 1 / (-B / A) by field_simp]
    exact turokX_inv hm0

/-- The same on the Weierstrass curves: the `j`-invariants of `sn`'s curve at the modulus `−B/A` and of the Frey curve
satisfy the level-2 modular equation. -/
theorem frey_time_torus {A B : K} [(freyAB A B).IsElliptic] [(snCurve (-B / A)).IsElliptic] :
    phi2 (snCurve (-B / A)).j (freyAB A B).j = 0 := by
  obtain ⟨hm0, hm1⟩ := frey_modulus_ne (A := A) (B := B)
  rw [snCurve_j, jSn_turokX hm0 hm1]
  exact frey_is_sheet_quotient.1

end Modulus

/-! ## 2. A triple on the Brandt graph at 167 -/

/-- The Frey curve of `5 + 27 = 32` is elliptic over `𝔽₁₆₇²`. -/
instance frey_5_27_elliptic : (freyAB (5 : F) 27).IsElliptic :=
  ⟨by rw [freyAB_Δ]; exact isUnit_iff_ne_zero.2 (by decide +kernel)⟩

/-- **The triple `5 + 27 = 32` at 167.** The time torus of the modulus `−27/5` is cell 0 (`j = 1728`), the Frey curve
of the triple is cell 1, and `brandt167 0 1 = 2`. So the sheet swap of this triple's universe is an edge of `T₂`. -/
theorem abc_triple_step_167 :
    jSn (turokX (-27 / 5 : F)) = jss 0 ∧ (freyAB (5 : F) 27).j = jss 1 ∧ brandt167 0 1 = 2 := by
  have h5 : (5 : F) ≠ 0 := by decide +kernel
  have hm : (-27 / 5 : F) = 28 := by
    rw [div_eq_iff h5]
    decide +kernel
  have h28 : (28 : F) ≠ 0 := by decide +kernel
  have hx : turokX (28 : F) = 36 := by
    unfold turokX
    rw [div_eq_iff h28]
    decide +kernel
  have hd1 : ((36 : F) - 4) ^ 2 ≠ 0 := by decide +kernel
  have hd2 : (28 : F) ^ 2 * (28 - 1) ^ 2 ≠ 0 := by decide +kernel
  refine ⟨?_, ?_, by decide +kernel⟩
  · rw [hm, hx]
    unfold jSn
    rw [div_eq_iff hd1]
    decide +kernel
  · rw [frey_j, hm]
    unfold jLegendre
    rw [div_eq_iff hd2]
    decide +kernel

/-! ## 3. The hole of a Hecke value in the matter regime -/

/-- The horizon `(√q/2) e^{iθ}` of the hole of a Hecke value `a` at `q`, with `θ` its Hecke angle. -/
noncomputable def matterRp (a : ℤ) (q : ℕ) : ℂ := (Real.sqrt q : ℂ) / 2 * Complex.exp ((heckeAngle a q : ℂ) * I)

/-- The horizon `(√q/2) e^{−iθ}` of the hole of a Hecke value `a` at `q`. -/
noncomputable def matterRm (a : ℤ) (q : ℕ) : ℂ := (Real.sqrt q : ℂ) / 2 * Complex.exp (-((heckeAngle a q : ℂ) * I))

/-- **The inversion on a hole with complex horizons.** For a Hecke value `a` at `q > 0` with `a² ≤ 4q`, the points
`(√q/2) e^{±iθ}` are the two zeros of the horizon function `r² − 2Mr + s²` of the hole of mass `M = a/4` and spin
`s = √q/2`, and `r ↦ s²/r` exchanges them. It is the inversion of the rung's hole continued past the cold point. -/
theorem matter_inversion {a : ℤ} {q : ℕ} (hq : 0 < q) (hram : (a : ℝ) ^ 2 ≤ 4 * q) :
    matterRp a q ^ 2 - 2 * ((a : ℂ) / 4) * matterRp a q + ((Real.sqrt q : ℂ) / 2) ^ 2 = 0 ∧
      matterRm a q ^ 2 - 2 * ((a : ℂ) / 4) * matterRm a q + ((Real.sqrt q : ℂ) / 2) ^ 2 = 0 ∧
      ((Real.sqrt q : ℂ) / 2) ^ 2 / matterRp a q = matterRm a q ∧
      ((Real.sqrt q : ℂ) / 2) ^ 2 / matterRm a q = matterRp a q := by
  have hs := satake_add hq hram
  have hEE : Complex.exp ((heckeAngle a q : ℂ) * I) * Complex.exp (-((heckeAngle a q : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hq0 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast hq)
    exact_mod_cast h.ne'
  have hp0 : matterRp a q ≠ 0 := mul_ne_zero (div_ne_zero hq0 two_ne_zero) (Complex.exp_ne_zero _)
  have hm0 : matterRm a q ≠ 0 := mul_ne_zero (div_ne_zero hq0 two_ne_zero) (Complex.exp_ne_zero _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold matterRp
    linear_combination ((Real.sqrt q : ℂ) * Complex.exp ((heckeAngle a q : ℂ) * I) / 4) * hs -
      ((Real.sqrt q : ℂ) ^ 2 / 4) * hEE
  · unfold matterRm
    linear_combination ((Real.sqrt q : ℂ) * Complex.exp (-((heckeAngle a q : ℂ) * I)) / 4) * hs -
      ((Real.sqrt q : ℂ) ^ 2 / 4) * hEE
  · rw [div_eq_iff hp0]
    unfold matterRp matterRm
    linear_combination (-((Real.sqrt q : ℂ) ^ 2 / 4)) * hEE
  · rw [div_eq_iff hm0]
    unfold matterRp matterRm
    linear_combination (-((Real.sqrt q : ℂ) ^ 2 / 4)) * hEE

/-- The two complex horizons are complex conjugates: on them the inversion is complex conjugation. -/
theorem matter_conj (a : ℤ) (q : ℕ) : conj (matterRp a q) = matterRm a q := by
  have h2 : conj (2 : ℂ) = 2 := Complex.conj_eq_iff_real.2 ⟨2, by simp⟩
  simp [matterRp, matterRm, ← Complex.exp_conj, h2]

/-- **The Frey curve at a prime of good reduction is a hole with complex horizons.** For the Frey curve of `A`, `B`
modulo a prime `p` where it is elliptic, with `a_p` its trace of Frobenius: `a_p² < 4p`; the inversion
`r ↦ (√p/2)²/r` exchanges the two horizons; and they add to `a_p/2`, twice the mass. It is where the triple's curve
meets the hole the inversion acts on. -/
theorem frey_hole_inversion {p : ℕ} [Fact p.Prime] (A B : ℤ) [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic] :
    (freyAB A B).apOfModel p ^ 2 < 4 * (p : ℤ) ∧
      ((Real.sqrt p : ℂ) / 2) ^ 2 / matterRp ((freyAB A B).apOfModel p) p = matterRm ((freyAB A B).apOfModel p) p ∧
      ((Real.sqrt p : ℂ) / 2) ^ 2 / matterRm ((freyAB A B).apOfModel p) p = matterRp ((freyAB A B).apOfModel p) p ∧
      matterRp ((freyAB A B).apOfModel p) p + matterRm ((freyAB A B).apOfModel p) p =
        ((freyAB A B).apOfModel p : ℂ) / 2 := by
  have h := (freyAB_matter (p := p) A B).1
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hram : (((freyAB A B).apOfModel p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
    have h' : (((freyAB A B).apOfModel p : ℤ) : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast h
    exact h'.le
  obtain ⟨-, -, h3, h4⟩ := matter_inversion hp hram
  refine ⟨h, h3, h4, ?_⟩
  have hs := satake_add hp hram
  unfold matterRp matterRm
  linear_combination (1 / 2 : ℂ) * hs

/-! ## 4. abc and the swap -/

/-- **abc's two functions are fixed by the inversion of the modulus.** For a rational `x ≠ 0, 1`, Alpöge's logarithmic
radical and absolute logarithmic height of `1/x` are those of `x`. So the inequality between them, which at `ℚ` is abc,
is a statement on the modulus up to the sheet swap. -/
theorem abc_height_inv {x : ℚ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    logarithmicRadical x⁻¹ = logarithmicRadical x ∧ absoluteLogHeight x⁻¹ = absoluteLogHeight x := by
  have hn : x.num ≠ 0 := Rat.num_ne_zero.mpr h0
  have hi0 : x⁻¹ ≠ 0 := inv_ne_zero h0
  have hi1 : x⁻¹ ≠ 1 := by rwa [Ne, inv_eq_one]
  have hden : x⁻¹.den = x.num.natAbs := by rw [Rat.den_inv, if_neg hn]
  have hnum : x⁻¹.num = x.num.sign * x.den := Rat.num_inv x
  have habs : x⁻¹.num.natAbs = x.den := by
    rw [hnum, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn, one_mul, Int.natAbs_natCast]
  have hsub : (x⁻¹.num - x⁻¹.den).natAbs = (x.num - x.den).natAbs := by
    rw [hnum, hden]
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg, Int.ofNat_natAbs_of_nonpos hneg.le]
      congr 1
      ring
    · rw [Int.sign_eq_one_of_pos hpos, Int.natAbs_of_nonneg hpos.le, one_mul, ← Int.natAbs_neg, neg_sub]
  constructor
  · rw [RH.AbcRow.logarithmicRadical_rat hi0 hi1, RH.AbcRow.logarithmicRadical_rat h0 h1, hsub, habs, hden,
      Nat.mul_comm x.den]
  · rw [RH.AbcRow.absoluteLogHeight_rat, RH.AbcRow.absoluteLogHeight_rat, habs, hden, max_comm]

/-! ## 5. The cold hole -/

/-- **The surface gravity measures how far the inversion moves the horizon.** The Kerr case `k = 0` of the Myers–Perry
surface gravity is `(R − a²/R)/(2(R² + a²))`, and it vanishes exactly when `a²/R = R`: the cold hole is the fixed point
of the inversion. In `2k + 4` dimensions `hole_triple` puts the cold point at `a²/R² = 2k + 1`. -/
theorem cold_kerr_fixed_point {R a : ℝ} (hR : 0 < R) :
    RH.QueensKerr.mpKappa 0 R a = (R - a ^ 2 / R) / (2 * (R ^ 2 + a ^ 2)) ∧
      (RH.QueensKerr.mpKappa 0 R a = 0 ↔ a ^ 2 / R = R) := by
  have hR0 : R ≠ 0 := hR.ne'
  have hpos : 2 * (R ^ 2 + a ^ 2) ≠ 0 := by positivity
  have h1 : RH.QueensKerr.mpKappa 0 R a = (R - a ^ 2 / R) / (2 * (R ^ 2 + a ^ 2)) := by
    unfold RH.QueensKerr.mpKappa
    have h2 : 2 * R * (R ^ 2 + a ^ 2) ≠ 0 := by positivity
    rw [div_eq_div_iff h2 hpos]
    push_cast
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1, div_eq_zero_iff, or_iff_left hpos, sub_eq_zero]
  exact eq_comm

/-! ## 6. The phases -/

/-- **The inversion negates the touch.** Half the logarithm of the ratio of the horizons of the rung `D`, taken in the
other order, is `−touch D`. -/
theorem touch_inversion (D : ℝ) :
    Real.log (RH.KerrComplexTime.rm (D / 4) (Real.sqrt (D - 1) / 2) /
      RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2)) / 2 = -touch D := by
  unfold touch
  rw [show RH.KerrComplexTime.rm (D / 4) (Real.sqrt (D - 1) / 2) / RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2) =
    (RH.KerrComplexTime.rp (D / 4) (Real.sqrt (D - 1) / 2) / RH.KerrComplexTime.rm (D / 4) (Real.sqrt (D - 1) / 2))⁻¹
    from (inv_div _ _).symm, Real.log_inv]
  ring

/-- **At the rung of a prime the two phases are `±½ log p`.** The touch of the rung `p + 1` is `½ log p`, and the
inversion sends it to `−½ log p`. These are the logarithms OpenAI's statement on `π` and the prime logarithms is about. -/
theorem prime_touch_inversion (p : Nat.Primes) :
    touch ((p.val : ℝ) + 1) = Real.log p.val / 2 ∧
      Real.log (RH.KerrComplexTime.rm (((p.val : ℝ) + 1) / 4) (Real.sqrt ((p.val : ℝ) + 1 - 1) / 2) /
        RH.KerrComplexTime.rp (((p.val : ℝ) + 1) / 4) (Real.sqrt ((p.val : ℝ) + 1 - 1) / 2)) / 2 =
          -(Real.log p.val / 2) := by
  refine ⟨touch_prime p, ?_⟩
  rw [touch_inversion, touch_prime]

/-- **The golden ratio is moved by exactly one**: `φ − φ⁻¹ = 1`. It is `sinh (log φ) = ½` of the golden hole's touch,
written on the inversion. -/
theorem golden_inversion : Real.goldenRatio - Real.goldenRatio⁻¹ = 1 := by
  rw [Real.inv_goldenRatio, sub_neg_eq_add, Real.goldenRatio_add_goldenConj]

/-! ## 7. The Frobenius angles of one Frey curve -/

/-- The hypotheses of the valuation lemma at the traces of one Frey curve at primes of good ordinary reduction. -/
theorem frey_angle_hyps {ι : Type*} (A B : ℤ) (p : ι → ℕ) (hp : ∀ j, (p j).Prime)
    (hE : ∀ j, (freyAB (A : ZMod (p j)) (B : ZMod (p j))).IsElliptic)
    (hord : ∀ j, ¬ ((p j : ℤ) ∣ (freyAB A B).apOfModel (p j))) :
    (∀ j, (((freyAB A B).apOfModel (p j) : ℤ) : ℝ) ^ 2 ≤ 4 * ((p j ^ 1 : ℕ) : ℝ)) ∧
      ∀ j, ¬ ((p j : ℤ) ^ 1 ∣ (freyAB A B).apOfModel (p j) ^ 2) := by
  constructor
  · intro j
    have : Fact (p j).Prime := ⟨hp j⟩
    have := hE j
    have h := (freyAB_matter (p := p j) A B).1
    have h' : (((freyAB A B).apOfModel (p j) : ℤ) : ℝ) ^ 2 < 4 * ((p j : ℕ) : ℝ) := by exact_mod_cast h
    rw [pow_one]
    exact h'.le
  · intro j h
    rw [pow_one] at h
    exact hord j ((Nat.prime_iff_prime_int.1 (hp j)).dvd_of_dvd_pow h)

/-- **The Frobenius angles of one Frey curve are linearly independent with `π`.** For distinct primes `pⱼ` at which the
Frey curve of `A`, `B` is elliptic and `pⱼ ∤ a_{pⱼ}`, the Hecke angles of the traces `a_{pⱼ}` at `pⱼ`, together with `π`,
are linearly independent over `ℚ`. So the phases of the complex horizons of one triple's curve satisfy no linear relation. -/
theorem frey_angles_linearIndependent {ι : Type*} [Fintype ι] (A B : ℤ) (p : ι → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) (hE : ∀ j, (freyAB (A : ZMod (p j)) (B : ZMod (p j))).IsElliptic)
    (hord : ∀ j, ¬ ((p j : ℤ) ∣ (freyAB A B).apOfModel (p j))) :
    LinearIndependent ℚ (fun o : Option ι =>
      Option.elim o Real.pi (fun j => heckeAngle ((freyAB A B).apOfModel (p j)) (p j))) := by
  obtain ⟨hram, hdiv⟩ := frey_angle_hyps A B p hp hE hord
  have h := heckeAngles_linearIndependent p hp hinj (fun _ => 1) (fun j => (freyAB A B).apOfModel (p j)) hram hdiv
  simpa only [pow_one] using h

/-- **The same angles, algebraically** (door from OpenAI's logarithm statement): under `OAILogIndependence` the angles
of `frey_angles_linearIndependent` and `π` are algebraically independent over `ℚ`. -/
theorem frey_angles_of_logIndependence (hL : OAILogIndependence.{0}) {ι : Type} [Fintype ι] (A B : ℤ) (p : ι → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (hE : ∀ j, (freyAB (A : ZMod (p j)) (B : ZMod (p j))).IsElliptic)
    (hord : ∀ j, ¬ ((p j : ℤ) ∣ (freyAB A B).apOfModel (p j))) :
    AlgebraicIndependent ℚ (fun o : Option ι =>
      Option.elim o Real.pi (fun j => heckeAngle ((freyAB A B).apOfModel (p j)) (p j))) := by
  obtain ⟨hram, hdiv⟩ := frey_angle_hyps A B p hp hE hord
  have h := holonomy_heckeAngles_of_logIndependence hL p hp hinj (fun _ => 1)
    (fun j => (freyAB A B).apOfModel (p j)) hram hdiv
  simpa only [pow_one] using h

end RH.InversionPath
