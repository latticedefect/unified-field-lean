import Vendor.Whole.Nov22.HeckeTouch.RungsTouch
import Vendor.Whole.Nov17.YmGapNewer.WickAngle
import Vendor.Whole.Dec26.DoublingJulia.DoublingJulia
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec25.WeakCoupling.OneStep
import Vendor.Whole.Dec24.PlaneJoins.CascadeSpins
import Vendor.Whole.Dec26.GrassmannCluster.Seam

/-!
# The defect of a small hole is the Wick angle it is off by, and gluing doubles the angle

Tom, 2026-12-27: "so what if we just keep going like the scritpt says 32 and cycle up where is the mass gap comming from", "with this gluing doubling and if we assume plank little blackhole",
"the defect grows", "and it will correspond to the wick rotation angle off", "and the base state of the grassmaninan, to e8 roots lissi".

**What the tree had**, used by name: the hole's horizons `rp`, `rm`; `ergo_touch` (`a cosh y = M` at `y = ½ log (r₊/r₋)`); `touch` on the rungs, 0 at the bottom (`touch_two`), and
`photon_touches_eq_gap`: light at rung `2m + 2` sits `m = r₊ − r₋` touches out; the Wick angle of a step (`WickAngle.wickAngle`); the energies of a turn and of its Wick rotation
(`LadderGap.rotEnergy`, `wickEnergy`); the doubling map and its bounded set (`RH.DoublingJulia`); the decay of matter against light (`long_range_decay`); one doubling of the glue field
(`OneStepAbove`, a hypothesis); the glued seed (`Seam`, `A38_E8`) and Lisi's triality on it (`lisi_tri_eq_rot2`).

**The defect is an angle.**
* `off M a`: `½ log (r₊/r₋)`. **`horizons_exp`**: the horizons are `a e^{±off}`. **`defect_eq`**: `r₊ − r₋ = 2a sinh off`; `mass_eq`: `M = a cosh off`. **`defect_zero_iff`**: no defect exactly at
  `a = M`, the extremal hole.
* **`wick_roots`**: for every complex angle `θ`, `r² − 2a cos θ · r + a²` has the roots `a e^{±iθ}`. For a real angle they turn on the circle `|r| = a` (`turning`), as matter does; at `θ = i · off` they
  are the horizons (`horizons_wick`). So the defect is the Wick angle that the hole is off by.
* **`defect_wickAngle`**: on the rung of a step `q` the defect is `2a tan (wickAngle q)`, and `a/M = cos (wickAngle q)`.
* **`gap_defect`**: matter's least energy less light's is `4 (M − a)`.

**The climb.**
* **`climb`**: one gluing doubles the angle: `2M/a ↦ (2M/a)² − 2`, `n` of them `2^n` times. **`defect_grows`**: the defect is at least doubled each time. **`stays_iff`**: the orbit stays bounded exactly at
  `a = M`: an extremal hole stays as it is for ever, any other leaves every bound (`climb_escapes`). `climb_count`: the angle passes 1 after `log₂ (1/off)` gluings.
* **`matter_block`**: over a block of `2^n` gluings matter falls behind light by `e^{−2^n η}`, `η` the angle of one step: the block's mass is the angle after `n` doublings.
* **`glue_climb`**: the same for the glue field **if** `OneStepAbove` holds, a hypothesis of the tree that is not proved at weak coupling: the fine lattice keeps at least the share `κ` of the angle that
  the hole's climb has.

**The base state.**
* `base_rung`: the bottom rung has no defect and no angle. **`e8_three_out`**: rung 8 has the defect 3, and light on `E₈` sits three touches out at every prime. **`e8_holds_base`**: of the four planes of a step
  out of `E₈` one is the extremal hole itself, with no angle, and three move.
* **`seed_to_lisi`**: the glued seed `Gr(3, 8)` has `E₈` for its form, its two halves are the seeds of `Gr(3, 6)`, Lisi's triality is the shift by two of their columns, and the 240 roots are 48 and three times 64.

**What is not here.** What sets the first angle, `10⁻²⁰` if the climb is to end at a pion from the Planck length. That the glue field's steps do what the hole's do. A map from the hole's three moving planes to
Lisi's three classes: the two threes are only counted.

**Triviality check.** `horizons_exp` is the two roots of a quadratic with product `a²`; what is new is that the tree's touch, its Wick angle and its defect are one number. `climb` is `cosh 2x = 2 cosh² x − 1`.
`glue_climb` is `blockRateAbove_of_oneStep` read in the angle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open RH.KerrComplexTime RH.BoostRotation RH.DoublingJulia
open Real

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### The angle -/

/-- **The angle a hole is off by**: `½ log (r₊/r₋)`. -/
def off (M a : ℝ) : ℝ := Real.log (rp M a / rm M a) / 2

/-- **The defect**: how far apart the horizons are. -/
def defect (M a : ℝ) : ℝ := rp M a - rm M a

section Hole

variable {M a : ℝ}

theorem rm_pos' (h : a ≤ M) (ha : 0 < a) : 0 < rm M a := by
  have hp : 0 < rp M a := by unfold rp D; have := Real.sqrt_nonneg (M ^ 2 - a ^ 2); linarith
  have := rp_mul_rm h ha.le
  by_contra hc
  nlinarith [not_lt.1 hc, sq_pos_of_pos ha]

theorem rm_le_rp : rm M a ≤ rp M a := by unfold rm rp D; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

/-- **The horizons are `a e^{±off}`.** -/
theorem horizons_exp (h : a ≤ M) (ha : 0 < a) : rp M a = a * exp (off M a) ∧ rm M a = a * exp (-off M a) := by
  have hm := rm_pos' h ha
  have hp : 0 < rp M a := hm.trans_le rm_le_rp
  have hprod := rp_mul_rm h ha.le
  have he : exp (off M a) ^ 2 = rp M a / rm M a := by
    rw [← exp_nat_mul, off]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, exp_log (div_pos hp hm)]
  have h1 : (a * exp (off M a)) ^ 2 = rp M a ^ 2 := by rw [mul_pow, he, ← hprod]; field_simp
  have h2 : a * exp (off M a) = rp M a := (pow_left_inj₀ (by positivity) hp.le two_ne_zero).1 h1
  refine ⟨h2.symm, ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  have : rm M a * (a * exp (off M a)) = a * a := by rw [h2]; linarith
  exact mul_left_cancel₀ ha.ne' (by linarith)

theorem off_nonneg (h : a ≤ M) (ha : 0 < a) : 0 ≤ off M a := by
  have hm := rm_pos' h ha
  exact div_nonneg (Real.log_nonneg ((one_le_div hm).2 rm_le_rp)) two_pos.le

/-- **The defect is the hyperbolic sine of the angle**, in units of `2a`. -/
theorem defect_eq (h : a ≤ M) (ha : 0 < a) : defect M a = 2 * a * sinh (off M a) := by
  obtain ⟨h1, h2⟩ := horizons_exp h ha
  rw [defect, h1, h2, sinh_eq]; ring

/-- The mass is the hyperbolic cosine. -/
theorem mass_eq (h : a ≤ M) (ha : 0 < a) : M = a * cosh (off M a) := by
  obtain ⟨h1, h2⟩ := horizons_exp h ha
  have := rp_add_rm (M := M) (a := a)
  rw [h1, h2] at this
  rw [cosh_eq]; linarith

/-- **No defect, no angle, and the hole is extremal**, are one thing. -/
theorem defect_zero_iff (h : a ≤ M) (ha : 0 < a) : (defect M a = 0 ↔ off M a = 0) ∧ (off M a = 0 ↔ a = M) := by
  refine ⟨?_, ?_⟩
  · rw [defect_eq h ha, mul_eq_zero, sinh_eq_zero]
    exact ⟨fun e => e.resolve_left (by positivity), Or.inr⟩
  · constructor
    · intro e; have := mass_eq h ha; rw [e, cosh_zero, mul_one] at this; exact this.symm
    · intro e; subst e
      have := mass_eq h ha
      have hc : cosh (off a a) = 1 := mul_left_cancel₀ ha.ne' (by linarith)
      by_contra hne
      exact absurd hc (one_lt_cosh.2 hne).ne'

end Hole

/-! ### The Wick rotation -/

/-- **One polynomial for every angle**: `r² − 2a cos θ · r + a²` has the roots `a e^{±iθ}`. -/
theorem wick_roots (a θ r : ℂ) : r ^ 2 - 2 * (a * Complex.cos θ) * r + a ^ 2 = (r - a * Complex.exp (θ * Complex.I)) * (r - a * Complex.exp (-θ * Complex.I)) := by
  have h : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
  rw [Complex.cos]; linear_combination (-a ^ 2) * h

/-- For a real angle the roots turn on the circle of radius `a`. -/
theorem turning {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) : ‖(a : ℂ) * Complex.exp (θ * Complex.I)‖ = a := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ha]

/-- **At the Wick rotated angle `i · off` the roots are the horizons**, and the polynomial is the hole's. -/
theorem horizons_wick {M a : ℝ} (h : a ≤ M) (ha : 0 < a) :
    (a : ℂ) * Complex.cos (Complex.I * off M a) = M ∧ (a : ℂ) * Complex.exp (-(Complex.I * off M a) * Complex.I) = rp M a ∧
      (a : ℂ) * Complex.exp (Complex.I * off M a * Complex.I) = rm M a := by
  obtain ⟨h1, h2⟩ := horizons_exp h ha
  have e : Complex.I * (off M a : ℂ) * Complex.I = -(off M a : ℂ) := by linear_combination (off M a : ℂ) * Complex.I_mul_I
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_mul, ← mass_eq h ha]
  · rw [neg_mul, e, neg_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← h1]
  · rw [e, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← h2]

/-! ### The rungs -/

/-- The hole of the step `q`: rung `q + 1`. -/
theorem rung_hole {q : ℝ} (hq : 1 < q) : √q / 2 < (q + 1) / 4 ∧ 0 < √q / 2 ∧ off ((q + 1) / 4) (√q / 2) = rapidity q ∧ defect ((q + 1) / 4) (√q / 2) = (q - 1) / 2 := by
  have h0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 h0
  have hss : √q ^ 2 = q := sq_sqrt h0.le
  have h1 : √q ≠ 1 := fun h => by rw [h] at hss; linarith
  have hsq : 0 < (√q - 1) ^ 2 := by have : √q - 1 ≠ 0 := sub_ne_zero.2 h1; positivity
  refine ⟨by nlinarith, by positivity, ?_, ?_⟩
  · have h := foldKerr_touch (D := q + 1) (by linarith)
    rw [show q + 1 - 1 = q by ring] at h
    exact h
  · have h := RH.RungsTouch.rung_horizon_gap (D := q + 1) (by linarith)
    rw [show q + 1 - 1 = q by ring] at h
    rw [defect, h]; ring

/-- **The defect is the Wick angle of the step**: `r₊ − r₋ = 2a tan (wickAngle q)`, and `a/M = cos (wickAngle q)`. -/
theorem defect_wickAngle {q : ℝ} (hq : 1 < q) :
    defect ((q + 1) / 4) (√q / 2) = 2 * (√q / 2) * tan (WickAngle.wickAngle q) ∧ √q / 2 / ((q + 1) / 4) = cos (WickAngle.wickAngle q) := by
  have h0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 h0
  have h1 : 0 < q + 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [(rung_hole hq).2.2.2, WickAngle.tan_wickAngle h0]; field_simp
  · rw [WickAngle.cos_wickAngle h0]; field_simp; ring

/-- **The gap is how far the hole is from extremal**: the least energy of a turn less the energy at the hole's own Wick angle is `4 (M − a)`, and `(√q − 1)²`. -/
theorem gap_defect {q : ℝ} (hq : 1 < q) :
    LadderGap.rotEnergy q 0 - LadderGap.wickEnergy q (off ((q + 1) / 4) (√q / 2)) = 4 * ((q + 1) / 4 - √q / 2) ∧ 4 * ((q + 1) / 4 - √q / 2) = (√q - 1) ^ 2 := by
  have h0 : 0 < q := by linarith
  have hss : √q ^ 2 = q := sq_sqrt h0.le
  have e : 4 * ((q + 1) / 4 - √q / 2) = (√q - 1) ^ 2 := by linear_combination -hss
  refine ⟨?_, e⟩
  rw [(rung_hole hq).2.2.1, rapidity, ← LadderGap.gap_eq_rot_sub_wick h0, e]

/-! ### The climb -/

/-- **One gluing doubles the angle.** `2M/a` goes to `(2M/a)² − 2`, and after `n` gluings it is `2 cosh (2^n · off)`. -/
theorem climb {M a : ℝ} (h : a ≤ M) (ha : 0 < a) (n : ℕ) : dbl^[n] ((2 * (M / a) : ℝ) : ℂ) = ((2 * cosh (2 ^ n * off M a) : ℝ) : ℂ) := by
  have e : M / a = cosh (off M a) := by rw [div_eq_iff ha.ne', mul_comm]; exact mass_eq h ha
  rw [e, dbl_iterate_cosh]

theorem two_pow_sinh {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 2 ^ n * sinh x ≤ sinh (2 ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 ≤ sinh (2 ^ n * x) := sinh_nonneg_iff.2 (by positivity)
    rw [pow_succ, show (2 : ℝ) ^ n * 2 * x = 2 * (2 ^ n * x) by ring, sinh_two_mul]
    nlinarith [one_le_cosh (2 ^ n * x)]

/-- **The defect grows**: with the spin kept, `n` gluings make it at least `2^n` times as large. -/
theorem defect_grows {M a : ℝ} (h : a ≤ M) (ha : 0 < a) (n : ℕ) : 2 ^ n * defect M a ≤ 2 * a * sinh (2 ^ n * off M a) := by
  rw [defect_eq h ha]
  have := mul_le_mul_of_nonneg_left (two_pow_sinh (off_nonneg h ha) n) (by positivity : (0 : ℝ) ≤ 2 * a)
  linarith

/-- **An extremal hole stays, and no other does.** -/
theorem stays_iff {M a : ℝ} (h : a ≤ M) (ha : 0 < a) : BoundedOrbit ((2 * (M / a) : ℝ) : ℂ) ↔ a = M := by
  have h1 : 1 ≤ M / a := (one_le_div ha).2 h
  rw [boundedOrbit_iff, Complex.ofReal_im, Complex.ofReal_re, abs_of_nonneg (by linarith)]
  constructor
  · rintro ⟨-, h2⟩
    have : M / a ≤ 1 := by linarith
    exact le_antisymm h ((div_le_one ha).1 this)
  · rintro rfl; refine ⟨rfl, ?_⟩; rw [div_self ha.ne']; norm_num

/-- Any defect at all passes every size. -/
theorem climb_escapes {M a : ℝ} (h : a < M) (ha : 0 < a) (T : ℝ) : ∃ n : ℕ, T ≤ 2 * a * sinh (2 ^ n * off M a) := by
  have hd : 0 < defect M a := by unfold defect; linarith [rp_gt_rm h ha]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / defect M a) (one_lt_two (α := ℝ))
  exact ⟨n, ((div_lt_iff₀ hd).1 hn).le.trans (defect_grows h.le ha n)⟩

/-- **How many gluings**: the angle passes 1 once `n` is at least `log₂ (1/off)`. -/
theorem climb_count {x : ℝ} (hx : 0 < x) (n : ℕ) : 1 ≤ 2 ^ n * x ↔ Real.logb 2 x⁻¹ ≤ n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (inv_pos.2 hx), Real.rpow_natCast, inv_le_iff_one_le_mul₀ hx]

/-- **The mass of a block is the angle after the climb**: over `2^n` gluings matter falls behind light by `e^{−2^n η}`. -/
theorem matter_block {q lam : ℝ} (hq : 1 < q) (hR : |lam| ≤ 2 * √q) (n : ℕ) :
    |heckePow q lam (2 ^ n)| / heckePow q (q + 1) (2 ^ n) ≤ (2 ^ n + 1) * exp (-(2 ^ n * off ((q + 1) / 4) (√q / 2))) := by
  have h := long_range_decay (by linarith : 0 < q) hR (2 ^ n)
  rw [(rung_hole hq).2.2.1]
  push_cast at h; exact h

open RH.WeakCoupling RH.TransferOperator RH.HurwitzGauge in
/-- **The glue field climbs as the hole does, if its one step holds.** `OneStepAbove` is a hypothesis of the tree, not proved at weak coupling. From it: when the blocked lattice, `blockSteps` doublings up, has the
angle `2^K x`, the fine one has at least `κ x`. -/
theorem glue_climb {β₀ : ℝ} (h : OneStepAbove β₀) : ∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∃ L₁ : ℕ,
    ∀ (L : ℕ) [NeZero L] [NeZero (L / 2 ^ blockSteps hβ)], L₁ ≤ L → ∀ x : ℝ, 0 < x →
      HasRatio (transferW (blocked hβ) (L / 2 ^ blockSteps hβ)) (exp (-(2 ^ blockSteps hβ * x))) → HasRatio (transfer 2 L β) (exp (-(κ * x))) := by
  obtain ⟨κ, hκ, H⟩ := blockRateAbove_of_oneStep h
  refine ⟨κ, hκ, fun β hβ hb => ?_⟩
  obtain ⟨L₁, h1⟩ := H β hβ hb
  refine ⟨L₁, fun L _ _ hL x hx hr => ?_⟩
  have h2 := h1 L hL (2 ^ blockSteps hβ * x) (by positivity) hr
  have e : κ * (2 ^ blockSteps hβ * x) / 2 ^ blockSteps hβ = κ * x := by field_simp
  rwa [e] at h2

/-! ### The base state, `E₈` and Lisi's triality -/

/-- **The bottom rung**: no defect and no touch. -/
theorem base_rung : defect (2 / 4) (√(2 - 1) / 2) = 0 ∧ RH.TouchStep.touch 2 = 0 := by
  obtain ⟨h1, h2⟩ := RH.RungsTouch.horizons_meet_two
  exact ⟨by rw [defect, h1, h2, sub_self], RH.RungsTouch.touch_two⟩

/-- **`E₈` is three defects above it**: at rung 8 the horizons are 3 apart, and light at weight 4 sits 3 touches out at every prime. -/
theorem e8_three_out : defect ((7 + 1) / 4) (√7 / 2) = 3 ∧ ∀ {p : ℕ}, p.Prime →
    ((ArithmeticFunction.sigma 3 p : ℕ) : ℝ) = 2 * √((p ^ 3 : ℕ) : ℝ) * cosh (3 * RH.TouchStep.touch ((p : ℝ) + 1)) :=
  ⟨by rw [(rung_hole (by norm_num : (1 : ℝ) < 7)).2.2.2]; norm_num, fun hp => RH.RungsTouch.rung_photon_8 hp⟩

open RH.PlaneJoins in
/-- **The base state is inside `E₈`**: of the four planes of a step out of `E₈` three move, and the fourth is the extremal hole with both horizons at `½`. -/
theorem e8_holds_base {p : ℕ} (hp : 1 < p) :
    {j | j < 3 + 1 ∧ 4 < (boostMat ((p : ℝ) ^ j)).trace ^ 2}.ncard = 3 ∧
      ∀ r : ℝ, RH.HeckeHoles.kerrDelta ((boostMat ((p : ℝ) ^ 0)).trace / 4) (√1 / 2) r = (r - 1 / 2) ^ 2 :=
  ⟨(RH.PlaneJoins.boosts_that_move 3 hp).2.1, (RH.PlaneJoins.boosts_that_move 3 hp).2.2.1⟩

open RH.GrassmannCluster RH.LisiTriality in
open scoped Matrix in
/-- **From the glued Grassmannians to Lisi's triality.** The `Gr(3, 8)` seed is two `Gr(3, 6)` seeds; its form is `E₈`; Lisi's triality turns the star of each half as the shift by two of the columns does; and the
240 roots are 48 in the two halves and 64 in each of the three classes that triality turns. -/
theorem seed_to_lisi :
    ((grid 2 4).submatrix leftV leftV = grid 2 2 ∧ (grid 2 4).submatrix rightV rightV = grid 2 2) ∧ (P38ᵀ * CartanMatrix.E₈ * P38 = A38 ∧ P38 * Q38 = 1) ∧
      ((∀ M : Matrix (Fin 3) (Fin 6) ℤ, ∀ i, starVar (rot2 M) i = starVar M (ρ4 i)) ∧ ∀ i, tri (bas1 i) = bas1 (ρ4 i) ∧ tri (bas2 i) = bas2 (ρ4 i)) ∧
      ((rootsDbl.filter fun y => decide (glueClass y = (0, 0))).length = 48 ∧ (rootsDbl.filter fun y => decide (glueClass y = (0, 1))).length = 64 ∧
        (rootsDbl.filter fun y => decide (glueClass y = (1, 0))).length = 64 ∧ (rootsDbl.filter fun y => decide (glueClass y = (1, 1))).length = 64) :=
  ⟨⟨left_half, right_half⟩, A38_E8, ⟨fun M i => (lisi_tri_eq_rot2.2.1 M).1 i, lisi_tri_eq_rot2.2.2.1⟩, glue_root_counts⟩

end RH.DefectClimb

end
