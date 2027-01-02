import Vendor.Whole.Jan01.CrystalMorph.Hessian
import Vendor.Whole.Dec30.ThesisCh9.GapFloor
import Vendor.Whole.Jan01.PrimeSpeeds.Speeds

/-!
# The colour morph on the shtuka: the crystal's steps are the Ihara circles of `T₃` and `T₂`

Tom, 2027-01-01: "connect to the shutrka and the derivation of alpha".

The crystal's link of strength `s` (`0 < s < 4`) has step `f = stepOf s`, the root in `(0, 1)` of `f + 1/f = 8/s`
(`stepOf_add_inv`), and the Wick ladder puts it at the rung `q = rung s = (4 + s)/(4 − s)` (`sin_rung`). On the shtuka the
Frobenius at `ℓ` is the Brandt step `T_ℓ` of the supersingular network, of degree `ℓ + 1`; `RH.BoostRotation` reads it as a
boost of rapidity `η_ℓ = ½ log ℓ`, and its Ihara zeros lie on `|u| = 1/√ℓ` under Ramanujan.

**§1 The crystal's recursion is the Ihara circle.**
* `recursion_iff_velocity`: `f + 1/f = 8/s` is Einstein's addition `f ⊕ f = s/4`, and `s/4 = tanh η_q`
  (`strength_is_velocity`). So the step is `tanh(η_q/2)`, the half boost (`step_is_half_rapidity`), and two steps added
  relativistically make the Brandt step's boost (`step_doubles_to_boost`). In the speeds of join 960
  (`RH.PrimeSpeeds.spd n = (n − 1)/(n + 1)`): the strength is `4 · spd q` and the step is `spd √q`; the recursion is
  `spd_mul` at `√q · √q = q` (`step_is_speed`).
* `recursion_iff_circle`: through the Cayley map `c(x) = (1 − x)/(1 + x)` the same equation is `c(f)² = 1/q`, the Ihara
  circle of `T_q`; the step is `c(1/√q)` (`step_eq_cayley`), the image of the band-edge Ihara zero `u = 1/√q`.
* `step_floor`: `stepOf s · (q − 1) = (√q − 1)²`, the Ramanujan gap floor of `T_q`; normalised,
  `stepOf s · s/4 = 1 − sech η_q` (`step_window`), the tree's time-dilation floor `RH.GapSurvival.gap_floor_eq`.
  `RH.CrystalStep.slow_factor` (`2 − √3 = (√3 − 1)²/2`) and `RH.WalkAngle.gap_three` (`(√3 − 1)² = 2 tan(π/3 − π/4)`,
  read back on 2026-10-29 as "a q = 3 coincidence") are `step_floor` at `s = 2`: the factor `2` is `q − 1` at `q = 3`.
  `RH.WalkAngle.magic_angle` (`(√2 − 1)²`) is `step_floor` at `s = 4/3`, where `q − 1 = 1`.

**§2 The supersingular tower.** At every prime `ℓ` the greatest lower bound of the `ℓ`-gaps of the supersingular tower
(`RH.ThesisCh9.gap_floor_isGLB`, Serre's equidistribution) is `(ℓ − 1) · stepOf s_ℓ` with `s_ℓ = 4(ℓ − 1)/(ℓ + 1)`,
four times the speed of `ℓ` (`tower_floor_is_step`); the step there is `spd √ℓ`. The crystal's slow links (`s = 2`)
sit at `ℓ = 3`: twice their step is the `T₃` floor (`slow_links_are_T3_floor`). The SU(2) end of the colour morph
(`s = 4/3`) sits at `ℓ = 2`: its step is the `T₂` floor (`su2_end_is_T2_floor`). The fast links (`s = 1`) sit at
`q = 5/3`, which is no Hecke degree.

**§3 Level 167: the network α is read from.** `alpha_from_network` reads `α⁻¹` from `B₂(167)`
(`RH.GapSurvival.BR = B167.map Int.cast`). Every cusp eigenvalue of it has gap `3 − λ ≥ stepOf (4/3)`, and every zero
of its Ihara factor `2u² − λu + 1` (the factor of `RH.CuspDressing.ihara`, whose cusp part enters `δ`) has
`c(‖u‖) = stepOf (4/3)`, the SU(2) end's step (`alpha_network_crystal`). The same on the spectrum itself, `spec167`,
which the α map at 167 (`RH.GapSurvival.alpha167`) and light's walk in `RH.OneLagrangian.alpha_chain` (`goesOut`,
join 965) sum over (`alpha_spectrum_crystal`). On `B₃(167)` the same holds with `stepOf 2`, the SU(3) crystal's slow
step (`colour_network_crystal`, from the tree's kernel certificate `RH.GapSurvival.ramanujan_three_sq`). `ihara_norm`
is the Ihara circle at every `q`.

**Capstone.** `morph_ends_on_shtuka`: the colour morph runs from the SU(3) crystal's slow step, the Ihara circle of `T₃`,
to the SU(2) end's step, the Ihara circle of `T₂`, the Frobenius of the network α is read from.

**What does not join.** The identities of §1 are algebra in `q`: they say the crystal's step and the shtuka's floor are one
function of the rung, the Wick ladder being a translation and not a construction (`WickAngle`). They do not make the Wilson
step a Brandt step (`RH.FixedNetwork.no_fixed_network_su3`). The crystal does not reach α's value: that is read far from
the band edge, at `β ≈ 137` (the cusp band ends at `2√2`) and `z = 1/240` (the Ihara circle is `|z| = 1/√2`), from the
137 patterns, the resolvent trace and `δ`; the crystal meets the network only at the edge. Nothing here places the
Weinberg angle (`WickAngle.no_integer_rung`).

**Triviality check.** §1 is algebra. The content is at the ends: `gap_floor_isGLB` needs Serre's law for the actual
supersingular spectra, the level-167 statements need the kernel certificates for `B₂(167)` and `B₃(167)`, and
`stepOf (sS c)` is the crystal's step by the Gaussian chain (`RH.CrystalStep`, `rr_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CrystalMorph

open Real RH.BoostRotation RH.PastExtremal RH.PastExtremal.SupersingularSerre
open RH.Thesis.Framework.Brandt (B167 B3_167)

/-! ## 1. The crystal's recursion is the Ihara circle -/

/-- The Cayley map `x ↦ (1 − x)/(1 + x)`. -/
def cayley (x : ℝ) : ℝ := (1 - x) / (1 + x)

theorem one_lt_rung {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : 1 < rung s := by
  unfold rung; rw [one_lt_div (by linarith)]; linarith

theorem stepOf_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : 0 < stepOf s := by
  have h1 := one_lt_rung hs0 hs
  rw [stepOf_eq hs0 hs]
  have : 1 < √(rung s) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  exact div_pos (by linarith) (by linarith)

/-- `tanh(x/2) = sinh x/(cosh x + 1)`. -/
theorem tanh_half (x : ℝ) : tanh (x / 2) = sinh x / (cosh x + 1) := by
  have hx : x = 2 * (x / 2) := by ring
  have hc : 0 < cosh (x / 2) := cosh_pos _
  have h2 := cosh_sq (x / 2)
  conv_rhs => rw [hx]
  rw [sinh_two_mul, cosh_two_mul, tanh_eq_sinh_div_cosh,
    show cosh (x / 2) ^ 2 + sinh (x / 2) ^ 2 + 1 = 2 * cosh (x / 2) * cosh (x / 2) by linear_combination -h2]
  field_simp

/-- **The strength is a velocity**: `s/4 = tanh η_q` at the rung `q = rung s`. -/
theorem strength_is_velocity {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : tanh (rapidity (rung s)) = s / 4 := by
  rw [tanh_rapidity (rung_pos hs0 hs)]
  unfold rung
  have : (4 : ℝ) - s ≠ 0 := by linarith
  field_simp
  ring

/-- **The crystal's recursion is Einstein's addition**: `f + 1/f = 8/s` iff `f ⊕ f = (f + f)/(1 + f f) = s/4`. -/
theorem recursion_iff_velocity {s f : ℝ} (hs : s ≠ 0) (hf : f ≠ 0) :
    f + 1 / f = 8 / s ↔ (f + f) / (1 + f * f) = s / 4 := by
  have h1 : 1 + f * f ≠ 0 := (show (0 : ℝ) < 1 + f * f by linarith [mul_self_nonneg f]).ne'
  rw [show f + 1 / f = (f * f + 1) / f by field_simp, div_eq_div_iff hf hs, div_eq_div_iff h1 (by norm_num)]
  constructor <;> intro h <;> linarith

/-- **The step is the half boost**: `stepOf s = tanh(η_q/2)`. -/
theorem step_is_half_rapidity {s : ℝ} (hs0 : 0 < s) (hs : s < 4) :
    stepOf s = tanh (rapidity (rung s) / 2) := by
  have hq := rung_pos hs0 hs
  rw [tanh_half, sinh_rapidity hq, cosh_rapidity hq, stepOf_eq hs0 hs]
  have hr : 0 < √(rung s) := sqrt_pos.2 hq
  have hss : √(rung s) ^ 2 = rung s := sq_sqrt hq.le
  field_simp
  linear_combination 2 * hss

/-- **Two steps make the Brandt step's boost**: `stepOf s ⊕ stepOf s = tanh η_q`. -/
theorem step_doubles_to_boost {s : ℝ} (hs0 : 0 < s) (hs : s < 4) :
    (stepOf s + stepOf s) / (1 + stepOf s * stepOf s) = tanh (rapidity (rung s)) := by
  rw [strength_is_velocity hs0 hs]
  exact (recursion_iff_velocity hs0.ne' (stepOf_pos hs0 hs).ne').1 (stepOf_add_inv hs0 hs)

/-- **In the primes' speeds**: the strength is `4 · spd q`, the step is `spd √q`, and the crystal's recursion is
Einstein's rule `spd (√q · √q) = spd √q ⊕ spd √q` (`RH.PrimeSpeeds.spd_mul`). -/
theorem step_is_speed {s : ℝ} (hs0 : 0 < s) (hs : s < 4) :
    s / 4 = RH.PrimeSpeeds.spd (rung s) ∧ stepOf s = RH.PrimeSpeeds.spd (√(rung s)) ∧
      RH.PrimeSpeeds.spd (rung s) = (RH.PrimeSpeeds.spd (√(rung s)) + RH.PrimeSpeeds.spd (√(rung s))) /
        (1 + RH.PrimeSpeeds.spd (√(rung s)) * RH.PrimeSpeeds.spd (√(rung s))) := by
  have hq := rung_pos hs0 hs
  have hr : 0 < √(rung s) := sqrt_pos.2 hq
  refine ⟨by rw [← strength_is_velocity hs0 hs, RH.PrimeSpeeds.spd_eq_tanh hq], by rw [stepOf_eq hs0 hs]; rfl, ?_⟩
  rw [← RH.PrimeSpeeds.spd_mul hr hr, mul_self_sqrt hq.le]

/-- **The crystal's recursion is the Ihara circle under Cayley**: `f + 1/f = 8/s` iff `c(f)² = 1/q`, `q = rung s`. -/
theorem recursion_iff_circle {s f : ℝ} (hs0 : 0 < s) (hs : s < 4) (hf0 : f ≠ 0) (hf1 : 1 + f ≠ 0) :
    f + 1 / f = 8 / s ↔ cayley f ^ 2 = 1 / rung s := by
  have h4 : (4 : ℝ) + s ≠ 0 := by linarith
  have h4' : (4 : ℝ) - s ≠ 0 := by linarith
  have key : f + 1 / f = 8 / s ↔ s * (1 + f ^ 2) = 8 * f := by
    rw [show f + 1 / f = (f ^ 2 + 1) / f by field_simp, div_eq_div_iff hf0 hs0.ne']
    constructor <;> intro h <;> linarith
  rw [key]
  unfold cayley rung
  rw [div_pow, one_div_div, div_eq_div_iff (pow_ne_zero 2 hf1) h4]
  constructor
  · intro h; linear_combination 2 * h
  · intro h; linear_combination h / 2

/-- **The step is the Cayley image of the Ihara radius**: `stepOf s = c(1/√q)`. -/
theorem step_eq_cayley {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : stepOf s = cayley (1 / √(rung s)) := by
  have hr : 0 < √(rung s) := sqrt_pos.2 (rung_pos hs0 hs)
  rw [stepOf_eq hs0 hs]
  unfold cayley
  field_simp

/-- **The step times `q − 1` is the Ramanujan floor of `T_q`**: `stepOf s · (q − 1) = (√q − 1)²`. -/
theorem step_floor {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : stepOf s * (rung s - 1) = (√(rung s) - 1) ^ 2 := by
  have hq := rung_pos hs0 hs
  have hr : 0 < √(rung s) := sqrt_pos.2 hq
  have hss : √(rung s) ^ 2 = rung s := sq_sqrt hq.le
  rw [stepOf_eq hs0 hs]
  field_simp
  linear_combination (1 - √(rung s)) * hss

/-- **Normalised, it is the time-dilation floor**: `stepOf s · s/4 = (√q − 1)²/(q + 1) = 1 − sech η_q`. -/
theorem step_window {s : ℝ} (hs0 : 0 < s) (hs : s < 4) :
    stepOf s * (s / 4) = (√(rung s) - 1) ^ 2 / (rung s + 1) ∧
      stepOf s * (s / 4) = 1 - 1 / cosh (rapidity (rung s)) := by
  have hq := rung_pos hs0 hs
  have h1 : stepOf s * (s / 4) = (√(rung s) - 1) ^ 2 / (rung s + 1) := by
    rw [← strength_is_velocity hs0 hs, tanh_rapidity hq, ← step_floor hs0 hs]
    ring
  exact ⟨h1, h1.trans (RH.GapSurvival.gap_floor_eq hq)⟩

/-- **The Ihara circle at every `q`**: if `λ² ≤ 4q`, every root of `q u² − λu + 1` has `‖u‖ = 1/√q`. -/
theorem ihara_norm {q lam : ℝ} (hq : 0 < q) (hR : lam ^ 2 ≤ 4 * q) {u : ℂ}
    (hu : (q : ℂ) * u ^ 2 - (lam : ℂ) * u + 1 = 0) : ‖u‖ = 1 / √q := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
    Complex.zero_im, zero_mul, sub_zero, add_zero] at hre him
  have h2 : 2 * q * u.re - lam = 0 := by
    by_cases hb : u.im = 0
    · have hsq : (2 * q * u.re - lam) ^ 2 = lam ^ 2 - 4 * q := by
        rw [hb] at hre; linear_combination 4 * q * hre
      have : (2 * q * u.re - lam) ^ 2 ≤ 0 := by rw [hsq]; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    · have : u.im * (2 * q * u.re - lam) = 0 := by linear_combination him
      exact (mul_eq_zero.1 this).resolve_left hb
  have hn : Complex.normSq u * q = 1 := by
    rw [Complex.normSq_apply]
    linear_combination u.re * h2 - hre
  have hsq : ‖u‖ ^ 2 = (1 / √q) ^ 2 := by
    rw [Complex.sq_norm, div_pow, sq_sqrt hq.le, one_pow, eq_div_iff hq.ne']
    exact hn
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- `c(1/√q) = (√q − 1)/(√q + 1)`. -/
theorem cayley_inv_sqrt {q : ℝ} (hq : 0 < q) : cayley (1 / √q) = (√q - 1) / (√q + 1) := by
  have hr : 0 < √q := sqrt_pos.2 hq
  unfold cayley
  field_simp

/-! ## 2. The supersingular tower -/

/-- **At every prime `ℓ` the tower's gap floor is a crystal step**: with `s_ℓ = 4(ℓ − 1)/(ℓ + 1) = 4 · spd ℓ`,
`rung s_ℓ = ℓ` and the greatest lower bound of the `ℓ`-gaps of the supersingular tower is `(ℓ − 1) · stepOf s_ℓ`. -/
theorem tower_floor_is_step (ℓ : Nat.Primes) :
    0 < 4 * (((ℓ : ℕ) : ℝ) - 1) / (((ℓ : ℕ) : ℝ) + 1) ∧ 4 * (((ℓ : ℕ) : ℝ) - 1) / (((ℓ : ℕ) : ℝ) + 1) < 4 ∧
      4 * (((ℓ : ℕ) : ℝ) - 1) / (((ℓ : ℕ) : ℝ) + 1) = 4 * RH.PrimeSpeeds.spd (((ℓ : ℕ) : ℝ)) ∧
      rung (4 * (((ℓ : ℕ) : ℝ) - 1) / (((ℓ : ℕ) : ℝ) + 1)) = ((ℓ : ℕ) : ℝ) ∧
      IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ℓ j)).vals, g = (((ℓ : ℕ) : ℝ) + 1) - l}
        ((((ℓ : ℕ) : ℝ) - 1) * stepOf (4 * (((ℓ : ℕ) : ℝ) - 1) / (((ℓ : ℕ) : ℝ) + 1))) := by
  have h := RH.ThesisCh9.gap_floor_isGLB ℓ
  have hq : (1 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast ℓ.2.one_lt
  set q : ℝ := ((ℓ : ℕ) : ℝ) with hqdef
  have hs0 : 0 < 4 * (q - 1) / (q + 1) := div_pos (by linarith) (by linarith)
  have hs : 4 * (q - 1) / (q + 1) < 4 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hr : rung (4 * (q - 1) / (q + 1)) = q := by
    unfold rung
    have : q + 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨hs0, hs, by rw [RH.PrimeSpeeds.spd]; ring, hr, ?_⟩
  have hf := step_floor hs0 hs
  rw [hr] at hf
  rw [mul_comm, hf]
  exact h

/-- **The crystal's slow links are the `T₃` floor**: the slow links have strength `sS 2 = 2` at the rung `3`, squared step
`rr 2`, and twice their step is the greatest lower bound of the `3`-gaps of the supersingular tower
(`RH.CrystalStep.slow_factor` is `step_floor` at this strength). -/
theorem slow_links_are_T3_floor :
    RH.CrystalStep.sS 2 = 2 ∧ RH.CrystalStep.rr 2 = stepOf 2 ^ 2 ∧ rung 2 = 3 ∧
      IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ⟨3, Nat.prime_three⟩ j)).vals, g = 4 - l} (2 * stepOf 2) := by
  refine ⟨rfl, rr_eq 2, rung_two, ?_⟩
  have h := RH.ThesisCh9.gap_floor_isGLB ⟨3, Nat.prime_three⟩
  have hf := step_floor (s := 2) (by norm_num) (by norm_num)
  rw [rung_two] at hf
  change IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ⟨3, Nat.prime_three⟩ j)).vals, g = ((3 : ℕ) : ℝ) + 1 - l}
    ((√((3 : ℕ) : ℝ) - 1) ^ 2) at h
  norm_num at h hf
  rw [← hf, mul_comm] at h
  exact h

/-- **The SU(2) end of the colour morph is the `T₂` floor**: its strength `4/3` is at the rung `2`, and its step
`3 − 2√2` is the greatest lower bound of the `2`-gaps of the supersingular tower. -/
theorem su2_end_is_T2_floor :
    rung (4 / 3) = 2 ∧ stepOf (4 / 3) = 3 - 2 * √2 ∧
      IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ⟨2, Nat.prime_two⟩ j)).vals, g = 3 - l} (stepOf (4 / 3)) := by
  refine ⟨rung_su2, stepOf_su2, ?_⟩
  have h := RH.ThesisCh9.gap_floor_isGLB ⟨2, Nat.prime_two⟩
  have hf := step_floor (s := 4 / 3) (by norm_num) (by norm_num)
  rw [rung_su2] at hf
  change IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ⟨2, Nat.prime_two⟩ j)).vals, g = ((2 : ℕ) : ℝ) + 1 - l}
    ((√((2 : ℕ) : ℝ) - 1) ^ 2) at h
  norm_num at h hf
  rw [← hf] at h
  exact h

/-! ## 3. Level 167: the network α is read from -/

/-- **The α network meets the crystal at the SU(2) end.** Every cusp eigenvalue `λ` of `B₂(167)` (the matrix
`RH.GapSurvival.BR` of `RH.AlphaNetwork.alpha_from_network`) has gap `3 − λ ≥ stepOf (4/3)`, and every zero of its Ihara
factor `2u² − λu + 1` has `c(‖u‖) = stepOf (4/3)`, the SU(2) end's step. -/
theorem alpha_network_crystal {v : Fin 15 → ℝ} {lam : ℝ} (h : RH.GapSurvival.IsCuspEigen B167 v lam) :
    stepOf (4 / 3) ≤ 3 - lam ∧
      ∀ u : ℂ, 2 * u ^ 2 - (lam : ℂ) * u + 1 = 0 → ‖u‖ = 1 / √2 ∧ cayley ‖u‖ = stepOf (4 / 3) := by
  have hR := RH.GapSurvival.ramanujan_two h
  have hsq : lam ^ 2 ≤ 8 := RH.Thesis.Ramanujan167.brandt167_ramanujan_vendored v lam h.2.2 h.2.1 h.1
  refine ⟨by rw [stepOf_su2]; linarith [le_abs_self lam], fun u hu => ?_⟩
  have hn : ‖u‖ = 1 / √2 := ihara_norm (q := 2) (by norm_num) (by linarith) (by push_cast; exact hu)
  refine ⟨hn, ?_⟩
  rw [hn, step_eq_cayley (by norm_num) (by norm_num), rung_su2]

/-- **On the spectrum α is summed over.** Every eigenvalue `spec167 i ≠ 3` of `B₂(167)`, the poles of the α map at 167
(`RH.GapSurvival.alpha167`, `f(β) = 137 + Σ λ_i/(β − λ_i)`) and of light's walk on the network in
`RH.OneLagrangian.alpha_chain` (`goesOut`), is at least `stepOf (4/3)` below the photon's `3`, and the zeros of its Ihara
factor have `c(‖u‖) = stepOf (4/3)`. -/
theorem alpha_spectrum_crystal (i : Fin 15) (h3 : RH.GapSurvival.spec167 i ≠ 3) :
    stepOf (4 / 3) ≤ 3 - RH.GapSurvival.spec167 i ∧
      ∀ u : ℂ, 2 * u ^ 2 - (RH.GapSurvival.spec167 i : ℂ) * u + 1 = 0 → cayley ‖u‖ = stepOf (4 / 3) := by
  obtain ⟨hne, hev⟩ := RH.GapSurvival.spec167_eigen i
  have h := alpha_network_crystal ⟨hne, RH.GapSurvival.perp_of_ne_three hev h3, hev⟩
  exact ⟨h.1, fun u hu => (h.2 u hu).2⟩

/-- **The colour network meets the crystal at its slow links.** Every cusp eigenvalue `λ` of `B₃(167)` has gap
`4 − λ ≥ 2 · stepOf 2`, and every zero of its Ihara factor `3u² − λu + 1` has `c(‖u‖) = stepOf 2 = 2 − √3`, the SU(3)
crystal's slow step. -/
theorem colour_network_crystal {v : Fin 15 → ℝ} {lam : ℝ} (h : RH.GapSurvival.IsCuspEigen B3_167 v lam) :
    2 * stepOf 2 ≤ 4 - lam ∧
      ∀ u : ℂ, 3 * u ^ 2 - (lam : ℂ) * u + 1 = 0 → ‖u‖ = 1 / √3 ∧ cayley ‖u‖ = stepOf 2 := by
  have hR := RH.GapSurvival.ramanujan_three h
  have hsq : lam ^ 2 ≤ 12 := RH.GapSurvival.ramanujan_three_sq h
  refine ⟨by rw [stepOf_two]; linarith [le_abs_self lam], fun u hu => ?_⟩
  have hn : ‖u‖ = 1 / √3 := ihara_norm (q := 3) (by norm_num) (by linarith) (by push_cast; exact hu)
  refine ⟨hn, ?_⟩
  rw [hn, step_eq_cayley (by norm_num) (by norm_num), rung_two]

/-! ## Capstone -/

/-- **The colour morph's two ends are the Ihara circles of `T₃` and `T₂`.** The crystal's slow links (strength `2`, step
`2 − √3`) and the SU(2) end (strength `4/3`, step `3 − 2√2`) each satisfy the crystal's recursion as Einstein's addition
to the boost of their rung; twice the slow step is the `T₃` floor and the SU(2) step the `T₂` floor of the supersingular
tower; and at level 167 they are the Cayley images of the Ihara circles of `B₃(167)` and `B₂(167)`, the second the
network α is read from. -/
theorem morph_ends_on_shtuka :
    (stepOf 2 + stepOf 2) / (1 + stepOf 2 * stepOf 2) = tanh (rapidity 3) ∧
    (stepOf (4 / 3) + stepOf (4 / 3)) / (1 + stepOf (4 / 3) * stepOf (4 / 3)) = tanh (rapidity 2) ∧
    IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ⟨3, Nat.prime_three⟩ j)).vals, g = 4 - l} (2 * stepOf 2) ∧
    IsGLB {g : ℝ | ∃ j, ∃ l ∈ (brandtStep (net ⟨2, Nat.prime_two⟩ j)).vals, g = 3 - l} (stepOf (4 / 3)) ∧
    (∀ v lam, RH.GapSurvival.IsCuspEigen B3_167 v lam →
      ∀ u : ℂ, 3 * u ^ 2 - (lam : ℂ) * u + 1 = 0 → cayley ‖u‖ = stepOf 2) ∧
    (∀ v lam, RH.GapSurvival.IsCuspEigen B167 v lam →
      ∀ u : ℂ, 2 * u ^ 2 - (lam : ℂ) * u + 1 = 0 → cayley ‖u‖ = stepOf (4 / 3)) ∧
    (∀ i, RH.GapSurvival.spec167 i ≠ 3 → stepOf (4 / 3) ≤ 3 - RH.GapSurvival.spec167 i) := by
  refine ⟨?_, ?_, slow_links_are_T3_floor.2.2.2, su2_end_is_T2_floor.2.2,
    fun v lam h u hu => ((colour_network_crystal h).2 u hu).2, fun v lam h u hu => ((alpha_network_crystal h).2 u hu).2,
    fun i h3 => (alpha_spectrum_crystal i h3).1⟩
  · have := step_doubles_to_boost (s := 2) (by norm_num) (by norm_num); rwa [rung_two] at this
  · have := step_doubles_to_boost (s := 4 / 3) (by norm_num) (by norm_num); rwa [rung_su2] at this

end RH.CrystalMorph
