import Vendor.Whole.Dec27.ClosedLine.Breathing
import Vendor.Whole.Dec27.PrimeOrbits.FirstOrbit
import Vendor.Whole.Dec24.HeckeCoupling.MassSharp
import Vendor.Whole.Dec25.PictureJoins.InnerHorizon
import Vendor.Whole.Dec25.RootIILimit.HeatWave

/-!
# The orbit's cost for a link is the string tension, the turning of a prime's inner horizon, and a breath is two quanta

Tom, 2026-12-27: "you should read more you've compacted andlost what we have here". `Breathing.lean` and `RH.PrimeOrbits` were written without the following, which the tree had; here they are joined by name.

* **The tension** (`RH.WilsonLoops.tension`, `wilson_area_law_exp`; `Dec18`). `orbitMass_eq_tension`: the mass of the lightest orbit is four tensions. **`orbit_sweeps`**: an orbit of `n` links carried through `t` steps of time is multiplied by `e^{-σ₁ n t}`; `orbit_eq_wilson_loop`: that is the planar Wilson loop through `n t` plaquettes. The orbit's sheet obeys the area law, exactly, at every coupling.
* **Weak coupling** (`RH.HeckeCoupling.tendsto_tension`; `Dec24`). **`orbitMass_weak`**: `β · orbitMass β → 6`. The tension of this part of the step is positive at every coupling and falls like `3/(2β)`.
* **The prime's hole** (`RH.PenroseProcess.wilson_factor_eq_spin`, `Dec24`; `RH.PictureJoins.inner_omega_eq_wilson`, `Dec25`). At the bridge coupling of `q` the weight of one link is the spin `a/M = 2√q/(q + 1)` of the hole of `q`, the rate at which its inner horizon turns. **`orbit_hole`**, `orbit_inner_horizon`: so one step multiplies an orbit of `n` links by that rate to the power `n`. `orbitMass_prime`: the lightest weighs `4 log((q + 1)/(2√q))`.
* **The pile-up.** **`pile_up_iff`**: the five ways on from a link outweigh the link's cost exactly when `q ≤ 49 + 20√6`; `pile_up_97`, `not_pile_up_101`: the last prime to pile up is 97.
* **The oscillator** (`RH.GravityLaw.RootIILimit.Heat`, `Dec25`). `gnd_eq_ground`: at `g = 0` the ground state of `Breathing.lean` is that file's `ground`, up to its norm. **`up_eq_two_quanta`**: one breath is the raising operator of `psi_ladder` applied twice: the line breathes by a pair of quanta.

**What is not here.** The tension with the spatial plaquettes in, which in lattice units falls exponentially in `β` where this one falls like `1/β`. That is ym_gap's `VortexDecay.VortexArea`, open.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClosedLine

open Real Filter Topology YMCentre.Toy2D StatementsV3 RH.PrimeOrbits RH.WilsonLoops RH.OneLinkSphere RH.ClassGaugeBridge RH.WilsonBessel

/-! ### The tension -/

theorem cHat_eq_exp_tension {β : ℝ} (hβ : 0 < β) : cHat β 1 = exp (-tension 1 (β / 2)) := by
  rw [tension, neg_neg, ← RH.MigdalJoin.cHat_eq_decayRatio hβ, exp_log (cHat_pos hβ 1)]

/-- **The lightest orbit weighs four string tensions.** -/
theorem orbitMass_eq_tension {β : ℝ} (hβ : 0 < β) : orbitMass β = 4 * tension 1 (β / 2) := by
  rw [orbitMass, tension, ← RH.MigdalJoin.cHat_eq_decayRatio hβ]; ring

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem steps_smul (w : C(SUN 2, ℝ)) (c : ℝ) (f : C(I → SUN 2, ℝ)) : ∀ l : List I, steps (sunHaar 2) w l (c • f) = c • steps (sunHaar 2) w l f
  | [] => rfl
  | i :: l => by simp only [steps]; rw [steps_smul w c f l, st_smul]

/-- `t` steps of time on an orbit. -/
theorem orbit_iterate (β : ℝ) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) (t : ℕ) :
    (steps (sunHaar 2) (wt β) Finset.univ.toList)^[t] (loop (chiC 1) p) = cHat β 1 ^ (p.length * t) • loop (chiC 1) p := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, steps_smul, steps_loop (integral_wt β) (letter_su2 β) hp, smul_smul, ← pow_add, Nat.mul_succ]

/-- **The orbit's sheet obeys the area law**: `n` links carried through `t` steps cost `e^{-σ₁ n t}`. -/
theorem orbit_sweeps {β : ℝ} (hβ : 0 < β) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) (t : ℕ) :
    (steps (sunHaar 2) (wt β) Finset.univ.toList)^[t] (loop (chiC 1) p) = exp (-(tension 1 (β / 2) * (p.length * t))) • loop (chiC 1) p := by
  rw [orbit_iterate β hp, cHat_eq_exp_tension hβ, ← exp_nat_mul]
  congr 2; push_cast; ring

/-- **It is a planar Wilson loop** through as many plaquettes as the sheet has. -/
theorem orbit_eq_wilson_loop {β : ℝ} (hβ : 0 < β) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) {t A : ℕ} (hA : p.length * t = A + 1) :
    (steps (sunHaar 2) (wt β) Finset.univ.toList)^[t] (loop (chiC 1) p) = ((wilsonLaw (β / 2)).pow A).ratio 1 • loop (chiC 1) p := by
  rw [orbit_iterate β hp, hA, wilson_area_law, RH.MigdalJoin.cHat_eq_decayRatio hβ]

/-- **At weak coupling the lightest orbit weighs `6/β`.** -/
theorem orbitMass_weak : Tendsto (fun β => β * orbitMass β) atTop (𝓝 6) := by
  have h := (RH.HeckeCoupling.tendsto_tension 1).const_mul 4
  rw [show (4 : ℝ) * (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2) / 2) = 6 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [orbitMass_eq_tension hβ]; ring

/-! ### The prime's hole -/

theorem two_couplingStar_pos {q : ℝ} (hq : 1 < q) : 0 < 2 * couplingStar q := by have := RH.WilsonTorus.couplingStar_pos hq; positivity

/-- The weight of a link at the bridge coupling of `q` is the spin of the hole of `q`. -/
theorem cHat_bridge {q : ℝ} (hq : 1 < q) : cHat (2 * couplingStar q) 1 = √q / 2 / ((q + 1) / 4) := by
  rw [RH.MigdalJoin.cHat_eq_decayRatio (two_couplingStar_pos hq), mul_div_cancel_left₀ _ two_ne_zero, RH.PenroseProcess.wilson_factor_eq_spin hq]

/-- **An orbit turns with the hole of `q`**: at its bridge coupling one step multiplies an orbit of `n` links by the hole's spin to the power `n`. -/
theorem orbit_hole {q : ℝ} (hq : 1 < q) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) :
    steps (sunHaar 2) (wt (2 * couplingStar q)) Finset.univ.toList (loop (chiC 1) p) = (√q / 2 / ((q + 1) / 4)) ^ p.length • loop (chiC 1) p := by
  rw [steps_loop (integral_wt _) (letter_su2 _) hp, cHat_bridge hq]

/-- The same in the inner horizon's angular velocity `Ω₋`: **`n` links, `n` factors of `Ω₋`**. -/
theorem orbit_inner_horizon {q : ℝ} (hq : 1 < q) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) :
    steps (sunHaar 2) (wt (2 * couplingStar q)) Finset.univ.toList (loop (chiC 1) p) = RH.KerrComplexTime.omm ((q + 1) / 4) (√q / 2) ^ p.length • loop (chiC 1) p := by
  rw [orbit_hole hq hp, RH.PictureJoins.inner_omega_eq_spin hq]

/-- **The lightest orbit at the bridge coupling of `q`** weighs `4 log((q + 1)/(2√q))`. -/
theorem orbitMass_prime {q : ℝ} (hq : 1 < q) : orbitMass (2 * couplingStar q) = 4 * log ((q + 1) / (2 * √q)) := by
  rw [orbitMass_eq_tension (two_couplingStar_pos hq), mul_div_cancel_left₀ _ two_ne_zero, tension_one_couplingStar hq]

/-- **Which `q` pile up**: the five ways on outweigh the cost of a link exactly up to `49 + 20√6`. -/
theorem pile_up_iff {q : ℝ} (hq : 1 < q) : 1 ≤ 5 * (√q / 2 / ((q + 1) / 4)) ↔ q ≤ 49 + 20 * √6 := by
  have h0 : 0 < q := by linarith
  have hs := Real.sq_sqrt h0.le
  have hs1 : 1 < √q := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hq
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have h60 : 2 < √6 := by rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have e : 1 ≤ 5 * (√q / 2 / ((q + 1) / 4)) ↔ q + 1 ≤ 10 * √q := by
    rw [show 5 * (√q / 2 / ((q + 1) / 4)) = 10 * √q / (q + 1) by field_simp; ring, le_div_iff₀ (by linarith), one_mul]
  rw [e]
  have f : q + 1 - 10 * √q = (√q - (5 + 2 * √6)) * (√q - (5 - 2 * √6)) := by linear_combination -hs + 4 * h6
  have g : (5 + 2 * √6) ^ 2 = 49 + 20 * √6 := by linear_combination 4 * h6
  have hpos : 0 < √q - (5 - 2 * √6) := by nlinarith
  constructor
  · intro h
    have h1 : √q ≤ 5 + 2 * √6 := by
      by_contra hno
      have := mul_pos (sub_pos.2 (not_le.1 hno)) hpos
      linarith
    rw [← hs, ← g]
    exact pow_le_pow_left₀ (by linarith) h1 2
  · intro h
    have h1 : √q ≤ 5 + 2 * √6 := by
      rw [← g] at h
      exact (Real.sqrt_le_left (by positivity)).2 h
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) hpos.le
    linarith

theorem sqrt_six_bounds : 2.44 < √6 ∧ √6 < 2.45 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem pile_up_97 : 1 ≤ 5 * (√97 / 2 / ((97 + 1) / 4 : ℝ)) := (pile_up_iff (by norm_num)).2 (by have := sqrt_six_bounds.1; linarith)

theorem not_pile_up_101 : ¬ 1 ≤ 5 * (√101 / 2 / ((101 + 1) / 4 : ℝ)) := fun h => by
  have h1 := (pile_up_iff (by norm_num)).1 h
  have := sqrt_six_bounds.2
  linarith

/-! ### The breath as two quanta -/

/-- At `g = 0` the ground state is the oscillator's of `HeatWave.lean`, up to its norm. -/
theorem gnd_eq_ground {ω : ℝ} (r : ℝ) : (ω / π) ^ (1 / 4 : ℝ) * gnd ω 0 r = RH.GravityLaw.RootIILimit.Heat.ground ω r := by
  unfold gnd RH.GravityLaw.RootIILimit.Heat.ground
  rw [Real.rpow_zero, one_mul]

/-- The raising operator of `RH.GravityLaw.RootIILimit.Heat.psi_ladder`: `√(ω/2) (r f - f'/ω)`. -/
def cre (ω : ℝ) (f f1 : ℝ → ℝ) (r : ℝ) : ℝ := √(ω / 2) * (r * f r - f1 r / ω)

/-- Its derivative on a state at `lam`. -/
def cre1 (ω lam : ℝ) (f f1 : ℝ → ℝ) (r : ℝ) : ℝ := √(ω / 2) * (f r + r * f1 r - (ω ^ 2 * r ^ 2 - lam) * f r / ω)

theorem hasDerivAt_cre {ω lam : ℝ} {f f1 : ℝ → ℝ} (h : Eig ω 0 lam f f1) {r : ℝ} (hr : 0 < r) : HasDerivAt (cre ω f f1) (cre1 ω lam f f1 r) r := by
  refine der ((((hasDerivAt_id r).mul (h.d1 r hr)).sub ((h.d2 r hr).div_const ω)).const_mul √(ω / 2)) (fun _ => rfl) ?_
  unfold cre1; simp

/-- **One breath is two quanta**: `up f = -2ω A†A† f`. -/
theorem up_eq_two_quanta {ω lam : ℝ} (hω : 0 < ω) (f f1 : ℝ → ℝ) (r : ℝ) : up ω lam f f1 r = -(2 * ω) * cre ω (cre ω f f1) (cre1 ω lam f f1) r := by
  have hs : √(ω / 2) * √(ω / 2) = ω / 2 := Real.mul_self_sqrt (by positivity)
  have h0 := hω.ne'
  have e : cre ω (cre ω f f1) (cre1 ω lam f f1) r = (√(ω / 2) * √(ω / 2)) * (r * (r * f r - f1 r / ω) - (f r + r * f1 r - (ω ^ 2 * r ^ 2 - lam) * f r / ω) / ω) := by unfold cre cre1; ring
  rw [e, hs]; unfold up; field_simp; ring

end RH.ClosedLine

end
