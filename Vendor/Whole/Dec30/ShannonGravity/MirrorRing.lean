import Vendor.Whole.Dec30.ShannonGravity.Hands
import Vendor.Whole.Dec24.PenroseProcess.PenroseProcess
import Vendor.Whole.Dec24.GravityLaw.KerrTorus

/-!
# Light both ways round a ring of mirrors about a hole that spins

Tom, 2026-12-31: "this is written down did you not read the storyboard"; "Prove them". The storyboard (`scripts/explainer/STORYBOARD_3B1B.md`, III.4 and V.2): "Run light both ways round a ring of mirrors. Far out, the two flashes part. Close in, space is dragged so hard that both go the same way." "The move tilts by how fast the swallowed light goes
round. At the outer rim it stands still … At the horizon it turns with the hole." There the rates were computed; here they are proved, from the tree's Kerr metric in the equator.

With `s = √Δ`, `Δ = r² − 2Mr + a²`:

* **`light_round_iff`**: a circle run at the rate `w` is light exactly for `w = fwd = (a + s)/(r² + a² + as)` or `w = bwd = (a − s)/(r² + a² − as)`, in both coordinates of the tree.
* **`fwd_pos`**, **`bwd_sign`**: the one always goes with the spin; the other goes against it outside `2M`, stands still on `2M`, and goes with the spin inside: there both go the same way.
* **`rates_meet`**: at the horizon the two are one, and it is the hole's own `Ω₊`.
* **`drag_eq`**, `open_eq`: half their sum is the drag `2Mar/((r² + a²)² − a²Δ)`, which is `Ω₊` at the horizon and nothing without spin; half their difference is `r² s/(…)`.
* **`home_first`**: outside `2M`, of two flashes sent off together both ways round, the one that goes with the spin is home first, by `8πJ/(r − 2M)` of far-off time.
* **`flash_rate`**: a flash at a turning point has `E = fwd · L` or `E = bwd · L`: its energy for its spin is the rate at which it is carried round. **`debt_iff`**: one that goes forward in time and owes energy is there exactly inside `2M`; it is a backward one (`debt_runs_back`).
* **`wedge`**, **`debt_is_paid`**: from the shell to the horizon `bwd` runs from `0` to `Ω₊` and never past it, and so the area does not shrink when the hole swallows such a flash.
* **`hands_split`**, **`lowest_pair_split`**: a wave of winding `m` has `m` times the rate for its frequency; so the two hands `m` and `−m` differ by `2m` times the drag. For the lowest pair of the ring with the flip, spins `½` and `−½` (`Hands.lowest_pair`), that is the drag itself: `h/2` times the number of half turns that the dragged space makes
  in a unit of time (`split_is_flips`). Inside the shell the backward hand has a frequency below nothing (`backward_owes`).

**Triviality check.** The rates are the null directions of the Kerr metric on a circle, textbook, and the delay is Sagnac's, here for a circle in the equator with its mirrors at rest as seen from far off. New are the proofs from the tree's metric, that the tilt of Penrose's move is `bwd`, and the split of the ring's lowest pair as whole flips of the dragged
space.

**What the tree had, read only afterwards** (Tom: "read what we have before making assumption"). `RH.GravityLaw.KerrTorus` (24 December): the drag `ω = 2Mra/A` at every latitude (`drag`, `kerr_killing_form`), `Ω₊` and `Ω₋` at the horizons (`drag_rp`, `drag_rm`), and it is `−Re z` for the shape `z` of the hole's torus. So `drag` here is
that one in the equator (**`drag_is_the_trees`**), and the rest follows at every latitude: **`light_every_latitude`**, and **`light_is_the_shape`**: between the horizons the two rates are `−z` and `−z̄`. The shapes in the hole's own metric are there too: `KerrInterior`, `KerrWhole` (its interior solves the field equations of the shapes), `KerrVelocity.kerrQ_tendsto`
(`Q → −Ω₊`), `HoleLimit` (`ClassicalLimit.followsOn`, `kerr_hypotheses_met`: the quantum lattice and the hole). And a wave `e^{i(mφ − ωt)}` has `ω − m a/(r² + a²)` in its wave equation, which is not `drag` but the rate of the frame of `BoostedCircle.frame_rate`; at the horizon the two are one: `Bogoliubov.kerr_mode`, `Greybody.hole_wave`, for every real `m`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.MirrorRing

open Real
open RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Horizon
open RH.KerrComplexTime (rp omp)
open RH.FabricEntropy (area angMom)
open RH.PenroseProcess (Turning area_grows_iff)
open RH.FrobeniusAxes (planckH)

variable {M a r : ℝ}

/-- The rate of the flash that goes with the spin. -/
def fwd (M a r : ℝ) : ℝ := (a + √(Del M a r)) / (r ^ 2 + a ^ 2 + a * √(Del M a r))

/-- The rate of the flash that is sent the other way. -/
def bwd (M a r : ℝ) : ℝ := (a - √(Del M a r)) / (r ^ 2 + a ^ 2 - a * √(Del M a r))

/-- The rate at which space is dragged: half the sum. -/
def drag (M a r : ℝ) : ℝ := (fwd M a r + bwd M a r) / 2

theorem dens (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) : 0 < r ^ 2 + a ^ 2 + a * √(Del M a r) ∧ 0 < r ^ 2 + a ^ 2 - a * √(Del M a r) := by
  have hs := Real.sq_sqrt hD
  set s := √(Del M a r)
  have h1 : s ^ 2 ≤ r ^ 2 + a ^ 2 := by rw [hs]; unfold Del; nlinarith [mul_nonneg hM hr.le]
  constructor <;> nlinarith [sq_nonneg (a + s), sq_nonneg (a - s), pow_pos hr 2]

/-! ## 1. The two rates -/

theorem ringNorm_mul (hr : r ≠ 0) (w : ℝ) : r ^ 2 * ringNorm M a r 1 w = ((r ^ 2 + a ^ 2) * w - a) ^ 2 - Del M a r * (1 - a * w) ^ 2 := by
  rw [(ring_eq hr 1 w).2]; unfold Del; field_simp; ring

/-- **Light led round the circle goes at one of two rates.** The curve is the tree's `orbit`: `t = s`, radius `r`, in the equator, `φ = w s`. -/
theorem light_round_iff (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) (w : ℝ) :
    ((∀ s, quad (kerrBL M a) (orbit 0 r 0 1 w s) (vel (orbit 0 r 0 1 w) s) = 0) ↔ w = fwd M a r ∨ w = bwd M a r) ∧
      ((∀ s, quad (kerrIn M a) (orbit 0 r 0 1 w s) (vel (orbit 0 r 0 1 w) s) = 0) ↔ w = fwd M a r ∨ w = bwd M a r) := by
  have key : ringNorm M a r 1 w = 0 ↔ w = fwd M a r ∨ w = bwd M a r := by
    obtain ⟨d1, d2⟩ := dens (a := a) hM hr hD
    have hs := Real.sq_sqrt hD
    have h1 := ringNorm_mul (M := M) (a := a) hr.ne' w
    have h2 : ringNorm M a r 1 w = 0 ↔ ((r ^ 2 + a ^ 2) * w - a) ^ 2 = (√(Del M a r) * (1 - a * w)) ^ 2 := by
      rw [mul_pow, hs, ← sub_eq_zero (a := ((r ^ 2 + a ^ 2) * w - a) ^ 2), ← h1]
      simp [hr.ne']
    rw [h2, sq_eq_sq_iff_eq_or_eq_neg, fwd, bwd, eq_div_iff d1.ne', eq_div_iff d2.ne']
    constructor
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
  exact ⟨by simp only [quad_orbit_BL hr.ne', forall_const]; exact key, by simp only [quad_orbit_In hr.ne', forall_const]; exact key⟩

/-- **One always goes with the spin.** -/
theorem fwd_pos (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) (ha : 0 < a) : 0 < fwd M a r :=
  div_pos (by have := Real.sqrt_nonneg (Del M a r); linarith) (dens hM hr hD).1

/-- **The other goes against it outside `2M`, stands still there, and goes with it inside.** -/
theorem bwd_sign (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) (ha : 0 < a) :
    (bwd M a r < 0 ↔ 2 * M < r) ∧ (bwd M a r = 0 ↔ r = 2 * M) ∧ (0 < bwd M a r ↔ r < 2 * M) := by
  have d2 := (dens (a := a) hM hr hD).2
  have hs := Real.sq_sqrt hD
  have h0 := Real.sqrt_nonneg (Del M a r)
  have hp : 0 < a + √(Del M a r) := by linarith
  have h1 : (a - √(Del M a r)) * (a + √(Del M a r)) = r * (2 * M - r) := by
    have : (a - √(Del M a r)) * (a + √(Del M a r)) = a ^ 2 - √(Del M a r) ^ 2 := by ring
    rw [this, hs]; unfold Del; ring
  have n1 : a - √(Del M a r) < 0 ↔ 2 * M < r := by
    constructor
    · intro h; have := mul_neg_of_neg_of_pos h hp; rw [h1] at this; by_contra hc; push Not at hc
      have := mul_nonneg hr.le (sub_nonneg.2 hc); linarith
    · intro h; have := mul_neg_of_pos_of_neg hr (sub_neg.2 h); rw [← h1] at this; by_contra hc; push Not at hc
      have := mul_nonneg hc hp.le; linarith
  have n2 : 0 < a - √(Del M a r) ↔ r < 2 * M := by
    constructor
    · intro h; have := mul_pos h hp; rw [h1] at this; exact sub_pos.1 ((pos_iff_pos_of_mul_pos this).1 hr)
    · intro h; have := mul_pos hr (sub_pos.2 h); rw [← h1] at this; exact (pos_iff_pos_of_mul_pos this).2 hp
  have m1 : bwd M a r < 0 ↔ 2 * M < r := by rw [← n1, bwd, div_neg_iff]; constructor
                                            · rintro (⟨_, h⟩ | ⟨h, _⟩)
                                              · linarith
                                              · exact h
                                            · intro h; exact Or.inr ⟨h, d2⟩
  have m2 : 0 < bwd M a r ↔ r < 2 * M := by rw [← n2, bwd, div_pos_iff_of_pos_right d2]
  refine ⟨m1, ⟨fun h => ?_, fun h => ?_⟩, m2⟩
  · exact le_antisymm (not_lt.1 fun hc => (m1.2 hc).ne h) (not_lt.1 fun hc => (m2.2 hc).ne' h)
  · exact le_antisymm (not_lt.1 fun hc => absurd (m2.1 hc) (by linarith)) (not_lt.1 fun hc => absurd (m1.1 hc) (by linarith))

theorem Del_rp (h : a ^ 2 ≤ M ^ 2) : Del M a (rp M a) = 0 := by
  have hs := Real.sq_sqrt (sub_nonneg.2 h)
  unfold Del rp RH.KerrComplexTime.D
  linear_combination hs

/-- **At the horizon the two rates are one, the hole's own.** -/
theorem rates_meet (h : a ^ 2 ≤ M ^ 2) : fwd M a (rp M a) = omp M a ∧ bwd M a (rp M a) = omp M a ∧ drag M a (rp M a) = omp M a := by
  have h1 : fwd M a (rp M a) = omp M a := by rw [fwd, Del_rp h, omp]; simp
  have h2 : bwd M a (rp M a) = omp M a := by rw [bwd, Del_rp h, omp]; simp
  exact ⟨h1, h2, by rw [drag, h1, h2]; ring⟩

/-! ## 2. The drag, and who is home first -/

theorem den_mul (hD : 0 ≤ Del M a r) : (r ^ 2 + a ^ 2 + a * √(Del M a r)) * (r ^ 2 + a ^ 2 - a * √(Del M a r)) = (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Del M a r := by
  linear_combination (-a ^ 2) * Real.sq_sqrt hD

/-- **The drag**: half the sum of the two rates; without spin there is none. -/
theorem drag_eq (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) : drag M a r = 2 * M * a * r / ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Del M a r) := by
  obtain ⟨d1, d2⟩ := dens (a := a) hM hr hD
  have hs := Real.sq_sqrt hD
  rw [← den_mul hD, drag, fwd, bwd, div_add_div _ _ d1.ne' d2.ne', div_div, div_eq_div_iff (by positivity) (mul_pos d1 d2).ne']
  have h : (a + √(Del M a r)) * (r ^ 2 + a ^ 2 - a * √(Del M a r)) + (r ^ 2 + a ^ 2 + a * √(Del M a r)) * (a - √(Del M a r)) = 4 * M * a * r := by
    have : (a + √(Del M a r)) * (r ^ 2 + a ^ 2 - a * √(Del M a r)) + (r ^ 2 + a ^ 2 + a * √(Del M a r)) * (a - √(Del M a r)) = 2 * a * (r ^ 2 + a ^ 2 - √(Del M a r) ^ 2) := by ring
    rw [this, hs]; unfold Del; ring
  rw [h]; ring

/-- Half the difference. -/
theorem open_eq (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) : (fwd M a r - bwd M a r) / 2 = r ^ 2 * √(Del M a r) / ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Del M a r) := by
  obtain ⟨d1, d2⟩ := dens (a := a) hM hr hD
  rw [← den_mul hD, fwd, bwd, div_sub_div _ _ d1.ne' d2.ne', div_div, div_eq_div_iff (by positivity) (mul_pos d1 d2).ne']
  ring

theorem rates_mul (hD : 0 ≤ Del M a r) : fwd M a r * bwd M a r = r * (2 * M - r) / ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Del M a r) := by
  rw [← den_mul hD, fwd, bwd, div_mul_div_comm]
  congr 1
  have : (a + √(Del M a r)) * (a - √(Del M a r)) = a ^ 2 - √(Del M a r) ^ 2 := by ring
  rw [this, Real.sq_sqrt hD]; unfold Del; ring

/-- **The flash that goes with the spin is home first**, by `8πJ/(r − 2M)`: once round takes it `2π/fwd`, and the other `2π/(−bwd)`. -/
theorem home_first (hM : 0 ≤ M) (ha : 0 < a) (hr : 2 * M < r) : 2 * π / -bwd M a r - 2 * π / fwd M a r = 8 * π * angMom M a / (r - 2 * M) := by
  have hr0 : 0 < r := by linarith
  have hD : 0 ≤ Del M a r := by unfold Del; nlinarith [mul_pos hr0 (sub_pos.2 hr), sq_nonneg a]
  obtain ⟨d1, d2⟩ := dens (a := a) hM hr0 hD
  have hf := fwd_pos hM hr0 hD ha
  have hb := (bwd_sign hM hr0 hD ha).1.2 hr
  have hq : (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Del M a r ≠ 0 := by rw [← den_mul hD]; exact (mul_pos d1 d2).ne'
  have h1 := drag_eq (a := a) hM hr0 hD
  have h2 := rates_mul (a := a) hD
  rw [eq_div_iff hq] at h1 h2
  have h3 : r - 2 * M ≠ 0 := (sub_pos.2 hr).ne'
  have h4 : (fwd M a r + bwd M a r) * (r - 2 * M) = -(4 * M * a) * (fwd M a r * bwd M a r) := by
    have h5 : ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Del M a r) * ((fwd M a r + bwd M a r) * (r - 2 * M) + 4 * M * a * (fwd M a r * bwd M a r)) = 0 := by
      unfold drag at h1
      linear_combination 2 * (r - 2 * M) * h1 + 4 * M * a * h2
    linarith [(mul_eq_zero.1 h5).resolve_left hq]
  unfold angMom
  rw [div_sub_div _ _ (neg_ne_zero.2 hb.ne) hf.ne', div_eq_div_iff (mul_ne_zero (neg_ne_zero.2 hb.ne) hf.ne') h3]
  linear_combination 2 * π * h4

/-! ## 2b. The tree's drag, every latitude, and the shape -/

/-- **The drag is the tree's**, in the equator. -/
theorem drag_is_the_trees (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) : drag M a r = KerrTorus.drag M a r (π / 2) := by
  rw [drag_eq hM hr hD, KerrTorus.drag, KerrTorus.bigA_eq, Real.sin_pi_div_two]
  unfold Del RH.HeckeHoles.kerrDelta
  congr 1 <;> ring

/-- **At every latitude** light led round goes at the drag, and as much more or less as `Σ√Δ/(A sin θ)`. -/
theorem light_every_latitude {θ : ℝ} (hs : 0 < sin θ) (hS : 0 < KerrTorus.sig a r θ) (hA : 0 < KerrTorus.bigA M a r θ) (hD : 0 ≤ RH.HeckeHoles.kerrDelta M a r) (w : ℝ) :
    RH.QueensKerr.kerr M a r θ 1 0 0 w = 0 ↔ w = KerrTorus.drag M a r θ + KerrTorus.sig a r θ * √(RH.HeckeHoles.kerrDelta M a r) / (KerrTorus.bigA M a r θ * sin θ) ∨
      w = KerrTorus.drag M a r θ - KerrTorus.sig a r θ * √(RH.HeckeHoles.kerrDelta M a r) / (KerrTorus.bigA M a r θ * sin θ) := by
  have hq := Real.sq_sqrt hD
  rw [KerrTorus.kerr_killing_form hS.ne' hA.ne']
  set d := KerrTorus.drag M a r θ
  set A := KerrTorus.bigA M a r θ
  set s := KerrTorus.sig a r θ
  set q := √(RH.HeckeHoles.kerrDelta M a r)
  have h : A * sin θ ^ 2 / s * (w - d * 1) ^ 2 - s * RH.HeckeHoles.kerrDelta M a r / A * 1 ^ 2 = A * sin θ ^ 2 / s * ((w - d) ^ 2 - (s * q / (A * sin θ)) ^ 2) := by
    rw [← hq]; field_simp
  rw [h, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-- **Between the horizons the two rates of light are the shape**: with `z = x + iy` the shape of the hole's torus, the metric on `∂_t + w ∂_φ` is nothing exactly at `w = −z` and `w = −z̄`. Outside, prograde and retrograde are two numbers; inside they are one point of the half-plane and its mirror image. -/
theorem light_is_the_shape {θ : ℝ} (hs : 0 < sin θ) (hS : 0 < KerrTorus.sig a r θ) (hA : 0 < KerrTorus.bigA M a r θ) (hD : RH.HeckeHoles.kerrDelta M a r < 0) (w : ℂ) :
    ((KerrTorus.bigA M a r θ * sin θ ^ 2 / KerrTorus.sig a r θ : ℝ) : ℂ) * (w - (KerrTorus.drag M a r θ : ℝ)) ^ 2 - ((KerrTorus.sig a r θ * RH.HeckeHoles.kerrDelta M a r / KerrTorus.bigA M a r θ : ℝ) : ℂ) = 0 ↔
      w = -((KerrTorus.torusX M a r θ : ℂ) + KerrTorus.torusY M a r θ * Complex.I) ∨ w = -((KerrTorus.torusX M a r θ : ℂ) - KerrTorus.torusY M a r θ * Complex.I) := by
  have hq := Real.sq_sqrt (neg_nonneg.2 hD.le)
  unfold KerrTorus.torusX KerrTorus.torusY
  set d := KerrTorus.drag M a r θ
  set A := KerrTorus.bigA M a r θ
  set s := KerrTorus.sig a r θ
  set q := √(-RH.HeckeHoles.kerrDelta M a r)
  have e : RH.HeckeHoles.kerrDelta M a r = -q ^ 2 := by linarith
  have hk : A * sin θ ^ 2 / s ≠ 0 := by positivity
  have h2 : s * RH.HeckeHoles.kerrDelta M a r / A = -(A * sin θ ^ 2 / s * (s * q / (A * sin θ)) ^ 2) := by rw [e]; field_simp
  have h3 : ((A * sin θ ^ 2 / s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [h2]
  have h4 : ((A * sin θ ^ 2 / s : ℝ) : ℂ) * (w - (d : ℂ)) ^ 2 - ((-(A * sin θ ^ 2 / s * (s * q / (A * sin θ)) ^ 2) : ℝ) : ℂ) = ((A * sin θ ^ 2 / s : ℝ) : ℂ) * ((w - (d : ℂ)) ^ 2 - (((s * q / (A * sin θ) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    rw [mul_pow, Complex.I_sq, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [h4, mul_eq_zero, or_iff_right h3, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · right; rw [Complex.ofReal_neg]; linear_combination h
    · left; rw [Complex.ofReal_neg]; linear_combination h
  · rintro (h | h)
    · right; rw [Complex.ofReal_neg] at h; linear_combination h
    · left; rw [Complex.ofReal_neg] at h; linear_combination h

/-! ## 3. What a flash is worth -/

theorem turning_iff (hD : 0 ≤ Del M a r) (E L : ℝ) : Turning M a r 0 E L ↔ E * (r ^ 2 + a ^ 2) - a * L = √(Del M a r) * (L - a * E) ∨ E * (r ^ 2 + a ^ 2) - a * L = -(√(Del M a r) * (L - a * E)) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, mul_pow, Real.sq_sqrt hD, Turning]; simp

/-- **The energy of a flash, for its spin, is the rate at which it is carried round.** -/
theorem flash_rate (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) (E L : ℝ) : Turning M a r 0 E L ↔ E = fwd M a r * L ∨ E = bwd M a r * L := by
  obtain ⟨d1, d2⟩ := dens (a := a) hM hr hD
  rw [turning_iff hD, fwd, bwd, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff d1.ne', eq_div_iff d2.ne']
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h

/-- **A flash that goes forward in time and owes energy is a backward one, inside `2M`.** Forward in time: `E (r² + a²) − a L > 0`. -/
theorem debt_runs_back (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) (ha : 0 < a) {E L : ℝ} (h : Turning M a r 0 E L) (hf : 0 < E * (r ^ 2 + a ^ 2) - a * L) (hE : E < 0) :
    r < 2 * M ∧ L < 0 ∧ E = bwd M a r * L := by
  have hs := Real.sqrt_nonneg (Del M a r)
  have e : E * r ^ 2 = (E * (r ^ 2 + a ^ 2) - a * L) + a * (L - a * E) := by ring
  have h1 : E * r ^ 2 < 0 := mul_neg_of_neg_of_pos hE (by positivity)
  have h2 : L - a * E < 0 := by
    by_contra hc; push Not at hc
    have := mul_nonneg ha.le hc; linarith
  have hL : L < 0 := by have := mul_neg_of_pos_of_neg ha hE; linarith
  have h3 : E = bwd M a r * L := by
    rcases (flash_rate hM hr hD E L).1 h with h3 | h3
    · exfalso
      rcases (turning_iff hD E L).1 h with h4 | h4
      · have := mul_nonpos_iff.2 (Or.inl ⟨hs, h2.le⟩)
        linarith
      · have d2 := (dens (a := a) hM hr hD).2
        have h5 : E = bwd M a r * L := by rw [bwd, div_mul_eq_mul_div, eq_div_iff d2.ne']; linear_combination h4
        have h6 : 0 < bwd M a r := by by_contra hc; push Not at hc; have := mul_nonneg_of_nonpos_of_nonpos hc hL.le; linarith
        have h7 : fwd M a r = bwd M a r := mul_right_cancel₀ hL.ne (h3.symm.trans h5)
        have h8 := open_eq (a := a) hM hr hD
        rw [h7, sub_self, zero_div] at h8
        have h9 : √(Del M a r) = 0 := by
          have d1 := (dens (a := a) hM hr hD).1
          have hq : (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Del M a r ≠ 0 := by rw [← den_mul hD]; exact (mul_pos d1 d2).ne'
          have := (div_eq_zero_iff.1 h8.symm).resolve_right hq
          exact (mul_eq_zero.1 this).resolve_left (by positivity)
        rw [h9, zero_mul, neg_zero] at h4
        linarith
    · exact h3
  have h6 : 0 < bwd M a r := by by_contra hc; push Not at hc; have := mul_nonneg_of_nonpos_of_nonpos hc hL.le; linarith
  exact ⟨(bwd_sign hM hr hD ha).2.2.1 h6, hL, h3⟩

/-- **Such a flash is there exactly inside `2M`.** -/
theorem debt_iff (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 < Del M a r) (ha : 0 < a) :
    (∃ E L : ℝ, Turning M a r 0 E L ∧ 0 < E * (r ^ 2 + a ^ 2) - a * L ∧ E < 0) ↔ r < 2 * M := by
  constructor
  · rintro ⟨E, L, h, hf, hE⟩
    exact (debt_runs_back hM hr hD.le ha h hf hE).1
  · intro h
    have hb := (bwd_sign hM hr hD.le ha).2.2.2 h
    have d2 := (dens (a := a) hM hr hD.le).2
    refine ⟨bwd M a r * -1, -1, (flash_rate hM hr hD.le _ _).2 (Or.inr rfl), ?_, by linarith⟩
    have e : bwd M a r * -1 * (r ^ 2 + a ^ 2) - a * -1 = √(Del M a r) * r ^ 2 / (r ^ 2 + a ^ 2 - a * √(Del M a r)) := by
      rw [eq_div_iff d2.ne', bwd]; field_simp; ring
    rw [e]
    have := Real.sqrt_pos.2 hD
    positivity

/-! ## 4. The wedge -/

/-- **The wedge is the shell**: from `2M` in to the horizon the rate of the backward flash goes from `0` to the hole's own, and outside the horizon it is never past it. -/
theorem wedge (hM : 0 < M) (ha : 0 < a) (h : a ≤ M) (hr : rp M a ≤ r) : bwd M a r ≤ omp M a ∧ (r ≤ 2 * M → 0 ≤ bwd M a r) ∧ bwd M a (2 * M) = 0 ∧ bwd M a (rp M a) = omp M a := by
  have h2 : a ^ 2 ≤ M ^ 2 := by nlinarith
  have hD0 : 0 ≤ RH.KerrComplexTime.D M a := Real.sqrt_nonneg _
  have hp : 0 < rp M a := by unfold rp; linarith
  have hr0 : 0 < r := hp.trans_le hr
  have hD : 0 ≤ Del M a r := by
    have h3 := Del_rp h2
    have e : Del M a r = Del M a (rp M a) + (r - rp M a) * (r + rp M a - 2 * M) := by unfold Del; ring
    rw [e, h3, zero_add]
    refine mul_nonneg (sub_nonneg.2 hr) ?_
    have : M ≤ rp M a := by unfold rp; linarith
    linarith
  have hD2 : 0 ≤ Del M a (2 * M) := by unfold Del; nlinarith [sq_nonneg a]
  have d2 := (dens (a := a) hM.le hr0 hD).2
  have hs := Real.sqrt_nonneg (Del M a r)
  refine ⟨?_, fun h4 => ?_, (bwd_sign hM.le (by linarith) hD2 ha).2.1.2 rfl, (rates_meet h2).2.1⟩
  · rw [bwd, omp, div_le_div_iff₀ d2 (by positivity)]
    nlinarith [mul_nonneg hs (sq_nonneg (rp M a)), mul_nonneg ha.le (sub_nonneg.2 (pow_le_pow_left₀ hp.le hr 2))]
  · rcases h4.lt_or_eq with h5 | h5
    · exact ((bwd_sign hM.le hr0 hD ha).2.2.2 h5).le
    · exact ((bwd_sign hM.le hr0 hD ha).2.1.2 h5).ge

/-- **The debt is paid in spin**: when the hole swallows a backward flash from any circle outside its horizon, its area does not shrink. -/
theorem debt_is_paid (hM : 0 < M) (ha : 0 < a) (h : a < M) (hr : rp M a ≤ r) {L : ℝ} (hL : L ≤ 0) :
    0 ≤ fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) (M, angMom M a) (bwd M a r * L, L) := by
  have hx : (M, angMom M a) ∈ subExtremal := (mem_subExtremal_iff hM).2 (by rw [abs_of_pos ha]; exact h)
  have hsp : spin (M, angMom M a) = a := by unfold spin angMom; field_simp
  rw [area_grows_iff hx, hsp]
  exact mul_le_mul_of_nonpos_right (wedge hM ha h.le hr).1 hL

/-! ## 5. The two hands of the ring -/

/-- The frequency of a wave that goes round at the rate `w` with the winding `m`: `m (φ − w t)` keeps its form. -/
def omegaOf (m w : ℝ) : ℝ := m * w

/-- **The hole splits the two hands**: with the winding `m`, forward and backward, the frequencies differ by `2m` times the drag; the forward one is the higher. At the horizon that is `2m Ω₊`, and without spin nothing. -/
theorem hands_split (m : ℝ) (h : a ^ 2 ≤ M ^ 2) : omegaOf m (fwd M a r) - omegaOf (-m) (bwd M a r) = 2 * m * drag M a r ∧
    omegaOf m (fwd M a (rp M a)) - omegaOf (-m) (bwd M a (rp M a)) = 2 * m * omp M a ∧ omegaOf m (fwd M 0 r) = omegaOf (-m) (bwd M 0 r) := by
  refine ⟨by unfold omegaOf drag; ring, by rw [(rates_meet h).1, (rates_meet h).2.1]; unfold omegaOf; ring, ?_⟩
  unfold omegaOf fwd bwd; simp; ring

/-- **Inside the shell the backward hand owes energy**: its frequency, seen from far off, is below nothing exactly there. -/
theorem backward_owes (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 ≤ Del M a r) (ha : 0 < a) {m : ℝ} (hm : 0 < m) : omegaOf (-m) (bwd M a r) < 0 ↔ r < 2 * M := by
  rw [← (bwd_sign hM hr hD ha).2.2, omegaOf, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hm]

/-- **The lowest pair of the ring with the flip is split by the drag itself**: its spins are `½` and `−½`. -/
theorem lowest_pair_split : omegaOf (RH.Hands.spinOf [0]) (fwd M a r) - omegaOf (-RH.Hands.spinOf [0]) (bwd M a r) = drag M a r := by
  have h : RH.Hands.spinOf [0] = 1 / 2 := by simp [RH.Hands.spinOf]
  rw [h]; unfold omegaOf drag; ring

/-- **And that is whole flips**: the energy `ħ · drag` is `h/2` times the number of half turns of the dragged space in a unit of time. -/
theorem split_is_flips (ħ : ℝ) (hM : 0 < M) (hr : 0 < r) (hD : 0 ≤ Del M a r) (ha : 0 < a) : 0 < drag M a r ∧ ħ * drag M a r = ħ * planckH / 2 * (1 / (π / drag M a r)) := by
  obtain ⟨d1, d2⟩ := dens (a := a) hM.le hr hD
  have h : 0 < drag M a r := by
    rw [drag_eq hM.le hr hD, ← den_mul hD]
    have := mul_pos d1 d2
    positivity
  refine ⟨h, ?_⟩
  unfold planckH
  field_simp

end RH.MirrorRing

end
