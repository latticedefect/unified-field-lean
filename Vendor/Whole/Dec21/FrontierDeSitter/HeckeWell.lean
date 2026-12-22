import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles
import Vendor.Whole.Dec14.FreyStitch.SpinCircle

/-!
# The volume potential of an M-theory vacuum is a Hecke factor

De Luca–Silverstein–Torroba (arXiv:2612.30255) stabilise the volume of a seven-dimensional space with a three-term
potential `A/ρ¹⁸ − B/ρ²¹ + C/ρ²⁴` (their eq. 4.19). At `x = ρ⁻³` it is `x⁶(A − Bx + Cx²)` (`radial_eq_pot`). Here the
potential is `pot n A B C x = xⁿ(A − Bx + Cx²)` for any `n ≥ 1`.

**The quadratic is the record's Hecke quadratic** at `λ = B`, `q = AC` (`pot_hecke`), so it has a hole, `RH.HeckeHoles`.

* A point is a local minimum exactly when it is the larger root of the slope quadratic (`isLocalMin_iff`), and a well
  exists exactly when `B > 0` and `4n(n + 2)AC < ((n + 1)B)²` (`exists_well_iff`).
* **The sign of the vacuum energy is the regime of the hole** (`vacuum_regime`): positive exactly when the hole has no
  real horizon, zero exactly when it is extremal, negative exactly when it has two horizons.
* A well of positive energy (`exists_deSitter_iff`) is the paper's window `1/4 < AC/B² < 49/192` at `n = 6`
  (`paper_window`). In the angle of the Hecke eigenvalue, `B = 2√(AC) cos θ`, it is `sin θ < 1/(n + 1)`
  (`deSitter_angle`), so `sin θ < 1/7` for the paper (`paper_angle`).
* The paper's first balance `A/L⁹ − 2√(AB)/L¹² + B/L¹⁵` (their eq. 1.1) is at the edge `λ = 2√q` for every `A`, `B`: its
  hole is extremal and its vacuum energy is zero (`first_balance`, `first_balance_extremal`). The tension of the planes is
  the cross term because the twist and the flux multiply to the charge (`tension_completes_square`).

**At a finite field.** `pot n 1 a q x = xⁿ(1 − ax + qx²)` is `xⁿ` times the local factor of trace `a` at `q`.

* For every elliptic curve over a finite field the energy is nowhere negative (`curve_energy_nonneg`), by Hasse's bound.
  The curve has a well of positive energy exactly when `a > 0`, `a² < 4q` and `n(n + 2)(4q − a²) < a²`
  (`curve_deSitter_iff`).
* The trivial eigenvalue `q + 1`, the photon, has a well of negative energy at every `q > 1` (`photon_antiDeSitter`).

Why it is here: it puts the radial modulus of a compactification on the same quadratic as the horizons of
`RH.HeckeHoles` and `RH.HorizonHecke`, with the vacuum energy read as the regime of the hole.
-/

set_option autoImplicit false

namespace RH.DeSitterWell

open Real Set RH.HeckeHoles

/-! ## 1. The potential and its two quadratics -/

/-- The three-term potential `xⁿ(A − Bx + Cx²)`. -/
def pot (n : ℕ) (A B C x : ℝ) : ℝ := x ^ n * (A - B * x + C * x ^ 2)

/-- The slope quadratic `nA − (n + 1)Bx + (n + 2)Cx²`: the derivative of the potential is `xⁿ⁻¹` times it. -/
def slope (n : ℕ) (A B C x : ℝ) : ℝ := n * A - (n + 1) * B * x + (n + 2) * C * x ^ 2

/-- The paper's radial potential (eq. 4.19) is `pot 6` at `x = ρ⁻³`. -/
theorem radial_eq_pot (A B C ρ : ℝ) :
    A / ρ ^ 18 - B / ρ ^ 21 + C / ρ ^ 24 = pot 6 A B C (ρ ^ 3)⁻¹ := by
  unfold pot
  ring

/-- **The potential is the Hecke quadratic** at `λ = B`, `q = AC`: `C · V = xⁿ((Cx)² − B(Cx) + AC)`. -/
theorem pot_hecke (n : ℕ) (A B C x : ℝ) :
    C * pot n A B C x = x ^ n * ((C * x) ^ 2 - B * (C * x) + A * C) := by
  unfold pot
  ring

/-- A derivative carried to an equal function and an equal value. -/
theorem deriv_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {d d' : E} {x : ℝ}
    (h : HasDerivAt g d x) (hf : ∀ t, f t = g t) (hd : d = d') : HasDerivAt f d' x := by
  rw [← hd, show f = g from funext hf]
  exact h

theorem hasDerivAt_pot {n : ℕ} (hn : 1 ≤ n) (A B C x : ℝ) :
    HasDerivAt (pot n A B C) (x ^ (n - 1) * slope n A B C x) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
    simpa using hasDerivAt_pow (m + 1) x
  have h2 : HasDerivAt (fun x : ℝ => A - B * x + C * x ^ 2) (0 - B * 1 + C * (2 * x)) x := by
    have := hasDerivAt_pow 2 x
    exact ((hasDerivAt_const x A).sub ((hasDerivAt_id x).const_mul B)).add
      ((by simpa using this : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x).const_mul C)
  refine deriv_of (h1.mul h2) (fun t => rfl) ?_
  unfold slope
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

theorem continuous_pot (n : ℕ) (A B C : ℝ) : Continuous (pot n A B C) := by
  unfold pot
  fun_prop

/-- Around a root `x` of the slope quadratic, `slope t = (t − x)(δ + (n + 2)C(t − x))` with `δ` its derivative at `x`. -/
theorem slope_factor {n : ℕ} {A B C x : ℝ} (h0 : slope n A B C x = 0) (t : ℝ) :
    slope n A B C t = (t - x) * ((2 * (n + 2) * C * x - (n + 1) * B) + (n + 2) * C * (t - x)) := by
  unfold slope at *
  linear_combination h0

/-! ## 2. Wells -/

/-- **The local minima**: `x > 0` is a local minimum of the potential exactly when it is the larger root of the slope
quadratic. -/
theorem isLocalMin_iff {n : ℕ} (hn : 1 ≤ n) {A B C x : ℝ} (hC : 0 < C) (hx : 0 < x) :
    IsLocalMin (pot n A B C) x ↔ slope n A B C x = 0 ∧ (n + 1) * B < 2 * (n + 2) * C * x := by
  have hn2 : (0 : ℝ) < (n + 2) * C := by positivity
  constructor
  · intro h
    have hd := h.hasDerivAt_eq_zero (hasDerivAt_pot hn A B C x)
    have h0 : slope n A B C x = 0 := (mul_eq_zero.1 hd).resolve_left (pow_ne_zero _ hx.ne')
    refine ⟨h0, ?_⟩
    by_contra hc
    push Not at hc
    -- to the left of `x` the potential is strictly increasing
    have hpos : ∀ t ∈ Ioo 0 x, 0 < deriv (pot n A B C) t := by
      intro t ht
      rw [(hasDerivAt_pot hn A B C t).deriv]
      refine mul_pos (pow_pos ht.1 _) ?_
      rw [slope_factor h0]
      refine mul_pos_of_neg_of_neg (by linarith [ht.2]) ?_
      nlinarith [mul_pos hn2 (sub_pos.2 ht.2)]
    have hmono : StrictMonoOn (pot n A B C) (Icc 0 x) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 x) (continuous_pot n A B C).continuousOn (by rwa [interior_Icc])
    have hev : ∀ᶠ t in nhds x, pot n A B C x ≤ pot n A B C t := h
    have hev2 : ∀ᶠ t in nhdsWithin x (Iio x), pot n A B C x ≤ pot n A B C t ∧ t ∈ Ioo 0 x :=
      (hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hx)
    obtain ⟨t, h1, h2⟩ := hev2.exists
    have := hmono ⟨h2.1.le, h2.2.le⟩ ⟨hx.le, le_rfl⟩ h2.2
    linarith
  · rintro ⟨h0, hδ⟩
    set δ := 2 * (n + 2) * C * x - (n + 1) * B with hδdef
    have hδ' : 0 < δ := by rw [hδdef]; linarith
    set a := max 0 (x - δ / ((n + 2) * C)) with ha
    have hax : a < x := max_lt hx (by linarith [div_pos hδ' hn2])
    refine isLocalMin_of_deriv_Ioo hax (lt_add_one x) (continuous_pot n A B C).continuousAt
      (fun t _ => (hasDerivAt_pot hn A B C t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hasDerivAt_pot hn A B C t).differentiableAt.differentiableWithinAt) ?_ ?_
    · intro t ht
      rw [(hasDerivAt_pot hn A B C t).deriv]
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
      have ht1 : x - δ / ((n + 2) * C) < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      have ht2 : 0 < δ + (n + 2) * C * (t - x) := by
        have : x - t < δ / ((n + 2) * C) := by linarith
        rw [lt_div_iff₀ hn2] at this
        linarith
      refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0.le _) ?_
      rw [slope_factor h0]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) ht2.le
    · intro t ht
      rw [(hasDerivAt_pot hn A B C t).deriv]
      have ht0 : 0 < t := hx.trans ht.1
      refine mul_nonneg (pow_nonneg ht0.le _) ?_
      rw [slope_factor h0]
      have : 0 ≤ (n + 2) * C * (t - x) := mul_nonneg hn2.le (by linarith [ht.1])
      exact mul_nonneg (by linarith [ht.1]) (by linarith)

/-- **When there is a well**: for `A, C > 0` the potential has a local minimum on `x > 0` exactly when `B > 0` and
`4n(n + 2)AC < ((n + 1)B)²`. -/
theorem exists_well_iff {n : ℕ} (hn : 1 ≤ n) {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    (∃ x > 0, IsLocalMin (pot n A B C) x) ↔ 0 < B ∧ 4 * (n * (n + 2)) * (A * C) < ((n + 1) * B) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨h0, hδ⟩ := (isLocalMin_iff hn hC hx).1 h
    unfold slope at h0
    have hB : 0 < B := by
      by_contra hc
      push Not at hc
      have h1 : 0 < n * A := mul_pos hn0 hA
      have h2 : 0 ≤ -((n + 1) * B * x) := by
        have : 0 ≤ (n + 1 : ℝ) * (-B) * x := by
          have := neg_nonneg.2 hc
          positivity
        linarith
      have h3 : 0 < (n + 2) * C * x ^ 2 := by positivity
      linarith
    refine ⟨hB, ?_⟩
    have hsq : 0 < (2 * (n + 2) * C * x - (n + 1) * B) ^ 2 := pow_pos (by linarith) 2
    have key : (2 * (n + 2) * C * x - (n + 1) * B) ^ 2 =
        ((n + 1) * B) ^ 2 - 4 * (n * (n + 2)) * (A * C) := by
      linear_combination (4 * (n + 2) * C) * h0
    linarith
  · rintro ⟨hB, h⟩
    set s := √(((n + 1) * B) ^ 2 - 4 * (n * (n + 2)) * (A * C)) with hs
    have hs0 : 0 < s := sqrt_pos.2 (by linarith)
    have hss : s ^ 2 = ((n + 1) * B) ^ 2 - 4 * (n * (n + 2)) * (A * C) := sq_sqrt (by linarith)
    have hd : (0 : ℝ) < 2 * (n + 2) * C := by positivity
    have hx : 0 < ((n + 1) * B + s) / (2 * (n + 2) * C) := by positivity
    have hxe : 2 * (n + 2) * C * (((n + 1) * B + s) / (2 * (n + 2) * C)) = (n + 1) * B + s := by
      field_simp
    refine ⟨_, hx, (isLocalMin_iff hn hC hx).2 ⟨?_, by rw [hxe]; linarith⟩⟩
    have h4 : (4 * (n + 2) * C) * slope n A B C (((n + 1) * B + s) / (2 * (n + 2) * C)) = 0 := by
      set y := ((n + 1) * B + s) / (2 * (n + 2) * C) with hy
      unfold slope
      have e : (2 * (n + 2) * C * y - (n + 1) * B) ^ 2 = s ^ 2 := by rw [hxe]; ring
      linear_combination e + hss
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)

/-- The local minimum is the paper's `x₊` (eq. 4.22): `((n + 1)B + √(((n + 1)B)² − 4n(n + 2)AC)) / (2(n + 2)C)`. -/
theorem isLocalMin_eq {n : ℕ} (hn : 1 ≤ n) {A B C x : ℝ} (hC : 0 < C) (hx : 0 < x) (h : IsLocalMin (pot n A B C) x) :
    x = ((n + 1) * B + √(((n + 1) * B) ^ 2 - 4 * (n * (n + 2)) * (A * C))) / (2 * (n + 2) * C) := by
  obtain ⟨h0, hδ⟩ := (isLocalMin_iff hn hC hx).1 h
  unfold slope at h0
  have key : ((n + 1) * B) ^ 2 - 4 * (n * (n + 2)) * (A * C) = (2 * (n + 2) * C * x - (n + 1) * B) ^ 2 := by
    linear_combination (-(4 * (n + 2) * C)) * h0
  rw [key, sqrt_sq (by linarith), eq_div_iff (by positivity)]
  ring

/-! ## 3. The energy of the well is the regime of the hole -/

/-- At a stationary point, `n · V = xⁿ⁺¹(B − 2Cx)`. -/
theorem pot_at_stationary {n : ℕ} {A B C x : ℝ} (h0 : slope n A B C x = 0) :
    n * pot n A B C x = x ^ (n + 1) * (B - 2 * C * x) := by
  unfold slope at h0
  unfold pot
  rw [pow_succ]
  linear_combination (x ^ n) * h0

/-- At a stationary point, `n(4AC − B²) = (B − 2Cx)(2(n + 2)Cx − nB)`. -/
theorem gap_at_stationary {n : ℕ} {A B C x : ℝ} (h0 : slope n A B C x = 0) :
    n * (4 * (A * C) - B ^ 2) = (B - 2 * C * x) * (2 * (n + 2) * C * x - n * B) := by
  unfold slope at h0
  linear_combination (4 * C) * h0

/-- At a well the energy and `4AC − B²` have the same sign. -/
theorem energy_sign {n : ℕ} (hn : 1 ≤ n) {A B C x : ℝ} (hA : 0 < A) (hC : 0 < C) (hx : 0 < x)
    (h : IsLocalMin (pot n A B C) x) :
    (0 < pot n A B C x ↔ B ^ 2 < 4 * (A * C)) ∧ (pot n A B C x = 0 ↔ B ^ 2 = 4 * (A * C)) ∧
      (pot n A B C x < 0 ↔ 4 * (A * C) < B ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB := ((exists_well_iff hn hA hC).1 ⟨x, hx, h⟩).1
  obtain ⟨h0, hδ⟩ := (isLocalMin_iff hn hC hx).1 h
  have hp := pot_at_stationary h0
  have hg := gap_at_stationary h0
  have hP : (0 : ℝ) < x ^ (n + 1) := pow_pos hx _
  have hQ : 0 < 2 * (n + 2) * C * x - n * B := by linarith
  set w := B - 2 * C * x with hw
  have e1 : 0 < pot n A B C x ↔ 0 < w := by
    rw [← mul_pos_iff_of_pos_left hn0, hp, mul_pos_iff_of_pos_left hP]
  have e2 : 0 < 4 * (A * C) - B ^ 2 ↔ 0 < w := by
    rw [← mul_pos_iff_of_pos_left hn0, hg, mul_pos_iff_of_pos_right hQ]
  have z1 : pot n A B C x = 0 ↔ w = 0 := by
    rw [← mul_right_inj' hn0.ne', mul_zero, hp, mul_eq_zero, or_iff_right hP.ne']
  have z2 : 4 * (A * C) - B ^ 2 = 0 ↔ w = 0 := by
    rw [← mul_right_inj' hn0.ne', mul_zero, hg, mul_eq_zero, or_iff_left hQ.ne']
  have pos : 0 < pot n A B C x ↔ B ^ 2 < 4 * (A * C) := by rw [e1, ← e2, sub_pos]
  have zero : pot n A B C x = 0 ↔ B ^ 2 = 4 * (A * C) := by
    rw [z1, ← z2, sub_eq_zero]
    exact eq_comm
  refine ⟨pos, zero, ?_⟩
  constructor
  · intro hneg
    rcases lt_trichotomy (B ^ 2) (4 * (A * C)) with h1 | h1 | h1
    · linarith [pos.2 h1]
    · linarith [zero.2 h1]
    · exact h1
  · intro h1
    rcases lt_trichotomy (pot n A B C x) 0 with h2 | h2 | h2
    · exact h2
    · linarith [zero.1 h2]
    · linarith [pos.1 h2]

/-- **The sign of the vacuum energy is the regime of the hole.** At a well of `xⁿ(A − Bx + Cx²)`, on the hole of the
Hecke eigenvalue `B` at `q = AC`: the energy is positive exactly when the hole has no real horizon, zero exactly when the
hole is extremal, and negative exactly when the hole has two distinct horizons. -/
theorem vacuum_regime {n : ℕ} (hn : 1 ≤ n) {A B C x : ℝ} (hA : 0 < A) (hC : 0 < C) (hx : 0 < x)
    (h : IsLocalMin (pot n A B C) x) :
    (0 < pot n A B C x ↔ ∀ r : ℝ, kerrDelta (B / 4) (√(A * C) / 2) r ≠ 0) ∧
      (pot n A B C x = 0 ↔ ∃ r₀ : ℝ, ∀ r, kerrDelta (B / 4) (√(A * C) / 2) r = (r - r₀) ^ 2) ∧
      (pot n A B C x < 0 ↔
        ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (B / 4) (√(A * C) / 2) r₁ = 0 ∧ kerrDelta (B / 4) (√(A * C) / 2) r₂ = 0) := by
  have hq : 0 ≤ A * C := (mul_pos hA hC).le
  rw [hole_no_horizon_iff hq, hole_extremal_iff hq, hole_two_horizons_iff hq]
  exact energy_sign hn hA hC hx h

/-- The energy is positive at every `x > 0` exactly when the hole has no real horizon, for `A, B, C > 0`. -/
theorem positive_everywhere_iff (n : ℕ) {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (∀ x > 0, 0 < pot n A B C x) ↔ ∀ r : ℝ, kerrDelta (B / 4) (√(A * C) / 2) r ≠ 0 := by
  rw [hole_no_horizon_iff (mul_pos hA hC).le]
  constructor
  · intro h
    have hx : 0 < B / (2 * C) := by positivity
    have h1 := mul_pos hC (h _ hx)
    rw [pot_hecke, mul_pos_iff_of_pos_left (pow_pos hx n), show C * (B / (2 * C)) = B / 2 by field_simp] at h1
    nlinarith
  · intro h x hx
    have h1 : 0 < C * pot n A B C x := by
      rw [pot_hecke]
      refine mul_pos (pow_pos hx n) ?_
      nlinarith [sq_nonneg (2 * (C * x) - B)]
    exact (mul_pos_iff_of_pos_left hC).1 h1

/-! ## 4. The window of positive wells -/

/-- **A well of positive energy** exists exactly when `B > 0`, `4n(n + 2)AC < ((n + 1)B)²` and `B² < 4AC`. -/
theorem exists_deSitter_iff {n : ℕ} (hn : 1 ≤ n) {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    (∃ x > 0, IsLocalMin (pot n A B C) x ∧ 0 < pot n A B C x) ↔
      0 < B ∧ 4 * (n * (n + 2)) * (A * C) < ((n + 1) * B) ^ 2 ∧ B ^ 2 < 4 * (A * C) := by
  constructor
  · rintro ⟨x, hx, h, hp⟩
    obtain ⟨h1, h2⟩ := (exists_well_iff hn hA hC).1 ⟨x, hx, h⟩
    exact ⟨h1, h2, (energy_sign hn hA hC hx h).1.1 hp⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x, hx, h⟩ := (exists_well_iff hn hA hC).2 ⟨h1, h2⟩
    exact ⟨x, hx, h, (energy_sign hn hA hC hx h).1.2 h3⟩

/-- **The paper's window** (eq. 4.23): for `A, B, C > 0` the radial potential has a well of positive energy exactly when
`1/4 < AC/B² < 49/192`. -/
theorem paper_window {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (∃ x > 0, IsLocalMin (pot 6 A B C) x ∧ 0 < pot 6 A B C x) ↔
      1 / 4 < A * C / B ^ 2 ∧ A * C / B ^ 2 < 49 / 192 := by
  have hB2 : 0 < B ^ 2 := by positivity
  rw [exists_deSitter_iff (by norm_num) hA hC, lt_div_iff₀ hB2, div_lt_iff₀ hB2]
  push_cast
  constructor
  · rintro ⟨-, h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨hB, ?_, ?_⟩ <;> nlinarith

/-- **The window is an angle.** Write the middle coefficient as a Hecke eigenvalue, `B = 2√(AC) cos θ` with
`0 < θ < π/2`. The potential has a well of positive energy exactly when `sin θ < 1/(n + 1)`. -/
theorem deSitter_angle {n : ℕ} (hn : 1 ≤ n) {A C θ : ℝ} (hA : 0 < A) (hC : 0 < C) (h0 : 0 < θ) (h1 : θ < π / 2) :
    (∃ x > 0, IsLocalMin (pot n A (2 * √(A * C) * cos θ) C) x ∧ 0 < pot n A (2 * √(A * C) * cos θ) C x) ↔
      sin θ < 1 / (n + 1) := by
  have hq : 0 < A * C := mul_pos hA hC
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hB : 0 < 2 * √(A * C) * cos θ := by positivity
  have hB2 : (2 * √(A * C) * cos θ) ^ 2 = 4 * (A * C) * (1 - sin θ ^ 2) := by
    rw [mul_pow, mul_pow, sq_sqrt hq.le, cos_sq']
    ring
  rw [exists_deSitter_iff hn hA hC, lt_div_iff₀ hn1, mul_pow, hB2]
  constructor
  · rintro ⟨-, h2, -⟩
    have h3 : (A * C) * ((sin θ * (n + 1)) ^ 2) < (A * C) * 1 := by nlinarith
    have h4 : (sin θ * (n + 1)) ^ 2 < 1 := (mul_lt_mul_iff_right₀ hq).1 h3
    exact (sq_lt_one_iff₀ (by positivity)).1 h4
  · intro h2
    have h4 : (sin θ * (n + 1)) ^ 2 < 1 := (sq_lt_one_iff₀ (by positivity)).2 h2
    refine ⟨hB, ?_, ?_⟩
    · nlinarith [mul_lt_mul_of_pos_left h4 hq]
    · nlinarith [mul_pos hq (pow_pos hs 2)]

/-- The paper's window as an angle: `sin θ < 1/7`. -/
theorem paper_angle {A C θ : ℝ} (hA : 0 < A) (hC : 0 < C) (h0 : 0 < θ) (h1 : θ < π / 2) :
    (∃ x > 0, IsLocalMin (pot 6 A (2 * √(A * C) * cos θ) C) x ∧ 0 < pot 6 A (2 * √(A * C) * cos θ) C x) ↔
      sin θ < 1 / 7 := by
  rw [deSitter_angle (by norm_num) hA hC h0 h1]
  norm_num

/-! ## 5. The first balance sits on the edge -/

/-- The paper's first balance (eq. 1.1) is `pot 3` at `x = L⁻³` with middle coefficient `2√(AB)`, and it is a square. -/
theorem first_balance {A B L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : L ≠ 0) :
    A / L ^ 9 - 2 * √(A * B) / L ^ 12 + B / L ^ 15 = pot 3 A (2 * √(A * B)) B (L ^ 3)⁻¹ ∧
      A / L ^ 9 - 2 * √(A * B) / L ^ 12 + B / L ^ 15 = 1 / L ^ 7 * (√A / L - √B / L ^ 4) ^ 2 := by
  constructor
  · unfold pot
    rw [show L ^ 9 = (L ^ 3) ^ 3 by ring, show L ^ 12 = (L ^ 3) ^ 4 by ring, show L ^ 15 = (L ^ 3) ^ 5 by ring]
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  · have ha := sq_sqrt hA
    have hb := sq_sqrt hB
    rw [sqrt_mul hA]
    field_simp
    linear_combination (-(L ^ 6)) * ha - hb

/-- **The first balance is extremal**: for every `A, B > 0` its hole has one double horizon, and its energy vanishes
exactly at `x = √A/√B`, that is `L³ = √(B/A)`. -/
theorem first_balance_extremal {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∃ r₀ : ℝ, ∀ r, kerrDelta (2 * √(A * B) / 4) (√(A * B) / 2) r = (r - r₀) ^ 2) ∧
      ∀ x > 0, 0 ≤ pot 3 A (2 * √(A * B)) B x ∧ (pot 3 A (2 * √(A * B)) B x = 0 ↔ x = √A / √B) := by
  refine ⟨⟨_, edge_extremal (A * B)⟩, fun x hx => ?_⟩
  have ha := sq_sqrt hA.le
  have hb := sq_sqrt hB.le
  have hsb : 0 < √B := sqrt_pos.2 hB
  have e : pot 3 A (2 * √(A * B)) B x = x ^ 3 * (√A - √B * x) ^ 2 := by
    unfold pot
    rw [sqrt_mul hA.le]
    linear_combination (-(x ^ 3)) * ha - (x ^ 5) * hb
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [mul_eq_zero, or_iff_right (pow_pos hx 3).ne', pow_eq_zero_iff two_ne_zero, eq_div_iff hsb.ne']
  constructor <;> intro h <;> linarith

/-- **The tension is the cross term** (eqs. 3.9, 3.10). With curvature scale `a = NF/(XY)` and flux density
`ℓ = −q c₀/(UVFZ)`, the tension density of planes of total charge `q N c₀` is `−aℓ/2`, so curvature, flux and tension add
to `(a − ℓ)²/4`: the fibre length `F` cancels from `aℓ`, for every twist `N` and flux number `c₀`. -/
theorem tension_completes_square {X Y U V F Z : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0) (hF : F ≠ 0)
    (hZ : Z ≠ 0) (N c₀ q : ℝ) :
    (N * F / (X * Y)) ^ 2 / 4 + (-(q * c₀) / (U * V * F * Z)) ^ 2 / 4 + q * N * c₀ / (2 * (X * Y * U * V * Z)) =
      (N * F / (X * Y) - -(q * c₀) / (U * V * F * Z)) ^ 2 / 4 := by
  field_simp
  ring

/-- The shape of the two long lengths (eq. 1.7): with `n₁ = n₂ = 2/3`, the wall and first-flux energies balance the
second flux exactly when `X²/Y² = 6W²Z/q + U²/V²`. -/
theorem shape_ratio {X Y U V W Z q : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0) (hZ : Z ≠ 0)
    (hq : q ≠ 0) :
    2 * q / (3 * Z * (X * U) ^ 2) + (q * (2 / 3) / (X * V * W * Z)) ^ 2 / 4 = (q * (2 / 3) / (Y * U * W * Z)) ^ 2 / 4 ↔
      X ^ 2 / Y ^ 2 = 6 * W ^ 2 * Z / q + U ^ 2 / V ^ 2 := by
  have h : (q * (2 / 3) / (Y * U * W * Z)) ^ 2 / 4 -
      (2 * q / (3 * Z * (X * U) ^ 2) + (q * (2 / 3) / (X * V * W * Z)) ^ 2 / 4) =
      (q ^ 2 / (9 * (X * U * W * Z) ^ 2)) * (X ^ 2 / Y ^ 2 - (6 * W ^ 2 * Z / q + U ^ 2 / V ^ 2)) := by
    field_simp
    ring
  have hk : q ^ 2 / (9 * (X * U * W * Z) ^ 2) ≠ 0 := by positivity
  constructor
  · intro e
    rw [e, sub_self, eq_comm, mul_eq_zero, or_iff_right hk] at h
    linarith
  · intro e
    rw [e, sub_self, mul_zero] at h
    linarith

/-! ## 6. At a finite field -/

section Curve

variable {k : Type} [Field k] [Finite k] (W : WeierstrassCurve k) [W.IsElliptic]

/-- **No elliptic curve has negative energy**: for every elliptic curve over a finite field of `q` elements with trace of
Frobenius `a`, the potential `xⁿ(1 − ax + qx²)`, `xⁿ` times the curve's local factor, is nonnegative at every `x > 0`. -/
theorem curve_energy_nonneg (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ pot n 1 (W.traceOfFrobenius : ℝ) (Nat.card k : ℝ) x := by
  have hH : (W.traceOfFrobenius : ℝ) ^ 2 ≤ 4 * (Nat.card k : ℝ) := by exact_mod_cast RH.FreyStitch.hasse_bound W
  have hq : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos
  have h1 : 0 ≤ (Nat.card k : ℝ) * pot n 1 (W.traceOfFrobenius : ℝ) (Nat.card k : ℝ) x := by
    rw [pot_hecke]
    refine mul_nonneg (pow_pos hx n).le ?_
    nlinarith [sq_nonneg (2 * ((Nat.card k : ℝ) * x) - (W.traceOfFrobenius : ℝ))]
  exact (mul_nonneg_iff_of_pos_left hq).1 h1

omit [W.IsElliptic] in
/-- **Which curves have a well of positive energy**: exactly those with `a > 0`, `a² < 4q` and `n(n + 2)(4q − a²) < a²`,
where `a² − 4q` is the discriminant of the Frobenius polynomial. -/
theorem curve_deSitter_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ x > 0, IsLocalMin (pot n 1 (W.traceOfFrobenius : ℝ) (Nat.card k : ℝ)) x ∧
        0 < pot n 1 (W.traceOfFrobenius : ℝ) (Nat.card k : ℝ) x) ↔
      0 < W.traceOfFrobenius ∧ W.traceOfFrobenius ^ 2 < 4 * (Nat.card k : ℤ) ∧
        n * (n + 2) * (4 * (Nat.card k : ℤ) - W.traceOfFrobenius ^ 2) < W.traceOfFrobenius ^ 2 := by
  have hq : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos
  rw [exists_deSitter_iff hn one_pos hq, one_mul]
  have e1 : (0 : ℝ) < (W.traceOfFrobenius : ℝ) ↔ 0 < W.traceOfFrobenius := by exact_mod_cast Iff.rfl
  have e2 : (W.traceOfFrobenius : ℝ) ^ 2 < 4 * (Nat.card k : ℝ) ↔ W.traceOfFrobenius ^ 2 < 4 * (Nat.card k : ℤ) := by
    exact_mod_cast Iff.rfl
  have e3 : 4 * ((n : ℝ) * (n + 2)) * (Nat.card k : ℝ) < ((n + 1) * (W.traceOfFrobenius : ℝ)) ^ 2 ↔
      n * (n + 2) * (4 * (Nat.card k : ℤ) - W.traceOfFrobenius ^ 2) < W.traceOfFrobenius ^ 2 := by
    rw [← @Int.cast_lt ℝ]
    push_cast
    constructor <;> intro h <;> nlinarith
  rw [e1, e2, e3]
  tauto

end Curve

/-- **The photon has a well of negative energy**: at the trivial eigenvalue `q + 1`, `q > 1`, the potential
`xⁿ(1 − x)(1 − qx)` has a local minimum on `x > 0` with negative energy, for every `n ≥ 1`. -/
theorem photon_antiDeSitter {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 < q) :
    (∀ x, pot n 1 (q + 1) q x = x ^ n * ((1 - x) * (1 - q * x))) ∧
      ∃ x > 0, IsLocalMin (pot n 1 (q + 1) q) x ∧ pot n 1 (q + 1) q x < 0 := by
  have hq0 : 0 < q := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hgap : 4 * (1 * q) < (q + 1) ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.2 hq)]
  refine ⟨fun x => by unfold pot; ring, ?_⟩
  have hwell : 4 * ((n : ℝ) * (n + 2)) * (1 * q) < ((n + 1) * (q + 1)) ^ 2 := by
    have h1 : (n : ℝ) * (n + 2) * (4 * (1 * q)) < n * (n + 2) * (q + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hgap (by positivity)
    nlinarith [sq_nonneg (q + 1)]
  obtain ⟨x, hx, h⟩ := (exists_well_iff (n := n) (B := q + 1) hn one_pos hq0).2 ⟨by linarith, hwell⟩
  exact ⟨x, hx, h, (energy_sign hn one_pos hq0 hx h).2.2.2 hgap⟩

/-- The first prime with a trace in the paper's window: at `p = 43`, `a = 13` (discriminant `−3`) the potential
`x⁶(1 − 13x + 43x²)` has a well of positive energy; at `p = 31`, `a = 11`, also of discriminant `−3`, it has no well. -/
theorem window_at_43 :
    (∃ x > 0, IsLocalMin (pot 6 1 13 43) x ∧ 0 < pot 6 1 13 43 x) ∧ ¬∃ x > 0, IsLocalMin (pot 6 1 11 31) x := by
  constructor
  · rw [exists_deSitter_iff (by norm_num) one_pos (by norm_num)]
    norm_num
  · rw [exists_well_iff (by norm_num) one_pos (by norm_num)]
    norm_num

end RH.DeSitterWell
