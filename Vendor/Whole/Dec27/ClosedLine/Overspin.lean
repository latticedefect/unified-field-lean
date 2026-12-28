import Vendor.Whole.Dec27.ClosedLine.Running
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles

/-!
# A glueball is past extremal: the vacuum has a horizon, one link is extremal, and every closed orbit overspins

Tom, 2026-12-27: "what if glueballs is overspeeding of the extrmeal".

The tree had the hole of a Hecke eigenvalue `λ` at `q`, `M = λ/4`, `a = √q/2` (`RH.HeckeHoles`): two horizons for `λ > 2√q`, one at `λ = 2√q`, none for `|λ| < 2√q`. It had the photon `λ = q + 1` with the horizons `q/2` and `1/2` (`photon_hole`). And it had the orbits: one step multiplies a state of the glue by a number `μ`, 1 for the vacuum and at most `ĉ₁⁴` for everything above it (`RH.PrimeOrbits.first_orbit`), with `ĉ₁ = 2√q/(q + 1)` at the bridge coupling of `q` (`cHat_bridge`). Hecke's operator divided by its value on the constants multiplies by `λ/(q + 1)`. So a state is the hole of `λ = (q + 1) μ`.

* `exists_hole`: every coupling is the bridge coupling of some `q > 1`.
* `vacuum_horizons`, **`link_extremal`**, **`over_iff`**: the vacuum has two horizons; `μ = ĉ₁`, one link, is exactly extremal; below it there is no horizon.
* **`glue_overspins`**: at every coupling, in every volume `L ≥ 4`, every gauge invariant state above the vacuum is past extremal, `|M| ≤ ĉ₁³ a`; `lightest_overspin`: the plaquette has equality. No gauge invariant state is extremal: a single link has ends.
* `twist_overspins`: a state that is odd under the centre flip has `|M| ≤ ĉ₁^(L-1) a`.
* **`overspin`**, **`heavier_iff`**: a state of mass `m` has `a/M = e^{m - σ}`, `σ` the tension of one link. It is past extremal exactly when it is heavier than one link of string.
* `orbit_horizon`: the horizons of an orbit are `√q e^{±iθ}/2` with `cos θ = ĉ₁^(n-1)`, on the circle `|r| = a`. The vacuum's two are stretched by `√q` from that circle, an orbit's are turned along it.
* **`gap_iff_over`**: a set of step values has a gap below 1 exactly when there is one `q > 1` at which they are all past extremal.
* `mass_is_overspeed`: with a mass `M x` and a tension `K x²` at the lattice spacing `x`, `log (a/M) / x → M`. In the continuum the mass is the rate at which the state is past extremal.

**Triviality check.** That one link is extremal is how `couplingStar` is defined: it is where `ĉ₁` is the ratio of the edge `2√q` to the photon `q + 1`. `over_iff`, `overspin` and `gap_iff_over` are changes of variable; the last says what a gap is, it does not give one. What is not put in is `glue_overspins`: that nothing gauge invariant lies between the vacuum and `ĉ₁⁴`, in any volume. That is `first_orbit`.

**What `a` is.** The spin of the hole of `q`, `√q/2`, the same for every state. It is not the angular momentum `J` of the glueball: the plaquette summed over its directions has `J = 0` and is as far past extremal as any other.

**How it gets there.** Not by spinning up a hole. `RH.GravityLaw.Greybody.extremal_step_nonneg` and `RH.ColeyProblems.no_overspin`: a wave thrown at an extremal hole never takes it past. The orbit has no horizon from the start.

**What is not here.** The spatial plaquettes: they are in `FullStep.lean`. For the whole step the statement is `gap_iff_over` with one `q` for all volumes, and that is the mass gap (`uniformGap_iff_past` there).
-/

set_option autoImplicit false

-- An import of `HeckeHoles` makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ClosedLine.Overspin

open Real Filter Topology MeasureTheory YMCentre.Toy2D StatementsV3 RH.PrimeOrbits RH.PatchGap RH.WilsonLoops RH.ClassGaugeBridge RH.HeckeHoles RH.ClosedLine

/-- The mass of the hole of a state that one step multiplies by `μ`. The vacuum, `μ = 1`, is the photon `λ = q + 1`. -/
def holeMass (q μ : ℝ) : ℝ := (q + 1) * μ / 4

variable {q : ℝ}

/-! ### Every coupling has its hole -/

theorem exists_q {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : ∃ q, 1 < q ∧ 2 * √q / (q + 1) = c := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith)
  have hs0 := Real.sqrt_nonneg (1 - c ^ 2)
  set s := √(1 - c ^ 2) with hsdef
  have hx : 1 < (1 + s) / c := by rw [lt_div_iff₀ h0]; linarith
  have hx0 : 0 < (1 + s) / c := by linarith
  refine ⟨((1 + s) / c) ^ 2, by nlinarith, ?_⟩
  rw [Real.sqrt_sq hx0.le, div_eq_iff (by positivity)]
  field_simp
  linear_combination -hs

/-- **Every coupling is the bridge coupling of some `q > 1`.** -/
theorem exists_hole {β : ℝ} (hβ : 0 < β) : ∃ q, 1 < q ∧ 2 * couplingStar q = β := by
  obtain ⟨q, hq, h⟩ := exists_q (r1_pos (half_pos hβ)) (r1_lt_one (β / 2))
  refine ⟨q, hq, ?_⟩
  have ht : tension 1 (β / 2) = log ((q + 1) / (2 * √q)) := by
    show -log (r1 (β / 2)) = _
    rw [← h, ← log_inv, inv_div]
  rw [← eff_hole hq, ← ht]
  exact eff_unique hβ rfl (tension_pos hβ)

/-- The weight of a link times the mass of the vacuum's hole is its spin. -/
theorem link_mass (hq : 1 < q) : (q + 1) * cHat (2 * couplingStar q) 1 = 2 * √q := by
  rw [cHat_bridge hq]
  have : q + 1 ≠ 0 := by linarith
  field_simp; ring

/-! ### Three kinds of state -/

/-- **The vacuum has two horizons**, `q/2` and `1/2`. -/
theorem vacuum_horizons (hq : 1 < q) : kerrDelta (holeMass q 1) (√q / 2) (q / 2) = 0 ∧ kerrDelta (holeMass q 1) (√q / 2) (1 / 2) = 0 := by
  rw [holeMass, mul_one]
  exact ⟨(photon_hole (by linarith)).1, (photon_hole (by linarith)).2.1⟩

/-- **One link is extremal.** -/
theorem link_extremal (hq : 1 < q) (r : ℝ) : kerrDelta (holeMass q (cHat (2 * couplingStar q) 1)) (√q / 2) r = (r - √q / 2) ^ 2 := by
  rw [holeMass, link_mass hq, edge_extremal]

/-- **Below one link there is no horizon.** -/
theorem over_iff (hq : 1 < q) (μ : ℝ) : (∀ r : ℝ, kerrDelta (holeMass q μ) (√q / 2) r ≠ 0) ↔ |μ| < cHat (2 * couplingStar q) 1 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q + 1 := by linarith
  have hs := Real.sq_sqrt hq0.le
  rw [show holeMass q μ = ((q + 1) * μ) / 4 from rfl, hole_no_horizon_iff hq0.le, show 4 * q = (2 * √q) ^ 2 by rw [mul_pow, hs]; norm_num, sq_lt_sq, abs_mul, abs_of_pos hq1,
    abs_of_nonneg (by positivity : 0 ≤ 2 * √q), ← link_mass hq, mul_lt_mul_iff_right₀ hq1]

/-- **How far past**: a state of mass `m` has `a = e^{m - σ} M`. -/
theorem overspin (hq : 1 < q) (m : ℝ) : √q / 2 = exp (m - tension 1 (couplingStar q)) * holeMass q (exp (-m)) := by
  have h := link_mass hq
  have hc := cHat_eq_exp_tension (two_couplingStar_pos hq)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hc
  have e : exp (m - tension 1 (couplingStar q)) * exp (-m) = cHat (2 * couplingStar q) 1 := by rw [hc, ← exp_add]; congr 1; ring
  rw [holeMass]
  linear_combination (-(1 : ℝ) / 4) * h + (-(q + 1) / 4) * e

/-- **Past extremal is heavier than one link of string.** -/
theorem heavier_iff (hq : 1 < q) (m : ℝ) : (∀ r : ℝ, kerrDelta (holeMass q (exp (-m))) (√q / 2) r ≠ 0) ↔ tension 1 (couplingStar q) < m := by
  have hc := cHat_eq_exp_tension (two_couplingStar_pos hq)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hc
  rw [over_iff hq, abs_of_pos (exp_pos _), hc, exp_lt_exp, neg_lt_neg_iff]

/-- What falls at least as fast as `n + 1` links has `|M| ≤ ĉ₁ⁿ a`. -/
theorem over_of_le (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (h : |μ| ≤ cHat (2 * couplingStar q) 1 ^ (n + 1)) :
    (∀ r : ℝ, kerrDelta (holeMass q μ) (√q / 2) r ≠ 0) ∧ |holeMass q μ| ≤ cHat (2 * couplingStar q) 1 ^ n * (√q / 2) := by
  have hb := two_couplingStar_pos hq
  have hq1 : 0 < q + 1 := by linarith
  have h0 := cHat_pos hb 1
  have h1 := RH.TwoDTransfer.cHat_one_lt_one hb
  refine ⟨(over_iff hq μ).2 (h.trans_lt ?_), ?_⟩
  · rw [pow_succ]
    exact mul_lt_of_lt_one_left h0 (pow_lt_one₀ h0.le h1 (by omega))
  · have e := link_mass hq
    rw [holeMass, abs_div, abs_mul, abs_of_pos hq1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc (q + 1) * |μ| / 4 ≤ (q + 1) * cHat (2 * couplingStar q) 1 ^ (n + 1) / 4 := by gcongr
      _ = cHat (2 * couplingStar q) 1 ^ n * (√q / 2) := by rw [pow_succ]; linear_combination (cHat (2 * couplingStar q) 1 ^ n / 4) * e

/-! ### The glue -/

variable {L : ℕ} [NeZero L]

/-- What a step takes from the square of a state bounds its value on that state. -/
theorem abs_le_of_nrm {f : C(Lk L → SUN 2, ℝ)} (hf : 0 < nrm (sunHaar 2) f) {β μ u : ℝ} (hu : 0 ≤ u) (he : steps (sunHaar 2) (wt β) Finset.univ.toList f = μ • f)
    (h : nrm (sunHaar 2) (steps (sunHaar 2) (wt β) Finset.univ.toList f) ≤ u ^ 2 * nrm (sunHaar 2) f) : |μ| ≤ u := by
  rw [he, nrm_smul] at h
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_right h hf) hu

/-- **Every state of the glue above the vacuum is past extremal**, at every coupling and in every volume, by at least the factor `ĉ₁⁻³`. -/
theorem glue_overspins (hL : 4 ≤ L) {β : ℝ} (hβ : 0 < β) :
    ∃ q, 1 < q ∧ 2 * couplingStar q = β ∧ ∀ f : C(Lk L → SUN 2, ℝ), GaugeInv f → ∫ z, f z ∂pr (sunHaar 2) (Lk L) = 0 → 0 < nrm (sunHaar 2) f →
      ∀ μ : ℝ, steps (sunHaar 2) (wt β) Finset.univ.toList f = μ • f → (∀ r : ℝ, kerrDelta (holeMass q μ) (√q / 2) r ≠ 0) ∧ |holeMass q μ| ≤ cHat β 1 ^ 3 * (√q / 2) := by
  obtain ⟨q, hq, rfl⟩ := exists_hole hβ
  refine ⟨q, hq, rfl, fun f hg h0 hf μ he => over_of_le hq (n := 3) (by norm_num) ?_⟩
  have h := (first_orbit hL hβ).2.1 f hg h0
  rw [exp_orbitMass hβ] at h
  exact abs_le_of_nrm hf (pow_nonneg (cHat_pos hβ 1).le 4) he h

/-- **The lightest is past extremal by `ĉ₁⁻³`**, `e^{3/4}` of its mass. -/
theorem lightest_overspin (hq : 1 < q) : √q / 2 = exp (3 / 4 * orbitMass (2 * couplingStar q)) * holeMass q (exp (-orbitMass (2 * couplingStar q))) := by
  have h := overspin hq (orbitMass (2 * couplingStar q))
  have e := orbitMass_eq_tension (two_couplingStar_pos hq)
  rw [mul_div_cancel_left₀ _ two_ne_zero] at e
  rw [show 3 / 4 * orbitMass (2 * couplingStar q) = orbitMass (2 * couplingStar q) - tension 1 (couplingStar q) by linear_combination (-(1 : ℝ) / 4) * e]
  exact h

/-- **With a unit of flux** the state is past extremal by at least `ĉ₁^(1-L)`: more with every layer. -/
theorem twist_overspins (hL : 2 ≤ L) (hq : 1 < q) {f : C(Lk L → SUN 2, ℝ)} (hg : GaugeInv f) (ho : ∀ z, f (flip RH.OneBox.negOne z) = -1 * f z) (hf : 0 < nrm (sunHaar 2) f)
    {μ : ℝ} (he : steps (sunHaar 2) (wt (2 * couplingStar q)) Finset.univ.toList f = μ • f) :
    (∀ r : ℝ, kerrDelta (holeMass q μ) (√q / 2) r ≠ 0) ∧ |holeMass q μ| ≤ cHat (2 * couplingStar q) 1 ^ (L - 1) * (√q / 2) := by
  have hb := two_couplingStar_pos hq
  refine over_of_le hq (n := L - 1) (by omega) ?_
  rw [Nat.sub_add_cancel (by omega)]
  exact abs_le_of_nrm hf (pow_nonneg (cHat_pos hb 1).le L) he ((first_twist hb).1 f hg ho)

/-! ### Where its horizons are -/

/-- **The horizons of an orbit of `n + 1` links are turned, not stretched**: `√q e^{iθ}/2`, `cos θ = ĉ₁ⁿ`, on the circle `|r| = a`. -/
theorem orbit_horizon (hq : 1 < q) (n : ℕ) :
    ((√q : ℂ) * Complex.exp (arccos (cHat (2 * couplingStar q) 1 ^ n) * Complex.I) / 2) ^ 2 -
        2 * ((holeMass q (cHat (2 * couplingStar q) 1 ^ (n + 1)) : ℝ) : ℂ) * ((√q : ℂ) * Complex.exp (arccos (cHat (2 * couplingStar q) 1 ^ n) * Complex.I) / 2) + ((√q / 2 : ℝ) : ℂ) ^ 2 = 0 ∧
      ‖(√q : ℂ) * Complex.exp (arccos (cHat (2 * couplingStar q) 1 ^ n) * Complex.I) / 2‖ = √q / 2 := by
  have hb := two_couplingStar_pos hq
  have h0 := pow_nonneg (cHat_pos hb 1).le n
  have h1 := pow_le_one₀ (n := n) (cHat_pos hb 1).le (RH.TwoDTransfer.cHat_one_lt_one hb).le
  have h := tempered_horizon (q := q) (by linarith) (arccos_nonneg (cHat (2 * couplingStar q) 1 ^ n)) (arccos_le_pi _)
  have e : holeMass q (cHat (2 * couplingStar q) 1 ^ (n + 1)) = 2 * √q * cos (arccos (cHat (2 * couplingStar q) 1 ^ n)) / 4 := by
    rw [cos_arccos (by linarith) h1, holeMass, pow_succ]
    linear_combination (cHat (2 * couplingStar q) 1 ^ n / 4) * link_mass hq
  rw [e]; exact h

/-! ### What a gap is -/

/-- **A gap is one `q > 1` that everything above the vacuum overspins.** -/
theorem gap_iff_over {S : Set ℝ} (hS : ∀ μ ∈ S, 0 ≤ μ) : (∃ m, 0 < m ∧ ∀ μ ∈ S, μ ≤ exp (-m)) ↔ ∃ q, 1 < q ∧ ∀ μ ∈ S, ∀ r : ℝ, kerrDelta (holeMass q μ) (√q / 2) r ≠ 0 := by
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨q, hq, hc⟩ := exists_hole (eff_pos (half_pos hm))
    have ht : tension 1 (couplingStar q) = m / 2 := by
      have := tension_eff (half_pos hm)
      rwa [← hc, mul_div_cancel_left₀ _ two_ne_zero] at this
    have e := cHat_eq_exp_tension (two_couplingStar_pos hq)
    rw [mul_div_cancel_left₀ _ two_ne_zero, ht] at e
    refine ⟨q, hq, fun μ hμ => (over_iff hq μ).2 ?_⟩
    rw [abs_of_nonneg (hS μ hμ), e]
    exact (h μ hμ).trans_lt (exp_lt_exp.2 (by linarith))
  · rintro ⟨q, hq, h⟩
    have hb := two_couplingStar_pos hq
    refine ⟨tension 1 (2 * couplingStar q / 2), tension_pos hb, fun μ hμ => ?_⟩
    rw [← cHat_eq_exp_tension hb]
    exact (le_abs_self μ).trans ((over_iff hq μ).1 (h μ hμ)).le

/-- **In the continuum the mass is the rate at which the state is past extremal**: the link's own tension, second order in the spacing, drops out. -/
theorem mass_is_overspeed {M K : ℝ} {p : ℝ → ℝ} (hp : ∀ x, 0 < x → 1 < p x) (hK : ∀ x, 0 < x → tension 1 (couplingStar (p x)) = K * x ^ 2) :
    Tendsto (fun x => log (√(p x) / 2 / holeMass (p x) (exp (-(M * x)))) / x) (𝓝[>] 0) (𝓝 M) := by
  have h : Tendsto (fun x : ℝ => M - K * x) (𝓝[>] 0) (𝓝 M) := by
    have : Tendsto (fun x : ℝ => M - K * x) (𝓝 0) (𝓝 (M - K * 0)) := (show Continuous fun x : ℝ => M - K * x by fun_prop).tendsto 0
    rw [mul_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hq := hp x hx'
  have hm : 0 < holeMass (p x) (exp (-(M * x))) := by have := exp_pos (-(M * x)); unfold holeMass; have : 0 < p x + 1 := by linarith
                                                      positivity
  rw [overspin hq (M * x), mul_div_assoc, div_self hm.ne', mul_one, log_exp, hK x hx']
  field_simp

end RH.ClosedLine.Overspin

end
