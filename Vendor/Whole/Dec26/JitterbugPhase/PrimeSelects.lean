import Vendor.Whole.Dec26.JitterbugPhase.LightRung
import Vendor.Whole.Dec25.WaveDoors.Gauge

/-!
# The prime fixes the strength of light's glue

Tom, 2026-12-26: "firgure out what forces and selects them"; "isnt the glue the flux"; "why the fuck aren't you building off the repos math"; "and read".

**What the tree's files say.** The flux sectors have their prices at every coupling (`RH.VortexJoins.torus_flux_eq`, ym_gap's `FluxSectors.wilson_flux_nonneg`, `twistZ_eq_twTrace`), and ym_gap's `FluxSplit` says that crossing and positivity hold for U(1) too, whose centre is the whole group, so they
single out nothing. The glue of `E₈` over `D₄ ⊕ D₄` (`RH.GrassmannCluster.glueClass`, `glue_root_counts`) has no coupling in it. Two things in the tree fix a coupling. The first is Tom's of 2026-12-13, `RH.ExchangeCoupling`: the coupling is the exchange between neighbouring classes, and
nothing in it is free: for `E₈ ⊕ E₈` and `D₁₆⁺` it is `π_E π_D (1 − λ/N)` with the limit `115830/691²` (`coupling_eq`, `piEpiD_eq_691`), and at level 167 it is `38/83` and `75/166` with the mixed value `3204/83²` (`RH.Exchange167`). `ExchangeGlue.lean` joins it to light's glue.
The second is `RH.ClassGaugeBridge.couplingStar_unique`: for each `q > 1` exactly one Wilson coupling of SU(2) passes on the spin `½` by
Ramanujan's factor `2√q/(q + 1)`; and with it the bound `λ² ≤ 4q` is the gauge step itself (`RH.WaveDoors.band_iff_gauge`, `rp_iff_gauge`).

**Here the same for light**, on the cell of `Gr(3, 6)`, whose glue `K` passes on the unit charge by `plaquette 1 (3K/2)` (`passes_on`, `glue_is_wilson`).
* `plaquette_strictMono`, `one_strength`: that factor grows with the strength, from nothing to one, and takes each size once.
* **`prime_fixes_glue`**: for each `q > 1` there is exactly one glue `K` whose factor is Ramanujan's at `q`, the same as SU(2)'s at `couplingStar q`.
* **`band_iff_glue`**: at that glue, `λ² ≤ 4q` holds exactly when the Hecke value falls off at least as fast as light does from cell to cell. `glue_is_spin`: and the factor is the spin of the prime's hole.
* **`prime_fixes_alpha`**: so each `q` fixes one `α`, with `b = 3K/2 = 1/(4πα)`.

**What it teaches.** The strength is not in the glue or in the flux. It is in the arithmetic: the glue must pass light on neither faster nor slower than Ramanujan's bound at the prime. Given the prime, `α` is forced.

**Triviality check.** As in `RH.HurwitzGauge.ramanujan_iff_wilson`, the coupling is defined by the number `2√q/(q + 1)`, so `band_iff_glue` says which coupling, and is not a new bound. New are that light's factor takes each size once, by the spread of `cos ϑ` (`spread_pos`), and that light and
SU(2) are fixed by the same prime.

What is not here: the value of `α`. The tree has a rule for the prime, `RH.HorizonHecke.degree_int`: the hole of `d` dimensions has `q = d/(d − 2)`, which is whole only for `q = 2` and `q = 3`. At these two `prime_fixes_alpha` gives `1/α` in `113 … 114` and `51 … 52` (`prime_alphas` in `ExchangeGlue.lean`), and neither is the
measured `137.036`. `ExchangeGlue.lean` joins this to the exchange coupling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Real Set Filter Topology RH.RunningElectron RH.WilsonBessel RH.ClassGaugeBridge RH.WaveDoors

theorem bJ_zero_pos {x : ℝ} (hx : 0 ≤ x) : 0 < bJ 0 x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [bJ, pi_pos]
  · exact bJ_pos 0 h

/-- The spread of `cos ϑ` on one plaquette of light is positive. -/
theorem spread_pos {x : ℝ} (hx : 0 ≤ x) : bJ 1 x * bJ 1 x < (bJ 0 x + bJ 2 x) / 2 * bJ 0 x := by
  have h0 := bJ_zero_pos hx
  set r : ℝ := bJ 1 x / bJ 0 x with hr
  have hI : ∫ θ in (0 : ℝ)..π, exp (x * cos θ) * (cos θ - r) ^ 2 = (bJ 0 x + bJ 2 x) / 2 - 2 * r * bJ 1 x + r ^ 2 * bJ 0 x := by
    have e : (fun θ : ℝ => exp (x * cos θ) * (cos θ - r) ^ 2) = fun θ => (exp (x * cos θ) * cos (((0 : ℕ) : ℝ) * θ) * (1 / 2 + r ^ 2) + exp (x * cos θ) * cos (((2 : ℕ) : ℝ) * θ) * (1 / 2)) -
        exp (x * cos θ) * cos (((1 : ℕ) : ℝ) * θ) * (2 * r) := by
      funext θ
      push_cast
      rw [zero_mul, cos_zero, one_mul, cos_two_mul]; ring
    rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    simp only [bJ]; ring
  have hpos : 0 < ∫ θ in (0 : ℝ)..π, exp (x * cos θ) * (cos θ - r) ^ 2 := by
    refine intervalIntegral.integral_pos pi_pos (by fun_prop) (fun θ _ => by positivity) ?_
    by_cases h : r = 1
    · exact ⟨π, right_mem_Icc.2 pi_pos.le, by rw [cos_pi, h]; positivity⟩
    · refine ⟨0, left_mem_Icc.2 pi_pos.le, ?_⟩
      have : cos 0 - r ≠ 0 := by rw [cos_zero]; exact sub_ne_zero.2 (Ne.symm h)
      positivity
  rw [hI] at hpos
  have e2 : r * bJ 0 x = bJ 1 x := div_mul_cancel₀ _ h0.ne'
  have h3 := mul_pos hpos h0
  have e3 : ((bJ 0 x + bJ 2 x) / 2 - 2 * r * bJ 1 x + r ^ 2 * bJ 0 x) * bJ 0 x = (bJ 0 x + bJ 2 x) / 2 * bJ 0 x - bJ 1 x * bJ 1 x := by rw [← e2]; ring
  rw [e3] at h3
  linarith

theorem plaquette_cont : ContinuousOn (plaquette 1) (Ici 0) := fun x hx =>
  ((hasDerivAt_bJ_succ 0 x).continuousAt.div (hasDerivAt_bJ_zero x).continuousAt (bJ_zero_pos hx).ne').continuousWithinAt

/-- **Light's loop grows with the strength.** -/
theorem plaquette_strictMono : StrictMonoOn (plaquette 1) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) plaquette_cont fun x hx => ?_
  rw [interior_Ici] at hx
  have hx : 0 < x := hx
  have h0 := bJ_pos 0 hx
  have hd := (hasDerivAt_bJ_succ 0 x).div (hasDerivAt_bJ_zero x) h0.ne'
  have e : plaquette 1 = fun y => bJ (0 + 1) y / bJ 0 y := rfl
  rw [e]
  rw [show (fun y => bJ (0 + 1) y / bJ 0 y) = (bJ (0 + 1) / bJ 0) from rfl, hd.deriv]
  have := spread_pos hx.le
  exact div_pos (by linarith) (by positivity)

/-- **Every size between nothing and one is light's loop at exactly one strength.** -/
theorem one_strength {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ∃! b, 0 < b ∧ plaquette 1 b = s := by
  have hz : plaquette 1 0 = 0 := by rw [plaquette, bJ_succ_zero, zero_div]
  obtain ⟨B, hB⟩ := ((RH.YangMillsTheta.tendsto_one_of_rate plaquette_rate).eventually (lt_mem_nhds h1)).exists_forall_of_atTop
  have hB' : (0 : ℝ) ≤ max B 0 := le_max_right _ _
  obtain ⟨b, hb, e⟩ := intermediate_value_Icc hB' (plaquette_cont.mono fun x hx => hx.1) ⟨by rw [hz]; exact h0.le, (hB _ (le_max_left _ _)).le⟩
  have hb0 : 0 < b := lt_of_le_of_ne hb.1 fun h => by rw [← h, hz] at e; exact h0.ne e
  exact ⟨b, ⟨hb0, e⟩, fun c hc => plaquette_strictMono.injOn hc.1.le hb0.le (hc.2.trans e.symm)⟩

/-- **The prime fixes the glue.** For every `q > 1` there is exactly one strength `K` at which two cells of `Gr(3, 6)` glued by their overlap pass on light's unit charge by Ramanujan's factor `2√q/(q + 1)`. -/
theorem prime_fixes_glue {q : ℝ} (hq : 1 < q) : ∃! K, 0 < K ∧ plaquette 1 (3 * K / 2) = decayRatio 1 (couplingStar q) := by
  obtain ⟨h0, h1⟩ := sech_mem_Ico hq
  have h0' : 0 < 1 / cosh (RH.BoostRotation.rapidity q) := one_div_pos.2 (cosh_pos _)
  have e : decayRatio 1 (couplingStar q) = 1 / cosh (RH.BoostRotation.rapidity q) := (couplingStar_spec hq).2
  obtain ⟨b, ⟨hb, hs⟩, hu⟩ := one_strength h0' h1
  refine ⟨2 * b / 3, ⟨by positivity, by rw [show 3 * (2 * b / 3) / 2 = b by ring, hs, e]⟩, fun K hK => ?_⟩
  have := hu (3 * K / 2) ⟨by linarith [hK.1], hK.2.trans e⟩
  linarith

/-- **At that strength the glue is Ramanujan's bound**: a Hecke value `λ` at `q` is inside the band `λ² ≤ 4q` exactly when it falls off at each step at least as fast as light passes from cell to cell. -/
theorem band_iff_glue {l q K : ℝ} (hq : 1 < q) (hK : plaquette 1 (3 * K / 2) = decayRatio 1 (couplingStar q)) : Band l q ↔ |l| / (q + 1) ≤ plaquette 1 (3 * K / 2) := by
  rw [hK, ← (weight_matched_eq_decayRatio hq).1]; exact band_iff_gauge hq

/-- **And it is the spin of the prime's hole.** -/
theorem glue_is_spin {q K : ℝ} (hq : 1 < q) (hK : plaquette 1 (3 * K / 2) = decayRatio 1 (couplingStar q)) : plaquette 1 (3 * K / 2) = √q / 2 / ((q + 1) / 4) :=
  hK.trans (weight_matched_eq_decayRatio hq).2

/-- `α` of the glue `K`: `b = 3K/2 = 1/e²`, so `α = 1/(6πK)`. -/
def alphaOf (K : ℝ) : ℝ := 1 / (6 * π * K)

/-- **So a prime fixes an `α`**: for every `q > 1` there is exactly one. -/
theorem prime_fixes_alpha {q : ℝ} (hq : 1 < q) : ∃! α, 0 < α ∧ plaquette 1 (1 / (4 * π * α)) = decayRatio 1 (couplingStar q) := by
  have hp := pi_pos
  obtain ⟨K, ⟨hK, e⟩, hu⟩ := prime_fixes_glue hq
  refine ⟨alphaOf K, ⟨by unfold alphaOf; positivity, ?_⟩, fun α hα => ?_⟩
  · rw [← e]; congr 1; unfold alphaOf; field_simp; norm_num
  · have h1 := hu (1 / (6 * π * α)) ⟨by have := hα.1; positivity, by rw [← hα.2]; congr 1; have := hα.1.ne'; field_simp; norm_num⟩
    have := hα.1.ne'
    rw [alphaOf, ← h1]; field_simp

end RH.JitterbugPhase
