import Vendor.Whole.Dec30.ThesisCh5.Hop
import Vendor.Whole.Dec30.ThesisCh9.AdsDim
import Vendor.Whole.Dec14.HorizonFreeEnergy.HorizonFreeEnergy
import Vendor.Whole.Nov17.ThesisFinalLean.Framework.Substrate.HagedornGibbsBias
import Vendor.Whole.Nov17.ThesisFinalLean.Framework.Substrate.SpinlessBootstrap

/-!
# Thesis chapter 5: one quadratic, read as a Hagedorn point, a black-hole horizon, a band and a Kerr hole

Tom, 2026-12-30: "read the chapter I want you to under the theory", then "Wire join 534 / Link hop and photon_first to the
tree's horizon and band theorems".

Chapter 5 §5.5.5 reads the local factor `1 − λt + qt²` six ways. It is
* the Hagedorn condition of the holonomy model (items (i)–(xi));
* the horizon equation of the AdS black hole with `q = d/(d − 2)` (item (xxiii));
* the band relation of the spinless bootstrap (item (xxxi));
* the Kerr hole of the rung of `q`, and the Wilson time step (item (xxx)).

Join 533 (`Hagedorn.lean`) wrote the first reading through the hopping `hop q t = t/(1 + qt²)`. The tree already had the
second, at `q = degree d`, in `RH.HorizonHecke` and `RH.HorizonFreeEnergy` (Dec 14). This file shows they are one object
and then uses the identification.

**Used by name.**
* `RH.HorizonFreeEnergy.inv_hecke` (`1/hecke d ρ = ρ/(1 + qρ²)`), `hasDerivAt_offShell` (the slope of the off-shell free
  energy is the Hecke factor), `deriv_offShell_eq_zero_iff`, `offShell_monotoneOn` (below `T_min` nothing is stationary),
  `offShell_photon_eq_zero_iff`.
* `RH.HorizonHecke.hecke_one`, `hecke_exchange`, `hecke_spectral`, `hecke_cosh`, `ramanujan_le_hecke`,
  `hecke_eq_ramanujan_iff`, `degree_mul`, `degree_pos`.
* `RH.ThesisCh9.adsDim`, `two_lt_adsDim`, `degree_adsDim` (every rung `q > 1` is the degree of `d = 2q/(q − 1)`).
* `Framework.Substrate.SpinlessBootstrap.band_relation_is_hecke`, `deligne_gap_is_extremality`.
* `Framework.Substrate.HagedornGibbsBias.hp_degree_dimension`, `hp_hopping_is_inverse_temperature`.
* Join 533's `hop`, `pencil_split`, `hop_exponent`, `hop_le`, `hop_photon`.

**What is proved here.**
* **`hop_eq_inv_hecke`**: `hop q ρ = 1/hecke (adsDim q) ρ`. The hopping at which a mode condenses is the inverse temperature
  of the black hole of radius `ρ`, in Hecke units, at every rung. So join 533's `hop_le`, `hop_edge`, `hop_photon`,
  `hop_symm`, `hop_exponent` and `pencil_split` are, through this identity, `ramanujan_le_hecke`, `hecke_min`, `hecke_one`,
  `hecke_exchange`, `hecke_spectral` and `mode_factor` at `q = degree d`, which the tree proved in December.
  `rung_dimension`: `(q − 1)(d − 2) = 2`.
* **`offShell_slope_is_hessian`**: the slope of the black hole's off-shell free energy at temperature `a` is
  `ρ^(d−3)(1 + qρ²)(1 − a·hop q ρ)`, a positive factor times the holonomy Hessian of the mode `a` at the hopping of the
  horizon `ρ`. **`condenses_iff_horizon`**: the mode condenses at that hopping exactly when `ρ` is a horizon of
  temperature `a`, exactly when the free energy is stationary there.
* **`no_condensation_below_edge`**: for `a < 2√q` the Hessian is positive at every real horizon variable, and the
  off-shell free energy is monotone. A mode below the Ramanujan edge never condenses at real hopping, and the black hole of
  that temperature does not exist: one statement. **`hop_edge_iff`**: the largest real hopping `1/(2√q)` is reached only at
  `ρ = 1/√q`, the radius where the two black holes are born together at `T_min`.
* **`photon_two_horizons`**: the photon's hopping `1/(q + 1)` comes from both `ρ = 1` and `ρ = 1/q`, the large and the
  small black hole at `T_HP`. Its off-shell free energy vanishes only at `ρ = 1`.
* **`two_horizons_one_hopping`**: at every spectral parameter the large horizon `q^(s−1)` and the small one `q^(−s)` give
  the same hopping `1/(q^s + q^{1−s})`.
* **`hop_sech`**, **`hop_band`**: in Ramanujan units the hopping is a hyperbolic secant,
  `2√q·hop q ρ = sech(η_q + log ρ)`, and at `ρ = q^(−s)` it is `sech((s − ½) log q)`. That is the bootstrap's band
  relation, with `η_q = ½ log q` the rapidity.
* **`margin_is_kerr`**: for the Kerr hole of the rung (`M = (q + 1)/4`, `a = √q/2`) the photon's hopping is `1/(4M)` and
  join 533's margin `(√q − 1)²/(q + 1)` is `1 − a/M`, the distance from extremality.
* **`hop_ads5_on_shell`**: at `q = 2` the tree's cleared identity `hp_hopping_is_inverse_temperature` is `hop 2 t · λ = 1`
  on shell.
* **`one_quadratic`**: all of the above in one statement at a rung `q > 1`.

**What it teaches.**
* *A mode condensing in the holonomy model and a black hole forming are the same event.* The holonomy Hessian of a mode
  of eigenvalue `a` is, up to a positive factor, the slope of the AdS black hole's off-shell free energy at temperature `a`.
  So the Hagedorn point of a mode is a horizon, a stable twisted sector is a temperature with no black hole, and the
  photon's Hagedorn point is the Hawking–Page point with its two horizons.
* Deligne's theorem therefore has three equivalent forms for every cusp mode:
  * its Hessian stays positive at real hopping;
  * its off-shell free energy is monotone;
  * its temperature is below `T_min`.
* *The hopping is a secant of the rapidity.* `2√q·hop = sech(η_q + log ρ)`: the Ramanujan edge is `sech 0 = 1`, and the
  photon is `sech η_q = 2√q/(q + 1)`, the root frame's `netRatio`. The stability margin is `1 − sech η_q`, which is
  `1 − a/M` for the Kerr hole of the rung: the gap is the hole's distance from extremality.

**What it is not.** The black-hole formulas (`4πRT = dρ + (d − 2)/ρ`, `S = A/4G`) are inputs, as in `RH.HorizonHecke`.
Nothing here says which side of `u = 1/3` is hot: chapter 5 records that the fugacity reading and the thermal-circle reading
of the hopping are opposite, and this file fixes neither. For `q` not 2 or 3 the dimension `2q/(q − 1)` is not an integer.

**Triviality check.**
* `hop_eq_inv_hecke` is `inv_hecke` with `degree_adsDim`; `offShell_slope_is_hessian` is `hasDerivAt_offShell` with
  `pencil_split`. The content is that the two are the same quadratic, so each side's theorems become the other's.
* The others are short compositions of the cited theorems, apart from `no_condensation_below_edge`, which adds the
  sign argument.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh5

open Real

/-- **The hopping is the inverse Hecke temperature of the black hole of radius `ρ`**, at every rung `q > 1`. -/
theorem hop_eq_inv_hecke {q ρ : ℝ} (hq : 1 < q) (hρ : ρ ≠ 0) :
    hop q ρ = 1 / RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) ρ := by
  rw [RH.HorizonFreeEnergy.inv_hecke (RH.ThesisCh9.two_lt_adsDim hq) hρ, RH.ThesisCh9.degree_adsDim hq]
  rfl

/-- The rung and its dimension: `(q − 1)(d − 2) = 2` for `d = 2q/(q − 1)`. -/
theorem rung_dimension {q : ℝ} (hq : 1 < q) : (q - 1) * (RH.ThesisCh9.adsDim q - 2) = 2 := by
  have h := RH.HorizonHecke.degree_mul (RH.ThesisCh9.two_lt_adsDim hq)
  rw [RH.ThesisCh9.degree_adsDim hq] at h
  exact Framework.Substrate.HagedornGibbsBias.hp_degree_dimension _ _ h

/-- **The slope of the black hole's off-shell free energy is the holonomy Hessian**: at temperature `a`,
`dF/dρ = ρ^(d−3)·(1 + qρ²)·(1 − a·hop q ρ)`. -/
theorem offShell_slope_is_hessian {q ρ : ℝ} (hq : 1 < q) (hρ : 0 < ρ) (a : ℝ) :
    HasDerivAt (RH.HorizonFreeEnergy.offShell (RH.ThesisCh9.adsDim q) a)
      (ρ ^ (RH.ThesisCh9.adsDim q - 3) * ((1 + q * ρ ^ 2) * (1 - a * hop q ρ))) ρ := by
  have h := RH.HorizonFreeEnergy.hasDerivAt_offShell (RH.ThesisCh9.two_lt_adsDim hq) a hρ
  rw [RH.ThesisCh9.degree_adsDim hq] at h
  rwa [pencil_split (by linarith : (0 : ℝ) ≤ q) a]

/-- **A mode condenses exactly at a horizon**: `1 − a·hop q ρ = 0` iff `ρ` is a horizon of temperature `a`, iff the
off-shell free energy is stationary at `ρ`. -/
theorem condenses_iff_horizon {q ρ : ℝ} (hq : 1 < q) (hρ : 0 < ρ) (a : ℝ) :
    (1 - a * hop q ρ = 0 ↔ RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) ρ = a) ∧
      (deriv (RH.HorizonFreeEnergy.offShell (RH.ThesisCh9.adsDim q) a) ρ = 0 ↔ 1 - a * hop q ρ = 0) := by
  have hd := RH.ThesisCh9.two_lt_adsDim hq
  have hpos : 0 < RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) ρ := by
    have h1 := RH.HorizonHecke.ramanujan_le_hecke hd hρ
    have h2 := Real.sqrt_pos.2 (RH.HorizonHecke.degree_pos hd)
    linarith
  have e1 : 1 - a * hop q ρ = 0 ↔ RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) ρ = a := by
    rw [hop_eq_inv_hecke hq hρ.ne', mul_one_div, sub_eq_zero, eq_div_iff hpos.ne', one_mul]
  refine ⟨e1, ?_⟩
  rw [RH.HorizonFreeEnergy.deriv_offShell_eq_zero_iff hd hρ, e1]

/-- **Below the Ramanujan edge nothing condenses and no black hole exists**: for `a < 2√q` the Hessian is positive at every
positive horizon variable, and the off-shell free energy at temperature `a` is monotone. -/
theorem no_condensation_below_edge {q a ρ : ℝ} (hq : 1 < q) (ha : a < 2 * √q) (hρ : 0 < ρ) :
    0 < 1 - a * hop q ρ ∧ MonotoneOn (RH.HorizonFreeEnergy.offShell (RH.ThesisCh9.adsDim q) a) (Set.Ioi 0) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hp : 0 < hop q ρ := by unfold hop; positivity
  have hle : hop q ρ ≤ 1 / (2 * √q) := le_trans (le_abs_self _) (hop_le hq0 ρ)
  have hk : hop q ρ * (2 * √q) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hle
  refine ⟨by nlinarith [mul_pos (sub_pos.2 ha) hp], ?_⟩
  exact RH.HorizonFreeEnergy.offShell_monotoneOn (RH.ThesisCh9.two_lt_adsDim hq)
    (by rw [RH.ThesisCh9.degree_adsDim hq]; exact ha.le)

/-- **The largest real hopping is reached only where the two black holes are born**: `hop q ρ = 1/(2√q)` iff `ρ = 1/√q`. -/
theorem hop_edge_iff {q ρ : ℝ} (hq : 1 < q) (hρ : 0 < ρ) : hop q ρ = 1 / (2 * √q) ↔ ρ = 1 / √q := by
  have h := RH.HorizonHecke.hecke_eq_ramanujan_iff (RH.ThesisCh9.two_lt_adsDim hq) hρ
  rw [RH.ThesisCh9.degree_adsDim hq] at h
  rw [hop_eq_inv_hecke hq hρ.ne', ← h]
  constructor
  · intro e
    have := congrArg (fun x => 1 / x) e
    simpa using this
  · intro e
    rw [e]

/-- **The photon's two horizons**: the hopping `1/(q + 1)` comes from the large black hole at `ρ = 1` and the small one at
`ρ = 1/q`, both at the Hawking–Page temperature `q + 1`; the photon's off-shell free energy vanishes only at `ρ = 1`. -/
theorem photon_two_horizons {q : ℝ} (hq : 1 < q) :
    hop q 1 = 1 / (q + 1) ∧ hop q (1 / q) = 1 / (q + 1) ∧
      RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) 1 = q + 1 ∧
      RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) (1 / q) = q + 1 ∧
      ∀ ρ, 0 < ρ → (RH.HorizonFreeEnergy.offShell (RH.ThesisCh9.adsDim q) (q + 1) ρ = 0 ↔ ρ = 1) := by
  have hd := RH.ThesisCh9.two_lt_adsDim hq
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 : RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) 1 = q + 1 := by
    rw [RH.HorizonHecke.hecke_one hd, RH.ThesisCh9.degree_adsDim hq]
  have h2 : RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) (1 / q) = q + 1 := by
    have := RH.HorizonHecke.hecke_exchange hd (ρ := 1) one_ne_zero
    rw [RH.ThesisCh9.degree_adsDim hq, mul_one] at this
    rw [this, h1]
  refine ⟨by unfold hop; rw [one_pow, mul_one, add_comm], hop_photon hq0, h1, h2, fun ρ hρ => ?_⟩
  have := RH.HorizonFreeEnergy.offShell_photon_eq_zero_iff hd hρ
  rwa [RH.ThesisCh9.degree_adsDim hq] at this

/-- **Two horizons, one hopping**: at every spectral parameter `s` the large horizon `q^(s−1)` and the small one `q^(−s)`
give the hopping `1/(q^s + q^{1−s})`. -/
theorem two_horizons_one_hopping {q : ℝ} (hq : 1 < q) (s : ℝ) :
    hop q (q ^ (s - 1)) = 1 / (q ^ s + q ^ (1 - s)) ∧ hop q (q ^ (-s)) = 1 / (q ^ s + q ^ (1 - s)) := by
  have hd := RH.ThesisCh9.two_lt_adsDim hq
  have hq0 : 0 < q := by linarith
  refine ⟨?_, hop_exponent hq0 s⟩
  have h := RH.HorizonHecke.hecke_spectral hd s
  rw [RH.ThesisCh9.degree_adsDim hq] at h
  rw [hop_eq_inv_hecke hq (Real.rpow_pos_of_pos hq0 _).ne', h]

/-- **The hopping is a secant of the rapidity**: `2√q·hop q ρ = sech(η_q + log ρ)`. -/
theorem hop_sech {q ρ : ℝ} (hq : 1 < q) (hρ : 0 < ρ) :
    2 * √q * hop q ρ = 1 / Real.cosh (RH.BoostRotation.rapidity q + Real.log ρ) := by
  have h := RH.HorizonHecke.hecke_cosh (RH.ThesisCh9.two_lt_adsDim hq) hρ
  rw [RH.ThesisCh9.degree_adsDim hq] at h
  rw [hop_eq_inv_hecke hq hρ.ne', h]
  have hs : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have hc : 0 < Real.cosh (RH.BoostRotation.rapidity q + Real.log ρ) := Real.cosh_pos _
  field_simp

/-- **The band relation, in the hopping**: `2√q·hop q (q^(−s)) = sech((s − ½) log q)`. -/
theorem hop_band {q : ℝ} (hq : 0 < q) (s : ℝ) :
    2 * √q * hop q (q ^ (-s)) = 1 / Real.cosh ((s - 1 / 2) * Real.log q) := by
  have hb := Framework.Substrate.SpinlessBootstrap.band_relation_is_hecke q s (q ^ s + q ^ (1 - s)) hq rfl
  rw [hop_exponent hq s, ← hb]
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hl : 0 < q ^ s + q ^ (1 - s) := by positivity
  field_simp

/-- **The margin is the distance from extremality**: for the Kerr hole of the rung, `M = (q + 1)/4` and `a = √q/2`, the
photon's hopping is `1/(4M)` and the margin `(√q − 1)²/(q + 1)` is `1 − a/M`. -/
theorem margin_is_kerr {q : ℝ} (hq : 1 < q) :
    hop q 1 = 1 / (4 * ((q + 1) / 4)) ∧ (√q - 1) ^ 2 / (q + 1) = 1 - (√q / 2) / ((q + 1) / 4) := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  obtain ⟨h1, -, -, -, -⟩ := Framework.Substrate.SpinlessBootstrap.deligne_gap_is_extremality q hq0
  refine ⟨?_, ?_⟩
  · unfold hop
    rw [one_pow, mul_one]
    field_simp
    ring
  · rw [h1]
    field_simp

/-- **AdS₅**: the tree's cleared identity `hp_hopping_is_inverse_temperature` is `hop 2 t · λ = 1` on shell. -/
theorem hop_ads5_on_shell {t lam : ℝ} (ht : t ≠ 0) (h : lam * t = 2 * t ^ 2 + 1) : hop 2 t * lam = 1 := by
  have hd : (0 : ℝ) < 2 * t ^ 2 + 1 := by positivity
  have hu : hop 2 t * (2 * t ^ 2 + 1) = t := by
    unfold hop
    rw [add_comm (1 : ℝ), div_mul_cancel₀ _ hd.ne']
  have h0 := Framework.Substrate.HagedornGibbsBias.hp_hopping_is_inverse_temperature t (hop 2 t) lam h hu
  have := (mul_eq_zero.mp h0).resolve_right ht
  linarith

/-- **One quadratic.** At a rung `q > 1` and horizon variable `ρ > 0`:
* the hopping is the inverse temperature of the black hole of radius `ρ`;
* in Ramanujan units it is `sech(η_q + log ρ)`;
* the black hole's off-shell slope at temperature `a` is the holonomy Hessian of the mode `a`;
* a mode below the Ramanujan edge never condenses;
* the photon's hopping is the Hawking–Page temperature's inverse, `1/(q + 1)`. -/
theorem one_quadratic {q ρ : ℝ} (hq : 1 < q) (hρ : 0 < ρ) :
    hop q ρ = 1 / RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) ρ ∧
      2 * √q * hop q ρ = 1 / Real.cosh (RH.BoostRotation.rapidity q + Real.log ρ) ∧
      (∀ a, HasDerivAt (RH.HorizonFreeEnergy.offShell (RH.ThesisCh9.adsDim q) a)
        (ρ ^ (RH.ThesisCh9.adsDim q - 3) * ((1 + q * ρ ^ 2) * (1 - a * hop q ρ))) ρ) ∧
      (∀ a, a < 2 * √q → 0 < 1 - a * hop q ρ) ∧
      hop q 1 = 1 / RH.HorizonHecke.hecke (RH.ThesisCh9.adsDim q) 1 := by
  refine ⟨hop_eq_inv_hecke hq hρ.ne', hop_sech hq hρ, fun a => offShell_slope_is_hessian hq hρ a,
    fun a ha => (no_condensation_below_edge hq ha hρ).1, hop_eq_inv_hecke hq one_ne_zero⟩

end RH.ThesisCh5
