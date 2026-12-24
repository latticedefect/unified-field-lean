import Vendor.Whole.Dec24.GravityLaw.AdsHole.Action
import Vendor.Whole.Dec24.GravityLaw.AdsHole.BtzHorizon
import Vendor.Whole.Dec24.GravityLaw.Horizon.Generator
import Vendor.Whole.Nov22.HeckeTouch.HawkingRungs
import Vendor.Whole.Dec14.HorizonFreeEnergy.HorizonFreeEnergy

/-!
# The horizon that is a Hecke factor is the horizon of a solution of Einstein's equations

`hecke_horizon_of_einstein` puts the module in one statement about the metric `hole n 1 μ L` in spacetime dimension `n + 3 ≥ 4`:
Einstein's equations, the horizon, the null Killing field with its surface gravity, the temperature without a conical defect,
the Hecke factor of the tree at that temperature, and the free energy from the action. `temperature_five` is the tree's
`RH.HawkingRungs.tAdS`; `offShell_of_action` is the tree's off-shell free energy at the hole.

On the proof path: `RH.HorizonHecke`, `RH.HorizonFreeEnergy` and `RH.HawkingRungs` speak of closed formulas in `(d, ρ)`; here the
same formulas are quantities of a metric that solves the field equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.AdsHole

open Filter Matrix RH.HorizonHecke
open scoped Topology

variable {n : ℕ}

/-- In four dimensions `kappaSq` is the expression `radialKappaSq` by which the Kerr horizon's surface gravity is taken. -/
theorem kappaSq_eq_radialKappaSq (k : ℝ) (F : ℝ → ℝ) (p : Coord 4) :
    kappaSq (stat (n := 1) (-1) k F) (dt 1) p = Horizon.radialKappaSq (stat (n := 1) (-1) k F) (dt 1) p := by
  have hN : (fun q : Coord 4 => -quad (stat (n := 1) (-1) k F) q (dt 1)) = fun q => F (q 1) := by
    funext q; rw [quad_dt (n := 1)]; ring
  have hd : ∀ i : Fin 4, i ≠ 1 → coordPartial i (fun q : Coord 4 => F (q 1)) p = 0 := fun i hi => by
    rw [Calculus.coordPartial_coord_fun F i 1 p, if_neg hi]
  rw [kappaSq, Horizon.radialKappaSq, hN]
  congr 1
  rw [Finset.sum_eq_single 1 (fun i _ hi => Finset.sum_eq_zero fun j _ => by rw [hd i hi]; ring) (by simp),
    Finset.sum_eq_single 1 (fun j _ hj => by rw [hd j hj]; ring) (by simp)]
  ring

/-- The temperature of the five-dimensional hole of radius `L = 1` is the tree's `RH.HawkingRungs.tAdS`. -/
theorem temperature_five {rp : ℝ} (h : 0 < rp) (T : ℝ) :
    IsTemperature (euclid 2 1 (massOf 2 1 1 rp) 1) 1 rp T ↔ T = RH.HawkingRungs.tAdS rp := by
  have hpi := Real.pi_pos
  rw [temperature_heat one_pos h ((lapse_eq_zero_iff h.ne').2 rfl), heat, RH.HawkingRungs.tAdS, eq_div_iff (by positivity)]
  push_cast
  rw [div_one, mul_one, show ((2 : ℝ) + 2) * rp + (2 + 2 - 2) / rp = (4 * rp ^ 2 + 2) / rp by field_simp; ring,
    eq_div_iff h.ne']
  constructor <;> intro e <;> linarith

/-- The limit of the difference of actions, times the temperature, is the tree's off-shell free energy `offShell` at the hole's own
eigenvalue, times `(n + 1) n ω Lⁿ/(16πG)`. -/
theorem offShell_of_action (hn : 1 ≤ n) {L rp G T I : ℝ} (hL : 0 < L) (h : 0 < rp) (hG : 0 < G)
    (hT : IsTemperature (euclid n 1 (massOf n 1 L rp) L) 1 rp T)
    (hI : Tendsto (fun R => action (euclid n 1 (massOf n 1 L rp) L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G T⁻¹ rp R -
        action (euclid n 1 0 L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G (matchedPeriod n (massOf n 1 L rp) L T⁻¹ R) 0 R)
      atTop (𝓝 I)) :
    T * I = omega n * L ^ n / (16 * Real.pi * G) * ((n + 1) * n) *
      RH.HorizonFreeEnergy.offShell (n + 2) (4 * Real.pi * L * T / n) (rp / L) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (temperature_heat hL h ((lapse_eq_zero_iff h.ne').2 rfl) T).1 hT
  have h2 : 4 * Real.pi * L * T / n = hecke (n + 2) (rp / L) := by rw [h1, hecke, add_sub_cancel_right]
  rw [(hawkingPage_action hn hL h hG hT hI).1, h2, RH.HorizonFreeEnergy.offShell_hecke (by linarith) (div_pos h hL),
    show (n : ℝ) + 2 - 1 = n + 1 by ring, add_sub_cancel_right]
  field_simp

/-- **The horizon that is a Hecke factor is the horizon of a solution of Einstein's equations.** Let `n ≥ 1`, `L, r₊, G > 0`,
`μ = r₊ⁿ(1 + r₊²/L²)`, `ρ = r₊/L`. For the metric `hole n 1 μ L` in dimension `d = n + 3`:
1. `G_{ab} + Λ g_{ab} = 0`, `Λ = −(d − 1)(d − 2)/(2L²)`, on a nonempty domain;
2. `f(r₊) = 0`, `f > 0` outside, and `∂_t` is a Killing field, null at `r₊`;
3. there is exactly one temperature `T`; the surface gravity at the horizon is `2πT`;
4. `1 − λρ + qρ² = 0` with `λ = 4πLT/n`, `q = degree (n + 2)`;
5. the action less that of thermal anti-de Sitter space tends to `T⁻¹ (ω Lⁿ/16πG) freeEnergy (n + 2) ρ`. -/
theorem hecke_horizon_of_einstein (hn : 1 ≤ n) {L rp G : ℝ} (hL : 0 < L) (h : 0 < rp) (κ : ℝ) :
    let μ := massOf n 1 L rp
    (EinsteinEquation (hole n 1 μ L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) κ (fun _ => 0) (holeDomain n 1 μ L) ∧
      (holeDomain n 1 μ L).Nonempty) ∧
    (lapse n 1 μ L rp = 0 ∧ (∀ r > rp, 0 < lapse n 1 μ L r) ∧
      IsKilling (hole n 1 μ L) (fun _ => dt n) Set.univ ∧ ∀ p : Coord (n + 3), p 1 = rp → quad (hole n 1 μ L) p (dt n) = 0) ∧
    ∃ T : ℝ, (∀ T', IsTemperature (euclid n 1 μ L) 1 rp T' ↔ T' = T) ∧
      (∀ (t : ℝ) (x : Fin (n + 1) → ℝ),
        Tendsto (fun r => kappaSq (hole n 1 μ L) (dt n) (pt t r x)) (𝓝[≠] rp) (𝓝 ((2 * Real.pi * T) ^ 2))) ∧
      1 - 4 * Real.pi * L * T / n * (rp / L) + degree (n + 2) * (rp / L) ^ 2 = 0 ∧
      Tendsto (fun R => action (euclid n 1 μ L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G T⁻¹ rp R -
        action (euclid n 1 0 L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) G (matchedPeriod n μ L T⁻¹ R) 0 R)
        atTop (𝓝 (T⁻¹ * (omega n * L ^ n / (16 * Real.pi * G)) * freeEnergy (n + 2) (rp / L))) := by
  intro μ
  have hpi := Real.pi_pos
  have h0 : lapse n 1 μ L rp = 0 := (lapse_eq_zero_iff h.ne').2 rfl
  have hs := deriv_lapse_pos zero_le_one hL h h0
  have hF := contDiffAt_lapse (n := n) 1 μ L h.ne' (m := 2)
  have hT : ∀ T', IsTemperature (euclid n 1 μ L) 1 rp T' ↔ T' = deriv (lapse n 1 μ L) rp / (4 * Real.pi) :=
    fun T' => isTemperature_iff hF h0 hs T'
  refine ⟨⟨einsteinEquation_hole n 1 μ hL.ne' κ, holeDomain_nonempty n 1 μ hL.ne'⟩,
    ⟨h0, fun r hr => lapse_pos zero_le_one hL.ne' h h0 hr, isKilling_dt _ _ _ _,
      fun p hp => quad_dt_horizon (by rw [hp]; exact h0)⟩,
    deriv (lapse n 1 μ L) rp / (4 * Real.pi), hT, fun t x => ?_, ?_, tendsto_action_sub hL h G _⟩
  · have hx : (1 : ℝ) + 1 / 4 * ∑ i, x i ^ 2 ≠ 0 := by positivity
    have := tendsto_kappaSq h hF h0 hs.ne' t hx
    rwa [show deriv (lapse n 1 μ L) rp / 2 = 2 * Real.pi * (deriv (lapse n 1 μ L) rp / (4 * Real.pi)) by
      field_simp; ring] at this
  · exact ((isTemperature_iff_hecke hn hL h _).2.2).1 ((hT _).2 rfl)

end RH.GravityLaw.AdsHole
