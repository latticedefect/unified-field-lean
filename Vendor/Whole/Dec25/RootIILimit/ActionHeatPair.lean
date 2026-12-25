import Vendor.Whole.Dec25.RootIILimit.ActionHeatAds
import Vendor.Whole.Dec25.RootIILimit.GibbsHole

/-!
# The lattice, the anti-de Sitter hole and the rotating hole: one pair of equations

**Used by name.** `ThermalPair`, `lattice_pair`, `hole_pair`, `period_differentiable` (`GibbsHole.lean`), `thermal_dQ` (`GibbsLattice.lean`), `Gibbs.Levels`, `Gibbs.gQ`, `Gibbs.gQ_strictAnti`
(`GibbsSum.lean`); `GibbsAt`, `hole_gibbs`, `IsHoleReading`, `holeAction` (`ActionHeatGibbs.lean`); `Horizon.kp_spin` (`Vendor/Whole/Dec24/GravityLaw/Horizon/AreaLaw.lean`).

**New here.**
* `gibbsAt_of_pair`: a `ThermalPair` with `β` differentiable is a `GibbsAt` without work term. `GibbsAt.pair_fixed_omega`, `GibbsAt.pair_fixed_spin`: a `GibbsAt` with work term is a
  `ThermalPair` along every curve of constant `Ω` with the energy `E − ΩJ` and the same `log Z`, and along every curve of constant `J` with the energy `E` and `log Z − βΩJ`.
* **`rotating_pair_omega`**, **`rotating_pair_spin`**: so the rotating hole is an instance of the pair of the lattice's thermal states. At constant `J` the curve is explicit: `M > √|J|`.
* **`three_bodies`**: `GibbsAt` for the lattice (`log Z = log thermZ`), the anti-de Sitter hole (`log Z = −` the limit of its Einstein action) and the rotating hole (`log Z = −βM/2`).
* **`rotating_not_thermal`**: the equations are common and the bodies are not. At `J = 0` the period is `8πM`, so the mass grows with `β`, while the heat of a list of levels falls: no list of
  levels, rate and zero of energy gives the masses of the holes as its heat at their periods.

**Triviality check.** The pair is satisfied by every Legendre pair, so `three_bodies` says that each body has a first law with its own `log Z`; it derives no `log Z` from another. For the lattice
`log Z` is a sum over states; for the rotating hole it is the Legendre transform of `A/4`, and no states are counted. `rotating_not_thermal` is a statement on the family `J = 0`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Filter Set RH.GravityLaw RH.GravityLaw.Root RH.GravityLaw.ManyPoints
open RH.GravityLaw.Horizon (spin subExtremal kp_spin)
open RH.FlipTemperature (beta)
open scoped Topology

/-! ## 1. The two forms of the equations -/

theorem gibbsAt_of_pair {D : Set ℝ} {β E S W : ℝ → ℝ} (h : ThermalPair D β E S W) {x : ℝ} (hx : x ∈ D) (hβ : DifferentiableAt ℝ β x) :
    GibbsAt β (fun _ => 0) E (fun _ => 0) S W x where
  diff_beta := hβ
  diff_psi := differentiableAt_const _
  entropy := by rw [h.entropy x hx]; ring
  deriv := by
    refine (h.energy x hx _ hβ.hasDerivAt).hasFDerivAt.congr_fderiv ?_
    ext
    simp

section Curves

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {β Ω E J S W : X → ℝ} {D : Set ℝ} {c : ℝ → X}

/-- **Constant angular velocity**: the energy is `E − ΩJ`, and `log Z` is the same. -/
theorem GibbsAt.pair_fixed_omega (hD : IsOpen D) (h : ∀ s ∈ D, GibbsAt β (fun y => β y * Ω y) E J S W (c s))
    (hc : ∀ s ∈ D, DifferentiableAt ℝ c s) {w : ℝ} (hw : ∀ s ∈ D, Ω (c s) = w) :
    ThermalPair D (fun s => β (c s)) (fun s => E (c s) - w * J (c s)) (fun s => S (c s)) (fun s => W (c s)) where
  entropy s hs := by
    have h1 := (h s hs).entropy
    simp only [hw s hs] at h1
    rw [h1]; ring
  energy s hs b hb := by
    have hc' := (hc s hs).hasDerivAt
    have e1 := hb.unique ((h s hs).diff_beta.hasFDerivAt.comp_hasDerivAt s hc')
    have h2 : HasDerivAt (fun s => β (c s) * Ω (c s)) (b * w) s := by
      refine (hb.mul_const w).congr_of_eventuallyEq ?_
      filter_upwards [hD.mem_nhds hs] with r hr
      rw [hw r hr]
    have e2 := h2.unique ((h s hs).diff_psi.hasFDerivAt.comp_hasDerivAt s hc')
    refine ((h s hs).deriv.comp_hasDerivAt s hc').congr_deriv ?_
    simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul]
    rw [← e1, ← e2]; ring

/-- **Constant angular momentum**: the energy is `E`, and `log Z` is replaced by `log Z − βΩJ`. -/
theorem GibbsAt.pair_fixed_spin (hD : IsOpen D) (h : ∀ s ∈ D, GibbsAt β (fun y => β y * Ω y) E J S W (c s))
    (hc : ∀ s ∈ D, DifferentiableAt ℝ c s) {j : ℝ} (hj : ∀ s ∈ D, J (c s) = j) :
    ThermalPair D (fun s => β (c s)) (fun s => E (c s)) (fun s => S (c s)) (fun s => W (c s) - β (c s) * Ω (c s) * J (c s)) where
  entropy s hs := by rw [(h s hs).entropy]; ring
  energy s hs b hb := by
    have hc' := (hc s hs).hasDerivAt
    have e1 := hb.unique ((h s hs).diff_beta.hasFDerivAt.comp_hasDerivAt s hc')
    have h2 := (h s hs).diff_psi.hasFDerivAt.comp_hasDerivAt s hc'
    have h3 := ((h s hs).deriv.comp_hasDerivAt s hc').fun_sub (h2.mul_const j)
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hD.mem_nhds hs] with r hr
      simp only [Function.comp_apply, hj r hr]
    · simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul]
      rw [← e1, hj s hs]; ring

end Curves

/-! ## 2. The rotating hole -/

variable {κ Ω E A J μ : ℝ × ℝ → ℝ}

/-- **The rotating hole along a curve of constant angular velocity `w`** satisfies the lattice's pair, with `log Z = −I` and the energy `M − wJ`. -/
theorem rotating_pair_omega (hR : IsHoleReading κ Ω E A J μ) {D : Set ℝ} (hD : IsOpen D) {c : ℝ → ℝ × ℝ}
    (hc : ∀ s ∈ D, c s ∈ subExtremal ∧ DifferentiableAt ℝ c s) {w : ℝ} (hw : ∀ s ∈ D, Ω (c s) = w) :
    ThermalPair D (fun s => beta (κ (c s))) (fun s => μ (c s) - w * J (c s)) (fun s => A (c s) / 4) (fun s => -holeAction κ Ω A J μ (c s)) :=
  GibbsAt.pair_fixed_omega (β := fun y => beta (κ y)) (S := fun y => A y / 4) (W := fun y => -holeAction κ Ω A J μ y) hD
    (fun s hs => hole_gibbs hR (hc s hs).1) (fun s hs => (hc s hs).2) hw

theorem mem_subExtremal_line {j s : ℝ} (hs : s ∈ Ioi √|j|) : (s, j) ∈ subExtremal :=
  ⟨(Real.sqrt_nonneg _).trans_lt hs, (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hs)).1 hs⟩

/-- **The rotating hole at constant angular momentum `j`**, as a function of its mass `M > √|j|`: the lattice's pair with the energy `M`. -/
theorem rotating_pair_spin (hR : IsHoleReading κ Ω E A J μ) (j : ℝ) :
    ThermalPair (Ioi √|j|) (fun M => beta (κ (M, j))) (fun M => M) (fun M => A (M, j) / 4)
      (fun M => -(beta (κ (M, j)) * M / 2) - beta (κ (M, j)) * Ω (M, j) * j) := by
  have h := GibbsAt.pair_fixed_spin (β := fun y => beta (κ y)) (S := fun y => A y / 4) (W := fun y => -holeAction κ Ω A J μ y) (c := fun M => (M, j))
    (D := Ioi √|j|) isOpen_Ioi (fun s hs => hole_gibbs hR (mem_subExtremal_line hs)) (fun s _ => by fun_prop) (j := j)
    (fun s hs => (hR.values (mem_subExtremal_line hs)).2.2.2.2.1)
  have v1 : ∀ s ∈ Ioi √|j|, μ (s, j) = s := fun s hs => (hR.values (mem_subExtremal_line hs)).2.2.2.2.2
  have v2 : ∀ s ∈ Ioi √|j|, J (s, j) = j := fun s hs => (hR.values (mem_subExtremal_line hs)).2.2.2.2.1
  have e : ∀ s ∈ Ioi √|j|, -holeAction κ Ω A J μ (s, j) - beta (κ (s, j)) * Ω (s, j) * J (s, j) =
      -(beta (κ (s, j)) * s / 2) - beta (κ (s, j)) * Ω (s, j) * j := fun s hs => by
    rw [(hole_action hR (mem_subExtremal_line hs)).1, v1 s hs, v2 s hs]
  refine ⟨fun s hs => ?_, fun s hs b hb => ?_⟩
  · have := h.entropy s hs
    rw [e s hs, v1 s hs] at this
    exact this
  · have := h.energy s hs b hb
    rw [v1 s hs] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr using (e r hr).symm

/-! ## 3. The three bodies -/

/-- **One statement for the three bodies.** `S = βE − ψJ + log Z`, `d log Z = −E dβ + J dψ`: the thermal states of the lattice of `n + 1` points, at every `β > 0`, with the rate `ρ`; the anti-de Sitter
hole at every horizon radius; the rotating hole at every sub-extremal `(M, J)`, its numbers read off its Gowdy metric. -/
theorem three_bodies {ι : Type*} (T : WaveSystem ι) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) {L G : ℝ} (hL : 0 < L) (hG : 0 < G)
    (hR : IsHoleReading κ Ω E A J μ) :
    (∀ β, 0 < β → GibbsAt (fun β => β) (fun _ => 0) (fun β => ρ * thermQ T n ε (ρ * β)) (fun _ => 0) (fun β => thermS T n ε (ρ * β))
        (fun β => Real.log (thermZ T n ε (ρ * β))) β) ∧
      (∀ r, 0 < r → GibbsAt (AdsHole.period d L) (fun _ => 0) (AdsHole.energy d L G) (fun _ => 0) (fun r => AdsHole.omega d * r ^ (d + 1) / (4 * G))
        (fun r => -AdsHole.actionLimit d L G r) r) ∧
      ∀ x ∈ subExtremal, GibbsAt (fun y => beta (κ y)) (fun y => beta (κ y) * Ω y) μ J (fun y => A y / 4) (fun y => -(beta (κ y) * μ y / 2)) x :=
  ⟨fun _ hβ => gibbsAt_of_pair (lattice_pair T n hε hρ) hβ differentiableAt_id,
    fun _ hr => gibbsAt_of_pair (hole_pair d hL hG) hr (period_differentiable d hL hG hr),
    fun _ hx => (two_holes_gibbs hR hx d hL one_pos hG).1⟩

/-- Without rotation the period is `8πM`. -/
theorem beta_static (hR : IsHoleReading κ Ω E A J μ) {M : ℝ} (hM : 0 < M) : beta (κ (M, 0)) = 8 * Real.pi * M := by
  have hx : ((M, 0) : ℝ × ℝ) ∈ subExtremal := mem_subExtremal_line (by simpa using hM)
  have e : √(M ^ 4 - 0 ^ 2) = M ^ 2 := by rw [show M ^ 4 - 0 ^ 2 = (M ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hpi := Real.pi_pos.ne'
  rw [(hR.values hx).1, kp_spin hx]
  show beta (√(M ^ 4 - 0 ^ 2) / (2 * M * (M ^ 2 + √(M ^ 4 - 0 ^ 2)))) = _
  rw [e]
  unfold beta
  field_simp
  ring

/-- **The rotating hole's family is not a thermal family of levels**: no list of levels, rate `ρ > 0` and zero of energy `c` gives the mass of every hole of the family as the heat at its period. Already the holes
without rotation fail. -/
theorem rotating_not_thermal (hR : IsHoleReading κ Ω E A J μ) {e : ℕ → ℝ} (he : Gibbs.Levels e) (h1 : 0 < e 1) {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ¬ ∀ x ∈ subExtremal, μ x = c + ρ * Gibbs.gQ e (ρ * beta (κ x)) := fun h => by
  have key : ∀ M : ℝ, 0 < M → M = c + ρ * Gibbs.gQ e (ρ * (8 * Real.pi * M)) := fun M hM => by
    have hx : ((M, 0) : ℝ × ℝ) ∈ subExtremal := mem_subExtremal_line (by simpa using hM)
    have h2 := h _ hx
    rwa [beta_static hR hM, (hR.values hx).2.2.2.2.2] at h2
  have hpi := Real.pi_pos
  have p1 : 0 < ρ * (8 * Real.pi * 1) := by positivity
  have p2 : ρ * (8 * Real.pi * 1) < ρ * (8 * Real.pi * 2) := by nlinarith [mul_pos hρ hpi]
  have h4 := mul_lt_mul_of_pos_left (Gibbs.gQ_strictAnti he h1 (show _ ∈ Ioi (0 : ℝ) from p1) (show _ ∈ Ioi (0 : ℝ) from p1.trans p2) p2) hρ
  have k1 := key 1 one_pos
  have k2 := key 2 two_pos
  linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.gibbsAt_of_pair
#print axioms RH.GravityLaw.RootIILimit.GibbsAt.pair_fixed_omega
#print axioms RH.GravityLaw.RootIILimit.GibbsAt.pair_fixed_spin
#print axioms RH.GravityLaw.RootIILimit.rotating_pair_omega
#print axioms RH.GravityLaw.RootIILimit.rotating_pair_spin
#print axioms RH.GravityLaw.RootIILimit.three_bodies
#print axioms RH.GravityLaw.RootIILimit.beta_static
#print axioms RH.GravityLaw.RootIILimit.rotating_not_thermal
