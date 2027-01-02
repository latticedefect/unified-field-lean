import Vendor.Whole.Jan01.MatterFlow.Light

/-!
# With a field the universe does not stay round, and it can stand still out of round

Tom, 2027-01-01: "chase it with a magnetic field in it". `uneven_with_matter` says that with any fluid the closed universe never gets less round along the flow. A field with a direction ends that.

* **`field_breaks_round`**: a round universe with a field along one side does not stay round under the flow: the unevenness does not stay at zero, so it is not true that it never grows.
* **`rest_with_field_iff`**: the force with the field is zero on all three sides exactly when the two sides across the field are equal and **`Y − X = q`**: the square of the side across, less the square of the side along the field, is the strength of the field, `q = κ(φ² + π²)/e²`.
* **`standing_light`**: such a universe is a solution of Einstein's and Maxwell's equations together. It stands still while the field in it turns for ever, `φ = A cos(X t)`. `out_of_round_rests`: for every `Y > X` there is one, at every coupling.

**What it teaches.** A fluid is the same in all directions, so it holds up a round universe. A field holds up one that is shorter along its lines, and how much shorter is read off the field: its lines pull, and across them it pushes.

**Triviality check.** `rest_with_field_iff` is algebra once the force is known. That a magnetic field squeezes a universe along its lines is known for flat ones.

**Where the rest is.** Whether the flow brings the universe with the field back to round is `BackToRound.lean`: it does exactly when the field is weak. (An earlier note here, from a run stopped too early, said that it does not.) **Not here.** Whether the standing universe with light is stable.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open Filter Topology
open RH.GravityLaw RH.GravityLaw.BianchiNine RH.HalphenFlow
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open RH.GaugeUniverse (IsYangMillsOn gaugeStress)
open Real (exp sin cos)

/-- **A field breaks the roundness**: along the flow with a field along one side, from three equal sides, the unevenness does not stay where it never grows. Any fluid may be there too. -/
theorem field_breaks_round {c : ℝ → Fin 3 → ℝ} {p φ : ℝ → ℝ} {κ e L : ℝ} (hL : 0 < L) (hκ : 0 < κ) (he : e ≠ 0) (hφ : φ 0 ≠ 0)
    (h : ∀ s ∈ Set.Icc 0 L, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c s) i + p s + κ * (side i * (exp (2 * c s 0) * φ s ^ 2 / (2 * e ^ 2)))) s) (hr : c 0 0 = c 0 1 ∧ c 0 1 = c 0 2) :
    ¬ AntitoneOn (fun s => aniso (c s)) (Set.Icc 0 L) := by
  intro ha
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have a0 : aniso (c 0) = 0 := by rw [aniso, hr.1, hr.2]; ring
  have same : ∀ s ∈ Set.Icc 0 L, c s 1 - c s 0 = 0 := fun s hs => by
    have h1 : aniso (c s) ≤ 0 := a0 ▸ ha h0 hs hs.1
    have h2 : (c s 0 - c s 1) ^ 2 ≤ 0 := by unfold aniso at h1; nlinarith [sq_nonneg (c s 1 - c s 2), sq_nonneg (c s 2 - c s 0)]
    have h3 : c s 0 - c s 1 = 0 := by nlinarith [sq_nonneg (c s 0 - c s 1), pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (sq_nonneg (c s 0 - c s 1)))]
    linarith
  have hd := (((h 0 h0 1).fun_sub (h 0 h0 0)).hasDerivWithinAt (s := Set.Icc 0 L))
  have hz : HasDerivWithinAt (fun s => c s 1 - c s 0) 0 (Set.Icc 0 L) 0 := (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 L) (0 : ℝ)).congr (fun s hs => same s hs) (same 0 h0)
  have e1 := ((uniqueDiffOn_Icc hL) 0 h0).eq_deriv _ hd hz
  have f : wallForce (c 0) 1 = wallForce (c 0) 0 := by rw [wallForce_one, wallForce_zero, hr.1, hr.2]
  have s0 : side 0 = -1 := rfl
  have s1 : side 1 = 1 := rfl
  rw [f, s0, s1] at e1
  have pos : 0 < κ * (exp (2 * c 0 0) * φ 0 ^ 2 / (2 * e ^ 2)) := by positivity
  linarith

/-- **Where the force with the field is zero**: the two sides across the field are equal, and the square of each is that of the side along the field plus the strength `q` of the field. -/
theorem rest_with_field_iff {c : Fin 3 → ℝ} {p q : ℝ} (hq : 0 ≤ q) :
    (∀ i, wallForce c i + p + side i * (exp (2 * c 0) * q / 2) = 0) ↔ c 1 = c 2 ∧ exp (2 * c 1) - exp (2 * c 0) = q ∧ p = exp (2 * c 0) * exp (2 * c 1) / 2 := by
  have hX := Real.exp_pos (2 * c 0)
  have hY := Real.exp_pos (2 * c 1)
  have hW := Real.exp_pos (2 * c 2)
  have s0 : side 0 = -1 := rfl
  have s1 : side 1 = 1 := rfl
  have s2 : side 2 = 1 := rfl
  rw [all_three, wallForce_zero, wallForce_one, wallForce_two, s0, s1, s2]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hYW : exp (2 * c 1) = exp (2 * c 2) := by
      have k : (exp (2 * c 2) - exp (2 * c 1)) * (exp (2 * c 2) + exp (2 * c 1) - exp (2 * c 0)) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 k with h | h
      · linarith
      · exfalso
        have hX' : exp (2 * c 0) = exp (2 * c 1) + exp (2 * c 2) := by linarith
        have k2 : 2 * (exp (2 * c 1) * exp (2 * c 2)) + exp (2 * c 0) * q = 0 := by
          rw [hX'] at h0 h1 ⊢; linear_combination h1 - h0
        have := mul_pos hY hW
        have := mul_nonneg hX.le hq
        linarith
    have e12 : c 1 = c 2 := by have := Real.exp_injective hYW; linarith
    refine ⟨e12, ?_, ?_⟩
    · rw [← hYW] at h0 h1
      refine mul_left_cancel₀ hX.ne' ?_
      linear_combination h0 - h1
    · rw [← hYW] at h0 h1
      linear_combination (h0 + h1) / 2
  · rintro ⟨h12, hqe, hp⟩
    rw [← h12, hp, ← hqe]
    refine ⟨by ring, by ring, by ring⟩

/-- **A universe that stands still out of round, with light turning in it for ever.** The side along the field is `e^{a}`, the two across it are `e^{a'}`, the field is `A cos(Xt)` with `X = e^{2a}`, and `κA²/e² = e^{2a'} − e^{2a}`. With the matter and `Λ` of the two other conditions, Maxwell's and Einstein's equations hold at every event. -/
theorem standing_light {a a' A κ Λ ρ P e : ℝ} (he : e ≠ 0) (hA : κ * A ^ 2 / e ^ 2 = exp (2 * a') - exp (2 * a)) (h1 : κ * (ρ - P) / 2 + Λ = 1 / (2 * exp (2 * a'))) (h2 : κ * ρ + Λ = (2 * exp (2 * a') + exp (2 * a)) / (4 * exp (2 * a') ^ 2)) :
    IsYangMillsOn (mixmasterMetric fun i _ => (![a, a', a'] : Fin 3 → ℝ) i) (alongSide fun t => A * cos (exp (2 * a) * t)) (eulerSlab Set.univ) ∧
      EinsteinEquation (mixmasterMetric fun i _ => (![a, a', a'] : Fin 3 → ℝ) i) Λ κ (fun p => gaugeStress e (mixmasterMetric fun i _ => (![a, a', a'] : Fin 3 → ℝ) i) (alongSide fun t => A * cos (exp (2 * a) * t)) p + fluid (fun i _ => (![a, a', a'] : Fin 3 → ℝ) i) (fun _ => ρ) (fun _ => P) p) (eulerSlab Set.univ) := by
  set b : Fin 3 → ℝ → ℝ := fun i _ => (![a, a', a'] : Fin 3 → ℝ) i with hbd
  set φ : ℝ → ℝ := fun t => A * cos (exp (2 * a) * t) with hφd
  have hX := Real.exp_ne_zero (2 * a)
  have hY := Real.exp_ne_zero (2 * a')
  have hb : ∀ i, ContDiffOn ℝ 2 (b i) Set.univ := fun i => contDiffOn_const
  have hφ : ContDiffOn ℝ 2 φ Set.univ := by
    have : ContDiff ℝ 2 φ := contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    exact this.contDiffOn
  have hl : ∀ t, HasDerivAt (fun t : ℝ => exp (2 * a) * t) (exp (2 * a)) t := fun t => by simpa using (hasDerivAt_id t).const_mul (exp (2 * a))
  have b0 : ∀ t, b 0 t = a := fun t => rfl
  have hf : flux b φ = fun t => -(A * sin (exp (2 * a) * t)) := by
    funext t
    have d : deriv φ t = A * (-sin (exp (2 * a) * t) * exp (2 * a)) := ((hl t).cos.const_mul A).deriv
    rw [flux, d, b0 t]; field_simp
  refine ⟨(maxwell_iff isOpen_univ hb hφ).2 fun t _ => ?_, (einstein_light_iff isOpen_univ hb hφ he κ Λ _ _).2 fun t _ => ?_⟩
  · rw [hf, (((hl t).sin.const_mul A).fun_neg).deriv, b0 t, hφd]; ring
  · have hload : load e b φ t = exp (2 * a) * A ^ 2 / (2 * e ^ 2) := by
      rw [load, hf, b0 t, hφd]; simp only
      rw [show (A * cos (exp (2 * a) * t)) ^ 2 + (-(A * sin (exp (2 * a) * t))) ^ 2 = A ^ 2 * (sin (exp (2 * a) * t) ^ 2 + cos (exp (2 * a) * t) ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one]
    have hk : κ * load e b φ t = exp (2 * a) * (exp (2 * a') - exp (2 * a)) / 2 := by rw [hload, ← hA]; field_simp
    have db : ∀ i, deriv (b i) = fun _ => 0 := fun i => funext fun t => deriv_const _ _
    have d0 : dewitt (fun i => deriv (b i) t) = 0 := by simp only [db]; rw [dewitt_eq]; ring
    have hc : (fun k => b k t) = (![a, a', a'] : Fin 3 → ℝ) := rfl
    have hZ : exp (2 * ∑ k, b k t) = exp (2 * a) * exp (2 * a') ^ 2 := by
      rw [exp_two_sum fun k => b k t]; show exp (2 * a) * exp (2 * a') * exp (2 * a') = _; ring
    have c0 : (![a, a', a'] : Fin 3 → ℝ) 0 = a := rfl
    have c1 : (![a, a', a'] : Fin 3 → ℝ) 1 = a' := rfl
    have c2 : (![a, a', a'] : Fin 3 → ℝ) 2 = a' := rfl
    refine ⟨?_, fun i => ?_⟩
    · rw [d0, hc, wallPot_eq, c0, c1, c2, hZ, h2, mul_assoc 2 κ, hk]; field_simp; ring
    · have hp : push κ Λ ρ P (fun k => b k t) = exp (2 * a) * exp (2 * a') / 2 := by
        rw [push, hZ, h1]; field_simp
      have hside : ∀ i, κ * (side i * load e b φ t) = side i * (exp (2 * a) * (exp (2 * a') - exp (2 * a)) / 2) := fun i => by rw [← hk]; ring
      have hd : deriv (deriv (b i)) t = 0 := by rw [db]; exact deriv_const _ _
      have s0 : side 0 = -1 := rfl
      have s1 : side 1 = 1 := rfl
      have s2 : side 2 = 1 := rfl
      rw [hd, hside, hp, hc]
      revert i
      rw [all_three, wallForce_zero, wallForce_one, wallForce_two, c0, c1, c2, s0, s1, s2]
      refine ⟨fun _ => by ring, fun _ => by ring, fun _ => by ring⟩

/-- **For every two sizes `e^{a} < e^{a'}` there is such a universe**, at every coupling. -/
theorem out_of_round_rests {a a' κ e : ℝ} (haa : a < a') (hκ : 0 < κ) (he : e ≠ 0) :
    ∃ A Λ ρ P, A ≠ 0 ∧ 0 < κ * (ρ + P) ∧ EinsteinEquation (mixmasterMetric fun i _ => (![a, a', a'] : Fin 3 → ℝ) i) Λ κ (fun p => gaugeStress e (mixmasterMetric fun i _ => (![a, a', a'] : Fin 3 → ℝ) i) (alongSide fun t => A * cos (exp (2 * a) * t)) p +
      fluid (fun i _ => (![a, a', a'] : Fin 3 → ℝ) i) (fun _ => ρ) (fun _ => P) p) (eulerSlab Set.univ) ∧ IsYangMillsOn (mixmasterMetric fun i _ => (![a, a', a'] : Fin 3 → ℝ) i) (alongSide fun t => A * cos (exp (2 * a) * t)) (eulerSlab Set.univ) := by
  have hlt : 0 < exp (2 * a') - exp (2 * a) := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have hX := Real.exp_pos (2 * a)
  have hY := Real.exp_pos (2 * a')
  have hpos : 0 < (exp (2 * a') - exp (2 * a)) * e ^ 2 / κ := by positivity
  refine ⟨√((exp (2 * a') - exp (2 * a)) * e ^ 2 / κ), 1 / (2 * exp (2 * a')), exp (2 * a) / (4 * exp (2 * a') ^ 2) / κ, exp (2 * a) / (4 * exp (2 * a') ^ 2) / κ, (Real.sqrt_pos.2 hpos).ne', by positivity, ?_⟩
  have h := standing_light (a := a) (a' := a') (A := √((exp (2 * a') - exp (2 * a)) * e ^ 2 / κ)) (κ := κ) (Λ := 1 / (2 * exp (2 * a'))) (ρ := exp (2 * a) / (4 * exp (2 * a') ^ 2) / κ) (P := exp (2 * a) / (4 * exp (2 * a') ^ 2) / κ) he
    (by rw [Real.sq_sqrt hpos.le]; field_simp) (by rw [sub_self, mul_zero, zero_div, zero_add]) (by field_simp; ring)
  exact ⟨h.2, h.1⟩

end RH.MatterFlow

end

#print axioms RH.MatterFlow.field_breaks_round
#print axioms RH.MatterFlow.rest_with_field_iff
#print axioms RH.MatterFlow.standing_light
#print axioms RH.MatterFlow.out_of_round_rests
