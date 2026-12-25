import Vendor.Whole.Dec25.RootIILimit.PlanckLattice
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy

/-!
# Cardy's formula of the hole is the thermal entropy of the free lattice at two temperatures

The free lattice of `PlanckLattice.lean` with the modes that move one way at the temperature `T_L` and those that move the other way at `T_R` (`moverEnt`).

* **`mover_limit`**: as `n → ∞` the entropy tends to `contMover`, the two sums over the frequencies of the circle. **`mover_density`**: per unit length of a long circle it is
  `(π/6)(T_L + T_R)/e^{−τ}`.
* **`cardy_density`**: at `τ = 0` (speed one) and per `2π` of length it is `(π²/3)(T_L + T_R)`: `RH.FabricEntropy.cardy` with `c = 1`.
* **`hole_entropy`**: for the hole of `λ > 0`, `λ² ≥ 4q`: `c` times the entropy per `2π` of length, at the hole's temperatures `tL`, `tR` and with `c = 12J`, tends to `cardy = A/4` (`cardy_eq_area`).
* **`hole_entropy_lt`**: on a circle of the finite length `L` the same number is strictly below `A/4`. `hole_entropy_fields`: with `N` equal fields when `c = N` is a whole number.

**What is matched and what is not.** Matched: the function `(π²/3)(T_L + T_R)` of two temperatures, and its constant, which `cardy` has as a definition and which here comes from `∑ 1/n²` and the spacing
of the modes. Not derived: that the hole is this gas; `c = 12J` (a definition in `FabricEntropy.lean`, and in general not a whole number); the temperatures (definitions in `KerrCFT.lean`). The equality `= A/4` is
`cardy_eq_area`, an identity of those definitions; `hole_entropy` holds with any `c` and any two temperatures in the place of the hole's, with `(π²/3) c (T_L + T_R)` on the right: the hole enters only through
`cardy_eq_area`.

Used by name: `cardy`, `charge`, `cardy_eq_area` (`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean`), `tL`, `tR`, `twoPi_tL_hole`, `twoPi_tR_hole` (`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`),
`PlanckLattice.lean`. New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Planck

open Set Filter Topology MeasureTheory RH.GravityLaw.RootIILimit.Heat RH.FabricEntropy RH.KerrCFT

/-- The entropy of the lattice of `n + 1` points with the two directions of motion at the temperatures `TL` and `TR`. -/
def moverEnt (L τ TL TR : ℝ) (n : ℕ) : ℝ := upSum entF L τ TL n + downSum entF L τ TR n

/-- The entropy of the circle with the two directions at `TL` and `TR`. -/
def contMover (L τ TL TR : ℝ) : ℝ := ∑' k : ℕ, entF (contW L τ k / TL) + ∑' k : ℕ, entF (contW L τ k / TR)

/-- At equal temperatures it is the entropy of `PlanckLattice.lean`. -/
theorem moverEnt_self (L τ T : ℝ) (n : ℕ) : moverEnt L τ T T n = latEnt L τ T n := up_add_down _ _ _ _ _

theorem entF_zero : entF 0 = 0 := by simp [entF, bose, entr]

/-- **The limit of many points**, for temperatures that may be `0`. -/
theorem mover_limit {L : ℝ} (hL : 0 < L) (τ : ℝ) {TL TR : ℝ} (hl : 0 ≤ TL) (hr : 0 ≤ TR) : Tendsto (moverEnt L τ TL TR) atTop (𝓝 (contMover L τ TL TR)) := by
  refine Tendsto.add ?_ ?_
  · rcases hl.eq_or_lt with rfl | h
    · have e : upSum entF L τ 0 = fun _ => 0 := funext fun n => by simp [upSum, entF_zero]
      simp [e, entF_zero]
    · exact tendsto_up nice_entF hL τ h
  · rcases hr.eq_or_lt with rfl | h
    · have e : downSum entF L τ 0 = fun _ => 0 := funext fun n => by simp [downSum, entF_zero]
      simp [e, entF_zero]
    · exact tendsto_down nice_entF hL τ h

theorem one_density (τ : ℝ) {T : ℝ} (hT : 0 ≤ T) : Tendsto (fun L => (∑' k : ℕ, entF (contW L τ k / T)) / L) atTop (𝓝 (Real.pi / 6 * T / Real.exp (-τ))) := by
  rcases hT.eq_or_lt with rfl | h
  · simp [entF_zero]
  · have k := cont_density nice_entF τ h
    rw [integral_entF.2] at k
    refine k.trans (le_of_eq ?_)
    have := Real.pi_pos.ne'
    congr 1; rw [Real.exp_neg]; field_simp; ring

/-- **The entropy per unit length of a long circle, at two temperatures.** -/
theorem mover_density (τ : ℝ) {TL TR : ℝ} (hl : 0 ≤ TL) (hr : 0 ≤ TR) :
    Tendsto (fun L => contMover L τ TL TR / L) atTop (𝓝 (Real.pi / 6 * (TL + TR) / Real.exp (-τ))) := by
  have h := (one_density τ hl).add (one_density τ hr)
  rw [← add_div, ← mul_add] at h
  exact h.congr fun L => by rw [contMover, add_div]

/-- **Cardy's formula with `c = 1`**: at speed one, the entropy per `2π` of length is `(π²/3)(T_L + T_R)`. -/
theorem cardy_density {TL TR : ℝ} (hl : 0 ≤ TL) (hr : 0 ≤ TR) :
    Tendsto (fun L => 2 * Real.pi / L * contMover L 0 TL TR) atTop (𝓝 (Real.pi ^ 2 / 3 * (1 * TL + 1 * TR))) := by
  have h := (mover_density 0 hl hr).const_mul (2 * Real.pi)
  rw [neg_zero, Real.exp_zero, div_one] at h
  rw [show Real.pi ^ 2 / 3 * (1 * TL + 1 * TR) = 2 * Real.pi * (Real.pi / 6 * (TL + TR)) by ring]
  exact h.congr fun L => by ring

theorem one_lt {L : ℝ} (hL : 0 < L) {T : ℝ} (hT : 0 < T) : 2 * Real.pi / L * ∑' k : ℕ, entF (contW L 0 k / T) < Real.pi ^ 2 / 3 * T := by
  have h := cont_lt nice_entF hL 0 hT
  rw [integral_entF.2, Real.exp_zero] at h
  have hp := Real.pi_pos
  calc _ < 2 * Real.pi / L * (L * (T * 1 / (2 * Real.pi)) * (Real.pi ^ 2 / 3)) := by gcongr
    _ = _ := by field_simp

/-- The temperatures of the hole of `λ > 0`: `T_L > 0`, `T_R ≥ 0`. -/
theorem hole_temps {q lam : ℝ} (hq : 0 < q) (hlam : 0 < lam) : 0 < tL (lam / 4) (√q / 2) ∧ 0 ≤ tR (lam / 4) (√q / 2) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hp : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
  constructor
  · refine pos_of_mul_pos_right ?_ hp.le
    rw [twoPi_tL_hole hq]; positivity
  · refine nonneg_of_mul_nonneg_right ?_ hp
    rw [twoPi_tR_hole hq lam]; positivity

/-- **The entropy of the fabric's hole, a quarter of its area, is the thermal entropy of `c = 12J` fields of the lattice at the hole's two temperatures**, per `2π` of length: first the number of points
grows (`mover_limit`), then the length. -/
theorem hole_entropy {q lam : ℝ} (hq : 0 < q) (hlam : 0 < lam) (h : 4 * q ≤ lam ^ 2) :
    (∀ L : ℝ, 0 < L → Tendsto (fun n => charge (lam / 4) (√q / 2) * (2 * Real.pi / L * moverEnt L 0 (tL (lam / 4) (√q / 2)) (tR (lam / 4) (√q / 2)) n)) atTop
        (𝓝 (charge (lam / 4) (√q / 2) * (2 * Real.pi / L * contMover L 0 (tL (lam / 4) (√q / 2)) (tR (lam / 4) (√q / 2)))))) ∧
      Tendsto (fun L => charge (lam / 4) (√q / 2) * (2 * Real.pi / L * contMover L 0 (tL (lam / 4) (√q / 2)) (tR (lam / 4) (√q / 2)))) atTop (𝓝 (cardy (lam / 4) (√q / 2))) ∧
      cardy (lam / 4) (√q / 2) = area (lam / 4) (√q / 2) / 4 := by
  obtain ⟨h1, h2⟩ := hole_temps hq hlam
  refine ⟨fun L hL => ((mover_limit hL 0 h1.le h2).const_mul _).const_mul _, ?_, (cardy_eq_area hq h).1⟩
  have k := (cardy_density h1.le h2).const_mul (charge (lam / 4) (√q / 2))
  refine k.trans (le_of_eq ?_)
  congr 1; rw [cardy]; ring

/-- **On a circle of finite length the thermal entropy stays below a quarter of the area.** -/
theorem hole_entropy_lt {q lam : ℝ} (hq : 0 < q) (hlam : 0 < lam) (h : 4 * q ≤ lam ^ 2) {L : ℝ} (hL : 0 < L) :
    charge (lam / 4) (√q / 2) * (2 * Real.pi / L * contMover L 0 (tL (lam / 4) (√q / 2)) (tR (lam / 4) (√q / 2))) < area (lam / 4) (√q / 2) / 4 := by
  obtain ⟨h1, h2⟩ := hole_temps hq hlam
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hc : 0 < charge (lam / 4) (√q / 2) := by unfold charge angMom; positivity
  have k1 := one_lt hL h1
  have k2 : 2 * Real.pi / L * ∑' k : ℕ, entF (contW L 0 k / tR (lam / 4) (√q / 2)) ≤ Real.pi ^ 2 / 3 * tR (lam / 4) (√q / 2) := by
    rcases h2.eq_or_lt with h0 | h0
    · rw [← h0]; simp [entF_zero]
    · exact (one_lt hL h0).le
  rw [← (cardy_eq_area hq h).1, cardy, contMover, mul_add]
  calc _ < charge (lam / 4) (√q / 2) * (Real.pi ^ 2 / 3 * tL (lam / 4) (√q / 2) + Real.pi ^ 2 / 3 * tR (lam / 4) (√q / 2)) := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le k1 k2) hc
    _ = _ := by ring

/-- When `12J` is a whole number `N`: `N` equal fields. -/
theorem hole_entropy_fields {q lam : ℝ} (hq : 0 < q) (hlam : 0 < lam) (h : 4 * q ≤ lam ^ 2) {N : ℕ} (hN : (N : ℝ) = charge (lam / 4) (√q / 2)) :
    Tendsto (fun L => 2 * Real.pi / L * ∑ _i : Fin N, contMover L 0 (tL (lam / 4) (√q / 2)) (tR (lam / 4) (√q / 2))) atTop (𝓝 (area (lam / 4) (√q / 2) / 4)) := by
  obtain ⟨-, h2, h3⟩ := hole_entropy hq hlam h
  rw [← h3]
  refine h2.congr fun L => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN]; ring

end RH.GravityLaw.RootIILimit.Planck

#print axioms RH.GravityLaw.RootIILimit.Planck.mover_limit
#print axioms RH.GravityLaw.RootIILimit.Planck.cardy_density
#print axioms RH.GravityLaw.RootIILimit.Planck.hole_entropy
#print axioms RH.GravityLaw.RootIILimit.Planck.hole_entropy_lt
#print axioms RH.GravityLaw.RootIILimit.Planck.hole_entropy_fields
