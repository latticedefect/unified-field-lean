import Vendor.Whole.Dec25.ColeyProblems.Statements

/-!
# A plane wave of light in space is a flow of a fluid

Tom's reading, nugget 13 of `dag/plans/2027-01-02_fresh_start_nuggets.md`: the travelling photon in `ℝ³` solves the equations of Navier and Stokes with no pressure.

**What the tree had.** On the three-sphere light of one hand is a steady flow (`RH.LightVortex.light_flow`, `hand_steady`); a shear wave along one line (`RH.Friction.shear_flow`). Used here by name: the derivatives and the equations on `ℝ³` of `RH.ColeyProblems` (`pd`, `lap`, `divergence`, as in `IsNavierStokesSolution`).

`wave ν c k ε t x = (c/|k|) k + e^{−ν|k|²t} cos(⟨k, x⟩ − c|k|t) ε`: a wave with the wave vector `k` and the polarisation `ε` across it, in a fluid that runs along `k` with the speed `c`.

* **`photon_flows`**: for `⟨k, ε⟩ = 0` and `k ≠ 0` it solves the equations of Navier and Stokes with the viscosity `ν` and the pressure zero, at every time and place, for every `c`, also `c = 0`. `photon_keeps_volume`: its divergence is zero. `photon_smooth`.
* **`photon_is_light`**: without viscosity each of its components obeys the wave equation with the speed `c`, `∂_t² = c² Δ`: with divergence zero, a wave of light.

**What it teaches.** The term that makes a fluid hard, `(u·∇)u`, sees only change along the flow. A wave of light changes along `k` and points across it, so it does not push itself. Friction only makes it fade, the faster the shorter it is.

**What it is not.** A solution in the sense of `IsNavierStokesSolution`: that one asks for finite energy, and a plane wave has the same size everywhere in space, so its energy is infinite (not proved here). Nothing follows for the open problem. Two waves with different `k` are in general no solution together.

**Triviality check.** The quadratic term is zero because `⟨k, ε⟩ = 0`, and the speed `c` is a change to a moving frame. Known.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.TravellingPhoton

open RH.ColeyProblems
open scoped InnerProductSpace ContDiff

/-- **A plane wave in a fluid that runs along it.** -/
def wave (ν c : ℝ) (k ε : E3) (t : ℝ) (x : E3) : E3 := (c / ‖k‖) • k + (Real.exp (-(ν * ‖k‖ ^ 2 * t)) * Real.cos (⟪k, x⟫_ℝ - c * ‖k‖ * t)) • ε

theorem wave_apply (ν c : ℝ) (k ε : E3) (t : ℝ) (x : E3) (i : Fin 3) :
    wave ν c k ε t x i = c / ‖k‖ * k i + Real.exp (-(ν * ‖k‖ ^ 2 * t)) * Real.cos (⟪k, x⟫_ℝ - c * ‖k‖ * t) * ε i := by
  simp [wave]

theorem norm_coord (k : E3) : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = ‖k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

theorem inner_coord (k ε : E3) : k 0 * ε 0 + k 1 * ε 1 + k 2 * ε 2 = ⟪k, ε⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

theorem slope (k x : E3) (b : ℝ) : HasFDerivAt (fun y : E3 => ⟪k, y⟫_ℝ - b) (innerSL ℝ k) x := (innerSL ℝ k).hasFDerivAt.sub_const b

theorem pd_cos (k x : E3) (C a b e : ℝ) (j : Fin 3) : pd j (fun y => C + a * Real.cos (⟪k, y⟫_ℝ - b) * e) x = -(a * Real.sin (⟪k, x⟫_ℝ - b) * k j * e) := by
  have h := (((slope k x b).cos.const_mul a).mul_const e).const_add C
  rw [pd, h.fderiv]
  simp [EuclideanSpace.inner_single_right]; ring

theorem pd_sin (k x : E3) (a b e : ℝ) (j : Fin 3) : pd j (fun y => -(a * Real.sin (⟪k, y⟫_ℝ - b) * k j * e)) x = -(a * Real.cos (⟪k, x⟫_ℝ - b) * k j ^ 2 * e) := by
  have h := (((((slope k x b).sin.const_mul a).mul_const (k j)).mul_const e)).fun_neg
  rw [pd, h.fderiv]
  simp [EuclideanSpace.inner_single_right]; ring

theorem pd_wave (ν c : ℝ) (k ε : E3) (t : ℝ) (x : E3) (i j : Fin 3) :
    pd j (fun y => wave ν c k ε t y i) x = -(Real.exp (-(ν * ‖k‖ ^ 2 * t)) * Real.sin (⟪k, x⟫_ℝ - c * ‖k‖ * t) * k j * ε i) := by
  simp only [wave_apply]; exact pd_cos k x _ _ _ _ j

theorem lap_wave (ν c : ℝ) (k ε : E3) (t : ℝ) (x : E3) (i : Fin 3) :
    lap (fun y => wave ν c k ε t y i) x = -(Real.exp (-(ν * ‖k‖ ^ 2 * t)) * Real.cos (⟪k, x⟫_ℝ - c * ‖k‖ * t) * ‖k‖ ^ 2 * ε i) := by
  have e : ∀ j, pd j (pd j fun y => wave ν c k ε t y i) x = -(Real.exp (-(ν * ‖k‖ ^ 2 * t)) * Real.cos (⟪k, x⟫_ℝ - c * ‖k‖ * t) * k j ^ 2 * ε i) := fun j => by
    rw [show (pd j fun y => wave ν c k ε t y i) = fun y => -(Real.exp (-(ν * ‖k‖ ^ 2 * t)) * Real.sin (⟪k, y⟫_ℝ - c * ‖k‖ * t) * k j * ε i) from funext fun y => pd_wave ν c k ε t y i j]
    exact pd_sin k x _ _ _ j
  rw [lap, Fin.sum_univ_three, e, e, e, ← norm_coord k]; ring

theorem wave_time (ν c : ℝ) (k ε : E3) (t : ℝ) (x : E3) (i : Fin 3) :
    HasDerivAt (fun s => wave ν c k ε s x i) (Real.exp (-(ν * ‖k‖ ^ 2 * t)) * (-(ν * ‖k‖ ^ 2) * Real.cos (⟪k, x⟫_ℝ - c * ‖k‖ * t) + c * ‖k‖ * Real.sin (⟪k, x⟫_ℝ - c * ‖k‖ * t)) * ε i) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(ν * ‖k‖ ^ 2 * s))) (Real.exp (-(ν * ‖k‖ ^ 2 * t)) * -(ν * ‖k‖ ^ 2)) t := by
    simpa using (((hasDerivAt_id t).const_mul (ν * ‖k‖ ^ 2)).neg).exp
  have h2 : HasDerivAt (fun s : ℝ => ⟪k, x⟫_ℝ - c * ‖k‖ * s) (-(c * ‖k‖)) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * ‖k‖)).const_sub ⟪k, x⟫_ℝ
  have h := ((h1.mul h2.cos).mul_const (ε i)).const_add (c / ‖k‖ * k i)
  simp only [wave_apply]
  exact h.congr_deriv (by ring)

/-- **The plane wave solves the equations of Navier and Stokes with no pressure.** -/
theorem photon_flows (ν c : ℝ) {k ε : E3} (hk : k ≠ 0) (h : ⟪k, ε⟫_ℝ = 0) (t : ℝ) (x : E3) (i : Fin 3) :
    deriv (fun s => wave ν c k ε s x i) t + ∑ j, wave ν c k ε t x j * pd j (fun y => wave ν c k ε t y i) x =
      ν * lap (fun y => wave ν c k ε t y i) x - pd i (fun _ => (0 : ℝ)) x := by
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  have h0 : pd i (fun _ : E3 => (0 : ℝ)) x = 0 := by simp [pd]
  have hc : c / ‖k‖ * ‖k‖ ^ 2 = c * ‖k‖ := by field_simp
  have n := norm_coord k
  have o := inner_coord k ε
  rw [h] at o
  rw [(wave_time ν c k ε t x i).deriv, h0, lap_wave, Fin.sum_univ_three, pd_wave, pd_wave, pd_wave]
  simp only [wave_apply]
  generalize Real.exp (-(ν * ‖k‖ ^ 2 * t)) = a
  generalize Real.sin (⟪k, x⟫_ℝ - c * ‖k‖ * t) = S
  generalize Real.cos (⟪k, x⟫_ℝ - c * ‖k‖ * t) = C
  linear_combination (-(a * S * ε i)) * hc - (c / ‖k‖ * a * S * ε i) * n - (a * C * a * S * ε i) * o

/-- Its divergence is zero. -/
theorem photon_keeps_volume (ν c : ℝ) {k ε : E3} (h : ⟪k, ε⟫_ℝ = 0) (t : ℝ) (x : E3) : divergence (wave ν c k ε t) x = 0 := by
  have o := inner_coord k ε
  rw [h] at o
  rw [divergence, Fin.sum_univ_three, pd_wave, pd_wave, pd_wave]
  linear_combination (-(Real.exp (-(ν * ‖k‖ ^ 2 * t)) * Real.sin (⟪k, x⟫_ℝ - c * ‖k‖ * t))) * o

theorem photon_smooth (ν c : ℝ) (k ε : E3) : ContDiff ℝ ∞ fun z : ℝ × E3 => wave ν c k ε z.1 z.2 := by
  unfold wave
  have h1 : ContDiff ℝ ∞ fun z : ℝ × E3 => Real.exp (-(ν * ‖k‖ ^ 2 * z.1)) := Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).neg)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × E3 => Real.cos (⟪k, z.2⟫_ℝ - c * ‖k‖ * z.1) :=
    Real.contDiff_cos.comp ((contDiff_const.inner ℝ contDiff_snd).sub (contDiff_const.mul contDiff_fst))
  exact contDiff_const.add ((h1.mul h2).smul contDiff_const)

/-- **Without viscosity it is light**: each component obeys the wave equation with the speed `c`. -/
theorem photon_is_light (c : ℝ) (k ε : E3) (t : ℝ) (x : E3) (i : Fin 3) :
    deriv (deriv fun s => wave 0 c k ε s x i) t = c ^ 2 * lap (fun y => wave 0 c k ε t y i) x := by
  have e : (deriv fun s => wave 0 c k ε s x i) = fun s => c * ‖k‖ * Real.sin (⟪k, x⟫_ℝ - c * ‖k‖ * s) * ε i := funext fun s => by
    rw [(wave_time 0 c k ε s x i).deriv]; simp
  have h2 : HasDerivAt (fun s : ℝ => ⟪k, x⟫_ℝ - c * ‖k‖ * s) (-(c * ‖k‖)) t := by
    simpa using ((hasDerivAt_id t).const_mul (c * ‖k‖)).const_sub ⟪k, x⟫_ℝ
  rw [e, ((h2.sin.const_mul (c * ‖k‖)).mul_const (ε i)).deriv, lap_wave]
  simp; ring

end RH.NightLight.TravellingPhoton

#print axioms RH.NightLight.TravellingPhoton.photon_flows
#print axioms RH.NightLight.TravellingPhoton.photon_keeps_volume
#print axioms RH.NightLight.TravellingPhoton.photon_smooth
#print axioms RH.NightLight.TravellingPhoton.photon_is_light
