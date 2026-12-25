import Vendor.Whole.Dec25.RootIILimit.CausalWave
import Vendor.Whole.Dec25.RootIILimit.ConeGrad

/-!
# The classical lattice wave map into the half plane: energy does not leave the Gowdy cone, whatever the size of the field

The classical equations of the lattice whose Hamiltonian is `(ħN/2) ∑_j (|p_j|² + (e^{−2t}/ħ²) d(z_j, z_{j+1})²)`, `N = (n+1)/L` (rate and `eps` of the Gowdy lattice, `gRen_rate`, `gRen_eps`, with
`Z = 1`; with a renormalisation `ħ` is `ħZ`). The velocity is `v = ħN p`, so `∇_t v_j = −(N²/2) e^{−2t} ∇_j (d(z_j, z_{j+1})² + d(z_j, z_{j−1})²)`: `ħ` drops out, and **the lapse needs no renormalisation**
in the classical equations.

* `IsLatticeWaveMap`: these equations, with the velocity in the frame `y ∂_x`, `y ∂_y` of the half plane: `x' = y a`, `y' = y b`, `a' = ab − (N²/2)e^{−2t} G_x`, `b' = −a² − (N²/2)e^{−2t} G_y`.
* `waveMap_energy_le`: for weights `q_j ≥ 0`, `(q_j − q_{j+1})² ≤ S² q_j q_{j+1}`, the weighted energy `∑ q_j² |v_j|² + e^{−2t} ∑ q_j q_{j+1} (N d(z_j, z_{j+1}))²` grows by at most the factor
  `exp (2NS (e^{−σ} − e^{−t}))`. It is the bound of `energy_le` for the linear lattice, with the same constant, and there is **no bound on `d`**: the current is at most `2d |v|` by `pairing_le`.
* **`waveMap_causal`**: start all points at one point of the half plane, with velocities bounded and supported in an arc. The energy per length at the points of an arc farther than
  `GowdyField.cone t σ` tends to `0` as the number of points grows. So the cone is the cone of the Gowdy metric, exactly as in `GowdyField.cone`, not a multiple.
* `waveMap_of_linear`: the solutions of the linear lattice are the solutions on the geodesic `x = 0`, `y = e^φ` (the polarised Gowdy metrics); so with `exists_linear` the equations have solutions
  (`exists_waveMap`), and the statements are about something.

What is not here: two solutions that differ in an arc, over a common solution that is not constant (that needs the second derivatives of `d²`); solutions that meet the walls of the table: a reflection
keeps `|v|`, so the energy does not see it, but the reflected equations are not written. The cone is an upper bound: nothing says that energy reaches its edge.

Used by name: `flux_le`, `exp_sub_sq_le`, `farD`, `farD_step`, `farD_zero`, `farD_ge`, `growth`, `tendsto_growth`, `IsLinearWave`, `exists_linear` (`CausalWave.lean`), `Apart`,
`GowdyField.cone`; `sqd`, `pairing_le`, `rho_mul` (`ConeGrad.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology

/-! ## 1. A growth bound with an error -/

/-- **If `E' ≤ c e^{−t} E + η` then `E` grows by the factor `exp (c (e^{−σ} − e^{−t}))`, up to the error.** -/
theorem cone_gronwall {E E' : ℝ → ℝ} {σ τ c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (hd : ∀ t ∈ Icc σ τ, HasDerivWithinAt E (E' t) (Icc σ τ) t)
    (h : ∀ t ∈ Icc σ τ, E' t ≤ c * Real.exp (-t) * E t + η) {t : ℝ} (ht : t ∈ Icc σ τ) :
    E t ≤ E σ * Real.exp (c * (Real.exp (-σ) - Real.exp (-t))) + η * (t - σ) * Real.exp (c * Real.exp (-σ)) := by
  have he : ∀ t, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := fun t => ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
  set K := η * Real.exp (c * Real.exp (-σ)) with hK
  have hg : ∀ t ∈ Icc σ τ, HasDerivWithinAt (fun t => E t * Real.exp (c * Real.exp (-t)) - K * t)
      ((E' t - c * Real.exp (-t) * E t) * Real.exp (c * Real.exp (-t)) - K) (Icc σ τ) t := fun t ht => by
    refine (((hd t ht).mul ((((he t).const_mul c).exp).hasDerivWithinAt)).sub ((hasDerivAt_id t).const_mul K).hasDerivWithinAt).congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun t => E t * Real.exp (c * Real.exp (-t)) - K * t) (Icc σ τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc σ τ) (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have h1 := h t (interior_subset ht)
    have h2 : Real.exp (c * Real.exp (-t)) ≤ Real.exp (c * Real.exp (-σ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(interior_subset ht).1])) hc)
    have h3 : (E' t - c * Real.exp (-t) * E t) * Real.exp (c * Real.exp (-t)) ≤ η * Real.exp (c * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_left h2 hη
    linarith
  have h1 := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  beta_reduce at h1
  have h2 : E t * Real.exp (c * Real.exp (-t)) ≤ E σ * Real.exp (c * Real.exp (-σ)) + K * (t - σ) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(c * Real.exp (-t)))).le
  have e1 : Real.exp (c * Real.exp (-t)) * Real.exp (-(c * Real.exp (-t))) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (c * Real.exp (-σ)) * Real.exp (-(c * Real.exp (-t))) = Real.exp (c * (Real.exp (-σ) - Real.exp (-t))) := by rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-(c * Real.exp (-t))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (Real.exp_pos _).le))
  have h5 : 0 ≤ K * (t - σ) := mul_nonneg (mul_nonneg hη (Real.exp_pos _).le) (by linarith [ht.1])
  calc E t = E t * Real.exp (c * Real.exp (-t)) * Real.exp (-(c * Real.exp (-t))) := by rw [mul_assoc, e1, mul_one]
    _ ≤ _ := h3
    _ = E σ * Real.exp (c * (Real.exp (-σ) - Real.exp (-t))) + K * (t - σ) * Real.exp (-(c * Real.exp (-t))) := by rw [add_mul, mul_assoc, e2]
    _ ≤ E σ * Real.exp (c * (Real.exp (-σ) - Real.exp (-t))) + K * (t - σ) * 1 := by gcongr
    _ = _ := by rw [hK]; ring

/-- `flux_le` with the absolute value of the difference of the weights. -/
theorem flux_abs_le {N S u q q' δ P P' : ℝ} (hN : 0 ≤ N) (hS : 0 ≤ S) (hu : 0 ≤ u) (hq : 0 ≤ q) (hq' : 0 ≤ q') (h : (q - q') ^ 2 ≤ S ^ 2 * (q * q')) :
    2 * u ^ 2 * N * δ * |q - q'| * (P + P') ≤ N * S * u * (2 * (u ^ 2 * (q * q' * δ ^ 2)) + P ^ 2 + P' ^ 2) := by
  rcases abs_choice (q - q') with e | e <;> rw [e]
  · exact flux_le hN hS hu hq hq' h
  · have := flux_le (δ := -δ) (P := P) (P' := P') hN hS hu hq hq' h
    rw [neg_sq] at this
    linarith

/-! ## 2. The equations -/

/-- The component `Im z ∂_x` of the hyperbolic gradient of `z ↦ d(z, w)²`. -/
def gx (z w : ℍ) : ℝ := z.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (1, 0)

/-- The component `Im z ∂_y`. -/
def gy (z w : ℍ) : ℝ := z.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (Complex.I, 0)

theorem gxy_le (z w : ℍ) (a b : ℝ) : |gx z w * a + gy z w * b| ≤ 2 * dist z w * √(a ^ 2 + b ^ 2) := pairing_le z w a b

/-- **The classical lattice wave map of the Gowdy metrics on `n + 1` points of a circle of length `L`**, on the times `[σ, τ]`. `(a, b)` is the velocity in the orthonormal frame `y∂_x`, `y∂_y`. -/
structure IsLatticeWaveMap (L : ℝ) (n : ℕ) (σ τ : ℝ) (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ) : Prop where
  dx : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => (z t j).re) ((z t j).im * a t j) (Icc σ τ) t
  dy : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => (z t j).im) ((z t j).im * b t j) (Icc σ τ) t
  da : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => a t j) (a t j * b t j -
    (((n : ℝ) + 1) / L) ^ 2 / 2 * Real.exp (-t) ^ 2 * (gx (z t j) (z t (finRotate (n + 1) j)) + gx (z t j) (z t ((finRotate (n + 1)).symm j)))) (Icc σ τ) t
  db : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => b t j) (-(a t j) ^ 2 -
    (((n : ℝ) + 1) / L) ^ 2 / 2 * Real.exp (-t) ^ 2 * (gy (z t j) (z t (finRotate (n + 1) j)) + gy (z t j) (z t ((finRotate (n + 1)).symm j)))) (Icc σ τ) t

/-- The derivative of a bond along moving points. -/
theorem hasDeriv_bond {s : Set ℝ} {z w : ℝ → ℍ} {a b a' b' t : ℝ} (h1 : HasDerivWithinAt (fun t => (z t).re) ((z t).im * a) s t)
    (h2 : HasDerivWithinAt (fun t => (z t).im) ((z t).im * b) s t) (h3 : HasDerivWithinAt (fun t => (w t).re) ((w t).im * a') s t)
    (h4 : HasDerivWithinAt (fun t => (w t).im) ((w t).im * b') s t) :
    HasDerivWithinAt (fun t => dist (z t) (w t) ^ 2) (gx (z t) (w t) * a + gy (z t) (w t) * b + (gx (w t) (z t) * a' + gy (w t) (z t) * b')) s t := by
  have c : ∀ {z : ℝ → ℍ} {a b : ℝ}, HasDerivWithinAt (fun t => (z t).re) ((z t).im * a) s t → HasDerivWithinAt (fun t => (z t).im) ((z t).im * b) s t →
      HasDerivWithinAt (fun t => (z t : ℂ)) (((z t).im * a) • (1 : ℂ) + ((z t).im * b) • Complex.I) s t := fun {z a b} h1 h2 => by
    have e : (fun t => (z t : ℂ)) = fun t => (z t).re • (1 : ℂ) + (z t).im • Complex.I := funext fun t => by
      apply Complex.ext <;> simp
    rw [e]
    exact (h1.smul_const (1 : ℂ)).add (h2.smul_const Complex.I)
  have hp := coe_mem_upp (z t) (w t)
  have k := (hasFDerivAt_sqd hp).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t ((c h1 h2).prodMk (c h3 h4))
  have e1 : (sqd ∘ fun t => ((z t : ℂ), (w t : ℂ))) = fun t => dist (z t) (w t) ^ 2 := funext fun t => sqd_coe _ _
  rw [e1] at k
  refine k.congr_deriv ?_
  have e2 : (((z t).im * a) • (1 : ℂ) + ((z t).im * b) • Complex.I, ((w t).im * a') • (1 : ℂ) + ((w t).im * b') • Complex.I) =
      ((z t).im * a) • ((1, 0) : ℂ × ℂ) + ((z t).im * b) • ((Complex.I, 0) : ℂ × ℂ) + (((w t).im * a') • ((0, 1) : ℂ × ℂ) + ((w t).im * b') • ((0, Complex.I) : ℂ × ℂ)) := by
    simp
  rw [e2, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, fderiv_sqd_snd hp, fderiv_sqd_snd hp]
  simp only [gx, gy, smul_eq_mul, Prod.swap_prod_mk]
  ring

/-! ## 3. The energy -/

section energy

variable {L : ℝ} {n : ℕ} {σ τ : ℝ} {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ}

/-- The energy of the wave map with the weights `q`: the kinetic energy at the points and the bonds. -/
def wmEnergy (L : ℝ) (q : Fin (n + 1) → ℝ) (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j, (q j ^ 2 * (a t j ^ 2 + b t j ^ 2) + Real.exp (-t) ^ 2 * (q j * q (finRotate (n + 1) j) * (((n : ℝ) + 1) / L * dist (z t j) (z t (finRotate (n + 1) j))) ^ 2))

/-- **The weighted energy of the lattice wave map grows no faster than the light cone of the Gowdy metric, with no bound on the field.** -/
theorem waveMap_energy_le (hL : 0 < L) (hw : IsLatticeWaveMap L n σ τ z a b) {q : Fin (n + 1) → ℝ} {S : ℝ} (hS : 0 ≤ S) (hq : ∀ j, 0 ≤ q j)
    (h : ∀ j, (q j - q (finRotate (n + 1) j)) ^ 2 ≤ S ^ 2 * (q j * q (finRotate (n + 1) j))) {t : ℝ} (ht : t ∈ Icc σ τ) :
    wmEnergy L q z a b t ≤ wmEnergy L q z a b σ * Real.exp (2 * ((n + 1) / L * S) * (Real.exp (-σ) - Real.exp (-t))) := by
  set N : ℝ := ((n : ℝ) + 1) / L with hN
  have hN0 : 0 < N := by positivity
  set ρ := finRotate (n + 1) with hρ
  -- the derivative of the bond from `j` to `k` along the velocity at `j`
  set pp : ℝ → Fin (n + 1) → Fin (n + 1) → ℝ := fun t j k => gx (z t j) (z t k) * a t j + gy (z t j) (z t k) * b t j with hpp
  set E' : ℝ → ℝ := fun t => ∑ j, (-(q j ^ 2 * (N ^ 2 * Real.exp (-t) ^ 2 * (pp t j (ρ j) + pp t j (ρ.symm j)))) +
    (2 * Real.exp (-t) * -Real.exp (-t) * (q j * q (ρ j) * (N * dist (z t j) (z t (ρ j))) ^ 2) + Real.exp (-t) ^ 2 * (q j * q (ρ j) * (N ^ 2 * (pp t j (ρ j) + pp t (ρ j) j))))) with hE'
  have he : ∀ t, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := fun t => ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
  have hd : ∀ t ∈ Icc σ τ, HasDerivWithinAt (wmEnergy L q z a b) (E' t) (Icc σ τ) t := fun t ht => by
    refine HasDerivWithinAt.fun_sum fun j _ => ?_
    have k1 := (((hw.da t ht j).pow 2).add ((hw.db t ht j).pow 2)).const_mul (q j ^ 2)
    have k2 := hasDeriv_bond (hw.dx t ht j) (hw.dy t ht j) (hw.dx t ht (ρ j)) (hw.dy t ht (ρ j))
    have k3 := (((he t).hasDerivWithinAt (s := Icc σ τ)).pow 2).mul ((k2.const_mul (N ^ 2)).const_mul (q j * q (ρ j)))
    have k4 := k1.add k3
    refine (k4.congr_deriv ?_).congr (fun r _ => ?_) ?_
    · simp only [hpp, Pi.pow_apply]
      push_cast
      ring
    · simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
      ring
    · simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
      ring
  have hle : ∀ t ∈ Icc σ τ, E' t ≤ 2 * (N * S) * Real.exp (-t) * wmEnergy L q z a b t + 0 := fun t _ => by
    set u := Real.exp (-t) with hu
    have hu0 : 0 < u := Real.exp_pos _
    set P : Fin (n + 1) → ℝ := fun j => √(a t j ^ 2 + b t j ^ 2) with hP
    have hP2 : ∀ j, P j ^ 2 = a t j ^ 2 + b t j ^ 2 := fun j => Real.sq_sqrt (by positivity)
    -- summation by parts
    have e1 : ∑ j, q j ^ 2 * (N ^ 2 * u ^ 2 * pp t j (ρ.symm j)) = ∑ j, q (ρ j) ^ 2 * (N ^ 2 * u ^ 2 * pp t (ρ j) j) := by
      rw [← Equiv.sum_comp ρ]
      simp only [Equiv.symm_apply_apply]
    have e3 : E' t = ∑ j, (u ^ 2 * N ^ 2 * (q (ρ j) - q j) * (q j * pp t j (ρ j) - q (ρ j) * pp t (ρ j) j) -
        2 * u ^ 2 * (q j * q (ρ j) * (N * dist (z t j) (z t (ρ j))) ^ 2)) := by
      have e4 : E' t = ∑ j, (-(q j ^ 2 * (N ^ 2 * u ^ 2 * pp t j (ρ j))) + (2 * u * -u * (q j * q (ρ j) * (N * dist (z t j) (z t (ρ j))) ^ 2) +
          u ^ 2 * (q j * q (ρ j) * (N ^ 2 * (pp t j (ρ j) + pp t (ρ j) j))))) - ∑ j, q j ^ 2 * (N ^ 2 * u ^ 2 * pp t j (ρ.symm j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e4, e1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e5 : ∑ j, (q (ρ j) * P (ρ j)) ^ 2 = ∑ j, (q j * P j) ^ 2 := Equiv.sum_comp ρ fun j => (q j * P j) ^ 2
    calc E' t ≤ ∑ j, N * S * u * (2 * (u ^ 2 * (q j * q (ρ j) * (N * dist (z t j) (z t (ρ j))) ^ 2)) + (q j * P j) ^ 2 + (q (ρ j) * P (ρ j)) ^ 2) := by
          rw [e3]
          refine Finset.sum_le_sum fun j _ => ?_
          set d := dist (z t j) (z t (ρ j)) with hd
          have h1 := flux_abs_le (δ := N * d) (P := q j * P j) (P' := q (ρ j) * P (ρ j)) hN0.le hS hu0.le (hq j) (hq (ρ j)) (h j)
          have h2 : 0 ≤ 2 * u ^ 2 * (q j * q (ρ j) * (N * d) ^ 2) := by have := hq j; have := hq (ρ j); positivity
          have h3 : |pp t j (ρ j)| ≤ 2 * d * P j := gxy_le _ _ _ _
          have h4 : |pp t (ρ j) j| ≤ 2 * d * P (ρ j) := by have := gxy_le (z t (ρ j)) (z t j) (a t (ρ j)) (b t (ρ j)); rwa [dist_comm] at this
          have h5 : |q j * pp t j (ρ j) - q (ρ j) * pp t (ρ j) j| ≤ 2 * d * (q j * P j + q (ρ j) * P (ρ j)) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hq j), abs_of_nonneg (hq (ρ j))]
            have := mul_le_mul_of_nonneg_left h3 (hq j)
            have := mul_le_mul_of_nonneg_left h4 (hq (ρ j))
            linarith
          have h6 : u ^ 2 * N ^ 2 * (q (ρ j) - q j) * (q j * pp t j (ρ j) - q (ρ j) * pp t (ρ j) j) ≤ u ^ 2 * N ^ 2 * (|q j - q (ρ j)| * (2 * d * (q j * P j + q (ρ j) * P (ρ j)))) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity)
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
          linarith
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, e5, wmEnergy, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [mul_pow, hP2]
          ring
  have key := cone_gronwall (by positivity) le_rfl hd hle ht
  simpa using key

end energy

/-! ## 4. No kinetic energy outside the cone -/

section causal

variable {L : ℝ} {n : ℕ} {σ τ : ℝ} {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ}

/-- The kinetic energy per length at the points where `h` is not zero. -/
def farEnergy (L : ℝ) (h : Test L) (a b : ℝ → Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), L / (n + 1) * (if h.1 (j * (L / (n + 1))) = 0 then 0 else a t j ^ 2 + b t j ^ 2)

/-- **At a finite number of points**: the field starts constant, with velocities at most `M` and supported where `k ≠ 0`. -/
theorem farEnergy_le (hL : 0 < L) (hw : IsLatticeWaveMap L n σ τ z a b) {h k : Test L} {d M lam : ℝ} (hlam : 0 ≤ lam) (hA : Apart h k d)
    (h0 : ∀ i j, z σ i = z σ j) (h1 : ∀ j, a σ j ^ 2 + b σ j ^ 2 ≤ M ^ 2) (h2 : ∀ j : Fin (n + 1), k.1 (j * (L / (n + 1))) = 0 → a σ j = 0 ∧ b σ j = 0) {t : ℝ} (ht : t ∈ Icc σ τ) :
    farEnergy L h a b t ≤ L * M ^ 2 * Real.exp (-2 * lam * d + 2 * growth L lam n * (Real.exp (-σ) - Real.exp (-t))) := by
  set e : ℝ := L / (n + 1) with he
  have he0 : 0 < e := by positivity
  have hne : ((n : ℝ) + 1) * e = L := by rw [he]; field_simp
  set q : Fin (n + 1) → ℝ := fun j => Real.exp (lam * farD L n k j) with hq
  have key := waveMap_energy_le hL hw (q := q) (S := 2 * Real.sinh (lam * e / 2)) (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.2 (by positivity))) (fun j => (Real.exp_pos _).le)
    (fun j => exp_sub_sq_le (by rw [← mul_sub, abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left (farD_step hL n k j) hlam)) ht
  set G := Real.exp (2 * growth L lam n * (Real.exp (-σ) - Real.exp (-t))) with hG
  have key : wmEnergy L q z a b t ≤ wmEnergy L q z a b σ * G := key
  have hkin : ∑ j, q j ^ 2 * (a t j ^ 2 + b t j ^ 2) ≤ wmEnergy L q z a b t := Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (by positivity)
  have e0 : wmEnergy L q z a b σ = ∑ j, q j ^ 2 * (a σ j ^ 2 + b σ j ^ 2) := Finset.sum_congr rfl fun j _ => by
    rw [h0 j (finRotate (n + 1) j), dist_self]; ring
  have e1 : e * wmEnergy L q z a b σ ≤ L * M ^ 2 := by
    rw [e0]
    calc _ ≤ e * ∑ _j : Fin (n + 1), M ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) he0.le
          by_cases hj : k.1 (j * (L / (n + 1))) = 0
          · obtain ⟨r1, r2⟩ := h2 j hj
            rw [r1, r2]; have := sq_nonneg M; simpa using this
          · rw [hq]; beta_reduce
            rw [farD_zero n k hj, mul_zero, Real.exp_zero, one_pow, one_mul]; exact h1 j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linear_combination M ^ 2 * hne
  rw [Real.exp_add, ← hG]
  by_cases hk : ∃ y, k.1 y ≠ 0
  · calc farEnergy L h a b t ≤ ∑ j, e * (Real.exp (-2 * lam * d) * (q j ^ 2 * (a t j ^ 2 + b t j ^ 2))) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ he0.le
          split_ifs with hj
          · positivity
          · have r := farD_ge n hA hk hj
            rw [← mul_assoc]
            refine le_mul_of_one_le_left (by positivity) ?_
            rw [hq]; beta_reduce
            rw [← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
            push_cast
            nlinarith
      _ = Real.exp (-2 * lam * d) * (e * ∑ j, q j ^ 2 * (a t j ^ 2 + b t j ^ 2)) := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ Real.exp (-2 * lam * d) * (e * (wmEnergy L q z a b σ * G)) := by gcongr; exact hkin.trans key
      _ = Real.exp (-2 * lam * d) * (e * wmEnergy L q z a b σ * G) := by ring
      _ ≤ Real.exp (-2 * lam * d) * (L * M ^ 2 * G) := by gcongr
      _ = _ := by ring
  · push Not at hk
    have r0 : wmEnergy L q z a b σ = 0 := by
      rw [e0]; exact Finset.sum_eq_zero fun j _ => by obtain ⟨r1, r2⟩ := h2 j (hk _); rw [r1, r2]; ring
    rw [r0, zero_mul] at key
    have r1 : ∀ j, a t j ^ 2 + b t j ^ 2 = 0 := fun j => by
      have r2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (by positivity : 0 ≤ q j ^ 2 * (a t j ^ 2 + b t j ^ 2))).1
        (le_antisymm (hkin.trans key) (Finset.sum_nonneg fun j _ => by positivity)) j (Finset.mem_univ j)
      exact (mul_eq_zero.1 r2).resolve_left (pow_ne_zero 2 (Real.exp_pos _).ne')
    have r3 : farEnergy L h a b t = 0 := Finset.sum_eq_zero fun j _ => by rw [r1]; simp
    rw [r3]; positivity

/-- **The classical lattice wave map of the Gowdy metrics carries no kinetic energy outside the light cone of the Gowdy metric in the limit, whatever the size of the field** (`farEnergy` is the kinetic part; the same with the bond energy added follows from `waveMap_energy_le` and was compiled by an independent check, not stated here). The points start
together, with velocities bounded by `M` and supported in the support of `k`; if the supports of `h` and `k` are farther apart than some `d > GowdyField.cone t σ`, the energy per length on the support
of `h` at the time `t` tends to `0`. -/
theorem waveMap_causal (hL : 0 < L) {σ τ t : ℝ} (ht : t ∈ Icc σ τ) {h k : Test L} {d M : ℝ} (hA : Apart h k d) (hd : GowdyField.cone t σ < d)
    {z : ∀ n : ℕ, ℝ → Fin (n + 1) → ℍ} {a b : ∀ n : ℕ, ℝ → Fin (n + 1) → ℝ} (hw : ∀ n, IsLatticeWaveMap L n σ τ (z n) (a n) (b n)) (h0 : ∀ n i j, z n σ i = z n σ j)
    (h1 : ∀ n j, a n σ j ^ 2 + b n σ j ^ 2 ≤ M ^ 2) (h2 : ∀ n (j : Fin (n + 1)), k.1 (j * (L / (n + 1))) = 0 → a n σ j = 0 ∧ b n σ j = 0) :
    Tendsto (fun n => farEnergy L h (a n) (b n) t) atTop (𝓝 0) := by
  have hcone : GowdyField.cone t σ = Real.exp (-σ) - Real.exp (-t) := by
    rw [GowdyField.cone, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith [ht.1])))]
  rw [hcone] at hd
  set D := Real.exp (-σ) - Real.exp (-t) with hD
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have k2 : Tendsto (fun lam : ℝ => L * M ^ 2 * Real.exp (-2 * lam * d + 2 * lam * D)) atTop (𝓝 0) := by
    have k3 : (fun lam : ℝ => L * M ^ 2 * Real.exp (-2 * lam * d + 2 * lam * D)) = fun lam => L * M ^ 2 * Real.exp (2 * (D - d) * lam) := by
      funext lam; congr 2; ring
    rw [k3]
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : 2 * (D - d) < 0))).const_mul (L * M ^ 2)
    rwa [mul_zero] at this
  obtain ⟨lam, k4, k5⟩ := ((k2.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  have k6 : Tendsto (fun n => L * M ^ 2 * Real.exp (-2 * lam * d + 2 * growth L lam n * D)) atTop (𝓝 (L * M ^ 2 * Real.exp (-2 * lam * d + 2 * lam * D))) :=
    ((Real.continuous_exp.tendsto _).comp ((((tendsto_growth hL lam).const_mul 2).mul_const _).const_add _)).const_mul _
  filter_upwards [k6.eventually (gt_mem_nhds k4)] with n hn
  have k7 := (farEnergy_le hL (hw n) k5 hA (h0 n) (h1 n) (h2 n) ht).trans_lt hn
  have k8 : 0 ≤ farEnergy L h (a n) (b n) t := Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (by split_ifs <;> positivity)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg k8]

end causal

/-! ## 5. The polarised solutions -/

/-- The point `i e^φ`. -/
def vert (φ : ℝ) : ℍ := ⟨⟨0, Real.exp φ⟩, Real.exp_pos φ⟩

theorem vert_re (φ : ℝ) : (vert φ).re = 0 := rfl
theorem vert_im (φ : ℝ) : (vert φ).im = Real.exp φ := rfl

theorem cc_vert (φ ψ : ℝ) : cc ((vert φ : ℂ), (vert ψ : ℂ)) = Real.cosh (φ - ψ) := by
  rw [cc_coe, cosh_dist', vert_re, vert_re, vert_im, vert_im, Real.cosh_eq, Real.exp_neg, Real.exp_sub]
  have := Real.exp_pos φ
  have := Real.exp_pos ψ
  field_simp
  ring

theorem gx_vert (φ ψ : ℝ) : gx (vert φ) (vert ψ) = 0 := by
  have h := grad_fst_x (coe_mem_upp (vert φ) (vert ψ))
  simp only [coe_im, coe_re, vert_re] at h
  rw [gx, h]; simp

theorem gy_vert (φ ψ : ℝ) : gy (vert φ) (vert ψ) = 2 * (φ - ψ) := by
  have h := grad_fst_y (coe_mem_upp (vert φ) (vert ψ))
  simp only [coe_im] at h
  rw [gy, h, cc_vert, vert_im, vert_im, ← Real.exp_sub]
  have h1 : Real.exp (φ - ψ) - Real.cosh (φ - ψ) = Real.sinh (φ - ψ) := by rw [← Real.cosh_add_sinh]; ring
  have h2 := rho_mul (Real.one_le_cosh (φ - ψ))
  rw [show Real.cosh (φ - ψ) ^ 2 - 1 = Real.sinh (φ - ψ) ^ 2 by rw [Real.sinh_sq], Real.sqrt_sq_eq_abs, ← Real.cosh_abs (φ - ψ), Real.arcosh_cosh (abs_nonneg _), Real.cosh_abs] at h2
  rw [h1]
  rcases le_total 0 (φ - ψ) with h3 | h3
  · rw [abs_of_nonneg h3, abs_of_nonneg (Real.sinh_nonneg_iff.2 h3)] at h2
    linear_combination 2 * h2
  · rw [abs_of_nonpos h3, abs_of_nonpos (Real.sinh_nonpos_iff.2 h3)] at h2
    linear_combination -2 * h2

/-- **The solutions of the linear lattice are solutions of the lattice wave map**, on the geodesic `x = 0`: the polarised Gowdy metrics. -/
theorem waveMap_of_linear {L : ℝ} {n : ℕ} {σ τ : ℝ} {φ p : ℝ → Fin (n + 1) → ℝ} (hw : IsLinearWave L n σ τ φ p) :
    IsLatticeWaveMap L n σ τ (fun t j => vert (φ t j)) (fun _ _ => 0) p where
  dx t _ j := by simp only [vert_re, mul_zero]; exact hasDerivWithinAt_const _ _ _
  dy t ht j := by simp only [vert_im]; exact (hw t ht j).1.exp
  da t _ j := by simp only [gx_vert]; exact (hasDerivWithinAt_const _ _ _).congr_deriv (by ring)
  db t ht j := by simp only [gy_vert]; exact (hw t ht j).2.congr_deriv (by ring)

/-- **The data of `waveMap_causal` are met**: for every test function `k` there is a solution on every number of points that starts at one point with the velocities `k(x_j)` along the geodesic. -/
theorem exists_waveMap (L : ℝ) (n : ℕ) {σ τ : ℝ} (hτ : σ ≤ τ) (k : Test L) : ∃ (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ), IsLatticeWaveMap L n σ τ z a b ∧
    (∀ i j, z σ i = z σ j) ∧ ∀ j : Fin (n + 1), a σ j = 0 ∧ b σ j = k.1 (j * (L / (n + 1))) := by
  obtain ⟨φ, p, h1, h2, h3⟩ := exists_linear L n hτ k
  exact ⟨_, _, p, waveMap_of_linear h1, fun i j => by simp only [h2], fun j => ⟨rfl, h3 j⟩⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.waveMap_energy_le
#print axioms RH.GravityLaw.RootIILimit.waveMap_causal
#print axioms RH.GravityLaw.RootIILimit.waveMap_of_linear
#print axioms RH.GravityLaw.RootIILimit.exists_waveMap
