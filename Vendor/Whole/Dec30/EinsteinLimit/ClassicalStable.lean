import Vendor.Whole.Dec30.EinsteinLimit.ClassicalStableBounds
import Vendor.Whole.Dec30.EinsteinLimit.ClassicalStableLinear

/-!
# The linearised classical lattice grows at most like the square of the number of points

* **`exists_lattice_stable`**: near a Gowdy wave the lattice wave map with `n + 1` points exists on `[σ, τ]` for all large `n`, its velocities are bounded by `C`, and every
  solution `(u, π)` of the equations linearised along it has `∑ (u² + π²)(t) ≤ C (n + 1)² ∑ (u² + π²)(σ)`. The number `C` does not depend on `n`.

The energy of the variation, `∑ (|ζ|² + |ζ'|² + e^{−2t} N² |ζ_{j+1} − ζ_j|²)` with `ζ` the variation of the positions and `N = (n + 1)/L`, grows by a factor that does not
depend on `n` (`variation_growth`). The force adds to the linear wave only terms of the size of the variation itself, because neighbours are closer than `D/N` (`source_le`).
The square of `n + 1` comes from the comparison of the energy with `∑ (u² + π²)` at the time `σ` (`energy_le_sum`): the velocity is `2c₀ y² π` up to bounded terms, and the
slopes have the factor `N`. In the other direction nothing is lost (`sum_le_energy`).

Used by name: `errE_deriv`, `errE_growth` (`ClassicalEnergy.lean`), `cone_gronwall` (`RootIILimit/ConeClassic.lean`), `force_deriv_le` (`ClassicalStableForce.lean`),
`exists_lattice_bounds` (`ClassicalStableBounds.lean`), `IsVariation.cvec_deriv`, `IsVariation.velV_deriv` (`ClassicalStableLinear.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit

variable {n : ℕ} {L σ τ μ A D : ℝ} {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ} {u v : ℝ → Fin (n + 1) × Bool → ℝ}

/-! ## 1. The source -/

theorem bdd_le {a b η x y A m k : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (hη : |η| ≤ k) (hx : |x| ≤ m) (hy : |y| ≤ m) : ‖bdd a b η x y‖ ≤ 4 * A ^ 2 * k + 8 * A * m := by
  have pr : ∀ {p q P Q : ℝ}, |p| ≤ P → |q| ≤ Q → |p * q| ≤ P * Q := fun {p q P Q} h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have h1 := abs_le.1 (pr (pr ha hb) hη)
  have h2 := abs_le.1 (pr ha hy)
  have h3 := abs_le.1 (pr hb hx)
  have h4 := abs_le.1 (pr (pr ha ha) hη)
  have h5 := abs_le.1 (pr (pr hb hb) hη)
  have h6 := abs_le.1 (pr hb hy)
  have h7 := abs_le.1 (pr ha hx)
  rw [bdd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have r1 : |2 * a * b * η + 2 * a * y + 2 * b * (x - 2 * a * η)| ≤ 2 * A ^ 2 * k + 4 * A * m := abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2], by linarith
      [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]⟩
  have r2 : |-(2 * a ^ 2 * η) - (a ^ 2 + b ^ 2) * η + 2 * b * y - 2 * a * (x - 2 * a * η)| ≤ 2 * A ^ 2 * k + 4 * A * m :=
    abs_le.2 ⟨by linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2], by linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]⟩
  linarith

/-- The constant of `source_le`. -/
def srcC (σ μ A D : ℝ) : ℝ := Real.exp (-σ) ^ 2 * remK μ * (D + 2 * D ^ 2) + 4 * A ^ 2 + 8 * A

/-- The slope of the variation. -/
def slopeV (L : ℝ) (u : ℝ → Fin (n + 1) × Bool → ℝ) (t : ℝ) (i : Fin (n + 1)) : ℂ := (dens L n : ℂ) * (cvec (u t) (finRotate (n + 1) i) - cvec (u t) i)

/-- What the lattice adds to the linear wave for the variation. -/
def source (L : ℝ) (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ) (u v : ℝ → Fin (n + 1) × Bool → ℝ) (t : ℝ) (i : Fin (n + 1)) : ℂ :=
  ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (dens L n : ℂ) ^ 2 * (deriv (fun s : ℝ => pull (cz (z t) + s • cvec (u t)) i) 0 -
    ((cvec (u t) (finRotate (n + 1) i) - cvec (u t) i) + (cvec (u t) ((finRotate (n + 1)).symm i) - cvec (u t) i))) +
      bdd (a t i) (b t i) (u t (i, false)) (velV (dens L n) (z t) (a t) (b t) (u t) (v t) i).re (velV (dens L n) (z t) (a t) (b t) (u t) (v t) i).im

/-- **The source is bounded by the variation, uniformly in the number of points.** -/
theorem source_le (hB : LatticeBounds L n σ τ μ A D z a b) (hμ : 0 < μ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hN : 1 ≤ dens L n) (h1 : D / dens L n ≤ 1) (h2 : D / dens L n ≤ μ / 2)
    {t : ℝ} (ht : t ∈ Icc σ τ)
    (i : Fin (n + 1)) : ‖source L z a b u v t i‖ ≤ srcC σ μ A D * (‖cvec (u t) i‖ + ‖velV (dens L n) (z t) (a t) (b t) (u t) (v t) i‖ + ‖slopeV L u t i‖ +
      ‖slopeV L u t ((finRotate (n + 1)).symm i)‖ + 0) := by
  have hN0 : 0 < dens L n := by linarith
  set r := dens L n with hr
  set ζ := cvec (u t) with hζ
  set ν := velV r (z t) (a t) (b t) (u t) (v t) i with hν
  set w₁ := ζ (finRotate (n + 1) i) - ζ i with hw₁
  set w₂ := ζ ((finRotate (n + 1)).symm i) - ζ i with hw₂
  have hF := (pull_deriv (z t) ζ i).differentiableAt.hasDerivAt
  set F' := deriv (fun s : ℝ => pull (cz (z t) + s • ζ) i) 0 with hF'
  have ef : (fun s : ℝ => pull (cz (z t) + s • ζ) i) = fun s : ℝ => lf ((z t i : ℂ) + s * ζ i) (((z t (finRotate (n + 1) i) : ℂ) - z t i) + s * w₁) +
      lf ((z t i : ℂ) + s * ζ i) (((z t ((finRotate (n + 1)).symm i) : ℂ) - z t i) + s * w₂) := funext fun s => by
    show lf ((z t i : ℂ) + s • ζ i) (((z t (finRotate (n + 1) i) : ℂ) + s • ζ (finRotate (n + 1) i)) - ((z t i : ℂ) + s • ζ i)) +
      lf ((z t i : ℂ) + s • ζ i) (((z t ((finRotate (n + 1)).symm i) : ℂ) + s • ζ ((finRotate (n + 1)).symm i)) - ((z t i : ℂ) + s • ζ i)) = _
    simp only [Complex.real_smul, hw₁, hw₂]
    congr 2 <;> ring
  rw [ef] at hF
  have hz : μ < ((z t i : ℍ) : ℂ).im := by rw [coe_im]; linarith [hB.low t ht i]
  have b1 := force_deriv_le hμ h1 h2 hz (hB.next t ht i) (hB.prev t ht i) hF
  have hK := remK_nonneg hμ
  have hη : |u t (i, false)| ≤ ‖ζ i‖ := by
    have e : u t (i, false) = (ζ i).im := by simp [hζ, cvec]
    rw [e]; exact Complex.abs_im_le_norm _
  have b2 := bdd_le (hB.a_le t ht i) (hB.b_le t ht i) hη (Complex.abs_re_le_norm ν) (Complex.abs_im_le_norm ν)
  have n1 : ‖slopeV L u t i‖ = r * ‖w₁‖ := by rw [slopeV, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN0.le]
  have n2 : ‖slopeV L u t ((finRotate (n + 1)).symm i)‖ = r * ‖w₂‖ := by
    rw [slopeV, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN0.le, Equiv.apply_symm_apply, norm_sub_rev]
  have hE : Real.exp (-t) ^ 2 ≤ Real.exp (-σ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith [ht.1])) 2
  have b3 : ‖((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ 2 * (F' - (w₁ + w₂))‖ ≤ Real.exp (-σ) ^ 2 * (remK μ * (D * (r * ‖w₁‖ + r * ‖w₂‖) + 2 * D ^ 2 * ‖ζ i‖)) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hN0.le, mul_assoc]
    have e : r ^ 2 * (remK μ * (D / r) * (‖w₁‖ + ‖w₂‖ + 2 * (D / r) * ‖ζ i‖)) = remK μ * (D * (r * ‖w₁‖ + r * ‖w₂‖) + 2 * D ^ 2 * ‖ζ i‖) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left b1 (sq_nonneg r)
    rw [e] at h3
    exact mul_le_mul hE h3 (by positivity) (sq_nonneg _)
  rw [n1, n2, source]
  refine (norm_add_le _ _).trans ((add_le_add b3 b2).trans ?_)
  have p1 := norm_nonneg (ζ i)
  have p2 := norm_nonneg ν
  have p3 : 0 ≤ r * ‖w₁‖ := by positivity
  have p4 : 0 ≤ r * ‖w₂‖ := by positivity
  set k := Real.exp (-σ) ^ 2 * remK μ with hk
  have hk0 : 0 ≤ k := by positivity
  have big : 0 ≤ k * D * (‖ζ i‖ + ‖ν‖) + 2 * (k * D ^ 2) * (‖ν‖ + r * ‖w₁‖ + r * ‖w₂‖) + 4 * A ^ 2 * (‖ν‖ + r * ‖w₁‖ + r * ‖w₂‖) + 8 * A * (‖ζ i‖ + r * ‖w₁‖ + r * ‖w₂‖) :=
      by positivity
  rw [srcC, ← hk]
  linarith

/-! ## 2. The energy of a variation -/

/-- The factor of `variation_growth`. -/
def varG (σ τ μ A D : ℝ) : ℝ := Real.exp (grow (srcC σ μ A D) τ * Real.exp τ * Real.exp (-σ))

/-- The energy of a variation. -/
def varE (L : ℝ) (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ) (u v : ℝ → Fin (n + 1) × Bool → ℝ) (t : ℝ) : ℝ :=
  errE (fun t => cvec (u t)) (fun t => velV (dens L n) (z t) (a t) (b t) (u t) (v t)) (slopeV L u) t

/-- **The energy of a variation grows by a factor that does not depend on the number of points.** -/
theorem variation_growth (hL : 0 < L) (hB : LatticeBounds L n σ τ μ A D z a b) (hμ : 0 < μ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hN : 1 ≤ dens L n) (h1 : D / dens L n ≤ 1)
    (h2 : D / dens L n ≤ μ / 2)
    (hv : IsVariation L n σ τ z a b u v) {t : ℝ} (ht : t ∈ Icc σ τ) : varE L z a b u v t ≤ varE L z a b u v σ * varG σ τ μ A D := by
  have he := fun t (ht : t ∈ Icc σ τ) i => hv.cvec_deriv hL ht i
  have hd : ∀ t ∈ Icc σ τ, ∀ i, HasDerivWithinAt (fun t => slopeV L u t i)
      ((dens L n : ℂ) * (velV (dens L n) (z t) (a t) (b t) (u t) (v t) (finRotate (n + 1) i) - velV (dens L n) (z t) (a t) (b t) (u t) (v t) i)) (Icc σ τ) t := fun t ht i =>
    ((he t ht (finRotate (n + 1) i)).sub (he t ht i)).const_mul (dens L n : ℂ)
  have hν : ∀ t ∈ Icc σ τ, ∀ i, HasDerivWithinAt (fun t => velV (dens L n) (z t) (a t) (b t) (u t) (v t) i)
      (((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (dens L n : ℂ) * (slopeV L u t i - slopeV L u t ((finRotate (n + 1)).symm i)) + source L z a b u v t i) (Icc σ τ) t := fun t ht i => by
    refine (hv.velV_deriv hL hB.map ht i (pull_deriv (z t) (cvec (u t)) i).differentiableAt.hasDerivAt).congr_deriv ?_
    rw [source, slopeV, slopeV, Equiv.apply_symm_apply]
    simp only [dens]
    ring
  have hg : 0 ≤ grow (srcC σ μ A D) τ := by unfold grow; positivity
  have hE0 : ∀ t, 0 ≤ varE L z a b u v t := fun t => by unfold varE errE; positivity
  have key := cone_gronwall (E := varE L z a b u v) (c := grow (srcC σ μ A D) τ * Real.exp τ) (η := 0) (by positivity) le_rfl (fun t ht => errE_deriv he hν hd ht) (fun t ht => by
    have h3 := errE_growth (T := τ) (h := 0) le_rfl (fun t ht i => source_le (u := u) (v := v) hB hμ hA hD hN h1 h2 ht i) ht
    refine h3.trans ?_
    have h4 : grow (srcC σ μ A D) τ ≤ grow (srcC σ μ A D) τ * Real.exp τ * Real.exp (-t) := by
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hg (Real.one_le_exp (by linarith [ht.2]))
    have h5 := mul_le_mul_of_nonneg_right h4 (hE0 t)
    rw [varE] at h5 ⊢
    linarith) ht
  rw [zero_mul, zero_mul, add_zero] at key
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))) (hE0 σ))
  linarith [Real.exp_pos (-t)]

/-! ## 3. The energy and the sum of the squares -/

theorem norm_sq_cvec (x : Fin (n + 1) × Bool → ℝ) (i : Fin (n + 1)) : ‖cvec x i‖ ^ 2 = x (i, true) ^ 2 + x (i, false) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [cvec]
  ring

theorem norm_sq_velV (r : ℝ) (z : Fin (n + 1) → ℍ) (a b : Fin (n + 1) → ℝ) (x y : Fin (n + 1) × Bool → ℝ) (i : Fin (n + 1)) :
    ‖velV r z a b x y i‖ ^ 2 = (2 * a i * x (i, false) + r * (z i).im ^ 2 * y (i, true)) ^ 2 + (2 * b i * x (i, false) + r * (z i).im ^ 2 * y (i, false)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, velV_re, velV_im]
  ring

/-- The constant of `sum_le_energy`. -/
def lowC (μ A : ℝ) : ℝ := 1 + (2 + 16 * A ^ 2) / ((2 * μ) ^ 2) ^ 2

/-- **The squares of a variation are bounded by its energy**, with nothing lost in the number of points. -/
theorem sum_le_energy (hB : LatticeBounds L n σ τ μ A D z a b) (hμ : 0 < μ) (hN : 1 ≤ dens L n) {t : ℝ} (ht : t ∈ Icc σ τ) :
    ∑ i, (u t i ^ 2 + v t i ^ 2) ≤ lowC μ A * varE L z a b u v t := by
  have hN0 : 0 < dens L n := by linarith
  rw [sum_bool, varE, errE, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hy := hB.low t ht i
  have ha := sq_le_sq' (abs_le.1 (hB.a_le t ht i)).1 (abs_le.1 (hB.a_le t ht i)).2
  have hb := sq_le_sq' (abs_le.1 (hB.b_le t ht i)).1 (abs_le.1 (hB.b_le t ht i)).2
  set κ := (2 * μ) ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set q := dens L n * (z t i).im ^ 2 with hq
  have hκq : κ ≤ q := by
    have h1 : κ ≤ (z t i).im ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) hN)
  have hκ2 : κ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hκ0.le hκq 2
  have e1 : ‖cvec (u t) i‖ ^ 2 = u t (i, true) ^ 2 + u t (i, false) ^ 2 := norm_sq_cvec _ _
  have e2 := norm_sq_velV (dens L n) (z t) (a t) (b t) (u t) (v t) i
  rw [← hq] at e2
  set U := u t (i, false)
  set X := v t (i, true)
  set Y := v t (i, false)
  have side : ∀ c x : ℝ, c ^ 2 ≤ A ^ 2 → κ ^ 2 * x ^ 2 ≤ 2 * (2 * c * U + q * x) ^ 2 + 8 * A ^ 2 * U ^ 2 := fun c x hc => by
    have h1 := mul_le_mul_of_nonneg_right hκ2 (sq_nonneg x)
    have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg U)
    have h3 := sq_nonneg ((2 * c * U + q * x) + 2 * c * U)
    nlinarith
  have s1 := side _ X ha
  have s2 := side _ Y hb
  have p0 : 0 ≤ Real.exp (-t) ^ 2 * ‖slopeV L u t i‖ ^ 2 := by positivity
  have p1 : 0 ≤ ‖velV (dens L n) (z t) (a t) (b t) (u t) (v t) i‖ ^ 2 := sq_nonneg _
  have p2 := sq_nonneg (u t (i, true))
  have p3 := sq_nonneg U
  have hπ : X ^ 2 + Y ^ 2 ≤ (2 + 16 * A ^ 2) / κ ^ 2 * (‖cvec (u t) i‖ ^ 2 + ‖velV (dens L n) (z t) (a t) (b t) (u t) (v t) i‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have p4 : 0 ≤ A ^ 2 * u t (i, true) ^ 2 := by positivity
    have p5 : 0 ≤ A ^ 2 * ‖velV (dens L n) (z t) (a t) (b t) (u t) (v t) i‖ ^ 2 := by positivity
    rw [e1]
    linarith
  have hc : 0 ≤ (2 + 16 * A ^ 2) / κ ^ 2 := by positivity
  have p6 := mul_nonneg (show 0 ≤ lowC μ A by unfold lowC; positivity) p0
  show u t (i, true) ^ 2 + X ^ 2 + (U ^ 2 + Y ^ 2) ≤ lowC μ A * (‖cvec (u t) i‖ ^ 2 + ‖velV (dens L n) (z t) (a t) (b t) (u t) (v t) i‖ ^ 2 + Real.exp
      (-t) ^ 2 * ‖slopeV L u t i‖ ^ 2)
  rw [mul_add, lowC, ← hκ]
  rw [lowC, ← hκ] at p6
  rw [add_mul, one_mul]
  linarith

/-- The constant of `energy_le_sum`. -/
def highC (σ A : ℝ) : ℝ := 1 + 16 * A ^ 2 + 2 * A ^ 4 + 4 * Real.exp (-σ) ^ 2

/-- **The energy of a variation is at most `N²` times its squares**, up to a constant. -/
theorem energy_le_sum (hB : LatticeBounds L n σ τ μ A D z a b) (hN : 1 ≤ dens L n) (hσ : σ ∈ Icc σ τ) : varE L z a b u v σ ≤ highC σ A * dens L n ^ 2 * ∑ i,
    (u σ i ^ 2 + v σ i ^ 2) := by
  set r := dens L n with hr
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hN
  have hN0 : 0 < r := by linarith
  set E := Real.exp (-σ) ^ 2 with hE
  have hE0 : 0 ≤ E := sq_nonneg _
  -- the slopes
  have h1 : ∑ i, E * ‖slopeV L u σ i‖ ^ 2 ≤ ∑ i, 4 * E * r ^ 2 * ‖cvec (u σ) i‖ ^ 2 := by
    have h2 : ∀ i, E * ‖slopeV L u σ i‖ ^ 2 ≤ 2 * E * r ^ 2 * ‖cvec (u σ) (finRotate (n + 1) i)‖ ^ 2 + 2 * E * r ^ 2 * ‖cvec (u σ) i‖ ^ 2 := fun i => by
      rw [slopeV, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN0.le, mul_pow]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (cvec (u σ) (finRotate (n + 1) i)) (cvec (u σ) i)) 2
      have h4 := sq_nonneg (‖cvec (u σ) (finRotate (n + 1) i)‖ - ‖cvec (u σ) i‖)
      have h5 : ‖cvec (u σ) (finRotate (n + 1) i) - cvec (u σ) i‖ ^ 2 ≤ 2 * ‖cvec (u σ) (finRotate (n + 1) i)‖ ^ 2 + 2 * ‖cvec (u σ) i‖ ^ 2 := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ E * r ^ 2 by positivity)
      linarith
    refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate (n + 1)) fun i => 2 * E * r ^ 2 * ‖cvec (u σ) i‖ ^ 2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : varE L z a b u v σ = ∑ i, (‖cvec (u σ) i‖ ^ 2 + ‖velV r (z σ) (a σ) (b σ) (u σ) (v σ) i‖ ^ 2) + ∑ i, E * ‖slopeV L u σ i‖ ^ 2 := by
    rw [varE, errE, ← Finset.sum_add_distrib]
  rw [h3, sum_bool, Finset.mul_sum]
  refine (add_le_add le_rfl h1).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha := sq_le_sq' (abs_le.1 (hB.a_le σ hσ i)).1 (abs_le.1 (hB.a_le σ hσ i)).2
  have hb := sq_le_sq' (abs_le.1 (hB.b_le σ hσ i)).1 (abs_le.1 (hB.b_le σ hσ i)).2
  have hy : (z σ i).im ^ 4 ≤ A ^ 4 := pow_le_pow_left₀ (z σ i).im_pos.le (hB.high σ hσ i) 4
  rw [norm_sq_velV, norm_sq_cvec]
  set U := u σ (i, false)
  set X := v σ (i, true)
  set Y := v σ (i, false)
  set T := u σ (i, true)
  set y := (z σ i).im
  have side : ∀ c x : ℝ, c ^ 2 ≤ A ^ 2 → (2 * c * U + r * y ^ 2 * x) ^ 2 ≤ 8 * A ^ 2 * U ^ 2 + 2 * A ^ 4 * r ^ 2 * x ^ 2 := fun c x hc => by
    have h4 := mul_le_mul_of_nonneg_right hc (sq_nonneg U)
    have h5 := mul_le_mul_of_nonneg_right hy (show 0 ≤ r ^ 2 * x ^ 2 by positivity)
    have h6 := sq_nonneg (2 * c * U - r * y ^ 2 * x)
    nlinarith
  have s1 := side _ X ha
  have s2 := side _ Y hb
  have g1 : ∀ x : ℝ, 0 ≤ x → x ≤ r ^ 2 * x := fun x hx => le_mul_of_one_le_left hx hr2
  have g2 := g1 (T ^ 2 + U ^ 2) (by positivity)
  have g3 := g1 (16 * A ^ 2 * U ^ 2) (by positivity)
  have g4 : 0 ≤ r ^ 2 * (16 * A ^ 2 * T ^ 2 + (1 + 16 * A ^ 2 + 4 * E) * (X ^ 2 + Y ^ 2) + 2 * A ^ 4 * (T ^ 2 + U ^ 2)) := by positivity
  rw [highC, ← hE]
  linarith

/-! ## 4. The theorem -/

/-- **The linearised classical lattice near a Gowdy wave grows at most like `(n + 1)²`**, on every compact interval of times,
    with a constant that does not depend on the number of points. -/
theorem exists_lattice_stable {L T0 σ τ : ℝ} (hL : 0 < L) (hσ : T0 < σ) (hστ : σ < τ) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ), IsLatticeWaveMap L n σ τ z a b ∧
      (∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1), ‖((z t j : ℍ) : ℂ) - Z (t, j * (L / (n + 1)))‖ < η) ∧
      (∀ t ∈ Icc σ τ, ∀ j, |a t j| ≤ C ∧ |b t j| ≤ C) ∧
      (∀ t ∈ Icc σ τ, ∀ j, ‖((z t (finRotate (n + 1) j) : ℍ) : ℂ) - z t j‖ ≤ C / ((n : ℝ) + 1)) ∧
      ∀ u π : ℝ → Fin (n + 1) × Bool → ℝ,
        (∀ t ∈ Icc σ τ, ∀ i, HasDerivWithinAt (fun s => u s i)
          (Matrix.mulVec (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))) (u t) i +
            Matrix.mulVec (cD (((n : ℝ) + 1) / (2 * L)) (cz (z t))) (π t) i) (Icc σ τ) t) →
        (∀ t ∈ Icc σ τ, ∀ i, HasDerivWithinAt (fun s => π s i)
          (-(Matrix.mulVec (cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))) (u t) i +
            Matrix.mulVec (Matrix.transpose (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t)))) (π t) i)) (Icc σ τ) t) →
        ∀ t ∈ Icc σ τ, ∑ i, (u t i ^ 2 + π t i ^ 2) ≤ C * ((n : ℝ) + 1) ^ 2 * ∑ i, (u σ i ^ 2 + π σ i ^ 2) := by
  obtain ⟨μ, A, D, hμ, hA, hD, h⟩ := exists_lattice_bounds hL hσ hστ hZ
  have hA0 : 0 ≤ A := by linarith
  have hD0 : 0 ≤ D := by linarith
  set G := lowC μ A * varG σ τ μ A D * highC σ A / L ^ 2 with hG
  have hlow : 0 ≤ lowC μ A := by unfold lowC; positivity
  have hvar : 0 ≤ varG σ τ μ A D := (Real.exp_pos _).le
  have hhigh : 0 ≤ highC σ A := by unfold highC; positivity
  have hG0 : 0 ≤ G := by positivity
  have hDL : 0 ≤ D * L := by positivity
  refine ⟨1 + A + G + D * L, by linarith, fun η hη => ?_⟩
  obtain ⟨n₀, h⟩ := h η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨c1, c2, c3, z, a, b, hB, hnear⟩ := h n hn
  refine ⟨z, a, b, hB.map, hnear, fun t ht j => ⟨(hB.a_le t ht j).trans (by linarith), (hB.b_le t ht j).trans (by linarith)⟩, fun t ht j => (hB.next t ht j).le.trans ?_, fun u π hu hπ t ht => ?_⟩
  · rw [dens, div_div_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hv : IsVariation L n σ τ z a b u π := ⟨hu, hπ⟩
  have hS : 0 ≤ ∑ i, (u σ i ^ 2 + π σ i ^ 2) := Finset.sum_nonneg fun i _ => by positivity
  have s1 := sum_le_energy (u := u) (v := π) hB hμ c1 ht
  have s2 := mul_le_mul_of_nonneg_left (variation_growth hL hB hμ hA0 hD0 c1 c2 c3 hv ht) hlow
  have s3 := mul_le_mul_of_nonneg_left (energy_le_sum (u := u) (v := π) hB c1 (left_mem_Icc.2 hστ.le)) (mul_nonneg hlow hvar)
  calc ∑ i, (u t i ^ 2 + π t i ^ 2) ≤ lowC μ A * varG σ τ μ A D * (highC σ A * dens L n ^ 2 * ∑ i, (u σ i ^ 2 + π σ i ^ 2)) := by linarith
    _ = G * (((n : ℝ) + 1) ^ 2 * ∑ i, (u σ i ^ 2 + π σ i ^ 2)) := by rw [hG, dens]; field_simp
    _ ≤ (1 + A + G + D * L) * (((n : ℝ) + 1) ^ 2 * ∑ i, (u σ i ^ 2 + π σ i ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_lattice_stable
