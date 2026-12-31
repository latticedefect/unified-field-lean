import Vendor.Whole.Dec30.EinsteinLimit.Phase
import Vendor.Whole.Dec30.EinsteinLimit.ClassicalStableForce

/-!
# The linearised lattice in the variation of the position and of the velocity

The equations `u' = K u + D π`, `π' = −(W u + Kᵀ π)`, with the coefficients `cK`, `cD`, `cW` of `Phase.lean` along a lattice wave map, are Hamilton's equations of the lattice
linearised along it.

* `cvec u`: the variation of the positions as complex numbers. `velV`: the variation of the velocities, `K u + D π`. `mulVec_cK`, `mulVec_cD`, `mulVec_cW`, `mulVec_cKt`: the
  four products.
* `pull q i`: the force of the two neighbours on the point `i`. `grad_pull`: the gradient of the coupling through `pull`. `pull_deriv`: its derivative along a variation,
  through the second derivative of the coupling.
* **`velV_deriv`**: `velV' = N² e^{−2t} (derivative of the pull) + bdd`, with `bdd` a combination of `u` and `velV` whose coefficients are the velocities of the wave map. `N`
  appears nowhere else.

Used by name: `fderiv_cpl` (`Phase.lean`), `contDiffOn_cpl` (`Dist.lean`), `grad_lf` (`ClassicalForce.lean`), `sum_crd_bv`, `crd` (`Coord.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit

open scoped Topology

variable {N : ℕ}

/-! ## 1. The products with the coefficients -/

/-- The variation of the positions as complex numbers. -/
def cvec (u : Fin N × Bool → ℝ) (i : Fin N) : ℂ := (u (i, true) : ℂ) + (u (i, false) : ℂ) * Complex.I

theorem crd_cvec (u : Fin N × Bool → ℝ) (j : Fin N × Bool) : crd j (cvec u) = u j := by
  obtain ⟨i, s⟩ := j
  cases s
  · simp [crd_false, cvec]
  · simp [crd_true, cvec]

theorem mulVec_cD (c₀ : ℝ) (q : Fin N → ℂ) (v : Fin N × Bool → ℝ) (j : Fin N × Bool) : Matrix.mulVec (cD c₀ q) v j = 2 * c₀ * (q j.1).im ^ 2 * v j := by
  rw [cD, Matrix.mulVec_diagonal]

theorem mulVec_cK {c₀ : ℝ} (hc : c₀ ≠ 0) (z : Fin N → ℍ) (a b : Fin N → ℝ) (u : Fin N × Bool → ℝ) (j : Fin N × Bool) :
    Matrix.mulVec (cK c₀ (cz z) (momW c₀ z a b)) u j = 2 * (if j.2 then a j.1 else b j.1) * u (j.1, false) := by
  have hy : (z j.1).im ≠ 0 := (z j.1).im_pos.ne'
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (j.1, false)]
  · rw [cK, Matrix.of_apply, if_pos rfl, momW, show ((cz z) j.1).im = (z j.1).im from rfl]
    field_simp
    ring
  · intro k _ hk
    rw [cK, Matrix.of_apply, if_neg hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mulVec_cKt {c₀ : ℝ} (hc : c₀ ≠ 0) (z : Fin N → ℍ) (a b : Fin N → ℝ) (v : Fin N × Bool → ℝ) (j : Fin N × Bool) :
    Matrix.mulVec (Matrix.transpose (cK c₀ (cz z) (momW c₀ z a b))) v j = if j.2 then 0 else 2 * a j.1 * v (j.1, true) + 2 * b j.1 * v (j.1, false) := by
  obtain ⟨i, s⟩ := j
  have hy : (z i).im ≠ 0 := (z i).im_pos.ne'
  rw [Matrix.mulVec, dotProduct, sum_bool]
  cases s
  · rw [Finset.sum_eq_single i]
    · simp only [Matrix.transpose_apply, cK, Matrix.of_apply, momW, if_true, Bool.false_eq_true, if_false, show ((cz z) i).im = (z i).im from rfl]
      field_simp
      ring
    · intro k _ hk
      have h1 : ¬ ((i, false) = (k, false)) := fun e => hk (congrArg Prod.fst e).symm
      simp only [Matrix.transpose_apply, cK, Matrix.of_apply, if_neg h1, zero_mul, add_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [if_true]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : ¬ ((i, true) = (k, false)) := fun e => by simpa using congrArg Prod.snd e
    simp only [Matrix.transpose_apply, cK, Matrix.of_apply, if_neg h1, zero_mul, add_zero]

/-- The second derivative of the coupling is symmetric. -/
theorem cpl_symm {q : Fin N → ℂ} (hq : q ∈ upN N) (ξ ζ : Fin N → ℂ) : fderiv ℝ (fderiv ℝ cpl) q ξ ζ = fderiv ℝ (fderiv ℝ cpl) q ζ ξ :=
  ((contDiffOn_cpl (n := 3) (by norm_num)).contDiffAt (isOpen_upN.mem_nhds hq)).isSymmSndFDerivAt (by simp; norm_num) ξ ζ

theorem mulVec_cW {c₀ w : ℝ} (hc : c₀ ≠ 0) (z : Fin N → ℍ) (a b : Fin N → ℝ) (u : Fin N × Bool → ℝ) (j : Fin N × Bool) :
    Matrix.mulVec (cW c₀ w (cz z) (momW c₀ z a b)) u j = (if j.2 then 0 else (a j.1 ^ 2 + b j.1 ^ 2) / (2 * c₀ * (z j.1).im ^ 2) * u j) +
      c₀ * w * fderiv ℝ (fderiv ℝ cpl) (cz z) (cvec u) (bv j) := by
  have hy : (z j.1).im ≠ 0 := (z j.1).im_pos.ne'
  rw [cW, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  congr 1
  · split_ifs
    · rw [zero_mul]
    · simp only [momW, if_true, Bool.false_eq_true, if_false]
      field_simp
  · rw [Matrix.mulVec, dotProduct, cpl_symm (cz_mem z)]
    conv_rhs => rw [← sum_crd_bv (cvec u)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, crd_cvec, smul_eq_mul, Matrix.of_apply]
    ring

/-! ## 2. The force of the two neighbours -/

/-- The force of the two neighbours on the point `i`. -/
def pull (q : Fin N → ℂ) (i : Fin N) : ℂ := lf (q i) (q (finRotate N i) - q i) + lf (q i) (q ((finRotate N).symm i) - q i)

theorem fderiv_cpl_true (z : Fin N → ℍ) (i : Fin N) : fderiv ℝ cpl (cz z) (bv (i, true)) = (gx (z i) (z (finRotate N i)) + gx (z i) (z ((finRotate N).symm i))) / (z i).im := by
  rw [fderiv_cpl, Finset.sum_eq_single i]
  · simp [bv_true]
  · intro k _ hk
    simp [bv_true, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fderiv_cpl_false (z : Fin N → ℍ) (i : Fin N) : fderiv ℝ cpl (cz z) (bv (i, false)) = (gy (z i) (z (finRotate N i)) + gy (z i) (z ((finRotate N).symm i))) / (z i).im := by
  rw [fderiv_cpl, Finset.sum_eq_single i]
  · simp [bv_false]
  · intro k _ hk
    simp [bv_false, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The force is the gradient of the coupling**, times `−½ y²`. -/
theorem grad_pull {q : Fin N → ℂ} (hq : q ∈ upN N) (i : Fin N) :
    pull q i = -(1 / 2) * ((q i).im : ℂ) ^ 2 * ((fderiv ℝ cpl q (bv (i, true)) : ℂ) + Complex.I * (fderiv ℝ cpl q (bv (i, false)) : ℂ)) := by
  obtain ⟨z, rfl⟩ : ∃ z : Fin N → ℍ, cz z = q := ⟨fun i => ⟨q i, hq i⟩, rfl⟩
  have hy : ((z i).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (z i).im_pos.ne'
  have h1 := grad_lf (z i) (z (finRotate N i))
  have h2 := grad_lf (z i) (z ((finRotate N).symm i))
  rw [fderiv_cpl_true, fderiv_cpl_false]
  show lf (z i : ℂ) ((z (finRotate N i) : ℂ) - z i) + lf (z i : ℂ) ((z ((finRotate N).symm i) : ℂ) - z i) = -(1 / 2) * ((z i).im : ℂ) ^ 2 * _
  push_cast
  field_simp
  linear_combination h1 + h2

/-- **The derivative of the force along a variation**, through the second derivative of the coupling. -/
theorem pull_deriv (z : Fin N → ℍ) (ζ : Fin N → ℂ) (i : Fin N) : HasDerivAt (fun s : ℝ => pull (cz z + s • ζ) i)
    (-(((gx (z i) (z (finRotate N i)) + gx (z i) (z ((finRotate N).symm i)) : ℝ) : ℂ) + Complex.I * ((gy (z i) (z (finRotate N i)) + gy (z i) (z
    ((finRotate N).symm i)) : ℝ) : ℂ)) * ((ζ i).im : ℂ) -
      1 / 2 * ((z i).im : ℂ) ^ 2 * ((fderiv ℝ (fderiv ℝ cpl) (cz z) ζ (bv (i, true)) : ℂ) + Complex.I * (fderiv ℝ (fderiv ℝ cpl) (cz z) ζ (bv (i, false)) : ℂ))) 0 := by
  have hy : ((z i).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (z i).im_pos.ne'
  have hline : HasDerivAt (fun s : ℝ => cz z + s • ζ) ζ 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add (cz z)
  have h0 : cz z + (0 : ℝ) • ζ = cz z := by simp
  have hup : ∀ᶠ s : ℝ in 𝓝 0, cz z + s • ζ ∈ upN N := hline.continuousAt.eventually_mem (by rw [h0]; exact isOpen_upN.mem_nhds (cz_mem z))
  -- the gradient along the line
  have hC : ContDiffOn ℝ 3 (cpl (N := N)) (upN N) := contDiffOn_cpl (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ (cpl (N := N))) (fderiv ℝ (fderiv ℝ cpl) (cz z)) (cz z + (0 : ℝ) • ζ) := by
    rw [h0]
    exact (((hC.fderiv_of_isOpen isOpen_upN (m := 2) (by norm_num)).differentiableOn two_ne_zero).differentiableAt (isOpen_upN.mem_nhds (cz_mem z))).hasFDerivAt
  have hg := hd.comp_hasDerivAt (0 : ℝ) hline
  have hgj : ∀ j, HasDerivAt (fun s : ℝ => ((fderiv ℝ cpl (cz z + s • ζ) (bv j) : ℝ) : ℂ)) ((fderiv ℝ (fderiv ℝ cpl) (cz z) ζ (bv j) : ℝ) : ℂ) 0 := fun j =>
    ((hg.clm_apply (hasDerivAt_const (0 : ℝ) (bv j))).congr_deriv (by simp)).ofReal_comp
  have him : HasDerivAt (fun s : ℝ => (((cz z + s • ζ) i).im : ℂ)) ((ζ i).im : ℂ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (cz z + s • ζ) i) (ζ i) 0 := hasDerivAt_pi.1 hline i
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).ofReal_comp
  have key := ((him.pow 2).const_mul (-(1 / 2) : ℂ)).mul ((hgj (i, true)).add ((hgj (i, false)).const_mul Complex.I))
  refine (key.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hup] with s hs
    rw [grad_pull hs]
    rfl
  · have h0i : ((cz z + (0 : ℝ) • ζ) i).im = (z i).im := by rw [h0]; rfl
    simp only [Pi.pow_apply, h0i]
    simp only [Pi.add_apply (M := fun _ : ℝ => ℂ), h0, fderiv_cpl_true, fderiv_cpl_false]
    push_cast
    field_simp
    ring

/-! ## 3. The variation of the velocity -/

/-- The variation of the velocities: `K u + D π` as complex numbers, with `r = 2c₀`. -/
def velV (r : ℝ) (z : Fin N → ℍ) (a b : Fin N → ℝ) (u v : Fin N × Bool → ℝ) (i : Fin N) : ℂ :=
  ((2 * a i * u (i, false) + r * (z i).im ^ 2 * v (i, true) : ℝ) : ℂ) + ((2 * b i * u (i, false) + r * (z i).im ^ 2 * v (i, false) : ℝ) : ℂ) * Complex.I

theorem velV_re (r : ℝ) (z : Fin N → ℍ) (a b : Fin N → ℝ) (u v : Fin N × Bool → ℝ) (i : Fin N) : (velV r z a b u v i).re = 2 * a i * u (i, false) + r * (z i).im ^ 2 * v
    (i, true) := by
  rw [velV, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem velV_im (r : ℝ) (z : Fin N → ℍ) (a b : Fin N → ℝ) (u v : Fin N × Bool → ℝ) (i : Fin N) : (velV r z a b u v i).im = 2 * b i * u (i, false) + r * (z i).im ^ 2 * v
    (i, false) := by
  rw [velV, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

/-- The part of the derivative of `velV` without `N`. -/
def bdd (a b η x y : ℝ) : ℂ := ((2 * a * b * η + 2 * a * y + 2 * b * (x - 2 * a * η) : ℝ) : ℂ) + ((-(2 * a ^ 2 * η) - (a ^ 2 + b ^ 2) * η + 2 * b * y - 2 * a *
    (x - 2 * a * η) : ℝ) : ℂ) * Complex.I

section equations

variable {n : ℕ} {L σ τ : ℝ} {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ} {u v : ℝ → Fin (n + 1) × Bool → ℝ}

/-- The linearised equations of the lattice along `(z, a, b)`. -/
structure IsVariation (L : ℝ) (n : ℕ) (σ τ : ℝ) (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ) (u v : ℝ → Fin (n + 1) × Bool → ℝ) : Prop where
  du : ∀ t ∈ Icc σ τ, ∀ i, HasDerivWithinAt (fun s => u s i)
    (Matrix.mulVec (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))) (u t) i +
      Matrix.mulVec (cD (((n : ℝ) + 1) / (2 * L)) (cz (z t))) (v t) i) (Icc σ τ) t
  dv : ∀ t ∈ Icc σ τ, ∀ i, HasDerivWithinAt (fun s => v s i)
    (-(Matrix.mulVec (cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))) (u t) i +
      Matrix.mulVec (Matrix.transpose (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t)))) (v t) i)) (Icc σ τ) t

/-- The variation of the positions moves with the variation of the velocities. -/
theorem IsVariation.cvec_deriv (hL : 0 < L) (hv : IsVariation L n σ τ z a b u v) {t : ℝ} (ht : t ∈ Icc σ τ) (i : Fin (n + 1)) :
    HasDerivWithinAt (fun s => cvec (u s) i) (velV (((n : ℝ) + 1) / L) (z t) (a t) (b t) (u t) (v t) i) (Icc σ τ) t := by
  have hc : ((n : ℝ) + 1) / (2 * L) ≠ 0 := by positivity
  have hr : 2 * (((n : ℝ) + 1) / (2 * L)) = ((n : ℝ) + 1) / L := by field_simp
  have h1 := hv.du t ht (i, true)
  have h2 := hv.du t ht (i, false)
  rw [mulVec_cK hc, mulVec_cD, hr] at h1 h2
  exact (h1.ofReal_comp).add ((h2.ofReal_comp).mul_const Complex.I)

/-- **The variation of the velocities moves with the derivative of the force**, and a part without `N`. -/
theorem IsVariation.velV_deriv (hL : 0 < L) (hw : IsLatticeWaveMap L n σ τ z a b) (hv : IsVariation L n σ τ z a b u v) {t : ℝ} (ht : t ∈ Icc σ τ) (i : Fin (n + 1)) {F' : ℂ}
    (hF : HasDerivAt (fun s : ℝ => pull (cz (z t) + s • cvec (u t)) i) F' 0) :
    HasDerivWithinAt (fun s => velV (((n : ℝ) + 1) / L) (z s) (a s) (b s) (u s) (v s) i)
      (((Real.exp (-t) ^ 2 : ℝ) : ℂ) * ((((n : ℝ) + 1) / L : ℝ) : ℂ) ^ 2 * F' +
        bdd (a t i) (b t i) (u t (i, false)) (velV (((n : ℝ) + 1) / L) (z t) (a t) (b t) (u t) (v t) i).re (velV (((n : ℝ) + 1) / L) (z t) (a t) (b t) (u t) (v t) i).im)
        (Icc σ τ) t := by
  rw [hF.unique (pull_deriv (z t) (cvec (u t)) i)]
  have hc : ((n : ℝ) + 1) / (2 * L) ≠ 0 := by positivity
  have hr : ((n : ℝ) + 1) / (2 * L) = ((n : ℝ) + 1) / L / 2 := by field_simp
  have he : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hy : (z t i).im ≠ 0 := (z t i).im_pos.ne'
  have h2 := hv.du t ht (i, false)
  have h3 := hv.dv t ht (i, true)
  have h4 := hv.dv t ht (i, false)
  rw [mulVec_cK hc, mulVec_cD] at h2
  rw [mulVec_cW hc, mulVec_cKt hc, he] at h3 h4
  simp only [if_true, Bool.false_eq_true, if_false, hr, show ((cz (z t)) i).im = (z t i).im from rfl] at h2 h3 h4
  have ha := hw.da t ht i
  have hb := hw.db t ht i
  have hY := hw.dy t ht i
  have hr0 : ((n : ℝ) + 1) / L ≠ 0 := by positivity
  have hη : ((cvec (u t) i).im : ℂ) = (u t (i, false) : ℂ) := by simp [cvec]
  rw [hη]
  set r : ℝ := ((n : ℝ) + 1) / L with hrdef
  set Hx : ℝ := fderiv ℝ (fderiv ℝ cpl) (cz (z t)) (cvec (u t)) (bv (i, true))
  set Hy : ℝ := fderiv ℝ (fderiv ℝ cpl) (cz (z t)) (cvec (u t)) (bv (i, false))
  set Gx : ℝ := gx (z t i) (z t (finRotate (n + 1) i)) + gx (z t i) (z t ((finRotate (n + 1)).symm i))
  set Gy : ℝ := gy (z t i) (z t (finRotate (n + 1) i)) + gy (z t i) (z t ((finRotate (n + 1)).symm i))
  have d1 := (((ha.const_mul 2).mul h2).add (((hY.pow 2).const_mul r).mul h3)).ofReal_comp
  have d2 := ((((hb.const_mul 2).mul h2).add (((hY.pow 2).const_mul r).mul h4)).ofReal_comp).mul_const Complex.I
  rw [velV_re, velV_im]
  refine (d1.add d2).congr_deriv ?_
  have split : ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ 2 * (-((Gx : ℂ) + Complex.I * (Gy : ℂ)) * (u t (i, false) : ℂ) - 1 / 2 * ((z t i).im : ℂ) ^ 2 *
      ((Hx : ℂ) + Complex.I * (Hy : ℂ))) =
      ((Real.exp (-t) ^ 2 * r ^ 2 * (-Gx * u t (i, false) - 1 / 2 * (z t i).im ^ 2 * Hx) : ℝ) : ℂ) +
        ((Real.exp (-t) ^ 2 * r ^ 2 * (-Gy * u t (i, false) - 1 / 2 * (z t i).im ^ 2 * Hy) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have join : ∀ p q p' q' : ℝ, ((p : ℂ) + (q : ℂ) * Complex.I) + ((p' : ℂ) + (q' : ℂ) * Complex.I) = ((p + p' : ℝ) : ℂ) + ((q + q' : ℝ) : ℂ) * Complex.I := fun p q p' q' => by
    push_cast; ring
  rw [split, bdd, join]
  refine congrArg₂ (fun p q : ℝ => (p : ℂ) + (q : ℂ) * Complex.I) ?_ ?_
  · show 2 * (a t i * b t i - r ^ 2 / 2 * Real.exp (-t) ^ 2 * Gx) * u t (i, false) + 2 * a t i * (2 * b t i * u t (i, false) + 2 * (r / 2) * (z t i).im ^ 2 * v t (i, false)) +
      (r * ((2 : ℕ) * (z t i).im ^ (2 - 1) * ((z t i).im * b t i)) * v t (i, true) + r * (z t i).im ^ 2 * -(0 + r / 2 * Real.exp (-t) ^ 2 * Hx + 0)) = _
    push_cast
    ring
  · show 2 * (-a t i ^ 2 - r ^ 2 / 2 * Real.exp (-t) ^ 2 * Gy) * u t (i, false) + 2 * b t i * (2 * b t i * u t (i, false) + 2 * (r / 2) * (z t i).im ^ 2 * v t (i, false)) +
      (r * ((2 : ℕ) * (z t i).im ^ (2 - 1) * ((z t i).im * b t i)) * v t (i, false) + r * (z t i).im ^ 2 *
        -((a t i ^ 2 + b t i ^ 2) / (2 * (r / 2) * (z t i).im ^ 2) * u t (i, false) + r / 2 * Real.exp (-t) ^ 2 * Hy + (2 * a t i * v t (i, true) + 2 * b t i * v t (i,
        false)))) = _
    push_cast
    field_simp
    ring

end equations

end RH.GravityLaw.EinsteinLimit
