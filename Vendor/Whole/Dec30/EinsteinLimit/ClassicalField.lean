import Vendor.Whole.Dec30.EinsteinLimit.ClassicalStep
import Vendor.Whole.Dec30.EinsteinLimit.ClassicalEnergy
import Vendor.Whole.Dec30.EinsteinLimit.ClassicalTaylor

/-!
# The equation for the error of the lattice at a Gowdy wave

The unknowns are the error `e_j` of the position, the error `ν_j` of the velocity, and `d_j`, which will be the slope `N (e_{j+1} − e_j)`, `N = dens L n = (n + 1)/L`.

* `fld`: the vector field `e' = ν`, `ν_j' = src_j`, `d_j' = N (ν_{j+1} − ν_j)`; `src_j` is the lattice force at `Z(t, ja) + e_j`, minus `Z_tt(t, ja)`.
* `Sampled`: what is used of the wave at `n + 1` points; `sampled_of_wave`: a Gowdy wave satisfies it for all large `n`, with constants that do not depend on `n`.
* `src_le`: the source, minus its linear wave part, is bounded by the error and `1/N`. `exists_Lipschitz`: the field satisfies the hypotheses of `exists_in_ball`.
* **`apriori`**: a solution that starts at `0` and stays in the ball of radius `R ≤ min(1, μ)` has `‖u‖² ≤ (1 + e^{2τ}) G/(n + 1)`, with `G = gap L σ τ μ M` independent of `n`.

Used by name: `defect_le`, `energy_bound`, `IsWave.exists_bounds`, `IsWave.slopes`, `Good.lf`, `Good.field`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set RH.GravityLaw.RootIILimit

variable {L T0 σ τ μ M R : ℝ} {n : ℕ} {Z : ℝ × ℝ → ℂ}

/-! ## 1. The field -/

/-- The three unknowns at every point. -/
abbrev Ix (n : ℕ) : Type := Fin (n + 1) ⊕ (Fin (n + 1) ⊕ Fin (n + 1))

/-- The number of points per length. -/
def dens (L : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) / L

/-- The place of the point `j`. -/
def pt (L : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ := (j : ℕ) * (L / (n + 1))

/-- The slope of the wave to the next point. -/
def slP (Z : ℝ × ℝ → ℂ) (L : ℝ) (n : ℕ) (t : ℝ) (j : Fin (n + 1)) : ℂ := (dens L n : ℂ) * (Z (t, pt L n j + 1 / dens L n) - Z (t, pt L n j))

/-- The slope of the wave from the previous point. -/
def slM (Z : ℝ × ℝ → ℂ) (L : ℝ) (n : ℕ) (t : ℝ) (j : Fin (n + 1)) : ℂ := (dens L n : ℂ) * (Z (t, pt L n j) - Z (t, pt L n j + -(1 / dens L n)))

/-- The derivative of the error of the velocity. -/
def src (Z : ℝ × ℝ → ℂ) (L : ℝ) (n : ℕ) (t : ℝ) (x : Ix n → ℂ) (j : Fin (n + 1)) : ℂ :=
  -(Complex.I / ((Z (t, pt L n j) + x (Sum.inl j)).im : ℂ)) * (dt Z (t, pt L n j) + x (Sum.inr (Sum.inl j))) ^ 2 +
    ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (dens L n : ℂ) ^ 2 * (lf (Z (t, pt L n j) + x (Sum.inl j)) ((slP Z L n t j + x (Sum.inr (Sum.inr j))) / dens L n) +
      lf (Z (t, pt L n j) + x (Sum.inl j)) (-(slM Z L n t j + x (Sum.inr (Sum.inr ((finRotate (n + 1)).symm j)))) / dens L n)) - dt (dt Z) (t, pt L n j)

/-- The vector field of the error. -/
def fld (Z : ℝ × ℝ → ℂ) (L : ℝ) (n : ℕ) (t : ℝ) (x : Ix n → ℂ) : Ix n → ℂ :=
  Sum.elim (fun j => x (Sum.inr (Sum.inl j))) (Sum.elim (src Z L n t x) fun j => (dens L n : ℂ) * (x (Sum.inr (Sum.inl (finRotate (n + 1) j))) - x (Sum.inr (Sum.inl j))))

/-! ## 2. The wave at the points of the lattice -/

/-- What is used of the wave at the points of the lattice, on the times `[σ, τ]`. -/
structure Sampled (Z : ℝ × ℝ → ℂ) (L : ℝ) (n : ℕ) (σ τ μ M : ℝ) : Prop where
  μ0 : 0 < μ
  M0 : 0 ≤ M
  N1 : 1 ≤ dens L n
  NM : M / dens L n ≤ 1
  Nμ : (M + 2) / dens L n ≤ μ / 2
  im : ∀ t ∈ Icc σ τ, ∀ j, 2 * μ ≤ (Z (t, pt L n j)).im
  V : ∀ t ∈ Icc σ τ, ∀ j, ‖dt Z (t, pt L n j)‖ ≤ M
  Q : ∀ t ∈ Icc σ τ, ∀ j, ‖dθ Z (t, pt L n j)‖ ≤ M
  Dp : ∀ t ∈ Icc σ τ, ∀ j, ‖slP Z L n t j - dθ Z (t, pt L n j)‖ ≤ M / dens L n
  Dm : ∀ t ∈ Icc σ τ, ∀ j, ‖slM Z L n t j - dθ Z (t, pt L n j)‖ ≤ M / dens L n
  S : ∀ t ∈ Icc σ τ, ∀ j, ‖(dens L n : ℂ) * (slP Z L n t j - slM Z L n t j) - dθ (dθ Z) (t, pt L n j)‖ ≤ 2 * M / dens L n

theorem pt_mem (hL : 0 < L) (j : Fin (n + 1)) : pt L n j ∈ Icc 0 L := by
  have h1 : ((j : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by have := j.2.le; exact_mod_cast this
  refine ⟨by unfold pt; positivity, ?_⟩
  calc pt L n j ≤ ((n : ℝ) + 1) * (L / (n + 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = L := by field_simp

/-- **A Gowdy wave is sampled with constants that do not depend on the number of points.** -/
theorem sampled_of_wave (hZ : IsWave L T0 Z) (hL : 0 < L) (hσ : T0 < σ) (hστ : σ ≤ τ) :
    ∃ μ M : ℝ, 0 < μ ∧ 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ dens L n → M / dens L n ≤ 1 → (M + 2) / dens L n ≤ μ / 2 → Sampled Z L n σ τ μ M := by
  obtain ⟨μ, M, hμ, hM, hb⟩ := hZ.exists_bounds hL hσ hστ
  refine ⟨μ / 2, M, by positivity, by linarith, fun n h1 h2 h3 => ?_⟩
  have hin : ∀ j, pt L n j ∈ Icc (-L) (2 * L) := fun j => ⟨by linarith [(pt_mem hL j).1], by linarith [(pt_mem hL j).2]⟩
  have hNL : 1 / dens L n ≤ L := by
    rw [dens, one_div_div]
    exact div_le_self hL.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs := fun t (ht : t ∈ Icc σ τ) j => hZ.slopes hσ hM (fun t ht θ hθ => (hb t ht θ hθ).2.2.2) (by linarith) hNL ht (pt_mem hL (n := n) j)
  exact ⟨by positivity, by linarith, h1, h2, h3, fun t ht j => by linarith [(hb t ht _ (hin j)).1], fun t ht j => (hb t ht _ (hin j)).2.1, fun t ht j => (hb t ht _ (hin j)).2.2.1,
    fun t ht j => (hs t ht j).1, fun t ht j => (hs t ht j).2.1, fun t ht j => (hs t ht j).2.2⟩

namespace Sampled

variable (hD : Sampled Z L n σ τ μ M)

include hD

theorem im_near {t : ℝ} (ht : t ∈ Icc σ τ) {x : Ix n → ℂ} (hx : ‖x‖ ≤ μ) (j : Fin (n + 1)) : μ ≤ (Z (t, pt L n j) + x (Sum.inl j)).im := by
  have h1 := (abs_le.1 ((Complex.abs_im_le_norm (x (Sum.inl j))).trans ((norm_le_pi_norm x _).trans hx))).1
  rw [Complex.add_im]
  linarith [hD.im t ht j]

theorem DpM {t : ℝ} (ht : t ∈ Icc σ τ) (j : Fin (n + 1)) : ‖slP Z L n t j‖ ≤ M + 1 := by
  have h1 := norm_le_norm_add_norm_sub' (slP Z L n t j) (dθ Z (t, pt L n j))
  linarith [hD.Dp t ht j, hD.Q t ht j, hD.NM]

theorem DmM {t : ℝ} (ht : t ∈ Icc σ τ) (j : Fin (n + 1)) : ‖slM Z L n t j‖ ≤ M + 1 := by
  have h1 := norm_le_norm_add_norm_sub' (slM Z L n t j) (dθ Z (t, pt L n j))
  linarith [hD.Dm t ht j, hD.Q t ht j, hD.NM]

/-- The step from a point to its neighbour is short. -/
theorem step_le {D d : ℂ} (hDM : ‖D‖ ≤ M + 1) (hd : ‖d‖ ≤ 1) : ‖(D + d) / (dens L n : ℂ)‖ ≤ μ / 2 := by
  have hN : 0 < dens L n := by linarith [hD.N1]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) hN.le).trans hD.Nμ

/-- **The source, minus the linear wave part, is bounded by the error and the spacing.** -/
theorem src_le (hZ : IsWave L T0 Z) (hσ : T0 < σ) {t : ℝ} (ht : t ∈ Icc σ τ) {x : Ix n → ℂ} (hx : ‖x‖ ≤ μ) (hx1 : ‖x‖ ≤ 1) (j : Fin (n + 1)) :
    ‖src Z L n t x j - ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (dens L n : ℂ) * (x (Sum.inr (Sum.inr j)) - x (Sum.inr (Sum.inr ((finRotate (n + 1)).symm j))))‖ ≤
      defC μ M (Real.exp (-σ) ^ 2) * (‖x (Sum.inl j)‖ + ‖x (Sum.inr (Sum.inl j))‖ + ‖x (Sum.inr (Sum.inr j))‖ + ‖x (Sum.inr (Sum.inr ((finRotate
      (n + 1)).symm j)))‖ + 1 / dens L n) := by
  have hx' : ∀ i, ‖x i‖ ≤ 1 := fun i => (norm_le_pi_norm x i).trans hx1
  have hN : 0 < dens L n := by linarith [hD.N1]
  have hA : dt (dt Z) (t, pt L n j) = ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * dθ (dθ Z) (t, pt L n j) -
      Complex.I / ((Z (t, pt L n j)).im : ℂ) * (dt Z (t, pt L n j) ^ 2 - ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * dθ Z (t, pt L n j) ^ 2) := by
    rw [Complex.ofReal_pow]; exact hZ.eqn (t, pt L n j) (hσ.trans_le ht.1)
  have h1 := defect_le (N := dens L n) (c := Real.exp (-t) ^ 2) hD.μ0 hD.M0 hD.N1 hD.Nμ (sq_nonneg _) (by linarith [hD.im t ht j, hD.μ0]) (hD.im_near ht hx j)
      (hD.V t ht j) (hD.Q t ht j)
    (hD.Dp t ht j) (hD.Dm t ht j) (hD.DpM ht j) (hD.DmM ht j) (hD.S t ht j) hA (hx' (Sum.inr (Sum.inl j))) (hx' (Sum.inr (Sum.inr j))) (hx' (Sum.inr (Sum.inr ((finRotate
    (n + 1)).symm j))))
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h2 : Real.exp (-t) ^ 2 ≤ Real.exp (-σ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith [ht.1])) 2
  have := hD.μ0
  have := hD.M0
  unfold defC
  gcongr

/-- The source is a good field. -/
theorem good_src (hZ : IsWave L T0 Z) (hσ : T0 < σ) (hRμ : R ≤ μ) (hR1 : R ≤ 1) (j : Fin (n + 1)) : Good (Icc σ τ) R fun t (x : Ix n → ℂ) => src Z L n t x j := by
  have hS : IsCompact (Icc σ τ) := isCompact_Icc
  have cZ : ∀ θ, ContinuousOn (fun t => Z (t, θ)) (Icc σ τ) := fun θ t ht => (hZ.hasDerivAt_t (hσ.trans_le ht.1) θ).continuousAt.continuousWithinAt
  have cV : ∀ θ, ContinuousOn (fun t => dt Z (t, θ)) (Icc σ τ) := fun θ t ht => (hZ.hasDerivAt_tt (hσ.trans_le ht.1) θ).continuousAt.continuousWithinAt
  have cP : ContinuousOn (fun t => slP Z L n t j) (Icc σ τ) := continuousOn_const.mul ((cZ _).sub (cZ _))
  have cM : ContinuousOn (fun t => slM Z L n t j) (Icc σ τ) := continuousOn_const.mul ((cZ _).sub (cZ _))
  have g1 : Good (Icc σ τ) R fun t (x : Ix n → ℂ) => Z (t, pt L n j) + x (Sum.inl j) := (Good.time hS (cZ _)).add (Good.coord _)
  have g2 : Good (Icc σ τ) R fun t (x : Ix n → ℂ) => dt Z (t, pt L n j) + x (Sum.inr (Sum.inl j)) := (Good.time hS (cV _)).add (Good.coord _)
  have g3 : Good (Icc σ τ) R fun t (x : Ix n → ℂ) => (slP Z L n t j + x (Sum.inr (Sum.inr j))) / dens L n :=
    (((Good.time hS cP).add (Good.coord (Sum.inr (Sum.inr j)))).mul (Good.const ((dens L n : ℂ)⁻¹))).congr fun t _ x _ => div_eq_mul_inv _ _
  have g4 : Good (Icc σ τ) R fun t (x : Ix n → ℂ) => -(slM Z L n t j + x (Sum.inr (Sum.inr ((finRotate (n + 1)).symm j)))) / dens L n :=
    (((Good.time hS cM).add (Good.coord (Sum.inr (Sum.inr ((finRotate (n + 1)).symm j))))).neg.mul (Good.const ((dens L n : ℂ)⁻¹))).congr fun t _ x _ => div_eq_mul_inv _ _
  have g5 : Good (Icc σ τ) R fun t (_ : Ix n → ℂ) => ((Real.exp (-t) ^ 2 : ℝ) : ℂ) := Good.time hS (Continuous.continuousOn (Complex.continuous_ofReal.comp (by fun_prop)))
  have hi : ∀ t ∈ Icc σ τ, ∀ x : Ix n → ℂ, ‖x‖ ≤ R → μ ≤ (Z (t, pt L n j) + x (Sum.inl j)).im := fun t ht x hx => hD.im_near ht (hx.trans hRμ) j
  have f1 := g1.lf g3 hD.μ0 hi fun t ht x hx => hD.step_le (hD.DpM ht j) ((norm_le_pi_norm x _).trans (hx.trans hR1))
  have f2 := g1.lf g4 hD.μ0 hi fun t ht x hx => by
    rw [neg_div, norm_neg]; exact hD.step_le (hD.DmM ht j) ((norm_le_pi_norm x _).trans (hx.trans hR1))
  refine (((((Good.const (-Complex.I)).mul (g1.invIm hD.μ0 hi)).mul g2.sq).add ((g5.mul (Good.const ((dens L n : ℂ) ^ 2))).mul (f1.add f2))).sub (Good.time hS
      (hZ.continuousOn_tt hσ (pt L n j)))).congr
    fun t _ x _ => ?_
  rw [src]
  ring

/-- The field satisfies the hypotheses of `exists_in_ball`. -/
theorem exists_Lipschitz (hZ : IsWave L T0 Z) (hσ : T0 < σ) (hRμ : R ≤ μ) (hR1 : R ≤ 1) : ∃ K, 0 ≤ K ∧
    (∀ t ∈ Icc σ τ, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖fld Z L n t x - fld Z L n t y‖ ≤ K * ‖x - y‖) ∧ ∀ x, ‖x‖ ≤ R → ContinuousOn (fun t => fld Z L n t x) (Icc σ τ) := by
  refine Good.field fun i => ?_
  rcases i with j | j | j
  · exact Good.coord _
  · exact hD.good_src hZ hσ hRμ hR1 j
  · exact (Good.const _).mul ((Good.coord _).sub (Good.coord _))

end Sampled

/-! ## 3. The bound -/

/-- The constant of `apriori`. -/
def gap (L σ τ μ M : ℝ) : ℝ := 5 * defC μ M (Real.exp (-σ) ^ 2) ^ 2 * L ^ 2 * (τ - σ) * Real.exp (grow (defC μ M (Real.exp (-σ) ^ 2)) τ * Real.exp τ * Real.exp (-σ))

/-- **Solutions in the ball are of the size `1/√(n + 1)`.** -/
theorem Sampled.apriori (hD : Sampled Z L n σ τ μ M) (hZ : IsWave L T0 Z) (hL : 0 < L) (hσ : T0 < σ) (hRμ : R ≤ μ) (hR1 : R ≤ 1) {T : ℝ} (hT : T ∈ Icc σ τ)
    {u : ℝ → Ix n → ℂ} (h0 : u σ = 0)
    (hu : ∀ t ∈ Icc σ T, HasDerivWithinAt u (fld Z L n t (u t)) (Icc σ T) t) (hR : ∀ t ∈ Icc σ T, ‖u t‖ ≤ R) (i : Ix n) : ‖u T i‖ ^ 2 ≤ (1 + Real.exp τ ^ 2) *
    (gap L σ τ μ M / (n + 1)) := by
  set C := defC μ M (Real.exp (-σ) ^ 2) with hC
  have hsub : Icc σ T ⊆ Icc σ τ := Icc_subset_Icc_right hT.2
  have hTm : T ∈ Icc σ T := right_mem_Icc.2 hT.1
  have hc := fun t ht i => hasDerivWithinAt_pi.1 (hu t ht) i
  have hb := fun j => energy_bound (n := n) (σ := σ) (T := T) (τ := τ) (N := dens L n) (C := C) (h := 1 / dens L n) (e := fun t j => u t (Sum.inl j)) (ν := fun t j => u t
      (Sum.inr (Sum.inl j)))
    (d := fun t j => u t (Sum.inr (Sum.inr j)))
    (X := fun t j => src Z L n t (u t) j - ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (dens L n : ℂ) * (u t (Sum.inr (Sum.inr j)) - u t (Sum.inr (Sum.inr ((finRotate (n + 1)).symm j)))))
    hT.2 (fun t ht j => hc t ht (Sum.inl j)) (fun t ht j => (hc t ht (Sum.inr (Sum.inl j))).congr_deriv (by rw [add_sub_cancel]; rfl)) (fun t ht j => hc t ht (Sum.inr (Sum.inr j)))
    (fun t ht j => hD.src_le hZ hσ (hsub ht) ((hR t ht).trans hRμ) ((hR t ht).trans hR1) j) (fun j => by rw [h0]; rfl) (fun j => by rw [h0]; rfl) (fun j => by rw [h0]; rfl) hTm j
  have hG : 5 * C ^ 2 * (((n : ℝ) + 1) * (1 / dens L n) ^ 2) * (T - σ) * Real.exp (grow C τ * Real.exp τ * Real.exp (-σ)) ≤ gap L σ τ μ M / (n + 1) := by
    have e1 : ((n : ℝ) + 1) * (1 / dens L n) ^ 2 = L ^ 2 / (n + 1) := by rw [dens]; field_simp
    rw [e1, gap, ← hC]
    calc _ ≤ 5 * C ^ 2 * (L ^ 2 / (n + 1)) * (τ - σ) * Real.exp (grow C τ * Real.exp τ * Real.exp (-σ)) := by gcongr; exact hT.2
      _ = _ := by ring
  set G := gap L σ τ μ M / (n + 1) with hGdef
  have hb' : ∀ j, ‖u T (Sum.inl j)‖ ^ 2 + ‖u T (Sum.inr (Sum.inl j))‖ ^ 2 + Real.exp (-T) ^ 2 * ‖u T (Sum.inr (Sum.inr j))‖ ^ 2 ≤ G := fun j => (hb j).trans hG
  have hG0 : 0 ≤ G := le_trans (by positivity) (hb' 0)
  have hg : 0 ≤ Real.exp τ ^ 2 * G := by positivity
  rcases i with j | j | j
  · have := hb' j
    have : 0 ≤ ‖u T (Sum.inr (Sum.inl j))‖ ^ 2 + Real.exp (-T) ^ 2 * ‖u T (Sum.inr (Sum.inr j))‖ ^ 2 := by positivity
    linarith
  · have := hb' j
    have : 0 ≤ ‖u T (Sum.inl j)‖ ^ 2 + Real.exp (-T) ^ 2 * ‖u T (Sum.inr (Sum.inr j))‖ ^ 2 := by positivity
    linarith
  · have h1 := hb' j
    have h2 : 0 ≤ ‖u T (Sum.inl j)‖ ^ 2 + ‖u T (Sum.inr (Sum.inl j))‖ ^ 2 := by positivity
    have h3 : 1 ≤ Real.exp τ ^ 2 * Real.exp (-T) ^ 2 := by
      rw [← mul_pow, ← Real.exp_add]; exact one_le_pow₀ (Real.one_le_exp (by linarith [hT.2]))
    have h4 := mul_le_mul_of_nonneg_left (show Real.exp (-T) ^ 2 * ‖u T (Sum.inr (Sum.inr j))‖ ^ 2 ≤ G by linarith) (sq_nonneg (Real.exp τ))
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖u T (Sum.inr (Sum.inr j))‖)
    linarith

end RH.GravityLaw.EinsteinLimit
