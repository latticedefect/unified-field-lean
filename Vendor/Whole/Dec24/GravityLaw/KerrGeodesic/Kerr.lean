import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.General
import Vendor.Whole.Dec24.GravityLaw.Horizon.Ingoing

/-!
# The geodesic equations of the Kerr metric in momentum form

For `kerrBL` (Boyer–Lindquist) and `kerrIn` (ingoing coordinates), with `W = v^t − a sin²θ v^φ` and `X = (r² + a²) v^φ − a v^t`: the
quadratic form is `(−Δ W² + sin²θ X²)/Σ` plus the `r`, `θ` part (`quad_BL`, `quad_In`), and the partials of it that drive the momentum
are computed in closed form (`force_BL_r`, `force_BL_θ`, `force_In_r`, `force_In_θ`).

On the proof path: the photon orbits, the principal null rays, Carter's constant and the stable orbits all use these four formulas.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrGeodesic

open Real Matrix Filter Topology RH.QueensKerr RH.GravityLaw.Horizon

variable {M a : ℝ}

/-- `W = v^t − a sin²θ v^φ`. -/
def fW (a θ : ℝ) (v : Coord 4) : ℝ := v 0 - a * sin θ ^ 2 * v 3

/-- `X = (r² + a²) v^φ − a v^t`. -/
def fX (a r : ℝ) (v : Coord 4) : ℝ := (r ^ 2 + a ^ 2) * v 3 - a * v 0

/-- The `t, φ` part of the metric, `(−Δ W² + sin²θ X²)/Σ`. -/
def fB (M a r θ : ℝ) (v : Coord 4) : ℝ := (-(Del M a r) * fW a θ v ^ 2 + sin θ ^ 2 * fX a r v ^ 2) / Sig a r θ

theorem Sig_sin (a r θ : ℝ) : Sig a r θ = r ^ 2 + a ^ 2 - a ^ 2 * sin θ ^ 2 := Sig_eq a r θ

theorem fB_eq {r θ : ℝ} (hS : Sig a r θ ≠ 0) (v : Coord 4) :
    -(1 - 2 * M * r / Sig a r θ) * v 0 ^ 2 - 4 * M * r * a * sin θ ^ 2 / Sig a r θ * v 0 * v 3 +
      sin θ ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * sin θ ^ 2 / Sig a r θ) * v 3 ^ 2 = fB M a r θ v := by
  have e := Sig_sin a r θ
  unfold fB fW fX Del
  generalize Sig a r θ = S at *
  field_simp
  subst e; ring

/-- The quadratic form of the Boyer–Lindquist metric. -/
theorem quad_BL {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (v : Coord 4) :
    quad (kerrBL M a) p v = fB M a (p 1) (p 2) v + Sig a (p 1) (p 2) / Del M a (p 1) * v 1 ^ 2 +
      Sig a (p 1) (p 2) * v 2 ^ 2 := by
  rw [quad_kerrBL, ← fB_eq hS]
  unfold kerr Sig Del; ring

/-- The quadratic form of the ingoing metric. -/
theorem quad_In {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (v : Coord 4) :
    quad (kerrIn M a) p v = fB M a (p 1) (p 2) v + 2 * v 1 * fW a (p 2) v + Sig a (p 1) (p 2) * v 2 ^ 2 := by
  rw [← fB_eq hS]
  simp [quad, kerrIn, fW, dotProduct, mulVec, Fin.sum_univ_four]
  ring

/-! ## Derivatives of the form in `r` and `θ` -/

theorem hasDerivAt_Sig_r (a r θ : ℝ) : HasDerivAt (fun x => Sig a x θ) (2 * r) r := by
  unfold Sig
  exact (((hasDerivAt_id r).pow 2).add_const _).congr_deriv (by simp)

theorem hasDerivAt_Sig_θ (a r θ : ℝ) : HasDerivAt (fun x => Sig a r x) (-(2 * a ^ 2 * cos θ * sin θ)) θ := by
  unfold Sig
  exact ((((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_add (r ^ 2)).congr_deriv (by push_cast; ring)

theorem hasDerivAt_Del (M a r : ℝ) : HasDerivAt (Del M a) (2 * r - 2 * M) r := by
  have := ((((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul (2 * M))).add_const (a ^ 2))
  exact this.congr_deriv (by simp)

/-- `∂_r` of the `t, φ` part. -/
def fBr (M a r θ : ℝ) (v : Coord 4) : ℝ :=
  ((-(2 * r - 2 * M) * fW a θ v ^ 2 + sin θ ^ 2 * (2 * fX a r v * (2 * r * v 3))) * Sig a r θ -
    (-(Del M a r) * fW a θ v ^ 2 + sin θ ^ 2 * fX a r v ^ 2) * (2 * r)) / Sig a r θ ^ 2

/-- `∂_θ` of the `t, φ` part. -/
def fBθ (M a r θ : ℝ) (v : Coord 4) : ℝ :=
  ((-(Del M a r) * (2 * fW a θ v * -(a * (2 * sin θ * cos θ) * v 3)) + 2 * sin θ * cos θ * fX a r v ^ 2) * Sig a r θ -
    (-(Del M a r) * fW a θ v ^ 2 + sin θ ^ 2 * fX a r v ^ 2) * -(2 * a ^ 2 * cos θ * sin θ)) / Sig a r θ ^ 2

theorem hasDerivAt_fX (a r : ℝ) (v : Coord 4) : HasDerivAt (fun x => fX a x v) (2 * r * v 3) r := by
  unfold fX
  exact ((((hasDerivAt_id r).pow 2).add_const (a ^ 2)).mul_const (v 3) |>.sub_const (a * v 0)).congr_deriv (by simp)

theorem hasDerivAt_sin_sq (θ : ℝ) : HasDerivAt (fun x => sin x ^ 2) (2 * sin θ * cos θ) θ :=
  ((hasDerivAt_sin θ).pow 2).congr_deriv (by push_cast; ring)

theorem hasDerivAt_fW (a θ : ℝ) (v : Coord 4) :
    HasDerivAt (fun x => fW a x v) (-(a * (2 * sin θ * cos θ) * v 3)) θ := by
  unfold fW
  exact (((hasDerivAt_sin_sq θ).const_mul a).mul_const (v 3)).const_sub (v 0)

theorem hasDerivAt_fB_r {r θ : ℝ} (hS : Sig a r θ ≠ 0) (v : Coord 4) :
    HasDerivAt (fun x => fB M a x θ v) (fBr M a r θ v) r := by
  have h1 : HasDerivAt (fun x => -(Del M a x) * fW a θ v ^ 2 + sin θ ^ 2 * fX a x v ^ 2)
      (-(2 * r - 2 * M) * fW a θ v ^ 2 + sin θ ^ 2 * (2 * fX a r v * (2 * r * v 3))) r :=
    (((hasDerivAt_Del M a r).neg.mul_const _).add (((hasDerivAt_fX a r v).pow 2).const_mul _)).congr_deriv
      (by push_cast; ring)
  exact h1.div (hasDerivAt_Sig_r a r θ) hS

theorem hasDerivAt_fB_θ {r θ : ℝ} (hS : Sig a r θ ≠ 0) (v : Coord 4) :
    HasDerivAt (fun x => fB M a r x v) (fBθ M a r θ v) θ := by
  have h1 : HasDerivAt (fun x => -(Del M a r) * fW a x v ^ 2 + sin x ^ 2 * fX a r v ^ 2)
      (-(Del M a r) * (2 * fW a θ v * -(a * (2 * sin θ * cos θ) * v 3)) + 2 * sin θ * cos θ * fX a r v ^ 2) θ :=
    ((((hasDerivAt_fW a θ v).pow 2).const_mul _).add ((hasDerivAt_sin_sq θ).mul_const _)).congr_deriv
      (by push_cast; ring)
  exact h1.div (hasDerivAt_Sig_θ a r θ) hS

/-! ## Regularity -/

theorem differentiableAt_Sig (a : ℝ) (p : Coord 4) : DifferentiableAt ℝ (fun q : Coord 4 => Sig a (q 1) (q 2)) p := by
  unfold Sig; fun_prop

theorem differentiableAt_Del (M a : ℝ) (p : Coord 4) : DifferentiableAt ℝ (fun q : Coord 4 => Del M a (q 1)) p := by
  unfold Del; fun_prop

theorem differentiableAt_div {f d : Coord 4 → ℝ} {p : Coord 4} (hf : DifferentiableAt ℝ f p) (h : DifferentiableAt ℝ d p)
    (hd : d p ≠ 0) : DifferentiableAt ℝ (fun q => f q / d q) p := by
  simp only [div_eq_mul_inv]; exact hf.fun_mul (h.fun_inv hd)

theorem differentiableAt_div_Sig {f : Coord 4 → ℝ} {p : Coord 4} (hf : DifferentiableAt ℝ f p) (hS : Sig a (p 1) (p 2) ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / Sig a (q 1) (q 2)) p :=
  differentiableAt_div (d := fun q : Coord 4 => Sig a (q 1) (q 2)) hf (differentiableAt_Sig a p) hS

theorem regular_BL {p : Coord 4} (hp : p ∈ kerrDomain M a) : RegularAt (kerrBL M a) p where
  symm := kerrBL_isSymm M a
  det := det_kerrBL_ne_zero hp
  diff := by
    obtain ⟨hS, hD, -⟩ := hp
    have h1 := differentiableAt_Sig a p
    have h2 := differentiableAt_Del M a p
    have h00 : DifferentiableAt ℝ (fun q : Coord 4 => -(1 - 2 * M * q 1 / Sig a (q 1) (q 2))) p := by
      have k : DifferentiableAt ℝ (fun q : Coord 4 => 2 * M * q 1 / Sig a (q 1) (q 2)) p :=
        differentiableAt_div_Sig (show DifferentiableAt ℝ (fun q : Coord 4 => 2 * M * q 1) p by fun_prop) hS
      exact ((differentiableAt_const _).fun_sub k).fun_neg
    have h03 : DifferentiableAt ℝ (fun q : Coord 4 => -(2 * M * q 1 * a * sin (q 2) ^ 2 / Sig a (q 1) (q 2))) p :=
      (differentiableAt_div_Sig (show DifferentiableAt ℝ (fun q : Coord 4 => 2 * M * q 1 * a * sin (q 2) ^ 2) p by fun_prop) hS).fun_neg
    have h11 : DifferentiableAt ℝ (fun q : Coord 4 => Sig a (q 1) (q 2) / Del M a (q 1)) p := 
      differentiableAt_div (f := fun q : Coord 4 => Sig a (q 1) (q 2)) (d := fun q : Coord 4 => Del M a (q 1)) h1 h2 hD
    have h33 : DifferentiableAt ℝ (fun q : Coord 4 =>
        sin (q 2) ^ 2 * (q 1 ^ 2 + a ^ 2 + 2 * M * q 1 * a ^ 2 * sin (q 2) ^ 2 / Sig a (q 1) (q 2))) p :=
      (show DifferentiableAt ℝ (fun q : Coord 4 => sin (q 2) ^ 2) p by fun_prop).fun_mul
        ((show DifferentiableAt ℝ (fun q : Coord 4 => q 1 ^ 2 + a ^ 2) p by fun_prop).fun_add
          (differentiableAt_div_Sig (show DifferentiableAt ℝ (fun q : Coord 4 => 2 * M * q 1 * a ^ 2 * sin (q 2) ^ 2) p by fun_prop) hS))
    have h0 : DifferentiableAt ℝ (fun _ : Coord 4 => (0 : ℝ)) p := differentiableAt_const _
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact h0 | exact h00 | exact h03 | exact h11 | exact h1 | exact h33

theorem regular_In {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (hs : sin (p 2) ≠ 0) : RegularAt (kerrIn M a) p where
  symm := kerrIn_isSymm M a
  det := det_kerrIn_ne_zero hS hs
  diff i j := (contDiffAt_kerrIn hS i j).differentiableAt (by simp)

theorem differentiableAt_quad {n : ℕ} {g : MetricField n} {p : Coord n} (hg : RegularAt g p) (v : Coord n) :
    DifferentiableAt ℝ (fun q => quad g q v) p := by
  unfold quad dotProduct mulVec dotProduct
  exact DifferentiableAt.fun_sum fun i _ => (DifferentiableAt.fun_sum fun j _ => (hg.diff i j).mul_const _).const_mul _

theorem isOpen_domain (M a : ℝ) : IsOpen (kerrDomain M a) := by
  have h1 : Continuous fun p : Coord 4 => Sig a (p 1) (p 2) := by unfold Sig; fun_prop
  have h2 : Continuous fun p : Coord 4 => Del M a (p 1) := by unfold Del; fun_prop
  have h3 : Continuous fun p : Coord 4 => sin (p 2) := by fun_prop
  exact (isOpen_ne_fun h1 continuous_const).inter ((isOpen_ne_fun h2 continuous_const).inter
    (isOpen_ne_fun h3 continuous_const))

theorem eventually_Sig_r {r θ : ℝ} (hS : Sig a r θ ≠ 0) : ∀ᶠ x in 𝓝 r, Sig a x θ ≠ 0 :=
  (hasDerivAt_Sig_r a r θ).continuousAt.eventually_ne hS

theorem eventually_Sig_θ {r θ : ℝ} (hS : Sig a r θ ≠ 0) : ∀ᶠ x in 𝓝 θ, Sig a r x ≠ 0 :=
  (hasDerivAt_Sig_θ a r θ).continuousAt.eventually_ne hS

/-! ## The four forces -/

theorem force_BL_t (M a : ℝ) (p v : Coord 4) : coordPartial 0 (fun q => quad (kerrBL M a) q v) p = 0 :=
  coordPartial_eq_zero (fun q s => by simp only [quad_kerrBL]; simp) p

theorem force_BL_φ (M a : ℝ) (p v : Coord 4) : coordPartial 3 (fun q => quad (kerrBL M a) q v) p = 0 :=
  coordPartial_eq_zero (fun q s => by simp only [quad_kerrBL]; simp) p

theorem force_BL_r {p : Coord 4} (hp : p ∈ kerrDomain M a) (v : Coord 4) :
    coordPartial 1 (fun q => quad (kerrBL M a) q v) p = fBr M a (p 1) (p 2) v +
      (2 * p 1 * Del M a (p 1) - Sig a (p 1) (p 2) * (2 * p 1 - 2 * M)) / Del M a (p 1) ^ 2 * v 1 ^ 2 +
      2 * p 1 * v 2 ^ 2 := by
  have h := ((hasDerivAt_fB_r (M := M) hp.1 v).add
    (((hasDerivAt_Sig_r a (p 1) (p 2)).div (hasDerivAt_Del M a (p 1)) hp.2.1).mul_const (v 1 ^ 2))).add
    ((hasDerivAt_Sig_r a (p 1) (p 2)).mul_const (v 2 ^ 2))
  rw [coordPartial_eq_deriv (differentiableAt_quad (regular_BL hp) v), ← h.deriv]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_Sig_r hp.1] with x hx
  rw [quad_BL (by simpa using hx)]
  simp

theorem force_BL_θ {p : Coord 4} (hp : p ∈ kerrDomain M a) (v : Coord 4) :
    coordPartial 2 (fun q => quad (kerrBL M a) q v) p = fBθ M a (p 1) (p 2) v +
      -(2 * a ^ 2 * cos (p 2) * sin (p 2)) / Del M a (p 1) * v 1 ^ 2 +
      -(2 * a ^ 2 * cos (p 2) * sin (p 2)) * v 2 ^ 2 := by
  have h := ((hasDerivAt_fB_θ (M := M) hp.1 v).add
    (((hasDerivAt_Sig_θ a (p 1) (p 2)).div_const (Del M a (p 1))).mul_const (v 1 ^ 2))).add
    ((hasDerivAt_Sig_θ a (p 1) (p 2)).mul_const (v 2 ^ 2))
  rw [coordPartial_eq_deriv (differentiableAt_quad (regular_BL hp) v), ← h.deriv]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_Sig_θ hp.1] with x hx
  rw [quad_BL (by simpa using hx)]
  simp

theorem quad_In_update (M a : ℝ) (p v : Coord 4) (k : Fin 4) (hk : k = 0 ∨ k = 3) (s : ℝ) :
    quad (kerrIn M a) (Function.update p k s) v = quad (kerrIn M a) p v := by
  rcases hk with rfl | rfl <;> simp [quad, kerrIn]

theorem force_In_t (M a : ℝ) (p v : Coord 4) : coordPartial 0 (fun q => quad (kerrIn M a) q v) p = 0 :=
  coordPartial_eq_zero (fun q s => quad_In_update M a q v 0 (.inl rfl) s) p

theorem force_In_φ (M a : ℝ) (p v : Coord 4) : coordPartial 3 (fun q => quad (kerrIn M a) q v) p = 0 :=
  coordPartial_eq_zero (fun q s => quad_In_update M a q v 3 (.inr rfl) s) p

theorem force_In_r {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (hs : sin (p 2) ≠ 0) (v : Coord 4) :
    coordPartial 1 (fun q => quad (kerrIn M a) q v) p = fBr M a (p 1) (p 2) v + 2 * p 1 * v 2 ^ 2 := by
  have h := ((hasDerivAt_fB_r (M := M) hS v).add_const (2 * v 1 * fW a (p 2) v)).add
    ((hasDerivAt_Sig_r a (p 1) (p 2)).mul_const (v 2 ^ 2))
  rw [coordPartial_eq_deriv (differentiableAt_quad (regular_In hS hs) v), ← h.deriv]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_Sig_r hS] with x hx
  rw [quad_In (by simpa using hx)]
  simp

theorem force_In_θ {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (hs : sin (p 2) ≠ 0) (v : Coord 4) :
    coordPartial 2 (fun q => quad (kerrIn M a) q v) p = fBθ M a (p 1) (p 2) v +
      2 * v 1 * -(a * (2 * sin (p 2) * cos (p 2)) * v 3) + -(2 * a ^ 2 * cos (p 2) * sin (p 2)) * v 2 ^ 2 := by
  have h := ((hasDerivAt_fB_θ (M := M) hS v).add ((hasDerivAt_fW a (p 2) v).const_mul (2 * v 1))).add
    ((hasDerivAt_Sig_θ a (p 1) (p 2)).mul_const (v 2 ^ 2))
  rw [coordPartial_eq_deriv (differentiableAt_quad (regular_In hS hs) v), ← h.deriv]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_Sig_θ hS] with x hx
  rw [quad_In (by simpa using hx)]
  simp

/-! ## The momenta -/

theorem mom_BL {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (v : Coord 4) :
    kerrBL M a p *ᵥ v =
      ![-((Del M a (p 1) * fW a (p 2) v + a * sin (p 2) ^ 2 * fX a (p 1) v) / Sig a (p 1) (p 2)),
        Sig a (p 1) (p 2) / Del M a (p 1) * v 1, Sig a (p 1) (p 2) * v 2,
        sin (p 2) ^ 2 * (a * Del M a (p 1) * fW a (p 2) v + (p 1 ^ 2 + a ^ 2) * fX a (p 1) v) / Sig a (p 1) (p 2)] := by
  have e := Sig_sin a (p 1) (p 2)
  ext i
  fin_cases i <;> simp [kerrBL, mulVec, dotProduct, Fin.sum_univ_four]
  · unfold fW fX Del
    generalize Sig a (p 1) (p 2) = S at *
    field_simp; subst e; ring
  · unfold fW fX Del
    generalize Sig a (p 1) (p 2) = S at *
    field_simp; subst e; ring

end RH.GravityLaw.KerrGeodesic
