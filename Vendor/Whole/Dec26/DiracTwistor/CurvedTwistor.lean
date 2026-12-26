import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Carter
import Vendor.Whole.Dec24.GravityLaw.Identities.Riemann

/-!
# The two real halves of Kerr's curved twistor, and the partials of the metric

For `WalkerPenrose.lean`. `covDeriv_two_form`: the covariant derivative of a two-form from the partials of the metric and the form with one index raised, without the inverse metric.
`yano`, `yanoDual`: the imaginary and the real part of the twistor. `coordPartial_BL`: the partials of the tree's `kerrBL`, as a table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.GravityLaw.Identities

/-! ## The covariant derivative of a two-form, without the inverse metric -/

/-- The lowered connection, from the partials `d m i j = ∂_m g_{ij}` of the metric. -/
def low {n : ℕ} (d : Fin n → Matrix (Fin n) (Fin n) ℝ) (l i j : Fin n) : ℝ := (1 / 2 : ℝ) * (d i j l + d j i l - d l i j)

theorem covDeriv_two_form {n : ℕ} {g : MetricField n} {T : Coord n → Matrix (Fin n) (Fin n) ℝ} {p : Coord n} (hg : RegularAt g p)
    {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → Matrix (Fin n) (Fin n) ℝ} (hd : ∀ m i j, coordPartial m (fun q => g q i j) p = d m i j)
    (hU : g p * U = T p) (hT : (T p)ᵀ = -T p) (m k j : Fin n) :
    covDeriv g T m k j p = coordPartial m (fun q => T q k j) p - ∑ e, low d e m k * U e j + ∑ e, low d e m j * U e k := by
  have key : ∀ i j', ∑ s, christoffel g s m i p * T p s j' = ∑ e, low d e m i * U e j' := fun i j' => by
    have h1 : ∀ e, ∑ s, g p e s * christoffel g s m i p = low d e m i := fun e => by
      rw [lower_christoffel hg.det, hd, hd, hd, low]
    calc ∑ s, christoffel g s m i p * T p s j' = ∑ s, ∑ e, christoffel g s m i p * (g p s e * U e j') := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hU, mul_apply, Finset.mul_sum]
      _ = ∑ e, ∑ s, christoffel g s m i p * (g p s e * U e j') := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← h1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← (hg.symm p).apply s e]; ring
  have h2 : ∑ s, christoffel g s m j p * T p k s = -∑ e, low d e m j * U e k := by
    rw [← key, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := congrFun (congrFun hT s) k
    rw [transpose_apply, neg_apply] at this
    rw [this]; ring
  rw [covDeriv, key, h2]; ring

/-! ## The two real forms of the twistor -/

variable {M a : ℝ}

/-- The imaginary part of the twistor, `r B − a cos θ A`: Penrose and Floyd's form. -/
def yano (a : ℝ) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(a * Real.cos (p 2)), a * p 1 * Real.sin (p 2), 0;
     a * Real.cos (p 2), 0, 0, -(a ^ 2 * Real.cos (p 2) * Real.sin (p 2) ^ 2);
     -(a * p 1 * Real.sin (p 2)), 0, 0, p 1 * Real.sin (p 2) * (p 1 ^ 2 + a ^ 2);
     0, a ^ 2 * Real.cos (p 2) * Real.sin (p 2) ^ 2, -(p 1 * Real.sin (p 2) * (p 1 ^ 2 + a ^ 2)), 0]

/-- The real part, `r A + a cos θ B`. -/
def yanoDual (a : ℝ) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, p 1, a ^ 2 * Real.sin (p 2) * Real.cos (p 2), 0;
     -(p 1), 0, 0, a * p 1 * Real.sin (p 2) ^ 2;
     -(a ^ 2 * Real.sin (p 2) * Real.cos (p 2)), 0, 0, a * Real.cos (p 2) * Real.sin (p 2) * (p 1 ^ 2 + a ^ 2);
     0, -(a * p 1 * Real.sin (p 2) ^ 2), -(a * Real.cos (p 2) * Real.sin (p 2) * (p 1 ^ 2 + a ^ 2)), 0]

/-- The partials of the metric. -/
def dBL (M a r s c S D : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0,
    !![2 * M / S - 2 * M * r * (2 * r) / S ^ 2, 0, 0, -(2 * M * a * s ^ 2 / S - 2 * M * r * a * s ^ 2 * (2 * r) / S ^ 2);
       0, 2 * r / D - S * (2 * r - 2 * M) / D ^ 2, 0, 0;
       0, 0, 2 * r, 0;
       -(2 * M * a * s ^ 2 / S - 2 * M * r * a * s ^ 2 * (2 * r) / S ^ 2), 0, 0,
         s ^ 2 * (2 * r + (2 * M * a ^ 2 * s ^ 2 / S - 2 * M * r * a ^ 2 * s ^ 2 * (2 * r) / S ^ 2))],
    !![2 * M * r * (2 * a ^ 2 * c * s) / S ^ 2, 0, 0, -(2 * M * r * a * (2 * s * c) / S + 2 * M * r * a * s ^ 2 * (2 * a ^ 2 * c * s) / S ^ 2);
       0, -(2 * a ^ 2 * c * s) / D, 0, 0;
       0, 0, -(2 * a ^ 2 * c * s), 0;
       -(2 * M * r * a * (2 * s * c) / S + 2 * M * r * a * s ^ 2 * (2 * a ^ 2 * c * s) / S ^ 2), 0, 0,
         2 * s * c * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * s ^ 2 / S) +
           s ^ 2 * (2 * M * r * a ^ 2 * (2 * s * c) / S + 2 * M * r * a ^ 2 * s ^ 2 * (2 * a ^ 2 * c * s) / S ^ 2)],
    0]

/-- The metric as a function of `r` and `θ`. -/
def matBL (M a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(1 - 2 * M * r / Sig a r θ), 0, 0, -(2 * M * r * a * Real.sin θ ^ 2 / Sig a r θ);
     0, Sig a r θ / Del M a r, 0, 0;
     0, 0, Sig a r θ, 0;
     -(2 * M * r * a * Real.sin θ ^ 2 / Sig a r θ), 0, 0, Real.sin θ ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * Real.sin θ ^ 2 / Sig a r θ)]

theorem kerrBL_eq (M a : ℝ) (p : Coord 4) : kerrBL M a p = matBL M a (p 1) (p 2) := rfl

theorem hasDerivAt_matBL_r {r θ : ℝ} (hS : Sig a r θ ≠ 0) (hD : Del M a r ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun x => matBL M a x θ i j) (dBL M a r (Real.sin θ) (Real.cos θ) (Sig a r θ) (Del M a r) 1 i j) r := by
  have Sr := hasDerivAt_Sig_r a r θ
  have Dr := hasDerivAt_Del M a r
  have id := hasDerivAt_id' r
  have k0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r := hasDerivAt_const _ _
  have k00 : HasDerivAt (fun x => -(1 - 2 * M * x / Sig a x θ)) (2 * M / Sig a r θ - 2 * M * r * (2 * r) / Sig a r θ ^ 2) r := by
    refine (((id.const_mul (2 * M)).fun_div Sr hS).const_sub 1).fun_neg.congr_deriv ?_
    field_simp
  have k03 : HasDerivAt (fun x => -(2 * M * x * a * Real.sin θ ^ 2 / Sig a x θ))
      (-(2 * M * a * Real.sin θ ^ 2 / Sig a r θ - 2 * M * r * a * Real.sin θ ^ 2 * (2 * r) / Sig a r θ ^ 2)) r := by
    refine ((((id.const_mul (2 * M)).mul_const a).mul_const (Real.sin θ ^ 2)).fun_div Sr hS).fun_neg.congr_deriv ?_
    field_simp
  have k11 : HasDerivAt (fun x => Sig a x θ / Del M a x) (2 * r / Del M a r - Sig a r θ * (2 * r - 2 * M) / Del M a r ^ 2) r := by
    refine (Sr.fun_div Dr hD).congr_deriv ?_
    field_simp
  have k33 : HasDerivAt (fun x => Real.sin θ ^ 2 * (x ^ 2 + a ^ 2 + 2 * M * x * a ^ 2 * Real.sin θ ^ 2 / Sig a x θ))
      (Real.sin θ ^ 2 * (2 * r + (2 * M * a ^ 2 * Real.sin θ ^ 2 / Sig a r θ - 2 * M * r * a ^ 2 * Real.sin θ ^ 2 * (2 * r) / Sig a r θ ^ 2))) r := by
    refine (((id.fun_pow 2).add_const (a ^ 2)).fun_add ((((id.const_mul (2 * M)).mul_const (a ^ 2)).mul_const (Real.sin θ ^ 2)).fun_div Sr hS)).const_mul
      (Real.sin θ ^ 2) |>.congr_deriv ?_
    field_simp
    simp
    ring
  fin_cases i <;> fin_cases j <;> first | exact k0 | exact k00 | exact k03 | exact k11 | exact Sr | exact k33

theorem hasDerivAt_matBL_θ {r θ : ℝ} (hS : Sig a r θ ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun x => matBL M a r x i j) (dBL M a r (Real.sin θ) (Real.cos θ) (Sig a r θ) (Del M a r) 2 i j) θ := by
  have St := hasDerivAt_Sig_θ a r θ
  have ss := hasDerivAt_sin_sq θ
  have k0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 θ := hasDerivAt_const _ _
  have k00 : HasDerivAt (fun x => -(1 - 2 * M * r / Sig a r x)) (2 * M * r * (2 * a ^ 2 * Real.cos θ * Real.sin θ) / Sig a r θ ^ 2) θ := by
    refine (((hasDerivAt_const θ (2 * M * r)).fun_div St hS).const_sub 1).fun_neg.congr_deriv ?_
    field_simp
    ring
  have k03 : HasDerivAt (fun x => -(2 * M * r * a * Real.sin x ^ 2 / Sig a r x)) (-(2 * M * r * a * (2 * Real.sin θ * Real.cos θ) / Sig a r θ +
      2 * M * r * a * Real.sin θ ^ 2 * (2 * a ^ 2 * Real.cos θ * Real.sin θ) / Sig a r θ ^ 2)) θ := by
    refine ((ss.const_mul (2 * M * r * a)).fun_div St hS).fun_neg.congr_deriv ?_
    field_simp
    ring
  have k11 : HasDerivAt (fun x => Sig a r x / Del M a r) (-(2 * a ^ 2 * Real.cos θ * Real.sin θ) / Del M a r) θ := St.div_const _
  have k33 : HasDerivAt (fun x => Real.sin x ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * Real.sin x ^ 2 / Sig a r x))
      (2 * Real.sin θ * Real.cos θ * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * Real.sin θ ^ 2 / Sig a r θ) +
        Real.sin θ ^ 2 * (2 * M * r * a ^ 2 * (2 * Real.sin θ * Real.cos θ) / Sig a r θ +
          2 * M * r * a ^ 2 * Real.sin θ ^ 2 * (2 * a ^ 2 * Real.cos θ * Real.sin θ) / Sig a r θ ^ 2)) θ := by
    refine (ss.fun_mul (((ss.const_mul (2 * M * r * a ^ 2)).fun_div St hS).const_add (r ^ 2 + a ^ 2))).congr_deriv ?_
    field_simp
    ring
  fin_cases i <;> fin_cases j <;> first | exact k0 | exact k00 | exact k03 | exact k11 | exact St | exact k33

/-- The partial derivatives of a function of `r` and `θ` alone. -/
theorem coordPartial_rθ {F : ℝ → ℝ → ℝ} {p : Coord 4} (hF : DifferentiableAt ℝ (fun q : Coord 4 => F (q 1) (q 2)) p) {x y : ℝ}
    (h1 : HasDerivAt (fun r => F r (p 2)) x (p 1)) (h2 : HasDerivAt (fun θ => F (p 1) θ) y (p 2)) (m : Fin 4) :
    coordPartial m (fun q : Coord 4 => F (q 1) (q 2)) p = ![0, x, y, 0] m := by
  have h := Calculus.coordPartial_eq_deriv_update hF
  fin_cases m
  · refine (h 0).trans ?_
    simp
  · refine (h 1).trans ?_
    simpa using h1.deriv
  · refine (h 2).trans ?_
    simpa using h2.deriv
  · refine (h 3).trans ?_
    simp

theorem coordPartial_BL {p : Coord 4} (hp : p ∈ kerrDomain M a) (m i j : Fin 4) :
    coordPartial m (fun q => kerrBL M a q i j) p =
      dBL M a (p 1) (Real.sin (p 2)) (Real.cos (p 2)) (Sig a (p 1) (p 2)) (Del M a (p 1)) m i j := by
  have h := coordPartial_rθ (F := fun r θ => matBL M a r θ i j) ((regular_BL hp).diff i j) (hasDerivAt_matBL_r hp.1 hp.2.1 i j) (hasDerivAt_matBL_θ hp.1 i j) m
  refine h.trans ?_
  fin_cases m <;> simp [dBL]

/-! ## Raising an index -/

/-- `yano` with the first index raised. -/
def yanoU (a r s c S D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a * c * (r ^ 2 + a ^ 2) / D, -(a * r * s), 0;
     a * c * D / S, 0, 0, -(a ^ 2 * c * D * s ^ 2 / S);
     -(a * r * s / S), 0, 0, r * s * (r ^ 2 + a ^ 2) / S;
     0, a ^ 2 * c / D, -(r / s), 0]

/-- `yanoDual` with the first index raised. -/
def yanoDualU (a r s c S D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(r * (r ^ 2 + a ^ 2) / D), -(a ^ 2 * s * c), 0;
     -(r * D / S), 0, 0, a * r * D * s ^ 2 / S;
     -(a ^ 2 * s * c / S), 0, 0, a * c * s * (r ^ 2 + a ^ 2) / S;
     0, -(a * r / D), -(a * c / s), 0]

/-- The partials of `yano`. -/
def dY (a r s c : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, !![0, 0, a * s, 0; 0, 0, 0, 0; -(a * s), 0, 0, s * (3 * r ^ 2 + a ^ 2); 0, 0, -(s * (3 * r ^ 2 + a ^ 2)), 0],
    !![0, a * s, a * r * c, 0; -(a * s), 0, 0, -(a ^ 2 * (2 * s * c ^ 2 - s ^ 3)); -(a * r * c), 0, 0, r * c * (r ^ 2 + a ^ 2);
       0, a ^ 2 * (2 * s * c ^ 2 - s ^ 3), -(r * c * (r ^ 2 + a ^ 2)), 0], 0]

/-- The partials of `yanoDual`. -/
def dYD (a r s c : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, !![0, 1, 0, 0; -1, 0, 0, a * s ^ 2; 0, 0, 0, a * c * s * (2 * r); 0, -(a * s ^ 2), -(a * c * s * (2 * r)), 0],
    !![0, 0, a ^ 2 * (c ^ 2 - s ^ 2), 0; 0, 0, 0, a * r * (2 * s * c); -(a ^ 2 * (c ^ 2 - s ^ 2)), 0, 0, a * (c ^ 2 - s ^ 2) * (r ^ 2 + a ^ 2);
       0, -(a * r * (2 * s * c)), -(a * (c ^ 2 - s ^ 2) * (r ^ 2 + a ^ 2)), 0], 0]

end RH.DiracTwistor
