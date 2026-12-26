import Vendor.Whole.Dec26.DiracTwistor.CurvedAlgebra
import Vendor.Whole.Dec26.DiracTwistor.YanoConstant
import Vendor.Whole.Dec26.DiracTwistor.CarterTwistor

/-!
# Walker and Penrose's theorem: Carter's constant from the twistor, in the curved metric, with the mass on

Tom, 2026-12-26: "Prove Carter's constant from the twistor with mass on".

`CarterTwistor.lean` had Carter's constant as the size of Kerr's quadric at `M = 0`. Here the mass is on, in the tree's Kerr metric `kerrBL M a`.

**The twistor.** `twistor2 a`: `Z = (r − i a cos θ)(A + i B)`, `A = (dt − a sin²θ dφ) ∧ dr`, `B = sin θ dθ ∧ ((r² + a²) dφ − a dt)`. Its real and imaginary parts are `yanoDual` and `yano`.
**The mass is not in it.**

* **`twistor2_eq`**: `∇_m Z_{kj} + ∇_j Z_{km} = g_{mk} ξ_j + g_{jk} ξ_m − 2 g_{mj} ξ_k` with `ξ = ∂_t`, for every mass, every spin and every point of the coordinates: the twistor equation with two
  indices. `yano_eq`, `yanoDual_eq`: its two real halves.
* **`carter_eq_size`**: the tree's Carter constant (`RH.GravityLaw.KerrGeodesic.carter`) is the size of `yano a` on the velocity, for light and for every body with rest mass.
* **`carter_const_of_twistor`**: so it does not change along a geodesic, by the twistor equation alone (`size_const` in `YanoConstant.lean`, true in every metric and dimension).
* **`walker_penrose`**: for light, `Z(e, γ̇)` does not change, for every vector `e` across the ray that is carried along it: the turning of the polarisation.
* **`twistor2_flat`**, `quadric_place`: at any `a` the same `Z`, in Cartesian components, is made of `F = (x, y, z − i a)`, and these are the coefficients of Kerr's quadric.

**What it teaches.** The function `Φ` on the twistors of flat space knows the hole's hidden constant for every mass: switching the mass on changes the metric and the connection, and not `Z`. And the
right side of the equation is the symmetry of time: energy and Carter's constant come from one object.

**Triviality check.** `twistor2_eq` is 64 components of the connection of the actual metric, not put in. The tree had `hasDerivAt_carter` already, by differentiating the formula; the proof here does
not use it. The theorems are known (Walker and Penrose 1970; Penrose and Floyd 1973), new in the tree.

What is not here: that `Z` is the only solution; a twistor space for the curved metric, which has no single twistors, only this one with two indices; Dirac's equation, which is in `DiracSeparation.lean`; the rotation of the polarisation in numbers.
Self-dual holes are in `SelfDualKerr.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.GravityLaw.Identities

variable {M a : ℝ} {p : Coord 4} {γ : ℝ → Coord 4} {t : ℝ}

/-! ## The two real equations -/

def matY (a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(a * Real.cos θ), a * r * Real.sin θ, 0; a * Real.cos θ, 0, 0, -(a ^ 2 * Real.cos θ * Real.sin θ ^ 2);
     -(a * r * Real.sin θ), 0, 0, r * Real.sin θ * (r ^ 2 + a ^ 2); 0, a ^ 2 * Real.cos θ * Real.sin θ ^ 2, -(r * Real.sin θ * (r ^ 2 + a ^ 2)), 0]

def matYD (a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, r, a ^ 2 * Real.sin θ * Real.cos θ, 0; -r, 0, 0, a * r * Real.sin θ ^ 2;
     -(a ^ 2 * Real.sin θ * Real.cos θ), 0, 0, a * Real.cos θ * Real.sin θ * (r ^ 2 + a ^ 2);
     0, -(a * r * Real.sin θ ^ 2), -(a * Real.cos θ * Real.sin θ * (r ^ 2 + a ^ 2)), 0]

theorem diff_yano (a : ℝ) (p : Coord 4) (k j : Fin 4) : DifferentiableAt ℝ (fun q => yano a q k j) p := by
  revert k j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [yano, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val'] <;> fun_prop

theorem diff_yanoDual (a : ℝ) (p : Coord 4) (k j : Fin 4) : DifferentiableAt ℝ (fun q => yanoDual a q k j) p := by
  revert k j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [yanoDual, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val'] <;> fun_prop

theorem hasDerivAt_matY_r (a r θ : ℝ) : ∀ k j, HasDerivAt (fun x => matY a x θ k j) (dY a r (Real.sin θ) (Real.cos θ) 1 k j) r := by
  have id := hasDerivAt_id' r
  have k0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r := hasDerivAt_const _ _
  have k1 : HasDerivAt (fun _ : ℝ => -(a * Real.cos θ)) 0 r := hasDerivAt_const _ _
  have k1' : HasDerivAt (fun _ : ℝ => a * Real.cos θ) 0 r := hasDerivAt_const _ _
  have k2 : HasDerivAt (fun x => a * x * Real.sin θ) (a * Real.sin θ) r := ((id.const_mul a).mul_const _).congr_deriv (by ring)
  have k3 : HasDerivAt (fun _ : ℝ => a ^ 2 * Real.cos θ * Real.sin θ ^ 2) 0 r := hasDerivAt_const _ _
  have k3' : HasDerivAt (fun _ : ℝ => -(a ^ 2 * Real.cos θ * Real.sin θ ^ 2)) 0 r := hasDerivAt_const _ _
  have k4 : HasDerivAt (fun x => x * Real.sin θ * (x ^ 2 + a ^ 2)) (Real.sin θ * (3 * r ^ 2 + a ^ 2)) r :=
    ((id.mul_const _).fun_mul ((id.fun_pow 2).add_const (a ^ 2))).congr_deriv (by simp; ring)
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    first | exact k0 | exact k1 | exact k1' | exact k2 | exact k2.fun_neg | exact k3 | exact k3' | exact k4 | exact k4.fun_neg

theorem hasDerivAt_matY_θ (a r θ : ℝ) : ∀ k j, HasDerivAt (fun x => matY a r x k j) (dY a r (Real.sin θ) (Real.cos θ) 2 k j) θ := by
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have k0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 θ := hasDerivAt_const _ _
  have k1 : HasDerivAt (fun x => a * Real.cos x) (-(a * Real.sin θ)) θ := (hc.const_mul a).congr_deriv (by ring)
  have k1' : HasDerivAt (fun x => -(a * Real.cos x)) (a * Real.sin θ) θ := k1.fun_neg.congr_deriv (by ring)
  have k2 : HasDerivAt (fun x => a * r * Real.sin x) (a * r * Real.cos θ) θ := hs.const_mul _
  have k3 : HasDerivAt (fun x => a ^ 2 * Real.cos x * Real.sin x ^ 2) (a ^ 2 * (2 * Real.sin θ * Real.cos θ ^ 2 - Real.sin θ ^ 3)) θ :=
    ((hc.const_mul (a ^ 2)).fun_mul (hs.fun_pow 2)).congr_deriv (by simp; ring)
  have k4 : HasDerivAt (fun x => r * Real.sin x * (r ^ 2 + a ^ 2)) (r * Real.cos θ * (r ^ 2 + a ^ 2)) θ := (hs.const_mul r).mul_const _
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    first | exact k0 | exact k1 | exact k1' | exact k2 | exact k2.fun_neg | exact k3 | exact k3.fun_neg | exact k4 | exact k4.fun_neg

theorem hasDerivAt_matYD_r (a r θ : ℝ) : ∀ k j, HasDerivAt (fun x => matYD a x θ k j) (dYD a r (Real.sin θ) (Real.cos θ) 1 k j) r := by
  have id := hasDerivAt_id' r
  have k0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r := hasDerivAt_const _ _
  have k1 : HasDerivAt (fun _ : ℝ => a ^ 2 * Real.sin θ * Real.cos θ) 0 r := hasDerivAt_const _ _
  have k1' : HasDerivAt (fun _ : ℝ => -(a ^ 2 * Real.sin θ * Real.cos θ)) 0 r := hasDerivAt_const _ _
  have k2 : HasDerivAt (fun x => a * x * Real.sin θ ^ 2) (a * Real.sin θ ^ 2) r := ((id.const_mul a).mul_const _).congr_deriv (by ring)
  have k4 : HasDerivAt (fun x => a * Real.cos θ * Real.sin θ * (x ^ 2 + a ^ 2)) (a * Real.cos θ * Real.sin θ * (2 * r)) r :=
    (((id.fun_pow 2).add_const (a ^ 2)).const_mul _).congr_deriv (by simp)
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    first | exact k0 | exact id | exact id.fun_neg | exact k1 | exact k1' | exact k2 | exact k2.fun_neg | exact k4 | exact k4.fun_neg

theorem hasDerivAt_matYD_θ (a r θ : ℝ) : ∀ k j, HasDerivAt (fun x => matYD a r x k j) (dYD a r (Real.sin θ) (Real.cos θ) 2 k j) θ := by
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have k0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 θ := hasDerivAt_const _ _
  have kr : HasDerivAt (fun _ : ℝ => r) 0 θ := hasDerivAt_const _ _
  have kr' : HasDerivAt (fun _ : ℝ => -r) 0 θ := hasDerivAt_const _ _
  have k1 : HasDerivAt (fun x => a ^ 2 * Real.sin x * Real.cos x) (a ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ :=
    ((hs.const_mul (a ^ 2)).fun_mul hc).congr_deriv (by ring)
  have k2 : HasDerivAt (fun x => a * r * Real.sin x ^ 2) (a * r * (2 * Real.sin θ * Real.cos θ)) θ := (hasDerivAt_sin_sq θ).const_mul _
  have k4 : HasDerivAt (fun x => a * Real.cos x * Real.sin x * (r ^ 2 + a ^ 2)) (a * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (r ^ 2 + a ^ 2)) θ :=
    (((hc.const_mul a).fun_mul hs).mul_const _).congr_deriv (by ring)
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    first | exact k0 | exact kr | exact kr' | exact k1 | exact k1.fun_neg | exact k2 | exact k2.fun_neg | exact k4 | exact k4.fun_neg

theorem coordPartial_yano (a : ℝ) (p : Coord 4) (m k j : Fin 4) :
    coordPartial m (fun q => yano a q k j) p = dY a (p 1) (Real.sin (p 2)) (Real.cos (p 2)) m k j := by
  refine (coordPartial_rθ (F := fun r θ => matY a r θ k j) (diff_yano a p k j) (hasDerivAt_matY_r _ _ _ k j) (hasDerivAt_matY_θ _ _ _ k j) m).trans ?_
  revert m; refine all4 ?_ ?_ ?_ ?_ <;> rfl

theorem coordPartial_yanoDual (a : ℝ) (p : Coord 4) (m k j : Fin 4) :
    coordPartial m (fun q => yanoDual a q k j) p = dYD a (p 1) (Real.sin (p 2)) (Real.cos (p 2)) m k j := by
  refine (coordPartial_rθ (F := fun r θ => matYD a r θ k j) (diff_yanoDual a p k j) (hasDerivAt_matYD_r _ _ _ k j) (hasDerivAt_matYD_θ _ _ _ k j) m).trans ?_
  revert m; refine all4 ?_ ?_ ?_ ?_ <;> rfl

theorem yano_antisymm (a : ℝ) (p : Coord 4) : (yano a p)ᵀ = -yano a p := by
  ext i j; revert i j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp [yano]

theorem yanoDual_antisymm (a : ℝ) (p : Coord 4) : (yanoDual a p)ᵀ = -yanoDual a p := by
  ext i j; revert i j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp [yanoDual]

section Domain

variable (hp : p ∈ kerrDomain M a)
include hp

theorem raise_yano : kerrBL M a p * yanoU a (p 1) (Real.sin (p 2)) (Real.cos (p 2)) (Sig a (p 1) (p 2)) (Del M a (p 1)) = yano a p := by
  ext i j
  exact alg_raise (M := M) hp.1 hp.2.1 hp.2.2 (Sig_sin a _ _) rfl (Real.cos_sq' _) i j

theorem raise_yanoDual : kerrBL M a p * yanoDualU a (p 1) (Real.sin (p 2)) (Real.cos (p 2)) (Sig a (p 1) (p 2)) (Del M a (p 1)) = yanoDual a p := by
  ext i j
  exact alg_raiseDual (M := M) hp.1 hp.2.1 hp.2.2 (Sig_sin a _ _) rfl (Real.cos_sq' _) i j

/-- **The first half of the twistor equation, with the mass on**: `∇_m f_{kj} + ∇_j f_{km} = 0` in the tree's Kerr metric, for every mass and spin. -/
theorem yano_eq (m k j : Fin 4) : covDeriv (kerrBL M a) (yano a) m k j p + covDeriv (kerrBL M a) (yano a) j k m p = 0 := by
  rw [covDeriv_two_form (regular_BL hp) (coordPartial_BL hp) (raise_yano hp) (yano_antisymm a p),
    covDeriv_two_form (regular_BL hp) (coordPartial_BL hp) (raise_yano hp) (yano_antisymm a p), coordPartial_yano, coordPartial_yano]
  have hS := Sig_sin a (p 1) (p 2)
  have hc := Real.cos_sq' (p 2)
  revert m
  refine all4 ?_ ?_ ?_ ?_
  · exact alg_yano0 hp.1 hp.2.1 hp.2.2 hS rfl hc k j
  · exact alg_yano1 hp.1 hp.2.1 hp.2.2 hS rfl hc k j
  · exact alg_yano2 hp.1 hp.2.1 hp.2.2 hS rfl hc k j
  · exact alg_yano3 hp.1 hp.2.1 hp.2.2 hS rfl hc k j

/-- **The second half**: `∇_m h_{kj} = g_{mk} ξ_j − g_{mj} ξ_k`, with `ξ = ∂_t`, the symmetry of time. -/
theorem yanoDual_eq (m k j : Fin 4) : covDeriv (kerrBL M a) (yanoDual a) m k j p =
    kerrBL M a p m k * kerrBL M a p 0 j - kerrBL M a p m j * kerrBL M a p 0 k := by
  rw [covDeriv_two_form (regular_BL hp) (coordPartial_BL hp) (raise_yanoDual hp) (yanoDual_antisymm a p), coordPartial_yanoDual]
  have hS := Sig_sin a (p 1) (p 2)
  have hc := Real.cos_sq' (p 2)
  revert m
  refine all4 ?_ ?_ ?_ ?_
  · exact alg_dual0 hp.1 hp.2.1 hp.2.2 hS rfl hc k j
  · exact alg_dual1 hp.1 hp.2.1 hp.2.2 hS rfl hc k j
  · exact alg_dual2 hp.1 hp.2.1 hp.2.2 hS rfl hc k j
  · exact alg_dual3 hp.1 hp.2.1 hp.2.2 hS rfl hc k j

end Domain

/-! ## The two-index twistor -/

/-- **The two-index twistor of the hole**, `Z = (r − i a cos θ)(A + i B)`. The mass is not in it. -/
def twistor2 (a : ℝ) (p : Coord 4) (k j : Fin 4) : ℂ := yanoDual a p k j + Complex.I * yano a p k j

/-- Its covariant derivative in the metric of mass `M`. -/
def nabla2 (M a : ℝ) (m k j : Fin 4) (p : Coord 4) : ℂ :=
  covDeriv (kerrBL M a) (yanoDual a) m k j p + Complex.I * covDeriv (kerrBL M a) (yano a) m k j p

/-- **Walker and Penrose's twistor equation in Kerr's metric, for every mass**: `∇_m Z_{kj} + ∇_j Z_{km} = g_{mk} ξ_j + g_{jk} ξ_m − 2 g_{mj} ξ_k`, `ξ = ∂_t`. -/
theorem twistor2_eq (hp : p ∈ kerrDomain M a) (m k j : Fin 4) : nabla2 M a m k j p + nabla2 M a j k m p =
    ((kerrBL M a p m k * kerrBL M a p 0 j + kerrBL M a p j k * kerrBL M a p 0 m - 2 * kerrBL M a p m j * kerrBL M a p 0 k : ℝ) : ℂ) := by
  have h1 := yano_eq hp m k j
  have h2 := (kerrBL_isSymm M a p).apply m j
  rw [nabla2, nabla2, yanoDual_eq hp, yanoDual_eq hp, eq_neg_of_add_eq_zero_left h1, h2]
  push_cast
  ring

/-! ## Carter's constant -/

theorem covAlong_yano (hp : p ∈ kerrDomain M a) (v : Coord 4) : covAlong (kerrBL M a) (yano a) p v *ᵥ v = 0 := by
  ext k
  simp only [covAlong, mulVec, dotProduct, of_apply, Finset.sum_mul, Pi.zero_apply]
  have h : ∑ j, ∑ m, covDeriv (kerrBL M a) (yano a) m k j p * v m * v j = -∑ j, ∑ m, covDeriv (kerrBL M a) (yano a) m k j p * v m * v j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination v j * v m * yano_eq hp j k m
  linarith

/-- **Carter's constant is the size of the twistor on the velocity**, for light and for every body with rest mass, with the hole's mass on. -/
theorem carter_eq_size (hp : γ t ∈ kerrDomain M a) : carter M a γ t = size (kerrBL M a) (yano a) γ t := by
  have hu : IsUnit (kerrBL M a (γ t)).det := isUnit_iff_ne_zero.2 (regular_BL hp).det
  have e1 : (kerrBL M a (γ t))⁻¹ *ᵥ (yano a (γ t) *ᵥ vel γ t) =
      yanoU a (γ t 1) (Real.sin (γ t 2)) (Real.cos (γ t 2)) (Sig a (γ t 1) (γ t 2)) (Del M a (γ t 1)) *ᵥ vel γ t := by
    rw [← raise_yano hp, mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [size, e1, carter_eq_quadratic hp.1 hp.2.2, quad_BL hp.1]
  obtain ⟨hS, hD, hs⟩ := hp
  have h1 := Sig_sin a (γ t 1) (γ t 2)
  have h2 : Del M a (γ t 1) = γ t 1 ^ 2 - 2 * M * γ t 1 + a ^ 2 := rfl
  have h3 := Real.cos_sq' (γ t 2)
  simp only [yano, yanoU, fB, fW, fX, mulVec, dotProduct, Fin.sum_univ_four, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one,
    empty_val', zero_mul, add_zero, zero_add]
  generalize Sig a (γ t 1) (γ t 2) = S at *
  generalize Del M a (γ t 1) = D at *
  generalize Real.sin (γ t 2) = s at *
  generalize Real.cos (γ t 2) = c at *
  generalize vel γ t 0 = v0
  generalize vel γ t 1 = v1
  generalize vel γ t 2 = v2
  generalize vel γ t 3 = v3
  generalize γ t 1 = r at *
  clear hu e1
  field_simp
  grind

/-- **Carter's constant from the twistor, with the mass on.** That it does not change along any geodesic follows from the twistor equation alone: no separation of the equations of motion. -/
theorem carter_const_of_twistor (hp : γ t ∈ kerrDomain M a) (h : TwiceDiffAt γ t) (hγ : IsGeodesicAt (kerrBL M a) γ t) :
    HasDerivAt (carter M a γ) 0 t := by
  have hc : ContinuousAt γ t := continuousAt_pi.2 fun i => (h.1 i).continuousAt
  have hev : carter M a γ =ᶠ[𝓝 t] size (kerrBL M a) (yano a) γ :=
    (hc.eventually ((isOpen_domain M a).mem_nhds hp)).mono fun u hu => carter_eq_size hu
  exact (size_const (regular_BL hp) (diff_yano a _) h hγ (covAlong_yano hp _)).congr_of_eventuallyEq hev

/-! ## Light, with its polarisation -/

/-- `Z(e, v)`, for a vector `e` carried along the ray. -/
def wpConst (a : ℝ) (γ e : ℝ → Coord 4) (t : ℝ) : ℂ := ∑ k, ∑ j, twistor2 a (γ t) k j * e t k * vel γ t j

theorem wpConst_eq (a : ℝ) (γ e : ℝ → Coord 4) (t : ℝ) : wpConst a γ e t =
    ((e t ⬝ᵥ (yanoDual a (γ t) *ᵥ vel γ t) : ℝ) : ℂ) + Complex.I * ((e t ⬝ᵥ (yano a (γ t) *ᵥ vel γ t) : ℝ) : ℂ) := by
  simp only [wpConst, twistor2, mulVec, dotProduct, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Walker and Penrose's theorem.** Along a ray of light the complex number `Z(e, γ̇)` does not change, for every vector `e` across the ray that is carried along it: the direction
in which the light is polarised is fixed by the hole's twistor. -/
theorem walker_penrose {e : ℝ → Coord 4} (hp : γ t ∈ kerrDomain M a) (h : TwiceDiffAt γ t) (hγ : IsGeodesicAt (kerrBL M a) γ t)
    (he : ParallelAt (kerrBL M a) γ e t) (hl : vel γ t ⬝ᵥ (kerrBL M a (γ t) *ᵥ vel γ t) = 0) (hx : e t ⬝ᵥ (kerrBL M a (γ t) *ᵥ vel γ t) = 0) :
    HasDerivAt (wpConst a γ e) 0 t := by
  have h1 := hasDerivAt_form (diff_yano a (γ t)) h.1 he (parallel_vel h hγ)
  rw [covAlong_yano hp, dotProduct_zero] at h1
  have h2 := hasDerivAt_form (diff_yanoDual a (γ t)) h.1 he (parallel_vel h hγ)
  have e2 : e t ⬝ᵥ (covAlong (kerrBL M a) (yanoDual a) (γ t) (vel γ t) *ᵥ vel γ t) = 0 := by
    have k1 : ∀ k, (covAlong (kerrBL M a) (yanoDual a) (γ t) (vel γ t) *ᵥ vel γ t) k =
        (kerrBL M a (γ t) *ᵥ vel γ t) k * (kerrBL M a (γ t) *ᵥ vel γ t) 0 - (vel γ t ⬝ᵥ (kerrBL M a (γ t) *ᵥ vel γ t)) * kerrBL M a (γ t) 0 k := fun k => by
      have hs := fun m => (kerrBL_isSymm M a (γ t)).apply k m
      simp only [covAlong, mulVec, dotProduct, of_apply, yanoDual_eq hp, hs, Fin.sum_univ_four]
      ring
    rw [show covAlong (kerrBL M a) (yanoDual a) (γ t) (vel γ t) *ᵥ vel γ t = fun k => (kerrBL M a (γ t) *ᵥ vel γ t) k * (kerrBL M a (γ t) *ᵥ vel γ t) 0 -
      (vel γ t ⬝ᵥ (kerrBL M a (γ t) *ᵥ vel γ t)) * kerrBL M a (γ t) 0 k from funext k1, hl]
    simp only [zero_mul, sub_zero, dotProduct] at hx ⊢
    simp only [← mul_assoc, ← Finset.sum_mul, hx, zero_mul]
  rw [e2] at h2
  have h3 := h2.ofReal_comp.add (h1.ofReal_comp.const_mul Complex.I)
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at h3
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun u => wpConst_eq a γ e u)

/-! ## It is Kerr's twistor function -/

/-- A vector of the flat metric in Cartesian components. -/
def cartVec (a : ℝ) (p v : Coord 4) : Fin 3 → ℝ :=
  ![(p 1 / √(p 1 ^ 2 + a ^ 2) * v 1 * Real.sin (p 2) + √(p 1 ^ 2 + a ^ 2) * Real.cos (p 2) * v 2) * Real.cos (p 3) - √(p 1 ^ 2 + a ^ 2) * Real.sin (p 2) * Real.sin (p 3) * v 3,
    (p 1 / √(p 1 ^ 2 + a ^ 2) * v 1 * Real.sin (p 2) + √(p 1 ^ 2 + a ^ 2) * Real.cos (p 2) * v 2) * Real.sin (p 3) + √(p 1 ^ 2 + a ^ 2) * Real.sin (p 2) * Real.cos (p 3) * v 3,
    Real.cos (p 2) * v 1 - p 1 * Real.sin (p 2) * v 2]

/-- The place seen from the hole's complex centre: `(x, y, z − i a)`. -/
def place (a : ℝ) (p : Coord 4) : Fin 3 → ℂ := ![cart a p 0, cart a p 1, cart a p 2 - Complex.I * a]

/-- Its components are the coefficients of Kerr's quadric. -/
theorem quadric_place (a : ℝ) (p : Coord 4) (Y : ℂ) : RH.PenroseTwistor.quadric a (cart a p 0) (cart a p 1) (cart a p 2) Y =
    (place a p 0 - Complex.I * place a p 1) * Y ^ 2 + 2 * place a p 2 * Y - (place a p 0 + Complex.I * place a p 1) := rfl

/-- **In flat coordinates the two-index twistor is the one of Kerr's quadric**: `Z = F · (dt ∧ dx) + i F · (dx × dx)` with `F = (x, y, z − i a)`. -/
theorem twistor2_flat (hR : 0 < p 1 ^ 2 + a ^ 2) (v w : Coord 4) : ∑ k, ∑ j, twistor2 a p k j * v k * w j =
    ∑ i, place a p i * (v 0 * cartVec a p w i - w 0 * cartVec a p v i) +
      Complex.I * (place a p 0 * (cartVec a p v 1 * cartVec a p w 2 - cartVec a p v 2 * cartVec a p w 1) +
        place a p 1 * (cartVec a p v 2 * cartVec a p w 0 - cartVec a p v 0 * cartVec a p w 2) +
        place a p 2 * (cartVec a p v 0 * cartVec a p w 1 - cartVec a p v 1 * cartVec a p w 0)) := by
  have hq2 : √(p 1 ^ 2 + a ^ 2) ^ 2 = p 1 ^ 2 + a ^ 2 := Real.sq_sqrt hR.le
  have hq0 : √(p 1 ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have t1 := Real.sin_sq_add_cos_sq (p 2)
  have t2 := Real.sin_sq_add_cos_sq (p 3)
  have hre : ∑ k, ∑ j, yanoDual a p k j * v k * w j =
      cart a p 0 * (v 0 * cartVec a p w 0 - w 0 * cartVec a p v 0) + cart a p 1 * (v 0 * cartVec a p w 1 - w 0 * cartVec a p v 1) +
        cart a p 2 * (v 0 * cartVec a p w 2 - w 0 * cartVec a p v 2) + a * (cartVec a p v 0 * cartVec a p w 1 - cartVec a p v 1 * cartVec a p w 0) := by
    simp only [yanoDual, cart, cartVec, Fin.sum_univ_four, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val',
      zero_mul, add_zero, zero_add]
    generalize √(p 1 ^ 2 + a ^ 2) = q at *
    generalize Real.sin (p 2) = s at *
    generalize Real.cos (p 2) = c at *
    generalize Real.sin (p 3) = s' at *
    generalize Real.cos (p 3) = c' at *
    generalize p 1 = r at *
    generalize v 0 = v0; generalize v 1 = v1; generalize v 2 = v2; generalize v 3 = v3
    generalize w 0 = w0; generalize w 1 = w1; generalize w 2 = w2; generalize w 3 = w3
    field_simp
    grind
  have him : ∑ k, ∑ j, yano a p k j * v k * w j = -a * (v 0 * cartVec a p w 2 - w 0 * cartVec a p v 2) +
      cart a p 0 * (cartVec a p v 1 * cartVec a p w 2 - cartVec a p v 2 * cartVec a p w 1) +
      cart a p 1 * (cartVec a p v 2 * cartVec a p w 0 - cartVec a p v 0 * cartVec a p w 2) +
      cart a p 2 * (cartVec a p v 0 * cartVec a p w 1 - cartVec a p v 1 * cartVec a p w 0) := by
    simp only [yano, cart, cartVec, Fin.sum_univ_four, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val',
      zero_mul, add_zero, zero_add]
    generalize √(p 1 ^ 2 + a ^ 2) = q at *
    generalize Real.sin (p 2) = s at *
    generalize Real.cos (p 2) = c at *
    generalize Real.sin (p 3) = s' at *
    generalize Real.cos (p 3) = c' at *
    generalize p 1 = r at *
    generalize v 0 = v0; generalize v 1 = v1; generalize v 2 = v2; generalize v 3 = v3
    generalize w 0 = w0; generalize w 1 = w1; generalize w 2 = w2; generalize w 3 = w3
    field_simp
    grind
  have e : ∑ k, ∑ j, twistor2 a p k j * v k * w j = ((∑ k, ∑ j, yanoDual a p k j * v k * w j : ℝ) : ℂ) +
      Complex.I * ((∑ k, ∑ j, yano a p k j * v k * w j : ℝ) : ℂ) := by
    simp only [twistor2, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hre, him, Fin.sum_univ_three]
  simp only [place, cons_val]
  push_cast
  linear_combination ((a : ℂ) * (cartVec a p v 0 * cartVec a p w 1 - cartVec a p v 1 * cartVec a p w 0)) * Complex.I_sq

end RH.DiracTwistor
