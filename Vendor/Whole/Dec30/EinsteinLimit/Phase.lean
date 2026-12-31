import Vendor.Whole.Dec30.EinsteinLimit.Follow
import Vendor.Whole.Dec30.EinsteinLimit.Riccati

/-!
# Along every classical lattice wave map there is a packet

`IsLatticeWaveMap` (`RootIILimit/ConeClassic.lean`) is the classical lattice of the Gowdy wave map. Its momenta are `p = (velocity)/(2 c₀ y)` in the frame `y ∂_x`, `y ∂_y`, `c₀ = (n + 1)/2L`.

* `fderiv_cpl`: the derivative of the coupling through the gradients `gx`, `gy` of the bonds at the two neighbours.
* `exists_antideriv`: a continuous function on `[σ, τ]` has an antiderivative.
* **`exists_rayPath`**: a lattice wave map that stays in the open table carries a packet: its width solves the Riccati equation of `exists_riccati`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open RH.BilliardBound (tile)

open scoped Topology ContDiff

/-! ## 1. The gradient of the coupling -/

theorem fderiv_sqd_first (z w : ℍ) (v : ℂ) : fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (v, 0) = (gx z w * v.re + gy z w * v.im) / z.im := by
  have hz := z.im_pos
  have e : ((v, 0) : ℂ × ℂ) = v.re • ((1, 0) : ℂ × ℂ) + v.im • ((Complex.I, 0) : ℂ × ℂ) := by
    refine Prod.ext ?_ (by simp)
    simpa using (Complex.re_add_im v).symm
  rw [e, map_add, map_smul, map_smul, gx, gy, smul_eq_mul, smul_eq_mul]
  field_simp

theorem fderiv_cpl {N : ℕ} (z : Fin N → ℍ) (ξ : Fin N → ℂ) : fderiv ℝ cpl (cz z) ξ =
    ∑ i, ((gx (z i) (z (finRotate N i)) + gx (z i) (z ((finRotate N).symm i))) * (ξ i).re + (gy (z i) (z (finRotate N i)) + gy (z i) (z ((finRotate N).symm i))) * (ξ i).im) / (z i).im := by
  have h1 : ∀ i, HasFDerivAt (fun ζ : Fin N → ℂ => sqd (ζ i, ζ (finRotate N i)))
      ((fderiv ℝ sqd ((z i : ℂ), (z (finRotate N i) : ℂ))).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) (finRotate N i))))
      (cz z) := fun i => by
    have a := (hasFDerivAt_sqd (coe_mem_upp (z i) (z (finRotate N i)))).differentiableAt.hasFDerivAt
    exact HasFDerivAt.comp (g := sqd) (f := fun ζ : Fin N → ℂ => (ζ i, ζ (finRotate N i))) (cz z) a
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) (finRotate N i))).hasFDerivAt
  have h2 : HasFDerivAt (cpl (N := N)) _ (cz z) := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i
  rw [h2.fderiv, ContinuousLinearMap.sum_apply]
  have h3 : ∀ i, ((fderiv ℝ sqd ((z i : ℂ), (z (finRotate N i) : ℂ))).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) (finRotate N i)))) ξ =
      (gx (z i) (z (finRotate N i)) * (ξ i).re + gy (z i) (z (finRotate N i)) * (ξ i).im) / (z i).im +
        (gx (z (finRotate N i)) (z i) * (ξ (finRotate N i)).re + gy (z (finRotate N i)) (z i) * (ξ (finRotate N i)).im) / (z (finRotate N i)).im := fun i => by
    show fderiv ℝ sqd ((z i : ℂ), (z (finRotate N i) : ℂ)) (ξ i, ξ (finRotate N i)) = _
    have e : ((ξ i, ξ (finRotate N i)) : ℂ × ℂ) = (ξ i, 0) + (0, ξ (finRotate N i)) := by simp
    rw [e, map_add, fderiv_sqd_snd (coe_mem_upp _ _), Prod.swap_prod_mk, fderiv_sqd_first, fderiv_sqd_first]
  simp only [h3, Finset.sum_add_distrib]
  have h4 : ∑ i, (gx (z (finRotate N i)) (z i) * (ξ (finRotate N i)).re + gy (z (finRotate N i)) (z i) * (ξ (finRotate N i)).im) / (z (finRotate N i)).im =
      ∑ i, (gx (z i) (z ((finRotate N).symm i)) * (ξ i).re + gy (z i) (z ((finRotate N).symm i)) * (ξ i).im) / (z i).im := by
    rw [← Equiv.sum_comp (finRotate N) fun i => (gx (z i) (z ((finRotate N).symm i)) * (ξ i).re + gy (z i) (z ((finRotate N).symm i)) * (ξ i).im) / (z i).im]
    exact Finset.sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]
  rw [h4, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The second derivative of the coupling in the coordinates. -/
theorem second_cpl {N : ℕ} (q ξ : Fin N → ℂ) : fderiv ℝ (fderiv ℝ cpl) q ξ ξ = ∑ j, ∑ k, crd j ξ * fderiv ℝ (fderiv ℝ cpl) q (bv j) (bv k) * crd k ξ := by
  set H := fderiv ℝ (fderiv ℝ (cpl (N := N))) q with hH
  have a : ∀ η v : Fin N → ℂ, H η v = ∑ j, crd j η * H (bv j) v := fun η v => by
    conv_lhs => rw [← sum_crd_bv η]
    rw [map_sum, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have b : ∀ η v : Fin N → ℂ, H η v = ∑ k, H η (bv k) * crd k v := fun η v => by
    conv_lhs => rw [← sum_crd_bv v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b (bv j) ξ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## 2. Antiderivatives -/

theorem exists_antideriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {σ τ : ℝ} (h : σ ≤ τ) (hf : ContinuousOn f (Icc σ τ)) :
    ∃ F : ℝ → E, ∀ t ∈ Icc σ τ, HasDerivAt F (f t) t := by
  set g : ℝ → E := IccExtend h ((Icc σ τ).restrict f) with hg
  have hgc : Continuous g := (continuousOn_iff_continuous_restrict.1 hf).Icc_extend'
  refine ⟨fun t => ∫ s in σ..t, g s, fun t ht => ?_⟩
  have := hgc.integral_hasStrictDerivAt σ t
  have e : g t = f t := by rw [hg, IccExtend_of_mem h _ ht]; rfl
  rw [← e]
  exact this.hasDerivAt

/-! ## 3. The equations of the width -/

section width

variable {N : ℕ}

/-- The coefficients of the equation of the width: `D = 2c₀ y²`. -/
def cD (c₀ : ℝ) (q : Fin N → ℂ) : Matrix (Fin N × Bool) (Fin N × Bool) ℝ := Matrix.diagonal fun j => 2 * c₀ * (q j.1).im ^ 2

/-- The mixed coefficient. -/
def cK (c₀ : ℝ) (q : Fin N → ℂ) (p : Fin N × Bool → ℝ) : Matrix (Fin N × Bool) (Fin N × Bool) ℝ := Matrix.of fun j k => if k = (j.1, false) then 4 * c₀ * (q j.1).im * p j else 0

/-- The potential coefficient. -/
def cW (c₀ w : ℝ) (q : Fin N → ℂ) (p : Fin N × Bool → ℝ) : Matrix (Fin N × Bool) (Fin N × Bool) ℝ :=
  Matrix.diagonal (fun j => if j.2 then 0 else 2 * c₀ * (p (j.1, true) ^ 2 + p (j.1, false) ^ 2)) + Matrix.of fun j k => c₀ * w * fderiv ℝ (fderiv ℝ cpl) q (bv j) (bv k)

theorem width_form (c₀ w : ℝ) (q : Fin N → ℂ) (p : Fin N × Bool → ℝ) {M : Matrix (Fin N × Bool) (Fin N × Bool) ℂ} (hM : M.IsSymm) (ξ : Fin N → ℂ) :
    ∑ j, ∑ k, (crd j ξ : ℂ) * (-(((cW c₀ w q p).map (algebraMap ℝ ℂ) + ((cK c₀ q p).map (algebraMap ℝ ℂ)).transpose * M + M * (cK c₀ q p).map (algebraMap ℝ ℂ) +
      M * (cD c₀ q).map (algebraMap ℝ ℂ) * M) j k)) * (crd k ξ : ℂ) =
    -(2 * c₀ * ∑ j, (((q j.1).im : ℂ) ^ 2 * (∑ k, M j k * (crd k ξ : ℂ)) ^ 2 + 4 * (q j.1).im * (ξ j.1).im * p j * (∑ k, M j k * (crd k ξ : ℂ)) +
      ((ξ j.1).im : ℂ) ^ 2 * (p j : ℂ) ^ 2)) - c₀ * w * (fderiv ℝ (fderiv ℝ cpl) q ξ ξ : ℝ) := by
  have hs : ∀ j k, M j k = M k j := fun j k => hM.apply k j
  set X : Fin N × Bool → ℂ := fun j => (crd j ξ : ℂ) with hX
  set U : Fin N × Bool → ℂ := fun j => ∑ k, M j k * X k with hU
  -- the potential part
  have e1 : ∑ j, ∑ k, X j * ((cW c₀ w q p).map (algebraMap ℝ ℂ)) j k * X k = 2 * c₀ * ∑ j, ((ξ j.1).im : ℂ) ^ 2 * (p j : ℂ) ^ 2 + c₀ * w * (fderiv ℝ (fderiv ℝ cpl) q ξ ξ : ℝ) := by
    have a1 : ∀ j k, X j * ((cW c₀ w q p).map (algebraMap ℝ ℂ)) j k * X k =
        (if j = k then X j * (if j.2 then 0 else 2 * c₀ * ((p (j.1, true) : ℂ) ^ 2 + (p (j.1, false) : ℂ) ^ 2)) * X k else 0) +
          c₀ * w * ((crd j ξ * fderiv ℝ (fderiv ℝ cpl) q (bv j) (bv k) * crd k ξ : ℝ) : ℂ) := fun j k => by
      rw [Matrix.map_apply, cW, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
      simp only [hX, Complex.coe_algebraMap]
      split_ifs <;> push_cast <;> ring
    simp only [a1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    · rw [sum_bool, sum_bool, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hX, crd_false, if_true, Bool.false_eq_true, if_false]
      ring
    · rw [second_cpl]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  have hUs : ∀ k, ∑ j, X j * M j k = U k := fun k => Finset.sum_congr rfl fun j _ => by rw [hs j k]; ring
  -- the mixed parts
  have e2 : ∑ j, ∑ k, X j * (M * (cK c₀ q p).map (algebraMap ℝ ℂ)) j k * X k = 4 * c₀ * ∑ l, ((q l.1).im : ℂ) * (ξ l.1).im * p l * U l := by
    have a1 : ∀ l, ∑ k, ((cK c₀ q p).map (algebraMap ℝ ℂ)) l k * X k = 4 * c₀ * ((q l.1).im : ℂ) * p l * (ξ l.1).im := fun l => by
      rw [Finset.sum_eq_single (l.1, false)]
      · rw [Matrix.map_apply, cK, Matrix.of_apply, if_pos rfl]
        simp only [hX, crd_false, Complex.coe_algebraMap]
        push_cast; ring
      · intro k _ hk
        rw [Matrix.map_apply, cK, Matrix.of_apply, if_neg hk]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    calc _ = ∑ j, ∑ k, ∑ l, X j * M j l * (((cK c₀ q p).map (algebraMap ℝ ℂ)) l k * X k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ j, ∑ l, X j * M j l * ∑ k, ((cK c₀ q p).map (algebraMap ℝ ℂ)) l k * X k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
      _ = ∑ l, (∑ j, X j * M j l) * (4 * c₀ * ((q l.1).im : ℂ) * p l * (ξ l.1).im) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => by rw [a1, Finset.sum_mul]
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [hUs]; ring
  have e3 : ∑ j, ∑ k, X j * (((cK c₀ q p).map (algebraMap ℝ ℂ)).transpose * M) j k * X k = ∑ j, ∑ k, X j * (M * (cK c₀ q p).map (algebraMap ℝ ℂ)) j k * X k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have : (((cK c₀ q p).map (algebraMap ℝ ℂ)).transpose * M) j k = (M * (cK c₀ q p).map (algebraMap ℝ ℂ)) k j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [Matrix.transpose_apply, hs l k]; ring
    rw [this]; ring
  -- the quadratic part
  have e4 : ∑ j, ∑ k, X j * (M * (cD c₀ q).map (algebraMap ℝ ℂ) * M) j k * X k = 2 * c₀ * ∑ l, ((q l.1).im : ℂ) ^ 2 * U l ^ 2 := by
    have a1 : ∀ j k, (M * (cD c₀ q).map (algebraMap ℝ ℂ) * M) j k = ∑ l, M j l * (2 * c₀ * ((q l.1).im : ℂ) ^ 2) * M l k := fun j k => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      have : (cD c₀ q).map (algebraMap ℝ ℂ) = Matrix.diagonal fun j => (2 * c₀ * ((q j.1).im : ℂ) ^ 2) := by
        rw [cD, Matrix.diagonal_map (by simp)]
        congr 1; funext j; simp
      rw [this, Matrix.mul_diagonal]
    calc _ = ∑ j, ∑ k, ∑ l, X j * M j l * (2 * c₀ * ((q l.1).im : ℂ) ^ 2) * (M l k * X k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [a1, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ j, ∑ l, X j * M j l * (2 * c₀ * ((q l.1).im : ℂ) ^ 2) * U l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => by rw [hU, Finset.mul_sum]
      _ = ∑ l, (∑ j, X j * M j l) * (2 * c₀ * ((q l.1).im : ℂ) ^ 2 * U l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [hUs]; ring
  have e5 : ∑ j, ∑ k, X j * (-(((cW c₀ w q p).map (algebraMap ℝ ℂ) + ((cK c₀ q p).map (algebraMap ℝ ℂ)).transpose * M + M * (cK c₀ q p).map (algebraMap ℝ ℂ) +
      M * (cD c₀ q).map (algebraMap ℝ ℂ) * M) j k)) * X k =
      -(∑ j, ∑ k, X j * ((cW c₀ w q p).map (algebraMap ℝ ℂ)) j k * X k + ∑ j, ∑ k, X j * (((cK c₀ q p).map (algebraMap ℝ ℂ)).transpose * M) j k * X k +
        ∑ j, ∑ k, X j * (M * (cK c₀ q p).map (algebraMap ℝ ℂ)) j k * X k + ∑ j, ∑ k, X j * (M * (cD c₀ q).map (algebraMap ℝ ℂ) * M) j k * X k) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]; ring
  rw [e5, e1, e3, e2, e4]
  have e6 : ∑ j, (((q j.1).im : ℂ) ^ 2 * U j ^ 2 + 4 * (q j.1).im * (ξ j.1).im * p j * U j + ((ξ j.1).im : ℂ) ^ 2 * (p j : ℂ) ^ 2) =
      ∑ j, ((q j.1).im : ℂ) ^ 2 * U j ^ 2 + 4 * ∑ j, ((q j.1).im : ℂ) * (ξ j.1).im * p j * U j + ∑ j, ((ξ j.1).im : ℂ) ^ 2 * (p j : ℂ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine Eq.trans ?_ (congrArg (fun s : ℂ => -(2 * (c₀ : ℂ) * s) - (c₀ : ℂ) * w * (fderiv ℝ (fderiv ℝ cpl) q ξ ξ : ℝ)) e6.symm)
  ring

end width

/-! ## 4. The packet along a lattice wave map -/

/-- The momenta of a lattice wave map, from its velocity `(a, b)` in the frame `y ∂_x`, `y ∂_y`. -/
def momW {N : ℕ} (c₀ : ℝ) (z : Fin N → ℍ) (a b : Fin N → ℝ) (j : Fin N × Bool) : ℝ := (if j.2 then a j.1 else b j.1) / (2 * c₀ * (z j.1).im)

set_option maxHeartbeats 1000000 in
/-- The coefficients of the width along a lattice wave map are continuous, and `cD`, `cW` are symmetric. -/
theorem width_coeffs {n : ℕ} {L σ τ : ℝ} (hL : 0 < L) {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ} (hw : IsLatticeWaveMap L n σ τ z a b) :
    ContinuousOn (fun t => cD (((n : ℝ) + 1) / (2 * L)) (cz (z t))) (Icc σ τ) ∧
    ContinuousOn (fun t => cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))) (Icc σ τ) ∧
    ContinuousOn (fun t => cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))) (Icc σ τ) ∧
    (∀ t ∈ Icc σ τ, (cD (((n : ℝ) + 1) / (2 * L)) (cz (z t))).IsSymm) ∧
    (∀ t ∈ Icc σ τ, (cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))).IsSymm) := by
  set c₀ : ℝ := ((n : ℝ) + 1) / (2 * L) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hN : ((n : ℝ) + 1) / L = 2 * c₀ := by rw [hc₀]; field_simp
  set q : ℝ → Fin (n + 1) → ℂ := fun t => cz (z t) with hq
  set p : ℝ → Fin (n + 1) × Bool → ℝ := fun t => momW c₀ (z t) (a t) (b t) with hp
  have hy : ∀ t i, 0 < (z t i).im := fun t i => (z t i).im_pos
  -- the centre
  have dq : ∀ t ∈ Icc σ τ, HasDerivWithinAt q (fun i => (((z t i).im * a t i : ℝ) : ℂ) + (((z t i).im * b t i : ℝ) : ℂ) * Complex.I) (Icc σ τ) t := fun t ht =>
    hasDerivWithinAt_pi.2 fun i => by
      have e : (fun t => q t i) = fun t => (((z t i).re : ℝ) : ℂ) + (((z t i).im : ℝ) : ℂ) * Complex.I := funext fun t => (Complex.re_add_im (z t i : ℂ)).symm
      rw [e]
      exact ((hw.dx t ht i).ofReal_comp).add (((hw.dy t ht i).ofReal_comp).mul_const Complex.I)
  have cq : ContinuousOn q (Icc σ τ) := fun t ht => (dq t ht).continuousWithinAt
  -- the momentum
  set p' : ℝ → Fin (n + 1) × Bool → ℝ := fun t j =>
    -(if j.2 then 0 else (a t j.1 ^ 2 + b t j.1 ^ 2) / (2 * c₀ * (z t j.1).im)) -
      c₀ * Real.exp (-2 * t) * ((if j.2 then gx (z t j.1) (z t (finRotate (n + 1) j.1)) + gx (z t j.1) (z t ((finRotate (n + 1)).symm j.1)) else
        gy (z t j.1) (z t (finRotate (n + 1) j.1)) + gy (z t j.1) (z t ((finRotate (n + 1)).symm j.1))) / (z t j.1).im) with hp'
  have he : ∀ t : ℝ, Real.exp (-t) ^ 2 = Real.exp (-2 * t) := fun t => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have dp : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => p t j) (p' t j) (Icc σ τ) t := fun t ht j => by
    obtain ⟨i, s⟩ := j
    have hyi := hy t i
    have hd : (2 * c₀ * (z t i).im) ≠ 0 := by positivity
    cases s
    · refine ((hw.db t ht i).div ((hw.dy t ht i).const_mul (2 * c₀)) hd).congr_deriv ?_
      simp only [hp', hN, he, Bool.false_eq_true, if_false]
      field_simp; ring
    · refine ((hw.da t ht i).div ((hw.dy t ht i).const_mul (2 * c₀)) hd).congr_deriv ?_
      simp only [hp', hN, he, if_true]
      field_simp; ring
  have cp : ContinuousOn p (Icc σ τ) := continuousOn_pi.2 fun j t ht => (dp t ht j).continuousWithinAt
  -- the width
  have hup : ∀ t, q t ∈ upN (n + 1) := fun t => cz_mem _
  have cim : ∀ i, ContinuousOn (fun t => (q t i).im) (Icc σ τ) := fun i => Complex.continuous_im.comp_continuousOn ((continuous_apply i).comp_continuousOn cq)
  have cpj : ∀ j, ContinuousOn (fun t => p t j) (Icc σ τ) := fun j => (continuous_apply j).comp_continuousOn cp
  have hC3 : ContDiffOn ℝ 3 (cpl (N := n + 1)) (upN (n + 1)) := contDiffOn_cpl (by norm_num)
  have cH : ContinuousOn (fun ζ => fderiv ℝ (fderiv ℝ (cpl (N := n + 1))) ζ) (upN (n + 1)) :=
    ((hC3.fderiv_of_isOpen isOpen_upN (m := 2) (by norm_num)).fderiv_of_isOpen isOpen_upN (m := 1) (by norm_num)).continuousOn
  have cHq : ∀ j k, ContinuousOn (fun t => fderiv ℝ (fderiv ℝ (cpl (N := n + 1))) (q t) (bv j) (bv k)) (Icc σ τ) := fun j k =>
    ((cH.comp cq fun t _ => hup t).clm_apply continuousOn_const).clm_apply continuousOn_const
  have cexp : Continuous fun t : ℝ => Real.exp (-2 * t) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => by
        simp only [cD, Matrix.diagonal_apply]
        split_ifs
        · exact continuousOn_const.mul ((cim j.1).pow 2)
        · exact continuousOn_const
  · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => by
        simp only [cK, Matrix.of_apply]
        split_ifs
        · exact (continuousOn_const.mul (cim j.1)).mul (cpj j)
        · exact continuousOn_const
  · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => by
        simp only [cW, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
        refine ContinuousOn.add ?_ ((continuousOn_const.mul cexp.continuousOn).mul (cHq j k))
        split_ifs
        · exact continuousOn_const
        · exact continuousOn_const.mul (((cpj _).pow 2).add ((cpj _).pow 2))
        · exact continuousOn_const
  · exact fun t _ => Matrix.diagonal_transpose _
  · exact fun t _ => by
        refine Matrix.IsSymm.add (Matrix.diagonal_transpose _) (Matrix.IsSymm.ext fun j k => ?_)
        have hsym : IsSymmSndFDerivAt ℝ (cpl (N := n + 1)) (q t) := (hC3.contDiffAt (isOpen_upN.mem_nhds (hup t))).isSymmSndFDerivAt (by simp; norm_num)
        rw [Matrix.of_apply, Matrix.of_apply, hsym (bv j) (bv k)]

set_option maxHeartbeats 1000000 in
/-- **A classical lattice wave map with a solution of the equation of the width carries a packet**: the data, their derivatives and the equations `Ray`. -/
theorem exists_rayPath_of_width {n : ℕ} {L σ τ t₀ t₁ : ℝ} (hL : 0 < L) {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ} (hw : IsLatticeWaveMap L n σ τ z a b)
    (h0 : σ < t₀) (h01 : t₀ ≤ t₁) (h1 : t₁ < τ) {M : ℝ → Matrix (Fin (n + 1) × Bool) (Fin (n + 1) × Bool) ℂ}
    (dM : ∀ t ∈ Icc σ τ, ∀ i j, HasDerivWithinAt (fun s => M s i j)
      (-(((cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))).map (algebraMap ℝ ℂ) +
        ((cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))).map (algebraMap ℝ ℂ)).transpose * M t +
        M t * (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))).map (algebraMap ℝ ℂ) +
        M t * (cD (((n : ℝ) + 1) / (2 * L)) (cz (z t))).map (algebraMap ℝ ℂ) * M t) i j)) (Icc σ τ) t)
    (sM : ∀ t ∈ Icc σ τ, (M t).IsSymm) :
    ∃ u : ℝ → Data (n + 1), (∀ t ∈ Icc t₀ t₁, ∃ u' : Data (n + 1), HasDerivAt u u' t ∧
        Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1) ∧
      ∀ t, (u t).1.im = 0 ∧ (u t).2.2.1 = momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t) ∧ (u t).2.2.2.1 = M t ∧ (u t).2.2.2.2 = cz (z t) := by
  have hστ : σ ≤ τ := by linarith
  set c₀ : ℝ := ((n : ℝ) + 1) / (2 * L) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hN : ((n : ℝ) + 1) / L = 2 * c₀ := by rw [hc₀]; field_simp
  set q : ℝ → Fin (n + 1) → ℂ := fun t => cz (z t) with hq
  set p : ℝ → Fin (n + 1) × Bool → ℝ := fun t => momW c₀ (z t) (a t) (b t) with hp
  have hy : ∀ t i, 0 < (z t i).im := fun t i => (z t i).im_pos
  -- the centre
  have dq : ∀ t ∈ Icc σ τ, HasDerivWithinAt q (fun i => (((z t i).im * a t i : ℝ) : ℂ) + (((z t i).im * b t i : ℝ) : ℂ) * Complex.I) (Icc σ τ) t := fun t ht =>
    hasDerivWithinAt_pi.2 fun i => by
      have e : (fun t => q t i) = fun t => (((z t i).re : ℝ) : ℂ) + (((z t i).im : ℝ) : ℂ) * Complex.I := funext fun t => (Complex.re_add_im (z t i : ℂ)).symm
      rw [e]
      exact ((hw.dx t ht i).ofReal_comp).add (((hw.dy t ht i).ofReal_comp).mul_const Complex.I)
  have cq : ContinuousOn q (Icc σ τ) := fun t ht => (dq t ht).continuousWithinAt
  -- the momentum
  set p' : ℝ → Fin (n + 1) × Bool → ℝ := fun t j =>
    -(if j.2 then 0 else (a t j.1 ^ 2 + b t j.1 ^ 2) / (2 * c₀ * (z t j.1).im)) -
      c₀ * Real.exp (-2 * t) * ((if j.2 then gx (z t j.1) (z t (finRotate (n + 1) j.1)) + gx (z t j.1) (z t ((finRotate (n + 1)).symm j.1)) else
        gy (z t j.1) (z t (finRotate (n + 1) j.1)) + gy (z t j.1) (z t ((finRotate (n + 1)).symm j.1))) / (z t j.1).im) with hp'
  have he : ∀ t : ℝ, Real.exp (-t) ^ 2 = Real.exp (-2 * t) := fun t => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have dp : ∀ t ∈ Icc σ τ, ∀ j, HasDerivWithinAt (fun t => p t j) (p' t j) (Icc σ τ) t := fun t ht j => by
    obtain ⟨i, s⟩ := j
    have hyi := hy t i
    have hd : (2 * c₀ * (z t i).im) ≠ 0 := by positivity
    cases s
    · refine ((hw.db t ht i).div ((hw.dy t ht i).const_mul (2 * c₀)) hd).congr_deriv ?_
      simp only [hp', hN, he, Bool.false_eq_true, if_false]
      field_simp; ring
    · refine ((hw.da t ht i).div ((hw.dy t ht i).const_mul (2 * c₀)) hd).congr_deriv ?_
      simp only [hp', hN, he, if_true]
      field_simp; ring
  have cp : ContinuousOn p (Icc σ τ) := continuousOn_pi.2 fun j t ht => (dp t ht j).continuousWithinAt
  -- the width
  have hup : ∀ t, q t ∈ upN (n + 1) := fun t => cz_mem _
  have cim : ∀ i, ContinuousOn (fun t => (q t i).im) (Icc σ τ) := fun i => Complex.continuous_im.comp_continuousOn ((continuous_apply i).comp_continuousOn cq)
  have cpj : ∀ j, ContinuousOn (fun t => p t j) (Icc σ τ) := fun j => (continuous_apply j).comp_continuousOn cp
  have hC3 : ContDiffOn ℝ 3 (cpl (N := n + 1)) (upN (n + 1)) := contDiffOn_cpl (by norm_num)
  have cH : ContinuousOn (fun ζ => fderiv ℝ (fderiv ℝ (cpl (N := n + 1))) ζ) (upN (n + 1)) :=
    ((hC3.fderiv_of_isOpen isOpen_upN (m := 2) (by norm_num)).fderiv_of_isOpen isOpen_upN (m := 1) (by norm_num)).continuousOn
  have cHq : ∀ j k, ContinuousOn (fun t => fderiv ℝ (fderiv ℝ (cpl (N := n + 1))) (q t) (bv j) (bv k)) (Icc σ τ) := fun j k =>
    ((cH.comp cq fun t _ => hup t).clm_apply continuousOn_const).clm_apply continuousOn_const
  have cexp : Continuous fun t : ℝ => Real.exp (-2 * t) := by fun_prop
  have cM : ∀ j k, ContinuousOn (fun t => M t j k) (Icc σ τ) := fun j k t ht => (dM t ht j k).continuousWithinAt
  -- the two phases
  obtain ⟨S, hS⟩ := exists_antideriv hστ (f := fun t => ∑ j, crd j (fun i => (((z t i).im * a t i : ℝ) : ℂ) + (((z t i).im * b t i : ℝ) : ℂ) * Complex.I) * p t j -
      c₀ * ∑ j, (q t j.1).im ^ 2 * p t j ^ 2 - c₀ * Real.exp (-2 * t) * cpl (q t)) (by
    have ca : ∀ i, ContinuousOn (fun t => a t i) (Icc σ τ) := fun i t ht => (hw.da t ht i).continuousWithinAt
    have cb : ∀ i, ContinuousOn (fun t => b t i) (Icc σ τ) := fun i t ht => (hw.db t ht i).continuousWithinAt
    refine ContinuousOn.sub (ContinuousOn.sub (continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ (cpj j)) (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ((cim j.1).pow 2).mul ((cpj j).pow 2))))
      ((continuousOn_const.mul cexp.continuousOn).mul (hC3.continuousOn.comp cq fun t _ => hup t))
    refine (crdL j).continuous.comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn ((cim i).mul (ca i))).add ((Complex.continuous_ofReal.comp_continuousOn ((cim i).mul (cb i))).mul continuousOn_const))
  obtain ⟨β, hβ⟩ := exists_antideriv hστ (f := fun t => Complex.I * c₀ * ∑ j, ((q t j.1).im : ℂ) ^ 2 * M t j j)
    (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ((Complex.continuous_ofReal.comp_continuousOn (cim j.1)).pow 2).mul (cM j j)))
  refine ⟨fun t => ((S t : ℂ), β t, p t, M t, q t), fun t ht => ?_, fun t => ⟨Complex.ofReal_im _, rfl, rfl, rfl⟩⟩
  · have htI : t ∈ Icc σ τ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnb : Icc σ τ ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    refine ⟨((_ : ℝ), _, p' t, fun j k => _, _), ((hS t htI).ofReal_comp).prodMk ((hβ t htI).prodMk ((hasDerivAt_pi.2 fun j => (dp t htI j).hasDerivAt hnb).prodMk
      ((hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun k => (dM t htI j k).hasDerivAt hnb).prodMk ((dq t htI).hasDerivAt hnb)))), ?_, ?_, ?_, ?_, rfl, rfl⟩
    · exact fun j k => (sM t htI).apply k j
    · rintro ⟨i, s⟩
      have hyi := hy t i
      have e : (q t i).im = (z t i).im := rfl
      cases s
      · simp only [crd_false, e, hp, momW, Bool.false_eq_true, if_false]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        field_simp
      · simp only [crd_true, e, hp, momW, if_true]
        simp only [Complex.add_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, sub_self, add_zero]
        field_simp
    · intro ξ
      show ∑ j, p' t j * crd j ξ = -(2 * c₀ * ∑ j, (q t j.1).im * (ξ j.1).im * p t j ^ 2) - c₀ * Real.exp (-2 * t) * fderiv ℝ cpl (q t) ξ
      rw [show fderiv ℝ cpl (q t) ξ = _ from fderiv_cpl (z t) ξ, sum_bool, sum_bool, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hyi := hy t i
      have e : (q t i).im = (z t i).im := rfl
      simp only [hp', hp, momW, crd_true, crd_false, e, if_true, Bool.false_eq_true, if_false]
      field_simp; ring
    · intro ξ
      exact width_form c₀ (Real.exp (-2 * t)) (q t) (p t) (sM t htI) ξ

/-- **A classical lattice wave map that stays in the open table carries a packet.** -/
theorem exists_rayPath {n : ℕ} {L σ τ t₀ t₁ : ℝ} (hL : 0 < L) {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ} (hw : IsLatticeWaveMap L n σ τ z a b)
    (hz : ∀ t ∈ Icc σ τ, ∀ j, z t j ∈ tile) (h0 : σ < t₀) (h01 : t₀ ≤ t₁) (h1 : t₁ < τ) :
    ∃ u : ℝ → Data (n + 1), RayPath (((n : ℝ) + 1) / (2 * L)) t₀ t₁ u ∧ ∀ t ∈ Icc t₀ t₁, (u t).2.2.2.2 = cz (z t) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := width_coeffs hL hw
  obtain ⟨M, dM, sM, c, hc, posM⟩ := exists_riccati (show σ ≤ τ by linarith) c1 c2 c3 c4 c5
  obtain ⟨u, h2, h3⟩ := exists_rayPath_of_width hL hw h0 h01 h1 dM sM
  have hI : ∀ t ∈ Icc t₀ t₁, t ∈ Icc σ τ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨u, ⟨h01, h2, fun t _ => (h3 t).1, fun t ht => ?_, c, hc, fun t ht => ?_⟩, fun t _ => (h3 t).2.2.2⟩
  · rw [(h3 t).2.2.2]; exact cz_mem_tc.2 (hz t (hI t ht))
  · rw [(h3 t).2.2.1]; exact posM t (hI t ht)

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.width_form
#print axioms RH.GravityLaw.EinsteinLimit.exists_rayPath
