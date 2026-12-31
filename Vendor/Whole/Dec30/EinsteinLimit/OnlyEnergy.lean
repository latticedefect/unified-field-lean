import Vendor.Whole.Dec30.EinsteinLimit.OnlyEnergyFac

/-!
# The velocity of a function of the positions, and the energy far from a path

Section 4 of `ONLY.md`, and the velocity of a function used in section 6. All three rest on `Fac.ham` (`OnlyEnergyFac.lean`).

* **`hamF_fun`**: for `G = ∑_j g_j(z_j)` the imaginary part of `⟪H F, G F⟫` is minus that of `∫ F̄ DF[y_j² ∇g_j]`: the bonds and `G |∇F|²` are real.
* **`field_small`**: the derivative along a field of length at most `δ` in the metric of the half plane is at most `√(2N) ‖δ F‖ ‖∇F‖`.
* **`energy_far`**: with a smooth cut-off `ϑ = 1 − ∏_j b((z_j − q_j)/ρ)`, `b` a bump, and `G = ϑ²`. The gradient of `ϑ` at a point `j` is `0` unless `|z_j − q_j| ≤ ρ`, and there `y_j ≤ A + 1`.

Used by name: `Fac.ham`, `Fac.isForm`, `Fac.point_le` (`OnlyEnergyFac.lean`), `indV_ae` (`ManyPoints/GroundState.lean`), `norm_sq_int`, `le_two_mul_of_forall` (`RootIILimit/ConeBond.lean`), Mathlib's `ContDiffBump`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate

variable {N : ℕ}

/-! ## 2. The velocity of a function of the positions -/

/-- The gradient of a real function of a complex variable. -/
def gradC₁ (g : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ g z 1 : ℝ) + (fderiv ℝ g z Complex.I : ℝ) * Complex.I

namespace Fac

theorem fderiv_sum {g : Fin N → ℂ → ℝ} (hg : ∀ j, ContDiff ℝ 1 (g j)) (ζ : Fin N → ℂ) (i : Fin N) (v : ℂ) :
    fderiv ℝ (fun ζ : Fin N → ℂ => ∑ j, g j (ζ j)) ζ (Pi.single i v) = fderiv ℝ (g i) (ζ i) v := by
  have h1 : ∀ k : Fin N, HasFDerivAt (fun ζ : Fin N → ℂ => g k (ζ k)) ((fderiv ℝ (g k) (ζ k)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k)) ζ := fun k => by
    have k1 : HasFDerivAt (g k) (fderiv ℝ (g k) (ζ k)) (ζ k) := ((hg k).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    exact k1.comp ζ (hasFDerivAt_apply k ζ)
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => h1 k).fderiv, sum_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- A sum of functions of compact support of the points. -/
theorem of_sum {g : Fin N → ℂ → ℝ} (hg : ∀ j, ContDiff ℝ 1 (g j)) (hc : ∀ j, HasCompactSupport (g j)) : ∃ K, Fac (fun ζ : Fin N → ℂ => ∑ j, g j (ζ j)) K := by
  have h1 : ∀ j, ∃ C, ∀ x, ‖g j x‖ ≤ C := fun j => (hg j).continuous.bounded_above_of_compact_support (hc j)
  have h2 : ∀ (v : ℂ) (j : Fin N), ∃ C, ∀ x : ℂ, ‖x.im * fderiv ℝ (g j) x v‖ ≤ C := fun v j =>
    (Complex.continuous_im.mul (((hg j).continuous_fderiv one_ne_zero).clm_apply continuous_const)).bounded_above_of_compact_support (((hc j).fderiv_apply (𝕜 := ℝ) v).mul_left)
  choose A hA using h1
  choose B hB using h2
  have hA0 : ∀ j, 0 ≤ A j := fun j => (norm_nonneg _).trans (hA j 0)
  have hB0 : ∀ v j, 0 ≤ B v j := fun v j => (norm_nonneg _).trans (hB v j 0)
  have e1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hA0 j
  have e2 := fun v => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hB0 v j
  have e3 := fun v i => Finset.single_le_sum (f := B v) (fun j _ => hB0 v j) (Finset.mem_univ i)
  refine ⟨∑ j, A j + (∑ j, B 1 j + ∑ j, B Complex.I j), ContDiff.contDiffOn (ContDiff.sum fun j _ => (hg j).comp (contDiff_apply ℝ ℂ j)), fun z => ?_, fun i z => ?_, fun i z => ?_⟩
  · have := (Finset.abs_sum_le_sum_abs (fun j => g j (cz z j)) Finset.univ).trans (Finset.sum_le_sum fun j _ => hA j (cz z j))
    linarith [e2 1, e2 Complex.I]
  · rw [fderiv_sum hg]
    have : |(z i).im * fderiv ℝ (g i) (z i) 1| ≤ B 1 i := hB 1 i (z i)
    have h3 := e3 1 i
    have h4 := e2 Complex.I
    exact this.trans (by linarith)
  · rw [fderiv_sum hg]
    have : |(z i).im * fderiv ℝ (g i) (z i) Complex.I| ≤ B Complex.I i := hB Complex.I i (z i)
    have h3 := e3 Complex.I i
    have h4 := e2 1
    exact this.trans (by linarith)

theorem cross_sum {g : Fin N → ℂ → ℝ} (hg : ∀ j, ContDiff ℝ 1 (g j)) (F : Core N) (z : Fin N → ℍ) :
    ∑ i, cross (fun ζ : Fin N → ℂ => ∑ j, g j (ζ j)) F i z = fderiv ℝ F.1 (cz z) (fun j => (((z j).im ^ 2 : ℝ) : ℂ) * gradC₁ (g j) (z j)) := by
  rw [fderiv_split]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : comp F.1 (some (i, true)) z = ((z i).im : ℂ) * fderiv ℝ F.1 (cz z) (Pi.single i 1) := Dx_eq (IsCore.c1 F.2) i z
  have e2 : comp F.1 (some (i, false)) z = ((z i).im : ℂ) * fderiv ℝ F.1 (cz z) (Pi.single i Complex.I) := Dy_eq (IsCore.c1 F.2) i z
  have r1 : (gradC₁ (g i) (z i)).re = fderiv ℝ (g i) (z i) 1 := by simp [gradC₁]
  have r2 : (gradC₁ (g i) (z i)).im = fderiv ℝ (g i) (z i) Complex.I := by simp [gradC₁]
  simp only [cross, gc, e1, e2, fderiv_sum hg, Complex.re_ofReal_mul, Complex.im_ofReal_mul, r1, r2, Complex.real_smul]
  rw [show cz z i = (z i : ℂ) from rfl]
  push_cast
  ring

end Fac

/-- **The velocity of a function of the positions.** -/
theorem hamF_fun (ε : ℝ) (g : Fin N → ℂ → ℝ) (hg : ∀ j, ContDiff ℝ 1 (g j)) (hc : ∀ j, HasCompactSupport (g j)) (hin : ∀ j, tsupport (g j) ⊆ tileC) (F : Core N) :
    (∫ z, conj ((hamF ε F : HN N) z) * (((∑ j, g j (z j) : ℝ) : ℂ) * F.1 (cz z)) ∂muN N).im =
      -(∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => (((z j).im ^ 2 : ℝ) : ℂ) * gradC₁ (g j) (z j)) ∂muN N).im := by
  obtain ⟨K, hG⟩ := Fac.of_sum hg hc
  have hM := ((hG.isForm F).memc none).coeFn_toLp
  have h1 := hG.ham ε F hM
  have h2 := (Fac.inner_int (ae_eq_refl (hamF ε F : (Fin N → ℍ) → ℂ)) hM).1
  have h3 : ∫ z, conj ((hamF ε F : HN N) z) * (((∑ j, g j (z j) : ℝ) : ℂ) * F.1 (cz z)) ∂muN N = ⟪hamF ε F, ((hG.isForm F).memc none).toLp _⟫_ℂ := h2.symm
  rw [h3, ← inner_conj_symm, h1, Complex.conj_im, Complex.add_im, Complex.ofReal_im, zero_add, ← integral_finsetSum _ fun i _ => hG.integrable_cross F i]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← Finset.mul_sum, Fac.cross_sum hg]

/-! ## 3. A small field -/

/-- **A field of small length moves little.** -/
theorem field_small (F : Core N) (D : Fin N → (Fin N → ℍ) → ℂ) (δ : (Fin N → ℍ) → ℝ) (hD : ∀ j, Measurable (D j)) (hδ : Measurable δ) {b : ℝ} (hb : ∀ z, |δ z| ≤ b) (h : ∀ j z, ‖D j z‖ ≤ (z j).im * δ z) :
    ‖∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => D j z) ∂muN N‖ ≤ √(2 * N) * √(∫ z, δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2 ∂muN N) * √(∑ j, ∫ z, grad2 F j z ∂muN N) := by
  set S : (Fin N → ℍ) → ℝ := fun z => ∑ j, grad2 F j z with hS
  have hS0 : ∀ z, 0 ≤ S z := fun z => Finset.sum_nonneg fun j _ => Fac.grad2_nonneg F j z
  have iS : Integrable S (muN N) := integrable_finsetSum _ fun j _ => Fac.integrable_grad2 F j
  have iF : Integrable (fun z => δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2) (muN N) := by
    refine (norm_sq_int (cv_ae none F)).2.bdd_mul (c := b ^ 2) (hδ.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
  have eS : ∑ j, ∫ z, grad2 F j z ∂muN N = ∫ z, S z ∂muN N := (integral_finsetSum _ fun j _ => Fac.integrable_grad2 F j).symm
  -- at one configuration
  have hp : ∀ z, ‖conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => D j z)‖ ≤ ‖F.1 (cz z)‖ * (|δ z| * (√N * √(S z))) := fun z => by
    rw [norm_mul, RCLike.norm_conj, Fac.fderiv_split]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => Fac.point_le F j z (D j z) (h j z)).trans ?_)) (norm_nonneg _)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => √(grad2 F j z))
    simpa only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (Fac.grad2_nonneg F _ z)] using this
  have key : 2 * ‖∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => D j z) ∂muN N‖ ≤ 2 * √(∫ z, δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2 ∂muN N) * √(N * ∫ z, S z ∂muN N) := by
    refine le_two_mul_of_forall (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) fun lam hlam => ?_
    rw [Real.sq_sqrt (integral_nonneg fun z => by positivity), Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) (integral_nonneg hS0)), ← integral_const_mul, ← integral_const_mul,
      ← integral_div, ← integral_add (iF.const_mul _) ((iS.const_mul _).div_const _)]
    have h1 := (norm_integral_le_integral_norm (μ := muN N) fun z => conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => D j z)).trans
      (integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) (((iF.const_mul lam).add ((iS.const_mul (N : ℝ)).div_const lam)).const_mul (1 / 2)) (ae_of_all _ fun z => (hp z).trans ?_))
    · rw [integral_const_mul] at h1
      have h2 : ‖∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => D j z) ∂muN N‖ ≤ 1 / 2 * ∫ z, (lam * (δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2) + N * S z / lam) ∂muN N := h1
      have h3 : ∀ x y : ℝ, x ≤ 1 / 2 * y → 2 * x ≤ y := fun x y hxy => by linarith
      exact h3 _ _ h2
    · simp only [Pi.add_apply]
      have a1 : ‖F.1 (cz z)‖ * (|δ z| * (√N * √(S z))) = (|δ z| * ‖F.1 (cz z)‖) * √(N * S z) := by rw [Real.sqrt_mul (Nat.cast_nonneg N)]; ring
      have a2 : √(N * S z) ^ 2 = N * S z := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) (hS0 z))
      rw [a1, show (N : ℝ) * S z / lam = √(N * S z) ^ 2 / lam by rw [a2], ← sq_abs (δ z), ← mul_pow]
      set x := |δ z| * ‖F.1 (cz z)‖
      set y := √(N * S z)
      have a3 : lam * x ^ 2 + y ^ 2 / lam - 2 * (x * y) = (lam * x - y) ^ 2 / lam := by field_simp; ring
      have a4 : 0 ≤ (lam * x - y) ^ 2 / lam := by positivity
      linarith
  rw [eS]
  have e1 : √(N * ∫ z, S z ∂muN N) = √N * √(∫ z, S z ∂muN N) := Real.sqrt_mul (Nat.cast_nonneg N) _
  have e2 : √(N : ℝ) ≤ √(2 * N) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have e3 := mul_le_mul_of_nonneg_right e2 (mul_nonneg (Real.sqrt_nonneg (∫ z, δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2 ∂muN N)) (Real.sqrt_nonneg (∫ z, S z ∂muN N)))
  rw [e1] at key
  linarith

/-! ## 4. The energy far from the path -/

namespace Fac

/-- A bump: `1` on the disc of radius `1/2`, `0` outside the disc of radius `1`, of class `C¹`, with a bounded derivative that is `0` outside the disc of radius `1`. -/
theorem exists_bump : ∃ (b : ℂ → ℝ) (B : ℝ), 0 ≤ B ∧ ContDiff ℝ 1 b ∧ (∀ u, 0 ≤ b u) ∧ (∀ u, b u ≤ 1) ∧ (∀ u, ‖u‖ ≤ 1 / 2 → b u = 1) ∧ (∀ u, 1 ≤ ‖u‖ → b u = 0) ∧
    (∀ u, ‖fderiv ℝ b u‖ ≤ B) ∧ ∀ u, 1 < ‖u‖ → fderiv ℝ b u = 0 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 (b : ℂ → ℝ) := b.contDiff
  obtain ⟨B, hB⟩ := (hb.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨b, B, (norm_nonneg _).trans (hB 0), hb, fun u => b.nonneg, fun u => b.le_one, fun u hu => b.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hu), fun u hu => b.zero_of_le_dist (by simpa using hu), hB, fun u hu => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := tsupport_fderiv_subset ℝ h
  rw [b.tsupport_eq] at h1
  have h2 : ‖u‖ ≤ 1 := by simpa using h1
  linarith

section cutoff

variable {b : ℂ → ℝ} {B : ℝ} (hb : ContDiff ℝ 1 b) (h0 : ∀ u, 0 ≤ b u) (h1 : ∀ u, b u ≤ 1) (hB : ∀ u, ‖fderiv ℝ b u‖ ≤ B) (hz : ∀ u, 1 < ‖u‖ → fderiv ℝ b u = 0)

/-- **The cut-off**: `1` where some point is `ρ` away from `q`, `0` where none is `ρ/2` away. -/
def th (b : ℂ → ℝ) (ρ : ℝ) (q ζ : Fin N → ℂ) : ℝ := 1 - ∏ j, b (ρ⁻¹ • (ζ j - q j))

theorem th_one (hone : ∀ u, 1 ≤ ‖u‖ → b u = 0) {ρ : ℝ} (hρ : 0 < ρ) (q : Fin N → ℂ) {z : Fin N → ℍ} (hz : z ∈ far ρ q) : th b ρ q (cz z) = 1 := by
  obtain ⟨j, hj⟩ := hz
  have h : 1 ≤ ‖ρ⁻¹ • (cz z j - q j)‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div, one_le_div hρ]
    exact hj
  rw [th, Finset.prod_eq_zero (Finset.mem_univ j) (hone _ h), sub_zero]

theorem th_zero (hzero : ∀ u, ‖u‖ ≤ 1 / 2 → b u = 1) {ρ : ℝ} (hρ : 0 < ρ) (q : Fin N → ℂ) {z : Fin N → ℍ} (hz : z ∉ far (ρ / 2) q) : th b ρ q (cz z) = 0 := by
  rw [th, Finset.prod_eq_one fun j _ => hzero _ ?_, sub_self]
  have hj : ‖(z j : ℂ) - q j‖ < ρ / 2 := not_le.1 fun h => hz ⟨j, h⟩
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div, div_le_iff₀ hρ]
  exact hj.le.trans (by linarith)

include h0 h1

theorem th_nonneg (ρ : ℝ) (q ζ : Fin N → ℂ) : 0 ≤ th b ρ q ζ := sub_nonneg.2 (Finset.prod_le_one (fun _ _ => h0 _) fun _ _ => h1 _)

theorem th_le_one (ρ : ℝ) (q ζ : Fin N → ℂ) : th b ρ q ζ ≤ 1 := sub_le_self _ (Finset.prod_nonneg fun _ _ => h0 _)

omit h0 h1
include hb

theorem contDiff_th (ρ : ℝ) (q : Fin N → ℂ) : ContDiff ℝ 1 (th b ρ q) :=
  contDiff_const.sub (contDiff_prod fun j _ => hb.comp (ContDiff.const_smul ρ⁻¹ ((contDiff_apply ℝ ℂ j).sub contDiff_const)))

include h0 h1 hB hz

/-- The gradient of the cut-off, in the metric of the half plane. -/
theorem abs_th_le {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {q : Fin N → ℂ} (hq : ∀ j, |(q j).im| ≤ A) (i : Fin N) (z : Fin N → ℍ) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    |(z i).im * fderiv ℝ (th b ρ q) (cz z) (Pi.single i v)| ≤ (A + 1) * B / ρ := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set u : Fin N → ℂ := fun j => ρ⁻¹ • (cz z j - q j) with hu
  have k1 : ∀ k : Fin N, HasFDerivAt (fun ζ : Fin N → ℂ => b (ρ⁻¹ • (ζ k - q k))) ((fderiv ℝ b (u k)).comp (ρ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k)) (cz z) := fun k => by
    have a1 : HasFDerivAt b (fderiv ℝ b (u k)) (u k) := (hb.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have a2 : HasFDerivAt (fun ζ : Fin N → ℂ => ρ⁻¹ • (ζ k - q k)) (ρ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k) (cz z) :=
      ((hasFDerivAt_apply (𝕜 := ℝ) k (cz z)).sub_const (q k)).const_smul ρ⁻¹
    exact a1.comp (cz z) a2
  have k2 : fderiv ℝ (th b ρ q) (cz z) = _ := ((HasFDerivAt.finsetProd (u := Finset.univ) fun k _ => k1 k).const_sub 1).fderiv
  have k3 : fderiv ℝ (th b ρ q) (cz z) (Pi.single i v) = -((∏ j ∈ Finset.univ.erase i, b (u j)) * (ρ⁻¹ * fderiv ℝ b (u i) v)) := by
    rw [k2, neg_apply, sum_apply, Finset.sum_eq_single i]
    · simp [hu]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · exact fun h => absurd (Finset.mem_univ i) h
  have k4 : |∏ j ∈ Finset.univ.erase i, b (u j)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => h0 _)]; exact Finset.prod_le_one (fun _ _ => h0 _) fun _ _ => h1 _
  have hy := (z i).im_pos
  have hr : 0 < ρ⁻¹ := inv_pos.2 hρ
  rw [k3, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hy, abs_of_pos hr]
  by_cases hfar : 1 < ‖u i‖
  · rw [hz _ hfar]
    simp only [zero_apply, abs_zero, mul_zero]
    positivity
  · have a1 : ‖(z i : ℂ) - q i‖ ≤ ρ := by
      have := not_lt.1 hfar
      rw [hu] at this
      simp only at this
      rwa [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div, div_le_one hρ] at this
    have a2 : (z i).im ≤ A + 1 := by
      have b1 := (Complex.abs_im_le_norm _).trans a1
      rw [Complex.sub_im, coe_im] at b1
      linarith [(abs_le.1 b1).2, (abs_le.1 (hq i)).2]
    have a3 : |fderiv ℝ b (u i) v| ≤ B := ((fderiv ℝ b (u i)).le_opNorm v).trans ((mul_le_mul (hB _) hv (norm_nonneg _) hB0).trans (mul_one B).le)
    calc _ ≤ (A + 1) * (1 * (ρ⁻¹ * B)) := by gcongr
      _ = _ := by rw [one_mul, div_eq_mul_inv]; ring

/-- The square of the cut-off is a factor, and its gradient has the cut-off in it. -/
theorem sq_th {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {q : Fin N → ℂ} (hq : ∀ j, |(q j).im| ≤ A) :
    Fac (fun ζ => th b ρ q ζ ^ 2) (1 + 2 * ((A + 1) * B / ρ)) ∧ ∀ (k : Comp N) (z : Fin N → ℍ), ∃ g : ℝ, |g| ≤ (A + 1) * B / ρ ∧ gc (fun ζ => th b ρ q ζ ^ 2) k z = 2 * th b ρ q (cz z) * g := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hQ : 0 ≤ (A + 1) * B / ρ := by positivity
  have hd : ∀ (z : Fin N → ℍ) (w : Fin N → ℂ), fderiv ℝ (fun ζ => th b ρ q ζ ^ 2) (cz z) w = 2 * th b ρ q (cz z) * fderiv ℝ (th b ρ q) (cz z) w := fun z w => by
    have a1 : HasFDerivAt (th b ρ q) (fderiv ℝ (th b ρ q) (cz z)) (cz z) := ((contDiff_th hb ρ q).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    rw [(a1.pow 2).fderiv]
    simp
  have hg : ∀ (k : Comp N) (z : Fin N → ℍ), ∃ g : ℝ, |g| ≤ (A + 1) * B / ρ ∧ gc (fun ζ => th b ρ q ζ ^ 2) k z = 2 * th b ρ q (cz z) * g := fun k z => by
    rcases k with _ | ⟨i, _ | _⟩
    · exact ⟨0, by simpa using hQ, by simp [gc]⟩
    · exact ⟨_, abs_th_le hb h0 h1 hB hz hA hρ hρ1 hq i z (v := Complex.I) (by simp), by
        show (z i).im * fderiv ℝ (fun ζ => th b ρ q ζ ^ 2) (cz z) (Pi.single i Complex.I) = _
        rw [hd]; ring⟩
    · exact ⟨_, abs_th_le hb h0 h1 hB hz hA hρ hρ1 hq i z (v := 1) (by simp), by
        show (z i).im * fderiv ℝ (fun ζ => th b ρ q ζ ^ 2) (cz z) (Pi.single i 1) = _
        rw [hd]; ring⟩
  have hbd : ∀ (k : Comp N) (z : Fin N → ℍ), |gc (fun ζ => th b ρ q ζ ^ 2) k z| ≤ 1 + 2 * ((A + 1) * B / ρ) := fun k z => by
    obtain ⟨g, h2, h3⟩ := hg k z
    have a0 := th_nonneg h0 h1 ρ q (cz z)
    have a1 := th_le_one h0 h1 ρ q (cz z)
    rw [h3, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul a1 h2 (abs_nonneg _) zero_le_one]
  refine ⟨⟨((contDiff_th hb ρ q).pow 2).contDiffOn, fun z => ?_, fun i z => hbd (some (i, true)) z, fun i z => hbd (some (i, false)) z⟩, hg⟩
  have a0 := th_nonneg h0 h1 ρ q (cz z)
  have a1 := th_le_one h0 h1 ρ q (cz z)
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith

end cutoff

/-- The product of the gradients at one point, against half the energy. -/
theorem re_cross_ge {G : (Fin N → ℂ) → ℝ} (F : Core N) (i : Fin N) (z : Fin N → ℍ) {θ Q : ℝ} (hG : ∀ k, ∃ g : ℝ, |g| ≤ Q ∧ gc G k z = 2 * θ * g) :
    -(1 / 2 * (θ ^ 2 * grad2 F i z) + 4 * Q ^ 2 * ‖F.1 (cz z)‖ ^ 2) ≤ (conj (F.1 (cz z)) * cross G F i z).re := by
  have key : ∀ k : Comp N, -(1 / 2 * (θ ^ 2 * ‖comp F.1 k z‖ ^ 2) + 2 * Q ^ 2 * ‖F.1 (cz z)‖ ^ 2) ≤ (conj (F.1 (cz z)) * ((gc G k z : ℂ) * comp F.1 k z)).re := fun k => by
    obtain ⟨g, h1, h2⟩ := hG k
    have h3 : |(conj (F.1 (cz z)) * ((gc G k z : ℂ) * comp F.1 k z)).re| ≤ ‖F.1 (cz z)‖ * (2 * |θ| * |g| * ‖comp F.1 k z‖) := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, h2, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    have h4 : g ^ 2 ≤ Q ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖F.1 (cz z)‖)
    have h6 := sq_nonneg (|θ| * ‖comp F.1 k z‖ - 2 * (|g| * ‖F.1 (cz z)‖))
    have h7 : (|θ| * ‖comp F.1 k z‖ - 2 * (|g| * ‖F.1 (cz z)‖)) ^ 2 = θ ^ 2 * ‖comp F.1 k z‖ ^ 2 - 2 * (‖F.1 (cz z)‖ * (2 * |θ| * |g| * ‖comp F.1 k z‖)) + 4 * (g ^ 2 * ‖F.1 (cz z)‖ ^ 2) := by
      rw [← sq_abs θ, ← sq_abs g]; ring
    linarith [(abs_le.1 h3).1]
  have a1 := key (some (i, true))
  have a2 := key (some (i, false))
  rw [cross, mul_add, Complex.add_re, grad2]
  linarith

end Fac

/-- **The energy far from the path**: at most the part of the state that is far, times the norm of the Hamiltonian on the state, up to a term that is small with `ħ`. -/
theorem energy_far {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (F : Core N) (q : Fin N → ℂ) {ρ ε : ℝ}, 0 < ρ → ρ ≤ 1 → 0 ≤ ε → (∀ j, |(q j).im| ≤ A) →
    ∑ j, ∫ z in far ρ q, grad2 F j z ∂muN N + ε * ∫ z in far ρ q, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN N ≤
      2 * (‖indV (measurableSet_far (ρ / 2) q) (cv none F)‖ * ‖hamF ε F‖ + C * N / ρ ^ 2 * ‖cv none F‖ ^ 2) := by
  obtain ⟨b, B, hB0, hb, h0, h1, hone, hzero, hB, hz⟩ := Fac.exists_bump
  refine ⟨4 * ((A + 1) * B) ^ 2, by positivity, fun {N} F q {ρ ε} hρ hρ1 hε hq => ?_⟩
  obtain ⟨hG, hg⟩ := Fac.sq_th hb h0 h1 hB hz (by linarith : 0 ≤ A) hρ hρ1 hq
  set θ : (Fin N → ℍ) → ℝ := fun z => Fac.th b ρ q (cz z) with hθ
  set Q := (A + 1) * B / ρ with hQ
  have hM := ((hG.isForm F).memc none).coeFn_toLp
  set M := ((hG.isForm F).memc none).toLp _ with hMd
  have e1 := congrArg Complex.re (hG.ham ε F hM)
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_sum] at e1
  have t0 : ∀ z, 0 ≤ θ z := fun z => Fac.th_nonneg h0 h1 ρ q _
  have t1 : ∀ z, θ z ≤ 1 := fun z => Fac.th_le_one h0 h1 ρ q _
  -- the norm of `ϑ² F`
  have e2 : ‖M‖ ≤ ‖indV (measurableSet_far (ρ / 2) q) (cv none F)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hM, indV_ae (measurableSet_far (ρ / 2) q) (cv none F), cv_ae none F] with z a1 a2 a3
    have a1 : M z = ((θ z ^ 2 : ℝ) : ℂ) * F.1 (cz z) := a1
    rw [a1, a2]
    by_cases hf : z ∈ far (ρ / 2) q
    · rw [indicator_of_mem hf, a3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (t0 z) (t1 z))
    · rw [show θ z = 0 from Fac.th_zero hone hρ q hf]; simp
  have e3 : (⟪M, hamF ε F⟫_ℂ).re ≤ ‖indV (measurableSet_far (ρ / 2) q) (cv none F)‖ * ‖hamF ε F‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)))
  -- the integrals over the far part
  have far_le : ∀ {f : (Fin N → ℍ) → ℝ}, (∀ z, 0 ≤ f z) → Integrable f (muN N) → ∫ z in far ρ q, f z ∂muN N ≤ ∫ z, θ z ^ 2 * f z ∂muN N := fun {f} hf hi => by
    rw [← integral_indicator (measurableSet_far ρ q)]
    refine integral_mono (hi.indicator (measurableSet_far ρ q)) (hG.integrable_mul hi) fun z => ?_
    by_cases hf' : z ∈ far ρ q
    · simp only [indicator_of_mem hf']
      rw [show θ z = 1 from Fac.th_one hzero hρ q hf']; simp
    · simp only [indicator_of_notMem hf']
      exact mul_nonneg (sq_nonneg _) (hf z)
  have e4 : ∑ j, ∫ z in far ρ q, grad2 F j z ∂muN N ≤ ∑ j, ∫ z, θ z ^ 2 * grad2 F j z ∂muN N := Finset.sum_le_sum fun j _ => far_le (Fac.grad2_nonneg F j) (Fac.integrable_grad2 F j)
  have c0 : ∀ z : Fin N → ℍ, 0 ≤ coupling z * ‖F.1 (cz z)‖ ^ 2 := fun z => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have e5 : ∫ z in far ρ q, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN N ≤ ∫ z, θ z ^ 2 * (coupling z * ‖F.1 (cz z)‖ ^ 2) ∂muN N := far_le c0 (Fac.integrable_coupling F)
  have e5' : 0 ≤ ∫ z, θ z ^ 2 * (coupling z * ‖F.1 (cz z)‖ ^ 2) ∂muN N := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (c0 z)
  -- the products of the gradients
  obtain ⟨n1, j1⟩ := norm_sq_int (cv_ae none F)
  have e6 : ∀ i, -(1 / 2 * ∫ z, θ z ^ 2 * grad2 F i z ∂muN N + 4 * Q ^ 2 * ‖cv none F‖ ^ 2) ≤ (∫ z, conj (F.1 (cz z)) * Fac.cross (fun ζ => Fac.th b ρ q ζ ^ 2) F i z ∂muN N).re := fun i => by
    have k1 : Integrable (fun z => θ z ^ 2 * grad2 F i z) (muN N) := hG.integrable_mul (Fac.integrable_grad2 F i)
    have j2 : Integrable (fun z => ‖F.1 (cz z)‖ ^ 2) (muN N) := j1
    have k2 : -(1 / 2 * ∫ z, θ z ^ 2 * grad2 F i z ∂muN N + 4 * Q ^ 2 * ‖cv none F‖ ^ 2) = ∫ z, -(1 / 2 * (θ z ^ 2 * grad2 F i z) + 4 * Q ^ 2 * ‖F.1 (cz z)‖ ^ 2) ∂muN N := by
      rw [integral_neg, integral_add (k1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul, n1]; rfl
    have k3 : (∫ z, conj (F.1 (cz z)) * Fac.cross (fun ζ => Fac.th b ρ q ζ ^ 2) F i z ∂muN N).re = ∫ z, (conj (F.1 (cz z)) * Fac.cross (fun ζ => Fac.th b ρ q ζ ^ 2) F i z).re ∂muN N :=
      (integral_re (hG.integrable_cross F i)).symm
    rw [k2, k3]
    exact integral_mono ((k1.const_mul _).add (j2.const_mul _)).neg (hG.integrable_cross F i).re fun z => Fac.re_cross_ge F i z fun k => hg k z
  have e7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e6 i
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e7
  have e8 : 4 * ((A + 1) * B) ^ 2 * N / ρ ^ 2 * ‖cv none F‖ ^ 2 = N * (4 * Q ^ 2 * ‖cv none F‖ ^ 2) := by rw [hQ]; field_simp
  rw [e8]
  have e9 := mul_le_mul_of_nonneg_left e5 hε
  have e10 := mul_nonneg hε e5'
  linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.hamF_fun
#print axioms RH.GravityLaw.EinsteinLimit.field_small
#print axioms RH.GravityLaw.EinsteinLimit.energy_far
