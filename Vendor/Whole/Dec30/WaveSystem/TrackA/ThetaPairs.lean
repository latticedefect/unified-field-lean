import Vendor.Whole.Dec30.WaveSystem.TrackA.RemainderModes

/-!
# Track A, 4: the constant-term pair and the remainder pair; `E* = Λ_ct/2 + Λ_r/2`

**Tree hits used by name.** `RH.Paths.Scattering.latPair` (the weak functional-equation pair `(Θ_z, Θ_z)` of weight `1`),
`latTheta_inv`, `continuousOn_latTheta`, `latTheta_sub_one_isBigO`, `eisStar` (`EisensteinTheta.lean`); `ctTheta`, `rTheta`
(`TrackA/ThetaSplit.lean`). Mathlib: `WeakFEPair` (`Λ = Λ₀ − f₀/s − εg₀/(k − s)`, `Λ₀ = mellin f_modif`),
`isStrongFEPair_toStrongFEPair`, `IsStrongFEPair.hasMellin`, `IsStrongFEPair.Λ_eq`, `IsStrongFEPair.differentiable_Λ`;
`HurwitzZeta.evenKernel_functional_equation`, `evenKernel_eq_cosKernel_of_zero`, `continuousOn_evenKernel`,
`isBigO_atTop_evenKernel_sub`.

**Here.**
* `theta_poisson`: `√(t/y)⁻¹ θ(y/t) = θ(t/y)`; so `ctTheta y t − 1 = (θ(t/y) − 1) + √(t/y)⁻¹ (θ(ty) − 1)` (`ctTheta_sub_one`):
  the **incoming wave** `θ(t/y)` and the **outgoing wave** `√(y/t) θ(ty)` of the constant term.
* `ctTheta_inv` (`ctTheta y (1/t) = t ctTheta y t`), `continuousOn_ctTheta`, `ctTheta_sub_one_isBigO`: so **`ctPair hy`** is a
  weak functional-equation pair of weight `1`, root number `1`, constant terms `1`, like `latPair`.
* `rTheta_inv`, `continuousOn_rTheta`, decay: **`rPair z`**, the pair `(rTheta z, rTheta z)`, is a **strong** pair
  (`rPair_strong`): its completed transform `Λ_r(z, s) = mellin (rTheta z) s` is entire (`differentiable_rPair_Λ`).
* **`lam_split`**: `Λ_z(s) = Λ_ct(y, s) + Λ_r(z, s)` for every `s`; **`eisStar_split`**: `E*(z, s) = Λ_ct(y, s)/2 + Λ_r(z, s)/2`.

**What it teaches.** The completed Eisenstein series is the sum of two `L`-functions of theta pairs: the constant-term pair,
which knows only the height, carries both poles; the remainder pair, which carries all the dependence on `x`, is entire.

**What is not here.** That `Λ_ct(y, s)/2 = Λ(2s) y^s + Λ(2s − 1) y^{1−s}` (`ConstantTerm`), the averages over `x`
(`ConstantTerm`), the regularity in the point (`JointContinuity`), the cusp bound (`CuspDecay`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackA

open Complex Real Filter Topology MeasureTheory Set RH.Paths.Scattering HurwitzZeta Asymptotics
open UpperHalfPlane hiding I

local notation "ϑ" => HurwitzZeta.evenKernel (0 : UnitAddCircle)

/-! ## 1. The constant-term theta -/

/-- **Poisson for `θ`**: `√(t/y)⁻¹ θ(y/t) = θ(t/y)`. -/
theorem theta_poisson {y t : ℝ} (hy : 0 < y) (ht : 0 < t) : (Real.sqrt (t / y))⁻¹ * ϑ (y / t) = ϑ (t / y) := by
  have h := evenKernel_functional_equation (0 : UnitAddCircle) (y / t)
  rw [← evenKernel_eq_cosKernel_of_zero, one_div_div, ← Real.sqrt_eq_rpow] at h
  rw [h, ← mul_assoc]
  have h1 : Real.sqrt (t / y) * Real.sqrt (y / t) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg ht.le hy.le), show t / y * (y / t) = 1 by field_simp, Real.sqrt_one]
  have h2 : 0 < Real.sqrt (t / y) := Real.sqrt_pos.2 (div_pos ht hy)
  have h3 : 0 < Real.sqrt (y / t) := Real.sqrt_pos.2 (div_pos hy ht)
  rw [show (Real.sqrt (t / y))⁻¹ * (1 / Real.sqrt (y / t)) = (Real.sqrt (t / y) * Real.sqrt (y / t))⁻¹ by
    field_simp, h1, inv_one, one_mul]

/-- **The incoming and outgoing waves**: `ctTheta y t − 1 = (θ(t/y) − 1) + √(t/y)⁻¹ (θ(ty) − 1)`. -/
theorem ctTheta_sub_one {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    ctTheta y t - 1 = (((ϑ (t / y) - 1) + (Real.sqrt (t / y))⁻¹ * (ϑ (t * y) - 1) : ℝ) : ℂ) := by
  have h := theta_poisson hy ht
  unfold ctTheta
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  congr 1
  rw [← h]
  ring

theorem ctTheta_sub_one_isBigO {y : ℝ} (hy : 0 < y) (r : ℝ) :
    (fun t => ctTheta y t - 1) =O[atTop] (· ^ r) := by
  obtain ⟨p, hp, hO⟩ := isBigO_atTop_evenKernel_sub (0 : UnitAddCircle)
  simp only [if_true] at hO
  -- the incoming wave
  have hA : (fun t : ℝ => ϑ (t / y) - 1) =O[atTop] (· ^ r) := by
    have h1 := hO.comp_tendsto (tendsto_id.atTop_div_const hy)
    have h2 : (fun t : ℝ => rexp (-p * (id t / y))) = fun t => rexp (-(p / y) * t) := by
      funext t; congr 1; simp only [id]; ring
    rw [Function.comp_def, Function.comp_def, h2] at h1
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (div_pos hp hy) r).isBigO
  -- the outgoing wave
  have hB : (fun t : ℝ => ϑ (t * y) - 1) =O[atTop] (· ^ r) := by
    have h1 := hO.comp_tendsto (tendsto_id.atTop_mul_const hy)
    have h2 : (fun t : ℝ => rexp (-p * (id t * y))) = fun t => rexp (-(p * y) * t) := by
      funext t; congr 1; simp only [id]; ring
    rw [Function.comp_def, Function.comp_def, h2] at h1
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hp hy) r).isBigO
  have hC : (fun t : ℝ => (Real.sqrt (t / y))⁻¹) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop y] with t ht
    have h1 : 1 ≤ Real.sqrt (t / y) := by
      rw [Real.one_le_sqrt]; rw [le_div_iff₀ hy]; linarith
    rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), norm_one, one_mul]
    exact inv_le_one_of_one_le₀ h1
  have hR : (fun t : ℝ => (ϑ (t / y) - 1) + (Real.sqrt (t / y))⁻¹ * (ϑ (t * y) - 1)) =O[atTop] (· ^ r) := by
    refine hA.add ?_
    have := hC.mul hB
    simpa using this
  have hR' := isBigO_ofReal_left.mpr hR
  refine hR'.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [ctTheta_sub_one hy ht]

theorem continuousOn_ctTheta {y : ℝ} (hy : 0 < y) : ContinuousOn (ctTheta y) (Ioi 0) := by
  have h1 : ContinuousOn (fun t : ℝ => ϑ (y / t)) (Ioi 0) :=
    (continuousOn_evenKernel 0).comp (continuousOn_const.div continuousOn_id fun t ht => (ne_of_gt ht))
      fun t ht => div_pos hy ht
  have h2 : ContinuousOn (fun t : ℝ => ϑ (t * y)) (Ioi 0) :=
    (continuousOn_evenKernel 0).comp (continuousOn_id.mul continuousOn_const) fun t ht => mul_pos ht hy
  have h3 : ContinuousOn (fun t : ℝ => (Real.sqrt (t / y))⁻¹) (Ioi 0) :=
    ((Real.continuous_sqrt.comp (continuous_id.div_const y)).continuousOn).inv₀
      fun t ht => (Real.sqrt_pos.2 (div_pos ht hy)).ne'
  exact Complex.continuous_ofReal.comp_continuousOn (h3.mul ((h1.add h2).sub continuousOn_const))

/-- `ctTheta y (1/t) = t ctTheta y t`. -/
theorem ctTheta_inv {y t : ℝ} (hy : 0 < y) (ht : 0 < t) : ctTheta y (1 / t) = (t : ℂ) * ctTheta y t := by
  unfold ctTheta
  rw [← Complex.ofReal_mul]
  congr 1
  have e1 : y / (1 / t) = t * y := by field_simp
  have e2 : 1 / t * y = y / t := by ring
  have e3 : (Real.sqrt (1 / t / y))⁻¹ = t * (Real.sqrt (t / y))⁻¹ := by
    rw [show 1 / t / y = (t / y) / t ^ 2 by field_simp, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le, inv_div,
      div_eq_mul_inv]
  rw [e1, e2, e3]
  ring

/-- **The constant-term pair** `(ctTheta y, ctTheta y)`: weight `1`, root number `1`, constant terms `1`. -/
def ctPair {y : ℝ} (hy : 0 < y) : WeakFEPair ℂ where
  f := ctTheta y
  g := ctTheta y
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (continuousOn_ctTheta hy).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_ctTheta hy).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun x hx => by rw [ctTheta_inv hy hx]; simp
  hf_top := ctTheta_sub_one_isBigO hy
  hg_top := ctTheta_sub_one_isBigO hy

/-! ## 2. The remainder theta -/

theorem continuousOn_rTheta (z : ℍ) : ContinuousOn (rTheta z) (Ioi 0) :=
  (continuousOn_latTheta z).sub (continuousOn_ctTheta z.im_pos)

theorem rTheta_inv (z : ℍ) {t : ℝ} (ht : 0 < t) : rTheta z (1 / t) = (t : ℂ) * rTheta z t := by
  rw [rTheta, rTheta, latTheta_inv z ht, ctTheta_inv z.im_pos ht]
  ring

theorem rTheta_isBigO (z : ℍ) (r : ℝ) : (fun t => rTheta z t - 0) =O[atTop] (· ^ r) := by
  refine ((latTheta_sub_one_isBigO z r).sub (ctTheta_sub_one_isBigO z.im_pos r)).congr_left fun t => ?_
  simp only [rTheta]
  ring

/-- **The remainder pair** `(rTheta z, rTheta z)`: weight `1`, root number `1`, constant terms `0`. -/
def rPair (z : ℍ) : WeakFEPair ℂ where
  f := rTheta z
  g := rTheta z
  k := 1
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_rTheta z).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_rTheta z).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun x hx => by rw [rTheta_inv z hx]; simp
  hf_top := rTheta_isBigO z
  hg_top := rTheta_isBigO z

/-- The remainder pair is **strong**. -/
theorem rPair_strong (z : ℍ) : IsStrongFEPair (rPair z) := ⟨rfl, rfl⟩

theorem rPair_Λ (z : ℍ) (s : ℂ) : (rPair z).Λ s = mellin (rTheta z) s := congr_fun (rPair_strong z).Λ_eq s

theorem mellinConvergent_rTheta (z : ℍ) (s : ℂ) : MellinConvergent (rTheta z) s :=
  ((rPair_strong z).hasMellin s).1

/-- **`Λ_r(z, ·)` is entire.** -/
theorem differentiable_rPair_Λ (z : ℍ) : Differentiable ℂ (rPair z).Λ := (rPair_strong z).differentiable_Λ

/-! ## 3. The split of the completed Eisenstein series -/

theorem mellin_add' {f g : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    mellin (f + g) s = mellin f s + mellin g s := by
  unfold mellin
  simp_rw [Pi.add_apply, smul_add]
  exact integral_add hf hg

theorem fmodif_split (z : ℍ) : (latPair z).f_modif = (ctPair z.im_pos).f_modif + (rPair z).f_modif := by
  funext t
  simp only [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_apply]
  split_ifs <;> simp [latPair, ctPair, rPair, rTheta]
  ring

/-- **`Λ_z = Λ_ct + Λ_r`** at every `s`. -/
theorem lam_split (z : ℍ) (s : ℂ) : (latPair z).Λ s = (ctPair z.im_pos).Λ s + (rPair z).Λ s := by
  have hct : MellinConvergent (ctPair z.im_pos).f_modif s :=
    ((ctPair z.im_pos).isStrongFEPair_toStrongFEPair.hasMellin s).1
  have hr : MellinConvergent (rPair z).f_modif s :=
    ((rPair z).isStrongFEPair_toStrongFEPair.hasMellin s).1
  simp only [WeakFEPair.Λ, WeakFEPair.Λ₀]
  rw [fmodif_split, mellin_add' hct hr]
  simp [latPair, ctPair, rPair]
  ring

/-- **`E*(z, s) = Λ_ct(y, s)/2 + Λ_r(z, s)/2`** at every `s`. -/
theorem eisStar_split (z : ℍ) (s : ℂ) : eisStar z s = (ctPair z.im_pos).Λ s / 2 + (rPair z).Λ s / 2 := by
  rw [eisStar, lam_split]
  ring

theorem eisStar_split' {y : ℝ} (hy : 0 < y) (z : ℍ) (hz : z.im = y) (s : ℂ) :
    eisStar z s = (ctPair hy).Λ s / 2 + (rPair z).Λ s / 2 := by
  subst hz
  exact eisStar_split z s

end RH.WaveSystem.TrackA
