import Mathlib

/-!
# The Hilbert–Pólya generator over any family of real ordinates (2026-12-27)

Tom, 2026-12-27: "and with artin do we have the F series now", "so both they should meet".

`HilbertPolya.lean` builds the generator on `ℓ²` over the zeros of `ζ`. For Artin `L`-functions the index is a character, a
zero and a matrix entry, so the construction is stated here for any index type `ι` with a real ordinate `ord : ι → ℝ`, word
for word the proofs of `HilbertPolya.lean`:

* `gGen ord`: multiplication by `ord` on `{f : (ord f) ∈ ℓ²}`, a `LinearPMap`; dense domain (`gGen_dense`), symmetric
  (`gGen_symm`), **self-adjoint** (`gGen_isSelfAdjoint`: `A† = A`), eigenvalues exactly the values of `ord`
  (`gIsEigenvalue_iff`);
* `gFlow ord u`: multiplication by `e^{iu·ord}`, a unitary group (`gFlow_add`, `gFlow_zero`), with derivative `i A f` at
  `0` on the domain (**`hasDerivAt_gFlow`**, Tannery's theorem): `gFlow = e^{iuA}`.
-/

open MeasureTheory Filter Topology
open scoped lp ComplexConjugate
open LinearPMap

namespace RH.SyntheticRR.Generic

variable {ι : Type} (ord : ι → ℝ)

/-- `ℓ²(ι)`. -/
noncomputable abbrev HI (ι : Type) := ℓ²(ι, ℂ)

/-- The domain: `f` with `(ord f) ∈ ℓ²`. -/
noncomputable def gDomain : Submodule ℂ (HI ι) where
  carrier := {f | Memℓp (fun i => (ord i : ℂ) * (f : HI ι) i) 2}
  zero_mem' := by
    show Memℓp (fun i => (ord i : ℂ) * (0 : HI ι) i) 2
    simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact zero_memℓp
  add_mem' {f g} hf hg := by
    show Memℓp (fun i => (ord i : ℂ) * (f + g : HI ι) i) 2
    have : (fun i => (ord i : ℂ) * (f + g : HI ι) i) =
        (fun i => (ord i : ℂ) * (f : HI ι) i) + (fun i => (ord i : ℂ) * (g : HI ι) i) := by
      funext i; simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    rw [this]
    exact hf.add hg
  smul_mem' c f hf := by
    show Memℓp (fun i => (ord i : ℂ) * (c • f : HI ι) i) 2
    have : (fun i => (ord i : ℂ) * (c • f : HI ι) i) = c • (fun i => (ord i : ℂ) * (f : HI ι) i) := by
      funext i; simp [lp.coeFn_smul]; ring
    rw [this]
    exact hf.const_smul c

noncomputable def gMap : gDomain ord →ₗ[ℂ] HI ι where
  toFun f := ⟨fun i => (ord i : ℂ) * (f : HI ι) i, f.2⟩
  map_add' f g := by
    apply lp.ext; funext i
    show (ord i : ℂ) * ((f : HI ι) + (g : HI ι)) i = (ord i : ℂ) * (f : HI ι) i + (ord i : ℂ) * (g : HI ι) i
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply lp.ext; funext i
    simp [lp.coeFn_smul]; ring

/-- **The generator**: multiplication by the ordinates. -/
noncomputable def gGen : HI ι →ₗ.[ℂ] HI ι := ⟨gDomain ord, gMap ord⟩

variable {ord}

theorem gGen_apply (f : (gGen ord).domain) (i : ι) : (gGen ord f : HI ι) i = (ord i : ℂ) * (f : HI ι) i := rfl

open Classical in
theorem gSingle_mem (i : ι) (c : ℂ) : lp.single 2 i c ∈ (gGen ord).domain := by
  show Memℓp (fun j => (ord j : ℂ) * (lp.single 2 i c : HI ι) j) 2
  have : (fun j => (ord j : ℂ) * (lp.single 2 i c : HI ι) j) = ⇑(lp.single 2 i ((ord i : ℂ) * c) : HI ι) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [this]
  exact lp.memℓp _

open Classical in
theorem gGen_single (i : ι) :
    (gGen ord ⟨lp.single 2 i 1, gSingle_mem i 1⟩ : HI ι) = (ord i : ℂ) • lp.single 2 i 1 := by
  apply lp.ext; funext j
  rw [gGen_apply, lp.coeFn_smul]
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

variable (ord) in
open Classical in
theorem gGen_dense : Dense ((gGen ord).domain : Set (HI ι)) := by
  intro f
  have hs := lp.hasSum_single (E := fun _ : ι => ℂ) (p := 2) ENNReal.ofNat_ne_top f
  refine mem_closure_of_tendsto hs (Eventually.of_forall fun F => ?_)
  exact Submodule.sum_mem _ fun i _ => gSingle_mem i (f i)

variable (ord) in
theorem gGen_symm : (gGen ord).IsFormalAdjoint (gGen ord) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  rw [gGen_apply, gGen_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

open Classical in
theorem gAdjoint_coord (y : (gGen ord)†.domain) (i : ι) :
    ((gGen ord)† y : HI ι) i = (ord i : ℂ) * (y : HI ι) i := by
  have h := adjoint_isFormalAdjoint (gGen_dense ord) y ⟨lp.single 2 i 1, gSingle_mem i 1⟩
  rw [gGen_single] at h
  simp only [lp.inner_single_right, inner_smul_right, RCLike.inner_apply, one_mul] at h
  have h2 := congrArg (starRingEnd ℂ) h
  simp only [Complex.conj_conj, map_mul, Complex.conj_ofReal] at h2
  rw [h2]

variable (ord) in
/-- **The generator is self-adjoint**: `A† = A`. -/
theorem gGen_isSelfAdjoint : IsSelfAdjoint (gGen ord) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle : gGen ord ≤ (gGen ord)† := (gGen_symm ord).le_adjoint (gGen_dense ord)
  have hdom : (gGen ord)†.domain ≤ (gGen ord).domain := by
    intro y hy
    show Memℓp (fun i => (ord i : ℂ) * (y : HI ι) i) 2
    have : (fun i => (ord i : ℂ) * (y : HI ι) i) = ⇑((gGen ord)† ⟨y, hy⟩ : HI ι) := by
      funext i; rw [gAdjoint_coord]
    rw [this]
    exact lp.memℓp _
  refine LinearPMap.ext (le_antisymm hdom (LinearPMap.domain_mono.monotone hle)) fun x hx hx' => ?_
  apply lp.ext; funext i
  rw [gAdjoint_coord, gGen_apply]

variable (ord) in
/-- `t` is an eigenvalue of the generator. -/
def GIsEigenvalue (t : ℝ) : Prop :=
  ∃ f : (gGen ord).domain, (f : HI ι) ≠ 0 ∧ (gGen ord f : HI ι) = (t : ℂ) • (f : HI ι)

/-- **The eigenvalues are exactly the ordinates.** -/
theorem gIsEigenvalue_iff (t : ℝ) : GIsEigenvalue ord t ↔ ∃ i, ord i = t := by
  classical
  constructor
  · rintro ⟨f, hf, hA⟩
    have : ∃ i, (f : HI ι) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (lp.ext (funext h))
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    have := congrArg (fun g : HI ι => g i) hA
    simp only [gGen_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at this
    exact Complex.ofReal_injective (mul_right_cancel₀ hi this)
  · rintro ⟨i, rfl⟩
    refine ⟨⟨lp.single 2 i 1, gSingle_mem i 1⟩, ?_, gGen_single i⟩
    intro h
    have := congrArg (fun g : HI ι => g i) h
    simp at this

/-! ## The unitary group -/

variable (ord) in
theorem memℓp_gFlow (u : ℝ) (f : HI ι) :
    Memℓp (fun i => Complex.exp (Complex.I * (u * ord i)) * (f : HI ι) i) 2 := by
  have hf := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num)] at hf ⊢
  refine hf.congr fun i => ?_
  rw [norm_mul, Complex.norm_exp]
  simp

variable (ord) in
/-- **`V_u = e^{iuA}`**: multiplication by `e^{iu·ord}`. -/
noncomputable def gFlow (u : ℝ) : HI ι →ₗᵢ[ℂ] HI ι where
  toFun f := ⟨fun i => Complex.exp (Complex.I * (u * ord i)) * (f : HI ι) i, memℓp_gFlow ord u f⟩
  map_add' f g := by
    apply lp.ext; funext i
    show Complex.exp (Complex.I * (u * ord i)) * ((f : HI ι) + (g : HI ι)) i =
      Complex.exp (Complex.I * (u * ord i)) * (f : HI ι) i + Complex.exp (Complex.I * (u * ord i)) * (g : HI ι) i
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply lp.ext; funext i
    simp [lp.coeFn_smul]; ring
  norm_map' f := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    refine tsum_congr fun i => ?_
    show ‖Complex.exp (Complex.I * (u * ord i)) * (f : HI ι) i‖ ^ _ = _
    rw [norm_mul, Complex.norm_exp]
    simp

theorem gFlow_apply (u : ℝ) (f : HI ι) (i : ι) :
    (gFlow ord u f : HI ι) i = Complex.exp (Complex.I * (u * ord i)) * (f : HI ι) i := rfl

theorem gFlow_zero (f : HI ι) : gFlow ord 0 f = f := by
  apply lp.ext; funext i
  simp [gFlow_apply]

theorem gFlow_add (u v : ℝ) (f : HI ι) : gFlow ord (u + v) f = gFlow ord u (gFlow ord v f) := by
  apply lp.ext; funext i
  simp only [gFlow_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem gSlope_le (u γ : ℝ) :
    ‖(u : ℂ)⁻¹ * (Complex.exp (Complex.I * (u * γ)) - 1) - Complex.I * γ‖ ≤ 2 * |γ| := by
  by_cases hu : u = 0
  · subst hu; simp; linarith [abs_nonneg γ]
  · have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * γ)
    push_cast at h1
    calc ‖(u : ℂ)⁻¹ * (Complex.exp (Complex.I * (u * γ)) - 1) - Complex.I * γ‖
        ≤ ‖(u : ℂ)⁻¹ * (Complex.exp (Complex.I * (u * γ)) - 1)‖ + ‖Complex.I * γ‖ := norm_sub_le _ _
      _ ≤ |u|⁻¹ * (|u| * |γ|) + |γ| := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          gcongr
          simpa [Real.norm_eq_abs, abs_mul] using h1
      _ = 2 * |γ| := by field_simp; ring

theorem gSlope_tendsto (γ : ℝ) :
    Tendsto (fun u : ℝ => (u : ℂ)⁻¹ * (Complex.exp (Complex.I * (u * γ)) - 1)) (𝓝[≠] 0) (𝓝 (Complex.I * γ)) := by
  have hd : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u * γ))) (Complex.I * γ) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((Complex.I * γ : ℂ))).cexp
    convert h using 1
    · funext u; simp; ring_nf
    · simp
  have := hd.tendsto_slope_zero
  simp only [zero_add] at this
  refine this.congr' (Eventually.of_forall fun u => ?_)
  simp [mul_comm]

/-- **`A` generates the flow**: for `f` in the domain, `u ↦ V_u f` has derivative `i A f` at `0`. -/
theorem hasDerivAt_gFlow (f : (gGen ord).domain) :
    HasDerivAt (fun u : ℝ => (gFlow ord u (f : HI ι) : HI ι)) (Complex.I • (gGen ord f : HI ι)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  set g : ℝ → HI ι := fun u => slope (fun u : ℝ => (gFlow ord u (f : HI ι) : HI ι)) 0 u -
    Complex.I • (gGen ord f : HI ι)
  have hcoord : ∀ u i, (g u : HI ι) i =
      ((u : ℂ)⁻¹ * (Complex.exp (Complex.I * (u * ord i)) - 1) - Complex.I * ord i) * (f : HI ι) i := by
    intro u i
    simp only [g, slope, sub_zero, vsub_eq_sub, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      gFlow_apply, gFlow_zero, gGen_apply]
    rw [show ((u⁻¹ : ℝ) • (Complex.exp (Complex.I * (u * ord i)) * (f : HI ι) i - (f : HI ι) i) : ℂ) =
      ((u : ℂ)⁻¹) * (Complex.exp (Complex.I * (u * ord i)) * (f : HI ι) i - (f : HI ι) i) by
        rw [Complex.real_smul]; push_cast; ring]
    simp only [smul_eq_mul]
    ring
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hdom : Summable fun i : ι => (2 * ‖(ord i : ℂ) * (f : HI ι) i‖) ^ 2 := by
    have hf := f.2
    change Memℓp (fun i => (ord i : ℂ) * (f : HI ι) i) 2 at hf
    rw [memℓp_gen_iff h2] at hf
    have : (fun i : ι => (2 * ‖(ord i : ℂ) * (f : HI ι) i‖) ^ 2) =
        fun i => 4 * ‖(ord i : ℂ) * (f : HI ι) i‖ ^ (2 : ENNReal).toReal := by
      funext i; norm_num; ring
    rw [this]
    exact hf.mul_left 4
  have hsq : Tendsto (fun u => ∑' i, ‖(g u : HI ι) i‖ ^ 2) (𝓝[≠] 0) (𝓝 (∑' i : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun i => ?_) (Eventually.of_forall fun u i => ?_)
    · simp_rw [hcoord]
      have := ((gSlope_tendsto (ord i)).sub_const (Complex.I * ord i)).mul_const ((f : HI ι) i)
      rw [sub_self, zero_mul] at this
      simpa using (this.norm.pow 2)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hcoord, norm_mul]
      have h1 := gSlope_le u (ord i)
      have h2' : ‖(u : ℂ)⁻¹ * (Complex.exp (Complex.I * (u * ord i)) - 1) - Complex.I * ord i‖ *
          ‖(f : HI ι) i‖ ≤ 2 * ‖(ord i : ℂ) * (f : HI ι) i‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg ((f : HI ι) i))]
      exact pow_le_pow_left₀ (by positivity) h2' 2
  rw [tsum_zero] at hsq
  have hnorm : Tendsto (fun u => ‖g u‖) (𝓝[≠] 0) (𝓝 0) := by
    have hn : ∀ u, ‖g u‖ = Real.sqrt (∑' i, ‖(g u : HI ι) i‖ ^ 2) := by
      intro u
      rw [lp.norm_eq_tsum_rpow h2]
      norm_num
      rw [Real.sqrt_eq_rpow]
    simp_rw [hn]
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at this
    exact this
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have := hg.add_const (Complex.I • (gGen ord f : HI ι))
  simp only [g, sub_add_cancel, zero_add] at this
  exact this

end RH.SyntheticRR.Generic
