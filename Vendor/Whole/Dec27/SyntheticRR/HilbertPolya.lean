import Vendor.Whole.Dec27.SyntheticRR.HeckeFlow

/-!
# The Hilbert–Pólya operator of OpenAI's `H¹`: the generator of Frobenius on `ℓ²` over the zeros (2026-12-27)

Tom, 2026-12-27: "Build the operator", "Construct the generator on ℓ² over the zeros and prove it self-adjoint".

**The space.** `ℓ²(Z, ℂ)`, `Z` the nontrivial zeros of `ζ` (OpenAI's `Spectral.zeros`). A smooth compactly supported pulse
`p` goes to `U p = (√m_ρ P(ρ))_ρ`, `P` OpenAI's transform (`h1Vec`); `‖U p‖² = Σ_ρ m_ρ |P(ρ)|² = 2 ℓ H¹` for the seam
carrying `p` (`norm_h1Vec_sq`, `two_len_eq_norm_sq`).

**The operator.** `A`, multiplication by the ordinate `γ_ρ = Im ρ`, on the domain of the `f` with `(γ_ρ f_ρ) ∈ ℓ²`
(`generator`, a `LinearPMap`). Its domain is dense (`generator_dense`), it is symmetric (`generator_symm`), and it is
self-adjoint in Mathlib's sense, `A† = A` (**`generator_isSelfAdjoint`**): testing `A† y` against the unit vectors at the
zeros forces `(A† y)_ρ = γ_ρ y_ρ`, so `y` is in the domain. Its eigenvalues are exactly the ordinates
(**`isEigenvalue_iff`**), each with the unit vector at the zero as eigenvector (`generator_single`).

**It generates Frobenius.** `V_u`, multiplication by `e^{iuγ}`, is a unitary group (`flowOp`, `flowOp_add`, `flowOp_zero`),
and for every `f` in the domain `u ↦ V_u f` has derivative `i A f` at `0` in `ℓ²` (**`hasDerivAt_flowOp`**, by Tannery's
theorem): `V_u = e^{iuA}`. Given RH, the Frobenius flow on pulses `Φ_u p = e^{−u/2} p(· − u)` is `V_u` on `U`
(**`h1Vec_flow`**), and the nontrivial zeros of `ζ` are exactly `½ + iλ` for the eigenvalues `λ` of `A`
(**`zeros_iff_eigenvalue`**). Outright with OpenAI's cohomology: `zeros_iff_eigenvalue_sac`, `h1Vec_flow_sac`.

**What carries the weight.** `A` is self-adjoint on `ℓ²(Z)` for any set of complex numbers, since `Im ρ` is real; what needs
the line is that `A` generates Frobenius on `H¹` (off the line `Φ_u` multiplies `P(ρ)` by `e^{(ρ−½)u}`, not a phase), and
then that `ρ = ½ + i γ_ρ`. The converse, unitarity of the flow forcing the line, is
`riemannHypothesis_of_flowInvariant`. A multiple zero enters as the weight `√m_ρ`, not as a Jordan block, unlike
Laugesen's operator (`Vendor/Whole/Dec25/ZetaDirac`, joins §32).
-/

open MeasureTheory Filter Topology CategoryTheory CategoryTheory.Limits
open scoped ContDiff lp ComplexConjugate
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open LinearPMap

namespace RH.SyntheticRR

attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

/-- The Hilbert space `ℓ²` over the nontrivial zeros of `ζ`. -/
noncomputable abbrev HZ := ℓ²(Spectral.zeros, ℂ)

/-- The ordinate `γ = Im ρ` of a zero. -/
noncomputable def ordinate (z : Spectral.zeros) : ℝ := (z : ℂ).im

/-! ## The generator -/

/-- The domain of the generator: `f` with `(γ_ρ f_ρ)_ρ ∈ ℓ²`. -/
noncomputable def genDomain : Submodule ℂ HZ where
  carrier := {f | Memℓp (fun z => (ordinate z : ℂ) * (f : HZ) z) 2}
  zero_mem' := by
    show Memℓp (fun z => (ordinate z : ℂ) * (0 : HZ) z) 2
    simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact zero_memℓp
  add_mem' {f g} hf hg := by
    show Memℓp (fun z => (ordinate z : ℂ) * (f + g : HZ) z) 2
    have : (fun z => (ordinate z : ℂ) * (f + g : HZ) z) =
        (fun z => (ordinate z : ℂ) * (f : HZ) z) + (fun z => (ordinate z : ℂ) * (g : HZ) z) := by
      funext z; simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    rw [this]
    exact hf.add hg
  smul_mem' c f hf := by
    show Memℓp (fun z => (ordinate z : ℂ) * (c • f : HZ) z) 2
    have : (fun z => (ordinate z : ℂ) * (c • f : HZ) z) = c • (fun z => (ordinate z : ℂ) * (f : HZ) z) := by
      funext z; simp [lp.coeFn_smul]; ring
    rw [this]
    exact hf.const_smul c

/-- Multiplication by the ordinates, on its domain. -/
noncomputable def genMap : genDomain →ₗ[ℂ] HZ where
  toFun f := ⟨fun z => (ordinate z : ℂ) * (f : HZ) z, f.2⟩
  map_add' f g := by
    apply lp.ext; funext z
    show (ordinate z : ℂ) * ((f : HZ) + (g : HZ)) z = (ordinate z : ℂ) * (f : HZ) z + (ordinate z : ℂ) * (g : HZ) z
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply lp.ext; funext z
    simp [lp.coeFn_smul]; ring

/-- **The Hilbert–Pólya operator**: multiplication by the ordinates of the zeros, an unbounded operator on `ℓ²(Z)`. -/
noncomputable def generator : HZ →ₗ.[ℂ] HZ := ⟨genDomain, genMap⟩

theorem generator_apply (f : generator.domain) (z : Spectral.zeros) :
    (generator f : HZ) z = (ordinate z : ℂ) * (f : HZ) z := rfl

theorem single_mem_domain (z : Spectral.zeros) (c : ℂ) : lp.single 2 z c ∈ generator.domain := by
  show Memℓp (fun w => (ordinate w : ℂ) * (lp.single 2 z c : HZ) w) 2
  have : (fun w => (ordinate w : ℂ) * (lp.single 2 z c : HZ) w) = ⇑(lp.single 2 z ((ordinate z : ℂ) * c) : HZ) := by
    funext w
    by_cases h : w = z
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [this]
  exact (lp.single 2 z ((ordinate z : ℂ) * c) : HZ).2

/-- **The unit vector at a zero is an eigenvector**, with eigenvalue its ordinate. -/
theorem generator_single (z : Spectral.zeros) :
    (generator ⟨lp.single 2 z 1, single_mem_domain z 1⟩ : HZ) = (ordinate z : ℂ) • lp.single 2 z 1 := by
  apply lp.ext; funext w
  rw [generator_apply, lp.coeFn_smul]
  by_cases h : w = z
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- **The domain is dense**: it holds every finite sum of unit vectors. -/
theorem generator_dense : Dense (generator.domain : Set HZ) := by
  intro f
  have hs := lp.hasSum_single (E := fun _ : Spectral.zeros => ℂ) (p := 2) ENNReal.ofNat_ne_top f
  refine mem_closure_of_tendsto hs (Eventually.of_forall fun F => ?_)
  exact Submodule.sum_mem _ fun z _ => single_mem_domain z (f z)

/-- **The generator is symmetric**: `⟪A x, y⟫ = ⟪x, A y⟫`, since the ordinates are real. -/
theorem generator_symm : generator.IsFormalAdjoint generator := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext z
  rw [generator_apply, generator_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The coordinates of the adjoint: `(A† y)_ρ = γ_ρ y_ρ`. -/
theorem adjoint_apply_coord (y : generator†.domain) (z : Spectral.zeros) :
    (generator† y : HZ) z = (ordinate z : ℂ) * (y : HZ) z := by
  have h := adjoint_isFormalAdjoint generator_dense y ⟨lp.single 2 z 1, single_mem_domain z 1⟩
  rw [generator_single] at h
  simp only [lp.inner_single_right, inner_smul_right, RCLike.inner_apply, one_mul] at h
  have h2 := congrArg (starRingEnd ℂ) h
  simp only [Complex.conj_conj, map_mul, Complex.conj_ofReal] at h2
  rw [h2]

/-- **The Hilbert–Pólya operator is self-adjoint**: `A† = A` on `ℓ²(Z)`. -/
theorem generator_isSelfAdjoint : IsSelfAdjoint generator := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle : generator ≤ generator† := generator_symm.le_adjoint generator_dense
  have hdom : generator†.domain ≤ generator.domain := by
    intro y hy
    show Memℓp (fun z => (ordinate z : ℂ) * (y : HZ) z) 2
    have : (fun z => (ordinate z : ℂ) * (y : HZ) z) = ⇑(generator† ⟨y, hy⟩ : HZ) := by
      funext z; rw [adjoint_apply_coord]
    rw [this]
    exact lp.memℓp _
  refine LinearPMap.ext (le_antisymm hdom (LinearPMap.domain_mono.monotone hle)) fun x hx hx' => ?_
  apply lp.ext; funext z
  rw [adjoint_apply_coord, generator_apply]

/-- `λ` is an eigenvalue of the generator. -/
def IsEigenvalue (t : ℝ) : Prop :=
  ∃ f : generator.domain, (f : HZ) ≠ 0 ∧ (generator f : HZ) = (t : ℂ) • (f : HZ)

/-- **The eigenvalues are exactly the ordinates of the zeros.** -/
theorem isEigenvalue_iff (t : ℝ) : IsEigenvalue t ↔ ∃ z : Spectral.zeros, ordinate z = t := by
  constructor
  · rintro ⟨f, hf, hA⟩
    have : ∃ z, (f : HZ) z ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (lp.ext (funext h))
    obtain ⟨z, hz⟩ := this
    refine ⟨z, ?_⟩
    have := congrArg (fun g : HZ => g z) hA
    simp only [generator_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at this
    exact Complex.ofReal_injective (mul_right_cancel₀ hz this)
  · rintro ⟨z, rfl⟩
    refine ⟨⟨lp.single 2 z 1, single_mem_domain z 1⟩, ?_, generator_single z⟩
    intro h
    have := congrArg (fun g : HZ => g z) h
    simp at this

/-- **Hilbert–Pólya.** Given RH, the nontrivial zeros of `ζ` are exactly `½ + iλ` for the eigenvalues `λ` of the
self-adjoint generator. -/
theorem zeros_iff_eigenvalue (hRH : _root_.RiemannHypothesis) (s : ℂ) :
    s ∈ Spectral.zeros ↔ ∃ t : ℝ, IsEigenvalue t ∧ s = 1 / 2 + t * Complex.I := by
  constructor
  · intro hs
    refine ⟨s.im, (isEigenvalue_iff _).mpr ⟨⟨s, hs⟩, rfl⟩, ?_⟩
    have hre := hRH s hs.1 hs.2.1 hs.2.2
    apply Complex.ext <;> simp [hre]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨z, hz⟩ := (isEigenvalue_iff t).mp ht
    have hre := hRH z z.2.1 z.2.2.1 z.2.2.2
    have : (z : ℂ) = 1 / 2 + t * Complex.I := by
      apply Complex.ext <;> simp [hre, ← hz, ordinate]
    rw [← this]
    exact z.2

/-! ## The unitary group it generates -/

theorem memℓp_flow (u : ℝ) (f : HZ) :
    Memℓp (fun z => Complex.exp (Complex.I * (u * ordinate z)) * f z) 2 := by
  have hf := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num)] at hf ⊢
  refine hf.congr fun z => ?_
  rw [norm_mul, Complex.norm_exp]
  simp

/-- **The unitary group `V_u = e^{iuA}`**: multiplication by `e^{iuγ}`. -/
noncomputable def flowOp (u : ℝ) : HZ →ₗᵢ[ℂ] HZ where
  toFun f := ⟨fun z => Complex.exp (Complex.I * (u * ordinate z)) * f z, memℓp_flow u f⟩
  map_add' f g := by
    apply lp.ext; funext z
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply lp.ext; funext z
    simp [lp.coeFn_smul]; ring
  norm_map' f := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    refine tsum_congr fun z => ?_
    show ‖Complex.exp (Complex.I * (u * ordinate z)) * f z‖ ^ _ = _
    rw [norm_mul, Complex.norm_exp]
    simp

theorem flowOp_apply (u : ℝ) (f : HZ) (z : Spectral.zeros) :
    (flowOp u f : HZ) z = Complex.exp (Complex.I * (u * ordinate z)) * f z := rfl

theorem flowOp_zero (f : HZ) : flowOp 0 f = f := by
  apply lp.ext; funext z
  simp [flowOp_apply]

theorem flowOp_add (u v : ℝ) (f : HZ) : flowOp (u + v) f = flowOp u (flowOp v f) := by
  apply lp.ext; funext z
  simp only [flowOp_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Each unit vector is an eigenvector of the flow, with eigenvalue `e^{iuγ}`. -/
theorem flowOp_single (u : ℝ) (z : Spectral.zeros) :
    flowOp u (lp.single 2 z 1) = Complex.exp (Complex.I * (u * ordinate z)) • lp.single 2 z 1 := by
  apply lp.ext; funext w
  rw [flowOp_apply, lp.coeFn_smul]
  by_cases h : w = z
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The coordinate estimate behind the derivative: `|(e^{iuγ} − 1)/u − iγ| ≤ 2|γ|`. -/
theorem slope_coord_le (u γ : ℝ) :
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

/-- The coordinate limit: `(e^{iuγ} − 1)/u → iγ`. -/
theorem slope_coord_tendsto (γ : ℝ) :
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

/-- **`A` generates the flow**: for `f` in the domain, `u ↦ V_u f` has derivative `i A f` at `0` in `ℓ²(Z)`. By
Tannery's theorem on `Σ_ρ |(e^{iuγ} − 1)/u − iγ|² |f_ρ|²`, dominated by `4 |γ f_ρ|²`. -/
theorem hasDerivAt_flowOp (f : generator.domain) :
    HasDerivAt (fun u : ℝ => (flowOp u (f : HZ) : HZ)) (Complex.I • (generator f : HZ)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  set g : ℝ → HZ := fun u => slope (fun u : ℝ => (flowOp u (f : HZ) : HZ)) 0 u - Complex.I • (generator f : HZ)
  have hcoord : ∀ u z, (g u : HZ) z =
      ((u : ℂ)⁻¹ * (Complex.exp (Complex.I * (u * ordinate z)) - 1) - Complex.I * ordinate z) * (f : HZ) z := by
    intro u z
    simp only [g, slope, sub_zero, vsub_eq_sub, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      flowOp_apply, flowOp_zero, generator_apply]
    rw [show ((u⁻¹ : ℝ) • (Complex.exp (Complex.I * (u * ordinate z)) * (f : HZ) z - (f : HZ) z) : ℂ) =
      ((u : ℂ)⁻¹) * (Complex.exp (Complex.I * (u * ordinate z)) * (f : HZ) z - (f : HZ) z) by
        rw [Complex.real_smul]; push_cast; ring]
    simp only [smul_eq_mul]
    ring
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hdom : Summable fun z : Spectral.zeros => (2 * ‖(ordinate z : ℂ) * (f : HZ) z‖) ^ 2 := by
    have hf := f.2
    change Memℓp (fun z => (ordinate z : ℂ) * (f : HZ) z) 2 at hf
    rw [memℓp_gen_iff h2] at hf
    have : (fun z : Spectral.zeros => (2 * ‖(ordinate z : ℂ) * (f : HZ) z‖) ^ 2) =
        fun z => 4 * ‖(ordinate z : ℂ) * (f : HZ) z‖ ^ (2 : ENNReal).toReal := by
      funext z; norm_num; ring
    rw [this]
    exact hf.mul_left 4
  have hsq : Tendsto (fun u => ∑' z, ‖(g u : HZ) z‖ ^ 2) (𝓝[≠] 0) (𝓝 (∑' z : Spectral.zeros, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun z => ?_) (Eventually.of_forall fun u z => ?_)
    · simp_rw [hcoord]
      have := ((slope_coord_tendsto (ordinate z)).sub_const (Complex.I * ordinate z)).mul_const ((f : HZ) z)
      rw [sub_self, zero_mul] at this
      simpa using (this.norm.pow 2)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hcoord, norm_mul]
      have h1 := slope_coord_le u (ordinate z)
      have h2 : ‖(u : ℂ)⁻¹ * (Complex.exp (Complex.I * (u * ordinate z)) - 1) - Complex.I * ordinate z‖ *
          ‖(f : HZ) z‖ ≤ 2 * ‖(ordinate z : ℂ) * (f : HZ) z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg ((f : HZ) z))]
      exact pow_le_pow_left₀ (by positivity) h2 2
  rw [tsum_zero] at hsq
  have hnorm : Tendsto (fun u => ‖g u‖) (𝓝[≠] 0) (𝓝 0) := by
    have hn : ∀ u, ‖g u‖ = Real.sqrt (∑' z, ‖(g u : HZ) z‖ ^ 2) := by
      intro u
      rw [lp.norm_eq_tsum_rpow h2]
      norm_num
      rw [Real.sqrt_eq_rpow]
    simp_rw [hn]
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at this
    exact this
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have := hg.add_const (Complex.I • (generator f : HZ))
  simp only [g, sub_add_cancel, zero_add] at this
  exact this

/-! ## The pulses in `ℓ²(Z)`, and the flow on them -/

/-- **The `H¹` coordinates of a pulse**: `(√m_ρ P(ρ))_ρ ∈ ℓ²(Z)`. -/
noncomputable def h1Vec (p : ℝ → ℝ)
    (hs : Summable fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2) : HZ :=
  ⟨fun z => (Real.sqrt (Spectral.multiplicity z) : ℂ) * Spectral.laplace p z, by
    show Memℓp (fun z : Spectral.zeros => (Real.sqrt (Spectral.multiplicity z) : ℂ) * Spectral.laplace p z) 2
    rw [memℓp_gen_iff (by norm_num)]
    refine hs.congr fun z => ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]⟩

theorem h1Vec_apply (p : ℝ → ℝ) (hs) (z : Spectral.zeros) :
    (h1Vec p hs : HZ) z = (Real.sqrt (Spectral.multiplicity z) : ℂ) * Spectral.laplace p z := rfl

/-- `‖U p‖² = Σ_ρ m_ρ |P(ρ)|²`. -/
theorem norm_h1Vec_sq (p : ℝ → ℝ) (hs) :
    ‖h1Vec p hs‖ ^ 2 = ∑' z : Spectral.zeros, (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have := lp.norm_rpow_eq_tsum h2 (h1Vec p hs)
  norm_num at this
  rw [this]
  refine tsum_congr fun z => ?_
  rw [h1Vec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Under RH the flow keeps a pulse's zero sum summable. -/
theorem summable_flow (hRH : _root_.RiemannHypothesis) (p : ℝ → ℝ) (u : ℝ)
    (hs : Summable fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2) :
    Summable fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace (flow u p) z‖ ^ 2 := by
  refine hs.congr fun z => ?_
  rw [norm_laplace_flow_on_line u p (hRH z z.2.1 z.2.2.1 z.2.2.2)]

/-- **Frobenius on pulses is `e^{iuA}` on `ℓ²(Z)`**, given RH: `U(Φ_u p) = V_u (U p)`. -/
theorem h1Vec_flow (hRH : _root_.RiemannHypothesis) (p : ℝ → ℝ) (u : ℝ)
    (hs : Summable fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2) :
    h1Vec (flow u p) (summable_flow hRH p u hs) = flowOp u (h1Vec p hs) := by
  apply lp.ext; funext z
  rw [h1Vec_apply, flowOp_apply, h1Vec_apply, laplace_flow_on_line u p (hRH z z.2.1 z.2.2.1 z.2.2.2)]
  simp only [ordinate]
  ring

/-- **The norm in `ℓ²(Z)` is twice the length of OpenAI's `H¹`.** -/
theorem two_len_eq_norm_sq {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C] {R : Cohomology C} (hZ : Spectral.Zeta w R) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpc : HasCompactSupport p) :
    ∃ (s : Seam) (hs : Summable fun z : Spectral.zeros =>
        (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2),
      Spectral.Carries p s ∧ ∀ A B : Pole, w.width A = Spectral.p0 p →
        2 * len (R.H (pair A B (-s)) 1) = ‖h1Vec p hs‖ ^ 2 := by
  obtain ⟨-, -, -, s, hcs, c, hc, hAB⟩ := hZ.intro_formula p hp hpc
  refine ⟨s, hc.summable, hcs, fun A B hA => ?_⟩
  rw [((hAB A B).2 hA).1, norm_h1Vec_sq, hc.tsum_eq]
  ring

/-! ## Outright -/

/-- **Hilbert–Pólya, outright**: the nontrivial zeros of `ζ` are `½ + iλ` for the eigenvalues `λ` of the self-adjoint
generator of Frobenius on `ℓ²(Z)`. -/
theorem zeros_iff_eigenvalue_sac (s : ℂ) :
    s ∈ Spectral.zeros ↔ ∃ t : ℝ, IsEigenvalue t ∧ s = 1 / 2 + t * Complex.I :=
  zeros_iff_eigenvalue riemannHypothesis_sac s

/-- **Frobenius on pulses is `e^{iuA}`, outright.** -/
theorem h1Vec_flow_sac (p : ℝ → ℝ) (u : ℝ)
    (hs : Summable fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2) :
    h1Vec (flow u p) (summable_flow riemannHypothesis_sac p u hs) = flowOp u (h1Vec p hs) :=
  h1Vec_flow riemannHypothesis_sac p u hs

end RH.SyntheticRR
