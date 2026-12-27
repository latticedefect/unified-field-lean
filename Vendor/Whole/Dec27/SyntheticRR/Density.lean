import Vendor.Whole.Dec27.SyntheticRR.HilbertPolya
import Vendor.P2M.Theorems.Thm_ConnesRZ_coefficient_energy_localization
import Vendor.P2M.Definitions.Def_Zeta23_ZetaReflect

/-!
# `ℓ²` over the zeros is the completion of OpenAI's `H¹`: both densities (2026-12-27)

Tom, 2026-12-27, on the two ways to make the pulses' vectors dense ("that needs complex pulses or the pairing of each zero
with its conjugate"): "do both".

A smooth compactly supported pulse `p` goes to `U p = (√m_ρ P(ρ))_ρ ∈ ℓ²(Z)` (`h1Vec`), `‖U p‖² = 2 ℓ H¹`
(`two_len_eq_norm_sq`). `pulseVecs` is the set of these vectors.

**Complex pulses.** The `ℂ`-span of the pulses' vectors is dense in `ℓ²(Z)` (**`h1Span_dense`**, outright
`h1Span_dense_sac`). From the tree's `ConnesRZ.coefficient_energy_localization` (for a finite set of zeros, prescribed values
of Connes's transform there and energy below `ε` elsewhere, with a complex test function): a complex test `g = g₁ + i g₂`
with `ĝ(ρ₀) = c/√m₀` and off-energy `< ε²` gives the vector `U(e^{−t/2} g₁) + i U(e^{−t/2} g₂)` within `ε` of
`c δ_{ρ₀}` (`single_mem_closure`), so every unit vector is in the closure, hence everything is.

**Real pulses, with the pairing.** Zeros come in conjugate pairs of equal order (`conj_mem_zeros`, `multiplicity_zconj`, on
Mathlib's `riemannZeta_conj` and `Zeta23.analyticOrderAt_zeta_conj`). `J f (ρ) = conj f(ρ̄)` is a conjugate-linear
isometric involution (`Jop`, `norm_Jop`, `Jop_Jop`), and a real pulse's vector is fixed by it, `P(ρ̄) = conj P(ρ)`
(`Jop_h1Vec`). The `ℝ`-span of the real pulses' vectors is dense in the fixed space of `J`, the conjugate-paired subspace
(**`realSpan_closure`**, outright `realSpan_closure_sac`): the projection `R = (1 + J)/2` has norm at most one, fixes the
paired subspace and sends the `ℂ`-span into the `ℝ`-span (`R_mem_realSpan`), so the complex density passes down.

So `ℓ²(Z)` is the completion of the complexified `H¹`, and its conjugate-paired real form is the completion of `H¹` of the
real pulses; the generator `A` of `HilbertPolya.lean` is the Hilbert–Pólya operator on exactly that space.
-/

open MeasureTheory Filter Topology CategoryTheory CategoryTheory.Limits
open scoped ContDiff lp ComplexConjugate
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.Plans.FillM3M7

namespace RH.SyntheticRR

attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

/-! ## The pulses' vectors and their span -/

/-- The vectors `U p` of the smooth compactly supported pulses. -/
def pulseVecs : Set HZ :=
  {v | ∃ (p : ℝ → ℝ) (hs : Summable fun z : Spectral.zeros =>
      (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2),
    ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ v = h1Vec p hs}

/-- Their `ℂ`-span: the complexified `H¹`. -/
noncomputable def h1Span : Submodule ℂ HZ := Submodule.span ℂ pulseVecs

theorem summable_of_zeta {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) :
    Summable fun z : Spectral.zeros => (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace p z‖ ^ 2 := by
  obtain ⟨-, -, -, s, -, c, hc, -⟩ := hZ.intro_formula p hp hpc
  exact hc.summable

theorem seamOf_contDiff' {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (seamOf h) :=
  (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2)).mul hh

theorem seamOf_hasCompactSupport' {h : ℝ → ℝ} (hh : HasCompactSupport h) : HasCompactSupport (seamOf h) :=
  hh.mul_left

/-- Connes's transform of a complex test function, split into its real and imaginary parts. -/
theorem mellinHat_re_im {g : ℝ → ℂ} (hg : ConnesRZ.IsTest g) (z : ℂ) :
    ConnesRZ.mellinHat g z = ConnesRZ.mellinHat (ofR fun t => (g t).re) z +
      Complex.I * ConnesRZ.mellinHat (ofR fun t => (g t).im) z := by
  have hc := hg.1.continuous
  have hre : HasCompactSupport (fun t => (g t).re) := hg.2.comp_left Complex.zero_re
  have him : HasCompactSupport (fun t => (g t).im) := hg.2.comp_left Complex.zero_im
  unfold ConnesRZ.mellinHat ofR
  rw [← integral_const_mul, ← integral_add]
  · congr 1
    funext t
    conv_lhs => rw [← Complex.re_add_im (g t)]
    ring
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) ((hre.comp_left Complex.ofReal_zero).mul_right)
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (((him.comp_left Complex.ofReal_zero).mul_right).mul_left)

/-- **Every unit vector is a limit of the complexified pulses' vectors.** -/
theorem single_mem_closure {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) (z₀ : Spectral.zeros) (c : ℂ) :
    lp.single 2 z₀ c ∈ closure (h1Span : Set HZ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set e := zerosEquiv hZ
  have hm : (0 : ℝ) < Spectral.multiplicity z₀ := by exact_mod_cast multiplicity_pos z₀
  set r := Real.sqrt (Spectral.multiplicity z₀) with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  obtain ⟨g, hg, hval, -, hlt⟩ := ConnesRZ.coefficient_energy_localization {e z₀} (fun _ => c / r) (ε ^ 2)
    (by positivity)
  set g₁ : ℝ → ℝ := fun t => (g t).re
  set g₂ : ℝ → ℝ := fun t => (g t).im
  have hg₁ : ContDiff ℝ ∞ g₁ := Complex.reCLM.contDiff.comp hg.1
  have hg₂ : ContDiff ℝ ∞ g₂ := Complex.imCLM.contDiff.comp hg.1
  have hg₁c : HasCompactSupport g₁ := hg.2.comp_left Complex.zero_re
  have hg₂c : HasCompactSupport g₂ := hg.2.comp_left Complex.zero_im
  have hs₁ := summable_of_zeta hZ (seamOf_contDiff' hg₁) (seamOf_hasCompactSupport' hg₁c)
  have hs₂ := summable_of_zeta hZ (seamOf_contDiff' hg₂) (seamOf_hasCompactSupport' hg₂c)
  set b : HZ := h1Vec (seamOf g₁) hs₁ + Complex.I • h1Vec (seamOf g₂) hs₂
  have hb : b ∈ h1Span := by
    refine Submodule.add_mem _ (Submodule.subset_span ⟨_, hs₁, seamOf_contDiff' hg₁, seamOf_hasCompactSupport' hg₁c,
      rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs₂, seamOf_contDiff' hg₂,
      seamOf_hasCompactSupport' hg₂c, rfl⟩))
  have hbz : ∀ z : Spectral.zeros, (b : HZ) z =
      (Real.sqrt (Spectral.multiplicity z) : ℂ) * ConnesRZ.mellinHat g z := by
    intro z
    simp only [b, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1Vec_apply,
      laplace_seamOf]
    rw [mellinHat_re_im hg]
    ring
  refine ⟨b, hb, ?_⟩
  rw [dist_eq_norm]
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hsq : ‖lp.single 2 z₀ c - b‖ ^ 2 = ∑' ρ : {s : ℂ // ConnesRZ.IsCriticalZero s},
      if ρ ∈ ({e z₀} : Finset _) then 0 else (ConnesRZ.zeroMult ρ.1 : ℝ) * ‖ConnesRZ.mellinHat g ρ.1‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum h2 (lp.single 2 z₀ c - b)
    norm_num at this
    rw [this, ← e.tsum_eq]
    refine tsum_congr fun z => ?_
    rw [hbz]
    by_cases hz : z = z₀
    · subst hz
      have hv := hval (e z) (Finset.mem_singleton_self _)
      have hez : ((e z).1 : ℂ) = z := rfl
      rw [hez] at hv
      rw [if_pos (Finset.mem_singleton_self _), Pi.single_eq_same, hv, ← hr]
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
      rw [mul_div_assoc', mul_div_cancel_left₀ c hrC, sub_self, norm_zero]
      norm_num
    · have hne : e z ∉ ({e z₀} : Finset _) := by
        rw [Finset.mem_singleton]; exact fun h => hz (e.injective h)
      rw [if_neg hne, Pi.single_eq_of_ne hz, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rfl
  have hlt2 : ‖lp.single 2 z₀ c - b‖ ^ 2 < ε ^ 2 := by rw [hsq]; exact hlt
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt2

/-- A submodule of `ℓ²(Z)` whose closure holds every unit vector is dense. -/
theorem dense_of_singles (W : Submodule ℂ HZ) (h : ∀ z c, lp.single 2 z c ∈ closure (W : Set HZ)) :
    Dense (W : Set HZ) := by
  intro f
  have hs := lp.hasSum_single (E := fun _ : Spectral.zeros => ℂ) (p := 2) ENNReal.ofNat_ne_top f
  have hmem : ∀ F : Finset Spectral.zeros, ∑ z ∈ F, lp.single 2 z (f z) ∈ W.topologicalClosure :=
    fun F => Submodule.sum_mem _ fun z _ => h z (f z)
  have := mem_closure_of_tendsto hs (Eventually.of_forall hmem)
  rwa [W.isClosed_topologicalClosure.closure_eq] at this

/-- **The complexified `H¹` is dense in `ℓ²(Z)`.** -/
theorem h1Span_dense {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) : Dense (h1Span : Set HZ) :=
  dense_of_singles _ (single_mem_closure hZ)

/-- **Outright**: `ℓ²` over the zeros is the completion of the complexified `H¹` of OpenAI's cohomology. -/
theorem h1Span_dense_sac : Dense (h1Span : Set HZ) := by
  obtain ⟨w, A, i1, i2, R, -, hZ⟩ := exists_cohomology
  exact h1Span_dense hZ

/-! ## The conjugate pairing -/

theorem conj_mem_zeros {s : ℂ} (hs : s ∈ Spectral.zeros) : conj s ∈ Spectral.zeros := by
  obtain ⟨h0, htriv, h1⟩ := hs
  refine ⟨by rw [riemannZeta_conj, h0, map_zero], ?_, ?_⟩
  · rintro ⟨n, hn⟩
    apply htriv
    refine ⟨n, ?_⟩
    have := congrArg (starRingEnd ℂ) hn
    simpa [map_ofNat] using this
  · intro h
    apply h1
    have := congrArg (starRingEnd ℂ) h
    simpa using this

/-- The conjugate zero. -/
noncomputable def zconj (z : Spectral.zeros) : Spectral.zeros := ⟨conj (z : ℂ), conj_mem_zeros z.2⟩

theorem zconj_zconj (z : Spectral.zeros) : zconj (zconj z) = z := Subtype.ext (Complex.conj_conj _)

/-- Conjugation of the zeros, as a bijection. -/
noncomputable def zconjEquiv : Spectral.zeros ≃ Spectral.zeros := ⟨zconj, zconj, zconj_zconj, zconj_zconj⟩

/-- **A zero and its conjugate have the same order** (`Zeta23.analyticOrderAt_zeta_conj`). -/
theorem multiplicity_zconj (z : Spectral.zeros) : Spectral.multiplicity (zconj z) = Spectral.multiplicity z := by
  unfold Spectral.multiplicity analyticOrderNatAt
  simp only [zconj]
  rw [Zeta23.analyticOrderAt_zeta_conj z.2.2.2]

/-- For a real pulse, `P(ρ̄) = conj P(ρ)`. -/
theorem laplace_conj (p : ℝ → ℝ) (z : ℂ) : Spectral.laplace p (conj z) = conj (Spectral.laplace p z) := by
  unfold Spectral.laplace
  rw [← integral_conj]
  congr 1
  funext t
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem memℓp_J (f : HZ) : Memℓp (fun z => conj ((f : HZ) (zconj z))) 2 := by
  have hf := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num)] at hf ⊢
  have := (zconjEquiv.summable_iff).mpr hf
  refine this.congr fun z => ?_
  simp [zconjEquiv, Function.comp_apply]

/-- **The pairing `J f (ρ) = conj f(ρ̄)`.** -/
noncomputable def Jop (f : HZ) : HZ := ⟨fun z => conj ((f : HZ) (zconj z)), memℓp_J f⟩

theorem Jop_apply (f : HZ) (z : Spectral.zeros) : (Jop f : HZ) z = conj ((f : HZ) (zconj z)) := rfl

theorem Jop_Jop (f : HZ) : Jop (Jop f) = f := by
  apply lp.ext; funext z
  rw [Jop_apply, Jop_apply, zconj_zconj, Complex.conj_conj]

theorem Jop_add (f g : HZ) : Jop (f + g) = Jop f + Jop g := by
  apply lp.ext; funext z
  simp only [Jop_apply, lp.coeFn_add, Pi.add_apply, map_add]

theorem Jop_sub (f g : HZ) : Jop (f - g) = Jop f - Jop g := by
  apply lp.ext; funext z
  simp only [Jop_apply, lp.coeFn_sub, Pi.sub_apply, map_sub]

theorem Jop_smul (c : ℂ) (f : HZ) : Jop (c • f) = conj c • Jop f := by
  apply lp.ext; funext z
  simp only [Jop_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]

theorem norm_Jop (f : HZ) : ‖Jop f‖ = ‖f‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1
  rw [← zconjEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  show ‖conj ((f : HZ) (zconj (zconj z)))‖ ^ _ = _
  rw [zconj_zconj, Complex.norm_conj]

theorem continuous_Jop : Continuous Jop := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← Jop_sub, norm_Jop]
  simp

/-- **A real pulse's vector is fixed by the pairing.** -/
theorem Jop_h1Vec (p : ℝ → ℝ) (hs) : Jop (h1Vec p hs) = h1Vec p hs := by
  apply lp.ext; funext z
  rw [Jop_apply, h1Vec_apply, h1Vec_apply, multiplicity_zconj, map_mul, Complex.conj_ofReal]
  show (Real.sqrt (Spectral.multiplicity z) : ℂ) * conj (Spectral.laplace p (conj (z : ℂ))) = _
  rw [laplace_conj, Complex.conj_conj]

/-- `γ_{ρ̄} = −γ_ρ`. -/
theorem ordinate_zconj (z : Spectral.zeros) : ordinate (zconj z) = -ordinate z := by
  simp [ordinate, zconj]

/-- **The Frobenius flow commutes with the pairing**, so it preserves the real form: on each conjugate pair it is a
rotation. -/
theorem flowOp_Jop (u : ℝ) (f : HZ) : flowOp u (Jop f) = Jop (flowOp u f) := by
  apply lp.ext; funext z
  rw [flowOp_apply, Jop_apply, Jop_apply, flowOp_apply, map_mul, ordinate_zconj, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The conjugate-paired subspace: the fixed vectors of `J`. -/
def pairedSet : Set HZ := {f | Jop f = f}

theorem isClosed_pairedSet : IsClosed pairedSet := isClosed_eq continuous_Jop continuous_id

/-- The real span of the real pulses' vectors. -/
noncomputable def realSpan : Submodule ℝ HZ := Submodule.span ℝ pulseVecs

theorem real_smul_eq (r : ℝ) (f : HZ) : r • f = (r : ℂ) • f :=
  RCLike.real_smul_eq_coe_smul (K := ℂ) r f

theorem realSpan_subset_paired : (realSpan : Set HZ) ⊆ pairedSet := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p, hs, -, -, rfl⟩ := hv
    exact Jop_h1Vec p hs
  | zero =>
    show Jop 0 = 0
    apply lp.ext; funext z; simp [Jop_apply]
  | add x y _ _ hx hy =>
    show Jop (x + y) = x + y
    rw [Jop_add, hx, hy]
  | smul r x _ hx =>
    show Jop (r • x) = r • x
    rw [real_smul_eq, Jop_smul, Complex.conj_ofReal, hx]

/-- The projection `R = (1 + J)/2` onto the paired subspace. -/
noncomputable def Rop (f : HZ) : HZ := (1 / 2 : ℂ) • (f + Jop f)

theorem norm_Rop_le (f : HZ) : ‖Rop f‖ ≤ ‖f‖ := by
  unfold Rop
  rw [norm_smul]
  have := norm_add_le f (Jop f)
  rw [norm_Jop] at this
  have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h]
  linarith

theorem Rop_sub (f g : HZ) : Rop (f - g) = Rop f - Rop g := by
  unfold Rop
  rw [Jop_sub, ← smul_sub]
  congr 1
  abel

theorem Rop_paired {f : HZ} (hf : f ∈ pairedSet) : Rop f = f := by
  unfold Rop
  rw [show Jop f = f from hf, ← two_smul ℂ f, smul_smul]
  norm_num

/-- `R` sends the complexified span into the real span: `R(c v) = (Re c) v` for a fixed `v`. -/
theorem R_mem_realSpan {x : HZ} (hx : x ∈ h1Span) : Rop x ∈ realSpan := by
  have key : ∀ c : ℂ, Rop (c • x) ∈ realSpan := by
    induction hx using Submodule.span_induction with
    | mem v hv =>
      intro c
      have hJ : Jop v = v := by obtain ⟨p, hs, -, -, rfl⟩ := hv; exact Jop_h1Vec p hs
      have : Rop (c • v) = c.re • v := by
        unfold Rop
        rw [Jop_smul, hJ, ← add_smul, smul_smul, real_smul_eq]
        congr 1
        apply Complex.ext <;> simp
        ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
    | zero =>
      intro c
      rw [smul_zero]
      have : Rop 0 = 0 := by
        unfold Rop
        rw [show Jop 0 = 0 by apply lp.ext; funext z; simp [Jop_apply], add_zero, smul_zero]
      rw [this]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      intro c
      have : Rop (c • (x + y)) = Rop (c • x) + Rop (c • y) := by
        unfold Rop
        rw [smul_add c x y, Jop_add]
        simp only [smul_add]
        abel
      rw [this]
      exact Submodule.add_mem _ (hx c) (hy c)
    | smul d x _ hx =>
      intro c
      rw [smul_smul]
      exact hx (c * d)
  simpa using key 1

/-- **The real pulses' vectors are dense in the conjugate-paired subspace**: the closure of their `ℝ`-span is exactly
the fixed space of `J`. -/
theorem realSpan_closure {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) : closure (realSpan : Set HZ) = pairedSet := by
  apply le_antisymm
  · exact closure_minimal realSpan_subset_paired isClosed_pairedSet
  · intro f hf
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b, hb, hfb⟩ := Metric.mem_closure_iff.mp (h1Span_dense hZ f) ε hε
    refine ⟨Rop b, R_mem_realSpan hb, ?_⟩
    rw [dist_eq_norm] at hfb ⊢
    calc ‖f - Rop b‖ = ‖Rop (f - b)‖ := by rw [Rop_sub, Rop_paired hf]
      _ ≤ ‖f - b‖ := norm_Rop_le _
      _ < ε := hfb

/-- **Outright**: the real form of `H¹` is dense in the conjugate-paired subspace of `ℓ²(Z)`. -/
theorem realSpan_closure_sac : closure (realSpan : Set HZ) = pairedSet := by
  obtain ⟨w, A, i1, i2, R, -, hZ⟩ := exists_cohomology
  exact realSpan_closure hZ

end RH.SyntheticRR
