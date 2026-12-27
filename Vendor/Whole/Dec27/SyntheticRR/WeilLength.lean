import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Spectral
import Vendor.Whole.Nov03.FillM3M7
import Theorems.Thm_RH_P2M_ConnesRZ_explicit_formula
import Definitions.Def_RH_DoorsMisc_RiemannRoch

/-!
# The Weil form of a window is the length of an `H¹` on `Spec ℤ × Spec ℤ` (2026-12-27)

Tom, 2026-12-27, the link to OpenAI's *Synthetic arithmetic cohomology I. Construction and Riemann–Roch*
(openai/math @0364b3e0, `preprints/Synthetic-arithmetic-cohomology-I-…`), then "did you check what we had didn't we do
F fucntin and L and sort of suppro this".

**What the tree had.** The November route through Riemann–Roch on `C × C` (`Vendor/Nov01/RiemannRoch.lean`,
`Vendor/Nov02/CastelnuovoSeveri.lean`, the notes `intake/raw/plans_2026-11-01/riemannroch/RR_NOTES.md`) writes, for a
window `g` of level `x`, `χ = h⁰ − h¹ + h²` with `h⁰ = h² = M₀²` the two pole pairings and `h¹ = W_x(g)` the zero side of
the explicit formula (`RH.RiemannRochAttack.chiW_eq`). Every step of the surface proof (Castelnuovo–Severi, the Weil
bound) runs on windows except one: on `C × C`, `h¹ ≥ 0` because `h¹` is a dimension, and for windows `h¹ ≥ 0` is Weil
positivity, which is RH (`h1_nonneg_iff_rh`). The notes end: "one would need an honest cohomology `H¹` for `Spec ℤ` whose
dimension, or a positive-definite norm on it, computes `W_x`. That is the Connes–Consani program. Nothing here supplies it."

**What OpenAI's paper supplies.** A cohomology `R Γ_arith(D)` on the putative `Spec ℤ ×_{𝔽₁} Spec ℤ` with values in an
abelian tensor category with a real length, and on two axes the Riemann–Roch formula
`χ(D) = (a − P(0))(b − P(1)) − ½ Σ_ρ |P(ρ)|²` (their Theorem 1.1, the Lean `Spectral.Zeta`), whose correction term is
Weil's form; when `a = P(0)` only `H¹` survives and its length is `½ Σ_ρ |P(ρ)|²`. Their construction takes the zeros on
the line as an input (Artin holomorphy and RH for Artin `L`-functions, their `BSDSpec.Artin.Holomorphy`, which the tree
already has from project-zeros: `RH.AlpogePortTargets.artinERH`, `artinGRH`). OpenAI's Lean proves `Spectral.Zeta` for
its own system (`BSDSpec.SAC.result`, inside the `Solution` structure); that proof is not compiled here. The five
statement files are (`Ports/OpenaiErh/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/`).

**The join.** Put `p(t) = e^{−t/2} g(t)` (`seamOf`). Then `P(z) = ∫ e^{zt} p = ∫ g e^{(z−½)t}`, Connes's transform of `g`
(`laplace_seamOf`); `P(0) = P(1) = M₀(g)` for an even window; on the line `|P(½ + iγ)|² = ĝ(γ)²`, which is Connes's
transform of `g ⋆ g*` at the zero. So the tree's explicit formula in Connes's form (`ConnesRZ.explicit_formula`,
indexed like OpenAI's sum by `ζ`'s zeros with `analyticOrderNatAt` as weight) and the tree's
`weilDistribution_conv_window` make OpenAI's sum over zeros exactly the tree's truncated Weil form:

* `weilForm_eq_zeroSum`: `Σ_ρ m_ρ |P(ρ)|² = W_x(g)`, the primes and the digamma kernel of `RH.Thesis.weilForm`;
* `riemannRoch_window`: `χ_arith(a, b; −p) = (a − M₀)(b − M₀) − W_x(g)/2`, and at `a = M₀` the cohomology is `H¹` alone,
  of length `W_x(g)/2`;
* `h1W_eq_two_len`: the November `h¹` is twice the length of OpenAI's `H¹`, `h1W x g = 2 ℓ H¹_arith`;
* `chiW_eq_two_chi`: the November `χ` is twice OpenAI's `χ` at widths zero, `chiW x g = 2 χ_arith`;
* `weilForm_nonneg_of_zeta`: so `W_x(g) ≥ 0` is `ℓ ≥ 0` (`Length.nonneg`), the step that on `C × C` is free.

The factor 2: the tree counts the two poles `s = 0, 1` as `h⁰` and `h²` separately (`h0W + h2W = 2M₀²`); OpenAI's
`P(0)P(1) = M₀²` is one product.

**What it is not.** Not a new proof of RH: `Spectral.Zeta` carries the zeros on the line (`zeros_spec`), and OpenAI's
construction uses RH for Artin `L`-functions to build it. What is new is that the object the November route lacked
exists and is the same object: the tree's Weil form, defined from `Λ(n)` and `ψ(¼ + iτ/2)`, is the length of a first
cohomology group, not only a sum of squares.
-/

open MeasureTheory CategoryTheory CategoryTheory.Limits
open scoped ContDiff
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.Thesis RH.Plans.FillM3M7

namespace RH.SyntheticRR

/-- The seam thickness of a window: `p(t) = e^{−t/2} g(t)`, so that `e^{t/2} p = g` is the window itself (OpenAI's
`f(t, g) = e^{t/2} p(t, g)` on which the energy is Weil's form). -/
noncomputable def seamOf (g : ℝ → ℝ) : ℝ → ℝ := fun t => Real.exp (-t / 2) * g t

/-- OpenAI's two-sided Laplace transform of the seam is Connes's transform of the window:
`∫ e^{zt} e^{−t/2} g(t) dt = ∫ g(t) e^{(z − ½)t} dt`. -/
theorem laplace_seamOf (g : ℝ → ℝ) (z : ℂ) :
    Spectral.laplace (seamOf g) z = ConnesRZ.mellinHat (ofR g) z := by
  unfold Spectral.laplace ConnesRZ.mellinHat seamOf ofR
  congr 1
  funext t
  push_cast
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  ring

theorem seamOf_contDiff {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : ContDiff ℝ ∞ (seamOf g) :=
  (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2)).mul hg.smooth

theorem seamOf_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport (seamOf g) :=
  (win_cs hg).mul_left

/-- `P(0) = M₀(g)`. -/
theorem p0_seamOf (g : ℝ → ℝ) : Spectral.p0 (seamOf g) = poleMoment g := by
  unfold Spectral.p0 seamOf poleMoment
  congr 1
  funext t
  ring

/-- `P(1) = ∫ g e^{t/2} = M₀(g)` for an even window. -/
theorem p1_seamOf {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Spectral.p1 (seamOf g) = poleMoment g := by
  rw [← pole_one_eq (win_cont hg) (win_cs hg) hg.even]
  unfold Spectral.p1 seamOf
  congr 1
  funext t
  rw [← mul_assoc, ← Real.exp_add, mul_comm]
  congr 2
  ring

/-- A zero in OpenAI's sense (`ζ s = 0`, not a trivial zero, `s ≠ 1`) is a zero of Connes's critical strip, given the
`Zeta` structure's own placement of the zeros on the line; and conversely. -/
theorem mem_zeros_iff {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) (s : ℂ) :
    s ∈ Spectral.zeros ↔ ConnesRZ.IsCriticalZero s := by
  constructor
  · intro hs
    have hre := (hZ.zeros_spec ⟨s, hs⟩).1
    refine ⟨hs.1, ?_, ?_⟩ <;> simp only at hre <;> rw [hre] <;> norm_num
  · rintro ⟨h0, hlo, hhi⟩
    refine ⟨h0, ?_, ?_⟩
    · rintro ⟨n, rfl⟩
      have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [this] at hlo
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · rintro rfl
      simp at hhi

/-- The two index types of the sums over zeros. -/
noncomputable def zerosEquiv {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) :
    Spectral.zeros ≃ {s : ℂ // ConnesRZ.IsCriticalZero s} :=
  Equiv.subtypeEquivRight (mem_zeros_iff hZ)

/-- On a zero on the line, Connes's transform of `g ⋆ g*` is `|P(ρ)|² = ĝ(γ)²`. -/
theorem mellinHat_convSq_on_line {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ConnesRZ.mellinHat (ConnesRZ.conv (ofR g) (ConnesRZ.starInv (ofR g))) ρ =
      ((‖Spectral.laplace (seamOf g) ρ‖ ^ 2 : ℝ) : ℂ) := by
  have hc := win_cont hg
  have hs := win_cs hg
  have hline : ρ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by
    apply Complex.ext <;> simp [hρ]
  rw [starInv_ofR_even hg.even, mellinHat_conv (ofR_cont hc) (ofR_cs hs) (ofR_cont hc) (ofR_cs hs),
    laplace_seamOf, hline, mellinHat_ofR_half hc hs hg.even]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- **OpenAI's sum over zeros is the tree's Weil form.** For a window `g` of level `x > 0`,
`Σ_ρ m_ρ |P(ρ)|² = W_x(g)` with `P` the Laplace transform of the seam `e^{−t/2} g` and `m_ρ` the order of `ζ` at `ρ`.
From the tree's `ConnesRZ.explicit_formula` on `g ⋆ g*` and `weilDistribution_conv_window`. -/
theorem weilForm_eq_zeroSum {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    HasSum (fun z : Spectral.zeros =>
      (Spectral.multiplicity z : ℝ) * ‖Spectral.laplace (seamOf g) z‖ ^ 2) (weilForm x g) := by
  have hc := win_cont hg
  have hs := win_cs hg
  set h := ConnesRZ.conv (ofR g) (ConnesRZ.starInv (ofR g)) with hh
  have hT : ConnesRZ.IsTest h := by
    have hT0 := RH.FreeItems.isTest_conv (g := g) ⟨hg.smooth, hs⟩
    rw [hh, conv_starInv_ofR]
    exact ⟨Complex.ofRealCLM.contDiff.comp hT0.1, ofR_cs hT0.2⟩
  have hEF := RH.P2M.ConnesRZ.explicit_formula h hT
  rw [hh, weilDistribution_conv_window hx hg, ← hh] at hEF
  rw [← (zerosEquiv hZ).hasSum_iff] at hEF
  rw [← Complex.hasSum_ofReal]
  refine hEF.congr_fun fun z => ?_
  have hre := (hZ.zeros_spec z).1
  simp only [Function.comp_apply, zerosEquiv, Equiv.subtypeEquivRight_apply_coe, hh]
  rw [mellinHat_convSq_on_line hg hre]
  unfold Spectral.multiplicity ConnesRZ.zeroMult
  push_cast
  rfl

/-- **Synthetic Riemann–Roch on a window, in the tree's terms.** For every window `g` of level `x > 0` there is a seam
carrying `e^{−t/2} g` such that for all pole bounds `A, B`
`χ_arith(A, B; −p) = (w(A) − M₀)(w(B) − M₀) − W_x(g)/2`, and when `w(A) = M₀` the cohomology sits in degree one alone,
with length `W_x(g)/2`. -/
theorem riemannRoch_window {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∃ s : Seam, Spectral.Carries (seamOf g) s ∧ ∀ A B : Pole,
      chi R (pair A B (-s)) =
          (w.width A - poleMoment g) * (w.width B - poleMoment g) - weilForm x g / 2 ∧
        (w.width A = poleMoment g → Concentrated R (pair A B (-s)) 1 (weilForm x g / 2)) := by
  obtain ⟨-, -, -, s, hs, c, hc, hAB⟩ :=
    hZ.intro_formula (seamOf g) (seamOf_contDiff hg) (seamOf_hasCompactSupport hg)
  have hcW : c = weilForm x g := hc.unique (weilForm_eq_zeroSum hZ hx hg)
  subst hcW
  refine ⟨s, hs, fun A B => ⟨?_, fun hA => ?_⟩⟩
  · rw [(hAB A B).1, p0_seamOf, p1_seamOf hg]
    ring
  · have := (hAB A B).2 (by rw [p0_seamOf]; exact hA)
    rwa [show (1 / 2 : ℝ) * weilForm x g = weilForm x g / 2 by ring] at this

/-- **The November `h¹` is twice the length of OpenAI's `H¹`.** -/
theorem h1W_eq_two_len {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∃ s : Seam, Spectral.Carries (seamOf g) s ∧ ∀ A B : Pole, w.width A = poleMoment g →
      RH.RiemannRochAttack.h1W x g = 2 * len (R.H (pair A B (-s)) 1) ∧
        ∀ j : ℤ, j ≠ 1 → IsZero (R.H (pair A B (-s)) j) := by
  obtain ⟨s, hs, h⟩ := riemannRoch_window hZ hx hg
  refine ⟨s, hs, fun A B hA => ?_⟩
  obtain ⟨hlen, hzero⟩ := (h A B).2 hA
  refine ⟨?_, hzero⟩
  rw [hlen]
  unfold RH.RiemannRochAttack.h1W
  ring

/-- **The November `χ` is twice OpenAI's `χ`** at pole bounds of width zero:
`chiW x g = 2M₀² − W_x(g) = 2 χ_arith(A, B; −p)`. -/
theorem chiW_eq_two_chi {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∃ s : Seam, Spectral.Carries (seamOf g) s ∧ ∀ A B : Pole, w.width A = 0 → w.width B = 0 →
      RH.RiemannRochAttack.chiW x g = 2 * chi R (pair A B (-s)) := by
  obtain ⟨s, hs, h⟩ := riemannRoch_window hZ hx hg
  refine ⟨s, hs, fun A B hA hB => ?_⟩
  rw [(h A B).1, hA, hB]
  unfold RH.RiemannRochAttack.chiW RH.RiemannRochAttack.photonFreePart
  ring

/-- A pole bound of any width: `c · H`, `H` the archimedean place. -/
theorem width_smul_H (w : Weights) (c : ℝ) : w.width (c • H) = c := by
  rw [map_smul, w.width_H, smul_eq_mul, mul_one]

/-- **Weil positivity as a length.** Given OpenAI's `Zeta` structure, `W_x(g) = 2 ℓ H¹_arith ≥ 0` for every window. This
is RH again (the structure carries the zeros on the line); the point is where the sign comes from: `Length.nonneg`, the
step that on `C × C` is free because `h¹` is a dimension. -/
theorem weilForm_nonneg_of_zeta {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    0 ≤ weilForm x g := by
  obtain ⟨s, -, h⟩ := h1W_eq_two_len hZ hx hg
  have := (h (poleMoment g • H) H (width_smul_H w _)).1
  unfold RH.RiemannRochAttack.h1W at this
  rw [this]
  exact mul_nonneg zero_le_two (Length.nonneg _)

/-- On the line, `|P(½ + iγ)|² = ĝ(γ)²`, the cosine transform of the window squared. -/
theorem norm_laplace_sq_on_line {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖Spectral.laplace (seamOf g) ρ‖ ^ 2 = cosTransform g ρ.im ^ 2 := by
  have hline : ρ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by
    apply Complex.ext <;> simp [hρ]
  rw [laplace_seamOf, hline, mellinHat_ofR_half (win_cont hg) (win_cs hg) hg.even, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  simp

/-- **The heights of the zeros, read off `H¹`.** Add to the window's seam its translate by `u`, weighted by `e^{−u/2}`
(OpenAI's `translateAdd`). With the first width cancelled, the length of `H¹` is
`Σ_ρ m_ρ ĝ(γ_ρ)² (1 + cos(u γ_ρ))`: each zero on the line contributes its height `γ` as a frequency in `u`. This is
the tree's kernel tuned to a wave (`QUE/LocalKernel`, `WaveExplicit`) as a cohomology length. -/
theorem h1_echo_window {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    ∃ s : Seam, Spectral.Carries (Spectral.translateAdd (seamOf g) u) s ∧ ∀ A B : Pole,
      w.width A = Spectral.p0 (Spectral.translateAdd (seamOf g) u) →
      HasSum (fun z : Spectral.zeros =>
          (Spectral.multiplicity z : ℝ) * cosTransform g z.val.im ^ 2 * (1 + Real.cos (u * z.val.im)))
        (Spectral.L R s A B) := by
  obtain ⟨s, hs, h⟩ := hZ.frequencies (seamOf g) (seamOf_contDiff hg) (seamOf_hasCompactSupport hg) u
  refine ⟨s, hs, fun A B hA => (h A B hA).congr_fun fun z => ?_⟩
  rw [norm_laplace_sq_on_line hg (hZ.zeros_spec z).1]

end RH.SyntheticRR
