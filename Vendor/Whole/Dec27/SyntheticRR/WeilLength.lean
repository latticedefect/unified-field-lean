import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Spectral
import Vendor.Whole.Nov03.FillM3M7
import Theorems.Thm_RH_P2M_ConnesRZ_explicit_formula
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Vendor.Whole.Dec20.BsdRank.FrobeniusGraphs

/-!
# OpenAI's synthetic cohomology on the tree's surface: the Weil form of a window is the length of its `H¹` (2026-12-27)

Tom, 2026-12-27, the link to OpenAI's *Synthetic arithmetic cohomology I. Construction and Riemann–Roch*
(openai/math @0364b3e0), then "did you check what we had didn't we do F fucntin and L and sort of suppro this",
"I definetly did the surface with glusing", "everyting vendor is mine".

**The surface is Tom's.** `Vendor/Whole/Dec20/BsdRank/` models OpenAI's rank proof on `C × C` over `𝔽_p`: the graphs of the
Frobenius powers with their numbers `T_j = 2 cos(jθ)` (`RH.BsdRank.graphNum_two_cos`), positive exactly under the Ramanujan
bound (`graphPositive_iff`); over `ℤ` their intersection is the common quotient of two restrictions mod `pᵏ`, of index `pᵏ`
and degree `−k log p` (`commonQuotient`); every prime is glued into one modification with `∞` as a leg (`quotShtuka`,
`FrobeniusModuli.frobShtuka`). On windows his Riemann–Roch is `χ = h⁰ − h¹ + h²` with `h⁰ = h² = M₀²` and `h¹ = W_x(g)`
(`Vendor/Nov01/RiemannRoch.lean`, `RH.RiemannRochAttack.chiW_eq`), and Weil's proof on `C × C` runs from the Hodge index
(`Vendor/Nov02/CastelnuovoSeveri.lean`). His notes: every step runs on windows except `h¹ ≥ 0`, free on `C × C` because
`h¹` is a dimension. The rank proof itself (`Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM`, its `C09.Energy.PacketBound`: a
zero of order `a` costs `a‖q‖²`) is ported and compiled. The full table, statement by statement, is the joins record §44.

**What the paper adds.** Complexes `R Γ_arith(D)` on that surface, in an abelian tensor category with a real length, and
Riemann–Roch on two axes: `χ(D) = (a − P(0))(b − P(1)) − ½ Σ_ρ |P(ρ)|²` (their Theorem 1.1, the Lean `Spectral.Zeta`); when
`a = P(0)` only `H¹` survives, of length `½ Σ_ρ |P(ρ)|²`. The construction takes the zeros on the line as an input (RH for
Artin `L`-functions, `BSDSpec.Artin.Holomorphy`; the tree's `RH.AlpogePortTargets.artinERH`, `artinGRH`). OpenAI's Lean
proves `Spectral.Zeta` for its system (`BSDSpec.SAC.result`); that proof is not compiled here. The five statement files
are in `Ports/OpenaiErh/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/`.

**The join.** Put `p(t) = e^{−t/2} g(t)` (`seamOf`). Then `P(z) = ∫ e^{zt} p = ∫ g e^{(z−½)t}`, Connes's transform of `g`
(`laplace_seamOf`); `P(0) = P(1) = M₀(g)` for an even window; on the line `|P(½ + iγ)|² = ĝ(γ)²`, Connes's transform of
`g ⋆ g*` at the zero. So the tree's explicit formula in Connes's form (`ConnesRZ.explicit_formula`, indexed like OpenAI's
sum by `ζ`'s zeros with `analyticOrderNatAt` as weight) and `weilDistribution_conv_window` give:

* `weilForm_eq_zeroSum`: `Σ_ρ m_ρ |P(ρ)|² = W_x(g)`, the primes and the digamma kernel of `RH.Thesis.weilForm`;
* `riemannRoch_window`: `χ_arith(a, b; −p) = (a − M₀)(b − M₀) − W_x(g)/2`, and at `a = M₀` only `H¹`, of length `W_x(g)/2`;
* `h1W_eq_two_len`: Tom's `h¹` is twice the length of OpenAI's `H¹`; `chiW_eq_two_chi`: his `χ` is twice OpenAI's;
* `weilForm_nonneg_of_zeta`: `W_x(g) ≥ 0` is `ℓ ≥ 0` (`Length.nonneg`), the step that on `C × C` is free;
* `h1_echo_window`, `h1_echo_graph`: the window glued to its translate by `j log q` has
  `ℓ H¹ = Σ_ρ m_ρ ĝ(γ)² (1 + T_j(2 cos(γ log q))/2)`, the `j`-th Frobenius graph number of `BsdRank` at angle `γ log q`.

The factor 2: Tom's dictionary counts the poles `s = 0, 1` as `h⁰` and `h²` separately (`h0W + h2W = 2M₀²`); OpenAI's
`P(0)P(1) = M₀²` is one product.

**What it is not.** Not a new proof of RH: `Spectral.Zeta` carries the zeros on the line (`zeros_spec`), and OpenAI's
construction uses RH for Artin `L`-functions to build it. What the join shows is that the paper's `H¹` lives on the tree's
surface and its length is the tree's Weil form, defined from `Λ(n)` and `ψ(¼ + iτ/2)`.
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

/-! ## The shift is a Frobenius graph on the tree's surface

The tree's surface (`Vendor/Whole/Dec20/BsdRank/`): OpenAI's rank proof modelled on `C × C` over `𝔽_p`, the graphs `Γⱼ` of the
Frobenius powers with normalized intersections `T_j = graphNum (α + β)/√p j`, `2 cos(jθ)` at the angle of the Frobenius root
(`RH.BsdRank.graphNum_two_cos`, `graphNum_frobenius`), the common quotient mod `pᵏ` as the arithmetic intersection, and all the
primes glued as one modification with `∞` as a leg (`QuotientShtuka`, `FrobeniusModuli.frobShtuka`). On `Spec ℤ` Frobenius at `q`
is the scaling `t ↦ t + log q` (`Vendor/Nov02/CastelnuovoSeveri.lean`: `Γ` is the graph of the scaling flow), so the window glued
to its translate by `j log q` is the window glued along the graph of the `j`-th Frobenius. -/

/-- The weight of the shift by `j log q` is the Frobenius graph number at the angle `θ = γ log q`:
`1 + cos(j log q · γ) = 1 + T_j(2 cos θ)/2`. -/
theorem echo_weight_graphNum (q : ℝ) (j : ℕ) (γ : ℝ) :
    1 + Real.cos ((j * Real.log q) * γ) = 1 + RH.BsdRank.graphNum (2 * Real.cos (γ * Real.log q)) j / 2 := by
  rw [RH.BsdRank.graphNum_two_cos]
  have : (j : ℝ) * Real.log q * γ = (j : ℝ) * (γ * Real.log q) := by ring
  rw [this]
  ring

/-- **`H¹` of a window glued along the `j`-th Frobenius graph.** With the first width cancelled, the length of `H¹` for the window
plus its translate by `j log q` is `Σ_ρ m_ρ ĝ(γ_ρ)² (1 + T_j(2 cos(γ_ρ log q))/2)`: each zero of `ζ` enters as a Frobenius root of
angle `γ log q` enters the intersection `Γ₀ · Γⱼ` on the tree's `C × C`. -/
theorem h1_echo_graph {w : Weights} {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
    [(Ind.yoneda (C := C)).PreservesZeroMorphisms] [MonoidalCategory C] [Length C]
    {R : Cohomology C} (hZ : Spectral.Zeta w R) {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (q : ℝ) (j : ℕ) :
    ∃ s : Seam, Spectral.Carries (Spectral.translateAdd (seamOf g) (j * Real.log q)) s ∧ ∀ A B : Pole,
      w.width A = Spectral.p0 (Spectral.translateAdd (seamOf g) (j * Real.log q)) →
      HasSum (fun z : Spectral.zeros =>
          (Spectral.multiplicity z : ℝ) * cosTransform g z.val.im ^ 2 *
            (1 + RH.BsdRank.graphNum (2 * Real.cos (z.val.im * Real.log q)) j / 2))
        (Spectral.L R s A B) := by
  obtain ⟨s, hs, h⟩ := h1_echo_window hZ hg (j * Real.log q)
  refine ⟨s, hs, fun A B hA => (h A B hA).congr_fun fun z => ?_⟩
  rw [echo_weight_graphNum]

end RH.SyntheticRR
