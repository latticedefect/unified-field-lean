import Vendor.Whole.Dec30.WaveSystem.TrackB.Translation
import Vendor.Whole.Dec30.WaveSystem.TrackB.Abstract

/-!
# Wave system, Track B, module 3: the exponential model on `L²(ℝ)`

Plan: `dag/plans/2026-12-30_wave_system.md`, layer L4, stage 1.

## Hits used

* `RH.Paths.Scattering.LaxPhillips` and its `K`, `Z`, `IsEigen` (`Definitions/Def_RH_Triangle_Scattering.lean`).
* Module `Translation`: `transl`, `coeFn_transl`, `ae_comp_sub`, `ae_eq_comp_sub`.
* Module `Abstract`: `ExpSystem`, `toLP`, `isEigen_imp`, `isEigen_of_minimal`, `isEigen_iff_single`, `mem_K_iff_single`,
  `Z_single`, `inner_e_U_self`.
* Mathlib: `integrableOn_exp_mul_Ioi`, `memLp_two_iff_integrable_sq_norm`, `MeasureTheory.L2.inner_def`,
  `integral_eq_zero_iff_of_nonneg`, `Real.volume_Ici`.

## The model

On `H = L²(ℝ)` with the translations `U(t) f = f(· − t)`:
* `Dm = {f : f = 0 a.e. on (0, ∞)}` (`DmL2`), incoming (`transl_mem_DmL2`); its orthogonal complement is the functions vanishing
  on `(−∞, 0)` (**`mem_DmL2_orth_iff`**).
* `e_μ(x) = 1_{x ≥ 0} e^{conj(μ) x}` for `Re μ < 0` (`expFun`, `expL2`), nonzero, orthogonal to `Dm`, and
  `U(−t) e_μ − e^{conj(μ) t} e_μ ∈ Dm` for `t ≥ 0` (`shift_expL2`: on `x > 0` both are `e^{conj(μ)(x + t)}`).
* `inner_expL2`: `⟪e_μ, f⟫ = ∫_{x ≥ 0} e^{μ x} f(x) dx`, the Laplace transform of `f` at `−μ`: `e_μ` is the reproducing
  kernel of the Laplace picture.

**One exponential** (`expLP μ`): `Dp = {f supported in [0, ∞), ⟪e_μ, f⟫ = 0}` (**`expLP_mem_Dp`**), a `LaxPhillips` structure,
* **`expLP_K`**: `K = ℂ e_μ`;
* **`expLP_inner_transl`**: `⟪e_μ, U(t) e_μ⟫ = e^{μ t} ‖e_μ‖²` for `t ≥ 0`;
* **`expLP_Z`**: `Z(t) e_μ = e^{μ t} e_μ` for `t ≥ 0`;
* **`expLP_isEigen_iff`**: `IsEigen ν ↔ ν = μ`.

**A family on one line** (`lineLP μ`, all profiles `e_{μ_i}` in the same `L²(ℝ)`): `Dp = {f supported in [0, ∞),
⟪e_{μ_i}, f⟫ = 0 ∀ i}` (`lineLP_mem_Dp`), equivalently the functions on `[0, ∞)` whose Laplace transform vanishes at every
`−μ_i` (**`lineLP_mem_Dp_laplace`**); **`lineLP_isEigen_imp`**: every eigenvalue is some `μ_i`, for any family whatever;
`lineLP_isEigen_of_minimal`: `μ_j` is an eigenvalue as soon as some `x ∈ K` meets `e_{μ_j}` and is orthogonal to the others.

**What it teaches.** The translation representation makes the Lax–Phillips eigenvalue problem a statement about exponentials on
a half-line: the left translation truncated to `[0, ∞)` only rescales `e_μ`, by `e^{conj(μ) t}`. Removing the exponentials
from the outgoing space (`Dp ⊥ e_{μ_i}`, i.e. the Laplace transform vanishing at `−μ_i`) is exactly what plants the eigenvalues
`μ_i`; in the Fourier picture `Dp` is `B·H²₊` for the Blaschke product `B` with zeros at the points matching the `μ_i`.

## What is not here

Minimality of an infinite family on one line (needed for the converse in `lineLP`). For the cusp's resonances
`μ = −¼ + iγ/2` it holds (the Blaschke sum `Σ ¼/(1 + γ²/4)` converges), but the proof runs through the Paley–Wiener isometry
`L²(0, ∞) ≅ H²` and Blaschke products in the half-plane, neither of which is in Mathlib or the tree. Module `HilbertSum` gives
the countable model with one line per resonance, where minimality is free.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackB

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

/-! ## The incoming subspace -/

/-- **The incoming subspace of `L²(ℝ)`**: the functions vanishing on `(0, ∞)`. -/
def DmL2 : Submodule ℂ L2R where
  carrier := {f | ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → (f : ℝ → ℂ) x = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3 hx
    rw [h3, Pi.add_apply, h1 hx, h2 hx, add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with x h _
    rw [h]
    rfl
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f] with x h1 h2 hx
    rw [h2, Pi.smul_apply, h1 hx, smul_zero]

theorem mem_DmL2 {f : L2R} : f ∈ DmL2 ↔ ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → (f : ℝ → ℂ) x = 0 := Iff.rfl

/-- `Dm` is incoming: `U(t) Dm ⊆ Dm` for `t ≤ 0`. -/
theorem transl_mem_DmL2 {t : ℝ} (ht : t ≤ 0) {f : L2R} (hf : f ∈ DmL2) : transl t f ∈ DmL2 := by
  filter_upwards [coeFn_transl t f, ae_comp_sub t hf] with x h1 h2 hx
  rw [h1]
  exact h2 (by linarith)

theorem ae_ne_zero : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))] with x hx
  exact hx

/-- **`Dmᗮ` is the functions vanishing on `(−∞, 0)`.** -/
theorem mem_DmL2_orth_iff {f : L2R} : f ∈ DmL2ᗮ ↔ ∀ᵐ x ∂(volume : Measure ℝ), x < 0 → (f : ℝ → ℂ) x = 0 := by
  constructor
  · intro hf
    have hg : MemLp ((Iio (0 : ℝ)).indicator (f : ℝ → ℂ)) 2 volume := (Lp.memLp f).indicator measurableSet_Iio
    have hgD : hg.toLp _ ∈ DmL2 := by
      filter_upwards [hg.coeFn_toLp] with x hx hpos
      rw [hx, Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from not_lt.mpr hpos.le)]
    have h0 := Submodule.inner_right_of_mem_orthogonal hgD hf
    rw [L2.inner_def] at h0
    have h1 : (fun x => ⟪(hg.toLp _ : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x => (((Iio (0 : ℝ)).indicator (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2) x : ℝ) : ℂ) := by
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
      by_cases hneg : x < 0
      · rw [Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hneg),
          Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hneg), inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      · rw [Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hneg),
          Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hneg)]
        simp
    rw [integral_congr_ae h1, integral_complex_ofReal] at h0
    have h2 : ∫ x, (Iio (0 : ℝ)).indicator (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2) x = 0 := by exact_mod_cast h0
    have hint : Integrable ((Iio (0 : ℝ)).indicator (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2)) volume :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).indicator measurableSet_Iio
    have h3 := (integral_eq_zero_iff_of_nonneg
      (fun x => Set.indicator_nonneg (fun x _ => sq_nonneg _) x) hint).1 h2
    filter_upwards [h3] with x hx hneg
    rw [Pi.zero_apply, Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hneg)] at hx
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hx)
  · intro hf
    rw [Submodule.mem_orthogonal]
    intro d hd
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hd, hf, ae_ne_zero] with x h1 h2 hx0
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · rw [Pi.zero_apply, h2 hneg, inner_zero_right]
    · rw [Pi.zero_apply, h1 hpos, inner_zero_left]

/-! ## The exponential profile -/

/-- **The half-line exponential** `e_μ(x) = 1_{x ≥ 0} e^{conj(μ) x}`. -/
def expFun (μ : ℂ) : ℝ → ℂ := (Ici (0 : ℝ)).indicator fun x => Complex.exp (conj μ * x)

theorem expFun_of_nonneg (μ : ℂ) {x : ℝ} (hx : 0 ≤ x) : expFun μ x = Complex.exp (conj μ * x) :=
  Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx) _

theorem expFun_of_neg (μ : ℂ) {x : ℝ} (hx : x < 0) : expFun μ x = 0 :=
  Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from not_le.mpr hx) _

theorem memLp_expFun {μ : ℂ} (hμ : μ.re < 0) : MemLp (expFun μ) 2 volume := by
  have hmeas : AEStronglyMeasurable (expFun μ) volume :=
    (Measurable.indicator (by fun_prop) measurableSet_Ici).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have : (fun x => ‖expFun μ x‖ ^ 2) = (Ici (0 : ℝ)).indicator fun x => Real.exp ((2 * μ.re) * x) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [expFun_of_nonneg μ hx, Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), Complex.norm_exp, sq,
        ← Real.exp_add]
      congr 1
      simp [Complex.mul_re]
      ring
    · rw [expFun_of_neg μ (not_le.mp hx), Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]
      simp
  rw [this, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

/-- `e_μ` as an element of `L²(ℝ)`. -/
def expL2 (μ : ℂ) (hμ : μ.re < 0) : L2R := (memLp_expFun hμ).toLp _

theorem coeFn_expL2 {μ : ℂ} (hμ : μ.re < 0) : (expL2 μ hμ : ℝ → ℂ) =ᵐ[volume] expFun μ :=
  (memLp_expFun hμ).coeFn_toLp

theorem expL2_ne_zero {μ : ℂ} (hμ : μ.re < 0) : expL2 μ hμ ≠ 0 := by
  intro h
  have h1 : expFun μ =ᵐ[volume] (0 : ℝ → ℂ) := by
    have h0 := coeFn_expL2 hμ
    rw [h] at h0
    exact h0.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)))
  have h2 : volume {x : ℝ | ¬ expFun μ x = (0 : ℝ → ℂ) x} = 0 := ae_iff.mp h1
  have h3 : Ici (0 : ℝ) ⊆ {x : ℝ | ¬ expFun μ x = (0 : ℝ → ℂ) x} := fun x hx => by
    show ¬ expFun μ x = 0
    rw [expFun_of_nonneg μ hx]
    exact Complex.exp_ne_zero _
  have := measure_mono (μ := (volume : Measure ℝ)) h3
  rw [h2, Real.volume_Ici] at this
  exact absurd this (by simp)

/-- `e_μ ⊥ Dm`. -/
theorem expL2_mem_orth {μ : ℂ} (hμ : μ.re < 0) : expL2 μ hμ ∈ DmL2ᗮ := by
  rw [mem_DmL2_orth_iff]
  filter_upwards [coeFn_expL2 hμ] with x hx hneg
  rw [hx, expFun_of_neg μ hneg]

/-- **`e_μ` is the Laplace kernel**: `⟪e_μ, f⟫ = ∫_{x ≥ 0} e^{μ x} f(x) dx`, the Laplace transform of `f` at `−μ`. -/
theorem inner_expL2 {μ : ℂ} (hμ : μ.re < 0) (f : L2R) :
    ⟪expL2 μ hμ, f⟫_ℂ = ∫ x in Ici (0 : ℝ), Complex.exp (μ * x) * (f : ℝ → ℂ) x := by
  rw [L2.inner_def, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expL2 hμ] with x hx
  rw [hx]
  by_cases h : 0 ≤ x
  · rw [expFun_of_nonneg μ h, Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from h), RCLike.inner_apply,
      ← Complex.exp_conj, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    exact mul_comm _ _
  · rw [expFun_of_neg μ (not_le.mp h), Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from h), inner_zero_left]

/-- **The shift relation**: `U(−t) e_μ − e^{conj(μ) t} e_μ ∈ Dm` for `t ≥ 0`. -/
theorem shift_expL2 {μ : ℂ} (hμ : μ.re < 0) {t : ℝ} (ht : 0 ≤ t) :
    transl (-t) (expL2 μ hμ) - Complex.exp (conj μ * t) • expL2 μ hμ ∈ DmL2 := by
  filter_upwards [Lp.coeFn_sub (transl (-t) (expL2 μ hμ)) (Complex.exp (conj μ * t) • expL2 μ hμ),
    coeFn_transl (-t) (expL2 μ hμ), ae_eq_comp_sub (-t) (coeFn_expL2 hμ),
    Lp.coeFn_smul (Complex.exp (conj μ * t)) (expL2 μ hμ), coeFn_expL2 hμ] with x hs h1 h2 hsm he hx
  rw [hs, Pi.sub_apply, h1, h2, hsm, Pi.smul_apply, he, sub_neg_eq_add, expFun_of_nonneg μ (by linarith),
    expFun_of_nonneg μ hx.le, smul_eq_mul, ← Complex.exp_add, sub_eq_zero]
  congr 1
  push_cast
  ring

/-! ## A family of exponentials on one line -/

/-- **Exponential scattering data on `L²(ℝ)`**: all the profiles `e_{μ_i}` on the one line. -/
def lineSystem {ι : Type*} (μ : ι → ℂ) (hμ : ∀ i, (μ i).re < 0) : ExpSystem L2R ι where
  U := transl
  U_zero := transl_zero
  U_add := transl_add
  Dm := DmL2
  incoming _ ht _ hx := transl_mem_DmL2 ht hx
  e i := expL2 (μ i) (hμ i)
  μ := μ
  e_orth i := expL2_mem_orth (hμ i)
  shift i _ ht := shift_expL2 (hμ i) ht

/-- The Lax–Phillips system of a family of exponentials on one line. -/
def lineLP {ι : Type*} (μ : ι → ℂ) (hμ : ∀ i, (μ i).re < 0) : RH.Paths.Scattering.LaxPhillips L2R :=
  (lineSystem μ hμ).toLP

variable {ι : Type*} (μ : ι → ℂ) (hμ : ∀ i, (μ i).re < 0)

theorem lineLP_U (t : ℝ) : (lineLP μ hμ).U t = transl t := rfl

theorem lineLP_mem_Dm {f : L2R} : f ∈ (lineLP μ hμ).Dm ↔ ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → (f : ℝ → ℂ) x = 0 :=
  Iff.rfl

/-- `Dp = {f supported in [0, ∞), orthogonal to every `e_{μ_i}`}`. -/
theorem lineLP_mem_Dp {f : L2R} :
    f ∈ (lineLP μ hμ).Dp ↔
      (∀ᵐ x ∂(volume : Measure ℝ), x < 0 → (f : ℝ → ℂ) x = 0) ∧ ∀ i, ⟪expL2 (μ i) (hμ i), f⟫_ℂ = 0 := by
  rw [← mem_DmL2_orth_iff]
  exact (lineSystem μ hμ).mem_Dp

/-- **`Dp` in Laplace form**: the functions supported in `[0, ∞)` whose Laplace transform vanishes at every `−μ_i`. In the
Fourier picture, the multiples of the Blaschke product with zeros at the matching points. -/
theorem lineLP_mem_Dp_laplace {f : L2R} :
    f ∈ (lineLP μ hμ).Dp ↔
      (∀ᵐ x ∂(volume : Measure ℝ), x < 0 → (f : ℝ → ℂ) x = 0) ∧
        ∀ i, ∫ x in Ici (0 : ℝ), Complex.exp (μ i * x) * (f : ℝ → ℂ) x = 0 := by
  rw [lineLP_mem_Dp]
  simp only [inner_expL2]

/-- **On one line, every eigenvalue is one of the `μ_i`.** -/
theorem lineLP_isEigen_imp {ν : ℂ} (h : (lineLP μ hμ).IsEigen ν) : ∃ i, ν = μ i :=
  (lineSystem μ hμ).isEigen_imp h

/-- On one line, `μ_j` is an eigenvalue once some `x ∈ K` meets `e_{μ_j}` and is orthogonal to the other profiles. -/
theorem lineLP_isEigen_of_minimal {j : ι} {x : L2R} (hxK : x ∈ (lineLP μ hμ).K)
    (hj : ⟪expL2 (μ j) (hμ j), x⟫_ℂ ≠ 0) (hother : ∀ i, i ≠ j → ⟪expL2 (μ i) (hμ i), x⟫_ℂ = 0) :
    (lineLP μ hμ).IsEigen (μ j) :=
  (lineSystem μ hμ).isEigen_of_minimal hxK hj hother

/-- The profiles lie in `K`. -/
theorem lineLP_e_mem_K (i : ι) : expL2 (μ i) (hμ i) ∈ (lineLP μ hμ).K := (lineSystem μ hμ).e_mem_K i

/-! ## One exponential -/

/-- **The one-exponential Lax–Phillips system** on `L²(ℝ)`. -/
def expLP (μ : ℂ) (hμ : μ.re < 0) : RH.Paths.Scattering.LaxPhillips L2R :=
  lineLP (fun _ : Unit => μ) fun _ => hμ

variable {μ₀ : ℂ} (hμ₀ : μ₀.re < 0)

/-- `Dp = {f supported in [0, ∞), ⟪e_μ, f⟫ = 0}`. -/
theorem expLP_mem_Dp {f : L2R} :
    f ∈ (expLP μ₀ hμ₀).Dp ↔ (∀ᵐ x ∂(volume : Measure ℝ), x < 0 → (f : ℝ → ℂ) x = 0) ∧ ⟪expL2 μ₀ hμ₀, f⟫_ℂ = 0 := by
  rw [expLP, lineLP_mem_Dp]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

/-- **`K = ℂ e_μ`.** -/
theorem expLP_K {x : L2R} : x ∈ (expLP μ₀ hμ₀).K ↔ x ∈ ℂ ∙ expL2 μ₀ hμ₀ :=
  (lineSystem (fun _ : Unit => μ₀) fun _ => hμ₀).mem_K_iff_single

/-- **The key computation**: `⟪e_μ, U(t) e_μ⟫ = e^{μ t} ‖e_μ‖²` for `t ≥ 0`. -/
theorem expLP_inner_transl {t : ℝ} (ht : 0 ≤ t) :
    ⟪expL2 μ₀ hμ₀, transl t (expL2 μ₀ hμ₀)⟫_ℂ = Complex.exp (μ₀ * t) * ((‖expL2 μ₀ hμ₀‖ ^ 2 : ℝ) : ℂ) :=
  (lineSystem (fun _ : Unit => μ₀) fun _ => hμ₀).inner_e_U_self ht ()

/-- **`Z(t) e_μ = e^{μ t} e_μ`** for `t ≥ 0`. -/
theorem expLP_Z {t : ℝ} (ht : 0 ≤ t) :
    (expLP μ₀ hμ₀).Z t (expL2 μ₀ hμ₀) = Complex.exp (μ₀ * t) • expL2 μ₀ hμ₀ :=
  (lineSystem (fun _ : Unit => μ₀) fun _ => hμ₀).Z_single ht

/-- **The only eigenvalue is `μ`.** -/
theorem expLP_isEigen_iff (ν : ℂ) : (expLP μ₀ hμ₀).IsEigen ν ↔ ν = μ₀ :=
  (lineSystem (fun _ : Unit => μ₀) fun _ => hμ₀).isEigen_iff_single (expL2_ne_zero hμ₀) ν

end RH.WaveSystem.TrackB
