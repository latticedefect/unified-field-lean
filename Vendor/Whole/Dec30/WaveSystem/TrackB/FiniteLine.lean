import Vendor.Whole.Dec30.WaveSystem.TrackB.HalfLine

/-!
# Wave system, Track B, module 6: finitely many rates on one line (the finite Blaschke case, in the time domain)

Plan: `dag/plans/2026-12-30_wave_system.md`, layer L4, stage 2 (the part that needs no Hardy space).

## Hits used

* Module `Abstract`: `eq_of_exp_mul_eq`, `ExpSystem.isEigen_of_minimal`, `ExpSystem.eq_zero_of_inner_e`, `ExpSystem.e_mem_K`.
* Module `HalfLine`: `lineSystem`, `lineLP`, `lineLP_isEigen_imp`, `expL2`, `coeFn_expL2`, `expFun_of_nonneg`.
* Mathlib: `linearIndependent_monoidHom` (Dedekind's independence of characters), `Lp.coeFn_finsetSum`,
  `MeasureTheory.Measure.eqOn_open_of_ae_eq`, `LinearIndependent.notMem_span_image`, `FiniteDimensional.span_of_finite`,
  `Submodule.sub_starProjection_mem_orthogonal`.

## Results

For finitely many distinct rates `μ_1, …, μ_n` (`Re μ_i < 0`) placed on **one** line `L²(ℝ)`, with
`Dp = {f supported in [0, ∞), ⊥ every e_{μ_i}}`:
* **`linearIndependent_expL2`**: the profiles `e_{μ_i}` are linearly independent in `L²(ℝ)` (on `[0, ∞)` they are the
  characters `x ↦ e^{conj(μ_i) x}` of the monoid `(ℝ≥0, +)`, distinct by `eq_of_exp_mul_eq`, and Dedekind applies);
* **`exists_minimal_vector`**: each `e_{μ_j}` has a biorthogonal partner in `K` (its component orthogonal to the others);
* **`lineLP_isEigen_iff_of_finite`**: the eigenvalues of the Lax–Phillips semigroup are exactly `μ_1, …, μ_n`;
* **`lineLP_K_of_finite`**: `K = span {e_{μ_i}}`, of dimension `n`.

In the Fourier picture this is the model-space theorem for a finite Blaschke product `B` (zeros at the points matching the
`μ_i`): the compression of the translation semigroup to `H²₊ ⊖ B H²₊` has eigenvalues exactly at the zeros of `B`. Here it is
proved in the translation representation, where `B H²₊` is `Dp` and the reproducing kernels are the half-line exponentials.

**What it teaches.** One channel can carry any finite set of resonances: removing `n` exponentials from the outgoing space of a
single line plants exactly those `n` decay rates, and nothing else. What separates this from the infinite cusp family is only
whether the exponentials stay minimal (the Blaschke condition), not the number of channels.

## What is not here

Infinitely many rates on one line (minimality there is the Blaschke condition, through Paley–Wiener); repeated rates (a
Blaschke product with multiple zeros, whose model space carries `x^k e^{conj(μ) x}` and a Jordan block).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackB

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

/-- `x ↦ e^{a x}` as a character of the monoid `(ℝ≥0, +)`. -/
def expChar (a : ℂ) : Multiplicative NNReal →* ℂ where
  toFun x := Complex.exp (a * ((Multiplicative.toAdd x : NNReal) : ℝ))
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, NNReal.coe_add, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem expChar_apply (a : ℂ) (x : Multiplicative NNReal) :
    expChar a x = Complex.exp (a * ((Multiplicative.toAdd x : NNReal) : ℝ)) := rfl

theorem expChar_injective : Function.Injective expChar := by
  intro a b h
  refine eq_of_exp_mul_eq fun t ht => ?_
  have := congrArg (fun f : Multiplicative NNReal →* ℂ => f (Multiplicative.ofAdd ⟨t, ht⟩)) h
  exact this

variable {ι : Type*} {μ : ι → ℂ} (hμ : ∀ i, (μ i).re < 0)

/-- **Distinct half-line exponentials are linearly independent in `L²(ℝ)`.** -/
theorem linearIndependent_expL2 (hinj : Function.Injective μ) :
    LinearIndependent ℂ fun i => expL2 (μ i) (hμ i) := by
  have hchar : LinearIndependent ℂ fun i => ((expChar (conj (μ i)) : Multiplicative NNReal →* ℂ) :
      Multiplicative NNReal → ℂ) :=
    (linearIndependent_monoidHom (Multiplicative NNReal) ℂ).comp (fun i => expChar (conj (μ i)))
      (expChar_injective.comp ((starRingEnd ℂ).injective.comp hinj))
  rw [linearIndependent_iff'] at hchar ⊢
  intro s g hs
  refine hchar s g ?_
  -- the continuous function `h x = Σ g i e^{conj(μ_i) x}` vanishes a.e. on `(0, ∞)`, so everywhere on `[0, ∞)`
  set h : ℝ → ℂ := fun x => ∑ i ∈ s, g i * Complex.exp (conj (μ i) * x) with hh
  have hcont : Continuous h := by fun_prop
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → h x = 0 := by
    have h1 := Lp.coeFn_fun_finsetSum (μ := (volume : Measure ℝ)) s fun i => g i • expL2 (μ i) (hμ i)
    have hs' : ∑ i ∈ s, g i • expL2 (μ i) (hμ i) = 0 := hs
    rw [hs'] at h1
    have h2 : ∀ i ∈ s, ⇑(g i • expL2 (μ i) (hμ i)) =ᵐ[volume] fun x => g i * expFun (μ i) x := fun i _ => by
      filter_upwards [Lp.coeFn_smul (g i) (expL2 (μ i) (hμ i)), coeFn_expL2 (hμ i)] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
    have h3 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i ∈ s, (⇑(g i • expL2 (μ i) (hμ i))) x = g i * expFun (μ i) x :=
      (ae_ball_iff s.countable_toSet).2 fun i hi => h2 i hi
    filter_upwards [h1, h3, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with x hx1 hx3 hx0 hpos
    have hsum : ∑ i ∈ s, g i * expFun (μ i) x = 0 := by
      rw [← Finset.sum_congr rfl hx3, ← hx1, hx0, Pi.zero_apply]
    rw [← hsum]
    show ∑ i ∈ s, g i * Complex.exp (conj (μ i) * x) = _
    exact Finset.sum_congr rfl fun i _ => by rw [expFun_of_nonneg (μ i) hpos.le]
  have hpos : EqOn h 0 (Ioi 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_ isOpen_Ioi hcont.continuousOn
      continuousOn_const
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae] with x hx hx0
    exact hx hx0
  have hnonneg : ∀ x : ℝ, 0 ≤ x → h x = 0 := by
    have hcl : IsClosed {x : ℝ | h x = 0} := isClosed_eq hcont continuous_const
    have hsub : Ioi (0 : ℝ) ⊆ {x : ℝ | h x = 0} := fun x hx => hpos hx
    intro x hx
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ioi] at this
    exact this hx
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expChar_apply, Pi.zero_apply]
  exact hnonneg _ (NNReal.coe_nonneg _)

variable [Finite ι]

/-- **Each profile has a biorthogonal partner in `K`**: some `x ∈ K` meets `e_{μ_j}` and is orthogonal to the others. -/
theorem exists_minimal_vector (hinj : Function.Injective μ) (j : ι) :
    ∃ x ∈ (lineLP μ hμ).K, ⟪expL2 (μ j) (hμ j), x⟫_ℂ ≠ 0 ∧ ∀ i, i ≠ j → ⟪expL2 (μ i) (hμ i), x⟫_ℂ = 0 := by
  set v : ι → L2R := fun i => expL2 (μ i) (hμ i) with hv
  set M : Submodule ℂ L2R := Submodule.span ℂ (v '' {i | i ≠ j})
  have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.toFinite _ |>.image _)
  have : CompleteSpace M := FiniteDimensional.complete ℂ M
  set x : L2R := v j - M.starProjection (v j)
  have hxM : x ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal (v j)
  have hvM : ∀ i, i ≠ j → v i ∈ M := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  have hnot : v j ∉ M := (linearIndependent_expL2 hμ hinj).notMem_span_image (s := {i | i ≠ j}) (by simp)
  have hx0 : x ≠ 0 := by
    intro h
    apply hnot
    rw [sub_eq_zero.mp h]
    exact Submodule.starProjection_apply_mem _ _
  have hMK : M ≤ (lineLP μ hμ).K := by
    rw [Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    exact lineLP_e_mem_K μ hμ i
  refine ⟨x, Submodule.sub_mem _ (lineLP_e_mem_K μ hμ j) (hMK (Submodule.starProjection_apply_mem _ _)), ?_,
    fun i hi => Submodule.inner_right_of_mem_orthogonal (hvM i hi) hxM⟩
  have hdecomp : v j = x + M.starProjection (v j) := by simp [x]
  show ⟪v j, x⟫_ℂ ≠ 0
  rw [hdecomp, inner_add_left, Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _) hxM,
    add_zero]
  exact fun h => hx0 (inner_self_eq_zero.mp h)

/-- **Finitely many distinct rates on one line: the eigenvalues are exactly the rates.** -/
theorem lineLP_isEigen_iff_of_finite (hinj : Function.Injective μ) (ν : ℂ) :
    (lineLP μ hμ).IsEigen ν ↔ ∃ i, ν = μ i := by
  refine ⟨lineLP_isEigen_imp μ hμ, ?_⟩
  rintro ⟨j, rfl⟩
  obtain ⟨x, hxK, hj, hother⟩ := exists_minimal_vector hμ hinj j
  exact lineLP_isEigen_of_minimal μ hμ hxK hj hother

/-- **`K = span {e_{μ_i}}`** for finitely many rates on one line. -/
theorem lineLP_K_of_finite {x : L2R} :
    x ∈ (lineLP μ hμ).K ↔ x ∈ Submodule.span ℂ (Set.range fun i => expL2 (μ i) (hμ i)) := by
  set M : Submodule ℂ L2R := Submodule.span ℂ (Set.range fun i => expL2 (μ i) (hμ i))
  have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : CompleteSpace M := FiniteDimensional.complete ℂ M
  have hMK : M ≤ (lineLP μ hμ).K := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact lineLP_e_mem_K μ hμ i
  refine ⟨fun hx => ?_, fun hx => hMK hx⟩
  have hy : x - M.starProjection x = 0 := by
    refine (lineSystem μ hμ).eq_zero_of_inner_e
      (Submodule.sub_mem _ hx (hMK (Submodule.starProjection_apply_mem _ _))) fun i => ?_
    exact Submodule.inner_right_of_mem_orthogonal (K := M) (Submodule.subset_span (Set.mem_range_self i))
      (Submodule.sub_starProjection_mem_orthogonal (K := M) x)
  rw [sub_eq_zero.mp hy]
  exact Submodule.starProjection_apply_mem _ _

end RH.WaveSystem.TrackB
