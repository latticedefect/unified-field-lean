import Vendor.Whole.Jan01.ZerosBalance.ZerosBalance
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# The zeros' product formula over every number field is a bound by an Arakelov degree

Tom, 2027-01-01: "Do number fields".

`ZerosBalance.lean` joined OpenAI's product formula to the Arakelov degree over `ℚ`. The proof of the extended Riemann hypothesis uses it
over every number field `K`. Here it is joined there.

**The line of a tensor.** A tensor `T : X → K` spans the line `𝓞_K · T`. At an infinite place `w` it has the length
`|T|_w = (Σ_x w(T x)²)^{1/2}` (OpenAI's `archEu`), and `|a T|_w = w(a) |T|_w` (`archEu_smul`). So, as a hermitian line over `𝓞_K`, it is
the image of `𝓞_K` in the mixed space `ℝ^{r₁} × ℂ^{r₂}` with the coordinate at `w` stretched by `|T|_w` (`lineLattice`, `span_lineBasis`).
Its Arakelov degree, normalised so that `𝓞_K` has degree `0`, is the logarithm of the covolume of `𝓞_K` less that of the line
(`lineDeg`): Riemann–Roch for an arithmetic curve, `deg L = χ(L) − χ(𝓞_K)`, with `χ = −log covol`.

* **`det_stretch`**: the stretch has determinant `∏_w |T|_w^{m_w}`, `m_w = 1` at a real place and `2` at a complex one.
* **`lineDeg_eq`**: so the line has degree `−[K : ℚ] · arch T`. The volume of `𝓞_K`'s cell, `2^{−r₂} √|d_K|`, cancels.
* **`zeros_arakelov_field`**: one cold price, for every number field `K` in `ℚ̄`: for every nonzero integral tensor on any layout, the
  total drop at any finite set of places is at most `t` times minus the degree of its line, over `[K : ℚ]`.
* **`field_balance`**: multiplying `T` by `a ∈ Kˣ`, the prices lost at all the finite places, weighed, and the degree lost by the line,
  over `[K : ℚ]`, are one number, `log |N(a)| / [K : ℚ]`. This is the product formula of `K` (OpenAI's `Place.product_formula`).
* **`four_arakelov_field`**: with the rank's, Beal's and abc's steps.

**Triviality check.** `lineDeg_eq` needs Mathlib's volume of `𝓞_K`'s cell only to know that it is finite and not zero, and the change of
volume under a linear map. The content of the bound is OpenAI's `exists_pf`, used by name. `field_balance` is their scalar law with the
product formula of `K`.

**Not here.** The line is `𝓞_K · T`, not its saturation in `𝓞_K^X`: that one has a larger degree, by the logarithm of an index, which is
part of the finite side. One inequality for the four closing steps. One statement for the product formulas of OpenAI and Alpöge.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ZerosBalance.Fields

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
  OAI.NumberTheory.Transcendence.Arith
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

variable {K : Type} [Field K] [NumberField K]

/-! ## 1. The length of a tensor at an infinite place -/

section Length

variable {X : Type} [Fintype X]

theorem archEu_eq (w : InfinitePlace K) (T : X → K) : Price.archEu w T = Real.sqrt (∑ x, w (T x) ^ 2) := by
  rw [Price.archEu, finsum_eq_sum_of_fintype]

/-- **The line's metric.** `|a T|_w = w(a) |T|_w`. -/
theorem archEu_smul (w : InfinitePlace K) (a : K) (T : X → K) : Price.archEu w (a • T) = w a * Price.archEu w T := by
  rw [archEu_eq, archEu_eq]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (apply_nonneg w a)]

theorem archEu_pos (w : InfinitePlace K) {T : X → K} (hT : T ≠ 0) : 0 < Price.archEu w T := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  rw [archEu_eq]
  refine Real.sqrt_pos.2 (lt_of_lt_of_le (pow_pos (w.pos_iff.2 hx) 2) ?_)
  exact Finset.single_le_sum (f := fun y => w (T y) ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)

end Length

/-! ## 2. The stretch of the mixed space -/

/-- Stretch the coordinate at `w` of the mixed space by `c w`. -/
def stretch (c : InfinitePlace K → ℝ) : mixedSpace K →ₗ[ℝ] mixedSpace K :=
  LinearMap.prodMap (LinearMap.pi fun w => (c w.1 • LinearMap.id).comp (LinearMap.proj w))
    (LinearMap.pi fun w => (c w.1 • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).comp (LinearMap.proj w))

/-- **The determinant of the stretch is `∏_w c_w^{m_w}`.** -/
theorem det_stretch (c : InfinitePlace K → ℝ) : LinearMap.det (stretch c) = ∏ w, c w ^ mult w := by
  classical
  rw [stretch, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, prod_eq_prod_mul_prod]
  simp only [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_self, Complex.finrank_real_complex, mult_isReal,
    mult_isComplex, pow_one]

theorem det_stretch_ne_zero {c : InfinitePlace K → ℝ} (hc : ∀ w, c w ≠ 0) : LinearMap.det (stretch c) ≠ 0 := by
  rw [det_stretch]
  exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (hc w)

/-- The stretch as an equivalence, when no `c w` is zero. -/
abbrev stretchEquiv {c : InfinitePlace K → ℝ} (hc : ∀ w, c w ≠ 0) : mixedSpace K ≃ₗ[ℝ] mixedSpace K :=
  (stretch c).equivOfDetNeZero (det_stretch_ne_zero hc)

/-! ## 3. The line of a tensor and its Arakelov degree -/

section Line

variable {X : Type} [Fintype X]

/-- The lengths of `T` at the infinite places. -/
def len (T : X → K) : InfinitePlace K → ℝ := fun w => Price.archEu w T

theorem len_ne_zero {T : X → K} (hT : T ≠ 0) (w : InfinitePlace K) : len T w ≠ 0 := (archEu_pos w hT).ne'

/-- **The line `𝓞_K · T`** with the metric of `T`: the image of `𝓞_K` in the mixed space, stretched at each place by `|T|_w`. -/
def lineLattice (T : X → K) : Submodule ℤ (mixedSpace K) :=
  (mixedEmbedding.integerLattice K).map ((stretch (len T)).restrictScalars ℤ)

/-- Its points are the stretched images of the integers: `a T ↦ (w(a) |T|_w)_w`. -/
theorem mem_lineLattice {T : X → K} (y : mixedSpace K) :
    y ∈ lineLattice T ↔ ∃ a : 𝓞 K, stretch (len T) (mixedEmbedding K a) = y := by
  simp only [lineLattice, Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩

/-- An `ℝ`-basis of the mixed space that is a `ℤ`-basis of the line. -/
def lineBasis {T : X → K} (hT : T ≠ 0) : Basis (Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ (mixedSpace K) :=
  (latticeBasis K).map (stretchEquiv (len_ne_zero hT))

theorem span_lineBasis {T : X → K} (hT : T ≠ 0) :
    Submodule.span ℤ (Set.range (lineBasis hT)) = lineLattice T := by
  rw [lineBasis, Basis.coe_map, Set.range_comp]
  change Submodule.span ℤ (((stretch (len T)).restrictScalars ℤ) '' _) = _
  rw [Submodule.span_image, span_latticeBasis]
  rfl

/-- The cell of `𝓞_K`, stretched, is a cell of the line. -/
theorem cell_line {T : X → K} (hT : T ≠ 0) :
    stretch (len T) '' fundamentalDomain (latticeBasis K) = fundamentalDomain (lineBasis hT) :=
  map_fundamentalDomain (latticeBasis K) (stretchEquiv (len_ne_zero hT))

/-- **The Arakelov degree of the line of `T`**, normalised so that `𝓞_K` has degree `0`: the logarithm of the volume of a cell of `𝓞_K`
less that of a cell of the line. -/
def lineDeg (T : X → K) : ℝ :=
  Real.log (volume (fundamentalDomain (latticeBasis K))).toReal -
    Real.log (volume (stretch (len T) '' fundamentalDomain (latticeBasis K))).toReal

omit [Fintype X] in
theorem cell_pos : 0 < (volume (fundamentalDomain (latticeBasis K))).toReal := by
  classical
  rw [volume_fundamentalDomain_latticeBasis]
  refine ENNReal.toReal_pos (mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)) ?_)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)) ENNReal.coe_ne_top)
  exact ENNReal.coe_ne_zero.2 (by rw [Ne, NNReal.sqrt_eq_zero]; exact nnnorm_ne_zero_iff.2 (by exact_mod_cast discr_ne_zero K))

theorem weight_inf (w : InfinitePlace K) : (Place.inf w).weight = mult w / (Module.finrank ℚ K : ℝ) := by
  rw [Place.weight, Place.deg_inf]

/-- `[K : ℚ] · arch T = Σ_w m_w log |T|_w`. -/
theorem finrank_mul_arch (T : X → K) :
    (Module.finrank ℚ K : ℝ) * Price.arch T = ∑ w, (mult w : ℝ) * Real.log (len T w) := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [Price.arch, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [weight_inf, len]
  field_simp

/-- **The line of `T` has Arakelov degree `−[K : ℚ] · arch T`.** -/
theorem lineDeg_eq {T : X → K} (hT : T ≠ 0) : lineDeg T = -((Module.finrank ℚ K : ℝ) * Price.arch T) := by
  have hpos : 0 < ∏ w, len T w ^ mult w := Finset.prod_pos fun w _ => pow_pos (archEu_pos w hT) _
  rw [lineDeg, MeasureTheory.Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), det_stretch,
    abs_of_pos hpos, Real.log_mul hpos.ne' cell_pos.ne', Real.log_prod (f := fun w => len T w ^ mult w) (fun w _ => (pow_pos (archEu_pos w hT) _).ne'),
    finrank_mul_arch]
  simp only [Real.log_pow]
  ring

/-- Multiplying `T` by `a ≠ 0` lowers the degree of its line by `log |N(a)|`. -/
theorem lineDeg_smul {T : X → K} (hT : T ≠ 0) {a : K} (ha : a ≠ 0) :
    lineDeg (a • T) = lineDeg T - Real.log |Algebra.norm ℚ a| := by
  have haT : a • T ≠ 0 := smul_ne_zero ha hT
  rw [lineDeg_eq haT, lineDeg_eq hT, finrank_mul_arch, finrank_mul_arch, ← Rat.cast_abs, ← prod_eq_abs_norm,
    Real.log_prod (fun w _ => (pow_pos (w.pos_iff.2 ha) _).ne')]
  · have : ∀ w : InfinitePlace K, (mult w : ℝ) * Real.log (len (a • T) w) =
        (mult w : ℝ) * Real.log (len T w) + Real.log (w a ^ mult w) := fun w => by
      rw [len, archEu_smul, Real.log_mul (w.pos_iff.2 ha).ne' (archEu_pos w hT).ne', Real.log_pow, len]; ring
    rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_add_distrib]
    ring

end Line

/-! ## 4. The product formula of the zeros, over every number field -/

/-- **The zeros' product formula as an Arakelov degree, over every number field.** One cold price on `ℚ̄` serves every number field
`K ⊂ ℚ̄` and every nonzero integral tensor over `K` on any layout: over any finite set of finite places and at any `t > 0`, the weighted
total drop is at most `t` times minus the Arakelov degree of the line of the tensor, over `[K : ℚ]`. -/
theorem zeros_arakelov_field : ∃ H : ColdPrice (AlgebraicClosure ℚ),
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicClosure ℚ) {X : Type} [Fintype X] (L : Layout Plane X) {T : X → K},
      T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) → ∀ (s : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, H.Sample i t v,
          ∑ v : s, v.val.place.weight * (H.real L (i ∘ T) - (P v).price.real L (i ∘ T)) ≤
            t * (-lineDeg T / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf (AlgebraicClosure ℚ)
  refine ⟨H, fun K _ _ i {X} _ L {T} hT hi s {t} ht => ?_⟩
  obtain ⟨P, hP⟩ := hH i L hT hi s ht
  refine ⟨P, ?_⟩
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [lineDeg_eq hT, neg_neg, mul_div_cancel_left₀ _ hn]
  have e : ∑ v : s, v.val.place.weight * (H.real L (i ∘ T) - (P v).price.real L (i ∘ T)) =
      -∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith

/-! ## 5. Whole numbers of `K`: the balance is exact -/

/-- **The scalar law at any place.** Multiplying a tensor `T ≠ 0` by `c ≠ 0` lowers its price at `v` by `−log v(c)`. -/
theorem drop_smul {S F X : Type} [Field F] [Finite X] {v : AbsoluteValue F ℝ} (P : FlexPrice S v) (L : Layout S X) {T : X → F}
    (hT : T ≠ 0) {c : F} (hc : c ≠ 0) : P.real L T - P.real L (c • T) = -Real.log (v c) := by
  have hv : v c ≠ 0 := v.ne_zero_iff.2 hc
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.1 (show P.val L T ≠ ⊥ by rw [Ne, P.val_eq_bot]; exact hT)
  have h2 : P.real L (c • T) = Real.log (v c) + r := by
    unfold FlexPrice.real; rw [P.val_smul, ← hr, logBot, if_neg hv]; rfl
  have h3 : P.real L T = r := by unfold FlexPrice.real; rw [← hr]; rfl
  rw [h2, h3]; ring

/-- **The balance over `K`, exactly.** Multiply a tensor `T ≠ 0` over `K`, on any layout, by `a ∈ Kˣ`, with a price at every finite place.
The prices lost at the finite places, weighed, are the degree that the line of `T` loses, over `[K : ℚ]`, and that is
`log |N(a)| / [K : ℚ]`. -/
theorem field_balance {S X : Type} [Fintype X]
    (P : ∀ v : OAI.NumberTheory.Transcendence.Arith.FinPlace K, FlexPrice S (FinPlace.abv v)) (L : Layout S X) {T : X → K}
    (hT : T ≠ 0) {a : K} (ha : a ≠ 0) :
    ∑ᶠ v : OAI.NumberTheory.Transcendence.Arith.FinPlace K, (Place.fin v).weight * ((P v).real L T - (P v).real L (a • T)) =
      (lineDeg T - lineDeg (a • T)) / (Module.finrank ℚ K : ℝ) ∧
    lineDeg T - lineDeg (a • T) = Real.log |Algebra.norm ℚ a| := by
  have hdeg : lineDeg T - lineDeg (a • T) = Real.log |Algebra.norm ℚ a| := by rw [lineDeg_smul hT ha]; ring
  refine ⟨?_, hdeg⟩
  have hsupp : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv a)) := by
    refine (Place.hasFiniteMulSupport ha).subset fun v hv e => hv ?_
    change v.weight * Real.log (v.abv a) = 0
    rw [show v.abv a = 1 from e, Real.log_one, mul_zero]
  have hpf := Place.product_formula a
  rw [Place.finsum_split hsupp] at hpf
  have hterm : ∀ v : OAI.NumberTheory.Transcendence.Arith.FinPlace K,
      (Place.fin v).weight * ((P v).real L T - (P v).real L (a • T)) =
        -((Place.fin v).weight * Real.log ((Place.fin v).abv a)) := fun v => by
    rw [drop_smul (P v) L hT ha, Place.abv_fin]; ring
  rw [finsum_congr hterm, finsum_neg_distrib, hdeg]
  have hinf : ∑ w : InfinitePlace K, (Place.inf w).weight * Real.log ((Place.inf w).abv a) =
      Real.log |Algebra.norm ℚ a| / (Module.finrank ℚ K : ℝ) := by
    rw [← Rat.cast_abs, ← prod_eq_abs_norm, Real.log_prod (fun w _ => (pow_pos (w.pos_iff.2 ha) _).ne'), Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [weight_inf, Real.log_pow]
    change (mult w : ℝ) / _ * Real.log (w a) = _
    ring
  linarith

/-! ## 6. The four closing steps -/

/-- **The zeros' product formula over every number field, and the closing steps of the rank, Beal and abc, are four statements about
Arakelov degree.** -/
theorem four_arakelov_field :
    type_of% zeros_arakelov_field ∧ type_of% @RH.MeetIntegers.IntegerLegs.quot_arakelov ∧
      type_of% @RH.MeetIntegers.IntegerLegs.flag_arakelov ∧ type_of% @RH.MeetIntegers.IntegerLegs.frey_arakelov :=
  ⟨zeros_arakelov_field, @RH.MeetIntegers.IntegerLegs.quot_arakelov, @RH.MeetIntegers.IntegerLegs.flag_arakelov,
    @RH.MeetIntegers.IntegerLegs.frey_arakelov⟩

end RH.ZerosBalance.Fields
