import Vendor.Whole.Dec25.CircleBox.Physical
import Vendor.Whole.Dec25.GrassmannLevels.GramForm
import Vendor.Whole.Dec25.PatchGap.SlabSU2
import Vendor.Whole.Dec25.PictureJoins.WalkRatio
import Vendor.Whole.Dec25.RootIILimit.FlipGap
import Vendor.Whole.Dec25.WeakCoupling.OneStep

/-!
# One lemma for the price per transfer: the Brandt walk, the gravity lattice, Yang–Mills

Three bodies of the tree have a symmetric step `T` with a vacuum, `T Ω = λ Ω`, `‖Ω‖ = 1`, and a ratio `r`: `‖T f‖ ≤ r λ ‖f‖` for
`f ⊥ Ω`. The price per transfer is

  `(1 - r) λ (‖x‖² - |⟪Ω, x⟫|²) ≤ λ ‖x‖² - re ⟪x, T x⟫` for every `x`:

(the gap) times (the weight of `x` off the vacuum) is at most (what `x` loses in one step).

* `price_of_ratio`: the lemma, over `ℝ` or `ℂ`, for every real `r` and every real `λ`. Self-adjointness is a separate hypothesis, since
  neither `HasRatio` nor `HasRatioK` contains it, and the lemma is false without it: `T = [[1, 1/2], [0, 0]]`, `Ω = e₁`, `r = 1/2`,
  `x = (10, 1)` has `1/2` on the left and `-4` on the right (`price_needs_symmetry`). `HasRatioK.price`, `HasRatio.price`: from the definitions, where `λ` and `Ω`
  stay under the `∃`.
* `ratio_iff_price`: for a **positive** step the price is the ratio. No compactness, no completeness, no sign of `r` or `λ`. Positivity is
  needed: `T = diag(1, -9/10)`, `Ω = e₁` satisfies the price with `r = 0` and not the ratio with `r = 0`
  (`ratio_needs_positivity`).
* **Brandt walk.** `halfStep_price`, with `1 - r = (√q - 1)²/(q + 1)`; `brandt_price_every_level`, from
  `brandt_hasRatio_every_level_supplied`, and `brandt_price_vacuum_every_level`, where `Ω` is the constant observable and `λ = 1`: at every
  prime level `p` with a constant that depends on `ℓ` only. `walk_var_eq`, `walk_loss_eq`: the two sides are `Walk.var` and `Walk.loss` in
  the frame of the masses, so `halfStep_price` is `HalfStepFamily.poincare` in another frame (`halfStep_poincare` reads it back). The
  Brandt step is not positive (level 11, `q = 2`: eigenvalue `-2/3`), so the converse is not applied to it.
* **Gravity lattice.** `heat_price`: the Euclidean evolution of `N` tables for a time `t` at the rate `c`; `heat_ratio_iff_price`, the
  converse, since the evolution is positive (`re_inner_heat_nonneg`); `heat_price_uniform`: one constant `1 - e^{-γ}` for every number of
  tables at weak coupling, from `weakGap`; `heat_flip_price`: for a state of norm one the weight on the left is `flipProb` (the left side is `(1 − e^{−t c · gap}) · flipProb`); `heat_loss_le`: the loss
  in a time `t` is at most `t c` times the heat `enN`.
* **Yang–Mills**, 4D lattice. `ym_price`: `SU(2)`, `0 ≤ β ≤ 2/5`, one constant `1 - patchR > 0` for every side `L ≥ 3`;
  `transfer_ratio_iff_price`; `uniformGap_iff_price`: for every `N` and `β ≥ 0`, `UniformGap N β` holds exactly when there is one price
  `c > 0` for all large volumes.

What this says and does not say. The lemma transports a hypothesis: a ratio goes in and a price comes out, and it creates no gap. All the
content of the instances is in `weakGap` (gravity, for the statement uniform in the number of tables; at one coupling, the gap of that lattice), the bound of Ramanujan (`RH.FltInputs.ramanujan_every_level`, Brandt) and
`slabLoss_su2` (Yang–Mills). No constant passes from one body to another: about `9 · 10⁻⁷` for Yang–Mills, `0.057` for the walk at
`ℓ = 2`, `1 - e^{-γ}` with an unnamed `γ` for gravity, each relative to its own `λ`, which for Yang–Mills depends on `L`. `uniformGap_iff_price` is a
rewording of `UniformGap`; it proves no coupling that was not proved. The gravity instance is at a fixed rate `c = 1` and weak coupling, not
along the couplings of a continuum limit (there `CircleBox.CircleUniformGap` would be needed; the tree has it only under
`CircleSmallBox`).

The general form was in the tree before. `RH.GravityLaw.RootIILimit.gap_form` (`SeedGap.lean`, a Hamiltonian given by a closed form) and
`YangMills.Walk.poincare` (`Vendor/Nov17/LatticeClasses.lean`, a walk in coordinates) are the proof of `price_of_ratio` written twice:
split off the vacuum, bound the form on the rest. `R35.Block.curvature_gap` (`SethWilsonNotes/.../BCGap.lean`) has the same conclusion for
`A = λ - T`, from another hypothesis (`ρ ⟪x, A x⟫ ≤ ‖A x‖²`) and by another argument (Cauchy–Schwarz for a positive form, then the closure
of the range); its first step is the one behind the converse here. ym_gap has it for kernels, at another pin
(`gap_iff_poincare`, `poincare_variance`, `slice_gap_iff_poincare`, `.lake/ym_gap/YMGap/SpectralTriple.lean`). One half off `Ω` is
`RH.MagneticPath.HasRatio.form`; a converse for compact steps with a prior ratio is `hasRatio_of_form`. `gap_flip_le_heat`
(`FlipHeat.lean`) is not derived here: its Hamiltonian is unbounded, and `gap_form` proves it directly. Other rewordings of `UniformGap`:
`uniformGap_iff_oneSided` (`TransferCluster/OneSided.lean`), `uniformGap_iff_no_negPlane` (`YmChainJoins/KreinPencil.lean`). Every other
`HasRatio` theorem of the tree for a symmetric step (`RH.OneBox.transfer_hasRatio_of_box` for one) gives its price by `HasRatio.price`.

How thin. `price_of_ratio` is a split `x = g + ⟪Ω, x⟫ Ω` and Cauchy–Schwarz. `ratio_iff_price` is one evaluation of the positive form, at
`T f - r λ f`. The instances are applications. Not vacuous: the ratios are proved for the gravity lattice at weak coupling and for the Brandt step at every prime level; `halfStep_price` and `halfStep_poincare` take `F.Ramanujan` as a hypothesis, and the Yang–Mills statements are equivalences that prove no ratio. At the prime levels 2, 3, 5, 7 and 13 there is one supersingular class and the Brandt price reads `0 ≤ 0`.

Used by name: `HasRatioK`, `hasRatioK_real` (`CircleBox/Physical.lean`), `HasRatio` (`TransferOperator/KernelGap.lean`),
`GramForm.norm_sq_add_smul_of_orth` (`GrassmannLevels/GramForm.lean`); `halfStepCLM`, `halfStepCLM_symm`, `halfStepCLM_vacuum`,
`halfStepCLM_frame`, `inner_frame`, `vacuum`, `norm_vacuum`, `norm_halfStepCLM_le`, `nonempty_ssPlaces`,
`brandt_hasRatio_every_level_supplied` (`PictureJoins/WalkRatio.lean`), `one_sub_r_vendored`, `loss_eq_vendored` (`Vendor/Nov17`),
`ramanujan_every_level` (`FltInputs/EveryLevel.lean`); `heat`, `vac`, `norm_vac`, `heat_symm`, `heat_add`, `heat_vac`, `heat_gap`,
`heat_eigen` (`ManyPoints/`), `weakGap` (`FlipGap.lean`), `flipProb`, `hasSum_norm_sq`, `heat_hasSum` (`FlipHeat.lean`);
`two_fifths_hasRatio`, `patchR_lt_one` (`PatchGap/`), `transferW_wilson` (`WeakCoupling/OneStep.lean`), `transfer_symm`, `transfer_nonneg`,
`UniformGap` (`TransferOperator/`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

-- an import makes the classical instances global
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.PictureJoins

open RH.TransferOperator (HasRatio)
open RH.GravityLaw.CircleBox (HasRatioK hasRatioK_real)
open YangMills (HalfStepFamily)

/-! ## 1. The lemma and its converse -/

section general

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The weight off the vacuum is not negative. -/
theorem off_vacuum_nonneg {Ω : H} (hΩ : ‖Ω‖ = 1) (x : H) : 0 ≤ ‖x‖ ^ 2 - ‖inner 𝕜 Ω x‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := 𝕜) Ω x
  rw [hΩ, one_mul] at h
  exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- **The price per transfer.** For a symmetric step `T` with `T Ω = λ Ω`, `‖Ω‖ = 1`, and the ratio `r` off `Ω`, the loss of any vector in
one step is at least `(1 - r) λ` times its weight off `Ω`. No sign of `r` or `λ` is asked. -/
theorem price_of_ratio {T : H →L[𝕜] H} (hs : (T : H →ₗ[𝕜] H).IsSymmetric) {lam r : ℝ} {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hT : T Ω = (lam : 𝕜) • Ω) (hf : ∀ f, inner 𝕜 Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) (x : H) :
    (1 - r) * lam * (‖x‖ ^ 2 - ‖inner 𝕜 Ω x‖ ^ 2) ≤ lam * ‖x‖ ^ 2 - RCLike.re (inner 𝕜 x (T x)) := by
  have hs' : ∀ u v, inner 𝕜 (T u) v = inner 𝕜 u (T v) := hs
  obtain ⟨a, ha⟩ : ∃ a : 𝕜, a = inner 𝕜 Ω x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : H, g = x - a • Ω := ⟨_, rfl⟩
  have hΩΩ : inner 𝕜 Ω Ω = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  have h0 : inner 𝕜 Ω g = 0 := by rw [hg, inner_sub_right, inner_smul_right, hΩΩ, mul_one, ha, sub_self]
  have h0' : inner 𝕜 g Ω = 0 := by rw [← inner_conj_symm, h0, map_zero]
  have hx : x = g + a • Ω := by rw [hg, sub_add_cancel]
  have hn : ‖x‖ ^ 2 = ‖g‖ ^ 2 + ‖a‖ ^ 2 := by
    rw [hx, RH.GrassmannLevels.GramForm.norm_sq_add_smul_of_orth h0, hΩ]; ring
  have h1 : inner 𝕜 Ω (T g) = 0 := by rw [← hs', hT, inner_smul_left, h0, mul_zero]
  have e : inner 𝕜 x (T x) = inner 𝕜 g (T g) + ((lam * ‖a‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hx, map_add, map_smul, hT, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, h1,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, h0', hΩΩ]
    have h2 : (starRingEnd 𝕜) a * a = ((‖a‖ ^ 2 : ℝ) : 𝕜) := by rw [RCLike.conj_mul]; push_cast; rfl
    push_cast at h2 ⊢
    linear_combination (lam : 𝕜) * h2
  have h3 : RCLike.re (inner 𝕜 g (T g)) ≤ r * lam * ‖g‖ ^ 2 := by
    refine (re_inner_le_norm g (T g)).trans ((mul_le_mul_of_nonneg_left (hf g h0) (norm_nonneg g)).trans_eq ?_)
    ring
  rw [e, map_add, RCLike.ofReal_re, ← ha, hn]
  linarith

/-- **The price from the definition of the ratio** (`HasRatioK`), for a symmetric step. The eigenvalue and the vacuum are those of the
definition, so they stay under the `∃`. -/
theorem HasRatioK.price {T : H →L[𝕜] H} (hs : (T : H →ₗ[𝕜] H).IsSymmetric) {r : ℝ} (h : HasRatioK 𝕜 T r) :
    ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ T Ω = (lam : 𝕜) • Ω ∧
      ∀ x, (1 - r) * lam * (‖x‖ ^ 2 - ‖inner 𝕜 Ω x‖ ^ 2) ≤ lam * ‖x‖ ^ 2 - RCLike.re (inner 𝕜 x (T x)) := by
  obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := h
  exact ⟨lam, Ω, hl, hΩ, hT, price_of_ratio hs hΩ hT hf⟩

/-- **For a positive step the price is the ratio.** The step back: for `f ⊥ Ω` the price bounds the form of `T` at `f` and at `T f`, which is
also off `Ω`, by `c = r λ`; the form at `T f - c f` is not negative, and that is `‖T f‖ ≤ c ‖f‖`. -/
theorem ratio_iff_price {T : H →L[𝕜] H} (hs : (T : H →ₗ[𝕜] H).IsSymmetric) (hpos : ∀ f, 0 ≤ RCLike.re (inner 𝕜 f (T f)))
    {lam r : ℝ} {Ω : H} (hΩ : ‖Ω‖ = 1) (hT : T Ω = (lam : 𝕜) • Ω) :
    (∀ f, inner 𝕜 Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) ↔
      ∀ x, (1 - r) * lam * (‖x‖ ^ 2 - ‖inner 𝕜 Ω x‖ ^ 2) ≤ lam * ‖x‖ ^ 2 - RCLike.re (inner 𝕜 x (T x)) := by
  refine ⟨price_of_ratio hs hΩ hT, fun h f hf => ?_⟩
  have hs' : ∀ u v, inner 𝕜 (T u) v = inner 𝕜 u (T v) := hs
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = r * lam := ⟨_, rfl⟩
  have key : ∀ u, inner 𝕜 Ω u = 0 → RCLike.re (inner 𝕜 u (T u)) ≤ c * ‖u‖ ^ 2 := fun u hu => by
    have := h u
    rw [hu, norm_zero] at this
    rw [hc]; linarith
  have hTf : inner 𝕜 Ω (T f) = 0 := by rw [← hs', hT, inner_smul_left, hf, mul_zero]
  have k1 := key f hf
  have k2 := key (T f) hTf
  have k0 := hpos f
  -- the form of `T` at `T f - t f`
  have form : ∀ t : ℝ, 0 ≤ RCLike.re (inner 𝕜 (T f) (T (T f))) - 2 * t * ‖T f‖ ^ 2 + t ^ 2 * RCLike.re (inner 𝕜 f (T f)) := fun t => by
    have h1 := hpos (T f - (t : 𝕜) • f)
    have h2 : inner 𝕜 (T f - (t : 𝕜) • f) (T (T f - (t : 𝕜) • f)) =
        inner 𝕜 (T f) (T (T f)) - ((2 * t * ‖T f‖ ^ 2 : ℝ) : 𝕜) + ((t ^ 2 : ℝ) : 𝕜) * inner 𝕜 f (T f) := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, ← hs' f (T f), inner_self_eq_norm_sq_to_K, RCLike.conj_ofReal]
      push_cast
      ring
    rw [h2, map_add, map_sub, RCLike.ofReal_re, RCLike.re_ofReal_mul] at h1
    exact h1
  rw [← hc]
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · have hf0 : ‖f‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖f‖]
    have hf1 : f = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hf0)
    simp [hf1]
  · have h1 := form 1
    rw [hc0, zero_mul] at k1 k2
    have h2 : ‖T f‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T f‖]
    rw [hc0, zero_mul, pow_eq_zero_iff two_ne_zero |>.1 h2]
  · have h1 := form c
    have h2 : c ^ 2 * RCLike.re (inner 𝕜 f (T f)) ≤ c ^ 2 * (c * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left k1 (sq_nonneg c)
    have h3 : c * ‖T f‖ ^ 2 ≤ c * (c * ‖f‖) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (le_of_mul_le_mul_left h3 hc0)

end general

/-- `HasRatioK.price` for the ratio of the Yang–Mills transfer operator, on a real space. -/
theorem HasRatio.price {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H}
    (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {r : ℝ} (h : HasRatio T r) :
    ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ T Ω = lam • Ω ∧
      ∀ x, (1 - r) * lam * (‖x‖ ^ 2 - inner ℝ Ω x ^ 2) ≤ lam * ‖x‖ ^ 2 - inner ℝ x (T x) := by
  obtain ⟨lam, Ω, hl, hΩ, hT, hp⟩ := HasRatioK.price hs ((hasRatioK_real T r).2 h)
  refine ⟨lam, Ω, hl, hΩ, hT, fun x => ?_⟩
  have := hp x
  rwa [Real.norm_eq_abs, sq_abs] at this

/-- **Symmetry is needed in `price_of_ratio`**: `T = [[1, 1/2], [0, 0]]`, `Ω = e₁`, `λ = 1`, `r = 1/2` has the ratio, and the price fails at
`x = (10, 1)`: `1/2` on the left, `-4` on the right. -/
theorem price_needs_symmetry : ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (Ω x : EuclideanSpace ℝ (Fin 2)),
    ‖Ω‖ = 1 ∧ T Ω = (1 : ℝ) • Ω ∧ (∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ 1 / 2 * 1 * ‖f‖) ∧
      1 * ‖x‖ ^ 2 - inner ℝ x (T x) < (1 - 1 / 2) * 1 * (‖x‖ ^ 2 - inner ℝ Ω x ^ 2) := by
  have hT : ∀ (f : EuclideanSpace ℝ (Fin 2)), Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![1, 1 / 2; 0, 0] f =
      !₂[f 0 + 1 / 2 * f 1, 0] := fun f => by
    ext i
    change ∑ j, (!![1, 1 / 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j * f j = _
    fin_cases i <;> simp [Fin.sum_univ_two]
  refine ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![1, 1 / 2; 0, 0], !₂[1, 0], !₂[10, 1], ?_, ?_, fun f hf => ?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · rw [hT]; ext i; fin_cases i <;> simp
  · have h0 : f 0 = 0 := by simpa [PiLp.inner_apply, Fin.sum_univ_two] using hf
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [hT, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h0]
    norm_num
    nlinarith [sq_nonneg (f 1)]
  · rw [hT, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    norm_num

/-- **Positivity is needed in the converse**: `T = diag(1, -9/10)`, `Ω = e₁`, `λ = 1` is symmetric and has the price with `r = 0`, and it
does not have the ratio `0`. -/
theorem ratio_needs_positivity : ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (Ω : EuclideanSpace ℝ (Fin 2)),
    (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧ ‖Ω‖ = 1 ∧ T Ω = (1 : ℝ) • Ω ∧
      (∀ x, (1 - 0) * 1 * (‖x‖ ^ 2 - inner ℝ Ω x ^ 2) ≤ 1 * ‖x‖ ^ 2 - inner ℝ x (T x)) ∧
      ¬ ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ 0 * 1 * ‖f‖ := by
  have hT : ∀ (f : EuclideanSpace ℝ (Fin 2)), Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![1, 0; 0, -(9 / 10)] f =
      !₂[f 0, -(9 / 10) * f 1] := fun f => by
    ext i
    change ∑ j, (!![1, 0; 0, -(9 / 10)] : Matrix (Fin 2) (Fin 2) ℝ) i j * f j = _
    fin_cases i <;> simp [Fin.sum_univ_two]
  refine ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![1, 0; 0, -(9 / 10)], !₂[1, 0], fun u v => ?_, ?_, ?_, fun x => ?_, fun h => ?_⟩
  · show inner ℝ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![1, 0; 0, -(9 / 10)] u) v =
      inner ℝ u (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![1, 0; 0, -(9 / 10)] v)
    rw [hT, hT]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · rw [hT]; ext i; fin_cases i <;> simp
  · rw [hT, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    simp
    nlinarith [sq_nonneg (x 1)]
  · have h1 := h !₂[0, 1] (by simp [PiLp.inner_apply, Fin.sum_univ_two])
    rw [zero_mul, zero_mul] at h1
    have h2 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) => f 1) ((hT _).symm.trans (norm_le_zero_iff.1 h1))
    norm_num at h2

/-! ## 2. The Brandt walk -/

section walk

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The price of the Brandt half-step**: with the bound of Ramanujan the loss of an observable in one averaged half-step is at least
`(√q - 1)²/(q + 1)` times its weight off the constants. -/
theorem halfStep_price [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (f : EuclideanSpace ℝ ι) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * (‖f‖ ^ 2 - inner ℝ (vacuum F) f ^ 2) ≤ ‖f‖ ^ 2 - inner ℝ f (halfStepCLM F f) := by
  have h := price_of_ratio (𝕜 := ℝ) (halfStepCLM_symm F) (lam := 1) (r := F.r) (norm_vacuum F)
    (by rw [halfStepCLM_vacuum]; simp) (fun g hg => by simpa using norm_halfStepCLM_le F hR g hg) f
  rw [F.one_sub_r_vendored, mul_one, one_mul, Real.norm_eq_abs, sq_abs] at h
  exact h

omit [DecidableEq ι] in
/-- The weight off the vacuum is the variance of the walk, in the frame of the masses. -/
theorem walk_var_eq (F : HalfStepFamily ι) (u : ι → ℝ) :
    F.walk.var u = ‖(WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * u i : EuclideanSpace ℝ ι)‖ ^ 2 -
      inner ℝ (vacuum F) (WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * u i) ^ 2 := by
  have hM : 0 ≤ ∑ k, F.mass k := Finset.sum_nonneg fun i _ => (F.mass_pos i).le
  rw [← real_inner_self_eq_norm_sq, vacuum, inner_frame, inner_frame]
  have e : ∑ i, F.mass i * ((Real.sqrt (∑ k, F.mass k))⁻¹ * u i) = (Real.sqrt (∑ k, F.mass k))⁻¹ * ∑ i, F.mass i * u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, mul_pow, inv_pow, Real.sq_sqrt hM]
  show ∑ i, F.mass i * (u i * u i) - (∑ i, F.mass i * u i) ^ 2 / ∑ i, F.mass i = _
  rw [div_eq_inv_mul]

/-- The loss in one step is the Dirichlet form of the walk, in the frame of the masses. -/
theorem walk_loss_eq (F : HalfStepFamily ι) (u : ι → ℝ) :
    F.walk.loss u = ‖(WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * u i : EuclideanSpace ℝ ι)‖ ^ 2 -
      inner ℝ (WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * u i)
        (halfStepCLM F (WithLp.toLp 2 fun i => Real.sqrt (F.mass i) * u i)) := by
  have hstep : ∀ i, F.walk.step u i = (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) := fun i => by
    show ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j = _
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [halfStepCLM_frame, ← real_inner_self_eq_norm_sq, inner_frame, inner_frame, F.walk.loss_eq_vendored]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [pow_two]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [hstep]; rfl

/-- `YangMills.HalfStepFamily.poincare` read back from `halfStep_price` through the two dictionaries: the same inequality. -/
theorem halfStep_poincare [Nonempty ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (u : ι → ℝ) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * F.walk.var u ≤ F.walk.loss u := by
  rw [walk_var_eq, walk_loss_eq]
  exact halfStep_price F hR _

end walk

section everyLevel

open ModularCurve

/-- `1 - 2√ℓ/(ℓ + 1) = (√ℓ - 1)²/(ℓ + 1)`. -/
theorem one_sub_ratio (ℓ : ℕ) : 1 - 2 * Real.sqrt ℓ / ((ℓ : ℝ) + 1) = (Real.sqrt ℓ - 1) ^ 2 / ((ℓ : ℝ) + 1) := by
  have hq : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have h : Real.sqrt ℓ ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  field_simp
  linear_combination (-1 : ℝ) * h

/-- **The price of the supersingular Hecke step at every prime level**, from `brandt_hasRatio_every_level_supplied`. The constant
`(√ℓ - 1)²/(ℓ + 1) > 0` does not depend on the level `p`. -/
theorem brandt_price_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    0 < (Real.sqrt (ℓ : ℕ) - 1) ^ 2 / (((ℓ : ℕ) : ℝ) + 1) ∧
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      ∃ (lam : ℝ) (Ω : EuclideanSpace ℝ ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))),
        0 < lam ∧ ‖Ω‖ = 1 ∧ halfStepCLM F Ω = lam • Ω ∧
        ∀ x, (Real.sqrt (ℓ : ℕ) - 1) ^ 2 / (((ℓ : ℕ) : ℝ) + 1) * lam * (‖x‖ ^ 2 - inner ℝ Ω x ^ 2) ≤
          lam * ‖x‖ ^ 2 - inner ℝ x (halfStepCLM F x) := by
  obtain ⟨F, hq, hc, hm, hr, h1⟩ := brandt_hasRatio_every_level_supplied p hp A hA ℓ hℓp
  have h := HasRatio.price (halfStepCLM_symm F) hr
  rw [one_sub_ratio] at h
  exact ⟨by rw [← one_sub_ratio]; linarith, F, hq, hc, hm, h⟩

/-- **The same with the vacuum named**: `Ω` is the constant observable `vacuum F` and `λ = 1`. The bound of Ramanujan is
`RH.FltInputs.ramanujan_every_level`, as in `brandt_hasRatio_every_level`. -/
theorem brandt_price_vacuum_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      ∀ x : EuclideanSpace ℝ ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
        (Real.sqrt (ℓ : ℕ) - 1) ^ 2 / (((ℓ : ℕ) : ℝ) + 1) * (‖x‖ ^ 2 - inner ℝ (vacuum F) x ^ 2) ≤
          ‖x‖ ^ 2 - inner ℝ x (halfStepCLM F x) := by
  have := nonempty_ssPlaces p hp A hA
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  refine ⟨F, hq, hc, hm, fun x => ?_⟩
  have h := halfStep_price F hR x
  rwa [hq] at h

end everyLevel

/-! ## 3. The gravity lattice -/

section gravity

open RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit
open scoped NNReal InnerProductSpace ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)

/-- Off the vacuum the Euclidean evolution shrinks by `e^{-t c gap}`: `heat_gap` at a vector orthogonal to the vacuum. -/
theorem norm_heat_le_of_orth (c t : ℝ≥0) (f : HN N) (hf : ⟪vac T N hε, f⟫_ℂ = 0) :
    ‖heat T N hε c t f‖ ≤ Real.exp (-(t * c * (lamN T N 1 ε - lamN T N 0 ε))) * 1 * ‖f‖ := by
  have h := heat_gap T N hε c t f
  rwa [hf, zero_smul, sub_zero, ← mul_one (Real.exp _)] at h

/-- **The price of the Euclidean evolution of `N` tables**, for a time `t` at the rate `c`. -/
theorem heat_price (c t : ℝ≥0) (x : HN N) :
    (1 - Real.exp (-(t * c * (lamN T N 1 ε - lamN T N 0 ε)))) * (‖x‖ ^ 2 - ‖⟪vac T N hε, x⟫_ℂ‖ ^ 2) ≤
      ‖x‖ ^ 2 - (⟪x, heat T N hε c t x⟫_ℂ).re := by
  have h := price_of_ratio (𝕜 := ℂ) (T := heat T N hε c t) (fun F G => heat_symm T N hε c t F G) (lam := 1) (norm_vac T N hε)
    (by rw [heat_vac]; simp) (norm_heat_le_of_orth T N hε c t) x
  rw [mul_one, one_mul] at h
  exact h

/-- The Euclidean evolution is a positive operator: it is the square of the evolution for half the time. -/
theorem re_inner_heat_nonneg (c t : ℝ≥0) (x : HN N) : 0 ≤ (⟪x, heat T N hε c t x⟫_ℂ).re := by
  have h : heat T N hε c t x = heat T N hε c (t / 2) (heat T N hε c (t / 2) x) := by rw [heat_add, add_halves]
  rw [h, ← heat_symm]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- **For the gravity lattice too the price is the ratio**: the converse applies, since the evolution is positive. -/
theorem heat_ratio_iff_price (c t : ℝ≥0) (r : ℝ) :
    (∀ f, ⟪vac T N hε, f⟫_ℂ = 0 → ‖heat T N hε c t f‖ ≤ r * ‖f‖) ↔
      ∀ x, (1 - r) * (‖x‖ ^ 2 - ‖⟪vac T N hε, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 - (⟪x, heat T N hε c t x⟫_ℂ).re := by
  have h := ratio_iff_price (𝕜 := ℂ) (T := heat T N hε c t) (fun F G => heat_symm T N hε c t F G)
    (re_inner_heat_nonneg T N hε c t) (lam := 1) (r := r) (norm_vac T N hε) (by rw [heat_vac]; simp)
  simp only [mul_one, one_mul] at h
  exact h

/-- **One price for every number of tables at weak coupling**, from `weakGap`: evolution for one unit of time at the rate `1`. -/
theorem heat_price_uniform : ∃ ε₀ γ : ℝ, 0 < ε₀ ∧ 0 < γ ∧ ∀ (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε), ε ≤ ε₀ → ∀ x : HN (n + 1),
    (1 - Real.exp (-γ)) * (‖x‖ ^ 2 - ‖⟪vac T (n + 1) hε, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 - (⟪x, heat T (n + 1) hε 1 1 x⟫_ℂ).re := by
  obtain ⟨ε₀, γ, h0, hγ, h⟩ := weakGap T
  refine ⟨ε₀, γ, h0, hγ, fun n ε hε h1 x => le_trans ?_ (heat_price T (n + 1) hε 1 1 x)⟩
  refine mul_le_mul_of_nonneg_right ?_ (off_vacuum_nonneg (𝕜 := ℂ) (norm_vac T (n + 1) hε) x)
  have h2 : γ ≤ lamN T (n + 1) 1 ε - lamN T (n + 1) 0 ε := h n ε hε h1
  have h3 : Real.exp (-(((1 : ℝ≥0) : ℝ) * ((1 : ℝ≥0) : ℝ) * (lamN T (n + 1) 1 ε - lamN T (n + 1) 0 ε))) ≤ Real.exp (-γ) :=
    Real.exp_le_exp.2 (by push_cast; linarith)
  linarith

/-- For a state of norm one the weight off the vacuum is the probability of having flipped, `flipProb`. -/
theorem heat_flip_price {n : ℕ} (c t : ℝ≥0) {x : HN (n + 1)} (hx : ‖x‖ = 1) :
    (1 - Real.exp (-(t * c * gapN T n ε))) * flipProb T n hε x ≤ 1 - (⟪x, heat T (n + 1) hε c t x⟫_ℂ).re := by
  have h := heat_price T (n + 1) hε c t x
  rw [hx, one_pow] at h
  exact h

/-- **The loss in a time `t` is at most `t c` times the heat** of the state, from `1 - e^{-s} ≤ s` on every level. -/
theorem heat_loss_le {n : ℕ} (c t : ℝ≥0) (q : QN (n + 1)) :
    ‖embN (n + 1) q‖ ^ 2 - (⟪embN (n + 1) q, heat T (n + 1) hε c t (embN (n + 1) q)⟫_ℂ).re ≤ t * c * enN T n ε q := by
  set x := embN (n + 1) q with hx
  have h1 := Complex.hasSum_re ((eigB T (n + 1) hε).hasSum_inner_mul_inner x (heat T (n + 1) hε c t x))
  have h2 : HasSum (fun k => Real.exp (-(t * c * (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε))) * ‖⟪eigB T (n + 1) hε k, x⟫_ℂ‖ ^ 2)
      (⟪x, heat T (n + 1) hε c t x⟫_ℂ).re := by
    refine h1.congr_fun fun k => ?_
    rw [← heat_symm, heat_eigen T (n + 1) hε c t (eigB_eigen T (n + 1) hε k), inner_smul_left, Complex.conj_ofReal,
      ← inner_conj_symm x, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine hasSum_le (fun k => ?_) ((hasSum_norm_sq T n hε x).sub h2) ((heat_hasSum T n hε q).mul_left ((t : ℝ) * c))
  have h3 := Real.one_sub_le_exp_neg (t * c * (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε))
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖⟪eigB T (n + 1) hε k, x⟫_ℂ‖)
  linarith

end gravity

/-! ## 4. Yang–Mills -/

section yangMills

open RH.TransferOperator RH.HurwitzGauge RH.PatchGap

/-- **The price of the Yang–Mills transfer operator** for `SU(2)`, `0 ≤ β ≤ 2/5`: one constant `1 - patchR > 0` for every side `L ≥ 3`,
relative to the top eigenvalue `λ`, which depends on `L`. The gap is `two_fifths_hasRatio`. -/
theorem ym_price {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) :
    0 < 1 - patchR (1395 / 10000) (18 / 100) ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∃ (lam : ℝ) (Ω : L2 (sliceHaar 2 L)), 0 < lam ∧ ‖Ω‖ = 1 ∧ transfer 2 L β Ω = lam • Ω ∧
        ∀ x, (1 - patchR (1395 / 10000) (18 / 100)) * lam * (‖x‖ ^ 2 - inner ℝ Ω x ^ 2) ≤
          lam * ‖x‖ ^ 2 - inner ℝ x (transfer 2 L β x) := by
  refine ⟨sub_pos.2 (patchR_lt_one (by norm_num)), fun L _ hL => ?_⟩
  have h := two_fifths_hasRatio hβ hβ2 L hL
  rw [RH.WeakCoupling.transferW_wilson hβ L] at h
  exact HasRatio.price (transfer_symm 2 L β) h

/-- **For the Yang–Mills step the ratio and the price are one statement**, at every `N`, every side and every `β ≥ 0`. -/
theorem transfer_ratio_iff_price (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (r : ℝ) :
    HasRatio (transfer N L β) r ↔
      ∃ (lam : ℝ) (Ω : L2 (sliceHaar N L)), 0 < lam ∧ ‖Ω‖ = 1 ∧ transfer N L β Ω = lam • Ω ∧
        ∀ x, (1 - r) * lam * (‖x‖ ^ 2 - inner ℝ Ω x ^ 2) ≤ lam * ‖x‖ ^ 2 - inner ℝ x (transfer N L β x) := by
  refine ⟨HasRatio.price (transfer_symm N L β), ?_⟩
  rintro ⟨lam, Ω, hl, hΩ, hT, hp⟩
  refine ⟨lam, Ω, hl, hΩ, hT, (ratio_iff_price (𝕜 := ℝ) (transfer_symm N L β) (transfer_nonneg N L hβ) hΩ hT).2 fun x => ?_⟩
  rw [Real.norm_eq_abs (inner ℝ Ω x), sq_abs]
  exact hp x

/-- **The volume-uniform gap is one price for all large volumes.** `UniformGap N β` holds exactly when there are `c > 0` and `L₀` such that
at every side `L ≥ L₀` the loss of every state in one step is at least `c λ` times its weight off the vacuum. -/
theorem uniformGap_iff_price (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    UniformGap N β ↔ ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ (lam : ℝ) (Ω : L2 (sliceHaar N L)), 0 < lam ∧ ‖Ω‖ = 1 ∧ transfer N L β Ω = lam • Ω ∧
        ∀ x, c * lam * (‖x‖ ^ 2 - inner ℝ Ω x ^ 2) ≤ lam * ‖x‖ ^ 2 - inner ℝ x (transfer N L β x) := by
  constructor
  · rintro ⟨δ, hδ, L₀, h⟩
    exact ⟨1 - Real.exp (-δ), sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ)), L₀, fun L _ hL =>
      (transfer_ratio_iff_price N L hβ _).1 (h L hL)⟩
  · rintro ⟨c, hc, L₀, h⟩
    -- the price may be larger than one; half of it at most is enough
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - min c (1 / 2) := ⟨_, rfl⟩
    have hr0 : 0 < r := by have := min_le_right c (1 / 2); linarith
    have hr1 : r < 1 := by have : 0 < min c (1 / 2) := lt_min hc (by norm_num); linarith
    refine ⟨-Real.log r, neg_pos.2 (Real.log_neg hr0 hr1), L₀, fun L _ hL => ?_⟩
    rw [neg_neg, Real.exp_log hr0]
    obtain ⟨lam, Ω, hl, hΩ, hT, hp⟩ := h L hL
    refine (transfer_ratio_iff_price N L hβ r).2 ⟨lam, Ω, hl, hΩ, hT, fun x => le_trans ?_ (hp x)⟩
    have h0 := off_vacuum_nonneg (𝕜 := ℝ) hΩ x
    rw [Real.norm_eq_abs (inner ℝ Ω x), sq_abs] at h0
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hl.le) h0
    rw [hr, sub_sub_cancel]
    exact min_le_left _ _

end yangMills

end RH.PictureJoins

#print axioms RH.PictureJoins.price_of_ratio
#print axioms RH.PictureJoins.HasRatioK.price
#print axioms RH.PictureJoins.HasRatio.price
#print axioms RH.PictureJoins.ratio_iff_price
#print axioms RH.PictureJoins.price_needs_symmetry
#print axioms RH.PictureJoins.ratio_needs_positivity
#print axioms RH.PictureJoins.halfStep_price
#print axioms RH.PictureJoins.halfStep_poincare
#print axioms RH.PictureJoins.brandt_price_every_level
#print axioms RH.PictureJoins.brandt_price_vacuum_every_level
#print axioms RH.PictureJoins.heat_price
#print axioms RH.PictureJoins.heat_ratio_iff_price
#print axioms RH.PictureJoins.heat_price_uniform
#print axioms RH.PictureJoins.heat_flip_price
#print axioms RH.PictureJoins.heat_loss_le
#print axioms RH.PictureJoins.ym_price
#print axioms RH.PictureJoins.transfer_ratio_iff_price
#print axioms RH.PictureJoins.uniformGap_iff_price
