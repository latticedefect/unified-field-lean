import Vendor.Whole.Dec25.MagneticPath.MagneticGap
import Vendor.Whole.Dec25.WeakCoupling.MovedSlice

/-!
# Doubling the lattice, with the stretching path: the gap at any coupling from the cost of moving bonds back

Tom, 2026-12-25: "why are you not looking at the other workin ghte lean"; "like it seems to frobiues frike involution and then double the
torus and jump up dimeions or something".

This joins `RatioPath.lean` to the other session's `Vendor/Whole/Dec25/WeakCoupling/`. There: `mkStep ω` is the weight of the lattice with
the spacing doubled; from Wilson's weight at every coupling some number `blockSteps` of doublings gives a 4D theory with a
volume-independent gap, with nothing assumed (`uniformGapW_of_entered`, `entered_blockSteps`); and two time steps of the bond-moved theory on
the side `2m` have the ratio of one step of `mkStep ω` on the side `m`, exactly (`moved_hasRatio_iff`). What was open is the passage from
the bond-moved theory to the uniform one (`OneStepAbove`, a hypothesis about ratios).

* `twoEn`: the energy of two time steps with a coupling on every plaquette. `bondT u`: the path of couplings from the bond-moved ones
  (`u = 0`, **`bondT_zero`**) to `1` on every plaquette (`u = 1`, two steps of the transfer operator, **`bondT_one`**).
* `moveE u v`: what moving the bonds back costs the state `v`. `MoveBound`: a state exactly at the moving level pays, over its eigenvalue, more
  than the vacuum over its own less `M`.
* **`one_doubling`**, `one_doubling_rate`: with it, a rate `δ` of `mkStep ω` on the side `m` gives the rate `(1 - η) δ/2` of `ω` on the
  side `2m`: the conclusion of `RH.WeakCoupling.Doubles` on even sides, from an inequality at one level in place of a hypothesis about ratios.
* **`doubled_gap`**: so at every `β ≥ 0` Wilson's `SU(2)` theory has one gap on all the sides `2^K m`, `K = blockSteps β`, `m` large, if
  `MoveBound` holds at each of the `K` doublings with some loss `η i < 1`.

**Against `uniformGap_of_magnetic`.** There the path starts from a gap of order `e^{-4β}` that is proved at a small magnetic coupling. Here it starts
from the gap of the blocked theory, and there are `K` paths, one for each doubling.

**What is not here.** `MoveBound` is open at every `β > 1/8`; where the gap is known it is empty, as `MagneticBound` is. The conclusion is on the
sides `2^K m` only, so it is not `UniformGap 2 β`. `SU(2)` only, as `WeakCoupling` is.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.MagneticPath

open MeasureTheory StatementsV3 Filter Topology Set RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling

/-! ## Integrating out and exponentials, as maps of continuous functions -/

section general

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [TopologicalSpace Y] [CompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (π : Measure Y) [IsProbabilityMeasure π]

/-- The integral over the second variable. -/
def intZ (F : C(X × Y, ℝ)) : C(X, ℝ) :=
  ⟨fun x => ∫ y, F (x, y) ∂π, by
    have h := continuous_parametric_integral_of_continuous (μ := π) (s := Set.univ) (f := fun (x : X) (y : Y) => F (x, y))
      F.continuous isCompact_univ
    simpa using h⟩

theorem int_sec (F : C(X × Y, ℝ)) (x : X) : Integrable (fun y => F (x, y)) π :=
  SpectralWeight.int_cont π (F.continuous.comp (Continuous.prodMk_right x))

/-- It is linear and continuous. -/
def intL : C(X × Y, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := intZ π
      map_add' := fun F G => by ext x; exact integral_add (int_sec π F x) (int_sec π G x)
      map_smul' := fun c F => by ext x; exact integral_const_mul c _ } 1 fun F => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg F)).2 fun x => ?_
    refine (norm_integral_le_of_norm_le_const (C := ‖F‖) (Eventually.of_forall fun y => F.norm_coe_le_norm (x, y))).trans ?_
    simp

theorem intL_apply (F : C(X × Y, ℝ)) (x : X) : intL π F x = ∫ y, F (x, y) ∂π := rfl

theorem exp_apply' {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (f : C(Z, ℝ)) (z : Z) :
    (NormedSpace.exp f : C(Z, ℝ)) z = Real.exp (f z) := by
  have h : (ContinuousMap.evalAlgHom ℝ ℝ z : C(Z, ℝ) →ₐ[ℝ] ℝ) (NormedSpace.exp f) = _ :=
    NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ z : C(Z, ℝ) →ₐ[ℝ] ℝ) (continuous_eval_const z) f
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h

end general

/-! ## A ratio of two steps gives one of a single step -/

theorem hasRatio_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℝ] H} (hc : IsCompactOperator T) (hs : (T : H →ₗ[ℝ] H).IsSymmetric) (hap : ∃ r₀ < 1, HasRatio T r₀) {q : ℝ}
    (hq : 0 ≤ q) (h : HasRatio (T.comp T) q) : HasRatio T (Real.sqrt q) := by
  obtain ⟨r₀, hr₀, lam, Ω, hl, hΩ1, hΩ, hf⟩ := hap
  have htop := norm_le_of_ratio hs hl hr₀.le hΩ1 hΩ hf
  obtain ⟨Ω', hform⟩ := HasRatio.form hq h
  have hn : ‖T.comp T‖ ≤ lam * lam := (T.comp T).opNorm_le_bound (by positivity) fun f => by
    calc ‖T (T f)‖ ≤ lam * ‖T f‖ := htop _
      _ ≤ lam * (lam * ‖f‖) := mul_le_mul_of_nonneg_left (htop f) hl.le
      _ = _ := by ring
  refine hasRatio_of_eigen_symm hc hs hl hr₀ (Real.sqrt_nonneg q) hΩ1 hΩ hf fun κ η _ hη1 hη ho => ?_
  have h1 : |κ| ≤ lam := by
    have := htop η
    rwa [hη, norm_smul, hη1, mul_one, mul_one, Real.norm_eq_abs] at this
  have h2 : κ * κ ≤ lam * lam := by
    rw [← abs_mul_abs_self κ]; exact mul_le_mul h1 h1 (abs_nonneg _) hl.le
  have h3 := second_le (T := T.comp T) (Ω := Ω') (m := q * ‖T.comp T‖) hform hΩ1 hη1
    (by show T (T Ω) = (lam * lam) • Ω; rw [hΩ, map_smul, hΩ, smul_smul])
    (by show T (T η) = (κ * κ) • η; rw [hη, map_smul, hη, smul_smul]) ho h2
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg q) hl.le)
  rw [mul_pow, Real.sq_sqrt hq]
  calc κ ^ 2 = κ * κ := by ring
    _ ≤ q * ‖T.comp T‖ := h3
    _ ≤ q * (lam * lam) := mul_le_mul_of_nonneg_left hn hq
    _ = _ := by ring

/-! ## The energy of two time steps with a coupling on every plaquette -/

variable (ω : PlaqWeight 2) {L : ℕ} [NeZero L]

/-- The energy of a plaquette of holonomy `g`: minus the logarithm of its weight. -/
def en (g : SUN 2) : ℝ := -Real.log (ω.w g)

theorem continuous_en : Continuous (en ω) := (ω.cont.log fun g => (ω.w_pos g).ne').neg

theorem exp_en (g : SUN 2) (k : ℕ) : Real.exp (-((k : ℝ) * en ω g)) = ω.w g ^ k := by
  rw [en, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log (ω.w_pos g)]

/-- The shifts of the slice. -/
abbrev shL (L : ℕ) : Fin 3 → SliceSite L → SliceSite L := fun i x => sliceShift x i

/-- The energy of the spatial plaquettes with the couplings `θ`. -/
def spR (θ : SliceSite L → Fin 3 → ℝ) (U : SliceConfig 2 L) : ℝ := ∑ x, ∑ j, θ x j * en ω (spH (shL L) U x j)

/-- The energy of the time plaquettes with the couplings `τ`. -/
def tmR (τ : SliceSite L → Fin 3 → ℝ) (U : SliceConfig 2 L) (W : SliceGauge 2 L) (V : SliceConfig 2 L) : ℝ :=
  ∑ x, ∑ i, τ x i * en ω (W x * V x i * (W (shL L i x))⁻¹ * (U x i)⁻¹)

theorem continuous_spR (θ : SliceSite L → Fin 3 → ℝ) : Continuous (spR ω θ) := by
  unfold spR spH
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_en ω).comp ?_)
  fun_prop

theorem continuous_tmR (τ : SliceSite L → Fin 3 → ℝ) :
    Continuous fun p : (SliceConfig 2 L × SliceConfig 2 L) × SliceGauge 2 L => tmR ω τ p.1.1 p.2 p.1.2 := by
  unfold tmR
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_en ω).comp ?_)
  fun_prop

theorem tmR_symm (τ : SliceSite L → Fin 3 → ℝ) (U V : SliceConfig 2 L) (W : SliceGauge 2 L) :
    tmR ω τ V (fun x => (W x)⁻¹) U = tmR ω τ U W V := by
  unfold tmR
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold en
  rw [← ω.inv (W x * V x i * (W (shL L i x))⁻¹ * (U x i)⁻¹)]
  have h : (W x * V x i * (W (shL L i x))⁻¹ * (U x i)⁻¹)⁻¹ =
      (W x) * ((W x)⁻¹ * (U x i * W (shL L i x) * (V x i)⁻¹)) * (W x)⁻¹ := by group
  rw [h, ω.conj]
  congr 3; group

/-- What is integrated out: the slice between and the time links of the two steps. -/
abbrev Mid (L : ℕ) : Type := SliceConfig 2 L × (SliceGauge 2 L × SliceGauge 2 L)

/-- Its measure. -/
abbrev midM (L : ℕ) [NeZero L] : Measure (Mid L) := (sliceHaar 2 L).prod ((gaugeHaar 2 L).prod (gaugeHaar 2 L))

/-- The energy of two time steps: couplings `θ` on the outer slices (half to each step), `θ'` on the slice between, `τ` in time. -/
def twoEn (θ θ' τ : SliceSite L → Fin 3 → ℝ) : C((SliceConfig 2 L × SliceConfig 2 L) × Mid L, ℝ) :=
  ⟨fun q => spR ω θ q.1.1 / 2 + tmR ω τ q.1.1 q.2.2.1 q.2.1 + spR ω θ' q.2.1 + tmR ω τ q.2.1 q.2.2.2 q.1.2 + spR ω θ q.1.2 / 2, by
    refine (((((continuous_spR ω θ).comp ?_).div_const 2).add ?_).add ((continuous_spR ω θ').comp ?_)).add ?_ |>.add
      (((continuous_spR ω θ).comp ?_).div_const 2)
    · fun_prop
    · exact (continuous_tmR ω τ).comp (f := fun q : (SliceConfig 2 L × SliceConfig 2 L) × Mid L => ((q.1.1, q.2.1), q.2.2.1)) (by fun_prop)
    · fun_prop
    · exact (continuous_tmR ω τ).comp (f := fun q : (SliceConfig 2 L × SliceConfig 2 L) × Mid L => ((q.2.1, q.1.2), q.2.2.2)) (by fun_prop)
    · fun_prop⟩

/-- One step in time with the couplings `τ`, the time links integrated out. -/
def lkR (τ : SliceSite L → Fin 3 → ℝ) (U V : SliceConfig 2 L) : ℝ := ∫ W, Real.exp (-tmR ω τ U W V) ∂gaugeHaar 2 L

theorem continuous_lkR (τ : SliceSite L → Fin 3 → ℝ) : Continuous fun p : SliceConfig 2 L × SliceConfig 2 L => lkR ω τ p.1 p.2 := by
  unfold lkR
  have h := continuous_parametric_integral_of_continuous (μ := gaugeHaar 2 L) (s := Set.univ)
    (f := fun (p : SliceConfig 2 L × SliceConfig 2 L) (W : SliceGauge 2 L) => Real.exp (-tmR ω τ p.1 W p.2))
    (Real.continuous_exp.comp (continuous_tmR ω τ).neg) isCompact_univ
  simpa using h

theorem lkR_symm (τ : SliceSite L → Fin 3 → ℝ) (U V : SliceConfig 2 L) : lkR ω τ U V = lkR ω τ V U := by
  unfold lkR
  rw [← gaugeHaar_inv.integral_comp' (f := invEquiv 2 L)]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show Real.exp (-tmR ω τ U (fun x => (W x)⁻¹) V) = _
  rw [tmR_symm]

/-- Half of the two steps. -/
def halfK (θ θ' τ : SliceSite L → Fin 3 → ℝ) : C(SliceConfig 2 L × SliceConfig 2 L, ℝ) :=
  ⟨fun p => Real.exp (-(spR ω θ p.1 / 2)) * lkR ω τ p.1 p.2 * Real.exp (-(spR ω θ' p.2 / 2)),
    ((Real.continuous_exp.comp (((continuous_spR ω θ).comp continuous_fst).div_const 2).neg).mul (continuous_lkR ω τ)).mul
      (Real.continuous_exp.comp (((continuous_spR ω θ').comp continuous_snd).div_const 2).neg)⟩

/-- The kernel of two time steps is a half times its mirror image. -/
theorem two_eq (θ θ' τ : SliceSite L → Fin 3 → ℝ) (U V : SliceConfig 2 L) :
    ∫ z, Real.exp (-twoEn ω θ θ' τ ((U, V), z)) ∂midM L =
      comp (sliceHaar 2 L) (halfK ω θ θ' τ) (swapKer (halfK ω θ θ' τ)) (U, V) := by
  have hc : Continuous fun z : Mid L => Real.exp (-twoEn ω θ θ' τ ((U, V), z)) :=
    Real.continuous_exp.comp ((twoEn ω θ θ' τ).continuous.comp (Continuous.prodMk_right (U, V))).neg
  rw [integral_prod _ (SpectralWeight.int_cont _ hc), comp_apply]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  show ∫ W : SliceGauge 2 L × SliceGauge 2 L, Real.exp (-(spR ω θ U / 2 + tmR ω τ U W.1 Z + spR ω θ' Z + tmR ω τ Z W.2 V + spR ω θ V / 2))
      ∂((gaugeHaar 2 L).prod (gaugeHaar 2 L)) =
    (Real.exp (-(spR ω θ U / 2)) * lkR ω τ U Z * Real.exp (-(spR ω θ' Z / 2))) *
      (Real.exp (-(spR ω θ V / 2)) * lkR ω τ V Z * Real.exp (-(spR ω θ' Z / 2)))
  have e : ∀ W : SliceGauge 2 L × SliceGauge 2 L,
      Real.exp (-(spR ω θ U / 2 + tmR ω τ U W.1 Z + spR ω θ' Z + tmR ω τ Z W.2 V + spR ω θ V / 2)) =
        (Real.exp (-(spR ω θ U / 2)) * Real.exp (-(spR ω θ' Z / 2)) * Real.exp (-(spR ω θ V / 2)) * Real.exp (-(spR ω θ' Z / 2))) *
          (Real.exp (-tmR ω τ U W.1 Z) * Real.exp (-tmR ω τ Z W.2 V)) := fun W => by
    simp only [← Real.exp_add]; congr 1; ring
  simp only [e]
  rw [integral_const_mul, integral_prod_mul (fun W => Real.exp (-tmR ω τ U W Z)) (fun W => Real.exp (-tmR ω τ Z W V)),
    lkR_symm ω τ V Z]
  unfold lkR
  ring

/-! ## The path that moves the bonds back -/

variable (m : ℕ) [NeZero m] [NeZero (2 * m)]

/-- The energy of the bond-moved theory. -/
def enMoved : C((SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)) × Mid (2 * m), ℝ) :=
  twoEn ω (fun x j => (θc (oddC m x) j : ℝ)) (fun _ _ => 0) (fun x i => (τc (oddC m x) i : ℝ))

/-- The energy of the theory with the weight `ω` on every plaquette. -/
def enOne : C((SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)) × Mid (2 * m), ℝ) :=
  twoEn ω (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)

/-- **The energy moved**: what the uniform theory has more than the bond-moved one. -/
def enDiff : C((SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)) × Mid (2 * m), ℝ) := enOne ω m - enMoved ω m

/-- The weight at the point `u` of the path. -/
def bondW (u : ℝ) : C((SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)) × Mid (2 * m), ℝ) :=
  NormedSpace.exp (-enMoved ω m) * NormedSpace.exp (u • -enDiff ω m)

theorem bondW_apply (u : ℝ) (q : (SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)) × Mid (2 * m)) :
    bondW ω m u q = Real.exp (-twoEn ω (fun x j => (1 - u) * (θc (oddC m x) j : ℝ) + u) (fun _ _ => u)
      (fun x i => (1 - u) * (τc (oddC m x) i : ℝ) + u) q) := by
  have lin : ∀ (a b : SliceSite (2 * m) → Fin 3 → ℝ), (∀ U, spR ω (fun x j => (1 - u) * a x j + u * b x j) U =
      (1 - u) * spR ω a U + u * spR ω b U) := fun a b U => by
    unfold spR; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
  have linT : ∀ (a b : SliceSite (2 * m) → Fin 3 → ℝ), (∀ U W V, tmR ω (fun x j => (1 - u) * a x j + u * b x j) U W V =
      (1 - u) * tmR ω a U W V + u * tmR ω b U W V) := fun a b U W V => by
    unfold tmR; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
  have l1 := lin (fun x j => (θc (oddC m x) j : ℝ)) (fun _ _ => 1)
  have l2 := lin (fun _ _ => 0) (fun _ _ => 1)
  have l3 := linT (fun x i => (τc (oddC m x) i : ℝ)) (fun _ _ => 1)
  simp only [mul_one, mul_zero, zero_add] at l1 l2 l3
  rw [bondW, ContinuousMap.mul_apply, exp_apply', exp_apply', ← Real.exp_add]
  congr 1
  show -(spR ω _ q.1.1 / 2 + tmR ω _ q.1.1 q.2.2.1 q.2.1 + spR ω _ q.2.1 + tmR ω _ q.2.1 q.2.2.2 q.1.2 + spR ω _ q.1.2 / 2) +
      u * -((spR ω _ q.1.1 / 2 + tmR ω _ q.1.1 q.2.2.1 q.2.1 + spR ω _ q.2.1 + tmR ω _ q.2.1 q.2.2.2 q.1.2 + spR ω _ q.1.2 / 2) -
        (spR ω _ q.1.1 / 2 + tmR ω _ q.1.1 q.2.2.1 q.2.1 + spR ω _ q.2.1 + tmR ω _ q.2.1 q.2.2.2 q.1.2 + spR ω _ q.1.2 / 2)) =
    -(spR ω _ q.1.1 / 2 + tmR ω _ q.1.1 q.2.2.1 q.2.1 + spR ω _ q.2.1 + tmR ω _ q.2.1 q.2.2.2 q.1.2 + spR ω _ q.1.2 / 2)
  rw [l1, l1, l2, l3, l3]
  ring

/-- The kernel of two time steps at the point `u` of the path. -/
def bondK (u : ℝ) : C(SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m), ℝ) := intL (midM (2 * m)) (bondW ω m u)

/-- Its operator. -/
def bondT (u : ℝ) : L2 (sliceHaar 2 (2 * m)) →L[ℝ] L2 (sliceHaar 2 (2 * m)) := kerOp (sliceHaar 2 (2 * m)) (bondK ω m u)

/-- Half of the two steps at the point `u`. -/
def bondH (u : ℝ) : C(SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m), ℝ) :=
  halfK ω (fun x j => (1 - u) * (θc (oddC m x) j : ℝ) + u) (fun _ _ => u) (fun x i => (1 - u) * (τc (oddC m x) i : ℝ) + u)

theorem bondK_eq (u : ℝ) : bondK ω m u = comp (sliceHaar 2 (2 * m)) (bondH ω m u) (swapKer (bondH ω m u)) := by
  ext ⟨U, V⟩
  rw [bondH, ← two_eq]
  show ∫ z, bondW ω m u ((U, V), z) ∂midM (2 * m) = _
  simp only [bondW_apply]

theorem bondK_symm (u : ℝ) (U V : SliceConfig 2 (2 * m)) : bondK ω m u (U, V) = bondK ω m u (V, U) := by
  rw [bondK_eq, comp_apply, comp_apply]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  show bondH ω m u (U, Z) * bondH ω m u (V, Z) = bondH ω m u (V, Z) * bondH ω m u (U, Z)
  ring

theorem bondK_pos (u : ℝ) (p : SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)) : 0 < bondK ω m u p := by
  show 0 < ∫ z, bondW ω m u (p, z) ∂midM (2 * m)
  simp only [bondW_apply]
  refine integral_exp_pos ?_
  have := int_sec (midM (2 * m)) (bondW ω m u) p
  simpa only [bondW_apply] using this

theorem bondT_nonneg (u : ℝ) (f : L2 (sliceHaar 2 (2 * m))) : 0 ≤ inner ℝ f (bondT ω m u f) := by
  unfold bondT
  rw [bondK_eq, kerOp_comp]
  show 0 ≤ inner ℝ f (kerOp _ (bondH ω m u) (kerOp _ (swapKer (bondH ω m u)) f))
  rw [real_inner_comm, ← inner_kerOp_swap]
  exact real_inner_self_nonneg

theorem exp_spR (θ : SliceSite L → Fin 3 → ℕ) (U : SliceConfig 2 L) :
    Real.exp (-spR ω (fun x j => (θ x j : ℝ)) U) = spaceE ω (shL L) θ U := by
  unfold spR spaceE
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ => exp_en ω _ _

theorem exp_spR_half (θ : SliceSite L → Fin 3 → ℕ) (U : SliceConfig 2 L) :
    Real.exp (-(spR ω (fun x j => (θ x j : ℝ)) U / 2)) = Real.sqrt (spaceE ω (shL L) θ U) := by
  rw [← exp_spR]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
  congr 1; ring

theorem lkR_nat (τ : SliceSite L → Fin 3 → ℕ) (U V : SliceConfig 2 L) :
    lkR ω (fun x i => (τ x i : ℝ)) U V = linkE ω (shL L) τ U V := by
  unfold lkR linkE
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show Real.exp (-tmR ω (fun x i => (τ x i : ℝ)) U W V) = timeE ω (shL L) τ U W V
  unfold tmR timeE
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => exp_en ω _ _

/-- **At the start the path is the bond-moved theory.** -/
theorem bondT_zero : bondT ω m 0 = movedT ω m := by
  unfold bondT movedT
  congr 1
  ext ⟨U, V⟩
  rw [bondK_eq, comp_apply]
  have hz : ∀ Z : SliceConfig 2 (2 * m), spR ω (fun _ _ => (0 : ℝ)) Z = 0 := fun Z => by simp [spR]
  have e : ∀ A Z, bondH ω m 0 (A, Z) =
      Real.sqrt (spaceE ω (shL (2 * m)) (fun x => θc (oddC m x)) A) * linkE ω (shL (2 * m)) (fun x => τc (oddC m x)) A Z := fun A Z => by
    show Real.exp (-(spR ω (fun x j => (1 - 0) * (θc (oddC m x) j : ℝ) + 0) A / 2)) *
      lkR ω (fun x i => (1 - 0) * (τc (oddC m x) i : ℝ) + 0) A Z * Real.exp (-(spR ω (fun _ _ => (0 : ℝ)) Z / 2)) = _
    simp only [sub_zero, one_mul, add_zero, hz, zero_div, neg_zero, Real.exp_zero, mul_one]
    rw [exp_spR_half ω (fun x => θc (oddC m x)), lkR_nat ω (fun x => τc (oddC m x))]
  have sy : ∀ Z, linkE ω (shL (2 * m)) (fun x => τc (oddC m x)) V Z = linkE ω (shL (2 * m)) (fun x => τc (oddC m x)) Z V := fun Z => by
    rw [← lkR_nat, ← lkR_nat, lkR_symm]
  show ∫ Z, bondH ω m 0 (U, Z) * bondH ω m 0 (V, Z) ∂sliceHaar 2 (2 * m) =
    Real.sqrt (spaceE ω (shL (2 * m)) (fun x => θc (oddC m x)) U) *
      (∫ Z, linkE ω (shL (2 * m)) (fun x => τc (oddC m x)) U Z * linkE ω (shL (2 * m)) (fun x => τc (oddC m x)) Z V ∂sliceHaar 2 (2 * m)) *
        Real.sqrt (spaceE ω (shL (2 * m)) (fun x => θc (oddC m x)) V)
  rw [mul_right_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  simp only [e, sy]; ring

/-- **At the end it is two steps of the transfer operator.** -/
theorem bondT_one : bondT ω m 1 = (transferW ω (2 * m)).comp (transferW ω (2 * m)) := by
  have e : bondH ω m 1 = kernelW ω (2 * m) := by
    ext ⟨A, Z⟩
    have h1 : ∀ B : SliceConfig 2 (2 * m), Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) B / 2)) = sliceW ω B := fun B => by
      have := exp_spR_half ω (fun _ _ => 1) B
      simp only [Nat.cast_one] at this
      rw [this, show spaceE ω (shL (2 * m)) (fun _ _ => 1) B = sliceW ω B ^ 2 from spaceE_one (2 * m) ω B, Real.sqrt_sq (sliceW_pos ω B).le]
    have h2 : lkR ω (fun _ _ => (1 : ℝ)) A Z = linkW ω A Z := by
      have := lkR_nat ω (fun _ _ => 1) A Z
      simp only [Nat.cast_one] at this
      rw [this]; exact linkE_one (2 * m) ω A Z
    show Real.exp (-(spR ω (fun x j => (1 - 1) * (θc (oddC m x) j : ℝ) + 1) A / 2)) *
      lkR ω (fun x i => (1 - 1) * (τc (oddC m x) i : ℝ) + 1) A Z * Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) Z / 2)) = _
    simp only [sub_self, zero_mul, zero_add]
    rw [h1, h1, h2, kernelW_apply]
  have sw : swapKer (kernelW ω (2 * m)) = kernelW ω (2 * m) := by
    ext ⟨A, Z⟩; exact kernelW_symm ω Z A
  unfold bondT transferW
  rw [bondK_eq, e, sw, kerOp_comp]

/-! ## The inequality for one doubling -/

/-- The slope of the path. -/
def bondD (u : ℝ) : L2 (sliceHaar 2 (2 * m)) →L[ℝ] L2 (sliceHaar 2 (2 * m)) :=
  kerOp (sliceHaar 2 (2 * m)) (intL (midM (2 * m)) (bondW ω m u * -enDiff ω m))

theorem hasDerivAt_bondT (u : ℝ) : HasDerivAt (fun t => bondT ω m t) (bondD ω m u) u := by
  have h1 : HasDerivAt (fun t : ℝ => bondW ω m t) (bondW ω m u * -enDiff ω m) u := by
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-enDiff ω m) u).const_mul (NormedSpace.exp (-enMoved ω m))
    rw [← mul_assoc] at h2
    exact h2
  exact ((kerL (sliceHaar 2 (2 * m))).comp (intL (midM (2 * m)))).hasFDerivAt.comp_hasDerivAt u h1

/-- **The energy that moving the bonds back costs a state** `v`, over two time steps, with the weight of the path at `u`. -/
def moveE (u : ℝ) (v : L2 (sliceHaar 2 (2 * m))) : ℝ :=
  ∫ p, (∫ z, enDiff ω m (p, z) * bondW ω m u (p, z) ∂midM (2 * m)) * (v p.1 * v p.2) ∂((sliceHaar 2 (2 * m)).prod (sliceHaar 2 (2 * m)))

theorem inner_bondD (u : ℝ) (v : L2 (sliceHaar 2 (2 * m))) : inner ℝ v (bondD ω m u v) = -moveE ω m u v := by
  unfold bondD moveE
  rw [inner_kerOp, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show (∫ z, bondW ω m u (p, z) * -enDiff ω m (p, z) ∂midM (2 * m)) * (v p.1 * v p.2) =
    -((∫ z, enDiff ω m (p, z) * bondW ω m u (p, z) ∂midM (2 * m)) * (v p.1 * v p.2))
  rw [← neg_mul, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show bondW ω m u (p, z) * -enDiff ω m (p, z) = -(enDiff ω m (p, z) * bondW ω m u (p, z))
  ring

/-- **The bond-moving inequality** at the point `u`: a state `v` orthogonal to the vacuum `Ω`, exactly at the level `r` times the top, pays
for moving the bonds back more than the vacuum does less `M`, each cost divided by its eigenvalue. -/
def MoveBound (u M r : ℝ) : Prop :=
  ∀ (lam : ℝ) (Ω v : L2 (sliceHaar 2 (2 * m))), 0 < lam → (∀ g, ‖bondT ω m u g‖ ≤ lam * ‖g‖) → ‖Ω‖ = 1 → bondT ω m u Ω = lam • Ω →
    ‖v‖ = 1 → inner ℝ Ω v = 0 → bondT ω m u v = (r * lam) • v → moveE ω m u Ω / lam - moveE ω m u v / (r * lam) < M

/-- **One doubling of the lattice.** A ratio `ρ` of the blocked theory `mkStep ω` on the side `m` gives the ratio `√(ρ e^M)` of the theory
`ω` on the side `2m`, if the bond-moving inequality holds with `M` along the path. -/
theorem one_doubling {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hbud : ρ * Real.exp M < 1) (h0 : HasRatio (transferW (mkStep ω) m) ρ)
    (hmove : ∀ u ∈ Ico (0 : ℝ) 1, MoveBound ω m u M (ρ * Real.exp (M * u))) :
    HasRatio (transferW ω (2 * m)) (Real.sqrt (ρ * Real.exp M)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set r : ℝ → ℝ := fun u => ρ * Real.exp (M * u) with hr
  have hrd : ∀ u, HasDerivAt r (M * r u) u := fun u => by
    have h1 : HasDerivAt (fun u => M * u) M u := by simpa using (hasDerivAt_id u).const_mul M
    refine ((h1.exp).const_mul ρ).congr_deriv ?_
    simp only [hr]; ring
  have hr0 : ∀ u, 0 < r u := fun u => mul_pos hρ (Real.exp_pos _)
  have hr1 : ∀ u ∈ Icc (0 : ℝ) 1, r u < 1 := fun u hu => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_of_le_one_right hM hu.2)) hρ.le) hbud
  have hap : ∀ u, ∃ r₀ < 1, HasRatio (bondT ω m u) r₀ := fun u => by
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)))
      (bondK ω m u).continuous.continuousOn
    obtain ⟨r₀, -, hr₀, h⟩ := exists_hasRatio_symm (sliceHaar 2 (2 * m)) (bondK_symm ω m u) (bondK_pos ω m u p) fun q => hp (Set.mem_univ q)
    exact ⟨r₀, hr₀, h⟩
  have hend := ratio_of_path (T := fun u => bondT ω m u) (T' := fun u => bondD ω m u) (r := r) (r' := fun u => M * r u)
    (zero_le_one : (0 : ℝ) ≤ 1) (fun u _ => (hasDerivAt_bondT ω m u).continuousAt.continuousWithinAt)
    (fun u _ => (hrd u).continuousAt.continuousWithinAt) (fun u _ => kerOp_compact _ _)
    (fun u _ => kerOp_symm _ (bondK_symm ω m u)) (fun u _ => bondT_nonneg ω m u) (fun u _ => hap u) (fun u _ => hr0 u) hr1
    (fun u _ => (hasDerivAt_bondT ω m u).hasDerivWithinAt) (fun u _ => (hrd u).hasDerivWithinAt)
    (fun u hu lam Ω v hl htop hΩ1 hΩ hv1 ho hv => by
      rw [inner_bondD, inner_bondD]
      have h1 := hmove u hu lam Ω v hl htop hΩ1 hΩ hv1 ho hv
      have h2 : 0 < r u * lam := mul_pos (hr0 u) hl
      have h3 := mul_lt_mul_of_pos_right h1 h2
      have e : (moveE ω m u Ω / lam - moveE ω m u v / (ρ * Real.exp (M * u) * lam)) * (r u * lam) =
          r u * moveE ω m u Ω - moveE ω m u v := by
        have h4 : ρ * Real.exp (M * u) = r u := rfl
        rw [h4]
        have := hl.ne'
        have := (hr0 u).ne'
        field_simp
      rw [e] at h3
      linarith)
    (by
      show HasRatio (bondT ω m 0) (r 0)
      have : r 0 = ρ := by simp [hr]
      rw [this, bondT_zero, moved_hasRatio_iff ω m hρ.le (lt_of_le_of_lt (by
        have := mul_le_mul_of_nonneg_left (Real.one_le_exp hM) hρ.le; linarith) hbud)]
      exact h0)
  have h1 : r 1 = ρ * Real.exp M := by simp [hr]
  rw [h1] at hend
  have hend' : HasRatio ((transferW ω (2 * m)).comp (transferW ω (2 * m))) (ρ * Real.exp M) := by rw [← bondT_one]; exact hend
  obtain ⟨c, hc, hKc⟩ := kernelW_ge ω (2 * m)
  obtain ⟨r₀, -, hr₀, h⟩ := exists_hasRatio_symm (sliceHaar 2 (2 * m)) (kernelW_symm ω) hc hKc
  exact hasRatio_sqrt (kerOp_compact _ _) (kerOp_symm _ (kernelW_symm ω)) ⟨r₀, hr₀, h⟩ (mul_pos hρ (Real.exp_pos _)).le hend'

/-- The same in rates: a rate `δ` of the blocked theory on the side `m` gives the rate `(1 - η) δ/2` on the side `2m`, the form of
`RH.WeakCoupling.Doubles`. -/
theorem one_doubling_rate {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (h0 : HasRatio (transferW (mkStep ω) m) (Real.exp (-δ)))
    (hmove : ∀ u ∈ Ico (0 : ℝ) 1, MoveBound ω m u (η * δ) (Real.exp (-δ) * Real.exp (η * δ * u))) :
    HasRatio (transferW ω (2 * m)) (Real.exp (-((1 - η) * δ / 2))) := by
  have e : Real.exp (-δ) * Real.exp (η * δ) = Real.exp (-((1 - η) * δ)) := by rw [← Real.exp_add]; congr 1; ring
  have h := one_doubling ω m (Real.exp_pos (-δ)) (mul_nonneg hη0 hδ.le)
    (by rw [e]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (sub_pos.2 hη1) hδ))) h0 hmove
  rw [e] at h
  have e2 : Real.sqrt (Real.exp (-((1 - η) * δ))) = Real.exp (-((1 - η) * δ / 2)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; congr 1; ring
  rwa [e2] at h

/-! ## From the blocked theory back to Wilson's -/

/-- **The gap of Wilson's `SU(2)` theory at any coupling `β`, from the bond-moving inequalities.** After `K = blockSteps β` doublings the
blocked theory has a volume-independent gap, with nothing assumed (`uniformGapW_of_entered`). If the bond-moving inequality holds at each of
the `K` steps with a loss `η i < 1`, Wilson's transfer operator has one gap on every side `2^K m`, `m` large. -/
theorem doubled_gap {β : ℝ} (hβ : 0 ≤ β) {η : ℕ → ℝ} (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i < 1) {M₀ : ℕ}
    (hmove : ∀ i < blockSteps hβ, ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)], M₀ ≤ m → ∀ δ : ℝ, 0 < δ →
      HasRatio (transferW (mkIter (i + 1) (wilson 2 hβ)) m) (Real.exp (-δ)) →
        ∀ u ∈ Ico (0 : ℝ) 1, MoveBound (mkIter i (wilson 2 hβ)) m u (η i * δ) (Real.exp (-δ) * Real.exp (η i * δ * u))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ m : ℕ, L₀ ≤ m → ∀ (L : ℕ) [NeZero L], L = 2 ^ blockSteps hβ * m →
      HasRatio (transfer 2 L β) (Real.exp (-δ)) := by
  set K := blockSteps hβ with hK
  obtain ⟨δ₀, hδ₀, L₁, hg⟩ := uniformGapW_of_entered (entered_blockSteps hβ)
  have key : ∀ j ≤ K, ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, max (max L₁ M₀) 1 ≤ m → ∀ (L : ℕ) [NeZero L], L = 2 ^ j * m →
      HasRatio (transferW (mkIter (K - j) (wilson 2 hβ)) L) (Real.exp (-δ)) := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨δ₀, hδ₀, fun m hm L _ hL => ?_⟩
      have hL1 : L₁ ≤ L := by rw [hL, pow_zero, one_mul]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans hm
      exact hasRatio_of_renorm (hg L hL1)
    | succ j ih =>
      intro hj
      obtain ⟨δ, hδ, h⟩ := ih (by omega)
      refine ⟨(1 - η (K - (j + 1))) * δ / 2, by have := hη1 (K - (j + 1)); have := mul_pos (sub_pos.2 this) hδ; linarith, fun m hm L _ hL => ?_⟩
      have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
      obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ j * m := ⟨_, rfl⟩
      have hn1 : m ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ (by positivity)
      have hLn : L = 2 * n := by rw [hL, hn, pow_succ]; ring
      subst hLn
      have : NeZero n := ⟨by omega⟩
      have e : K - j = K - (j + 1) + 1 := by omega
      have h1 := h m hm n hn
      rw [e] at h1
      have h2 := hmove (K - (j + 1)) (by omega) n (((le_max_right _ _).trans (le_max_left _ _)).trans (hm.trans hn1)) δ hδ h1
      rw [mkIter_succ] at h1
      exact one_doubling_rate _ n hδ (hη0 _) (hη1 _) h1 h2
  obtain ⟨δ, hδ, h⟩ := key K le_rfl
  refine ⟨δ, hδ, max (max L₁ M₀) 1, fun m hm L _ hL => ?_⟩
  have h1 := h m hm L hL
  rwa [Nat.sub_self, mkIter_zero, transferW_wilson] at h1

end RH.MagneticPath

#print axioms RH.MagneticPath.bondT_zero
#print axioms RH.MagneticPath.bondT_one
#print axioms RH.MagneticPath.one_doubling
#print axioms RH.MagneticPath.doubled_gap
