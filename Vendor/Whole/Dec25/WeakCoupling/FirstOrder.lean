import Vendor.Whole.Dec25.WeakCoupling.MoveJoin
import Vendor.Whole.Dec24.CentreFlux.FluxDuality
import Vendor.Whole.Dec24.CentreFlux.GaussVacuum
import Vendor.Whole.Dec25.HurwitzGauge.ObsPositive

/-!
# The bond-moving energy at the uniform end of the path

`MoveBound ω m u M r` (`MagneticPath/BondPath.lean`) compares `moveE` of the vacuum with `moveE` of a state at the level `r`. Here `u = 1`, where
`bondT ω m 1` is two steps of the transfer operator `T = transferW ω (2m)`.

* `cL v c`: the energy of two time steps with couplings `c`, in the state `v`, weighed with the uniform theory; linear in `c`. `moveE_one`: `moveE ω m 1`
  is its value at the couplings moved.
* **`sum_moveE_one`**: for **every** eigenvector `v` of `T` the energies `moveE ω m 1` of its eight one-site translates add up to `0`.
* `moveE_one_vacuum`: so the vacuum pays nothing at first order; `moveE_one_of_signs`: nor does an eigenvector that every translation fixes up to a sign.
* **`moveBound_one_iff`**: for `T ≥ 0`, `MoveBound ω m 1 M r` holds for every `M > 0` if and only if `moveE ω m 1` vanishes on the whole level `r`.
* **`moveBound_of_ratio`**: where the path has a ratio below `r`, `MoveBound ω m u M r` holds for every `M`, because there is no state at the level.
* `mkIter_nonneg`: `T ≥ 0` holds for Wilson's weight and for every weight of the blocking flow, so the two statements above apply there.
* `bondT_even`, `moveE_even`: for `u < 1` the translations by even vectors still commute with the path and keep `moveE`; the one-site ones are what
  the moved couplings break.
* **`pathRatio_of_moveBoundAt`**: `MoveBoundAt` gives the ratio `e^{-δ} e^{η δ u}` at every point `u` of the path.

**What this is not.** The statements about `moveE ω m 1` are about the end `u = 1`; `one_doubling` uses `u ∈ [0, 1)`. `MoveBoundAbove` is not proved.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology Set RH.TransferOperator RH.HurwitzGauge RH.MagneticPath RH.CentreFlux

/-! ## Forms of kernels with a function of one variable inserted -/

section general

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- A kernel times a function of its second variable. -/
def insR (K : C(X × X, ℝ)) (S : C(X, ℝ)) : C(X × X, ℝ) := ⟨fun p => K p * S p.2, K.continuous.mul (S.continuous.comp continuous_snd)⟩

theorem form_insR {K : C(X × X, ℝ)} (hK : ∀ x y, K (x, y) = K (y, x)) (S : C(X, ℝ)) {κ : ℝ} {v : L2 μ} (hv : kerOp μ K v = κ • v)
    (w : L2 μ) : inner ℝ v (kerOp μ (insR K S) w) = κ * ∫ x, S x * (v x * w x) ∂μ := by
  have e : insR K S = swapKer (swapKer (insR K S)) := by ext p; rfl
  rw [e, inner_kerOp_swap, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have h2 : (kerOp μ K v : X → ℝ) =ᵐ[μ] fun x => κ * v x := by
    rw [hv]; filter_upwards [Lp.coeFn_smul κ v] with x hx
    rw [hx]; rfl
  filter_upwards [kerOp_ae μ (swapKer (insR K S)) v, kerOp_ae μ K v, h2] with x h1 h3 h4
  have h5 : ∫ y, swapKer (insR K S) (x, y) * v y ∂μ = S x * (κ * v x) := by
    rw [← h4, h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show K (y, x) * S x * v y = S x * (K (x, y) * v y)
    rw [hK x y]; ring
  show inner ℝ (kerOp μ (swapKer (insR K S)) v x) (w x) = κ * (S x * (v x * w x))
  rw [h1, h5]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem form_insL {K : C(X × X, ℝ)} (hK : ∀ x y, K (x, y) = K (y, x)) (S : C(X, ℝ)) {κ : ℝ} {v : L2 μ} (hv : kerOp μ K v = κ • v) :
    inner ℝ v (kerOp μ (swapKer (insR K S)) v) = κ * ∫ x, S x * (v x * v x) ∂μ := by
  rw [inner_kerOp_swap, real_inner_comm, form_insR μ hK S hv]

/-- The form of a kernel in a state moved by a symmetry `g` of the measure is the form of the moved kernel. -/
theorem form_moved {K K' : C(X × X, ℝ)} (g : X ≃ᵐ X) (hg : MeasurePreserving g μ μ) (h : ∀ x y, K' (g x, g y) = K (x, y)) (v w : L2 μ) :
    inner ℝ (compOp g hg v) (kerOp μ K (compOp g hg w)) = inner ℝ v (kerOp μ K' w) := by
  rw [inner_kerOp, inner_kerOp, ← (hg.prod hg).integral_comp' (f := g.prodCongr g) fun p => K' p * (v p.1 * w p.2)]
  refine integral_congr_ae ?_
  have h1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae_eq_comp (compOp_ae g hg v)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae_eq_comp (compOp_ae g hg w)
  filter_upwards [h1, h2] with p h3 h4
  have h3' : compOp g hg v p.1 = v (g p.1) := h3
  have h4' : compOp g hg w p.2 = w (g p.2) := h4
  show K p * (compOp g hg v p.1 * compOp g hg w p.2) = K' (g p.1, g p.2) * (v (g p.1) * w (g p.2))
  rw [h3', h4', h]

end general

section hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **A level of `T²` is a level of `T`**, for a symmetric `T ≥ 0`. -/
theorem level_of_sq {T : H →L[ℝ] H} (hpos : ∀ f, 0 ≤ inner ℝ f (T f)) {μ : ℝ} (hμ : 0 < μ) {v : H}
    (hv : T (T v) = μ • v) : T v = Real.sqrt μ • v := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  set w := T v - Real.sqrt μ • v with hw
  have h1 : T w = -(Real.sqrt μ • w) := by
    rw [hw, map_sub, map_smul, hv, smul_sub, smul_smul, Real.mul_self_sqrt hμ.le]; abel
  have h2 := hpos w
  rw [h1, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h3 : ‖w‖ ^ 2 ≤ 0 := by
    by_contra h; push Not at h
    have := mul_pos hs h; linarith
  have h4 : w = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  exact sub_eq_zero.1 (hw ▸ h4)

end hilbert

/-! ## The energy as a linear function of the couplings -/

variable (ω : PlaqWeight 2) {L : ℕ} [NeZero L]

/-- Couplings for two time steps: on the outer slices, on the slice between, in time. -/
abbrev Coup (L : ℕ) : Type := (SliceSite L → Fin 3 → ℝ) × (SliceSite L → Fin 3 → ℝ) × (SliceSite L → Fin 3 → ℝ)

/-- One on every plaquette. -/
def cOne (L : ℕ) : Coup L := (fun _ _ => 1, fun _ _ => 1, fun _ _ => 1)

/-- The energy of two time steps, linear in the couplings. -/
def twoL : Coup L →ₗ[ℝ] C((SliceConfig 2 L × SliceConfig 2 L) × Mid L, ℝ) where
  toFun c := twoEn ω c.1 c.2.1 c.2.2
  map_add' a b := by
    have h1 : ∀ (s t : SliceSite L → Fin 3 → ℝ) U, spR ω (s + t) U = spR ω s U + spR ω t U := fun s t U => by
      simp only [spR, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have h2 : ∀ (s t : SliceSite L → Fin 3 → ℝ) U W V, tmR ω (s + t) U W V = tmR ω s U W V + tmR ω t U W V := fun s t U W V => by
      simp only [tmR, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ext q
    show spR ω (a.1 + b.1) q.1.1 / 2 + tmR ω (a.2.2 + b.2.2) q.1.1 q.2.2.1 q.2.1 + spR ω (a.2.1 + b.2.1) q.2.1 +
        tmR ω (a.2.2 + b.2.2) q.2.1 q.2.2.2 q.1.2 + spR ω (a.1 + b.1) q.1.2 / 2 =
      (spR ω a.1 q.1.1 / 2 + tmR ω a.2.2 q.1.1 q.2.2.1 q.2.1 + spR ω a.2.1 q.2.1 + tmR ω a.2.2 q.2.1 q.2.2.2 q.1.2 + spR ω a.1 q.1.2 / 2) +
      (spR ω b.1 q.1.1 / 2 + tmR ω b.2.2 q.1.1 q.2.2.1 q.2.1 + spR ω b.2.1 q.2.1 + tmR ω b.2.2 q.2.1 q.2.2.2 q.1.2 + spR ω b.1 q.1.2 / 2)
    simp only [h1, h2]; ring
  map_smul' r a := by
    have h1 : ∀ (s : SliceSite L → Fin 3 → ℝ) U, spR ω (r • s) U = r * spR ω s U := fun s U => by
      simp only [spR, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have h2 : ∀ (s : SliceSite L → Fin 3 → ℝ) U W V, tmR ω (r • s) U W V = r * tmR ω s U W V := fun s U W V => by
      simp only [tmR, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    ext q
    show spR ω (r • a.1) q.1.1 / 2 + tmR ω (r • a.2.2) q.1.1 q.2.2.1 q.2.1 + spR ω (r • a.2.1) q.2.1 +
        tmR ω (r • a.2.2) q.2.1 q.2.2.2 q.1.2 + spR ω (r • a.1) q.1.2 / 2 =
      r * (spR ω a.1 q.1.1 / 2 + tmR ω a.2.2 q.1.1 q.2.2.1 q.2.1 + spR ω a.2.1 q.2.1 + tmR ω a.2.2 q.2.1 q.2.2.2 q.1.2 + spR ω a.1 q.1.2 / 2)
    simp only [h1, h2]; ring

theorem twoL_apply (c : Coup L) (q : (SliceConfig 2 L × SliceConfig 2 L) × Mid L) : twoL ω c q = twoEn ω c.1 c.2.1 c.2.2 q := rfl

/-- The weight of two steps of the uniform theory. -/
def wtOne : C((SliceConfig 2 L × SliceConfig 2 L) × Mid L, ℝ) :=
  ⟨fun q => Real.exp (-twoL ω (cOne L) q), Real.continuous_exp.comp (twoL ω (cOne L)).continuous.neg⟩

/-- The kernel of the energy with couplings `c`. -/
def enKer (c : Coup L) : C(SliceConfig 2 L × SliceConfig 2 L, ℝ) := intL (midM L) (twoL ω c * wtOne ω)

/-- **The energy with couplings `c` in the state `v`**, linear in `c`. -/
def cL (v : L2 (sliceHaar 2 L)) : Coup L →ₗ[ℝ] ℝ where
  toFun c := inner ℝ v (kerOp (sliceHaar 2 L) (enKer ω c) v)
  map_add' a b := by
    have : enKer ω (a + b) = enKer ω a + enKer ω b := by unfold enKer; rw [map_add, add_mul, map_add]
    rw [this, kerOp_add, add_apply, inner_add_right]
  map_smul' r a := by
    have : enKer ω (r • a) = r • enKer ω a := by unfold enKer; rw [map_smul, smul_mul_assoc, map_smul]
    rw [this, kerOp_const_mul, smul_apply, inner_smul_right]; rfl

theorem cL_apply (v : L2 (sliceHaar 2 L)) (c : Coup L) : cL ω v c = inner ℝ v (kerOp (sliceHaar 2 L) (enKer ω c) v) := rfl

/-! ## Translations -/

/-- The translation of the links by `a`. -/
abbrev trE (a : SliceSite L) : SliceConfig 2 L ≃ᵐ SliceConfig 2 L := relabelLinks (N := 2) (Equiv.addRight a)

theorem mp_trE (a : SliceSite L) : MeasurePreserving (trE a) (sliceHaar 2 L) (sliceHaar 2 L) :=
  measurePreserving_relabelLinks (N := 2) (Equiv.addRight a)

/-- The translation of states. -/
def trO (a : SliceSite L) : L2 (sliceHaar 2 L) →L[ℝ] L2 (sliceHaar 2 L) := compOp (trE a) (mp_trE a)

/-- The translation of the couplings. -/
def shC (a : SliceSite L) (c : Coup L) : Coup L := (fun x => c.1 (x + a), fun x => c.2.1 (x + a), fun x => c.2.2 (x + a))

theorem shift_add (x a : SliceSite L) (i : Fin 3) : sliceShift x i + a = sliceShift (x + a) i := by
  unfold sliceShift; abel

theorem spR_tr (a : SliceSite L) (θ : SliceSite L → Fin 3 → ℝ) (U : SliceConfig 2 L) :
    spR ω (fun x => θ (x + a)) (trE a U) = spR ω θ U := by
  unfold spR
  rw [← Equiv.sum_comp (Equiv.addRight a) fun x => ∑ j, θ x j * en ω (spH (shL L) U x j)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  show θ (x + a) j * en ω (U (x + a) (pl1 j) * U (sliceShift x (pl1 j) + a) (pl2 j) * (U (sliceShift x (pl2 j) + a) (pl1 j))⁻¹ *
    (U (x + a) (pl2 j))⁻¹) = θ (x + a) j * en ω (U (x + a) (pl1 j) * U (sliceShift (x + a) (pl1 j)) (pl2 j) *
      (U (sliceShift (x + a) (pl2 j)) (pl1 j))⁻¹ * (U (x + a) (pl2 j))⁻¹)
  rw [shift_add, shift_add]

theorem tmR_tr (a : SliceSite L) (τ : SliceSite L → Fin 3 → ℝ) (U V : SliceConfig 2 L) (W : SliceGauge 2 L) :
    tmR ω (fun x => τ (x + a)) (trE a U) (fun x => W (x + a)) (trE a V) = tmR ω τ U W V := by
  unfold tmR
  rw [← Equiv.sum_comp (Equiv.addRight a) fun x => ∑ i, τ x i * en ω (W x * V x i * (W (shL L i x))⁻¹ * (U x i)⁻¹)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  show τ (x + a) i * en ω (W (x + a) * V (x + a) i * (W (sliceShift x i + a))⁻¹ * (U (x + a) i)⁻¹) =
    τ (x + a) i * en ω (W (x + a) * V (x + a) i * (W (sliceShift (x + a) i))⁻¹ * (U (x + a) i)⁻¹)
  rw [shift_add]

/-- The translation of the time links. -/
def trG (a : SliceSite L) : SliceGauge 2 L ≃ᵐ SliceGauge 2 L := (MeasurableEquiv.piCongrLeft (fun _ : SliceSite L => SUN 2) (Equiv.addRight a)).symm

theorem mp_trG (a : SliceSite L) : MeasurePreserving (trG a) (gaugeHaar 2 L) (gaugeHaar 2 L) :=
  (measurePreserving_piCongrLeft (fun _ : SliceSite L => sunHaar 2) (Equiv.addRight a)).symm _

theorem twoL_tr (a : SliceSite L) (d : Coup L) (U V : SliceConfig 2 L) (z : Mid L) :
    twoL ω (shC a d) ((trE a U, trE a V), (trE a z.1, (trG a z.2.1, trG a z.2.2))) = twoL ω d ((U, V), z) := by
  show spR ω (fun x => d.1 (x + a)) (trE a U) / 2 + tmR ω (fun x => d.2.2 (x + a)) (trE a U) (fun x => z.2.1 (x + a)) (trE a z.1) +
      spR ω (fun x => d.2.1 (x + a)) (trE a z.1) + tmR ω (fun x => d.2.2 (x + a)) (trE a z.1) (fun x => z.2.2 (x + a)) (trE a V) +
      spR ω (fun x => d.1 (x + a)) (trE a V) / 2 = _
  simp only [spR_tr, tmR_tr]; rfl

/-- Translating what is integrated out. -/
theorem mid_tr (a : SliceSite L) (F : Mid L → ℝ) : ∫ z : Mid L, F (trE a z.1, (trG a z.2.1, trG a z.2.2)) ∂midM L = ∫ z, F z ∂midM L :=
  ((mp_trE a).prod ((mp_trG a).prod (mp_trG a))).integral_comp' (f := (trE a).prodCongr ((trG a).prodCongr (trG a))) F

theorem enKer_tr (a : SliceSite L) (c : Coup L) (U V : SliceConfig 2 L) : enKer ω (shC a c) (trE a U, trE a V) = enKer ω c (U, V) := by
  show ∫ z, twoL ω (shC a c) ((trE a U, trE a V), z) * Real.exp (-twoL ω (cOne L) ((trE a U, trE a V), z)) ∂midM L =
    ∫ z, twoL ω c ((U, V), z) * Real.exp (-twoL ω (cOne L) ((U, V), z)) ∂midM L
  rw [← mid_tr a]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show twoL ω (shC a c) ((trE a U, trE a V), (trE a z.1, (trG a z.2.1, trG a z.2.2))) *
    Real.exp (-twoL ω (shC a (cOne L)) ((trE a U, trE a V), (trE a z.1, (trG a z.2.1, trG a z.2.2)))) = _
  rw [twoL_tr, twoL_tr]

/-- **Translating the state is translating the couplings.** -/
theorem cL_tr (a : SliceSite L) (v : L2 (sliceHaar 2 L)) (c : Coup L) : cL ω (trO a v) c = cL ω v (shC a c) :=
  form_moved (sliceHaar 2 L) (trE a) (mp_trE a) (fun U V => enKer_tr ω a c U V) v v

/-! ## The uniform energy difference vanishes in an eigenvector -/

theorem two_insert (θ θ' τ : SliceSite L → Fin 3 → ℝ) (F : C(SliceConfig 2 L, ℝ)) (U V : SliceConfig 2 L) :
    ∫ z, F z.1 * Real.exp (-twoEn ω θ θ' τ ((U, V), z)) ∂midM L =
      ∫ Z, F Z * (halfK ω θ θ' τ (U, Z) * halfK ω θ θ' τ (V, Z)) ∂sliceHaar 2 L := by
  have hc : Continuous fun z : Mid L => F z.1 * Real.exp (-twoEn ω θ θ' τ ((U, V), z)) :=
    (F.continuous.comp continuous_fst).mul (Real.continuous_exp.comp ((twoEn ω θ θ' τ).continuous.comp (Continuous.prodMk_right (U, V))).neg)
  rw [integral_prod _ (SpectralWeight.int_cont _ hc)]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  show ∫ W : SliceGauge 2 L × SliceGauge 2 L, F Z * Real.exp (-(spR ω θ U / 2 + tmR ω τ U W.1 Z + spR ω θ' Z + tmR ω τ Z W.2 V + spR ω θ V / 2))
      ∂((gaugeHaar 2 L).prod (gaugeHaar 2 L)) =
    F Z * ((Real.exp (-(spR ω θ U / 2)) * lkR ω τ U Z * Real.exp (-(spR ω θ' Z / 2))) *
      (Real.exp (-(spR ω θ V / 2)) * lkR ω τ V Z * Real.exp (-(spR ω θ' Z / 2))))
  have e : ∀ W : SliceGauge 2 L × SliceGauge 2 L,
      F Z * Real.exp (-(spR ω θ U / 2 + tmR ω τ U W.1 Z + spR ω θ' Z + tmR ω τ Z W.2 V + spR ω θ V / 2)) =
        (F Z * (Real.exp (-(spR ω θ U / 2)) * Real.exp (-(spR ω θ' Z / 2)) * Real.exp (-(spR ω θ V / 2)) * Real.exp (-(spR ω θ' Z / 2)))) *
          (Real.exp (-tmR ω τ U W.1 Z) * Real.exp (-tmR ω τ Z W.2 V)) := fun W => by
    have h : Real.exp (-(spR ω θ U / 2 + tmR ω τ U W.1 Z + spR ω θ' Z + tmR ω τ Z W.2 V + spR ω θ V / 2)) =
        (Real.exp (-(spR ω θ U / 2)) * Real.exp (-(spR ω θ' Z / 2)) * Real.exp (-(spR ω θ V / 2)) * Real.exp (-(spR ω θ' Z / 2))) *
          (Real.exp (-tmR ω τ U W.1 Z) * Real.exp (-tmR ω τ Z W.2 V)) := by
      simp only [← Real.exp_add]; congr 1; ring
    rw [h]; ring
  simp only [e]
  rw [integral_const_mul, integral_prod_mul (fun W => Real.exp (-tmR ω τ U W Z)) (fun W => Real.exp (-tmR ω τ Z W V)), lkR_symm ω τ V Z]
  unfold lkR
  ring

theorem halfK_one : halfK ω (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) = kernelW ω L := by
  ext ⟨A, Z⟩
  have h1 : ∀ B : SliceConfig 2 L, Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) B / 2)) = sliceW ω B := fun B => by
    have := exp_spR_half ω (fun _ _ => 1) B
    simp only [Nat.cast_one] at this
    rw [this, show spaceE ω (shL L) (fun _ _ => 1) B = sliceW ω B ^ 2 from spaceE_one L ω B, Real.sqrt_sq (sliceW_pos ω B).le]
  have h2 : lkR ω (fun _ _ => (1 : ℝ)) A Z = linkW ω A Z := by
    have := lkR_nat ω (fun _ _ => 1) A Z
    simp only [Nat.cast_one] at this
    rw [this]; exact linkE_one L ω A Z
  show Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) A / 2)) * lkR ω (fun _ _ => (1 : ℝ)) A Z * Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) Z / 2)) = _
  rw [h1, h1, h2, kernelW_apply]

/-- Minus one on the outer slices, one on the slice between, nothing in time. -/
def cBal (L : ℕ) : Coup L := (fun _ _ => -1, fun _ _ => 1, fun _ _ => 0)

/-- **The balanced energy is zero in every eigenvector of the transfer operator.** -/
theorem cL_bal {κ : ℝ} {v : L2 (sliceHaar 2 L)} (hv : transferW ω L v = κ • v) : cL ω v (cBal L) = 0 := by
  set K := kernelW ω L with hK
  have hKs : ∀ U V, K (U, V) = K (V, U) := kernelW_symm ω
  set S : C(SliceConfig 2 L, ℝ) := ⟨spR ω (fun _ _ => 1), continuous_spR ω _⟩ with hS
  set KK := RH.TransferOperator.comp (sliceHaar 2 L) K K with hKK
  have hKKs : ∀ U V, KK (U, V) = KK (V, U) := fun U V => by
    rw [hKK, comp_apply, comp_apply]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    show K (U, Z) * K (Z, V) = K (V, Z) * K (Z, U)
    rw [hKs U Z, hKs Z V]; ring
  have hv1 : kerOp (sliceHaar 2 L) K v = κ • v := hv
  have hv2 : kerOp (sliceHaar 2 L) KK v = (κ * κ) • v := by
    rw [hKK, kerOp_comp, ContinuousLinearMap.comp_apply, hv1, map_smul, hv1, smul_smul]
  have e : enKer ω (cBal L) = (-(1 / 2 : ℝ)) • swapKer (insR KK S) + RH.TransferOperator.comp (sliceHaar 2 L) (insR K S) K +
      (-(1 / 2 : ℝ)) • insR KK S := by
    ext ⟨U, V⟩
    have hz : ∀ (A B : SliceConfig 2 L) W, tmR ω (fun _ _ => (0 : ℝ)) A W B = 0 := fun A B W => by simp [tmR]
    have hm : ∀ A : SliceConfig 2 L, spR ω (fun _ _ => (-1 : ℝ)) A = -S A := fun A => by
      show spR ω (fun _ _ => (-1 : ℝ)) A = -spR ω (fun _ _ => 1) A
      simp [spR]
    have h1 : ∀ z : Mid L, twoL ω (cBal L) ((U, V), z) = -(1 / 2) * S U + S z.1 + -(1 / 2) * S V := fun z => by
      show spR ω (fun _ _ => (-1 : ℝ)) U / 2 + tmR ω (fun _ _ => (0 : ℝ)) U z.2.1 z.1 + spR ω (fun _ _ => (1 : ℝ)) z.1 +
        tmR ω (fun _ _ => (0 : ℝ)) z.1 z.2.2 V + spR ω (fun _ _ => (-1 : ℝ)) V / 2 = _
      rw [hz, hz, hm, hm]
      show _ = -(1 / 2) * S U + spR ω (fun _ _ => (1 : ℝ)) z.1 + -(1 / 2) * S V
      ring
    have h2 : ∀ F : C(SliceConfig 2 L, ℝ), ∫ z, F z.1 * wtOne ω ((U, V), z) ∂midM L = ∫ Z, F Z * (K (U, Z) * K (Z, V)) ∂sliceHaar 2 L := fun F => by
      have := two_insert ω (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) F U V
      rw [halfK_one] at this
      refine Eq.trans this (integral_congr_ae (Eventually.of_forall fun Z => ?_))
      show F Z * (K (U, Z) * K (V, Z)) = F Z * (K (U, Z) * K (Z, V))
      rw [hKs V Z]
    have h3 : ∫ z, wtOne ω ((U, V), z) ∂midM L = KK (U, V) := by
      have := h2 1
      simp only [ContinuousMap.one_apply, one_mul] at this
      rw [this]; rfl
    have i1 : Integrable (fun z => wtOne ω ((U, V), z)) (midM L) := int_sec (midM L) (wtOne ω) (U, V)
    have i2 : Integrable (fun z : Mid L => S z.1 * wtOne ω ((U, V), z)) (midM L) :=
      SpectralWeight.int_cont _ ((S.continuous.comp continuous_fst).mul ((wtOne ω).continuous.comp (Continuous.prodMk_right (U, V))))
    show ∫ z, twoL ω (cBal L) ((U, V), z) * wtOne ω ((U, V), z) ∂midM L =
      -(1 / 2) * (KK (V, U) * S U) + (∫ Z, K (U, Z) * S Z * K (Z, V) ∂sliceHaar 2 L) + -(1 / 2) * (KK (U, V) * S V)
    have h4 : ∀ z, twoL ω (cBal L) ((U, V), z) * wtOne ω ((U, V), z) =
        (-(1 / 2) * S U) * wtOne ω ((U, V), z) + S z.1 * wtOne ω ((U, V), z) + (-(1 / 2) * S V) * wtOne ω ((U, V), z) := fun z => by rw [h1]; ring
    simp only [h4]
    have j1 : Integrable (fun z => (-(1 / 2) * S U) * wtOne ω ((U, V), z)) (midM L) := i1.const_mul _
    have j2 : Integrable (fun z => (-(1 / 2) * S V) * wtOne ω ((U, V), z)) (midM L) := i1.const_mul _
    have j3 : Integrable (fun z => (-(1 / 2) * S U) * wtOne ω ((U, V), z) + S z.1 * wtOne ω ((U, V), z)) (midM L) := j1.add i2
    rw [integral_add j3 j2, integral_add j1 i2, integral_const_mul, integral_const_mul, h2 S, h3, hKKs V U]
    have h5 : ∫ Z, S Z * (K (U, Z) * K (Z, V)) ∂sliceHaar 2 L = ∫ Z, K (U, Z) * S Z * K (Z, V) ∂sliceHaar 2 L :=
      integral_congr_ae (Eventually.of_forall fun Z => by simp only []; ring)
    rw [h5]; ring
  rw [cL_apply, e, kerOp_add, kerOp_add, kerOp_const_mul, kerOp_const_mul, kerOp_comp]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right]
  rw [form_insL (sliceHaar 2 L) hKKs S hv2, form_insR (sliceHaar 2 L) hKKs S hv2, hv1, map_smul, inner_smul_right, form_insR (sliceHaar 2 L) hKs S hv1]
  ring

/-! ## The couplings moved, summed over the eight translates -/

variable (m : ℕ) [NeZero m] [NeZero (2 * m)]

/-- The couplings moved: uniform minus bond-moved. -/
def cMove : Coup (2 * m) := (fun x j => 1 - (θc (oddC m x) j : ℝ), fun _ _ => 1, fun x i => 1 - (τc (oddC m x) i : ℝ))

/-- **`moveE` at the uniform end is the energy with the couplings moved.** -/
theorem moveE_one (v : L2 (sliceHaar 2 (2 * m))) : moveE ω m 1 v = cL ω v (cMove m) := by
  rw [cL_apply, inner_kerOp]
  unfold moveE
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show (∫ z, enDiff ω m (p, z) * bondW ω m 1 (p, z) ∂midM (2 * m)) * (v p.1 * v p.2) =
    (∫ z, twoL ω (cMove m) (p, z) * wtOne ω (p, z) ∂midM (2 * m)) * (v p.1 * v p.2)
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h1 : bondW ω m 1 (p, z) = wtOne ω (p, z) := by
    rw [bondW_apply]
    simp only [sub_self, zero_mul, zero_add]
    rfl
  have h2 : enDiff ω m = twoL ω (cMove m) := by
    have : cMove m = cOne (2 * m) - (fun x j => (θc (oddC m x) j : ℝ), fun _ _ => 0, fun x i => (τc (oddC m x) i : ℝ)) := by
      unfold cMove cOne
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext x j
      show (1 : ℝ) = 1 - 0
      ring
    rw [this, map_sub]; rfl
  show enDiff ω m (p, z) * bondW ω m 1 (p, z) = twoL ω (cMove m) (p, z) * wtOne ω (p, z)
  rw [h1, h2]

/-- The corner `δ` of the unit cube as a vector. -/
def cor (δ : Fin 3 → Bool) : SliceSite (2 * m) := fun ρ => if δ ρ then 1 else 0

theorem oddC_cor (x : SliceSite (2 * m)) (δ : Fin 3 → Bool) : oddC m (x + cor m δ) = fun ρ => xor (oddC m x ρ) (δ ρ) := by
  funext ρ
  have h2 : 2 ∣ 2 * m := Dvd.intro m rfl
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold oddC cor
  show decide ((x ρ + (if δ ρ then 1 else 0 : ZMod (2 * m))).val % 2 = 1) = _
  cases δ ρ
  · simp
  · have h1 : (1 : ZMod (2 * m)).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [if_true]
    rw [ZMod.val_add, h1, Nat.mod_mod_of_dvd _ h2]
    rcases Nat.mod_two_eq_zero_or_one (x ρ).val with h | h
    · have : ((x ρ).val + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : ((x ρ).val + 1) % 2 = 0 := by omega
      simp [h, this]

theorem sum_θc (j : Fin 3) : ∑ ε : Fin 3 → Bool, θc ε j = 16 := by revert j; decide

theorem sum_τc (i : Fin 3) : ∑ ε : Fin 3 → Bool, τc ε i = 8 := by revert i; decide

theorem sum_xor (a : Fin 3 → Bool) (f : (Fin 3 → Bool) → ℕ) : ∑ δ : Fin 3 → Bool, f (fun ρ => xor (a ρ) (δ ρ)) = ∑ ε, f ε := by
  have hinv : Function.Involutive fun δ : Fin 3 → Bool => fun ρ => xor (a ρ) (δ ρ) := fun δ => by funext ρ; simp
  exact Equiv.sum_comp (hinv.toPerm _) f

/-- **Over the eight translates the couplings moved add up to the balanced ones.** -/
theorem sum_shC : ∑ δ : Fin 3 → Bool, shC (cor m δ) (cMove m) = (8 : ℝ) • cBal (2 * m) := by
  have c8 : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by norm_num [Fintype.card_fun]
  have hθ : ∀ (x : SliceSite (2 * m)) j, ∑ δ : Fin 3 → Bool, (1 - (θc (oddC m (x + cor m δ)) j : ℝ)) = -8 := fun x j => by
    simp only [oddC_cor]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c8, ← Nat.cast_sum, sum_xor _ fun ε => θc ε j, sum_θc]
    norm_num
  have hτ : ∀ (x : SliceSite (2 * m)) j, ∑ δ : Fin 3 → Bool, (1 - (τc (oddC m (x + cor m δ)) j : ℝ)) = 0 := fun x j => by
    simp only [oddC_cor]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c8, ← Nat.cast_sum, sum_xor _ fun ε => τc ε j, sum_τc]
    norm_num
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum]; funext x j
    rw [Finset.sum_apply, Finset.sum_apply]
    show ∑ δ : Fin 3 → Bool, (1 - (θc (oddC m (x + cor m δ)) j : ℝ)) = 8 * -1
    rw [hθ]; norm_num
  · rw [Prod.snd_sum, Prod.fst_sum]; funext x j
    rw [Finset.sum_apply, Finset.sum_apply]
    show ∑ _δ : Fin 3 → Bool, (1 : ℝ) = 8 * 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c8]
  · rw [Prod.snd_sum, Prod.snd_sum]; funext x j
    rw [Finset.sum_apply, Finset.sum_apply]
    show ∑ δ : Fin 3 → Bool, (1 - (τc (oddC m (x + cor m δ)) j : ℝ)) = 8 * 0
    rw [hτ]; norm_num

/-- **The first-order energies of the eight translates of an eigenvector add up to zero.** -/
theorem sum_moveE_one {κ : ℝ} {v : L2 (sliceHaar 2 (2 * m))} (hv : transferW ω (2 * m) v = κ • v) :
    ∑ δ : Fin 3 → Bool, moveE ω m 1 (trO (cor m δ) v) = 0 := by
  simp only [moveE_one, cL_tr]
  rw [← map_sum, sum_shC, map_smul, cL_bal ω hv, smul_zero]

theorem moveE_neg (u : ℝ) (v : L2 (sliceHaar 2 (2 * m))) : moveE ω m u (-v) = moveE ω m u v := by
  have h1 := inner_bondD ω m u (-v)
  rw [map_neg, inner_neg_neg, inner_bondD] at h1
  linarith

/-- **An eigenvector that every one-site translation fixes up to a sign has no first-order energy.** -/
theorem moveE_one_of_signs {κ : ℝ} {v : L2 (sliceHaar 2 (2 * m))} (hv : transferW ω (2 * m) v = κ • v)
    (hs : ∀ δ, trO (cor m δ) v = v ∨ trO (cor m δ) v = -v) : moveE ω m 1 v = 0 := by
  have h := sum_moveE_one ω m hv
  have h2 : ∀ δ, moveE ω m 1 (trO (cor m δ) v) = moveE ω m 1 v := fun δ => by
    rcases hs δ with h | h <;> rw [h]
    exact moveE_neg ω m 1 v
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have c8 : (Fintype.card (Fin 3 → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.1 h).resolve_left c8

/-! ## The vacuum -/

/-- Every point of the path has some ratio below one. -/
theorem bondT_ratio (u : ℝ) : ∃ r₀ < 1, HasRatio (bondT ω m u) r₀ := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)))
    (bondK ω m u).continuous.continuousOn
  obtain ⟨r₀, -, hr₀, h⟩ := exists_hasRatio_symm (sliceHaar 2 (2 * m)) (bondK_symm ω m u) (bondK_pos ω m u p) fun q => hp (Set.mem_univ q)
  exact ⟨r₀, hr₀, h⟩

/-- A top vector of a step with a ratio carries the ratio. -/
theorem ratio_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {r : ℝ} (hr : r < 1)
    (h : HasRatio T r) {lam : ℝ} {Ω : H} (htop : ∀ g, ‖T g‖ ≤ lam * ‖g‖) (hΩ1 : ‖Ω‖ = 1) (hΩ : T Ω = lam • Ω) (hl : 0 < lam) :
    ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖ := by
  obtain ⟨lam', Ω', hl', hΩ1', hΩ', hf⟩ := h
  have h1 : lam' ≤ lam := by have := htop Ω'; rwa [hΩ', norm_smul, hΩ1', mul_one, mul_one, Real.norm_of_nonneg hl'.le] at this
  have h2 : lam ≤ lam' := by
    have := norm_le_of_ratio hs hl' hr.le hΩ1' hΩ' hf Ω
    rwa [hΩ, norm_smul, hΩ1, mul_one, mul_one, Real.norm_of_nonneg hl.le] at this
  have h3 : lam' = lam := le_antisymm h1 h2
  subst h3
  have h4 := eq_smul_top hl' hr hΩ' hΩ1' hf hΩ
  intro f h0
  refine hf f ?_
  have h5 : inner ℝ Ω' Ω ≠ 0 := fun h => by rw [h, zero_smul] at h4; rw [h4, norm_zero] at hΩ1; exact zero_ne_one hΩ1
  rw [h4, real_inner_smul_left] at h0
  exact (mul_eq_zero.1 h0).resolve_left h5

/-- The kernel of a step is invariant under translations. -/
theorem kernelW_tr (a : SliceSite L) (U V : SliceConfig 2 L) : kernelW ω L (trE a U, trE a V) = kernelW ω L (U, V) := by
  rw [← halfK_one]
  show Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) (trE a U) / 2)) * lkR ω (fun _ _ => (1 : ℝ)) (trE a U) (trE a V) *
      Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) (trE a V) / 2)) =
    Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) U / 2)) * lkR ω (fun _ _ => (1 : ℝ)) U V * Real.exp (-(spR ω (fun _ _ => (1 : ℝ)) V / 2))
  have h1 : ∀ A : SliceConfig 2 L, spR ω (fun _ _ => (1 : ℝ)) (trE a A) = spR ω (fun _ _ => (1 : ℝ)) A := fun A => spR_tr ω a (fun _ _ => 1) A
  have h2 : lkR ω (fun _ _ => (1 : ℝ)) (trE a U) (trE a V) = lkR ω (fun _ _ => (1 : ℝ)) U V := by
    unfold lkR
    rw [← (mp_trG a).integral_comp' (f := trG a)]
    exact integral_congr_ae (Eventually.of_forall fun W => congrArg (fun t => Real.exp (-t)) (tmR_tr ω a (fun _ _ => 1) U V W))
  rw [h1, h1, h2]

theorem transferW_symm (L : ℕ) [NeZero L] : ((transferW ω L : L2 (sliceHaar 2 L) →L[ℝ] _) : L2 (sliceHaar 2 L) →ₗ[ℝ] _).IsSymmetric :=
  kerOp_symm _ (kernelW_symm ω)

theorem trO_transferW (a : SliceSite L) (f : L2 (sliceHaar 2 L)) : trO a (transferW ω L f) = transferW ω L (trO a f) :=
  compOp_kerOp (trE a) (mp_trE a) (kernelW_tr ω a) f

/-- **The vacuum pays nothing at first order**, for every weight and every side. -/
theorem moveE_one_vacuum {lam : ℝ} {Ω : L2 (sliceHaar 2 (2 * m))} (hl : 0 < lam) (htop : ∀ g, ‖bondT ω m 1 g‖ ≤ lam * ‖g‖) (hΩ1 : ‖Ω‖ = 1)
    (hΩ : bondT ω m 1 Ω = lam • Ω) : moveE ω m 1 Ω = 0 := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨r₀, hr₀, h⟩ := bondT_ratio ω m 1
  have hf := ratio_top (kerOp_symm _ (bondK_symm ω m 1)) hr₀ h htop hΩ1 hΩ hl
  set T := transferW ω (2 * m) with hT
  have e : ∀ g, bondT ω m 1 g = T (T g) := fun g => by rw [bondT_one]; rfl
  -- the top of `T²` is simple, so `Ω` is an eigenvector of `T` and of every translation
  have h1 : T Ω = inner ℝ Ω (T Ω) • Ω := eq_smul_top hl hr₀ hΩ hΩ1 hf (by rw [e, ← map_smul, ← hΩ, e])
  refine moveE_one_of_signs ω m h1 fun δ => ?_
  have h2 : trO (cor m δ) Ω = inner ℝ Ω (trO (cor m δ) Ω) • Ω := eq_smul_top hl hr₀ hΩ hΩ1 hf (by
    rw [e, ← trO_transferW, ← trO_transferW, ← e, hΩ, map_smul])
  have h3 : ‖trO (cor m δ) Ω‖ = 1 := by
    have := inner_compOp (trE (cor m δ)) (mp_trE (cor m δ)) Ω Ω
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hΩ1] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this
  have h4 : |inner ℝ Ω (trO (cor m δ) Ω)| = 1 := by
    rw [h2, norm_smul, hΩ1, mul_one] at h3; exact h3
  rcases (abs_eq zero_le_one).1 h4 with h5 | h5
  · left; rw [h2, h5, one_smul]
  · right; rw [h2, h5, neg_one_smul]

/-! ## `MoveBound` at the uniform end -/

/-- **At the uniform end the inequality holds with every loss exactly when the whole level pays nothing.** -/
theorem moveBound_one_iff (hpos : ∀ f, 0 ≤ inner ℝ f (transferW ω (2 * m) f)) {r : ℝ} (hr : 0 < r) :
    (∀ M : ℝ, 0 < M → MoveBound ω m 1 M r) ↔
      ∀ (lam : ℝ) (Ω v : L2 (sliceHaar 2 (2 * m))), 0 < lam → (∀ g, ‖bondT ω m 1 g‖ ≤ lam * ‖g‖) → ‖Ω‖ = 1 → bondT ω m 1 Ω = lam • Ω →
        ‖v‖ = 1 → inner ℝ Ω v = 0 → bondT ω m 1 v = (r * lam) • v → moveE ω m 1 v = 0 := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  constructor
  · intro h lam Ω v hl htop hΩ1 hΩ hv1 ho hv
    set T := transferW ω (2 * m) with hT
    have e : ∀ g, bondT ω m 1 g = T (T g) := fun g => by rw [bondT_one]; rfl
    have hrl : 0 < r * lam := mul_pos hr hl
    -- each state at the level pays at least nothing
    have key : ∀ w : L2 (sliceHaar 2 (2 * m)), ‖w‖ = 1 → inner ℝ Ω w = 0 → bondT ω m 1 w = (r * lam) • w → 0 ≤ moveE ω m 1 w := fun w hw1 hwo hw => by
      by_contra hneg; push Not at hneg
      have h1 := h (-(moveE ω m 1 w) / (r * lam)) (div_pos (neg_pos.2 hneg) hrl) lam Ω w hl htop hΩ1 hΩ hw1 hwo hw
      rw [moveE_one_vacuum ω m hl htop hΩ1 hΩ, zero_div, zero_sub, neg_div] at h1
      exact lt_irrefl _ h1
    have hTv : T v = Real.sqrt (r * lam) • v := level_of_sq hpos hrl (by rw [← e, hv])
    have hsum := sum_moveE_one ω m hTv
    -- the translates of the vacuum are the vacuum up to a sign, so the translates of `v` stay orthogonal to it
    have hsa : ∀ (a : SliceSite (2 * m)) f, bondT ω m 1 (trO a f) = trO a (bondT ω m 1 f) := fun a f => by
      rw [e, e, trO_transferW, trO_transferW]
    obtain ⟨r₀, hr₀, hR⟩ := bondT_ratio ω m 1
    have hf := ratio_top (kerOp_symm _ (bondK_symm ω m 1)) hr₀ hR htop hΩ1 hΩ hl
    have hnorm : ∀ (a : SliceSite (2 * m)) f, ‖trO a f‖ = ‖f‖ := fun a f => by
      have := inner_compOp (trE a) (mp_trE a) f f
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have hr1 : r * lam ≠ lam := fun h1 => by
      have h2 : ‖bondT ω m 1 v‖ ≤ r₀ * lam * ‖v‖ := hf v ho
      rw [hv, h1, norm_smul, hv1, mul_one, mul_one, Real.norm_of_nonneg hl.le] at h2
      nlinarith
    have horth : ∀ a : SliceSite (2 * m), inner ℝ Ω (trO a v) = 0 := fun a => by
      have h1 := kerOp_symm (sliceHaar 2 (2 * m)) (bondK_symm ω m 1) Ω (trO a v)
      have h2 : inner ℝ (bondT ω m 1 Ω) (trO a v) = inner ℝ Ω (bondT ω m 1 (trO a v)) := h1
      rw [hΩ, hsa, hv, map_smul, real_inner_smul_left, inner_smul_right] at h2
      have h3 : (lam - r * lam) * inner ℝ Ω (trO a v) = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hr1))
    have hall : ∀ δ ∈ (Finset.univ : Finset (Fin 3 → Bool)), 0 ≤ moveE ω m 1 (trO (cor m δ) v) := fun δ _ =>
      key _ (by rw [hnorm, hv1]) (horth _) (by rw [hsa, hv, map_smul])
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hall).1 hsum (fun _ => false) (Finset.mem_univ _)
    have hid : trO (cor m fun _ => false) v = v := by
      have hc : cor m (fun _ => false) = 0 := by funext ρ; simp [cor]
      apply Lp.ext
      filter_upwards [compOp_ae (trE (cor m fun _ => false)) (mp_trE _) v] with U hU
      show compOp (trE (cor m fun _ => false)) (mp_trE _) v U = v U
      rw [hU]; congr 1
      funext x i
      show U (x + cor m fun _ => false) i = U x i
      rw [hc, add_zero]
    rwa [hid] at h0
  · intro h M hM lam Ω v hl htop hΩ1 hΩ hv1 ho hv
    rw [moveE_one_vacuum ω m hl htop hΩ1 hΩ, h lam Ω v hl htop hΩ1 hΩ hv1 ho hv, zero_div, zero_div, sub_zero]
    exact hM

/-- **On a simple level the inequality holds at the uniform end with every loss.** -/
theorem moveBound_one_of_simple (hpos : ∀ f, 0 ≤ inner ℝ f (transferW ω (2 * m) f)) {r : ℝ} (hr : 0 < r)
    (hsimple : ∀ (lam : ℝ) (v w : L2 (sliceHaar 2 (2 * m))), 0 < lam → ‖v‖ = 1 → ‖w‖ = 1 → bondT ω m 1 v = (r * lam) • v →
      bondT ω m 1 w = (r * lam) • w → w = v ∨ w = -v) {M : ℝ} (hM : 0 < M) : MoveBound ω m 1 M r := by
  refine (moveBound_one_iff ω m hpos hr).2 (fun lam Ω v hl htop hΩ1 hΩ hv1 ho hv => ?_) M hM
  have e : ∀ g, bondT ω m 1 g = transferW ω (2 * m) (transferW ω (2 * m) g) := fun g => by rw [bondT_one]; rfl
  refine moveE_one_of_signs ω m (level_of_sq hpos (mul_pos hr hl) (by rw [← e, hv])) fun δ => ?_
  refine hsimple lam v _ hl hv1 ?_ hv ?_
  · have := inner_compOp (trE (cor m δ)) (mp_trE (cor m δ)) v v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv1] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this
  · rw [e, ← trO_transferW, ← trO_transferW, ← e, hv, map_smul]

/-! ## Which levels `MoveBoundAt` speaks about -/

/-- **Above the ratio there is no state, so there is nothing to bound.** -/
theorem moveBound_of_ratio {u q r : ℝ} (hq1 : q < 1) (h : HasRatio (bondT ω m u) q) (hqr : q < r) (M : ℝ) : MoveBound ω m u M r := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  intro lam Ω v hl htop hΩ1 hΩ hv1 ho hv
  have h1 : ‖bondT ω m u v‖ ≤ q * lam * ‖v‖ := ratio_top (kerOp_symm _ (bondK_symm ω m u)) hq1 h htop hΩ1 hΩ hl v ho
  rw [hv, norm_smul, hv1, mul_one, mul_one, Real.norm_eq_abs] at h1
  have h2 := (le_abs_self _).trans h1
  exact absurd (mul_lt_mul_of_pos_right hqr hl) (not_lt.2 h2)

/-- **`MoveBoundAt` gives the ratio on the moving threshold at every point of the path**, not only at its end. -/
theorem pathRatio_of_moveBoundAt {η : ℝ} {N : ℕ} (h0 : 0 ≤ η) (h1 : η < 1) (h : MoveBoundAt ω η N) (hN : N ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (hr : HasRatio (movedT ω m) (Real.exp (-δ))) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    HasRatio (bondT ω m b) (Real.exp (-δ) * Real.exp (η * δ * b)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set r : ℝ → ℝ := fun u => Real.exp (-δ) * Real.exp (η * δ * u) with hrdef
  have hrd : ∀ u, HasDerivAt r (η * δ * r u) u := fun u => by
    have h1 : HasDerivAt (fun u => η * δ * u) (η * δ) u := by simpa using (hasDerivAt_id u).const_mul (η * δ)
    refine ((h1.exp).const_mul (Real.exp (-δ))).congr_deriv ?_
    simp only [hrdef]; ring
  have hr0 : ∀ u, 0 < r u := fun u => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hsub : ∀ {u}, u ∈ Icc (0 : ℝ) b → u ∈ Icc (0 : ℝ) 1 := fun hu => ⟨hu.1, hu.2.trans hb.2⟩
  refine ratio_of_path (T := fun u => bondT ω m u) (T' := fun u => bondD ω m u) (r := r) (r' := fun u => η * δ * r u) hb.1
    (fun u _ => (hasDerivAt_bondT ω m u).continuousAt.continuousWithinAt) (fun u _ => (hrd u).continuousAt.continuousWithinAt)
    (fun u _ => kerOp_compact _ _) (fun u _ => kerOp_symm _ (bondK_symm ω m u)) (fun u _ => bondT_nonneg ω m u) (fun u _ => bondT_ratio ω m u)
    (fun u _ => hr0 u) (fun u hu => ?_) (fun u _ => (hasDerivAt_bondT ω m u).hasDerivWithinAt) (fun u _ => (hrd u).hasDerivWithinAt)
    (fun u hu lam Ω v hl htop hΩ1 hΩ hv1 ho hv => ?_) ?_
  · show Real.exp (-δ) * Real.exp (η * δ * u) < 1
    rw [← Real.exp_add]
    refine Real.exp_lt_one_iff.2 ?_
    have h2 : η * δ * u ≤ η * δ := mul_le_of_le_one_right (mul_nonneg h0 hδ.le) (hsub hu).2
    nlinarith
  · rw [inner_bondD, inner_bondD]
    have h2 := h m hN δ hδ hr u ⟨hu.1, hu.2.trans_le hb.2⟩ lam Ω v hl htop hΩ1 hΩ hv1 ho hv
    have h3 : 0 < r u * lam := mul_pos (hr0 u) hl
    have h4 := mul_lt_mul_of_pos_right h2 h3
    have e : (moveE ω m u Ω / lam - moveE ω m u v / (Real.exp (-δ) * Real.exp (η * δ * u) * lam)) * (r u * lam) =
        r u * moveE ω m u Ω - moveE ω m u v := by
      have h5 : Real.exp (-δ) * Real.exp (η * δ * u) = r u := rfl
      rw [h5]
      have := hl.ne'
      have := (hr0 u).ne'
      field_simp
    rw [e] at h4
    linarith
  · show HasRatio (bondT ω m 0) (r 0)
    have : r 0 = Real.exp (-δ) := by simp [hrdef]
    rw [this, bondT_zero]; exact hr

/-! ## Positivity along the blocking flow -/

/-- A convolution square has a root. -/
theorem hasRoot_convW (ω : PlaqWeight 2) : HasRoot (convW ω) := by
  refine ⟨ω.w, ω.cont, fun g h => ?_⟩
  show ∫ k, ω.w k * ω.w (k⁻¹ * (h * g⁻¹)) ∂sunHaar 2 = _
  rw [← integral_mul_left_eq_self (fun k => ω.w k * ω.w (k⁻¹ * (h * g⁻¹))) h]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  show ω.w (h * k) * ω.w ((h * k)⁻¹ * (h * g⁻¹)) = ω.w (h * k) * ω.w (g * k)
  rw [← ω.inv (g * k)]
  congr 2; group

/-- **The transfer operator is positive at every step of the blocking flow from Wilson's weight.** -/
theorem mkIter_nonneg {β : ℝ} (hβ : 0 ≤ β) (i : ℕ) (L : ℕ) [NeZero L] (f : L2 (sliceHaar 2 L)) :
    0 ≤ inner ℝ f (transferW (mkIter i (wilson 2 hβ)) L f) := by
  cases i with
  | zero => rw [mkIter_zero, transferW_wilson]; exact transfer_nonneg 2 L hβ f
  | succ i => rw [mkIter_succ]; exact transferW_nonneg (hasRoot_convW _) L f

/-! ## The translations that survive before the end of the path -/

theorem oddC_even (b x : SliceSite (2 * m)) : oddC m (x + (b + b)) = oddC m x := by
  funext ρ
  have h2 : 2 ∣ 2 * m := Dvd.intro m rfl
  unfold oddC
  show decide ((x ρ + (b ρ + b ρ)).val % 2 = 1) = decide ((x ρ).val % 2 = 1)
  rw [ZMod.val_add, ZMod.val_add (b ρ), Nat.mod_mod_of_dvd _ h2, Nat.add_mod, Nat.mod_mod_of_dvd _ h2]
  have : ((x ρ).val % 2 + ((b ρ).val + (b ρ).val) % 2) % 2 = (x ρ).val % 2 := by omega
  rw [this]

/-- The couplings of the path. -/
def cPath (u : ℝ) : Coup (2 * m) := (fun x j => (1 - u) * (θc (oddC m x) j : ℝ) + u, fun _ _ => u, fun x i => (1 - u) * (τc (oddC m x) i : ℝ) + u)

theorem shC_cPath (b : SliceSite (2 * m)) (u : ℝ) : shC (b + b) (cPath m u) = cPath m u := by
  unfold shC cPath
  simp only [oddC_even]

theorem shC_cMove (b : SliceSite (2 * m)) : shC (b + b) (cMove m) = cMove m := by
  unfold shC cMove
  simp only [oddC_even]

theorem enDiff_eq : enDiff ω m = twoL ω (cMove m) := by
  have : cMove m = cOne (2 * m) - (fun x j => (θc (oddC m x) j : ℝ), fun _ _ => 0, fun x i => (τc (oddC m x) i : ℝ)) := by
    unfold cMove cOne
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext x j
    show (1 : ℝ) = 1 - 0
    ring
  rw [this, map_sub]; rfl

/-- **Translations by even vectors commute with the whole path.** -/
theorem bondT_even (b : SliceSite (2 * m)) (u : ℝ) (f : L2 (sliceHaar 2 (2 * m))) :
    trO (b + b) (bondT ω m u f) = bondT ω m u (trO (b + b) f) := by
  refine compOp_kerOp (trE (b + b)) (mp_trE (b + b)) (fun U V => ?_) f
  show ∫ z, bondW ω m u ((trE (b + b) U, trE (b + b) V), z) ∂midM (2 * m) = ∫ z, bondW ω m u ((U, V), z) ∂midM (2 * m)
  rw [← mid_tr (b + b)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [bondW_apply]
  have h := twoL_tr ω (b + b) (cPath m u) U V z
  rw [shC_cPath] at h
  exact congrArg (fun t => Real.exp (-t)) h

/-- **and keep the energy moved**, at every point of the path. -/
theorem moveE_even (b : SliceSite (2 * m)) (u : ℝ) (v : L2 (sliceHaar 2 (2 * m))) : moveE ω m u (trO (b + b) v) = moveE ω m u v := by
  have h : ∀ w : L2 (sliceHaar 2 (2 * m)), moveE ω m u w = -inner ℝ w (bondD ω m u w) := fun w => by rw [inner_bondD, neg_neg]
  rw [h, h]
  congr 1
  refine form_moved (sliceHaar 2 (2 * m)) (trE (b + b)) (mp_trE (b + b)) (fun U V => ?_) v v
  show ∫ z, bondW ω m u ((trE (b + b) U, trE (b + b) V), z) * -enDiff ω m ((trE (b + b) U, trE (b + b) V), z) ∂midM (2 * m) =
    ∫ z, bondW ω m u ((U, V), z) * -enDiff ω m ((U, V), z) ∂midM (2 * m)
  rw [← mid_tr (b + b)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [bondW_apply, enDiff_eq]
  have h1 := twoL_tr ω (b + b) (cPath m u) U V z
  have h2 := twoL_tr ω (b + b) (cMove m) U V z
  rw [shC_cPath] at h1
  rw [shC_cMove] at h2
  have h3 := congrArg (fun t => Real.exp (-t)) h1
  exact congrArg₂ (fun s t => s * -t) h3 h2

end RH.WeakCoupling

#print axioms RH.WeakCoupling.sum_moveE_one
#print axioms RH.WeakCoupling.moveE_one_vacuum
#print axioms RH.WeakCoupling.moveBound_one_iff
#print axioms RH.WeakCoupling.moveBound_one_of_simple
#print axioms RH.WeakCoupling.moveBound_of_ratio
#print axioms RH.WeakCoupling.pathRatio_of_moveBoundAt
#print axioms RH.WeakCoupling.mkIter_nonneg
#print axioms RH.WeakCoupling.bondT_even
#print axioms RH.WeakCoupling.moveE_even
