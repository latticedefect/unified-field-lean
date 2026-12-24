import Vendor.Whole.Dec24.CentreFlux.GaussVacuum
import Vendor.Whole.Dec23.CubeGlue.LatticeCode

/-!
# The electric flux of a box is the odd 't Hooft flux of the character expansion

On the periodic lattice `(ℤ/L)⁴` with `SU(2)`, `RH.OneBox.fluxZ` is the partition function of the box restricted to the
states of a slice that are odd under the flip `RH.OneBox.flip` (`-1` on the links in the first slice direction through the
plane `x₁ = 0`): the electric flux through that plane. `RH.CubeGlue.flux_sum` writes the partition function as a sum over
fluxes `k` through the faces, and `RH.CubeGlue.wrap` is 't Hooft's magnetic flux of a pattern through the directions
`0, 1`.

* `seamZ N L z β`: the partition function with the faces in the directions `0, 1` at `x 0 + 1 = 0`, `x 1 = 0` multiplied
  by the central `z`. `seamZ_eq`: it is the cyclic integral of the transfer kernel with the last step twisted by the flip
  `RH.CentreFlux.cubeFlip z`, and `twisted_eq_iter` turns that into `∫ iter(x, κ x)`.
* `relabelLinks`, `siteKernel_relabel`, `integral_iter_conj`: a bijection of the sites carries the transfer kernel of one
  slice to the other, so the twisted trace `RH.OneBox.Twist.tw` of the box slice is `seamZ` (`tw_box_eq`).
* `twisted_flux_sum`: `seamZ` is the flux sum with each pattern weighted by `(-1)` to the flux through the seam.
* `seamQ`: the flux through the faces of one pair of directions on the plane shifted back by one step;
  `seamQ_eq_wrap`: on the code `RH.CubeGlue.faceCode` it is `wrap`. So the sign is `-1` exactly for odd `wrap`
  (`seamSign_eq`).
* **`fluxZ_eq_oddWrap`**: `fluxZ / boxZ` on the box `L⁴` is the weight of the patterns with odd 't Hooft flux through the
  directions `0, 1` in the character expansion.

Why it is here: it joins the operator picture of `RH.OneBox` (the electric flux sector of the transfer operator, the
confinement half of `SmallBox`) to the magnetic flux of `RH.CubeGlue`'s code of patterns: on the cubic box the electric
flux weight `fluxZ / boxZ` is the weight of odd wrapped flux in `RH.CubeGlue.flux_sum`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CentreFlux

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.CubeGlue YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

/-! ## Relabelling the sites of a slice -/

section relabel

variable {N : ℕ} {S S' : Type} [Fintype S] [Fintype S'] {sh : Fin 3 → S → S} {sh' : Fin 3 → S' → S'}

/-- The links of `S'` read on `S` through a bijection `e`. -/
def relabelLinks (e : S ≃ S') : Links N S' ≃ᵐ Links N S :=
  (MeasurableEquiv.piCongrLeft (fun _ : S' => Fin 3 → SUN N) e).symm

theorem relabelLinks_apply (e : S ≃ S') (U : Links N S') (x : S) (i : Fin 3) :
    relabelLinks e U x i = U (e x) i := rfl

theorem measurePreserving_relabelLinks (e : S ≃ S') :
    MeasurePreserving (relabelLinks (N := N) e) (linkHaar N S') (linkHaar N S) := by
  unfold linkHaar
  exact (measurePreserving_piCongrLeft (fun _ : S' => Measure.pi fun _ : Fin 3 => sunHaar N) e).symm _

theorem sAct_relabel (e : S ≃ S') (he : ∀ i x, e (sh i x) = sh' i (e x)) (U : Links N S') :
    sAct sh (relabelLinks e U) = sAct sh' U := by
  unfold sAct
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [sPlaq, relabelLinks_apply, he]

theorem tAct_relabel (e : S ≃ S') (he : ∀ i x, e (sh i x) = sh' i (e x)) (U V : Links N S') (W : Rungs N S') :
    tAct sh (relabelLinks e U) (fun x => W (e x)) (relabelLinks e V) = tAct sh' U W V := by
  unfold tAct
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [tPlaq, relabelLinks_apply, he]

theorem stepKernel_relabel (e : S ≃ S') (he : ∀ i x, e (sh i x) = sh' i (e x)) (β : ℝ) (U V : Links N S') :
    stepKernel sh β (relabelLinks e U) (relabelLinks e V) = stepKernel sh' β U V := by
  unfold stepKernel
  have m : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : S' => SUN N) e).symm (rungHaar N S')
      (rungHaar N S) := by
    unfold rungHaar
    exact (measurePreserving_piCongrLeft (fun _ : S' => sunHaar N) e).symm _
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : S' => SUN N) e).symm)]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show Real.exp (-(β * tAct sh (relabelLinks e U) (fun x => W (e x)) (relabelLinks e V))) = _
  rw [tAct_relabel e he]

/-- **A bijection of the sites that carries the shifts carries the transfer kernel.** -/
theorem siteKernel_relabel (e : S ≃ S') (he : ∀ i x, e (sh i x) = sh' i (e x)) (β : ℝ) (U V : Links N S') :
    siteKernel N sh β (relabelLinks e U, relabelLinks e V) = siteKernel N sh' β (U, V) := by
  rw [siteKernel_apply, siteKernel_apply, sAct_relabel e he, sAct_relabel e he, stepKernel_relabel e he]

end relabel

section conj

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem iter_conj {K : C(X × X, ℝ)} {K' : C(Y × Y, ℝ)} (Φ : Y ≃ᵐ X) (hΦ : MeasurePreserving Φ ν μ)
    (hK : ∀ a b, K (Φ a, Φ b) = K' (a, b)) (n : ℕ) (a b : Y) : iter μ K n (Φ a, Φ b) = iter ν K' n (a, b) := by
  induction n generalizing a b with
  | zero => exact hK a b
  | succ n ih =>
    show ∫ z, K (Φ a, z) * iter μ K n (z, Φ b) ∂μ = ∫ z, K' (a, z) * iter ν K' n (z, b) ∂ν
    rw [← hΦ.integral_comp' (f := Φ) fun z => K (Φ a, z) * iter μ K n (z, Φ b)]
    simp only [hK, ih]

/-- **Conjugate kernels have the same twisted traces.** -/
theorem integral_iter_conj {K : C(X × X, ℝ)} {K' : C(Y × Y, ℝ)} (Φ : Y ≃ᵐ X) (hΦ : MeasurePreserving Φ ν μ)
    (hK : ∀ a b, K (Φ a, Φ b) = K' (a, b)) {κ : X → X} {κ' : Y → Y} (hc : ∀ a, Φ (κ' a) = κ (Φ a)) (n : ℕ) :
    ∫ a, iter ν K' n (a, κ' a) ∂ν = ∫ x, iter μ K n (x, κ x) ∂μ := by
  rw [← hΦ.integral_comp' (f := Φ) fun x => iter μ K n (x, κ x)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  show iter ν K' n (a, κ' a) = iter μ K n (Φ a, κ (Φ a))
  rw [← hc, iter_conj Φ hΦ hK]

end conj

/-! ## The twisted cyclic integral -/

section twisted

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem prod_twisted (K : C(X × X, ℝ)) (κ : X → X) (n : ℕ) (u : Fin (n + 1) → X) :
    ∏ t : Fin (n + 1), K (u t, if t + 1 = 0 then κ (u (t + 1)) else u (t + 1)) =
      path K n (u 0) (κ (u 0)) (Fin.tail u) := by
  rw [path_eq_prod, Fin.cons_self_tail]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 2
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.last_add_one, if_pos rfl, Fin.snoc_last]
  · have h : (Fin.castSucc i + 1 : Fin (n + 1)) ≠ 0 := by
      rw [Fin.coeSucc_eq_succ]; exact Fin.succ_ne_zero i
    rw [if_neg h, Fin.coeSucc_eq_succ, Fin.snoc_castSucc]
    rfl

/-- **The cyclic integral with its last step twisted by `κ` is the trace of `T^{n+1}` composed with `κ`.** -/
theorem twisted_eq_iter (K : C(X × X, ℝ)) {κ : X → X} (hκ : Continuous κ) (n : ℕ) :
    ∫ u : ZMod (n + 1) → X, ∏ t : ZMod (n + 1), K (u t, if t + 1 = 0 then κ (u (t + 1)) else u (t + 1))
        ∂(Measure.pi fun _ : ZMod (n + 1) => μ) = ∫ x, iter μ K n (x, κ x) ∂μ := by
  show ∫ u : Fin (n + 1) → X, ∏ t : Fin (n + 1), K (u t, if t + 1 = 0 then κ (u (t + 1)) else u (t + 1))
      ∂(Measure.pi fun _ : Fin (n + 1) => μ) = _
  simp only [prod_twisted]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
  have hv : ∀ p : X × (Fin n → X),
      path K n (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0)
        (κ (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0))
        (Fin.tail ((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X)) =
      path K n p.1 (κ p.1) p.2 := fun p => by
    have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) =
        Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
    rw [e, Fin.cons_zero, Fin.tail_cons]
  simp only [hv]
  have hc : Continuous fun p : X × (Fin n → X) => path K n p.1 (κ p.1) p.2 := (continuous_path K n).comp
    (f := fun p : X × (Fin n → X) => (p.1, κ p.1, p.2))
    (continuous_fst.prodMk ((hκ.comp continuous_fst).prodMk continuous_snd))
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_path μ K n x (κ x))

end twisted

/-! ## The partition function with a twisted seam -/

section seam

variable {N L : ℕ} [NeZero L] {z : SUN N}

/-- `z` on the faces in the directions `0, 1` at the sites with `x 0 + 1 = 0` and `x 1 = 0`. -/
def seamSig (z : SUN N) (x : LatticeSite L) (μ ν : Fin 4) : SUN N :=
  if μ = 0 ∧ ν = 1 ∧ x 0 + 1 = 0 ∧ x 1 = 0 then z else 1

/-- The Wilson action with the faces of the seam multiplied by `z`. -/
def seamAction (N L : ℕ) [NeZero L] (z : SUN N) (β : ℝ) (U : LatticeConfig N L) : ℝ :=
  β * ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
    plaq N (seamSig z x μ ν * plaquetteHolonomy U x μ ν)

/-- **The partition function with a twisted seam.** -/
def seamZ (N L : ℕ) [NeZero L] (z : SUN N) (β : ℝ) : ℝ :=
  ∫ U, Real.exp (-seamAction N L z β U) ∂latticeHaar N L

/-- The slice after the step `t`, flipped when the step crosses the seam. -/
def seamTw (z : SUN N) (t : ZMod L) (V : SliceConfig N L) : SliceConfig N L :=
  if t + 1 = 0 then twistLinks (cubeFlip z) V else V

theorem cubeFlip_central (hz : ∀ g, z * g = g * z) (x : SliceSite L) (i : Fin 3) (g : SUN N) :
    cubeFlip z x i * g = g * cubeFlip z x i := by
  unfold cubeFlip
  split_ifs
  · exact hz g
  · simp

theorem timePlaquette_twist {c : SliceSite L → Fin 3 → SUN N} (hc : ∀ x i g, c x i * g = g * c x i)
    (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) (x : SliceSite L) (i : Fin 3) :
    timePlaquette U W (twistLinks c V) x i = c x i * timePlaquette U W V x i := by
  show W x * (c x i * V x i) * (W (sliceShift x i))⁻¹ * (U x i)⁻¹ =
    c x i * (W x * V x i * (W (sliceShift x i))⁻¹ * (U x i)⁻¹)
  rw [← mul_assoc (W x), ← hc x i (W x)]
  simp only [mul_assoc]

theorem succ_eq_one_iff (i : Fin 3) : i.succ = (1 : Fin 4) ↔ i = 0 := by fin_cases i <;> decide

theorem seamDensity_slices (hz : ∀ g, z * g = g * z) (U : LatticeConfig N L) (t : ZMod L) (x : SliceSite L) :
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
        plaq N (seamSig z (Fin.cons t x : LatticeSite L) μ ν * plaquetteHolonomy U (Fin.cons t x) μ ν) =
      (∑ i : Fin 3, plaq N (timePlaquette ((slices N L U).2 t) ((slices N L U).1 t)
        (seamTw z t ((slices N L U).2 (t + 1))) x i)) +
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j),
          plaq N (slicePlaquette ((slices N L U).2 t) x i j) := by
  have hT : ∀ i : Fin 3, seamSig z (Fin.cons t x : LatticeSite L) 0 i.succ * plaquetteHolonomy U (Fin.cons t x) 0 i.succ =
      timePlaquette ((slices N L U).2 t) ((slices N L U).1 t) (seamTw z t ((slices N L U).2 (t + 1))) x i := fun i => by
    have h0 : plaquetteHolonomy U (Fin.cons t x) 0 i.succ =
        timePlaquette ((slices N L U).2 t) ((slices N L U).1 t) ((slices N L U).2 (t + 1)) x i := by
      simp only [plaquetteHolonomy, timePlaquette, slices_fst, slices_snd, latticeShift_zero, latticeShift_succ]
    rw [h0]
    by_cases ht : t + 1 = 0
    · rw [seamTw, if_pos ht, timePlaquette_twist (cubeFlip_central hz)]
      congr 1
      simp only [seamSig, cubeFlip, Fin.cons_zero, Fin.cons_one, ht, succ_eq_one_iff, true_and]
    · rw [seamTw, if_neg ht]
      simp only [seamSig, Fin.cons_zero, ht, false_and, and_false, if_false, one_mul]
  have hS : ∀ i j : Fin 3, seamSig z (Fin.cons t x : LatticeSite L) i.succ j.succ *
      plaquetteHolonomy U (Fin.cons t x) i.succ j.succ = slicePlaquette ((slices N L U).2 t) x i j := fun i j => by
    have h1 : seamSig z (Fin.cons t x : LatticeSite L) i.succ j.succ = 1 := by
      simp only [seamSig, Fin.succ_ne_zero, false_and, if_false]
    rw [h1, one_mul]
    simp only [plaquetteHolonomy, slicePlaquette, slices_snd, latticeShift_succ]
  rw [Fin.sum_univ_succ (n := 3)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
    exact Finset.sum_congr rfl fun i _ => by rw [hT i]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [Fin.not_lt_zero, if_false, zero_add, Fin.succ_lt_succ_iff]
    exact Finset.sum_congr rfl fun j _ => by rw [hS i j]

theorem seamAction_slices (hz : ∀ g, z * g = g * z) (β : ℝ) (U : LatticeConfig N L) :
    seamAction N L z β U = β * ∑ t : ZMod L, (sliceAction ((slices N L U).2 t) +
      timeAction ((slices N L U).2 t) ((slices N L U).1 t) (seamTw z t ((slices N L U).2 (t + 1)))) := by
  unfold seamAction
  congr 1
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin 4 => ZMod L)
    (fun p => ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
      plaq N (seamSig z (Fin.cons p.1 p.2 : LatticeSite L) μ ν * plaquetteHolonomy U (Fin.cons p.1 p.2) μ ν)) _
    fun p => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [seamDensity_slices hz, Finset.sum_add_distrib]
  rw [add_comm]
  rfl

theorem continuous_seamTw (z : SUN N) (t : ZMod L) : Continuous (seamTw (L := L) z t) := by
  unfold seamTw
  split_ifs
  · exact continuous_twistLinks
  · exact continuous_id

theorem sliceAction_seamTw (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (t : ZMod L) (V : SliceConfig N L) :
    sliceAction (seamTw z t V) = sliceAction V := by
  unfold seamTw
  split_ifs
  · exact sAct_twist (centreTwist_cubeFlip (L := L) hz hz2) V
  · rfl

/-- **The partition function with a twisted seam is the cyclic integral of the transfer kernel with the step across
the seam twisted by the flip.** -/
theorem seamZ_eq (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) :
    seamZ N L z β = ∫ u, ∏ t : ZMod L, transferKernel N L β (u t, seamTw z t (u (t + 1)))
      ∂(Measure.pi fun _ : ZMod L => sliceHaar N L) := by
  let F : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) → ℝ := fun p =>
    Real.exp (-(β * ∑ t : ZMod L, (sliceAction (p.2 t) + timeAction (p.2 t) (p.1 t) (seamTw z t (p.2 (t + 1))))))
  have h1 : seamZ N L z β =
      ∫ p, F p ∂((Measure.pi fun _ : ZMod L => gaugeHaar N L).prod (Measure.pi fun _ : ZMod L => sliceHaar N L)) := by
    rw [← (measurePreserving_slices N L).integral_comp' (f := slices N L)]
    unfold seamZ
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [F, seamAction_slices hz]
  have hc : Continuous F := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).neg
    refine (continuous_sliceAction.comp (by fun_prop)).add ?_
    exact continuous_timeAction.comp
      (f := fun p : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) =>
        ((p.2 t, seamTw z t (p.2 (t + 1))), p.1 t))
      (((continuous_apply t).comp continuous_snd).prodMk
        ((continuous_seamTw z t).comp ((continuous_apply (t + 1)).comp continuous_snd)) |>.prodMk
          ((continuous_apply t).comp continuous_fst))
  rw [h1, integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ∫ W, F (W, U) ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) =
    ∏ t, transferKernel N L β (U t, seamTw z t (U (t + 1)))
  have hF : ∀ W : ZMod L → SliceGauge N L, F (W, U) =
      (∏ t, Real.exp (-(β * sliceAction (U t)))) *
        ∏ t, Real.exp (-(β * timeAction (U t) (W t) (seamTw z t (U (t + 1))))) := fun W => by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    refine congrArg Real.exp ?_
    show -(β * ∑ t : ZMod L, (sliceAction (U t) + timeAction (U t) (W t) (seamTw z t (U (t + 1))))) = _
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun t (W : SliceGauge N L) => Real.exp (-(β * timeAction (U t) W (seamTw z t (U (t + 1))))))]
  have hsq : ∏ t, Real.exp (-(β * sliceAction (U t))) =
      (∏ t, Real.exp (-(β / 2 * sliceAction (U t)))) * ∏ t, Real.exp (-(β / 2 * sliceAction (U (t + 1)))) := by
    have hr : ∏ t, Real.exp (-(β / 2 * sliceAction (U (t + 1)))) = ∏ t, Real.exp (-(β / 2 * sliceAction (U t))) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) fun t => Real.exp (-(β / 2 * sliceAction (U t)))
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [transferKernel_apply, sliceAction_seamTw hz hz2]
  unfold linkKernel
  ring

end seam

/-! ## The twisted trace of the box is the seam partition function -/

theorem flip_cubeFlip (l : ℕ) {N : ℕ} (z : SUN N) (x : SliceSite (l + 1)) (i : Fin 3) :
    RH.OneBox.flip z (l + 1) (l + 1) (l + 1) (cubeSites l x) i = cubeFlip z x i := by
  have key : ((cubeSites l x).1 : ℕ) = 0 ↔ x 0 = 0 := ZMod.val_eq_zero (x 0)
  unfold RH.OneBox.flip cubeFlip
  by_cases h : i = 0 ∧ x 0 = 0
  · rw [if_pos ⟨h.1, key.2 h.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1, key.1 h'.2⟩), if_neg h]

/-- **The twisted trace of the box slice is the partition function with a twisted seam.** -/
theorem tw_box_eq (l : ℕ) (β : ℝ) :
    (boxTwist 2 negOne_central negOne_sq β (l + 1) (l + 1) (l + 1)).tw (l + 1) = seamZ 2 (l + 1) negOne β := by
  have hΦ : MeasurePreserving (relabelLinks (N := 2) (cubeSites l))
      (linkHaar 2 (Fin (l + 1) × Fin (l + 1) × Fin (l + 1))) (sliceHaar 2 (l + 1)) :=
    measurePreserving_relabelLinks (cubeSites l)
  have hK : ∀ a b, transferKernel 2 (l + 1) β (relabelLinks (cubeSites l) a, relabelLinks (cubeSites l) b) =
      siteKernel 2 (sliceSh (l + 1) (l + 1) (l + 1)) β (a, b) := fun a b =>
    siteKernel_relabel (sh := fun i x => sliceShift x i) (cubeSites l) (fun i x => cubeSites_shift l i x) β a b
  have hc : ∀ a, relabelLinks (cubeSites l) ((boxTwist 2 negOne_central negOne_sq β (l + 1) (l + 1) (l + 1)).κ a) =
      twistLinks (cubeFlip negOne) (relabelLinks (cubeSites l) a) := fun a => by
    funext x i
    show RH.OneBox.flip negOne (l + 1) (l + 1) (l + 1) (cubeSites l x) i * a (cubeSites l x) i =
      cubeFlip negOne x i * a (cubeSites l x) i
    rw [flip_cubeFlip]
  rw [Twist.tw, Nat.add_sub_cancel, integral_iter_conj (relabelLinks (cubeSites l)) hΦ hK hc l,
    seamZ_eq negOne_central negOne_sq]
  exact (twisted_eq_iter (sliceHaar 2 (l + 1)) (transferKernel 2 (l + 1) β) continuous_twistLinks l).symm

/-! ## The flux sum with a twisted seam -/

section fluxes

variable {L : ℕ} [NeZero L]

theorem negOne_eq : RH.OneBox.negOne = YMIRBasin.ConcreteHaar.negOne := Subtype.ext rfl

/-- The sign of a flux pattern: `-1` to the total flux through the faces of the seam. -/
def seamSign (k : Face L → ℕ) : ℝ :=
  ∏ p : Face L, if p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 0 + 1 = 0 ∧ p.1 1 = 0 then (-1 : ℝ) ^ k p else 1

theorem chiK_seamSig (m : ℕ) (x : LatticeSite L) (μ ν : Fin 4) (g : SUN 2) :
    chiK m (seamSig RH.OneBox.negOne x μ ν * g) =
      (if μ = 0 ∧ ν = 1 ∧ x 0 + 1 = 0 ∧ x 1 = 0 then (-1 : ℝ) ^ m else 1) * chiK m g := by
  unfold seamSig
  split_ifs
  · rw [negOne_eq, chiK_negOne_mul]
  · rw [one_mul, one_mul]

theorem seam_weight (z : SUN 2) (β : ℝ) (U : LatticeConfig 2 L) :
    Real.exp (-seamAction 2 L z β U) =
      Real.exp (-β) ^ Fintype.card (Face L) * ∏ p : Face L, plaqWeight β (seamSig z p.1 p.2.1.1 p.2.1.2 * hol U p) := by
  have h1 : ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
      plaq 2 (seamSig z x μ ν * plaquetteHolonomy U x μ ν) =
      ∑ p : Face L, (1 - halfReTr (seamSig z p.1 p.2.1.1 p.2.1.2 * hol U p)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2)
      (p := fun p => p.1 < p.2) (by simp) fun p => 1 - halfReTr (seamSig z x p.1 p.2 * plaquetteHolonomy U x p.1 p.2)
    rw [Finset.sum_filter, Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    simp only [Finset.sum_filter]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by simp [RH.TransferOperator.plaq, halfReTr]
  unfold plaqWeight
  rw [seamAction, h1, ← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The flux sum for any continuous family of face variables. -/
theorem flux_sum_gen {β : ℝ} (hβ : 0 < β) (g : Face L → LatticeConfig 2 L → SUN 2) (hg : ∀ p, Continuous (g p)) :
    HasSum (fun k : Face L → ℕ => (∏ p, aW β (k p)) * ∫ U, ∏ p, chiK (k p) (g p U) ∂latticeHaar 2 L)
      (∫ U, ∏ p, plaqWeight β (g p U) ∂latticeHaar 2 L) := by
  have hc : ∀ k : Face L → ℕ, Continuous fun U : LatticeConfig 2 L => ∏ p, aW β (k p) * chiK (k p) (g p U) := fun k =>
    continuous_finsetProd _ fun p _ => continuous_const.mul ((continuous_chiK _).comp (hg p))
  have hb : ∀ (k : Face L → ℕ) (U : LatticeConfig 2 L),
      ‖∏ p, aW β (k p) * chiK (k p) (g p U)‖ ≤ ∏ p, ‖aW β (k p) * 3 ^ k p‖ := fun k U => by
    rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => ?_
    rw [Real.norm_eq_abs (aW β (k p) * 3 ^ k p), abs_mul (aW β (k p)) (3 ^ k p),
      abs_of_nonneg (show (0 : ℝ) ≤ 3 ^ k p by positivity)]
    exact norm_aW_chiK_le (k p) _
  have hs := (prodSeries (Face L) (fun _ k => aW β k * 3 ^ k) fun _ => (summable_aW hβ).congr fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 ^ k by positivity)]).1
  have h := hasSum_integral_of_summable_integral_norm (μ := latticeHaar 2 L)
    (F := fun (k : Face L → ℕ) (U : LatticeConfig 2 L) => ∏ p, aW β (k p) * chiK (k p) (g p U))
    (fun k => integrable_of_continuous_of_compact _ (hc k))
    (Summable.of_nonneg_of_le (fun k => integral_nonneg fun U => norm_nonneg _)
      (fun k => integral_norm_le_of_le _ (hb k)) hs)
  have e1 : ∀ U : LatticeConfig 2 L,
      ∑' k : Face L → ℕ, ∏ p, aW β (k p) * chiK (k p) (g p U) = ∏ p, plaqWeight β (g p U) := fun U => by
    have := (prodSeries (Face L) (fun p k => aW β k * chiK k (g p U)) fun p =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_aW_chiK_le k _) (summable_aW hβ)).2.tsum_eq
    rw [this]
    exact Finset.prod_congr rfl fun p _ => (hasSum_plaqWeight hβ _).tsum_eq
  simp only [e1] at h
  refine h.congr_fun fun k => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun U => Finset.prod_mul_distrib.symm)

/-- **The flux sum with a twisted seam**: each pattern is weighted by `seamSign`. -/
theorem twisted_flux_sum {β : ℝ} (hβ : 0 < β) :
    HasSum (fun k : Face L → ℕ => (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * (seamSign k * fluxAmp k))
      (seamZ 2 L RH.OneBox.negOne β / (Real.exp (-β) * Zβ β) ^ Fintype.card (Face L)) := by
  have h := flux_sum_gen (L := L) hβ
    (fun (p : Face L) (U : LatticeConfig 2 L) => seamSig RH.OneBox.negOne p.1 p.2.1.1 p.2.1.2 * hol U p)
    fun p => continuous_const.mul (continuous_face p)
  have hZ : seamZ 2 L RH.OneBox.negOne β = Real.exp (-β) ^ Fintype.card (Face L) *
      ∫ U, ∏ p, plaqWeight β (seamSig RH.OneBox.negOne p.1 p.2.1.1 p.2.1.2 * hol U p) ∂latticeHaar 2 L := by
    rw [seamZ, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => seam_weight RH.OneBox.negOne β U)
  have hne : Zβ β ^ Fintype.card (Face L) ≠ 0 := pow_ne_zero _ (Zβ_pos β).ne'
  have hne' : Real.exp (-β) ^ Fintype.card (Face L) ≠ 0 := pow_ne_zero _ (Real.exp_pos _).ne'
  have h' := h.div_const (Zβ β ^ Fintype.card (Face L))
  rw [hZ, mul_pow, mul_div_mul_left _ _ hne']
  refine h'.congr_fun fun k => ?_
  have e1 : ∫ U, ∏ p, chiK (k p) (seamSig RH.OneBox.negOne p.1 p.2.1.1 p.2.1.2 * hol U p) ∂latticeHaar 2 L =
      seamSign k * fluxAmp k := by
    rw [seamSign, fluxAmp, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [chiK_seamSig]
    exact Finset.prod_mul_distrib
  have e2 : ∏ p, aW β (k p) = (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * Zβ β ^ Fintype.card (Face L) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [aW_eq_kappa]; ring
  rw [e1, e2]
  field_simp

end fluxes

/-! ## The seam on the code -/

section code

variable {R : Type} [CommRing R] {L : ℕ} [NeZero L]

/-- The total of a word through the faces of the pair `q` on the plane shifted back one step in the first direction of
`q`. -/
def seamQ (q : Pair) : (Face L → R) →ₗ[R] R :=
  ∑ x : LatticeSite L, (if x q.1.1 + 1 = 0 ∧ x q.1.2 = 0 then (1 : R) else 0) • LinearMap.proj (x, q)

theorem seamQ_apply (q : Pair) (c : Face L → R) :
    seamQ q c = ∑ x : LatticeSite L, if x q.1.1 + 1 = 0 ∧ x q.1.2 = 0 then c (x, q) else 0 := by
  simp only [seamQ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, ite_mul, one_mul,
    zero_mul]

theorem seamQ_one (q : Pair) (y : LatticeSite L) (r : Pair) :
    seamQ q (RH.CubeGlue.one (y, r) : Face L → R) = if r = q ∧ y r.1.1 + 1 = 0 ∧ y r.1.2 = 0 then 1 else 0 := by
  rw [seamQ_apply, Finset.sum_eq_single y]
  · by_cases h : r = q
    · subst h; simp [RH.CubeGlue.one]
    · have : (RH.CubeGlue.one (y, r) : Face L → R) (y, q) = 0 := by
        simp [RH.CubeGlue.one, Ne.symm h]
      simp [h, this]
  · intro x _ hx
    have : (RH.CubeGlue.one (y, r) : Face L → R) (x, q) = 0 := by simp [RH.CubeGlue.one, hx]
    simp [this]
  · simp

theorem seamQ_cube (q : Pair) (x : LatticeSite L) {μ ν ρ : Fin 4} (h : μ < ν) (h' : ν < ρ) :
    seamQ q (cubeWord R x h h') = 0 := by
  have h3 := h.trans h'
  simp only [cubeWord, map_add, map_sub, seamQ_one, shift_of_ne x h3.ne, shift_of_ne x h'.ne, shift_of_ne x h.ne,
    shift_of_ne x h'.ne', shift_of_ne x h.ne', shift_of_ne x h3.ne']
  ring

theorem seamQ_cubes (q : Pair) {c : Face L → R} (hc : c ∈ cubes R L) : seamQ q c = 0 := by
  have : cubes R L ≤ LinearMap.ker (seamQ q) :=
    Submodule.span_le.2 (by rintro _ ⟨x, μ, ν, ρ, h, h', rfl⟩; exact seamQ_cube q x h h')
  exact this hc

theorem seamQ_plane (q r : Pair) (y : LatticeSite L) : seamQ q (planeWord R r y) = if q = r then 1 else 0 := by
  rw [seamQ_apply]
  by_cases h : q = r
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single (Function.update (Function.update y q.1.1 (-1)) q.1.2 0)]
    · have hne := q.2.ne
      rw [if_pos ⟨by rw [Function.update_of_ne hne, Function.update_self, neg_add_cancel], Function.update_self _ _ _⟩,
        planeWord, if_pos ⟨rfl, fun i h1 h2 => by simp only [Function.update_of_ne h2, Function.update_of_ne h1]⟩]
    · intro x _ hx
      by_cases h0 : x q.1.1 + 1 = 0 ∧ x q.1.2 = 0
      · rw [if_pos h0, planeWord, if_neg]
        rintro ⟨-, h1⟩
        refine hx (funext fun i => ?_)
        by_cases h2 : i = q.1.2
        · subst h2; rw [Function.update_self, h0.2]
        · rw [Function.update_of_ne h2]
          by_cases h3 : i = q.1.1
          · subst h3; rw [Function.update_self]; exact eq_neg_of_add_eq_zero_left h0.1
          · rw [Function.update_of_ne h3]; exact h1 i h3 h2
      · rw [if_neg h0]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [planeWord, h]

/-- **On the code, the flux through the shifted plane is 't Hooft's wrapped flux.** -/
theorem seamQ_eq_wrap (q : Pair) {c : Face L → R} (hc : c ∈ faceCode R L) : seamQ q c = wrap q c := by
  have h1 := seamQ_cubes q (codeword_decomp hc)
  rw [map_sub, sub_eq_zero, map_sum, Finset.sum_eq_single q] at h1
  · rw [h1, map_smul, seamQ_plane, if_pos rfl, smul_eq_mul, mul_one]
  · intro r _ hr
    rw [map_smul, seamQ_plane, if_neg (Ne.symm hr), smul_zero]
  · simp

end code

/-! ## The flux weight -/

section weight

variable {L : ℕ} [NeZero L]

/-- The pair of directions `0, 1`. -/
abbrev q01 : Pair := ⟨(0, 1), by decide⟩

/-- **The seam sign of a contributing pattern is `-1` exactly when its 't Hooft flux through `0, 1` is odd.** -/
theorem seamSign_eq {k : Face L → ℕ} (h : fluxAmp k ≠ 0) :
    seamSign k = if wrap q01 (fun p => (k p : ZMod 2)) = 1 then -1 else 1 := by
  have hw := seamQ_eq_wrap q01 (flux_codeword h)
  set n := ∑ p ∈ Finset.univ.filter (fun p : Face L => p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 0 + 1 = 0 ∧ p.1 1 = 0), k p
    with hn_def
  have hs : seamSign k = (-1 : ℝ) ^ n := by
    rw [seamSign, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum]
  have hn : (n : ZMod 2) = wrap q01 (fun p => (k p : ZMod 2)) := by
    rw [← hw, seamQ_apply, hn_def, Nat.cast_sum, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single q01]
    · simp
    · intro q _ hq
      rw [if_neg]
      rintro ⟨h1, h2, -⟩
      exact hq (Subtype.ext (Prod.ext h1 h2))
    · simp
  rw [hs]
  rcases Nat.even_or_odd n with he | ho
  · have h0 : (n : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.2 he
    rw [he.neg_one_pow, ← hn, h0, if_neg (by decide)]
  · have h1 : (n : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 ho
    rw [ho.neg_one_pow, ← hn, h1, if_pos rfl]

/-- **The electric flux of a box is the odd 't Hooft flux of the character expansion**: for `SU(2)` on `L⁴` and
`β > 0`, `fluxZ / boxZ` is the weight of the patterns with odd wrapped flux through the directions `0, 1` over the
weight of all patterns. -/
theorem fluxZ_eq_oddWrap (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β) :
    RH.OneBox.fluxZ 2 RH.OneBox.negOne_central RH.OneBox.negOne_sq β L L L L / RH.OneBox.boxZ 2 β L L L L =
      (∑' k : Face L → ℕ, if RH.CubeGlue.wrap ⟨(0, 1), by decide⟩ (fun p => (k p : ZMod 2)) = 1 then
          (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k else 0) /
      (∑' k : Face L → ℕ, (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k) := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have hC : (Real.exp (-β) * Zβ β) ^ Fintype.card (Face (l + 1)) ≠ 0 :=
    pow_ne_zero _ (mul_pos (Real.exp_pos _) (Zβ_pos β)).ne'
  have hbox : boxZ 2 β (l + 1) (l + 1) (l + 1) (l + 1) = wilsonPartitionFunction 2 (l + 1) β :=
    boxZ_wilson 2 (l + 1) β
  have hZw : 0 < wilsonPartitionFunction 2 (l + 1) β := by rw [← hbox]; exact siteZ_pos _ β
  have hflux : fluxZ 2 negOne_central negOne_sq β (l + 1) (l + 1) (l + 1) (l + 1) =
      (wilsonPartitionFunction 2 (l + 1) β - seamZ 2 (l + 1) negOne β) / 2 := by
    unfold fluxZ
    rw [Twist.sec_eq _ (by norm_num), ← boxZ_eq_trZ, hbox, tw_box_eq]
    ring
  have hA := flux_sum (L := l + 1) hβ
  have hB := twisted_flux_sum (L := l + 1) hβ
  have hsgn : ∀ k : Face (l + 1) → ℕ, (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * (seamSign k * fluxAmp k) =
      if wrap q01 (fun p => (k p : ZMod 2)) = 1 then -((∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k)
        else (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k := fun k => by
    by_cases hk : fluxAmp k = 0
    · simp [hk]
    · rw [seamSign_eq hk]
      split_ifs <;> ring
  have hodd : HasSum (fun k : Face (l + 1) → ℕ => if wrap q01 (fun p => (k p : ZMod 2)) = 1 then
      (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) * fluxAmp k else 0)
      ((wilsonPartitionFunction 2 (l + 1) β / (Real.exp (-β) * Zβ β) ^ Fintype.card (Face (l + 1)) -
        seamZ 2 (l + 1) negOne β / (Real.exp (-β) * Zβ β) ^ Fintype.card (Face (l + 1))) / 2) := by
    refine ((hA.sub hB).div_const 2).congr_fun fun k => ?_
    rw [hsgn k]
    split_ifs <;> ring
  rw [hflux, hbox, hodd.tsum_eq, hA.tsum_eq]
  field_simp

end weight

end RH.CentreFlux
