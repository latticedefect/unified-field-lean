import Vendor.Whole.Dec24.TwoDTransfer.WilsonSlice
import Vendor.Whole.Dec23.CubeGlue.LatticeCode

/-!
# A wrapped plane of the 4D lattice is the 2D lattice torus

On the 4D periodic lattice `(ℤ/L)⁴` with product Haar measure `StatementsV3.latticeHaar 2 L`, the plane through `y` in the
directions `q = (μ, ν)` (`RH.CubeGlue.planeWord`) has `L²` faces, and the product of the Wilson plaquette weights over them,
with the centre element `(−1)^tw` on the face at `y`, integrates to the 't Hooft-twisted lattice torus
`YMCentre.Toy2D.torusZ (L - 1) (L - 1) β tw`, for every real `β` (`plane_torus`).

* `measurePreserving_curry_pi`, `measurePreserving_select`: product Haar measure on a nested product, curried, and
  restricted to an injectively indexed set of coordinates, is product Haar measure.
* `twistKer`: the transfer kernel of a row with the twist on its last plaquette; `closedChain_succ`: one step of a closed
  chain integrates out; `cyl_eq_closedChain`: the cylinder against a function of its two end slices is the chain of
  transfer kernels; `torusZ_eq_closedChain`: the twisted torus is the chain closed by the twisted kernel.
* `plane_prod`: the face product of a plane, in the coordinates of the plane, is the Toy2D plaquette product.

Why it is here: Migdal's expansion of the 2D torus (`RH.MigdalJoin.migdal_torus`), its confinement bound and its
transfer operator (`RH.TwoDTransfer.torusZ_eq_cyclic`) are statements about the 2D lattice; this places that lattice inside
the 4D Wilson lattice as its wrapped planes, the planes that generate the face code `RH.CubeGlue.faceCode`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoDTransfer

open MeasureTheory StatementsV3 YMCentre.Toy2D
open YMIRBasin.ConcreteHaar (negOne)

/-! ## Product Haar measure: currying and selecting coordinates -/

section pi

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

theorem measurePreserving_uncurry_pi {ι κ : Type*} [Fintype ι] [Fintype κ] [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X).symm (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν)
      (Measure.pi fun _ : ι × κ => ν) := by
  refine ⟨(MeasurableEquiv.curry ι κ X).symm.measurable, (Measure.pi_eq fun t _ => ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have e : (MeasurableEquiv.curry ι κ X).symm ⁻¹' Set.pi Set.univ t =
      Set.pi Set.univ fun i => Set.pi Set.univ fun k => t (i, k) := by
    ext U
    simp [Set.mem_pi, MeasurableEquiv.coe_curry_symm, Prod.forall]
  rw [e, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- **Currying is measure preserving** for product measures. -/
theorem measurePreserving_curry_pi {ι κ : Type*} [Fintype ι] [Fintype κ] [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X) (Measure.pi fun _ : ι × κ => ν)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν) := by
  have h := MeasurePreserving.symm _ (measurePreserving_uncurry_pi ν (ι := ι) (κ := κ))
  rwa [MeasurableEquiv.symm_symm] at h

/-- **Selecting coordinates is measure preserving**: for an injective `e : J → ι × κ`, the map `U ↦ (j ↦ U (e j))` sends
the nested product of a probability measure to its product over `J`. -/
theorem measurePreserving_select {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J] [IsProbabilityMeasure ν]
    (e : J → ι × κ) (he : Function.Injective e) :
    MeasurePreserving (fun (U : ι → κ → X) (j : J) => U (e j).1 (e j).2)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν) (Measure.pi fun _ : J => ν) := by
  have hm : Measurable fun (U : ι → κ → X) (j : J) => U (e j).1 (e j).2 :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply (e j).2).comp (measurable_pi_apply (e j).1)
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  set T : ι × κ → Set X := fun p => {x | ∀ j, e j = p → x ∈ t j} with hT
  have hpre : (fun (U : ι → κ → X) (j : J) => U (e j).1 (e j).2) ⁻¹' Set.pi Set.univ t =
      Set.pi Set.univ fun i => Set.pi Set.univ fun k => T (i, k) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, hT, Set.mem_ofPred_eq]
    constructor
    · intro h i k j hj
      have := h j
      rw [hj] at this
      exact this
    · intro h j
      exact h (e j).1 (e j).2 j rfl
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type (f := fun p : ι × κ => ν (T p))]
  symm
  refine Finset.prod_of_injOn e he.injOn (fun j _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun p _ hp => ?_)
    (fun j _ => ?_)
  · have hu : T p = Set.univ := by
      ext x
      simp only [hT, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j hj
      exact absurd ⟨j, Finset.mem_coe.2 (Finset.mem_univ j), hj⟩ hp
    simp only [hu, measure_univ]
  · show ν (t j) = ν (T (e j))
    congr 1
    ext x
    simp only [hT, Set.mem_ofPred_eq]
    exact ⟨fun hx j' hj' => by rw [he hj']; exact hx, fun h => h j rfl⟩

end pi

/-! ## Closed chains of a kernel -/

section chain

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- One step of the chain against a function of both ends: `(a, x) ↦ ∫ K(x, y) G(a, y) dμ(y)`. -/
def stepG (K G : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => ∫ y, K (p.2, y) * G (p.1, y) ∂μ, by
    have h : ∀ p : X × X, ∫ y, K (p.2, y) * G (p.1, y) ∂μ =
        inner ℝ (RH.TransferOperator.rowVec μ K p.2) (RH.TransferOperator.rowVec μ G p.1) := fun p =>
      (RH.TransferOperator.inner_rowVec_rowVec μ K G p.2 p.1).symm
    simp only [h]
    exact ((RH.TransferOperator.rowVec μ K).continuous.comp continuous_snd).inner
      ((RH.TransferOperator.rowVec μ G).continuous.comp continuous_fst)⟩

theorem stepG_apply (K G : C(X × X, ℝ)) (a x : X) : stepG μ K G (a, x) = ∫ y, K (x, y) * G (a, y) ∂μ := rfl

/-- **The last step of a closed chain integrates out.** -/
theorem closedChain_succ (K G : C(X × X, ℝ)) (n : ℕ) :
    ∫ u, G (u 0, u (Fin.last (n + 1))) * ∏ t : Fin (n + 1), K (u t.castSucc, u t.succ)
        ∂(Measure.pi fun _ : Fin (n + 2) => μ) =
      ∫ u, stepG μ K G (u 0, u (Fin.last n)) * ∏ t : Fin n, K (u t.castSucc, u t.succ)
        ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) (Fin.last (n + 1))).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last (n + 1))).symm)]
  have hv : ∀ p : X × (Fin (n + 1) → X),
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) (Fin.last (n + 1))).symm p : Fin (n + 2) → X) =
        Fin.snoc p.2 p.1 := fun p => Fin.insertNth_last' p.1 p.2
  simp only [hv]
  have hw : ∀ p : X × (Fin (n + 1) → X),
      G ((Fin.snoc p.2 p.1 : Fin (n + 2) → X) 0, (Fin.snoc p.2 p.1 : Fin (n + 2) → X) (Fin.last (n + 1))) *
        ∏ t : Fin (n + 1), K ((Fin.snoc p.2 p.1 : Fin (n + 2) → X) t.castSucc, (Fin.snoc p.2 p.1 : Fin (n + 2) → X) t.succ) =
      (∏ t : Fin n, K (p.2 t.castSucc, p.2 t.succ)) * (K (p.2 (Fin.last n), p.1) * G (p.2 0, p.1)) := fun p => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.succ_castSucc]
    have h0 : (Fin.snoc p.2 p.1 : Fin (n + 2) → X) 0 = p.2 0 := Fin.snoc_castSucc (α := fun _ => X) p.1 p.2 0
    rw [h0]
    ring
  simp only [hw]
  have hc : Continuous fun p : X × (Fin (n + 1) → X) =>
      (∏ t : Fin n, K (p.2 t.castSucc, p.2 t.succ)) * (K (p.2 (Fin.last n), p.1) * G (p.2 0, p.1)) := by
    refine Continuous.mul (continuous_finsetProd _ fun t _ => K.continuous.comp (by fun_prop)) ?_
    exact (K.continuous.comp (by fun_prop)).mul (G.continuous.comp (by fun_prop))
  rw [integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [integral_const_mul, stepG_apply]
  ring

end chain

/-! ## The cylinder against a function of both ends -/

/-- **The cylinder is the chain of transfer kernels** against any continuous function `G` of its bottom and top slices. -/
theorem cyl_eq_closedChain (β : ℝ) (L : ℕ) [NeZero L] (n : ℕ) (G : C(Slice L × Slice L, ℝ)) :
    ∫ c, G (sliceAt L n c 0, top L n c) * boltz L β n c ∂(cylHaar L n) =
      ∫ u, G (u 0, u (Fin.last n)) * ∏ t : Fin n, sliceKer L β (u t.castSucc, u t.succ)
        ∂(Measure.pi fun _ : Fin (n + 1) => sliceHaar L) := by
  induction n generalizing G with
  | zero =>
    have hmp := measurePreserving_piUnique (fun _ : Fin 1 => sliceHaar L)
    have h := hmp.integral_comp' (f := MeasurableEquiv.piUnique fun _ : Fin 1 => Slice L) fun x => G (x, x)
    show ∫ c : Slice L, G (c, c) * 1 ∂(sliceHaar L) = _
    simp only [mul_one]
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  | succ n ih =>
    rw [closedChain_succ, ← ih]
    change ∫ p : CylConfig L n × Row L, G (sliceAt L (n + 1) p 0, top L (n + 1) p) * boltz L β (n + 1) p
      ∂((cylHaar L n).prod (rowHaar L)) = _
    have ht : ∀ p : CylConfig L n × Row L, top L (n + 1) p = p.2.2 := fun p => rfl
    simp only [sliceAt, boltz, cylSplit_prod, if_pos (Nat.zero_le n), ht]
    have hp : Continuous fun p : CylConfig L n × Row L => (top L n p.1, p.2) :=
      ((continuous_top L n).comp continuous_fst).prodMk continuous_snd
    have hw := (continuous_rowWeight L β).comp hp
    have hG : Continuous fun p : CylConfig L n × Row L => G (sliceAt L n p.1 0, p.2.2) :=
      G.continuous.comp (((continuous_sliceAt L 0 n).comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    have hB : Continuous fun p : CylConfig L n × Row L => boltz L β n p.1 :=
      (continuous_boltz L β n).comp continuous_fst
    have hc : Continuous fun p : CylConfig L n × Row L =>
        G (sliceAt L n p.1 0, p.2.2) * (boltz L β n p.1 * rowWeight L β (top L n p.1) p.2) :=
      hG.mul (hB.mul hw)
    rw [integral_prod _ (integrable_of_continuous_of_compact _ hc)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    have hrow := integral_row_act L β (top L n c) (G.curry (sliceAt L n c 0))
    rw [RH.TransferOperator.act_apply] at hrow
    calc ∫ r, G (sliceAt L n c 0, r.2) * (boltz L β n c * rowWeight L β (top L n c) r) ∂(rowHaar L)
        = ∫ r, boltz L β n c * (rowWeight L β (top L n c) r * (G.curry (sliceAt L n c 0)) r.2) ∂(rowHaar L) :=
          integral_congr_ae (Filter.Eventually.of_forall fun r => by simp only [ContinuousMap.curry_apply]; ring)
      _ = _ := by
          rw [integral_const_mul, hrow, stepG_apply]
          simp only [ContinuousMap.curry_apply]
          ring

/-! ## The twisted torus is a closed chain -/

/-- The weight of one row of `m + 1` plaquettes with the centre element `(−1)^tw` on the plaquette at the last place. -/
def twistRow (m : ℕ) (β : ℝ) (tw : ZMod 2) (s : Slice (m + 1)) (r : Row (m + 1)) : ℝ :=
  ∏ x, plaqWeight β (twistAt m tw x * plaq (m + 1) s r x)

theorem continuous_twistIntegrand (m : ℕ) (β : ℝ) (tw : ZMod 2) :
    Continuous fun q : (Slice (m + 1) × Slice (m + 1)) × Slice (m + 1) => twistRow m β tw q.1.1 (q.2, q.1.2) := by
  unfold twistRow
  refine continuous_finsetProd _ fun x _ => (continuous_plaqWeight β).comp ?_
  unfold plaq
  fun_prop

/-- **The twisted transfer kernel**: one row with the twist on its last plaquette, its time links integrated out. -/
def twistKer (m : ℕ) (β : ℝ) (tw : ZMod 2) : C(Slice (m + 1) × Slice (m + 1), ℝ) :=
  ⟨fun p => ∫ u, twistRow m β tw p.1 (u, p.2) ∂(sliceHaar (m + 1)), by
    have h := continuous_parametric_integral_of_continuous (μ := sliceHaar (m + 1)) (s := Set.univ)
      (f := fun (p : Slice (m + 1) × Slice (m + 1)) (u : Slice (m + 1)) => twistRow m β tw p.1 (u, p.2))
      (continuous_twistIntegrand m β tw) isCompact_univ
    simpa using h⟩

theorem twistKer_apply (m : ℕ) (β : ℝ) (tw : ZMod 2) (s s' : Slice (m + 1)) :
    twistKer m β tw (s, s') = ∫ u, twistRow m β tw s (u, s') ∂(sliceHaar (m + 1)) := rfl

/-- The twisted kernel with its arguments exchanged, as a function of the bottom and top slices of a cylinder. -/
def twistEnds (m : ℕ) (β : ℝ) (tw : ZMod 2) : C(Slice (m + 1) × Slice (m + 1), ℝ) :=
  (twistKer m β tw).comp ⟨Prod.swap, continuous_swap⟩

theorem twistEnds_apply (m : ℕ) (β : ℝ) (tw : ZMod 2) (a x : Slice (m + 1)) :
    twistEnds m β tw (a, x) = twistKer m β tw (x, a) := rfl

/-- **The twisted torus is the chain of transfer kernels closed by the twisted kernel**: for every real `β`,
`torusZ m n β tw = ∫ (∏_{t < n} K(u_t, u_{t+1})) K^tw(u_n, u_0)`. -/
theorem torusZ_eq_closedChain (m n : ℕ) (β : ℝ) (tw : ZMod 2) :
    torusZ m n β tw = ∫ u, twistEnds m β tw (u 0, u (Fin.last n)) *
      ∏ t : Fin n, sliceKer (m + 1) β (u t.castSucc, u t.succ) ∂(Measure.pi fun _ : Fin (n + 1) => sliceHaar (m + 1)) := by
  rw [← cyl_eq_closedChain]
  have hp : Continuous fun p : TorusConfig m n => (top (m + 1) n p.1, (p.2, sliceAt (m + 1) n p.1 0)) :=
    ((continuous_top (m + 1) n).comp continuous_fst).prodMk
      (continuous_snd.prodMk ((continuous_sliceAt (m + 1) 0 n).comp continuous_fst))
  have hr : Continuous fun p : Slice (m + 1) × Row (m + 1) => twistRow m β tw p.1 p.2 := by
    unfold twistRow
    refine continuous_finsetProd _ fun x _ => (continuous_plaqWeight β).comp ?_
    unfold plaq
    fun_prop
  have hr' := hr.comp hp
  have hB : Continuous fun p : TorusConfig m n => boltz (m + 1) β n p.1 :=
    (continuous_boltz (m + 1) β n).comp continuous_fst
  have hc : Continuous fun p : TorusConfig m n =>
      boltz (m + 1) β n p.1 * twistRow m β tw (top (m + 1) n p.1) (p.2, sliceAt (m + 1) n p.1 0) := hB.mul hr'
  unfold torusZ torusHaar
  have hwt : ∀ p : TorusConfig m n, torusWeight m n β tw p =
      boltz (m + 1) β n p.1 * twistRow m β tw (top (m + 1) n p.1) (p.2, sliceAt (m + 1) n p.1 0) := fun p => rfl
  simp only [hwt]
  rw [integral_prod _ (integrable_of_continuous_of_compact _ hc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  show ∫ u, boltz (m + 1) β n c * twistRow m β tw (top (m + 1) n c) (u, sliceAt (m + 1) n c 0) ∂(sliceHaar (m + 1)) = _
  rw [integral_const_mul]
  dsimp only
  rw [twistEnds_apply, twistKer_apply]
  ring

/-! ## The plane in its own coordinates -/

section plane

variable {m : ℕ} (y : LatticeSite (m + 1))

/-- The coordinate `y_d + 1 + σ` of the `σ`-th site in the direction `d`; the last place is `y_d`. -/
def coord (d : Fin 4) (σ : Fin (m + 1)) : ZMod (m + 1) := y d + 1 + ZMod.finEquiv (m + 1) σ

/-- The place of a coordinate. -/
def uncoord (d : Fin 4) (x : ZMod (m + 1)) : Fin (m + 1) := (ZMod.finEquiv (m + 1)).symm (x - y d - 1)

theorem coord_uncoord (d : Fin 4) (x : ZMod (m + 1)) : coord y d (uncoord y d x) = x := by
  unfold coord uncoord
  rw [RingEquiv.apply_symm_apply]
  ring

theorem uncoord_coord (d : Fin 4) (σ : Fin (m + 1)) : uncoord y d (coord y d σ) = σ := by
  unfold coord uncoord
  rw [show y d + 1 + ZMod.finEquiv (m + 1) σ - y d - 1 = ZMod.finEquiv (m + 1) σ by ring, RingEquiv.symm_apply_apply]

theorem coord_succ (d : Fin 4) (σ : Fin (m + 1)) : coord y d (σ + 1) = coord y d σ + 1 := by
  unfold coord
  rw [map_add, map_one]
  ring

theorem coord_last (d : Fin 4) : coord y d (Fin.last m) = y d := by
  have h : ZMod.finEquiv (m + 1) (Fin.last m) + 1 = 0 := by
    rw [← map_one (ZMod.finEquiv (m + 1)), ← map_add, Fin.last_add_one, map_zero]
  unfold coord
  linear_combination h

theorem coord_eq_iff (d : Fin 4) (σ : Fin (m + 1)) : coord y d σ = y d ↔ σ = Fin.last m := by
  constructor
  · intro h
    rw [← uncoord_coord y d σ, h, ← coord_last y d, uncoord_coord]
  · rintro rfl
    exact coord_last y d

/-- The site of the plane through `y` in the directions `d₁, d₂` at time `τ` (along `d₂`) and place `σ` (along `d₁`). -/
def site (d₁ d₂ : Fin 4) (τ σ : Fin (m + 1)) : LatticeSite (m + 1) :=
  Function.update (Function.update y d₁ (coord y d₁ σ)) d₂ (coord y d₂ τ)

variable {d₁ d₂ : Fin 4} (h : d₁ ≠ d₂)
include h

theorem site_apply_one (τ σ : Fin (m + 1)) : site y d₁ d₂ τ σ d₁ = coord y d₁ σ := by
  rw [site, Function.update_of_ne h, Function.update_self]

theorem site_apply_two (τ σ : Fin (m + 1)) : site y d₁ d₂ τ σ d₂ = coord y d₂ τ := by
  rw [site, Function.update_self]

theorem site_apply_ne (τ σ : Fin (m + 1)) {i : Fin 4} (h1 : i ≠ d₁) (h2 : i ≠ d₂) : site y d₁ d₂ τ σ i = y i := by
  rw [site, Function.update_of_ne h2, Function.update_of_ne h1]

theorem shift_one (τ σ : Fin (m + 1)) : latticeShift (site y d₁ d₂ τ σ) d₁ = site y d₁ d₂ τ (σ + 1) := by
  funext i
  rw [latticeShift, Pi.add_apply, Pi.single_apply]
  by_cases h1 : i = d₁
  · subst h1
    rw [if_pos rfl, site_apply_one y h, site_apply_one y h, coord_succ]
  · rw [if_neg h1, add_zero]
    by_cases h2 : i = d₂
    · subst h2
      rw [site_apply_two y h, site_apply_two y h]
    · rw [site_apply_ne y h _ _ h1 h2, site_apply_ne y h _ _ h1 h2]

theorem shift_two (τ σ : Fin (m + 1)) : latticeShift (site y d₁ d₂ τ σ) d₂ = site y d₁ d₂ (τ + 1) σ := by
  funext i
  rw [latticeShift, Pi.add_apply, Pi.single_apply]
  by_cases h2 : i = d₂
  · subst h2
    rw [if_pos rfl, site_apply_two y h, site_apply_two y h, coord_succ]
  · rw [if_neg h2, add_zero]
    by_cases h1 : i = d₁
    · subst h1
      rw [site_apply_one y h, site_apply_one y h]
    · rw [site_apply_ne y h _ _ h1 h2, site_apply_ne y h _ _ h1 h2]

theorem site_eq_iff (τ σ : Fin (m + 1)) : site y d₁ d₂ τ σ = y ↔ τ = Fin.last m ∧ σ = Fin.last m := by
  constructor
  · intro he
    refine ⟨(coord_eq_iff y d₂ τ).1 ?_, (coord_eq_iff y d₁ σ).1 ?_⟩
    · rw [← site_apply_two y h τ σ, he]
    · rw [← site_apply_one y h τ σ, he]
  · rintro ⟨rfl, rfl⟩
    funext i
    by_cases h1 : i = d₁
    · subst h1; rw [site_apply_one y h, coord_last]
    · by_cases h2 : i = d₂
      · subst h2; rw [site_apply_two y h, coord_last]
      · exact site_apply_ne y h _ _ h1 h2

theorem site_injective : Function.Injective fun a : Fin (m + 1) × Fin (m + 1) => site y d₁ d₂ a.1 a.2 := by
  intro a b hab
  have h1 := congrFun hab d₁
  have h2 := congrFun hab d₂
  simp only [site_apply_one y h, site_apply_two y h] at h1 h2
  have e1 := congrArg (uncoord y d₁) h1
  have e2 := congrArg (uncoord y d₂) h2
  rw [uncoord_coord, uncoord_coord] at e1 e2
  exact Prod.ext e2 e1

theorem site_uncoord {x : LatticeSite (m + 1)} (hx : ∀ i, i ≠ d₁ → i ≠ d₂ → x i = y i) :
    site y d₁ d₂ (uncoord y d₂ (x d₂)) (uncoord y d₁ (x d₁)) = x := by
  funext i
  by_cases h1 : i = d₁
  · subst h1; rw [site_apply_one y h, coord_uncoord]
  · by_cases h2 : i = d₂
    · subst h2; rw [site_apply_two y h, coord_uncoord]
    · rw [site_apply_ne y h _ _ h1 h2, hx i h1 h2]

end plane

theorem planeWord_eq_one_iff {L : ℕ} (q : RH.CubeGlue.Pair) (y : LatticeSite L) (p : RH.CubeGlue.Face L) :
    RH.CubeGlue.planeWord ℤ q y p = 1 ↔ p.2 = q ∧ ∀ i, i ≠ q.1.1 → i ≠ q.1.2 → p.1 i = y i := by
  unfold RH.CubeGlue.planeWord
  split_ifs with hc
  · exact ⟨fun _ => hc, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' hc⟩

/-- **The faces of a plane in its own coordinates**: the twisted face product over the plane through `y` in the directions
`q = (d₁, d₂)` is the Toy2D product of `plaq` over the `(m + 1) × (m + 1)` plaquettes, with spatial links along `d₁`,
time links along `d₂`, and the twist on the last plaquette of the last row. -/
theorem plane_prod {m : ℕ} (U : LatticeConfig 2 (m + 1)) (q : RH.CubeGlue.Pair) (y : LatticeSite (m + 1)) (β : ℝ)
    (tw : ZMod 2) :
    ∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face (m + 1) => RH.CubeGlue.planeWord ℤ q y p = 1),
        plaqWeight β ((if p = (y, q) then negOne ^ tw.val else 1) * RH.CubeGlue.hol U p) =
      ∏ τ : Fin (m + 1), ∏ σ : Fin (m + 1), plaqWeight β ((if τ = Fin.last m then twistAt m tw σ else 1) *
        plaq (m + 1) (fun σ => U (site y q.1.1 q.1.2 τ σ) q.1.1)
          ((fun σ => U (site y q.1.1 q.1.2 τ σ) q.1.2), fun σ => U (site y q.1.1 q.1.2 (τ + 1) σ) q.1.1) σ) := by
  have hq : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  rw [← Fintype.prod_prod_type' (fun τ σ : Fin (m + 1) => plaqWeight β ((if τ = Fin.last m then twistAt m tw σ else 1) *
        plaq (m + 1) (fun σ => U (site y q.1.1 q.1.2 τ σ) q.1.1)
          ((fun σ => U (site y q.1.1 q.1.2 τ σ) q.1.2), fun σ => U (site y q.1.1 q.1.2 (τ + 1) σ) q.1.1) σ))]
  symm
  refine Finset.prod_nbij' (fun a => (site y q.1.1 q.1.2 a.1 a.2, q))
    (fun p => (uncoord y q.1.2 (p.1 q.1.2), uncoord y q.1.1 (p.1 q.1.1))) (fun a _ => ?_) (fun p _ => Finset.mem_univ _)
    (fun a _ => ?_) (fun p hp => ?_) (fun a _ => ?_)
  · rw [Finset.mem_filter, planeWord_eq_one_iff]
    exact ⟨Finset.mem_univ _, rfl, fun i h1 h2 => site_apply_ne y hq _ _ h1 h2⟩
  · simp only [site_apply_one y hq, site_apply_two y hq, uncoord_coord]
  · rw [Finset.mem_filter, planeWord_eq_one_iff] at hp
    obtain ⟨-, h2, hx⟩ := hp
    exact Prod.ext (site_uncoord y hq hx) h2.symm
  · obtain ⟨τ, σ⟩ := a
    dsimp only
    congr 2
    · have e : ((site y q.1.1 q.1.2 τ σ, q) = (y, q)) ↔ (τ = Fin.last m ∧ σ = Fin.last m) := by
        rw [Prod.mk.injEq, site_eq_iff y hq]
        simp
      by_cases h1 : τ = Fin.last m
      · by_cases h2 : σ = Fin.last m
        · rw [if_pos (e.2 ⟨h1, h2⟩), if_pos h1, h2, twistAt_last]
        · rw [if_neg (fun h' => h2 (e.1 h').2), if_pos h1, twistAt, if_neg h2]
      · rw [if_neg (fun h' => h1 (e.1 h').1), if_neg h1]
    · show _ = plaquetteHolonomy U (site y q.1.1 q.1.2 τ σ) q.1.1 q.1.2
      rw [plaquetteHolonomy, shift_one y hq, shift_two y hq]
      rfl


/-! ## The plane is the torus -/

/-- The links of the plane through `y` in the directions `q`, slice by slice: the spatial links along `q.1.1` and the time
links along `q.1.2`. -/
def planeLinks {m : ℕ} (q : RH.CubeGlue.Pair) (y : LatticeSite (m + 1)) (U : LatticeConfig 2 (m + 1)) :
    (Fin (m + 1) → Slice (m + 1)) × (Fin (m + 1) → Slice (m + 1)) :=
  (fun τ σ => U (site y q.1.1 q.1.2 τ σ) q.1.1, fun τ σ => U (site y q.1.1 q.1.2 τ σ) q.1.2)

/-- **The links of a plane are independent Haar links**: `planeLinks` sends `latticeHaar 2 (m + 1)` to product Haar
measure on the `(m + 1)²` spatial and `(m + 1)²` time links of the plane. -/
theorem measurePreserving_planeLinks {m : ℕ} (q : RH.CubeGlue.Pair) (y : LatticeSite (m + 1)) :
    MeasurePreserving (planeLinks q y) (latticeHaar 2 (m + 1))
      ((Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)).prod
        (Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1))) := by
  have hq : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  let e : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin (m + 1)) → LatticeSite (m + 1) × Fin 4 :=
    Sum.elim (fun a => (site y q.1.1 q.1.2 a.1 a.2, q.1.1)) (fun a => (site y q.1.1 q.1.2 a.1 a.2, q.1.2))
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h
    · simp only [e, Sum.elim_inl, Prod.mk.injEq] at h
      exact congrArg Sum.inl (site_injective y hq h.1)
    · simp only [e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd h.2 hq
    · simp only [e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd h.2.symm hq
    · simp only [e, Sum.elim_inr, Prod.mk.injEq] at h
      exact congrArg Sum.inr (site_injective y hq h.1)
  have h1 := measurePreserving_select (sunHaar 2) e he
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin (m + 1)) => sunHaar 2)
  have h3 := (measurePreserving_curry_pi (sunHaar 2) (ι := Fin (m + 1)) (κ := Fin (m + 1))).prod
    (measurePreserving_curry_pi (sunHaar 2) (ι := Fin (m + 1)) (κ := Fin (m + 1)))
  exact h3.comp (h2.comp h1)

/-- **A wrapped plane of the 4D lattice is the 2D lattice torus**: for every real `β` and twist `tw`, the product of the
Wilson plaquette weights over the `L²` faces of the plane through `y` in the directions `q`, with `(−1)^tw` on the face at
`y`, integrated against product Haar measure on all `4 L⁴` links, is the twisted `L × L` lattice torus. -/
theorem plane_torus {L : ℕ} [NeZero L] (q : RH.CubeGlue.Pair) (y : LatticeSite L) (β : ℝ) (tw : ZMod 2) :
    ∫ U, ∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face L => RH.CubeGlue.planeWord ℤ q y p = 1),
        plaqWeight β ((if p = (y, q) then negOne ^ tw.val else 1) * RH.CubeGlue.hol U p) ∂latticeHaar 2 L =
      torusZ (L - 1) (L - 1) β tw := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne L)).symm⟩
  rw [show m + 1 - 1 = m from rfl, torusZ_eq_closedChain]
  -- the row weights of the plane, slice by slice
  let R : Fin (m + 1) → (Fin (m + 1) → Slice (m + 1)) → Slice (m + 1) → ℝ := fun τ S u =>
    ∏ σ : Fin (m + 1), plaqWeight β ((if τ = Fin.last m then twistAt m tw σ else 1) *
      plaq (m + 1) (S τ) (u, S (τ + 1)) σ)
  let F : (Fin (m + 1) → Slice (m + 1)) × (Fin (m + 1) → Slice (m + 1)) → ℝ := fun p =>
    ∏ τ : Fin (m + 1), R τ p.1 (p.2 τ)
  have hFc : Continuous F := by
    refine continuous_finsetProd _ fun τ _ => continuous_finsetProd _ fun σ _ => (continuous_plaqWeight β).comp ?_
    unfold plaq
    fun_prop
  have h1 : ∀ U : LatticeConfig 2 (m + 1),
      (∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face (m + 1) => RH.CubeGlue.planeWord ℤ q y p = 1),
        plaqWeight β ((if p = (y, q) then negOne ^ tw.val else 1) * RH.CubeGlue.hol U p)) = F (planeLinks q y U) :=
    fun U => by rw [plane_prod]; rfl
  have hm := measurePreserving_planeLinks q y
  have hrow : ∀ (S : Fin (m + 1) → Slice (m + 1)) (τ : Fin (m + 1)),
      ∫ u, R τ S u ∂(sliceHaar (m + 1)) = if τ = Fin.last m then twistKer m β tw (S τ, S (τ + 1))
        else sliceKer (m + 1) β (S τ, S (τ + 1)) := fun S τ => by
    split_ifs with hτ
    · rw [twistKer_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [R, twistRow, if_pos hτ]
    · rw [sliceKer_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [R, rowWeight, if_neg hτ, one_mul]
  calc ∫ U, (∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face (m + 1) => RH.CubeGlue.planeWord ℤ q y p = 1),
        plaqWeight β ((if p = (y, q) then negOne ^ tw.val else 1) * RH.CubeGlue.hol U p)) ∂latticeHaar 2 (m + 1)
      = ∫ U, F (planeLinks q y U) ∂latticeHaar 2 (m + 1) := integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ p, F p ∂((Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)).prod
          (Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1))) := by
        rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hFc.aestronglyMeasurable]
    _ = ∫ S, ∫ T, F (S, T) ∂(Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1))
          ∂(Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)) :=
        integral_prod _ (integrable_of_continuous_of_compact _ hFc)
    _ = ∫ S, twistEnds m β tw (S 0, S (Fin.last m)) * ∏ t : Fin m, sliceKer (m + 1) β (S t.castSucc, S t.succ)
          ∂(Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun S => ?_)
        show ∫ T, ∏ τ : Fin (m + 1), R τ S (T τ) ∂(Measure.pi fun _ : Fin (m + 1) => sliceHaar (m + 1)) = _
        rw [integral_fintype_prod_eq_prod (fun τ u => R τ S u), Fin.prod_univ_castSucc]
        simp only [hrow, if_neg (Fin.castSucc_ne_last _), ↓reduceIte, Fin.coeSucc_eq_succ, Fin.last_add_one,
          twistEnds_apply]
        ring


/-- **The plane carries Migdal's expansion**: for `β > 0` the untwisted plane integral divided by `Z_β^{L²}` is ym_gap's
2D torus with the Wilson weights `RH.WilsonTorus.wilsonWeights (β / 2)` and `L²` plaquettes. -/
theorem plane_migdal {L : ℕ} [NeZero L] (q : RH.CubeGlue.Pair) (y : LatticeSite L) {β : ℝ} (hβ : 0 < β) :
    (∫ U, ∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face L => RH.CubeGlue.planeWord ℤ q y p = 1),
        plaqWeight β ((if p = (y, q) then negOne ^ (0 : ZMod 2).val else 1) * RH.CubeGlue.hol U p) ∂latticeHaar 2 L) /
        Zβ β ^ (L * L) = (RH.WilsonTorus.wilsonWeights (β / 2) (half_pos hβ)).Z (L * L) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne L)).symm⟩
  rw [plane_torus]
  exact RH.MigdalJoin.migdal_torus hβ m m

/-- **The twisted plane carries the twisted Migdal sum**: `Z[1]/Z_β^{L²} = ∑ₖ (−1)ᵏ W_k(β/2)^{L²}`. -/
theorem plane_migdal_twisted {L : ℕ} [NeZero L] (q : RH.CubeGlue.Pair) (y : LatticeSite L) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun k => (-1) ^ k * RH.ClassGaugeBridge.decayRatio k (β / 2) ^ (L * L))
      ((∫ U, ∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face L => RH.CubeGlue.planeWord ℤ q y p = 1),
        plaqWeight β ((if p = (y, q) then negOne ^ (1 : ZMod 2).val else 1) * RH.CubeGlue.hol U p) ∂latticeHaar 2 L) /
          Zβ β ^ (L * L)) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne L)).symm⟩
  rw [plane_torus]
  exact RH.MigdalJoin.migdal_torus_twisted hβ m m

/-- **The plane is the trace of the 2D transfer operator**: for `β > 0` the untwisted plane integral is the cyclic integral
of `L` transfer kernels `sliceKer L β`. -/
theorem plane_eq_cyclic {L : ℕ} [NeZero L] (q : RH.CubeGlue.Pair) (y : LatticeSite L) {β : ℝ} (hβ : 0 < β) :
    ∫ U, ∏ p ∈ Finset.univ.filter (fun p : RH.CubeGlue.Face L => RH.CubeGlue.planeWord ℤ q y p = 1),
        plaqWeight β ((if p = (y, q) then negOne ^ (0 : ZMod 2).val else 1) * RH.CubeGlue.hol U p) ∂latticeHaar 2 L =
      RH.TransferOperator.cyclic (sliceHaar L) (sliceKer L β) L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne L)).symm⟩
  rw [plane_torus]
  exact torusZ_eq_cyclic hβ m m

end RH.TwoDTransfer
