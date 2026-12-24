import Vendor.Whole.Dec24.OpenaiLawBridge.Lattice
import Vendor.Whole.Dec23.OneBox.BoxTorus
import OpenaiYm.YM.Slice.Positive
import OpenaiYm.YM.Slice.Calendar
import OpenaiYm.YM.Slice.Reflection
import OpenaiYm.YM.TimeKernel.Trace

/-!
# The tree's transfer kernel is OpenAI's slice heat kernel

`RH.TransferOperator` cuts the 4D torus into time slices (`SliceConfig`, `SliceGauge`, `sliceAction`, `timeAction`,
`linkKernel`, `transferKernel`); OpenAI's submission cuts it at any axis `a` (`YM.Slice.Leaf`, `Thread`, `potential`,
`transition`, `heat`), and ym_gap's `kin` is its kinetic part.

* `leafEquiv`, `threadEquiv`: a slice and its time links are the submission's leaf and thread at the axis `a`, with
  Haar measure going to `YM.Slice.trans` and `YM.Slice.threads`.
* `potential_leafEquiv`, `transition_leafEquiv`: `potential = sliceAction`, `transition = timeAction`.
* `heat_leafEquiv`, `kin_leafEquiv`: `heat = transferKernel`, `kin = linkKernel`.
* `leafEquiv_sliceRotate`, `heat_repaint`: a gauge rotation of a slice is the submission's `repaint`, and the tree's
  Gauss law is the gauge invariance of the submission's `heat`.
* `transferKernel_nnKernel`: the transfer kernel is a positive-definite kernel at every `β ≥ 0`, from the
  submission's `step_positive`.
* `periodZ_eq_cyclic`, `periodZ_eq_boxZ`: the submission's closed trace of `T` heat steps is the tree's cyclic
  integral and `RH.OneBox.boxZ`; `boxZ_eq_partition_of_seen` gets `boxZ = partition` from the submission's
  `partition_seen`.
* `linkKernel_plaquette`: a spatial plaquette trace is an eigenfunction of the tree's `linkKernel`, with eigenvalue
  `linkZ ^ (3 m³) · letter ⁴`, from ym_gap's `kin_plaquette_su`.
* `interior_of`, `wilsonExpectation_reflection_nonneg`: reflection positivity of the tree's Wilson expectation at
  every link or site cut of an even torus, from the submission's `reflected_positive`.

Why it is here: the tree's transfer operator, its trace formula and the submission's slice positivity are statements
about one kernel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenaiLawBridge

open MeasureTheory StatementsV3 RH.TransferOperator YangMills.SpecialUnitary

/-! ## Rows and tiles -/

/-- The three axes transverse to `a`, in increasing order. -/
def flatIso (a : YM.Axis) : Fin 3 ≃o YM.Slice.Flat a := finSuccAboveOrderIso a

/-- A slice site as the submission's row transverse to `a`. -/
def rowEquiv (m : ℕ+) (a : YM.Axis) : SliceSite m ≃ YM.Slice.Row a m :=
  Equiv.arrowCongr (flatIso a).toEquiv (Equiv.refl _)

theorem rowEquiv_symm_apply (m : ℕ+) (a : YM.Axis) (v : YM.Slice.Row a m) (i : Fin 3) :
    (rowEquiv m a).symm v i = v (flatIso a i) := rfl

theorem rowEquiv_symm_forward (m : ℕ+) (a : YM.Axis) (v : YM.Slice.Row a m) (p : YM.Slice.Flat a) :
    (rowEquiv m a).symm (YM.Slice.forward a v p) = sliceShift ((rowEquiv m a).symm v) ((flatIso a).symm p) := by
  funext i
  simp only [rowEquiv_symm_apply, YM.Slice.forward, sliceShift, Pi.add_apply, Pi.single_apply]
  congr 1
  by_cases h : flatIso a i = p
  · rw [if_pos h, if_pos (by rw [← h, OrderIso.symm_apply_apply])]
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', OrderIso.apply_symm_apply]))]

/-- The pairs `i < j` of `Fin 3` are the submission's pairs of transverse axes. -/
def pairEquiv (a : YM.Axis) : {q : Fin 3 × Fin 3 // q.1 < q.2} ≃ YM.Slice.Pair a where
  toFun q := ⟨(flatIso a q.1.1, flatIso a q.1.2), (flatIso a).lt_iff_lt.2 q.2⟩
  invFun p := ⟨((flatIso a).symm p.1.1, (flatIso a).symm p.1.2), (flatIso a).symm.lt_iff_lt.2 p.2⟩
  left_inv q := by ext <;> simp
  right_inv p := by ext <;> simp

variable (n : ℕ) (m : ℕ+) (a : YM.Axis)

/-- **A slice of the tree is the submission's leaf at the axis `a`.** -/
def leafEquiv : SliceConfig (n + 1) m ≃ᵐ YM.Slice.Leaf (suGauge n) a m :=
  (MeasurableEquiv.curry (SliceSite m) (Fin 3) (SUN (n + 1))).symm.trans
    (MeasurableEquiv.arrowCongr' ((rowEquiv m a).prodCongr (flatIso a).toEquiv) (suMeas n))

/-- **The time links between two slices are the submission's thread at the axis `a`.** -/
def threadEquiv : SliceGauge (n + 1) m ≃ᵐ YM.Slice.Thread (suGauge n) a m :=
  MeasurableEquiv.arrowCongr' (rowEquiv m a) (suMeas n)

variable {n m a}

theorem leafEquiv_apply (U : SliceConfig (n + 1) m) (v : YM.Slice.Row a m) (b : YM.Slice.Flat a) :
    leafEquiv n m a U (v, b) = suEquiv n (U ((rowEquiv m a).symm v) ((flatIso a).symm b)) := rfl

theorem threadEquiv_apply (W : SliceGauge (n + 1) m) (v : YM.Slice.Row a m) :
    threadEquiv n m a W v = suEquiv n (W ((rowEquiv m a).symm v)) := rfl

variable (n m a)

theorem measurePreserving_leafEquiv :
    MeasurePreserving (leafEquiv n m a) (sliceHaar (n + 1) m) (YM.Slice.trans m (suGauge n) a) :=
  (measurePreserving_arrowCongr' (fun _ => sunHaar (n + 1)) (fun _ => (suGauge n).probHaar) _
      (suMeas n) fun _ => measurePreserving_suMeas n).comp
    (MeasurePreserving.symm _ (RH.TransferOperator.measurePreserving_curry (sunHaar (n + 1))))

theorem measurePreserving_threadEquiv :
    MeasurePreserving (threadEquiv n m a) (gaugeHaar (n + 1) m) (YM.Slice.threads m (suGauge n) a) :=
  measurePreserving_arrowCongr' (fun _ => sunHaar (n + 1)) (fun _ => (suGauge n).probHaar) _
    (suMeas n) fun _ => measurePreserving_suMeas n

variable {n m a}

/-! ## Plaquettes and actions -/

/-- **A small loop of the submission's leaf is the tree's spatial plaquette.** -/
theorem smallLoop_leafEquiv (U : SliceConfig (n + 1) m) (v : YM.Slice.Row a m) (p : YM.Slice.Pair a) :
    YM.Slice.smallLoop a (leafEquiv n m a U) (v, p) =
      suEquiv n (slicePlaquette U ((rowEquiv m a).symm v) ((flatIso a).symm p.1.1) ((flatIso a).symm p.1.2)) := by
  simp only [YM.Slice.smallLoop, leafEquiv_apply, rowEquiv_symm_forward, slicePlaquette, map_mul, map_inv]

/-- **The submission's `connect` of two leaves and a thread is the inverse of the tree's time plaquette.** -/
theorem connect_leafEquiv (U V : SliceConfig (n + 1) m) (W : SliceGauge (n + 1) m) (v : YM.Slice.Row a m)
    (b : YM.Slice.Flat a) :
    YM.Slice.connect a (leafEquiv n m a U) (leafEquiv n m a V) (threadEquiv n m a W) (v, b) =
      suEquiv n (timePlaquette U W V ((rowEquiv m a).symm v) ((flatIso a).symm b))⁻¹ := by
  simp only [YM.Slice.connect, leafEquiv_apply, threadEquiv_apply, rowEquiv_symm_forward, timePlaquette, map_mul,
    map_inv]
  group

/-- **The submission's slice potential is the tree's `sliceAction`.** -/
theorem potential_leafEquiv (U : SliceConfig (n + 1) m) :
    YM.Slice.potential a (leafEquiv n m a U) = sliceAction U := by
  unfold YM.Slice.potential sliceAction
  rw [Fintype.sum_prod_type]
  refine (Fintype.sum_equiv (rowEquiv m a) _ _ fun x => ?_).symm
  rw [← sum_pairs_lt (fun i j => plaq (n + 1) (slicePlaquette U x i j))]
  refine Fintype.sum_equiv (pairEquiv a) _ _ fun q => ?_
  rw [smallLoop_leafEquiv, price_suEquiv_eq_plaq]
  simp [pairEquiv]

/-- **The submission's slice transition is the tree's `timeAction`.** -/
theorem transition_leafEquiv (U V : SliceConfig (n + 1) m) (W : SliceGauge (n + 1) m) :
    YM.Slice.transition a (leafEquiv n m a U) (leafEquiv n m a V) (threadEquiv n m a W) = timeAction U W V := by
  unfold YM.Slice.transition timeAction
  rw [Fintype.sum_prod_type]
  refine (Fintype.sum_equiv (rowEquiv m a) _ _ fun x => ?_).symm
  refine Fintype.sum_equiv (flatIso a).toEquiv _ _ fun i => ?_
  rw [connect_leafEquiv, map_inv, YM.Gauge.price_inv, price_suEquiv_eq_plaq]
  simp

/-! ## The kernels -/

theorem weight_leafEquiv (β : ℝ) (U V : SliceConfig (n + 1) m) (W : SliceGauge (n + 1) m) :
    YM.Slice.weight a β (leafEquiv n m a U) (leafEquiv n m a V) (threadEquiv n m a W) =
      Real.exp (-(β / 2 * sliceAction U)) * Real.exp (-(β * timeAction U W V)) *
        Real.exp (-(β / 2 * sliceAction V)) := by
  simp only [YM.Slice.weight, YM.Slice.evenPart, potential_leafEquiv, transition_leafEquiv]
  congr 2 <;> ring_nf

/-- **The submission's slice heat kernel is the tree's transfer kernel**, at every axis. -/
theorem heat_leafEquiv (β : ℝ) (U V : SliceConfig (n + 1) m) :
    YM.Slice.heat a β (leafEquiv n m a U) (leafEquiv n m a V) = (transferKernel (n + 1) m β (U, V) : ℂ) := by
  unfold YM.Slice.heat
  rw [← (measurePreserving_threadEquiv n m a).integral_comp'
    (fun u => ((YM.Slice.weight a β (leafEquiv n m a U) (leafEquiv n m a V) u : ℝ) : ℂ))]
  simp only [weight_leafEquiv]
  rw [integral_complex_ofReal, transferKernel_apply, linkKernel, integral_mul_const, integral_const_mul]

/-- **ym_gap's kinetic kernel is the tree's `linkKernel`**, at every axis. -/
theorem kin_leafEquiv (β : ℝ) (U V : SliceConfig (n + 1) m) :
    YangMills.PlaquetteLetter.kin (suGauge n) a β (leafEquiv n m a U) (leafEquiv n m a V) =
      (linkKernel β U V : ℂ) := by
  unfold YangMills.PlaquetteLetter.kin
  rw [← (measurePreserving_threadEquiv n m a).integral_comp'
    (fun u => ((Real.exp (-β * YM.Slice.transition a (leafEquiv n m a U) (leafEquiv n m a V) u) : ℝ) : ℂ))]
  simp only [transition_leafEquiv, neg_mul]
  rw [integral_complex_ofReal, linkKernel]

/-- **A gauge rotation of a slice is the submission's `repaint` of its leaf** by the thread of the same group
elements. -/
theorem leafEquiv_sliceRotate (g : SliceGauge (n + 1) m) (U : SliceConfig (n + 1) m) :
    leafEquiv n m a (sliceRotate g U) = YM.Slice.repaint a (leafEquiv n m a U) (threadEquiv n m a g) := by
  funext p
  obtain ⟨v, b⟩ := p
  simp only [leafEquiv_apply, YM.Slice.repaint, threadEquiv_apply, sliceRotate, rowEquiv_symm_forward, map_mul,
    map_inv]

/-- **The submission's heat kernel does not see a gauge rotation of its second leaf**: the tree's Gauss law
`transferKernel_gauge_right`, read through `leafEquiv` and `threadEquiv`. -/
theorem heat_repaint (β : ℝ) (X Y : YM.Slice.Leaf (suGauge n) a m) (u : YM.Slice.Thread (suGauge n) a m) :
    YM.Slice.heat a β X (YM.Slice.repaint a Y u) = YM.Slice.heat a β X Y := by
  obtain ⟨U, rfl⟩ := (leafEquiv n m a).surjective X
  obtain ⟨V, rfl⟩ := (leafEquiv n m a).surjective Y
  obtain ⟨g, rfl⟩ := (threadEquiv n m a).surjective u
  rw [← leafEquiv_sliceRotate, heat_leafEquiv, heat_leafEquiv, transferKernel_gauge_right]

/-- **The tree's transfer kernel is positive definite at every `β ≥ 0`**: for every finite family of slices
`U₁, …, U_k`, the matrix `transferKernel (U_i, U_j)` is positive semidefinite. -/
theorem transferKernel_nnKernel {β : ℝ} (hβ : 0 ≤ β) :
    YM.Analysis.NNKernel fun U V : SliceConfig (n + 1) m => (transferKernel (n + 1) m β (U, V) : ℂ) := by
  have h := (YM.Slice.step_positive (n := m) (G := suGauge n) 0 hβ).titled (leafEquiv n m 0)
  simpa only [heat_leafEquiv] using h

/-! ## Closed traces -/

theorem integral_cycle_congr {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → X → ℂ) {N M : ℕ}
    (e : N = M) :
    (∫ x : Fin N → X, ∏ i, h (x i) (x (finRotate N i)) ∂Measure.pi fun _ => μ) =
      ∫ x : Fin M → X, ∏ i, h (x i) (x (finRotate M i)) ∂Measure.pi fun _ => μ := by
  subst e; rfl

/-- **A closed trace of `T + 1` copies of one kernel** is the cyclic integral over `Fin (T + 1)`. -/
theorem closed_replicate {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → X → ℂ) (T : ℕ) :
    YM.TimeKernel.closed μ (List.replicate (T + 1) h) =
      ∫ x : Fin (T + 1) → X, ∏ i, h (x i) (x (i + 1)) ∂Measure.pi fun _ => μ := by
  unfold YM.TimeKernel.closed YM.TimeKernel.cycle
  simp only [List.get_eq_getElem, List.getElem_replicate]
  rw [integral_cycle_congr μ h (List.length_replicate (n := T + 1) (a := h))]
  simp only [finRotate_apply]

/-- ym_gap's `SliceGaussLaw.periodZ`, on the submission's `closed` and `heat`: the closed trace of `T` heat steps
at the axis `a`. -/
def periodZ (G : YM.Gauge) (s : YM.Lattice.Side) (a : YM.Axis) (β : ℝ) (T : ℕ) : ℂ :=
  YM.TimeKernel.closed (YM.Slice.trans s G a) (List.replicate T (YM.Slice.heat (G := G) (n := s) a β))

/-- **The submission's closed trace of `T` heat steps is the tree's cyclic integral of the transfer kernel.** -/
theorem periodZ_eq_cyclic (β : ℝ) (T : ℕ) [NeZero T] :
    periodZ (suGauge n) m a β T = (cyclic (sliceHaar (n + 1) m) (transferKernel (n + 1) m β) T : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne T)
  unfold periodZ
  rw [closed_replicate]
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin (k + 1) => leafEquiv n m a)
      (Measure.pi fun _ => sliceHaar (n + 1) m) (Measure.pi fun _ => YM.Slice.trans m (suGauge n) a) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_leafEquiv n m a
  rw [← hmp.integral_comp']
  show _ = ((∫ u : Fin (k + 1) → SliceConfig (n + 1) m, ∏ t : Fin (k + 1), transferKernel (n + 1) m β (u t, u (t + 1))
    ∂(Measure.pi fun _ : Fin (k + 1) => sliceHaar (n + 1) m) : ℝ) : ℂ)
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show ∏ t, YM.Slice.heat a β (leafEquiv n m a (u t)) (leafEquiv n m a (u (t + 1))) =
    ((∏ t, transferKernel (n + 1) m β (u t, u (t + 1)) : ℝ) : ℂ)
  rw [Complex.ofReal_prod]
  simp only [heat_leafEquiv]

/-- **The submission's closed trace of `T` heat steps is the tree's `boxZ` of the `T × m³` box.** -/
theorem periodZ_eq_boxZ (β : ℝ) (T : ℕ) [NeZero T] :
    periodZ (suGauge n) m a β T = (RH.OneBox.boxZ (n + 1) β T m m m : ℂ) := by
  rw [periodZ_eq_cyclic, RH.OneBox.boxZ_cube]

/-- **`boxZ` of the cube is the submission's partition function**, from the tree's `boxZ_wilson` and the lattice
identification. -/
theorem boxZ_eq_partition (β : ℝ) :
    RH.OneBox.boxZ (n + 1) β m m m m = YM.Wilson.partition (suGauge n) m β := by
  rw [RH.OneBox.boxZ_wilson, wilsonPartitionFunction_eq]

/-- **`boxZ` of the cube is the submission's partition function**, from the submission's `partition_seen` and the
slice identification, without the tree's `boxZ_wilson`. -/
theorem boxZ_eq_partition_of_seen (β : ℝ) :
    (RH.OneBox.boxZ (n + 1) β m m m m : ℂ) = (YM.Wilson.partition (suGauge n) m β : ℂ) := by
  rw [← periodZ_eq_boxZ (a := 0), periodZ]
  exact YM.Slice.Time.partition_seen (a := 0) (n := m) (G := suGauge n) β

/-! ## Eigenfunctions of the link kernel -/

theorem card_flat (a : YM.Axis) : Fintype.card (YM.Slice.Flat a) = 3 := by
  rw [← Fintype.card_congr (flatIso a).toEquiv, Fintype.card_fin]

theorem card_tile (m : ℕ+) (a : YM.Axis) : Fintype.card (YM.Slice.Tile a m) = (m : ℕ) ^ 3 * 3 := by
  rw [Fintype.card_prod, Fintype.card_fun, card_flat, ZMod.card]

/-- **A spatial plaquette trace is an eigenfunction of the tree's link kernel**: on a torus of side at least two,
`∫ linkKernel β U V · tr V_p dV = linkZ β ^ (3 m³) · letter β ⁴ · tr U_p` for `SU(n + 1)` and `β ≥ 0`. -/
theorem linkKernel_plaquette (hm : 1 < (m : ℕ)) {β : ℝ} (hβ : 0 ≤ β) (U : SliceConfig (n + 1) m)
    (x : SliceSite m) {i j : Fin 3} (hij : i < j) :
    ∫ V, (linkKernel β U V : ℂ) *
        Matrix.trace ((slicePlaquette V x i j : SUN (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          ∂sliceHaar (n + 1) m =
      (YangMills.LatticeLetter.linkZ (suGauge n) β : ℂ) ^ ((m : ℕ) ^ 3 * 3) *
        (YangMills.LatticeLetter.letter (suGauge n) β : ℂ) ^ 4 *
          Matrix.trace ((slicePlaquette U x i j : SUN (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have h := kin_plaquette_su n (n := m) 0 hβ hm (leafEquiv n m 0 U) (rowEquiv m 0 x, pairEquiv 0 ⟨(i, j), hij⟩)
  rw [← (measurePreserving_leafEquiv n m 0).integral_comp'
    (fun Y => YangMills.PlaquetteLetter.kin (suGauge n) 0 β (leafEquiv n m 0 U) Y *
      ((suGauge n).mat (YM.Slice.smallLoop 0 Y (rowEquiv m 0 x, pairEquiv 0 ⟨(i, j), hij⟩))).trace)] at h
  simp only [kin_leafEquiv, smallLoop_leafEquiv, suEquiv_mat, card_tile, Equiv.symm_apply_apply, pairEquiv,
    Equiv.coe_fn_mk, OrderIso.symm_apply_apply] at h
  exact h

/-! ## Reflection positivity -/

/-- The submission's reflection of the torus at a cut, on the tree's configurations. -/
def reflectConfig (C : YM.Cells.Cut m) (U : LatticeConfig (n + 1) m) : LatticeConfig (n + 1) m :=
  (configEquiv n m).symm (C.pullC (suGauge n) (configEquiv n m U))

/-- **A tree observable that is continuous, gauge invariant and local on the sector of a cut is an `Interior`
observable of the submission.** -/
theorem interior_of (C : YM.Cells.Cut m) {F : LatticeConfig (n + 1) m → ℝ} (hF : Continuous F)
    (hg : ∀ g U, F (gaugeTransform g U) = F U)
    (hloc : ∀ U V : LatticeConfig (n + 1) m,
      (∀ x μ, x ∈ C.sector → latticeShift x μ ∈ C.sector → U x μ = V x μ) → F U = F V) :
    YM.Cells.Interior C.sector (fun V : YM.Wilson.Config (suGauge n) m => ((F ((configEquiv n m).symm V) : ℝ) : ℂ)) where
  gauge := gaugeInvariant_of_gaugeTransform n m (F := fun U => ((F U : ℝ) : ℂ)) fun g U => by rw [hg]
  borel := Complex.measurable_ofReal.comp (hF.measurable.comp (configEquiv n m).symm.measurable)
  localSites := by
    intro U V hUV
    show ((F ((configEquiv n m).symm U) : ℝ) : ℂ) = ((F ((configEquiv n m).symm V) : ℝ) : ℂ)
    rw [hloc ((configEquiv n m).symm U) ((configEquiv n m).symm V) fun x μ hx hy => by
      rw [configEquiv_symm_apply, configEquiv_symm_apply, hUV (x, μ) hx hy]]
  cost := by
    obtain ⟨c, hc⟩ := hF.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
    exact ⟨c, fun V => by rw [Complex.norm_real]; exact hc _⟩

/-- **Reflection positivity of the tree's Wilson expectation**: for a cut `C` of an even torus, `β ≥ 0` and a real
continuous `F` that is an `Interior` observable on the sector of `C`, `0 ≤ ⟨F · F ∘ reflect⟩`. -/
theorem wilsonExpectation_reflection_nonneg' (C : YM.Cells.Cut m) {β : ℝ} (hβ : 0 ≤ β)
    {F : LatticeConfig (n + 1) m → ℝ} (hF : Continuous F)
    (hI : YM.Cells.Interior C.sector (fun V : YM.Wilson.Config (suGauge n) m => ((F ((configEquiv n m).symm V) : ℝ) : ℂ))) :
    0 ≤ wilsonExpectation (n + 1) m β (fun U => F U * F (reflectConfig C U)) := by
  have hpos := YM.Slice.reflected_positive (G := suGauge n) C β hβ _ hI
  obtain ⟨c, hc⟩ := hF.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  have hm : Measurable fun U => F U * F (reflectConfig C U) :=
    hF.measurable.mul (hF.measurable.comp ((configEquiv n m).symm.measurable.comp
      ((YM.Wilson.continuous_pull _ _).measurable.comp (configEquiv n m).measurable)))
  have hb : ∀ U, ‖F U * F (reflectConfig C U)‖ ≤ c * c := fun U => by
    rw [norm_mul]; exact mul_le_mul (hc _) (hc _) (norm_nonneg _) ((norm_nonneg _).trans (hc U))
  have he := wilsonExpectation_eq_of_bounded n m β hm hb
  have hfun : (fun V : YM.Wilson.Config (suGauge n) m =>
      ((F ((configEquiv n m).symm V) : ℝ) : ℂ) * star ((F ((configEquiv n m).symm (C.pullC (suGauge n) V)) : ℝ) : ℂ)) =
      fun V => (((F ((configEquiv n m).symm V) * F (reflectConfig C ((configEquiv n m).symm V))) : ℝ) : ℂ) := by
    funext V
    simp only [reflectConfig, MeasurableEquiv.apply_symm_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
  rw [hfun, ← he] at hpos
  exact Complex.zero_le_real.1 hpos

/-- **Reflection positivity of the tree's Wilson expectation, with hypotheses on the tree's side**: for a cut `C` of
an even torus, `β ≥ 0` and a real continuous gauge-invariant `F` depending only on the links inside the sector of
`C`, `0 ≤ ⟨F · F ∘ reflect⟩`. -/
theorem wilsonExpectation_reflection_nonneg (C : YM.Cells.Cut m) {β : ℝ} (hβ : 0 ≤ β)
    {F : LatticeConfig (n + 1) m → ℝ} (hF : Continuous F) (hg : ∀ g U, F (gaugeTransform g U) = F U)
    (hloc : ∀ U V : LatticeConfig (n + 1) m,
      (∀ x μ, x ∈ C.sector → latticeShift x μ ∈ C.sector → U x μ = V x μ) → F U = F V) :
    0 ≤ wilsonExpectation (n + 1) m β (fun U => F U * F (reflectConfig C U)) :=
  wilsonExpectation_reflection_nonneg' C hβ hF (interior_of C hF hg hloc)

end RH.OpenaiLawBridge
