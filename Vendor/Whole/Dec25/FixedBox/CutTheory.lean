import Vendor.Whole.Dec25.FixedBox.SliceLink
import Vendor.Whole.Dec25.FixedBox.TrialPlane
import Vendor.Whole.Dec25.HurwitzGauge.WeightGap

/-!
# The spectral ratio of the 4D theory is bounded below, uniformly in the volume

`ω` is any plaquette weight on `SU(2)`. Fix the spatial plaquette `p` at the origin in the plane `(0, 1)`, with its four links `F`. The
**cut theory** leaves out the weights of the four time plaquettes on `F` and the half weights of the spatial plaquettes that contain a link
of `F` (at most `48`, whatever the side is).

* `kernel_le_cut`: all weights are at most `1`, so the kernel of the 4D theory is at most the kernel of the cut theory.
* `cut_free`: the top eigenfunction `χ` of the cut theory does not depend on the links `F`.
* **`act_trial`**: with `σ` the half weights left out, the 4D transfer operator sends `χ_n(hol p) χ/σ` to
  `cf(w, n)⁴ λ_c · σ χ_n(hol p) χ`: each link of `F` is one gluing (`glue_four`). An equality, not a bound.
* **`ratio_ge`**: `HasRatio (transferW ω L) r` forces `c^96 min(cf 0 ⁴, cf n ⁴) ≤ r`, for every `L ≥ 2`, every `n ≥ 1` with `cf n ≠ 0`;
  `c` is the floor of the weight.
* **`finiteMassW`**: so a weight with a nonzero coefficient at some `n ≥ 1` has one `ρ > 0` that is not a ratio at any side `L ≥ 2`.

Used by name: `kernelW`, `sliceW`, `timeW`, `linkW`, `lo_v`, `hi_v` (`WeightKernel.lean`), `exists_hasRatio_symm`, `norm_le_of_ratio`,
`exists_continuous_eigen`, `ratio_ge_of_plane` (`TrialPlane.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

noncomputable section

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.HurwitzGauge YMCentre.Toy2D

variable {L : ℕ}

/-! ## The four links and the plaquettes that contain them -/

/-- The four links of the plaquette at the origin in the plane `(0, 1)`. -/
def e1 (L : ℕ) : SL L := (0, 0)
def e2 (L : ℕ) : SL L := (sliceShift 0 0, 1)
def e3 (L : ℕ) : SL L := (sliceShift 0 1, 0)
def e4 (L : ℕ) : SL L := (0, 1)

theorem shift_ne (hL : 2 ≤ L) (i : Fin 3) : (0 : SliceSite L) ≠ sliceShift 0 i := by
  have : Fact (1 < L) := ⟨hL⟩
  intro h
  have h1 := congrFun h i
  simp only [sliceShift, Pi.zero_apply, zero_add, Pi.single_eq_same] at h1
  exact zero_ne_one h1

theorem h12 : e1 L ≠ e2 L := fun h => absurd (congrArg Prod.snd h) (by show ¬(0 : Fin 3) = 1; decide)
theorem h14 : e1 L ≠ e4 L := fun h => absurd (congrArg Prod.snd h) (by show ¬(0 : Fin 3) = 1; decide)
theorem h23 : e2 L ≠ e3 L := fun h => absurd (congrArg Prod.snd h) (by show ¬(1 : Fin 3) = 0; decide)
theorem h34 : e3 L ≠ e4 L := fun h => absurd (congrArg Prod.snd h) (by show ¬(0 : Fin 3) = 1; decide)
theorem h13 (hL : 2 ≤ L) : e1 L ≠ e3 L := fun h => shift_ne hL 1 (congrArg Prod.fst h)
theorem h24 (hL : 2 ≤ L) : e2 L ≠ e4 L := fun h => shift_ne hL 0 (congrArg Prod.fst h).symm

theorem setS_other {l m : SL L} (h : m ≠ l) (U : SliceConfig 2 L) (g : SUN 2) : setS U l g m.1 m.2 = U m.1 m.2 := setS_ne U g h

/-- The four links. -/
def Fl (L : ℕ) : Finset (SL L) := {e1 L, e2 L, e3 L, e4 L}

/-- The site of the `k`-th link of the plaquette at the origin in the plane `j`. -/
def off (L : ℕ) (j : Fin 3) : Fin 4 → SliceSite L := ![0, Pi.single (pl1 j) 1, Pi.single (pl2 j) 1, 0]

/-- The direction of the `k`-th link of a plaquette in the plane `j`. -/
def dir (j : Fin 3) : Fin 4 → Fin 3 := ![pl1 j, pl2 j, pl1 j, pl2 j]

variable [NeZero L]

/-- The spatial plaquettes that contain one of the four links. -/
def Bp (L : ℕ) [NeZero L] : Finset (SL L) := Finset.univ.filter fun q => ∃ k, (q.1 + off L q.2 k, dir q.2 k) ∈ Fl L

theorem card_Bp : (Bp L).card ≤ 48 := by
  have h : Bp L ⊆ (Fl L ×ˢ (Finset.univ : Finset (Fin 3 × Fin 4))).image fun t => (t.1.1 - off L t.2.1 t.2.2, t.2.1) := fun q hq => by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hq).2
    refine Finset.mem_image.2 ⟨((q.1 + off L q.2 k, dir q.2 k), (q.2, k)), Finset.mem_product.2 ⟨hk, Finset.mem_univ _⟩, ?_⟩
    simp
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product]
  have h1 : (Fl L).card ≤ 4 := Finset.card_le_four
  have h2 : (Finset.univ : Finset (Fin 3 × Fin 4)).card = 12 := by simp
  rw [h2]; omega

variable (ω : PlaqWeight 2)

/-- The half weight of the spatial plaquette `q`. -/
def hv (U : SliceConfig 2 L) (q : SL L) : ℝ := ω.v (slicePlaquette U q.1 (pl1 q.2) (pl2 q.2))

/-- The weight of the time plaquette on the link `q`. -/
def tw (U : SliceConfig 2 L) (W : SliceGauge 2 L) (V : SliceConfig 2 L) (q : SL L) : ℝ := ω.w (timePlaquette U W V q.1 q.2)

theorem continuous_hv (q : SL L) : Continuous fun U : SliceConfig 2 L => hv ω U q := by
  unfold hv slicePlaquette; exact ω.cont_v.comp (by fun_prop)

theorem continuous_tw (q : SL L) :
    Continuous fun p : (SliceConfig 2 L × SliceConfig 2 L) × SliceGauge 2 L => tw ω p.1.1 p.2 p.1.2 q := by
  unfold tw timePlaquette; exact ω.cont.comp (by fun_prop)

/-- The half weights left out, and those kept. -/
def sg (U : SliceConfig 2 L) : ℝ := ∏ q ∈ Bp L, hv ω U q
def cS (U : SliceConfig 2 L) : ℝ := ∏ q ∈ (Bp L)ᶜ, hv ω U q

/-- The time weights kept. -/
def cT (U : SliceConfig 2 L) (W : SliceGauge 2 L) (V : SliceConfig 2 L) : ℝ := ∏ q ∈ (Fl L)ᶜ, tw ω U W V q

theorem continuous_sg : Continuous (sg (L := L) ω) := continuous_finsetProd _ fun q _ => continuous_hv ω q
theorem continuous_cS : Continuous (cS (L := L) ω) := continuous_finsetProd _ fun q _ => continuous_hv ω q
theorem continuous_cT : Continuous fun p : (SliceConfig 2 L × SliceConfig 2 L) × SliceGauge 2 L => cT ω p.1.1 p.2 p.1.2 :=
  continuous_finsetProd _ fun q _ => continuous_tw ω q

theorem hv_pos (U : SliceConfig 2 L) (q : SL L) : 0 < hv ω U q := ω.v_pos _
theorem tw_pos (U : SliceConfig 2 L) (W : SliceGauge 2 L) (V : SliceConfig 2 L) (q : SL L) : 0 < tw ω U W V q := ω.w_pos _
theorem cS_pos (U : SliceConfig 2 L) : 0 < cS ω U := Finset.prod_pos fun q _ => hv_pos ω U q
theorem cT_pos (U : SliceConfig 2 L) (W : SliceGauge 2 L) (V : SliceConfig 2 L) : 0 < cT ω U W V :=
  Finset.prod_pos fun q _ => tw_pos ω U W V q

theorem sg_le_one (U : SliceConfig 2 L) : sg ω U ≤ 1 := Finset.prod_le_one (fun q _ => (hv_pos ω U q).le) fun q _ => ω.hi_v _

theorem sg_ge (U : SliceConfig 2 L) : ω.c ^ 48 ≤ sg ω U := by
  calc ω.c ^ 48 ≤ ω.c ^ (Bp L).card := pow_le_pow_of_le_one ω.c_pos.le ω.c_le_one card_Bp
    _ = ∏ _q ∈ Bp L, ω.c := by rw [Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod (fun q _ => ω.c_pos.le) fun q _ => ω.lo_v _

theorem sliceW_split (U : SliceConfig 2 L) : sliceW ω U = sg ω U * cS ω U := by
  unfold sg cS
  rw [Finset.prod_mul_prod_compl, Fintype.prod_prod_type]
  rfl

theorem timeW_split (hL : 2 ≤ L) (U : SliceConfig 2 L) (W : SliceGauge 2 L) (V : SliceConfig 2 L) :
    timeW ω U W V = tw ω U W V (e1 L) * (tw ω U W V (e2 L) * (tw ω U W V (e3 L) * (tw ω U W V (e4 L) * cT ω U W V))) := by
  have h1 : timeW ω U W V = ∏ q : SL L, tw ω U W V q := by rw [Fintype.prod_prod_type]; rfl
  rw [h1, ← Finset.prod_mul_prod_compl (Fl L)]
  have h2 : ∏ q ∈ Fl L, tw ω U W V q = tw ω U W V (e1 L) * (tw ω U W V (e2 L) * (tw ω U W V (e3 L) * tw ω U W V (e4 L))) := by
    unfold Fl
    rw [Finset.prod_insert (by simp [h12, h13 hL, h14]), Finset.prod_insert (by simp [h23, h24 hL]),
      Finset.prod_insert (by simp [h34]), Finset.prod_singleton]
  rw [h2]
  show _ * cT ω U W V = _
  ring

/-! ## Nothing kept depends on the four links -/

theorem mem_Fl {l : SL L} : l ∈ Fl L ↔ l = e1 L ∨ l = e2 L ∨ l = e3 L ∨ l = e4 L := by simp [Fl]

theorem cS_free {l : SL L} (hl : l ∈ Fl L) : FreeS l (cS ω) := fun U g => by
  unfold cS
  refine Finset.prod_congr rfl fun q hq => ?_
  have hq' : ∀ k, (q.1 + off L q.2 k, dir q.2 k) ≠ l := fun k h =>
    (Finset.mem_compl.1 hq) (Finset.mem_filter.2 ⟨Finset.mem_univ _, k, h ▸ hl⟩)
  have k0 : (q.1, pl1 q.2) ≠ l := by have := hq' 0; simpa [off, dir] using this
  have k1 : (sliceShift q.1 (pl1 q.2), pl2 q.2) ≠ l := hq' 1
  have k2 : (sliceShift q.1 (pl2 q.2), pl1 q.2) ≠ l := hq' 2
  have k3 : (q.1, pl2 q.2) ≠ l := by have := hq' 3; simpa [off, dir] using this
  unfold hv slicePlaquette
  rw [setS_ne U g k0, setS_ne U g k1, setS_ne U g k2, setS_ne U g k3]

theorem cT_free_right {l : SL L} (hl : l ∈ Fl L) (U : SliceConfig 2 L) (W : SliceGauge 2 L) : FreeS l fun V => cT ω U W V :=
  fun V g => by
    refine Finset.prod_congr rfl fun q hq => ?_
    have h : (q.1, q.2) ≠ l := fun h => (Finset.mem_compl.1 hq) (by rw [show q = l from h]; exact hl)
    unfold tw timePlaquette
    rw [setS_ne V g h]

theorem cT_free_left {l : SL L} (hl : l ∈ Fl L) (W : SliceGauge 2 L) (V : SliceConfig 2 L) : FreeS l fun U => cT ω U W V :=
  fun U g => by
    refine Finset.prod_congr rfl fun q hq => ?_
    have h : (q.1, q.2) ≠ l := fun h => (Finset.mem_compl.1 hq) (by rw [show q = l from h]; exact hl)
    unfold tw timePlaquette
    rw [setS_ne U g h]

/-! ## The kernel of the cut theory -/

/-- The time links of the cut theory integrated out. -/
def cLink (U V : SliceConfig 2 L) : ℝ := ∫ W, cT ω U W V ∂gaugeHaar 2 L

theorem continuous_cLink : Continuous fun p : SliceConfig 2 L × SliceConfig 2 L => cLink ω p.1 p.2 := by
  unfold cLink
  have h := continuous_parametric_integral_of_continuous (μ := gaugeHaar 2 L) (s := Set.univ)
    (f := fun (p : SliceConfig 2 L × SliceConfig 2 L) (W : SliceGauge 2 L) => cT ω p.1 W p.2) (continuous_cT ω) isCompact_univ
  simpa using h

/-- **The kernel of the cut theory.** -/
def cutK (L : ℕ) [NeZero L] : C(SliceConfig 2 L × SliceConfig 2 L, ℝ) :=
  ⟨fun p => cS ω p.1 * cLink ω p.1 p.2 * cS ω p.2,
    (((continuous_cS ω).comp continuous_fst).mul (continuous_cLink ω)).mul ((continuous_cS ω).comp continuous_snd)⟩

theorem cutK_apply (U V : SliceConfig 2 L) : cutK ω L (U, V) = cS ω U * cLink ω U V * cS ω V := rfl

theorem icG {f : SliceGauge 2 L → ℝ} (hf : Continuous f) : Integrable f (gaugeHaar 2 L) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cont_W {f : (SliceConfig 2 L × SliceConfig 2 L) × SliceGauge 2 L → ℝ} (hf : Continuous f) (U V : SliceConfig 2 L) :
    Continuous fun W => f ((U, V), W) := hf.comp (Continuous.prodMk_right (U, V))

theorem cT_symm (U V : SliceConfig 2 L) (W : SliceGauge 2 L) : cT ω V (fun x => (W x)⁻¹) U = cT ω U W V := by
  refine Finset.prod_congr rfl fun q _ => ?_
  unfold tw
  rw [← ω.inv (timePlaquette U W V q.1 q.2)]
  have h : (timePlaquette U W V q.1 q.2)⁻¹ =
      (W q.1) * ((W q.1)⁻¹ * (U q.1 q.2 * W (sliceShift q.1 q.2) * (V q.1 q.2)⁻¹)) * (W q.1)⁻¹ := by
    unfold timePlaquette; group
  rw [h, ω.conj]
  congr 1
  unfold timePlaquette; group

theorem cutK_symm (U V : SliceConfig 2 L) : cutK ω L (U, V) = cutK ω L (V, U) := by
  have h : cLink ω U V = cLink ω V U := by
    unfold cLink
    rw [← gaugeHaar_inv.integral_comp' (f := invEquiv 2 L)]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    show cT ω U (fun x => (W x)⁻¹) V = _
    rw [cT_symm]
  rw [cutK_apply, cutK_apply, h]; ring

theorem cLink_pos (U V : SliceConfig 2 L) : 0 < cLink ω U V :=
  (cont_W (continuous_cT ω) U V).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun W => (cT_pos ω U W V).le) (x := 1) (cT_pos ω U 1 V).ne'

theorem cutK_pos (p : SliceConfig 2 L × SliceConfig 2 L) : 0 < cutK ω L p :=
  mul_pos (mul_pos (cS_pos ω p.1) (cLink_pos ω p.1 p.2)) (cS_pos ω p.2)

/-- **The kernel of the 4D theory is at most the kernel of the cut theory.** -/
theorem kernel_le_cut (hL : 2 ≤ L) (p : SliceConfig 2 L × SliceConfig 2 L) : kernelW ω L p ≤ cutK ω L p := by
  obtain ⟨U, V⟩ := p
  rw [kernelW_apply, cutK_apply]
  have h1 : ∀ U : SliceConfig 2 L, sliceW ω U ≤ cS ω U := fun U => by
    rw [sliceW_split]; exact mul_le_of_le_one_left (cS_pos ω U).le (sg_le_one ω U)
  have h2 : linkW ω U V ≤ cLink ω U V := by
    refine integral_mono (icG (cont_W (continuous_timeW ω) U V)) (icG (cont_W (continuous_cT ω) U V)) fun W => ?_
    show timeW ω U W V ≤ cT ω U W V
    rw [timeW_split ω hL]
    have h0 := (cT_pos ω U W V).le
    have hs : ∀ q, ∀ {y : ℝ}, 0 ≤ y → tw ω U W V q * y ≤ y := fun q y hy => mul_le_of_le_one_left hy (ω.hi _)
    have p4 := mul_nonneg (tw_pos ω U W V (e4 L)).le h0
    have p3 := mul_nonneg (tw_pos ω U W V (e3 L)).le p4
    have p2 := mul_nonneg (tw_pos ω U W V (e2 L)).le p3
    exact (hs _ p2).trans ((hs _ p3).trans ((hs _ p4).trans (hs _ h0)))
  exact mul_le_mul (mul_le_mul (h1 U) h2 (linkW_pos ω U V).le (cS_pos ω U).le) (h1 V) (sliceW_pos ω V).le
    (mul_pos (cS_pos ω U) (cLink_pos ω U V)).le

/-- **The top eigenfunction of the cut theory does not depend on the four links.** -/
theorem cut_free {l : SL L} (hl : l ∈ Fl L) {χ : C(SliceConfig 2 L, ℝ)} {lc : ℝ} (hlc : lc ≠ 0)
    (h : act (sliceHaar 2 L) (cutK ω L) χ = lc • χ) : FreeS l χ := fun U g => by
  have h1 : ∀ U, lc * χ U = ∫ V, cutK ω L (U, V) * χ V ∂sliceHaar 2 L := fun U => by
    rw [← act_apply, h]; rfl
  refine mul_left_cancel₀ hlc ?_
  rw [h1, h1]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only
  have h2 : cLink ω (setS U l g) V = cLink ω U V :=
    integral_congr_ae (Eventually.of_forall fun W => cT_free_left ω hl W V U g)
  rw [cutK_apply, cutK_apply, cS_free ω hl U g, h2]

/-! ## The exact action on the trial functions -/

/-- The character of spin `n/2` of the plaquette at the origin. -/
def Pn (n : ℕ) (L : ℕ) : C(SliceConfig 2 L, ℝ) :=
  ⟨fun U => chiK n (slicePlaquette U 0 0 1), (continuous_chiK n).comp (by unfold slicePlaquette; fun_prop)⟩

/-- The link that the weight of the time plaquette on `q` puts in the place of `V q`. -/
def tg (U : SliceConfig 2 L) (W : SliceGauge 2 L) (q : SL L) : SUN 2 := (W q.1)⁻¹ * U q.1 q.2 * W (sliceShift q.1 q.2)

theorem tw_eq (U : SliceConfig 2 L) (W : SliceGauge 2 L) (V : SliceConfig 2 L) (q : SL L) :
    tw ω U W V q = ω.w (V q.1 q.2 * (tg U W q)⁻¹) := by
  unfold tw
  rw [← ω.conj (W q.1) (V q.1 q.2 * (tg U W q)⁻¹)]
  congr 1
  unfold timePlaquette tg; group

theorem tg_plaq (n : ℕ) (U : SliceConfig 2 L) (W : SliceGauge 2 L) :
    chiK n (tg U W (e1 L) * tg U W (e2 L) * (tg U W (e3 L))⁻¹ * (tg U W (e4 L))⁻¹) = Pn n L U := by
  have hs : sliceShift (sliceShift (0 : SliceSite L) 1) 0 = sliceShift (sliceShift 0 0) 1 := by
    simp only [sliceShift]; exact add_right_comm _ _ _
  have e : tg U W (e1 L) * tg U W (e2 L) * (tg U W (e3 L))⁻¹ * (tg U W (e4 L))⁻¹ =
      (W 0)⁻¹ * slicePlaquette U 0 0 1 * (W 0)⁻¹⁻¹ := by
    unfold tg e1 e2 e3 e4 slicePlaquette
    simp only [hs]
    group
  rw [e, chiK_conj]
  rfl

/-- **The exact action**: the 4D transfer operator on `χ_n(hol p) χ/σ`. -/
theorem act_trial (hL : 2 ≤ L) (n : ℕ) {χ ψ : C(SliceConfig 2 L, ℝ)} {lc : ℝ} (hlc : lc ≠ 0)
    (h : act (sliceHaar 2 L) (cutK ω L) χ = lc • χ) (hψ : ∀ V, ψ V = Pn n L V * χ V / sg ω V) (U : SliceConfig 2 L) :
    act (sliceHaar 2 L) (kernelW ω L) ψ U = lc * cf ω.w n ^ 4 * (sg ω U * (Pn n L U * χ U)) := by
  have hf : ∀ l ∈ Fl L, FreeS l χ := fun l hl => cut_free ω hl hlc h
  have hsg : ∀ V : SliceConfig 2 L, sg ω V ≠ 0 := fun V => (lt_of_lt_of_le (pow_pos ω.c_pos 48) (sg_ge ω V)).ne'
  have m1 : e1 L ∈ Fl L := mem_Fl.2 (Or.inl rfl)
  have m2 : e2 L ∈ Fl L := mem_Fl.2 (Or.inr (Or.inl rfl))
  have m3 : e3 L ∈ Fl L := mem_Fl.2 (Or.inr (Or.inr (Or.inl rfl)))
  have m4 : e4 L ∈ Fl L := mem_Fl.2 (Or.inr (Or.inr (Or.inr rfl)))
  -- the integral over the second slice, at fixed time links
  have key : ∀ W : SliceGauge 2 L, ∫ V, timeW ω U W V * (cS ω V * (Pn n L V * χ V)) ∂sliceHaar 2 L =
      cf ω.w n ^ 4 * Pn n L U * ∫ V, cT ω U W V * (cS ω V * χ V) ∂sliceHaar 2 L := fun W => by
    have cH : Continuous fun V : SliceConfig 2 L => cT ω U W V * (cS ω V * χ V) :=
      ((continuous_cT ω).comp (f := fun V : SliceConfig 2 L => ((U, V), W)) (by fun_prop)).mul
        ((continuous_cS ω).mul χ.continuous)
    have fH : ∀ l ∈ Fl L, FreeS l fun V : SliceConfig 2 L => cT ω U W V * (cS ω V * χ V) := fun l hl V g => by
      have a1 := cT_free_right ω hl U W V g
      simp only at a1 ⊢
      rw [a1, cS_free ω hl V g, hf l hl V g]
    have g4 := glue_four h12 (h13 hL) h14 h23 (h24 hL) h34 ω.cont ω.conj n cH (fH _ m1) (fH _ m2) (fH _ m3) (fH _ m4)
      (tg U W (e1 L)) (tg U W (e2 L)) (tg U W (e3 L)) (tg U W (e4 L))
    rw [tg_plaq] at g4
    rw [← g4]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [timeW_split ω hL, tw_eq, tw_eq, tw_eq, tw_eq]
    show _ = chiK n (slicePlaquette V 0 0 1) * _
    show _ * (cS ω V * (chiK n (slicePlaquette V 0 0 1) * χ V)) = _
    ring
  have cj : Continuous fun p : SliceConfig 2 L × SliceGauge 2 L => timeW ω U p.2 p.1 * (cS ω p.1 * (Pn n L p.1 * χ p.1)) :=
    ((continuous_timeW ω).comp (f := fun p : SliceConfig 2 L × SliceGauge 2 L => ((U, p.1), p.2)) (by fun_prop)).mul
      (((continuous_cS ω).comp continuous_fst).mul (((Pn n L).continuous.comp continuous_fst).mul (χ.continuous.comp continuous_fst)))
  have cj' : Continuous fun p : SliceConfig 2 L × SliceGauge 2 L => cT ω U p.2 p.1 * (cS ω p.1 * χ p.1) :=
    ((continuous_cT ω).comp (f := fun p : SliceConfig 2 L × SliceGauge 2 L => ((U, p.1), p.2)) (by fun_prop)).mul
      (((continuous_cS ω).comp continuous_fst).mul (χ.continuous.comp continuous_fst))
  have s1 : ∫ V, linkW ω U V * (cS ω V * (Pn n L V * χ V)) ∂sliceHaar 2 L =
      ∫ W, ∫ V, timeW ω U W V * (cS ω V * (Pn n L V * χ V)) ∂sliceHaar 2 L ∂gaugeHaar 2 L := by
    rw [← integral_integral_swap (cj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun V => (integral_mul_const _ _).symm)
  have s2 : ∫ V, cLink ω U V * (cS ω V * χ V) ∂sliceHaar 2 L =
      ∫ W, ∫ V, cT ω U W V * (cS ω V * χ V) ∂sliceHaar 2 L ∂gaugeHaar 2 L := by
    rw [← integral_integral_swap (cj'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun V => (integral_mul_const _ _).symm)
  have s3 : lc * χ U = cS ω U * ∫ V, cLink ω U V * (cS ω V * χ V) ∂sliceHaar 2 L := by
    have h1 : lc * χ U = ∫ V, cutK ω L (U, V) * χ V ∂sliceHaar 2 L := by rw [← act_apply, h]; rfl
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [cutK_apply]; ring
  rw [act_apply]
  have s4 : ∫ V, kernelW ω L (U, V) * ψ V ∂sliceHaar 2 L =
      sg ω U * cS ω U * ∫ V, linkW ω U V * (cS ω V * (Pn n L V * χ V)) ∂sliceHaar 2 L := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [kernelW_apply, sliceW_split, sliceW_split, hψ]
    have := hsg V
    field_simp
  rw [s4, s1]
  simp only [key]
  rw [integral_const_mul, ← s2]
  calc sg ω U * cS ω U * (cf ω.w n ^ 4 * Pn n L U * ∫ V, cLink ω U V * (cS ω V * χ V) ∂sliceHaar 2 L) =
        sg ω U * cf ω.w n ^ 4 * Pn n L U * (cS ω U * ∫ V, cLink ω U V * (cS ω V * χ V) ∂sliceHaar 2 L) := by ring
    _ = _ := by rw [← s3]; ring

/-! ## The bound -/

theorem cf_zero_pos : 0 < cf ω.w 0 := by
  have h : cf ω.w 0 = ∫ Z, ω.w Z ∂sunHaar 2 := by simp [cf, chiK_zero]
  rw [h]
  exact ω.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun Z => (ω.w_pos Z).le) (x := 1) (ω.w_pos 1).ne'

/-- The lower bound of the ratio: `c^96 min(cf 0 ⁴, cf n ⁴)`. -/
def rhoLow (n : ℕ) : ℝ := (ω.c ^ 48) ^ 2 * min (cf ω.w 0 ^ 4) (cf ω.w n ^ 4)

theorem rhoLow_pos {n : ℕ} (hcf : cf ω.w n ≠ 0) : 0 < rhoLow ω n :=
  mul_pos (pow_pos (pow_pos ω.c_pos 48) 2) (lt_min (pow_pos (cf_zero_pos ω) 4) ((Even.pow_pos_iff (by decide) (by decide)).2 hcf))

/-- **The spectral ratio of the 4D theory is at least `c^96 min(cf 0 ⁴, cf n ⁴)`, at every side `L ≥ 2`.** -/
theorem ratio_ge (hL : 2 ≤ L) {n : ℕ} (hn : 1 ≤ n) (hcf : cf ω.w n ≠ 0) {r : ℝ} (hr : HasRatio (transferW ω L) r) :
    rhoLow ω n ≤ r := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  -- the top of the cut theory
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig 2 L × SliceConfig 2 L))
    (cutK ω L).continuous.continuousOn
  obtain ⟨s, -, hs1, lc, X, hlc, hX1, hX, hXf⟩ := exists_hasRatio_symm (sliceHaar 2 L) (cutK_symm ω) (cutK_pos ω p)
    fun q => hp (Set.mem_univ q)
  have hnorm := norm_le_of_ratio (kerOp_symm (sliceHaar 2 L) (cutK_symm ω)) hlc hs1.le hX1 hX hXf
  obtain ⟨χ, hχ, hχe⟩ := exists_continuous_eigen (sliceHaar 2 L) (cutK ω L) hlc.ne' hX
  have hf : ∀ l ∈ Fl L, FreeS l χ := fun l hl => cut_free ω hl hlc.ne' hχe
  have hsg : ∀ V : SliceConfig 2 L, sg ω V ≠ 0 := fun V => (lt_of_lt_of_le (pow_pos ω.c_pos 48) (sg_ge ω V)).ne'
  have hX₀ : ∫ U, χ U ^ 2 ∂sliceHaar 2 L = 1 := by
    have h1 : ∫ U, χ U * χ U ∂sliceHaar 2 L = 1 := by rw [← inner_cls, hχ, real_inner_self_eq_norm_sq, hX1]; norm_num
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun U => sq (χ U))
  -- the trial functions
  let ψ : ℕ → C(SliceConfig 2 L, ℝ) := fun k =>
    ⟨fun U => Pn k L U * χ U / sg ω U, ((Pn k L).continuous.mul χ.continuous).div (continuous_sg ω) hsg⟩
  have m1 : e1 L ∈ Fl L := mem_Fl.2 (Or.inl rfl)
  -- the character is orthogonal to the constants
  have ho : ∫ U, Pn n L U * χ U ^ 2 ∂sliceHaar 2 L = 0 := by
    have h1 := char_zero (e1 L) hn (Q := fun V => V (e2 L).1 (e2 L).2 * (V (e3 L).1 (e3 L).2)⁻¹ * (V (e4 L).1 (e4 L).2)⁻¹)
      (H := fun V => χ V ^ 2) (((continuous_lnk _).mul (continuous_lnk _).inv).mul (continuous_lnk _).inv) (χ.continuous.pow 2)
      (fun V g => by beta_reduce; rw [setS_other h12.symm, setS_other (h13 hL).symm, setS_other h14.symm])
      (fun V g => by simp only [hf _ m1 V g])
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    show chiK n (slicePlaquette V 0 0 1) * _ = chiK n _ * _
    congr 2
    unfold slicePlaquette e1 e2 e3 e4
    simp only [mul_assoc]
  -- the character is not zero on the support of `χ`
  have hX₁ : 0 < ∫ U, Pn n L U ^ 2 * χ U ^ 2 ∂sliceHaar 2 L := by
    obtain ⟨V, hV⟩ : ∃ V, χ V ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hX₀
    set V' := setS (setS (setS (setS V (e1 L) 1) (e2 L) 1) (e3 L) 1) (e4 L) 1 with hV'
    have hχ' : χ V' = χ V := by
      rw [hV', hf _ (mem_Fl.2 (Or.inr (Or.inr (Or.inr rfl)))), hf _ (mem_Fl.2 (Or.inr (Or.inr (Or.inl rfl)))),
        hf _ (mem_Fl.2 (Or.inr (Or.inl rfl))), hf _ m1]
    have v4 : V' (e4 L).1 (e4 L).2 = 1 := setS_self _ _ _
    have v3 : V' (e3 L).1 (e3 L).2 = 1 := by rw [hV', setS_other h34, setS_self]
    have v2 : V' (e2 L).1 (e2 L).2 = 1 := by rw [hV', setS_other (h24 hL), setS_other h23, setS_self]
    have v1 : V' (e1 L).1 (e1 L).2 = 1 := by rw [hV', setS_other h14, setS_other (h13 hL), setS_other h12, setS_self]
    have hP : Pn n L V' = n + 1 := by
      have e : slicePlaquette V' 0 0 1 = 1 := by
        show V' (e1 L).1 (e1 L).2 * V' (e2 L).1 (e2 L).2 * (V' (e3 L).1 (e3 L).2)⁻¹ * (V' (e4 L).1 (e4 L).2)⁻¹ = 1
        rw [v1, v2, v3, v4]; simp
      show chiK n (slicePlaquette V' 0 0 1) = _
      rw [e, chiK_at_one]
    refine (((Pn n L).continuous.pow 2).mul (χ.continuous.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun U => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (x := V') ?_
    show Pn n L V' ^ 2 * χ V' ^ 2 ≠ 0
    rw [hP, hχ']
    exact mul_ne_zero (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 hV)
  have hP0 : ∀ U, Pn 0 L U = 1 := fun U => chiK_zero _
  have hκ : 0 < min (cf ω.w 0 ^ 4) (cf ω.w n ^ 4) :=
    lt_min (pow_pos (cf_zero_pos ω) 4) ((Even.pow_pos_iff (by decide) (by decide)).2 hcf)
  exact ratio_ge_of_plane (sliceHaar 2 L) (K := kernelW ω L) (Kc := cutK ω L) (fun p => (kernelW_pos ω p).le)
    (kernel_le_cut ω hL) hlc hnorm (χ := χ) (P := Pn n L) (σ := ⟨sg ω, continuous_sg ω⟩) (pow_pos ω.c_pos 48) (sg_ge ω)
    (ψ₀ := ψ 0) (ψ₁ := ψ n) (fun U => by show Pn 0 L U * χ U / sg ω U = _; rw [hP0, one_mul]; rfl) (fun U => rfl)
    hκ (min_le_left _ _) (min_le_right _ _)
    (fun U => by rw [act_trial ω hL 0 hlc.ne' hχe (fun V => rfl) U, hP0, one_mul]; rfl)
    (fun U => act_trial ω hL n hlc.ne' hχe (fun V => rfl) U) ho (by rw [hX₀]; exact one_pos) hX₁ hr

/-- **The 4D theory with the weight `ω` has a finite mass**: some `ρ > 0` is not a ratio of its transfer operator on arbitrarily large
sides. `RH.WeakCoupling.FiniteMass` for a general weight. -/
def FiniteMassW (ω : PlaqWeight 2) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ L₀ : ℕ, ∃ (L : ℕ) (_ : NeZero L), L₀ ≤ L ∧ ¬ HasRatio (transferW ω L) ρ

/-- **Every plaquette weight on `SU(2)` with a nonzero coefficient at some spin `n/2`, `n ≥ 1`, has a finite mass.** -/
theorem finiteMassW {n : ℕ} (hn : 1 ≤ n) (hcf : cf ω.w n ≠ 0) : FiniteMassW ω := by
  have h0 := rhoLow_pos ω hcf
  refine ⟨rhoLow ω n / 2, by positivity, fun L₀ => ⟨L₀ + 2, ⟨by omega⟩, by omega, fun h => ?_⟩⟩
  have : NeZero (L₀ + 2) := ⟨by omega⟩
  have := ratio_ge ω (L := L₀ + 2) (by omega) hn hcf h
  linarith

end RH.FixedBox

#print axioms RH.FixedBox.kernel_le_cut
#print axioms RH.FixedBox.act_trial
#print axioms RH.FixedBox.ratio_ge
#print axioms RH.FixedBox.finiteMassW
