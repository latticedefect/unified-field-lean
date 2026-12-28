import Vendor.Whole.Dec25.FixedBox.CutTheory
import Vendor.Whole.Dec27.ColourOrbits.QuarkLink

/-!
# The mass of the lightest state of `SU(N)` is bounded above, uniformly in the volume

`RH.FixedBox` (`SliceLink.lean`, `CutTheory.lean`, Dec25) for `SU(2)`: leave out the weights round one plaquette, so that its four links are free, and use the top state of what is left as a trial state. The proof uses of the character only four things, collected here as a `Mode`: a class function, the same on the inverse, that the weight of one link multiplies by a number `k`.

* `Mode w`; `unit`, the constant function, with the mean of the weight; `quarkMode`, `Re tr U`, with `quarkLink` times that mean, for Wilson's weight of `SU(N)`.
* **`ratio_ge`**: a ratio of the 4D transfer operator is never below `c^96 min(k₀⁴, k⁴)`, for every `L ≥ 2`, every plaquette weight on `SU(N)` with floor `c`, and every mode of mean zero with `χ(1) ≠ 0`, `k ≠ 0`.

The proofs are those of `RH.FixedBox`, with `N` in place of 2 and a mode in place of `χ_n`. Used by name from there: the links and plaquettes (`e1`–`e4`, `Fl`, `Bp`, `card_Bp`), `setS`, `FreeS`, `slice_average`, `ratio_ge_of_plane`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

noncomputable section

namespace RH.ColourOrbits.Cut

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.HurwitzGauge
open RH.FixedBox (SL setS setS_self setS_ne FreeS FreeS.link continuous_setS continuous_lnk icS slice_average e1 e2 e3 e4 shift_ne h12 h14 h23 h34 h13 h24 Fl off dir Bp card_Bp mem_Fl ratio_ge_of_plane)

variable {N L : ℕ} [NeZero L]

/-- A class function that the weight of one link multiplies by a number. -/
structure Mode (w : SUN N → ℝ) where
  χ : SUN N → ℝ
  cont : Continuous χ
  conj : ∀ g h, χ (g * h * g⁻¹) = χ h
  inv : ∀ g, χ g⁻¹ = χ g
  k : ℝ
  glue : ∀ P Q R, ∫ g, χ (P * g * Q) * w (g * R) ∂sunHaar N = k * χ (P * R⁻¹ * Q)

theorem setS_other {l m : SL L} (h : m ≠ l) (U : SliceConfig N L) (g : SUN N) : setS U l g m.1 m.2 = U m.1 m.2 := setS_ne U g h

/-- **A weight on the link `l` puts the target `t` in its place.** -/
theorem glue_one (l : SL L) {w : SUN N → ℝ} (hw : Continuous w) (m : Mode w)
    {P Q : SliceConfig N L → SUN N} {H : SliceConfig N L → ℝ} (cP : Continuous P) (cQ : Continuous Q) (cH : Continuous H)
    (fP : FreeS l P) (fQ : FreeS l Q) (fH : FreeS l H) (t : SUN N) :
    ∫ V, m.χ (P V * V l.1 l.2 * Q V) * (w (V l.1 l.2 * t⁻¹) * H V) ∂sliceHaar N L =
      m.k * ∫ V, m.χ (P V * t * Q V) * H V ∂sliceHaar N L := by
  have cl := continuous_lnk (N := N) l
  rw [slice_average l (F := fun V => m.χ (P V * V l.1 l.2 * Q V) * (w (V l.1 l.2 * t⁻¹) * H V))
      ((m.cont.comp ((cP.mul cl).mul cQ)).mul ((hw.comp (cl.mul continuous_const)).mul cH)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [setS_self, fP _ _, fQ _ _, fH _ _]
  have e : ∀ g, m.χ (P V * g * Q V) * (w (g * t⁻¹) * H V) = m.χ (P V * g * Q V) * w (g * t⁻¹) * H V := fun g => by ring
  simp only [e]
  rw [integral_mul_const, m.glue, inv_inv]
  ring

/-- A character through one free link integrates to zero. -/
theorem char_zero (l : SL L) {w : SUN N → ℝ} (m : Mode w) (hz : ∀ Q, ∫ g, m.χ (g * Q) ∂sunHaar N = 0) {Q : SliceConfig N L → SUN N} {H : SliceConfig N L → ℝ} (cQ : Continuous Q)
    (cH : Continuous H) (fQ : FreeS l Q) (fH : FreeS l H) :
    ∫ V, m.χ (V l.1 l.2 * Q V) * H V ∂sliceHaar N L = 0 := by
  rw [slice_average l (F := fun V => m.χ (V l.1 l.2 * Q V) * H V)
    ((m.cont.comp ((continuous_lnk l).mul cQ)).mul cH)]
  have e : ∀ V : SliceConfig N L, ∫ g, m.χ (setS V l g l.1 l.2 * Q (setS V l g)) * H (setS V l g) ∂sunHaar N = 0 := fun V => by
    simp only [setS_self, fQ _ _, fH _ _]
    rw [integral_mul_const]
    rw [hz, zero_mul]
  simp only [e, integral_zero]

/-- **Four links round a plaquette, each with a weight.** -/
theorem glue_four {l₁ l₂ l₃ l₄ : SL L} (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃) (h14 : l₁ ≠ l₄) (h23 : l₂ ≠ l₃) (h24 : l₂ ≠ l₄)
    (h34 : l₃ ≠ l₄) {w : SUN N → ℝ} (hw : Continuous w) (m : Mode w)
    {H : SliceConfig N L → ℝ} (cH : Continuous H) (f1 : FreeS l₁ H) (f2 : FreeS l₂ H) (f3 : FreeS l₃ H) (f4 : FreeS l₄ H)
    (t₁ t₂ t₃ t₄ : SUN N) :
    ∫ V, m.χ (V l₁.1 l₁.2 * V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹) * (w (V l₁.1 l₁.2 * t₁⁻¹) *
        (w (V l₂.1 l₂.2 * t₂⁻¹) * (w (V l₃.1 l₃.2 * t₃⁻¹) * (w (V l₄.1 l₄.2 * t₄⁻¹) * H V)))) ∂sliceHaar N L =
      m.k ^ 4 * m.χ (t₁ * t₂ * t₃⁻¹ * t₄⁻¹) * ∫ V, H V ∂sliceHaar N L := by
  have c1 := continuous_lnk (N := N) l₁
  have c2 := continuous_lnk (N := N) l₂
  have c3 := continuous_lnk (N := N) l₃
  have c4 := continuous_lnk (N := N) l₄
  have w4 : Continuous fun V : SliceConfig N L => w (V l₄.1 l₄.2 * t₄⁻¹) * H V := (hw.comp (c4.mul continuous_const)).mul cH
  have w3 : Continuous fun V : SliceConfig N L => w (V l₃.1 l₃.2 * t₃⁻¹) * (w (V l₄.1 l₄.2 * t₄⁻¹) * H V) :=
    (hw.comp (c3.mul continuous_const)).mul w4
  have w2 : Continuous fun V : SliceConfig N L => w (V l₂.1 l₂.2 * t₂⁻¹) * (w (V l₃.1 l₃.2 * t₃⁻¹) * (w (V l₄.1 l₄.2 * t₄⁻¹) * H V)) :=
    (hw.comp (c2.mul continuous_const)).mul w3
  -- the four steps
  have s1 := glue_one l₁ hw m (P := fun _ => 1) (Q := fun V => V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹)
    continuous_const ((c2.mul c3.inv).mul c4.inv) w2 (fun _ _ => rfl)
    (fun V g => by simp only [setS_ne V g h12.symm, setS_ne V g h13.symm, setS_ne V g h14.symm])
    (fun V g => by simp only [setS_ne V g h12.symm, setS_ne V g h13.symm, setS_ne V g h14.symm, f1 V g]) t₁
  have s2 := glue_one l₂ hw m (P := fun _ => t₁) (Q := fun V => (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹)
    continuous_const (c3.inv.mul c4.inv) w3 (fun _ _ => rfl)
    (fun V g => by simp only [setS_ne V g h23.symm, setS_ne V g h24.symm])
    (fun V g => by simp only [setS_ne V g h23.symm, setS_ne V g h24.symm, f2 V g]) t₂
  have s3 := glue_one l₃ hw m (P := fun V => V l₄.1 l₄.2) (Q := fun _ => (t₁ * t₂)⁻¹) c4 continuous_const w4
    (fun V g => by simp only [setS_ne V g h34.symm]) (fun _ _ => rfl)
    (fun V g => by simp only [setS_ne V g h34.symm, f3 V g]) t₃
  have s4 := glue_one l₄ hw m (P := fun _ => 1) (Q := fun _ => t₃ * (t₁ * t₂)⁻¹) continuous_const continuous_const cH
    (fun _ _ => rfl) (fun _ _ => rfl) f4 t₄
  have e1 : ∀ V : SliceConfig N L, V l₁.1 l₁.2 * V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹ =
      1 * V l₁.1 l₁.2 * (V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹) := fun V => by group
  have e2 : ∀ V : SliceConfig N L, 1 * t₁ * (V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹) =
      t₁ * V l₂.1 l₂.2 * ((V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹) := fun V => by group
  have e3 : ∀ V : SliceConfig N L, m.χ (t₁ * t₂ * ((V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹)) =
      m.χ (V l₄.1 l₄.2 * V l₃.1 l₃.2 * (t₁ * t₂)⁻¹) := fun V => by
    rw [← m.inv]; congr 1; group
  have e4 : ∀ V : SliceConfig N L, V l₄.1 l₄.2 * t₃ * (t₁ * t₂)⁻¹ = 1 * V l₄.1 l₄.2 * (t₃ * (t₁ * t₂)⁻¹) := fun V => by group
  have e5 : m.χ (1 * t₄ * (t₃ * (t₁ * t₂)⁻¹)) = m.χ (t₁ * t₂ * t₃⁻¹ * t₄⁻¹) := by
    rw [← m.inv]; congr 1; group
  simp only [e1]
  rw [s1]
  simp only [e2]
  rw [s2]
  simp only [e3]
  rw [s3]
  simp only [e4]
  rw [s4, e5, integral_const_mul]
  ring

variable (ω : PlaqWeight N)

/-- The half weight of the spatial plaquette `q`. -/
def hv (U : SliceConfig N L) (q : SL L) : ℝ := ω.v (slicePlaquette U q.1 (pl1 q.2) (pl2 q.2))

/-- The weight of the time plaquette on the link `q`. -/
def tw (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) (q : SL L) : ℝ := ω.w (timePlaquette U W V q.1 q.2)

theorem continuous_hv (q : SL L) : Continuous fun U : SliceConfig N L => hv ω U q := by
  unfold hv slicePlaquette; exact ω.cont_v.comp (by fun_prop)

theorem continuous_tw (q : SL L) :
    Continuous fun p : (SliceConfig N L × SliceConfig N L) × SliceGauge N L => tw ω p.1.1 p.2 p.1.2 q := by
  unfold tw timePlaquette; exact ω.cont.comp (by fun_prop)

/-- The half weights left out, and those kept. -/
def sg (U : SliceConfig N L) : ℝ := ∏ q ∈ Bp L, hv ω U q
def cS (U : SliceConfig N L) : ℝ := ∏ q ∈ (Bp L)ᶜ, hv ω U q

/-- The time weights kept. -/
def cT (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) : ℝ := ∏ q ∈ (Fl L)ᶜ, tw ω U W V q

theorem continuous_sg : Continuous (sg (L := L) ω) := continuous_finsetProd _ fun q _ => continuous_hv ω q
theorem continuous_cS : Continuous (cS (L := L) ω) := continuous_finsetProd _ fun q _ => continuous_hv ω q
theorem continuous_cT : Continuous fun p : (SliceConfig N L × SliceConfig N L) × SliceGauge N L => cT ω p.1.1 p.2 p.1.2 :=
  continuous_finsetProd _ fun q _ => continuous_tw ω q

theorem hv_pos (U : SliceConfig N L) (q : SL L) : 0 < hv ω U q := ω.v_pos _
theorem tw_pos (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) (q : SL L) : 0 < tw ω U W V q := ω.w_pos _
theorem cS_pos (U : SliceConfig N L) : 0 < cS ω U := Finset.prod_pos fun q _ => hv_pos ω U q
theorem cT_pos (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) : 0 < cT ω U W V :=
  Finset.prod_pos fun q _ => tw_pos ω U W V q

theorem sg_le_one (U : SliceConfig N L) : sg ω U ≤ 1 := Finset.prod_le_one (fun q _ => (hv_pos ω U q).le) fun q _ => ω.hi_v _

theorem sg_ge (U : SliceConfig N L) : ω.c ^ 48 ≤ sg ω U := by
  calc ω.c ^ 48 ≤ ω.c ^ (Bp L).card := pow_le_pow_of_le_one ω.c_pos.le ω.c_le_one card_Bp
    _ = ∏ _q ∈ Bp L, ω.c := by rw [Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod (fun q _ => ω.c_pos.le) fun q _ => ω.lo_v _

theorem sliceW_split (U : SliceConfig N L) : sliceW ω U = sg ω U * cS ω U := by
  unfold sg cS
  rw [Finset.prod_mul_prod_compl, Fintype.prod_prod_type]
  rfl

theorem timeW_split (hL : 2 ≤ L) (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) :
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

theorem cT_free_right {l : SL L} (hl : l ∈ Fl L) (U : SliceConfig N L) (W : SliceGauge N L) : FreeS l fun V => cT ω U W V :=
  fun V g => by
    refine Finset.prod_congr rfl fun q hq => ?_
    have h : (q.1, q.2) ≠ l := fun h => (Finset.mem_compl.1 hq) (by rw [show q = l from h]; exact hl)
    unfold tw timePlaquette
    rw [setS_ne V g h]

theorem cT_free_left {l : SL L} (hl : l ∈ Fl L) (W : SliceGauge N L) (V : SliceConfig N L) : FreeS l fun U => cT ω U W V :=
  fun U g => by
    refine Finset.prod_congr rfl fun q hq => ?_
    have h : (q.1, q.2) ≠ l := fun h => (Finset.mem_compl.1 hq) (by rw [show q = l from h]; exact hl)
    unfold tw timePlaquette
    rw [setS_ne U g h]

/-! ## The kernel of the cut theory -/

/-- The time links of the cut theory integrated out. -/
def cLink (U V : SliceConfig N L) : ℝ := ∫ W, cT ω U W V ∂gaugeHaar N L

theorem continuous_cLink : Continuous fun p : SliceConfig N L × SliceConfig N L => cLink ω p.1 p.2 := by
  unfold cLink
  have h := continuous_parametric_integral_of_continuous (μ := gaugeHaar N L) (s := Set.univ)
    (f := fun (p : SliceConfig N L × SliceConfig N L) (W : SliceGauge N L) => cT ω p.1 W p.2) (continuous_cT ω) isCompact_univ
  simpa using h

/-- **The kernel of the cut theory.** -/
def cutK (L : ℕ) [NeZero L] : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => cS ω p.1 * cLink ω p.1 p.2 * cS ω p.2,
    (((continuous_cS ω).comp continuous_fst).mul (continuous_cLink ω)).mul ((continuous_cS ω).comp continuous_snd)⟩

theorem cutK_apply (U V : SliceConfig N L) : cutK ω L (U, V) = cS ω U * cLink ω U V * cS ω V := rfl

theorem icG {f : SliceGauge N L → ℝ} (hf : Continuous f) : Integrable f (gaugeHaar N L) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cont_W {f : (SliceConfig N L × SliceConfig N L) × SliceGauge N L → ℝ} (hf : Continuous f) (U V : SliceConfig N L) :
    Continuous fun W => f ((U, V), W) := hf.comp (Continuous.prodMk_right (U, V))

theorem cT_symm (U V : SliceConfig N L) (W : SliceGauge N L) : cT ω V (fun x => (W x)⁻¹) U = cT ω U W V := by
  refine Finset.prod_congr rfl fun q _ => ?_
  unfold tw
  rw [← ω.inv (timePlaquette U W V q.1 q.2)]
  have h : (timePlaquette U W V q.1 q.2)⁻¹ =
      (W q.1) * ((W q.1)⁻¹ * (U q.1 q.2 * W (sliceShift q.1 q.2) * (V q.1 q.2)⁻¹)) * (W q.1)⁻¹ := by
    unfold timePlaquette; group
  rw [h, ω.conj]
  congr 1
  unfold timePlaquette; group

theorem cutK_symm (U V : SliceConfig N L) : cutK ω L (U, V) = cutK ω L (V, U) := by
  have h : cLink ω U V = cLink ω V U := by
    unfold cLink
    rw [← gaugeHaar_inv.integral_comp' (f := invEquiv N L)]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    show cT ω U (fun x => (W x)⁻¹) V = _
    rw [cT_symm]
  rw [cutK_apply, cutK_apply, h]; ring

theorem cLink_pos (U V : SliceConfig N L) : 0 < cLink ω U V :=
  (cont_W (continuous_cT ω) U V).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun W => (cT_pos ω U W V).le) (x := 1) (cT_pos ω U 1 V).ne'

theorem cutK_pos (p : SliceConfig N L × SliceConfig N L) : 0 < cutK ω L p :=
  mul_pos (mul_pos (cS_pos ω p.1) (cLink_pos ω p.1 p.2)) (cS_pos ω p.2)

/-- **The kernel of the 4D theory is at most the kernel of the cut theory.** -/
theorem kernel_le_cut (hL : 2 ≤ L) (p : SliceConfig N L × SliceConfig N L) : kernelW ω L p ≤ cutK ω L p := by
  obtain ⟨U, V⟩ := p
  rw [kernelW_apply, cutK_apply]
  have h1 : ∀ U : SliceConfig N L, sliceW ω U ≤ cS ω U := fun U => by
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
theorem cut_free {l : SL L} (hl : l ∈ Fl L) {χ : C(SliceConfig N L, ℝ)} {lc : ℝ} (hlc : lc ≠ 0)
    (h : act (sliceHaar N L) (cutK ω L) χ = lc • χ) : FreeS l χ := fun U g => by
  have h1 : ∀ U, lc * χ U = ∫ V, cutK ω L (U, V) * χ V ∂sliceHaar N L := fun U => by
    rw [← act_apply, h]; rfl
  refine mul_left_cancel₀ hlc ?_
  rw [h1, h1]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only
  have h2 : cLink ω (setS U l g) V = cLink ω U V :=
    integral_congr_ae (Eventually.of_forall fun W => cT_free_left ω hl W V U g)
  rw [cutK_apply, cutK_apply, cS_free ω hl U g, h2]

/-! ## The exact action on the trial functions -/

/-- The class function of the plaquette at the origin. -/
def Pn {w : SUN N → ℝ} (m : Mode w) (L : ℕ) : C(SliceConfig N L, ℝ) :=
  ⟨fun U => m.χ (slicePlaquette U 0 0 1), m.cont.comp (by unfold slicePlaquette; fun_prop)⟩

/-- The link that the weight of the time plaquette on `q` puts in the place of `V q`. -/
def tg (U : SliceConfig N L) (W : SliceGauge N L) (q : SL L) : SUN N := (W q.1)⁻¹ * U q.1 q.2 * W (sliceShift q.1 q.2)

theorem tw_eq (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) (q : SL L) :
    tw ω U W V q = ω.w (V q.1 q.2 * (tg U W q)⁻¹) := by
  unfold tw
  rw [← ω.conj (W q.1) (V q.1 q.2 * (tg U W q)⁻¹)]
  congr 1
  unfold timePlaquette tg; group

theorem tg_plaq {w : SUN N → ℝ} (m : Mode w) (U : SliceConfig N L) (W : SliceGauge N L) :
    m.χ (tg U W (e1 L) * tg U W (e2 L) * (tg U W (e3 L))⁻¹ * (tg U W (e4 L))⁻¹) = Pn m L U := by
  have hs : sliceShift (sliceShift (0 : SliceSite L) 1) 0 = sliceShift (sliceShift 0 0) 1 := by
    simp only [sliceShift]; exact add_right_comm _ _ _
  have e : tg U W (e1 L) * tg U W (e2 L) * (tg U W (e3 L))⁻¹ * (tg U W (e4 L))⁻¹ =
      (W 0)⁻¹ * slicePlaquette U 0 0 1 * (W 0)⁻¹⁻¹ := by
    unfold tg e1 e2 e3 e4 slicePlaquette
    simp only [hs]
    group
  rw [e, m.conj]
  rfl

/-- **The exact action**: the 4D transfer operator on `m.χ(hol p) χ/σ`. -/
theorem act_trial (hL : 2 ≤ L) (m : Mode ω.w) {χ ψ : C(SliceConfig N L, ℝ)} {lc : ℝ} (hlc : lc ≠ 0)
    (h : act (sliceHaar N L) (cutK ω L) χ = lc • χ) (hψ : ∀ V, ψ V = Pn m L V * χ V / sg ω V) (U : SliceConfig N L) :
    act (sliceHaar N L) (kernelW ω L) ψ U = lc * m.k ^ 4 * (sg ω U * (Pn m L U * χ U)) := by
  have hf : ∀ l ∈ Fl L, FreeS l χ := fun l hl => cut_free ω hl hlc h
  have hsg : ∀ V : SliceConfig N L, sg ω V ≠ 0 := fun V => (lt_of_lt_of_le (pow_pos ω.c_pos 48) (sg_ge ω V)).ne'
  have m1 : e1 L ∈ Fl L := mem_Fl.2 (Or.inl rfl)
  have m2 : e2 L ∈ Fl L := mem_Fl.2 (Or.inr (Or.inl rfl))
  have m3 : e3 L ∈ Fl L := mem_Fl.2 (Or.inr (Or.inr (Or.inl rfl)))
  have m4 : e4 L ∈ Fl L := mem_Fl.2 (Or.inr (Or.inr (Or.inr rfl)))
  -- the integral over the second slice, at fixed time links
  have key : ∀ W : SliceGauge N L, ∫ V, timeW ω U W V * (cS ω V * (Pn m L V * χ V)) ∂sliceHaar N L =
      m.k ^ 4 * Pn m L U * ∫ V, cT ω U W V * (cS ω V * χ V) ∂sliceHaar N L := fun W => by
    have cH : Continuous fun V : SliceConfig N L => cT ω U W V * (cS ω V * χ V) :=
      ((continuous_cT ω).comp (f := fun V : SliceConfig N L => ((U, V), W)) (by fun_prop)).mul
        ((continuous_cS ω).mul χ.continuous)
    have fH : ∀ l ∈ Fl L, FreeS l fun V : SliceConfig N L => cT ω U W V * (cS ω V * χ V) := fun l hl V g => by
      have a1 := cT_free_right ω hl U W V g
      simp only at a1 ⊢
      rw [a1, cS_free ω hl V g, hf l hl V g]
    have g4 := glue_four h12 (h13 hL) h14 h23 (h24 hL) h34 ω.cont m cH (fH _ m1) (fH _ m2) (fH _ m3) (fH _ m4)
      (tg U W (e1 L)) (tg U W (e2 L)) (tg U W (e3 L)) (tg U W (e4 L))
    rw [tg_plaq] at g4
    rw [← g4]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [timeW_split ω hL, tw_eq, tw_eq, tw_eq, tw_eq]
    show _ = m.χ (slicePlaquette V 0 0 1) * _
    show _ * (cS ω V * (m.χ (slicePlaquette V 0 0 1) * χ V)) = _
    ring
  have cj : Continuous fun p : SliceConfig N L × SliceGauge N L => timeW ω U p.2 p.1 * (cS ω p.1 * (Pn m L p.1 * χ p.1)) :=
    ((continuous_timeW ω).comp (f := fun p : SliceConfig N L × SliceGauge N L => ((U, p.1), p.2)) (by fun_prop)).mul
      (((continuous_cS ω).comp continuous_fst).mul (((Pn m L).continuous.comp continuous_fst).mul (χ.continuous.comp continuous_fst)))
  have cj' : Continuous fun p : SliceConfig N L × SliceGauge N L => cT ω U p.2 p.1 * (cS ω p.1 * χ p.1) :=
    ((continuous_cT ω).comp (f := fun p : SliceConfig N L × SliceGauge N L => ((U, p.1), p.2)) (by fun_prop)).mul
      (((continuous_cS ω).comp continuous_fst).mul (χ.continuous.comp continuous_fst))
  have s1 : ∫ V, linkW ω U V * (cS ω V * (Pn m L V * χ V)) ∂sliceHaar N L =
      ∫ W, ∫ V, timeW ω U W V * (cS ω V * (Pn m L V * χ V)) ∂sliceHaar N L ∂gaugeHaar N L := by
    rw [← integral_integral_swap (cj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun V => (integral_mul_const _ _).symm)
  have s2 : ∫ V, cLink ω U V * (cS ω V * χ V) ∂sliceHaar N L =
      ∫ W, ∫ V, cT ω U W V * (cS ω V * χ V) ∂sliceHaar N L ∂gaugeHaar N L := by
    rw [← integral_integral_swap (cj'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun V => (integral_mul_const _ _).symm)
  have s3 : lc * χ U = cS ω U * ∫ V, cLink ω U V * (cS ω V * χ V) ∂sliceHaar N L := by
    have h1 : lc * χ U = ∫ V, cutK ω L (U, V) * χ V ∂sliceHaar N L := by rw [← act_apply, h]; rfl
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [cutK_apply]; ring
  rw [act_apply]
  have s4 : ∫ V, kernelW ω L (U, V) * ψ V ∂sliceHaar N L =
      sg ω U * cS ω U * ∫ V, linkW ω U V * (cS ω V * (Pn m L V * χ V)) ∂sliceHaar N L := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [kernelW_apply, sliceW_split, sliceW_split, hψ]
    have := hsg V
    field_simp
  rw [s4, s1]
  simp only [key]
  rw [integral_const_mul, ← s2]
  calc sg ω U * cS ω U * (m.k ^ 4 * Pn m L U * ∫ V, cLink ω U V * (cS ω V * χ V) ∂sliceHaar N L) =
        sg ω U * m.k ^ 4 * Pn m L U * (cS ω U * ∫ V, cLink ω U V * (cS ω V * χ V) ∂sliceHaar N L) := by ring
    _ = _ := by rw [← s3]; ring

/-! ## The bound -/

/-- The constant function is a mode, with the mean of the weight. -/
def unit : Mode ω.w where
  χ := fun _ => 1
  cont := continuous_const
  conj _ _ := rfl
  inv _ := rfl
  k := ∫ g, ω.w g ∂sunHaar N
  glue P Q R := by simp only [one_mul, mul_one]; exact integral_mul_right_eq_self (μ := sunHaar N) (fun g => ω.w g) R

theorem unit_pos : 0 < (unit ω).k :=
  ω.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun Z => (ω.w_pos Z).le) (x := 1) (ω.w_pos 1).ne'

/-- **The spectral ratio of the 4D theory is at least `c^96 min(k₀⁴, k⁴)`, at every side `L ≥ 2`.** -/
theorem ratio_ge (hL : 2 ≤ L) (m : Mode ω.w) (hz : ∀ Q, ∫ g, m.χ (g * Q) ∂sunHaar N = 0) (hone : m.χ 1 ≠ 0) (hcf : m.k ≠ 0) {r : ℝ} (hr : HasRatio (transferW ω L) r) :
    (ω.c ^ 48) ^ 2 * min ((unit ω).k ^ 4) (m.k ^ 4) ≤ r := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  -- the top of the cut theory
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig N L × SliceConfig N L))
    (cutK ω L).continuous.continuousOn
  obtain ⟨s, -, hs1, lc, X, hlc, hX1, hX, hXf⟩ := exists_hasRatio_symm (sliceHaar N L) (cutK_symm ω) (cutK_pos ω p)
    fun q => hp (Set.mem_univ q)
  have hnorm := norm_le_of_ratio (kerOp_symm (sliceHaar N L) (cutK_symm ω)) hlc hs1.le hX1 hX hXf
  obtain ⟨χ, hχ, hχe⟩ := exists_continuous_eigen (sliceHaar N L) (cutK ω L) hlc.ne' hX
  have hf : ∀ l ∈ Fl L, FreeS l χ := fun l hl => cut_free ω hl hlc.ne' hχe
  have hsg : ∀ V : SliceConfig N L, sg ω V ≠ 0 := fun V => (lt_of_lt_of_le (pow_pos ω.c_pos 48) (sg_ge ω V)).ne'
  have hX₀ : ∫ U, χ U ^ 2 ∂sliceHaar N L = 1 := by
    have h1 : ∫ U, χ U * χ U ∂sliceHaar N L = 1 := by rw [← inner_cls, hχ, real_inner_self_eq_norm_sq, hX1]; norm_num
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun U => sq (χ U))
  -- the trial functions
  let ψ : Mode ω.w → C(SliceConfig N L, ℝ) := fun k =>
    ⟨fun U => Pn k L U * χ U / sg ω U, ((Pn k L).continuous.mul χ.continuous).div (continuous_sg ω) hsg⟩
  have m1 : e1 L ∈ Fl L := mem_Fl.2 (Or.inl rfl)
  -- the character is orthogonal to the constants
  have ho : ∫ U, Pn m L U * χ U ^ 2 ∂sliceHaar N L = 0 := by
    have h1 := char_zero (e1 L) m hz (Q := fun V => V (e2 L).1 (e2 L).2 * (V (e3 L).1 (e3 L).2)⁻¹ * (V (e4 L).1 (e4 L).2)⁻¹)
      (H := fun V => χ V ^ 2) (((continuous_lnk _).mul (continuous_lnk _).inv).mul (continuous_lnk _).inv) (χ.continuous.pow 2)
      (fun V g => by beta_reduce; rw [setS_other h12.symm, setS_other (h13 hL).symm, setS_other h14.symm])
      (fun V g => by simp only [hf _ m1 V g])
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    show m.χ (slicePlaquette V 0 0 1) * _ = m.χ _ * _
    congr 2
    unfold slicePlaquette e1 e2 e3 e4
    simp only [mul_assoc]
  -- the character is not zero on the support of `χ`
  have hX₁ : 0 < ∫ U, Pn m L U ^ 2 * χ U ^ 2 ∂sliceHaar N L := by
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
    have hP : Pn m L V' = m.χ 1 := by
      have e : slicePlaquette V' 0 0 1 = 1 := by
        show V' (e1 L).1 (e1 L).2 * V' (e2 L).1 (e2 L).2 * (V' (e3 L).1 (e3 L).2)⁻¹ * (V' (e4 L).1 (e4 L).2)⁻¹ = 1
        rw [v1, v2, v3, v4]; simp
      show m.χ (slicePlaquette V' 0 0 1) = _
      rw [e]
    refine (((Pn m L).continuous.pow 2).mul (χ.continuous.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun U => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (x := V') ?_
    show Pn m L V' ^ 2 * χ V' ^ 2 ≠ 0
    rw [hP, hχ']
    exact mul_ne_zero (pow_ne_zero 2 hone) (pow_ne_zero 2 hV)
  have hP0 : ∀ U, Pn (unit ω) L U = 1 := fun U => rfl
  have hκ : 0 < min ((unit ω).k ^ 4) (m.k ^ 4) :=
    lt_min (pow_pos (unit_pos ω) 4) ((Even.pow_pos_iff (by decide) (by decide)).2 hcf)
  exact ratio_ge_of_plane (sliceHaar N L) (K := kernelW ω L) (Kc := cutK ω L) (fun p => (kernelW_pos ω p).le)
    (kernel_le_cut ω hL) hlc hnorm (χ := χ) (P := Pn m L) (σ := ⟨sg ω, continuous_sg ω⟩) (pow_pos ω.c_pos 48) (sg_ge ω)
    (ψ₀ := ψ (unit ω)) (ψ₁ := ψ m) (fun U => by show Pn (unit ω) L U * χ U / sg ω U = _; rw [hP0, one_mul]; rfl) (fun U => rfl)
    hκ (min_le_left _ _) (min_le_right _ _)
    (fun U => by rw [act_trial ω hL (unit ω) hlc.ne' hχe (fun V => rfl) U, hP0, one_mul]; rfl)
    (fun U => act_trial ω hL m hlc.ne' hχe (fun V => rfl) U) ho (by rw [hX₀]; exact one_pos) hX₁ hr

/-! ## Wilson's weight and the quark -/

/-- **`Re tr U` is a mode of Wilson's weight**, with the quark's weight times the mean. -/
def quarkMode (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 ≤ β) : Mode (wilson N hβ).w where
  χ := qt N
  cont := (qt N).continuous
  conj := qt_conj
  inv := qt_inv
  k := Real.exp (-β) * Zq N β * quarkLink N β
  glue P Q R := by
    have h := (letter_quark N β).step P (R⁻¹ * Q)
    have hZ := (Zq_pos N β).ne'
    rw [← integral_mul_right_eq_self (μ := sunHaar N) (fun g => wt N β g * qt N (P * g * (R⁻¹ * Q))) R] at h
    have e : ∀ g, qt N (P * g * Q) * (wilson N hβ).w (g * R) = Real.exp (-β) * Zq N β * (wt N β (g * R) * qt N (P * (g * R) * (R⁻¹ * Q))) := fun g => by
      have e1 : P * (g * R) * (R⁻¹ * Q) = P * g * Q := by group
      have e2 : (wilson N hβ).w (g * R) = Real.exp (-β) * ew N β (g * R) := exp_plaq β _
      have e3 : wt N β (g * R) = ew N β (g * R) / Zq N β := rfl
      rw [e1, e2, e3]; field_simp
    simp only [e]
    rw [integral_const_mul, h, ← mul_assoc P R⁻¹ Q]; ring

theorem unit_wilson [NeZero N] {β : ℝ} (hβ : 0 ≤ β) : (unit (wilson N hβ)).k = Real.exp (-β) * Zq N β := by
  have e : ∀ g, (wilson N hβ).w g = Real.exp (-β) * ew N β g := fun g => exp_plaq β g
  show ∫ g, (wilson N hβ).w g ∂sunHaar N = _
  simp only [e]; rw [integral_const_mul]; rfl

end RH.ColourOrbits.Cut

end
