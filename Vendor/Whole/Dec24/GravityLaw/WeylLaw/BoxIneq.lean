import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Box
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Waves

/-!
# The free square laid on the table

* `cut_slice`: integration by parts on a line that crosses the round wall once: a function set to `0` inside the unit circle
  is continuous, because it vanishes on the wall.
* `box_ineq`: on an open square of side `h` in the strip `0 ≤ x ≤ ½`, laid over the table, a `C¹` function that vanishes on
  the walls and whose cosine coefficients with `m² + n² < ρ` vanish has `ρ(π/h)² ∫ |f|² ≤ ∫ (|f_x|² + |f_y|²)`, both over the
  part of the square in the table.
* `cusp_ineq`: above any height, `4π² ∫ |f|² ≤ ∫ |f_x|²`.

On the proof path: the two local inequalities that the upper bound of Weyl's law adds up
(`RH.GravityLaw.WeylLaw.card_le_upper`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set RH.BilliardBound

open scoped ENNReal Real

theorem cut_slice {a h k : ℝ} (hh : 0 < h) (ha : 0 ≤ a) {F F' V V' : ℝ → ℂ}
    (hF : ∀ x ∈ Icc a (a + h), HasDerivAt F (F' x) x) (h0 : ∀ x ∈ Icc a (a + h), x ^ 2 + k ^ 2 = 1 → F x = 0)
    (hV : ∀ x ∈ Ioo a (a + h), V x = if 1 < x ^ 2 + k ^ 2 then F x else 0)
    (hV' : ∀ x ∈ Ioo a (a + h), V' x = if 1 < x ^ 2 + k ^ 2 then F' x else 0) (hi : IntegrableOn V' (Ioo a (a + h)))
    (m : ℕ) : ∫ x in Ioo a (a + h), V' x * (sn a h m x : ℂ) =
      -((m * π / h : ℝ) : ℂ) * ∫ x in Ioo a (a + h), V x * (cs a h m x : ℂ) := by
  let U : ℝ → ℂ := fun x => if 1 < x ^ 2 + k ^ 2 then F x else 0
  have hq : Continuous fun x : ℝ => x ^ 2 + k ^ 2 := by fun_prop
  have hU : ContinuousOn U (Icc a (a + h)) := by
    refine ContinuousOn.if (fun x hx => ?_) ?_ continuousOn_const
    · refine h0 x hx.1 ?_
      exact (frontier_lt_subset_eq continuous_const hq hx.2).symm
    · exact fun x hx => ((hF x hx.1).continuousAt.continuousWithinAt)
  have hd : ∀ x ∈ Ioo a (a + h) \ {√(1 - k ^ 2)}, HasDerivAt U (V' x) x := by
    rintro x ⟨hx, hne⟩
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    rw [hV' x hx]
    rcases lt_trichotomy 1 (x ^ 2 + k ^ 2) with h1 | h1 | h1
    · rw [if_pos h1]
      refine (hF x (Ioo_subset_Icc_self hx)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hq).mem_nhds h1] with t ht
      exact if_pos ht
    · refine absurd ?_ hne
      rw [mem_singleton_iff, show 1 - k ^ 2 = x ^ 2 by linarith, Real.sqrt_sq hx0.le]
    · rw [if_neg (not_lt.2 h1.le)]
      refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hq continuous_const).mem_nhds h1] with t ht
      exact if_neg (not_lt.2 (le_of_lt ht))
  rw [by_parts hh (countable_singleton _) hU hd hi m]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp only [U, hV x hx]

theorem measurable_ind {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {G : ℝ × ℝ → ℂ} (hG : ContinuousOn G S) :
    Measurable (S.indicator G) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hG.measurable_piecewise continuousOn_const hS

theorem lint_ind {B S : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hS : MeasurableSet S) (G : ℝ × ℝ → ℂ) :
    ∫⁻ z in B, ‖(B ∩ S).indicator G z‖ₑ ^ 2 = ∫⁻ z in B ∩ S, ‖G z‖ₑ ^ 2 := by
  rw [← lintegral_indicator hB, ← lintegral_indicator (hB.inter hS)]
  refine lintegral_congr fun z => ?_
  by_cases h1 : z ∈ B ∩ S
  · rw [indicator_of_mem h1.1, indicator_of_mem h1, indicator_of_mem h1]
  · rw [indicator_of_notMem h1]
    by_cases h2 : z ∈ B
    · rw [indicator_of_mem h2, indicator_of_notMem h1]; simp
    · rw [indicator_of_notMem h2]

theorem enorm_sq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The free square on the table.** -/
theorem box_ineq {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f upper) (hw : Walls f) {a c h : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (hah : a + h ≤ 1 / 2) (hc : 0 < c) {ρ : ℝ} (H0 : ∀ m n : ℕ, (m : ℝ) ^ 2 + (n : ℝ) ^ 2 < ρ →
      ∫ z in Ioo a (a + h) ×ˢ Ioo c (c + h) ∩ table, at' f z * (cs a h m z.1 * cs c h n z.2 : ℝ) = 0) :
    ENNReal.ofReal (ρ * (π / h) ^ 2) * ∫⁻ z in Ioo a (a + h) ×ˢ Ioo c (c + h) ∩ table, ENNReal.ofReal (‖at' f z‖ ^ 2) ≤
      ∫⁻ z in Ioo a (a + h) ×ˢ Ioo c (c + h) ∩ table, ENNReal.ofReal (energy f z) := by
  set B : Set (ℝ × ℝ) := Ioo a (a + h) ×ˢ Ioo c (c + h) with hB
  have hBm : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hSm : MeasurableSet (B ∩ table) := hBm.inter measurableSet_table
  have hK : IsCompact (Icc a (a + h) ×ˢ Icc c (c + h)) := isCompact_Icc.prod isCompact_Icc
  have hKu : Icc a (a + h) ×ˢ Icc c (c + h) ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => lt_of_lt_of_le hc hp.2.1
  have hBK : B ⊆ Icc a (a + h) ×ˢ Icc c (c + h) := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hSu : B ∩ table ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => table_subset_upper hp.2
  have c0 := continuousOn_at hf
  have c1 := continuousOn_px hf
  have c2 := continuousOn_py hf
  obtain ⟨C0, h0⟩ := hK.exists_bound_of_continuousOn (c0.mono hKu)
  obtain ⟨C1, h1⟩ := hK.exists_bound_of_continuousOn (c1.mono hKu)
  obtain ⟨C2, h2⟩ := hK.exists_bound_of_continuousOn (c2.mono hKu)
  set C := max (max C0 C1) (max C2 0) with hC
  have hC0 : 0 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have bd : ∀ {G : ℝ × ℝ → ℂ} {D : ℝ}, (∀ z ∈ Icc a (a + h) ×ˢ Icc c (c + h), ‖G z‖ ≤ D) → D ≤ C →
      ∀ z, ‖(B ∩ table).indicator G z‖ ≤ C := by
    intro G D hG hD z
    by_cases hz : z ∈ B ∩ table
    · rw [indicator_of_mem hz]; exact (hG z (hBK hz.1)).trans hD
    · rw [indicator_of_notMem hz, norm_zero]; exact hC0
  have m0 := measurable_ind hSm (c0.mono hSu)
  have m1 := measurable_ind hSm (c1.mono hSu)
  have m2 := measurable_ind hSm (c2.mono hSu)
  have b0 := bd h0 ((le_max_left _ _).trans (le_max_left _ _))
  have b1 := bd h1 ((le_max_right _ _).trans (le_max_left _ _))
  have b2 := bd h2 ((le_max_left _ _).trans (le_max_right _ _))
  have mem : ∀ {x y : ℝ}, x ∈ Ioo a (a + h) → y ∈ Ioo c (c + h) → ((x, y) ∈ B ∩ table ↔ 1 < x ^ 2 + y ^ 2) := by
    intro x y hx hy
    refine ⟨fun hz => hz.2.2.2.2, fun hz => ⟨⟨hx, hy⟩, ?_, ?_, ?_, hz⟩⟩
    · exact lt_of_le_of_lt ha hx.1
    · exact lt_of_lt_of_le hx.2 hah
    · exact lt_trans hc hy.1
  have ind : ∀ {G : ℝ × ℝ → ℂ} {x y : ℝ}, x ∈ Ioo a (a + h) → y ∈ Ioo c (c + h) →
      (B ∩ table).indicator G (x, y) = if 1 < x ^ 2 + y ^ 2 then G (x, y) else 0 := by
    intro G x y hx hy
    by_cases hz : 1 < x ^ 2 + y ^ 2
    · rw [indicator_of_mem ((mem hx hy).2 hz), if_pos hz]
    · rw [indicator_of_notMem fun hc => hz ((mem hx hy).1 hc), if_neg hz]
  have hwall : ∀ {x y : ℝ}, x ∈ Icc a (a + h) → y ∈ Icc c (c + h) → x ^ 2 + y ^ 2 = 1 → at' f (x, y) = 0 := by
    intro x y hx hy he
    exact hw x y (ha.trans hx.1) (hx.2.trans hah) (lt_of_lt_of_le hc hy.1) he.ge (Or.inr (Or.inr he))
  have key := neumann_box (a := a) (c := c) hh m0 m1 m2 b0 b1 b2 (fun y hy m => ?_) (fun x hx n => ?_) (ρ := ρ)
    (fun m n hmn => ?_)
  · rw [lint_ind hBm measurableSet_table, lint_ind hBm measurableSet_table, lint_ind hBm measurableSet_table] at key
    simp_rw [enorm_sq_ofReal] at key
    refine key.trans (le_of_eq ?_)
    rw [← lintegral_add_left']
    · refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; rfl
    · exact (((c1.mono hSu).norm.pow 2).aemeasurable hSm).ennreal_ofReal
  · have hy' := Ioo_subset_Icc_self hy
    refine cut_slice hh ha (k := y) (F := fun x => f (x + y * Complex.I)) (F' := fun x => px f (x, y))
      (fun x _ => hasDerivAt_px hf (lt_trans hc hy.1) x) (fun x hx he => hwall hx hy' he) (fun x hx => ind hx hy)
      (fun x hx => ind hx hy) ?_ m
    exact Measure.integrableOn_of_bounded (M := C) (by simp) (m1.comp measurable_prodMk_right).aestronglyMeasurable
      (ae_of_all _ fun x => b1 _)
  · have hx' := Ioo_subset_Icc_self hx
    refine cut_slice hh hc.le (k := x) (F := fun y => f (x + y * Complex.I)) (F' := fun y => py f (x, y))
      (fun y hy => hasDerivAt_py hf (lt_of_lt_of_le hc hy.1) x) (fun y hy he => hwall hx' hy (by linarith))
      (fun y hy => ?_) (fun y hy => ?_) ?_ n
    · simp only [ind hx hy, add_comm (y ^ 2)]; rfl
    · simp only [ind hx hy, add_comm (y ^ 2)]
    · exact Measure.integrableOn_of_bounded (M := C) (by simp) (m2.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun y => b2 _)
  · rw [← H0 m n hmn, ← integral_indicator hSm, ← integral_indicator hBm]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases h1 : z ∈ B ∩ table
    · simp only [indicator_of_mem h1, indicator_of_mem h1.1]
    · by_cases h2 : z ∈ B
      · simp only [indicator_of_mem h2, indicator_of_notMem h1, zero_mul]
      · simp only [indicator_of_notMem h2, indicator_of_notMem h1]

/-- **Above a height**: `4π² ∫ |f|² ≤ ∫ |f_x|²` over the part of the table with `y ≥ Y`. -/
theorem cusp_ineq {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f upper) (hw : Walls f) (Y : ℝ) :
    ∫⁻ p in {p : ℝ × ℝ | Y ≤ p.2} ∩ table, ENNReal.ofReal (4 * π ^ 2 * ‖at' f p‖ ^ 2) ≤
      ∫⁻ p in {p : ℝ × ℝ | Y ≤ p.2} ∩ table, ENNReal.ofReal (energy f p) := by
  have hY : MeasurableSet {p : ℝ × ℝ | Y ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have e : ∀ G : ℝ × ℝ → ℝ≥0∞, ∫⁻ p in {p : ℝ × ℝ | Y ≤ p.2} ∩ table, G p =
      ∫⁻ p in table, {p : ℝ × ℝ | Y ≤ p.2}.indicator G p := fun G => by
    rw [← Measure.restrict_restrict hY, lintegral_indicator hY]
  have hpx : ∫⁻ p in {p : ℝ × ℝ | Y ≤ p.2} ∩ table, ENNReal.ofReal (‖px f p‖ ^ 2) ≤
      ∫⁻ p in {p : ℝ × ℝ | Y ≤ p.2} ∩ table, ENNReal.ofReal (energy f p) := by
    refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
    unfold energy; nlinarith [sq_nonneg ‖py f p‖]
  refine le_trans ?_ hpx
  have hm : AEMeasurable (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖at' f p‖ ^ 2)) (volume.restrict table) :=
    aemeasurable_table ((continuousOn_normSq hf).const_mul _)
  rw [e, e, lintegral_table (hm.indicator hY),
    lintegral_table ((aemeasurable_table (continuousOn_pxSq hf)).indicator hY)]
  refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
  by_cases hYy : Y ≤ y
  · have : ∀ (G : ℝ × ℝ → ℝ≥0∞) (x : ℝ), {p : ℝ × ℝ | Y ≤ p.2}.indicator G (x, y) = G (x, y) := fun G x =>
      indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | Y ≤ p.2} from hYy) _
    simp only [this]
    refine slice_table hf hw (c := 4 * π ^ 2) hy (by positivity) fun hlt => ?_
    have h0 := Real.sqrt_nonneg (1 - y ^ 2)
    have hd : 0 < 1 / 2 - √(1 - y ^ 2) := sub_pos.2 hlt
    have e : 4 * π ^ 2 = (π / (1 / 2)) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le hd (by linarith)) 2
  · have : ∀ (G : ℝ × ℝ → ℝ≥0∞) (x : ℝ), {p : ℝ × ℝ | Y ≤ p.2}.indicator G (x, y) = 0 := fun G x =>
      indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | Y ≤ p.2} from hYy) _
    simp only [this]
    exact le_rfl

end RH.GravityLaw.WeylLaw
