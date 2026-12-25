import Vendor.Whole.Dec25.YmChainJoins.LoopMoment
import Vendor.Whole.Dec23.OneBox.BoxFlux
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2

/-!
# On a fixed box the one-box criterion fails at weak coupling: the box must grow with `β`

Link 5 of the Yang–Mills chain asks for one box `L₀` whose defect is below `1/80` (`RH.OneBox.SmallBox N β`). Here the box is
fixed and `β → ∞`.

* `twisted_le`: for a central `z` with `z² = 1` that changes the sign of `f(g) = Re tr g / N`, and any `ε > 0`, the partition
  function of the box `n × a × b × c` with the flux twist is at most `(1 - 1/d + ε) Z` for all large `β` (`a` even, `n ≥ 2`).
* **`fluxFrac_two_ge`**, **`boxDefect_two_ge`**: for `SU(2)`, every `L₀ ≥ 2` and `ε > 0`: `fluxFrac ≥ 1/8 - ε` and
  `boxDefect 2 β L₀ ≥ 1/8 - ε` for all large `β`.
* **`fixed_box_fails`**: for every `L₀ ≥ 2`, `1/80 < boxDefect 2 β L₀` for all large `β`.
* **`smallBox_side_unbounded`**: for every `B`, at all large `β` every box that is small has `L₀ > B`.

The proof. In the twisted sector the Polyakov loop `P` through the flipped plane returns to `-P`, and at weak coupling it does
not move, so `tr P = 0` there. In the untwisted box `⟨(tr P / 2)²⟩ ≥ 1/4` at every coupling, by reflection positivity across
the line (`loop_moment_ge`). So the twisted partition function falls short of `Z` by a fixed share, and the electric flux
keeps a fixed weight.

Used by name: `fluxFrac_le_boxDefect`, `boxTwist`, `boxZ_eq_trZ`, `centreTwist_flip`, `negOne`
(`Vendor/Whole/Dec23/OneBox/BoxFlux.lean`), `siteKernel_nonneg`, `re_trace_mul_inv`, `exists_explicit_form`. New: the estimates.

What it says for link 5: `SmallBox 2 β` at weak coupling is not refuted, but no `L₀` serves all large `β`; the choice
`L₀ = L₀(β)` must go to infinity. The threshold in `β` found here depends on `L₀`, and how fast `L₀(β)` must grow is not here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox

/-! ## The distance of two group elements read by `plaq` -/

section dist

variable {N : ℕ} {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ}

/-- `v` gives the group as unit vectors whose inner product is `Re tr(g⁻¹h)/N`. -/
structure Unit' (v : ι → SUN N → ℝ) : Prop where
  cont : ∀ j, Continuous (v j)
  inner : ∀ g h, 1 - plaq N (g⁻¹ * h) = ∑ j, v j g * v j h
  one : plaq N 1 = 0

theorem Unit'.self (hv : Unit' v) (g : SUN N) : ∑ j, v j g * v j g = 1 := by
  rw [← hv.inner, inv_mul_cancel, hv.one, sub_zero]

/-- The unit vector of a group element. -/
def vec (v : ι → SUN N → ℝ) (g : SUN N) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => v j g

theorem inner_vec (g h : SUN N) : inner ℝ (vec v g) (vec v h) = ∑ j, v j g * v j h := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [vec, mul_comm]

theorem norm_vec (hv : Unit' v) (g : SUN N) : ‖vec v g‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec, hv.self]

theorem norm_vec_sub (hv : Unit' v) (g h : SUN N) : ‖vec v g - vec v h‖ ^ 2 = 2 * plaq N (g⁻¹ * h) := by
  rw [@norm_sub_sq_real, norm_vec hv, norm_vec hv, inner_vec, ← hv.inner]; ring

/-- The root of the plaquette density, as a length. -/
def len (N : ℕ) (g : SUN N) : ℝ := √(2 * plaq N g)

theorem len_eq (hv : Unit' v) (g h : SUN N) : len N (g⁻¹ * h) = ‖vec v g - vec v h‖ := by
  rw [len, ← norm_vec_sub hv, Real.sqrt_sq (norm_nonneg _)]

theorem len_mul_le (hv : Unit' v) (g h : SUN N) : len N (g * h) ≤ len N g + len N h := by
  have e1 := len_eq hv g⁻¹ h
  have e2 := len_eq hv g⁻¹ 1
  have e3 := len_eq hv 1 h
  rw [inv_inv] at e1 e2
  rw [mul_one] at e2
  rw [inv_one, one_mul] at e3
  rw [e1, e2, e3]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem len_conj (g h : SUN N) : len N (g * h * g⁻¹) = len N h := by rw [len, len, plaq_conj]

/-- The trace is Lipschitz for the length. -/
theorem trace_diff (hv : Unit' v) (g h : SUN N) : (plaq N g - plaq N h) ^ 2 ≤ len N (g * h⁻¹) ^ 2 := by
  have e : plaq N g - plaq N h = -inner ℝ (vec v 1) (vec v g - vec v h) := by
    have h1 := hv.inner 1 g
    have h2 := hv.inner 1 h
    rw [inv_one, one_mul] at h1 h2
    rw [inner_sub_right, inner_vec, inner_vec, ← h1, ← h2]; ring
  have h3 : len N (g * h⁻¹) = ‖vec v h - vec v g‖ := by
    rw [← len_eq hv, len, len, plaq_mul_comm]
  have h4 := abs_real_inner_le_norm (vec v 1) (vec v g - vec v h)
  have h5 : ‖vec v (1 : SUN N)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (norm_vec hv 1)
  rw [h5, one_mul] at h4
  rw [e, neg_sq, h3, norm_sub_rev, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h4 2

end dist

/-! ## One step moves the loop by its action -/

section step

variable {N : ℕ} {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ} {S : Type} [Fintype S] (sh : Fin 3 → S → S)

theorem plaq_le_tAct (U : Links N S) (W : Rungs N S) (V : Links N S) (p : S) (i : Fin 3) :
    plaq N (tPlaq sh U W V p i) ≤ tAct sh U W V :=
  (Finset.single_le_sum (f := fun i => plaq N (tPlaq sh U W V p i)) (fun _ _ => plaq_nonneg N _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun p => ∑ i : Fin 3, plaq N (tPlaq sh U W V p i))
      (fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg N _) (Finset.mem_univ p))

/-- The two lines of a step close up to the time plaquettes between them. -/
theorem line_close (hv : Unit' v) (U : Links N S) (W : Rungs N S) (V : Links N S) (i : Fin 3) (k : ℕ) (p : S) :
    len N (W p * sline sh V i k p * (W ((sh i)^[k] p))⁻¹ * (sline sh U i k p)⁻¹) ≤ k * √(2 * tAct sh U W V) := by
  induction k generalizing p with
  | zero => simp [sline, len, hv.one]
  | succ k ih =>
    have e : W p * sline sh V i (k + 1) p * (W ((sh i)^[k + 1] p))⁻¹ * (sline sh U i (k + 1) p)⁻¹ =
        tPlaq sh U W V p i * (U p i * (W (sh i p) * sline sh V i k (sh i p) * (W ((sh i)^[k] (sh i p)))⁻¹ *
          (sline sh U i k (sh i p))⁻¹) * (U p i)⁻¹) := by
      rw [Function.iterate_succ_apply, sline, sline, tPlaq]; group
    rw [e]
    refine (len_mul_le hv _ _).trans ?_
    rw [len_conj]
    have h1 : len N (tPlaq sh U W V p i) ≤ √(2 * tAct sh U W V) :=
      Real.sqrt_le_sqrt (by linarith [plaq_le_tAct sh U W V p i])
    have := ih (sh i p)
    push_cast
    linarith

/-- **One step moves the trace of a closed loop of length `k` by at most `2k²` times its action.** -/
theorem loop_step (hv : Unit' v) (U : Links N S) (W : Rungs N S) (V : Links N S) (i : Fin 3) {k : ℕ} {p : S}
    (hp : (sh i)^[k] p = p) :
    (plaq N (sline sh U i k p) - plaq N (sline sh V i k p)) ^ 2 ≤ 2 * k ^ 2 * tAct sh U W V := by
  have h1 := line_close sh hv U W V i k p
  rw [hp] at h1
  have h2 := trace_diff hv (W p * sline sh V i k p * (W p)⁻¹) (sline sh U i k p)
  rw [plaq_conj] at h2
  have h3 := pow_le_pow_left₀ (show 0 ≤ len N _ from Real.sqrt_nonneg _) h1 2
  have hs : √(2 * tAct sh U W V) ^ 2 = 2 * tAct sh U W V := Real.sq_sqrt (mul_nonneg zero_le_two (tAct_nonneg sh U W V))
  rw [mul_pow, hs] at h3
  have h4 : (plaq N (sline sh U i k p) - plaq N (sline sh V i k p)) ^ 2 =
      (plaq N (sline sh V i k p) - plaq N (sline sh U i k p)) ^ 2 := by ring
  rw [h4]
  linarith

/-- **The transfer kernel is Gaussian in the trace of the loop.** -/
theorem siteKernel_le_loop (hv : Unit' v) {β : ℝ} (hβ : 0 ≤ β) (i : Fin 3) {k : ℕ} (hk : 0 < k) {p : S}
    (hp : (sh i)^[k] p = p) (U V : Links N S) :
    siteKernel N sh β (U, V) ≤
      Real.exp (-(β / (2 * k ^ 2) * ((1 - plaq N (sline sh U i k p)) - (1 - plaq N (sline sh V i k p))) ^ 2)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hDe : ((1 - plaq N (sline sh U i k p)) - (1 - plaq N (sline sh V i k p))) ^ 2 =
      (plaq N (sline sh U i k p) - plaq N (sline sh V i k p)) ^ 2 := by ring
  rw [hDe]
  have hstep := fun W => loop_step sh hv U W V i hp
  generalize (plaq N (sline sh U i k p) - plaq N (sline sh V i k p)) ^ 2 = D at hstep ⊢
  have h1 : stepKernel sh β U V ≤ Real.exp (-(β / (2 * k ^ 2) * D)) := by
    have hc : Continuous fun W : Rungs N S => Real.exp (-(β * tAct sh U W V)) :=
      (continuous_stepIntegrand sh β).comp (f := fun W : Rungs N S => ((U, V), W))
        (continuous_const.prodMk continuous_id)
    have hle : ∀ W : Rungs N S, Real.exp (-(β * tAct sh U W V)) ≤ Real.exp (-(β / (2 * k ^ 2) * D)) := fun W => by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (hstep W) hβ
      linarith
    have := integral_mono (cintF (rungHaar N S) hc) (integrable_const _) hle
    rw [integral_const, probReal_univ, one_smul] at this
    exact this
  have h3 : ∀ U : Links N S, Real.exp (-(β / 2 * sAct sh U)) ≤ 1 := fun U =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sAct_nonneg sh U)))
  rw [siteKernel_apply]
  have h0 : 0 < stepKernel sh β U V := stepKernel_pos β U V
  calc _ ≤ 1 * stepKernel sh β U V * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (h3 U) h0.le) (h3 V)
        (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by linarith

end step

/-! ## The flip changes the sign of the loop -/

section flip

variable {N : ℕ} {z : SUN N} (A b c : ℕ)

theorem iterate_rotate (j : ℕ) (q : ZMod (A + 1)) (r : Fin b × Fin c) :
    (sliceSh (A + 1) b c 0)^[j] ((show Fin (A + 1) from q), r) =
      ((show Fin (A + 1) from (q + (j : ZMod (A + 1)) : ZMod (A + 1))), r) := by
  induction j generalizing q with
  | zero => exact Prod.ext (show q = q + ((0 : ℕ) : ZMod (A + 1)) by rw [Nat.cast_zero, add_zero]) rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h : sliceSh (A + 1) b c 0 ((show Fin (A + 1) from q), r) = ((show Fin (A + 1) from (q + 1 : ZMod (A + 1))), r) :=
      Prod.ext (finRotate_apply (n := A + 1) q) rfl
    rw [h, ih]
    refine Prod.ext ?_ rfl
    show q + 1 + (j : ZMod (A + 1)) = q + ((j + 1 : ℕ) : ZMod (A + 1))
    push_cast
    ring

theorem closed_rotate (r : Fin b × Fin c) : (sliceSh (A + 1) b c 0)^[A + 1] (0, r) = (0, r) := by
  refine (iterate_rotate A b c (A + 1) (0 : ZMod (A + 1)) r).trans (Prod.ext ?_ rfl)
  show (0 : ZMod (A + 1)) + ((A + 1 : ℕ) : ZMod (A + 1)) = 0
  rw [ZMod.natCast_self, add_zero]

theorem sline_twist_off (U : Links N (Fin (A + 1) × Fin b × Fin c)) (r : Fin b × Fin c) (k : ℕ) (q : Fin (A + 1))
    (hq : (q : ℕ) ≠ 0) (hk : (q : ℕ) + k ≤ A + 1) :
    sline (sliceSh (A + 1) b c) (twistLinks (RH.OneBox.flip z (A + 1) b c) U) 0 k (q, r) =
      sline (sliceSh (A + 1) b c) U 0 k (q, r) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    have h1 : twistLinks (RH.OneBox.flip z (A + 1) b c) U (q, r) 0 = U (q, r) 0 := by
      show RH.OneBox.flip z (A + 1) b c (q, r) 0 * U (q, r) 0 = _
      unfold RH.OneBox.flip
      rw [if_neg (fun h => hq h.2), one_mul]
    rw [sline, sline, h1]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rfl
    · have h2 : sliceSh (A + 1) b c 0 (q, r) = (q + 1, r) := Prod.ext (finRotate_apply q) rfl
      have h3 : ((q + 1 : Fin (A + 1)) : ℕ) = q + 1 := Fin.val_add_one_of_lt (Fin.lt_def.2 (by rw [Fin.val_last]; omega))
      rw [h2, ih (q + 1) (by omega) (by omega)]

/-- **The flip multiplies the loop through its plane by `z`.** -/
theorem sline_twist (U : Links N (Fin (A + 1) × Fin b × Fin c)) (r : Fin b × Fin c) :
    sline (sliceSh (A + 1) b c) (twistLinks (RH.OneBox.flip z (A + 1) b c) U) 0 (A + 1) (0, r) =
      z * sline (sliceSh (A + 1) b c) U 0 (A + 1) (0, r) := by
  have h1 : twistLinks (RH.OneBox.flip z (A + 1) b c) U (0, r) 0 = z * U (0, r) 0 := by
    show RH.OneBox.flip z (A + 1) b c (0, r) 0 * U (0, r) 0 = _
    unfold RH.OneBox.flip
    rw [if_pos ⟨rfl, rfl⟩]
  rw [sline, sline, h1, mul_assoc]
  congr 2
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · rfl
  · have h2 : sliceSh (A + 1) b c 0 (0, r) = (1, r) := Prod.ext ((finRotate_apply 0).trans (zero_add 1)) rfl
    have h3 : ((1 : Fin (A + 1)) : ℕ) = 1 := by
      have := Fin.val_add_one_of_lt (i := (0 : Fin (A + 1))) (Fin.lt_def.2 (by rw [Fin.val_last]; exact hA))
      simpa using this
    rw [h2]
    exact sline_twist_off A b c U r A 1 (by omega) (by omega)

end flip

/-! ## The partition function is not exponentially small -/

/-- `Z ≥ m e^{-ηβ}` for every `η > 0`, with `m > 0` not depending on `β`. -/
theorem siteZ_ge {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X) (h1 : plaq N 1 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℝ, 0 < m ∧ ∀ β : ℝ, 0 ≤ β → m * Real.exp (-(η * β)) ≤ siteZ N sh β := by
  have : (sunHaar N).IsOpenPosMeasure := by unfold sunHaar; infer_instance
  set V : Set (X → Fin 4 → SUN N) := {U | act4 sh U < η} with hV
  have hVo : IsOpen V := isOpen_lt (continuous_act4 sh) continuous_const
  have h0 : act4 (N := N) sh (fun _ _ => 1) = 0 := by
    unfold act4 plaq4
    simp [h1]
  have hpos : 0 < (confM N X).real V := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hVo.measure_pos _ ⟨fun _ _ => 1, by rw [hV, Set.mem_ofPred_eq, h0]; exact hη⟩).ne'
      (measure_ne_top _ _)
  refine ⟨_, hpos, fun β hβ => ?_⟩
  have hi : Integrable (fun U => Real.exp (-(β * act4 sh U))) (confM N X) :=
    cintF _ (Real.continuous_exp.comp (continuous_const.mul (continuous_act4 sh)).neg)
  calc (confM N X).real V * Real.exp (-(η * β)) = ∫ _U in V, Real.exp (-(η * β)) ∂confM N X := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ U in V, Real.exp (-(β * act4 sh U)) ∂confM N X := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hVo.measurableSet fun U hU => ?_
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have : act4 sh U < η := hU
        nlinarith [mul_le_mul_of_nonneg_left this.le hβ]
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun U => (Real.exp_pos _).le)

/-! ## The twisted partition function falls short -/

section main

variable {N : ℕ} {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ}

/-- **The flux twist loses a fixed share of the partition function at weak coupling.** -/
theorem twisted_le (hv : Unit' v) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1)
    (hodd : ∀ g, 1 - plaq N (z * g) = -(1 - plaq N g)) (k m b c : ℕ) (hb : 0 < b) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, (boxTwist N hz hz2 β (m + m + 2) b c).tw (k + 2) ≤
      (1 - 1 / Fintype.card ι + ε) * boxZ N β (k + 2) (m + m + 2) b c := by
  set A := m + m + 1 with hA
  let r : Fin b × Fin c := (⟨0, hb⟩, ⟨0, hc⟩)
  have hd : 0 < (Fintype.card ι : ℝ) := by
    have h := hv.self 1
    rcases isEmpty_or_nonempty ι with he | he
    · simp at h
    · exact_mod_cast Fintype.card_pos
  have hfc : Continuous fun g : SUN N => 1 - plaq N g := continuous_const.sub (continuous_plaq N)
  have hf1 : ∀ g : SUN N, (1 - plaq N g) ^ 2 ≤ 1 := fun g => by
    nlinarith [plaq_nonneg N g, RH.OneBox.plaq_le_two N g]
  set q : ℝ := 2 * ((A + 1 : ℕ) : ℝ) ^ 2 with hq
  have hq0 : 0 < q := by positivity
  set η := ε / (q * (k + 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨M, hM, hZ⟩ := siteZ_ge (N := N) (boxSh (k + 2) (A + 1) b c) hv.one hη0
  have hlim : Tendsto (fun β : ℝ => M⁻¹ * Real.exp (-(η * β))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη0)).const_mul M⁻¹
    simpa [Function.comp_def] using this
  filter_upwards [eventually_ge_atTop 0, hlim.eventually (gt_mem_nhds (half_pos hε))] with β hβ hs
  have : NeZero (k + 2) := ⟨by omega⟩
  have hZe := boxZ_eq_trZ N β (k + 2) (A + 1) b c
  have hZ0 : 0 < boxZ N β (k + 2) (A + 1) b c := siteZ_pos _ β
  have hmom : 1 / (Fintype.card ι : ℝ) * trZ (linkHaar N (Fin (A + 1) × Fin b × Fin c))
      (siteKernel N (sliceSh (A + 1) b c) β) (k + 2) ≤
      ∫ x, (1 - plaq N (sline (sliceSh (A + 1) b c) x 0 (A + 1) (0, r))) ^ 2 *
        iter (linkHaar N _) (siteKernel N (sliceSh (A + 1) b c) β) (k + 1) (x, x) ∂linkHaar N _ := by
    rw [← loop_moment_slice (f := fun g => 1 - plaq N g) β hfc (k + 1) (A + 1) b c (0, r), ← hZe, div_mul_eq_mul_div,
      one_mul, div_le_iff₀ hd, mul_comm]
    exact loop_moment_ge β hv.cont hv.self (fun g h => hv.inner g h) hfc (k + 2) m b c 0 _ _
  have key := tw_le_of_charge (boxTwist N hz hz2 β (A + 1) b c) (siteKernel_symm _ β) (fun p => (siteKernel_pos β p).le)
    (siteKernel_nonneg _ hβ) (f := fun x => 1 - plaq N (sline (sliceSh (A + 1) b c) x 0 (A + 1) (0, r)))
    (hfc.comp (continuous_sline _ _ _ _)) (fun x => hf1 _) (fun x => by
      show 1 - plaq N (sline (sliceSh (A + 1) b c) (twistLinks (RH.OneBox.flip z (A + 1) b c) x) 0 (A + 1) (0, r)) = _
      rw [sline_twist, hodd]) (div_nonneg hβ hq0.le)
    (siteKernel_le_loop _ hv hβ 0 (Nat.succ_pos A) (closed_rotate A b c r)) k hmom (half_pos hε)
  rw [← hZe] at key
  have h1 : Real.exp (-(4 * (β / q) * (ε / 2) / (k + 2))) ≤ ε / 2 * boxZ N β (k + 2) (A + 1) b c := by
    have e : 4 * (β / q) * (ε / 2) / (k + 2) = η * β + η * β := by rw [hη]; field_simp; ring
    have h2 := hZ β hβ
    rw [e, neg_add, Real.exp_add]
    have h3 : Real.exp (-(η * β)) ≤ ε / 2 * M := by
      rw [inv_mul_lt_iff₀ hM] at hs; linarith
    calc _ ≤ ε / 2 * M * Real.exp (-(η * β)) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = ε / 2 * (M * Real.exp (-(η * β))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  show (boxTwist N hz hz2 β (A + 1) b c).tw (k + 2) ≤ _ * boxZ N β (k + 2) (A + 1) b c
  linarith

/-- **The electric flux of a fixed box keeps the weight `1/(2d)` at weak coupling.** -/
theorem fluxFrac_ge (hv : Unit' v) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1)
    (hodd : ∀ g, 1 - plaq N (z * g) = -(1 - plaq N g)) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, 1 / (2 * Fintype.card ι) - ε ≤ fluxFrac N hz hz2 β L₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL₀
  have : NeZero (k + 2) := ⟨by omega⟩
  have e : 2 * (k + 2) = (k + 1) + (k + 1) + 2 := by ring
  filter_upwards [twisted_le hv hz hz2 hodd k (k + 1) (2 * (k + 2)) (2 * (k + 2)) (by omega) (by omega)
    (mul_pos two_pos hε)] with β h
  rw [← e] at h
  have hZ0 : 0 < boxZ N β (k + 2) (2 * (k + 2)) (2 * (k + 2)) (2 * (k + 2)) := siteZ_pos _ β
  have h1 := (boxTwist N hz hz2 β (2 * (k + 2)) (2 * (k + 2)) (2 * (k + 2))).sec_eq (s := -1) (by norm_num) (k + 2)
  rw [← boxZ_eq_trZ] at h1
  unfold fluxFrac fluxZ
  rw [h1, le_div_iff₀ hZ0]
  have e2 : 1 / (2 * (Fintype.card ι : ℝ)) = 1 / Fintype.card ι / 2 := by rw [div_div, mul_comm]
  rw [e2]
  linarith

end main

/-! ## `SU(2)` -/

/-- The four real coordinates of an element of `SU(2)`. -/
def quat : Fin 4 → SUN 2 → ℝ :=
  ![fun g => ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re, fun g => ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im,
    fun g => ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re, fun g => ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im]

theorem plaq_one_two : plaq 2 1 = 0 := by simp [plaq]

theorem unit_quat : Unit' quat where
  cont j := by
    have h : ∀ a b, Continuous fun g : SUN 2 => (g : Matrix (Fin 2) (Fin 2) ℂ) a b := fun a b =>
      continuous_subtype_val.matrix_elem a b
    fin_cases j
    · exact Complex.continuous_re.comp (h 0 0)
    · exact Complex.continuous_im.comp (h 0 0)
    · exact Complex.continuous_re.comp (h 1 0)
    · exact Complex.continuous_im.comp (h 1 0)
  inner g h := by
    have h1 : 1 - plaq 2 (g⁻¹ * h) = (Matrix.trace ((h * g⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 := by
      rw [plaq_mul_comm]; unfold plaq; push_cast; ring
    obtain ⟨a, b, hg, -⟩ := YMIRBasin.ConcreteHaar.exists_explicit_form g
    obtain ⟨a', b', hh, -⟩ := YMIRBasin.ConcreteHaar.exists_explicit_form h
    rw [h1, RH.TransferOperator.re_trace_mul_inv]
    have g0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a := by rw [hg]; rfl
    have g1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = b := by rw [hg]; rfl
    have h0 : (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a' := by rw [hh]; rfl
    have h2 : (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = b' := by rw [hh]; rfl
    have eR : ∑ j, quat j g * quat j h = a.re * a'.re + a.im * a'.im + b.re * b'.re + b.im * b'.im := by
      rw [← g0, ← g1, ← h0, ← h2, Fin.sum_univ_four]; rfl
    rw [eR]
    simp only [Fin.sum_univ_two, hg, hh]
    simp
    ring
  one := plaq_one_two

theorem negOne_odd (g : SUN 2) : 1 - plaq 2 (negOne * g) = -(1 - plaq 2 g) := by
  have h : ((negOne * g : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -(g : Matrix (Fin 2) (Fin 2) ℂ) := by
    show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * g = _
    rw [neg_one_mul]
  unfold plaq
  rw [h, Matrix.trace_neg, Complex.neg_re]
  ring

/-- **`SU(2)`: the electric flux of a fixed box does not vanish at weak coupling.** -/
theorem fluxFrac_two_ge {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, 1 / 8 - ε ≤ fluxFrac 2 negOne_central negOne_sq β L₀ := by
  filter_upwards [fluxFrac_ge unit_quat negOne_central negOne_sq negOne_odd hL₀ hε] with β h
  have e : 1 / (2 * (Fintype.card (Fin 4) : ℝ)) = 1 / 8 := by norm_num
  rwa [e] at h

/-- **`SU(2)`: the defect of a fixed box stays at least `1/8 - ε` at weak coupling.** -/
theorem boxDefect_two_ge {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, 1 / 8 - ε ≤ boxDefect 2 β L₀ := by
  filter_upwards [fluxFrac_two_ge hL₀ hε, eventually_ge_atTop 0] with β h hβ
  exact h.trans (fluxFrac_le_boxDefect hβ hL₀)

/-- **No fixed box meets the one-box criterion at weak coupling.** -/
theorem fixed_box_fails {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : ∀ᶠ β : ℝ in atTop, 1 / 80 < boxDefect 2 β L₀ := by
  filter_upwards [boxDefect_two_ge hL₀ (ε := 1 / 16) (by norm_num)] with β h
  linarith

/-- **The box of `SmallBox 2 β` must grow without bound as `β → ∞`.** -/
theorem smallBox_side_unbounded (B : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ L₀ : ℕ, 2 ≤ L₀ → boxDefect 2 β L₀ < 1 / 80 → B < L₀ := by
  have h : ∀ᶠ β : ℝ in atTop, ∀ L₀ ∈ Finset.Icc 2 B, 1 / 80 < boxDefect 2 β L₀ :=
    (Filter.eventually_all_finset _).2 fun L₀ hL => fixed_box_fails (Finset.mem_Icc.1 hL).1
  filter_upwards [h] with β hβ L₀ h2 hs
  by_contra hB
  exact absurd (hβ L₀ (Finset.mem_Icc.2 ⟨h2, not_lt.1 hB⟩)) (not_lt.2 hs.le)

end RH.YmChainJoins

#print axioms RH.YmChainJoins.twisted_le
#print axioms RH.YmChainJoins.fluxFrac_two_ge
#print axioms RH.YmChainJoins.boxDefect_two_ge
#print axioms RH.YmChainJoins.fixed_box_fails
#print axioms RH.YmChainJoins.smallBox_side_unbounded
