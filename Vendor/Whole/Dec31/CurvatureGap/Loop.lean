import Vendor.Whole.Dec31.CurvatureGap.TimeChain
import Vendor.Whole.Dec23.TransferOperator.LatticeTrace
import Vendor.Whole.Dec25.ToricCode.SheetBridge

/-!
# The Wilson loop falls with its area, for every `SU(N)` with `β < N²/24`

**Whose is what.** The area law for `SU(N)` at `β < N²/24` is the theorem of Cao, Nissim and Sheffield (arXiv:2509.04688, Theorem 1.6, the
threshold `1/(8(d − 1))` in their normalisation), from the reduction of Durhuus and Fröhlich and the curvature condition of Shen, Zhu and Zhu.
Here it is proved in Lean, by the discrete walk of `Walk.lean`, with explicit constants. The tree had `RH.ToricCode.wilson_area_strong_su`, for
`1152 (1 − e^{−2β}) ≤ 1`.

Hold the space links of the four-dimensional torus. The layers of time links between the slices are then independent, and a loop with its long
sides in time is a product over the layers of the pair of links it crosses there. Integrate the layers one at a time, from the last
back to the first: each multiplies what stands between the two columns by a matrix of norm at most `4√N/(|1 − ζ| s^R)` (`pair_bound`).

* `layers_loop`: the loop in the field of the space links. `wilson_loop_le`: on the torus,
  **`|⟨Re Tr W(R × T)/N⟩| ≤ (N^{3/2}/s^R)^T`** for every `s ≥ 1` with `4β (s + 5) < N²`, every side `L ≥ 2`, `2R ≤ L`, `T ≤ L`.
* **`wilson_loop_area`**: with `s = N²/(4β) − 5`, for `0 < β < N²/24`. So the string tension is at least `log (N²/(4β) − 5)`, the same bound in every
  box; to leading order it is `log (2N²/β)` for `N ≥ 3`. With the factor `N^{3/2}` the bound says something once `R > (3/2) log N/log s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Matrix RH.SpectralWeight RH.HurwitzGauge RH.TransferOperator Function
open scoped Matrix.Norms.Frobenius

variable {N L : ℕ} [NeZero L] (ω : PlaqWeight N)

theorem continuous_ip {X : Type*} [TopologicalSpace X] {F G : X → Mat N} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun x => ip (F x) (G x) := by
  unfold ip
  exact Complex.continuous_re.comp ((hF.mul hG.matrix_conjTranspose).matrix_trace)

/-! ## The layers -/

/-- The weight of all the layers in the field of the space links. -/
def layers (V : ZMod L → SliceConfig N L) (W : ZMod L → SliceGauge N L) : ℝ := ∏ t, chainW ω (V t) (V (t + 1)) (W t)

theorem continuous_layers (V : ZMod L → SliceConfig N L) : Continuous (layers ω V) := by
  unfold layers
  exact continuous_finsetProd _ fun t _ => (continuous_chainW ω _ _).comp (continuous_apply t)

theorem layers_pos (V : ZMod L → SliceConfig N L) (W : ZMod L → SliceGauge N L) : 0 < layers ω V W :=
  Finset.prod_pos fun _ _ => chainW_pos ω _ _ _

/-- The product of the time links over `x`, from the time `t`. -/
def col (t : ZMod L) (x : SliceSite L) (W : ZMod L → SliceGauge N L) : ℕ → SUN N
  | 0 => 1
  | k + 1 => col t x W k * W (t + (k : ZMod L)) x

theorem continuous_col (t : ZMod L) (x : SliceSite L) (k : ℕ) : Continuous fun W : ZMod L → SliceGauge N L => col t x W k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul ((continuous_apply x).comp (continuous_apply _))

theorem col_update (t : ZMod L) (x : SliceSite L) (W : ZMod L → SliceGauge N L) (w : SliceGauge N L) {T : ℕ} (hT : T < L) :
    ∀ k ≤ T, col t x (update W (t + (T : ZMod L)) w) k = col t x W k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hne : t + (k : ZMod L) ≠ t + (T : ZMod L) := fun h => by
      have h1 : (k : ZMod L) = (T : ZMod L) := add_left_cancel h
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hT] at h2
      omega
    show col t x _ k * update W _ w _ x = col t x W k * W _ x
    rw [ih (by omega), update_of_ne hne]

theorem layers_update (V : ZMod L → SliceConfig N L) (c : ZMod L) (W : ZMod L → SliceGauge N L) (w : SliceGauge N L) :
    layers ω V (update W c w) = chainW ω (V c) (V (c + 1)) w * ∏ t ∈ Finset.univ.erase c, chainW ω (V t) (V (t + 1)) (W t) := by
  have h1 := Finset.mul_prod_erase Finset.univ (fun t => chainW ω (V t) (V (t + 1)) (update W c w t)) (Finset.mem_univ c)
  have h2 : ∏ t ∈ Finset.univ.erase c, chainW ω (V t) (V (t + 1)) (update W c w t) =
      ∏ t ∈ Finset.univ.erase c, chainW ω (V t) (V (t + 1)) (W t) :=
    Finset.prod_congr rfl fun t ht => by rw [update_of_ne (Finset.ne_of_mem_erase ht)]
  have h3 : update W c w c = w := update_self c w W
  calc layers ω V (update W c w) = _ := h1.symm
    _ = _ := by rw [h2, h3]

/-- One layer integrated, the others held. -/
theorem integral_layer (V : ZMod L → SliceConfig N L) (c : ZMod L) {K : SliceGauge N L → (ZMod L → SliceGauge N L) → ℝ}
    (hK : Continuous fun W : ZMod L → SliceGauge N L => K (W c) W) (hfree : ∀ w W w', K w (update W c w') = K w W) :
    ∫ W, K (W c) W * layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) =
      ∫ W, (∫ w, K w W * chainW ω (V c) (V (c + 1)) w ∂gaugeHaar N L) * ∏ t ∈ Finset.univ.erase c, chainW ω (V t) (V (t + 1)) (W t)
        ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) := by
  have hc : Continuous fun W : ZMod L → SliceGauge N L => K (W c) W * layers ω V W := hK.mul (continuous_layers ω V)
  rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : ZMod L => gaugeHaar N L) _ (integrable_cont _ hc) c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  beta_reduce
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show K (update W c w c) (update W c w) * layers ω V (update W c w) = _
  rw [layers_update, hfree, update_self]; ring

variable {ω}

/-- The bound of one layer for the columns `p`, `q`. -/
def LayerBd (ω : PlaqWeight N) (p q : SliceSite L) (ε : ℝ) : Prop :=
  ∀ (U V : SliceConfig N L) (B D : Mat N), |∫ W, ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W ∂gaugeHaar N L| ≤
    ε * ‖B‖ * ‖D‖ * ∫ W, chainW ω U V W ∂gaugeHaar N L

/-- What one layer does to the matrix between the two columns. -/
theorem layer_matrix (U V : SliceConfig N L) (p q : SliceSite L) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ B D : Mat N, |∫ W, ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W ∂gaugeHaar N L| ≤
      ε * ‖B‖ * ‖D‖ * ∫ W, chainW ω U V W ∂gaugeHaar N L) (B : Mat N) :
    ∃ M : Mat N, ‖M‖ ≤ ε * ‖B‖ ∧ ∀ D : Mat N, ∫ W, ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W ∂gaugeHaar N L =
      ∫ W, ip M D * chainW ω U V W ∂gaugeHaar N L := by
  have cρ := continuous_chainW ω U V
  have hZ : 0 < ∫ W, chainW ω U V W ∂gaugeHaar N L := int_pos _ cρ (chainW_pos ω U V)
  have c1 : ∀ D : Mat N, Continuous fun W : SliceGauge N L => ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W := fun D =>
    (continuous_columns p q B D).mul cρ
  have hl : Lin (fun D => (∫ W, ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W ∂gaugeHaar N L) /
      ∫ W, chainW ω U V W ∂gaugeHaar N L) (ε * ‖B‖) :=
    { add := fun D E => by
        have e : ∀ W : SliceGauge N L, ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) (D + E) * chainW ω U V W =
            ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W + ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) E * chainW ω U V W :=
          fun W => by rw [ip_add_right, add_mul]
        simp only [e]
        rw [integral_add (integrable_cont _ (c1 D)) (integrable_cont _ (c1 E)), add_div]
      smul := fun r D => by
        have e : ∀ W : SliceGauge N L, ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) (r • D) * chainW ω U V W =
            r * (ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W) := fun W => by rw [ip_smul_right, mul_assoc]
        simp only [e]
        rw [integral_const_mul, mul_div_assoc]
      bd := fun D => by
        rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]; exact hb B D }
  obtain ⟨M, hM, hMn⟩ := exists_riesz (by positivity) hl
  refine ⟨M, hMn, fun D => ?_⟩
  rw [integral_const_mul, ← hM D]
  exact (div_mul_cancel₀ _ hZ.ne').symm

/-- **The loop in the field of the space links.** -/
theorem layers_loop (V : ZMod L → SliceConfig N L) (t : ZMod L) (p q : SliceSite L) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : LayerBd ω p q ε) (S : Mat N) :
    ∀ T ≤ L, ∀ B : Mat N,
      |∫ W, ip (S * (col t q W T : Mat N) * B * (col t p W T : Mat N)ᴴ) 1 * layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L)| ≤
        ε ^ T * (‖S‖ * ‖B‖) * ∫ W, layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) := by
  have hZ : 0 < ∫ W, layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) := int_pos _ (continuous_layers ω V) (layers_pos ω V)
  intro T
  induction T with
  | zero =>
    intro _ B
    have e : ∀ W : ZMod L → SliceGauge N L, ip (S * (col t q W 0 : Mat N) * B * (col t p W 0 : Mat N)ᴴ) 1 * layers ω V W =
        ip S Bᴴ * layers ω V W := fun W => by
      have h1 : ((col t q W 0 : SUN N) : Mat N) = 1 := rfl
      have h2 : ((col t p W 0 : SUN N) : Mat N) = 1 := rfl
      rw [h1, h2]; unfold ip; simp
    simp only [e]
    rw [integral_const_mul, abs_mul, abs_of_pos hZ, pow_zero, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ hZ.le
    have := abs_ip_le S Bᴴ
    rwa [frobenius_norm_conjTranspose] at this
  | succ T ih =>
    intro hT B
    set c : ZMod L := t + (T : ZMod L) with hc
    obtain ⟨M, hMn, hM⟩ := layer_matrix (ω := ω) (V c) (V (c + 1)) p q hε (hb _ _) B
    -- what the other layers put around the pair
    let D : (ZMod L → SliceGauge N L) → Mat N := fun W => (col t q W T : Mat N)ᴴ * Sᴴ * (col t p W T : Mat N)
    have hDfree : ∀ (W : ZMod L → SliceGauge N L) (w : SliceGauge N L), D (update W c w) = D W := fun W w => by
      show ((col t q (update W c w) T : SUN N) : Mat N)ᴴ * Sᴴ * ((col t p (update W c w) T : SUN N) : Mat N) = _
      rw [hc, col_update t q W w (by omega) T le_rfl, col_update t p W w (by omega) T le_rfl]
    have hDc : Continuous D :=
      (((continuous_subtype_val.comp (continuous_col t q T)).matrix_conjTranspose).mul continuous_const).mul
        (continuous_subtype_val.comp (continuous_col t p T))
    have cq : Continuous fun W : ZMod L → SliceGauge N L => ((W c q : SUN N) : Mat N) :=
      continuous_subtype_val.comp ((continuous_apply q).comp (continuous_apply c))
    have cp : Continuous fun W : ZMod L → SliceGauge N L => ((W c p : SUN N) : Mat N) :=
      continuous_subtype_val.comp ((continuous_apply p).comp (continuous_apply c))
    have turn : ∀ (P Y Q : Mat N), ip (S * P * Y * Qᴴ) 1 = ip Y (Pᴴ * Sᴴ * Q) := fun P Y Q => by
      unfold ip
      rw [conjTranspose_one, mul_one, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
        show S * P * Y * Qᴴ = (S * P) * (Y * Qᴴ) by noncomm_ring, trace_mul_comm]
      congr 2; noncomm_ring
    have e1 : ∀ W : ZMod L → SliceGauge N L, ip (S * (col t q W (T + 1) : Mat N) * B * (col t p W (T + 1) : Mat N)ᴴ) 1 =
        ip ((W c q : Mat N) * B * (W c p : Mat N)ᴴ) (D W) := fun W => by
      have h1 : ((col t q W (T + 1) : SUN N) : Mat N) = (col t q W T : Mat N) * (W c q : Mat N) := rfl
      have h2 : ((col t p W (T + 1) : SUN N) : Mat N) = (col t p W T : Mat N) * (W c p : Mat N) := rfl
      rw [h1, h2, conjTranspose_mul, ← turn]
      congr 1; noncomm_ring
    have e2 : ∀ W : ZMod L → SliceGauge N L, ip (S * (col t q W T : Mat N) * M * (col t p W T : Mat N)ᴴ) 1 = ip M (D W) := fun W =>
      turn _ _ _
    have h1 := integral_layer ω V c (K := fun w W => ip ((w q : Mat N) * B * (w p : Mat N)ᴴ) (D W))
      (continuous_ip ((cq.mul continuous_const).mul cp.matrix_conjTranspose) hDc) fun w W w' => by rw [hDfree]
    have h2 := integral_layer ω V c (K := fun _ W => ip M (D W)) (continuous_ip continuous_const hDc) fun w W w' => by rw [hDfree]
    have key : ∫ W, ip (S * (col t q W (T + 1) : Mat N) * B * (col t p W (T + 1) : Mat N)ᴴ) 1 * layers ω V W
          ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) =
        ∫ W, ip (S * (col t q W T : Mat N) * M * (col t p W T : Mat N)ᴴ) 1 * layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) := by
      simp only [e1, e2]
      rw [h1, h2]
      simp only [hM]
    rw [key]
    refine (ih (by omega) M).trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    rw [pow_succ]
    have h3 := mul_le_mul_of_nonneg_left hMn (by positivity : 0 ≤ ε ^ T * ‖S‖)
    linarith

/-! ## The torus -/

theorem chainW_wilson {β : ℝ} (hβ : 0 ≤ β) (U V : SliceConfig N L) (W : SliceGauge N L) :
    chainW (wilson N hβ) U V W = Real.exp (-(β * timeAction U W V)) := by
  rw [← timeW_eq_chainW]
  show ∏ x : SliceSite L, ∏ i : Fin 3, Real.exp (-(β * plaq N (timePlaquette U W V x i))) = _
  simp only [← Real.exp_sum]
  unfold timeAction
  simp only [Finset.mul_sum, Finset.sum_neg_distrib]

/-- The weight of the space links alone. -/
def spaceW (β : ℝ) (V : ZMod L → SliceConfig N L) : ℝ := ∏ t, Real.exp (-(β * sliceAction (V t)))

theorem weight_split {β : ℝ} (hβ : 0 ≤ β) (U : LatticeConfig N L) :
    Real.exp (-wilsonAction N L β U) = spaceW β (slices N L U).2 * layers (wilson N hβ) (slices N L U).2 (slices N L U).1 := by
  unfold spaceW layers
  simp only [chainW_wilson]
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, wilsonAction_slices]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, mul_add]
  ring

/-- The product of the space links of a slice from `x` in the direction `i`. -/
def rowS (V : SliceConfig N L) (x : SliceSite L) (i : Fin 3) : ℕ → SUN N
  | 0 => 1
  | k + 1 => rowS V x i k * V (x + Pi.single i (k : ZMod L)) i

theorem continuous_rowS (x : SliceSite L) (i : Fin 3) (k : ℕ) : Continuous fun V : SliceConfig N L => rowS V x i k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul ((continuous_apply i).comp (continuous_apply _))

theorem cons_add_time (t : ZMod L) (x : SliceSite L) (k : ZMod L) :
    (Fin.cons t x : LatticeSite L) + Pi.single 0 k = Fin.cons (t + k) x := by
  funext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp
  · simp [Fin.succ_ne_zero]

theorem cons_add_space (t : ZMod L) (x : SliceSite L) (i : Fin 3) (k : ZMod L) :
    (Fin.cons t x : LatticeSite L) + Pi.single i.succ k = Fin.cons t (x + Pi.single i k) := by
  funext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp [(Fin.succ_ne_zero i).symm]
  · simp [Pi.single_apply]

theorem rowHol_time (U : LatticeConfig N L) (t : ZMod L) (x : SliceSite L) (k : ℕ) :
    RH.ToricCode.rowHol U (Fin.cons t x) 0 k = col t x (slices N L U).1 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show RH.ToricCode.rowHol U (Fin.cons t x) 0 k * U (Fin.cons t x + Pi.single 0 (k : ZMod L)) 0 = _
    rw [ih, cons_add_time]; rfl

theorem rowHol_space (U : LatticeConfig N L) (t : ZMod L) (x : SliceSite L) (i : Fin 3) (k : ℕ) :
    RH.ToricCode.rowHol U (Fin.cons t x) i.succ k = rowS ((slices N L U).2 t) x i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show RH.ToricCode.rowHol U (Fin.cons t x) i.succ k * U (Fin.cons t x + Pi.single i.succ (k : ZMod L)) i.succ = _
    rw [ih, cons_add_space]; rfl

/-- The site `R` steps from `x` in the direction `i`. -/
def colR (x : SliceSite L) (i : Fin 3) (R : ℕ) : SliceSite L := x + Pi.single i (R : ZMod L)

/-- The loop in slices. -/
theorem loop_slices (U : LatticeConfig N L) (t : ZMod L) (x : SliceSite L) (i : Fin 3) (R T : ℕ) :
    ((RH.ToricCode.rectHol U (Fin.cons t x) i.succ 0 R T : SUN N) : Mat N).trace.re =
      ip ((rowS ((slices N L U).2 t) x i R : Mat N) * (col t (colR x i R) (slices N L U).1 T : Mat N) *
        (rowS ((slices N L U).2 (t + (T : ZMod L))) x i R : Mat N)ᴴ * (col t x (slices N L U).1 T : Mat N)ᴴ) 1 := by
  unfold RH.ToricCode.rectHol
  rw [cons_add_space, cons_add_time, rowHol_time, rowHol_time, rowHol_space, rowHol_space]
  unfold ip
  rw [conjTranspose_one, mul_one]
  rfl

/-- A bound for each value of the second variable is a bound for the pair. -/
theorem product_bound {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (μ₁ : Measure X)
    [IsProbabilityMeasure μ₁] (μ₂ : Measure Y) [IsProbabilityMeasure μ₂] {G P : X × Y → ℝ} (hG : Continuous G) (hP : Continuous P) {C : ℝ}
    (h : ∀ y, |∫ x, G (x, y) * P (x, y) ∂μ₁| ≤ C * ∫ x, P (x, y) ∂μ₁) :
    |∫ a, G a * P a ∂(μ₁.prod μ₂)| ≤ C * ∫ a, P a ∂(μ₁.prod μ₂) := by
  have hGP : Continuous fun a => G a * P a := hG.mul hP
  have h3 : ∫ a, G a * P a ∂(μ₁.prod μ₂) = ∫ y, ∫ x, G (x, y) * P (x, y) ∂μ₁ ∂μ₂ := integral_prod_symm _ (integrable_cont _ hGP)
  have h4 : ∫ a, P a ∂(μ₁.prod μ₂) = ∫ y, ∫ x, P (x, y) ∂μ₁ ∂μ₂ := integral_prod_symm _ (integrable_cont _ hP)
  have cI : Continuous fun y => ∫ x, P (x, y) ∂μ₁ := by
    have := continuous_parametric_integral_of_continuous (μ := μ₁) (f := fun y x => P (x, y)) (hP.comp continuous_swap) isCompact_univ
    simpa using this
  rw [h3, h4, ← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_cont _ (continuous_const.mul cI)) (Filter.Eventually.of_forall h))

/-- The loop, read from the time links and the space links. -/
def loopG (t : ZMod L) (x : SliceSite L) (i : Fin 3) (R T : ℕ) (a : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L)) : ℝ :=
  ip ((rowS (a.2 t) x i R : Mat N) * (col t (colR x i R) a.1 T : Mat N) *
    (rowS (a.2 (t + (T : ZMod L))) x i R : Mat N)ᴴ * (col t x a.1 T : Mat N)ᴴ) 1

/-- The whole weight. -/
def fullW {β : ℝ} (hβ : 0 ≤ β) (a : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L)) : ℝ :=
  spaceW β a.2 * layers (wilson N hβ) a.2 a.1

theorem continuous_loopG (t : ZMod L) (x : SliceSite L) (i : Fin 3) (R T : ℕ) : Continuous (loopG (N := N) t x i R T) := by
  have a1 : ∀ r : ZMod L, Continuous fun a : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) => ((rowS (a.2 r) x i R : SUN N) : Mat N) :=
    fun r => continuous_subtype_val.comp ((continuous_rowS x i R).comp ((continuous_apply r).comp continuous_snd))
  have a3 : ∀ y : SliceSite L, Continuous fun a : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) =>
      ((col t y a.1 T : SUN N) : Mat N) := fun y => continuous_subtype_val.comp ((continuous_col t y T).comp continuous_fst)
  exact continuous_ip ((((a1 _).mul (a3 _)).mul (a1 _).matrix_conjTranspose).mul (a3 _).matrix_conjTranspose) continuous_const

theorem continuous_fullW {β : ℝ} (hβ : 0 ≤ β) : Continuous (fullW (N := N) (L := L) hβ) := by
  have cS : Continuous (spaceW (N := N) (L := L) β) := continuous_finsetProd _ fun t _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_sliceAction.comp (continuous_apply t))).neg
  refine (cS.comp continuous_snd).mul ?_
  unfold layers
  simp only [chainW_wilson]
  refine continuous_finsetProd _ fun t _ => Real.continuous_exp.comp (continuous_const.mul ?_).neg
  exact continuous_timeAction.comp
    (f := fun a : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) => ((a.2 t, a.2 (t + 1)), a.1 t)) (by fun_prop)

theorem spaceW_pos (β : ℝ) (V : ZMod L → SliceConfig N L) : 0 < spaceW β V := Finset.prod_pos fun _ _ => Real.exp_pos _

theorem loop_scaled {ω : PlaqWeight N} (V : ZMod L → SliceConfig N L) (t : ZMod L) (x : SliceSite L) (i : Fin 3) (R T : ℕ) {ε c : ℝ}
    (hc : 0 < c)
    (h : |∫ W, loopG t x i R T (W, V) * layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L)| ≤
      ε ^ T * N * ∫ W, layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L)) :
    |∫ W, loopG t x i R T (W, V) * (c * layers ω V W) ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L)| ≤
      ε ^ T * N * ∫ W, c * layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) := by
  have e1 : ∀ W, loopG t x i R T (W, V) * (c * layers ω V W) = c * (loopG t x i R T (W, V) * layers ω V W) := fun W => by ring
  simp only [e1]
  rw [integral_const_mul, integral_const_mul, abs_mul, abs_of_pos hc]
  have h1 := mul_le_mul_of_nonneg_left h hc.le
  linarith

/-- The loop with the space links held. -/
theorem field_loop {ω : PlaqWeight N} (t : ZMod L) (x : SliceSite L) (i : Fin 3) (R : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : LayerBd ω x (colR x i R) ε) {T : ℕ} (hT : T ≤ L) (V : ZMod L → SliceConfig N L) :
    |∫ W, loopG t x i R T (W, V) * layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L)| ≤
      ε ^ T * N * ∫ W, layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) := by
  have h1 := layers_loop (ω := ω) V t x (colR x i R) hε hb (rowS (V t) x i R : Mat N) T hT
  have h2 := h1 ((rowS (V (t + (T : ZMod L))) x i R : Mat N)ᴴ)
  have hn : ‖((rowS (V t) x i R : SUN N) : Mat N)‖ * ‖((rowS (V (t + (T : ZMod L))) x i R : SUN N) : Mat N)ᴴ‖ = N := by
    rw [frobenius_norm_conjTranspose, norm_coe, norm_coe, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  have h3 := h2.trans (le_of_eq (congrArg (fun r => ε ^ T * r * ∫ W, layers ω V W ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L)) hn))
  exact h3

theorem torus_num {β : ℝ} (hβ : 0 ≤ β) (t : ZMod L) (x : SliceSite L) (i : Fin 3) (R T : ℕ) :
    ∫ U, ((RH.ToricCode.rectHol U (Fin.cons t x) i.succ 0 R T : SUN N) : Mat N).trace.re * Real.exp (-wilsonAction N L β U) ∂latticeHaar N L =
      ∫ a, loopG t x i R T a * fullW hβ a ∂((Measure.pi fun _ : ZMod L => gaugeHaar N L).prod (Measure.pi fun _ : ZMod L => sliceHaar N L)) := by
  rw [← (measurePreserving_slices N L).integral_comp' (f := slices N L)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg₂ (· * ·) (loop_slices U t x i R T) (weight_split hβ U))

theorem torus_den {β : ℝ} (hβ : 0 ≤ β) : wilsonPartitionFunction N L β =
    ∫ a, fullW hβ a ∂((Measure.pi fun _ : ZMod L => gaugeHaar N L).prod (Measure.pi fun _ : ZMod L => sliceHaar N L)) := by
  rw [← (measurePreserving_slices N L).integral_comp' (f := slices N L)]
  unfold wilsonPartitionFunction
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => weight_split hβ U)

/-- **The mean of the loop on the torus**, from the bound of one layer. -/
theorem torus_loop {β : ℝ} (hβ : 0 ≤ β) (t : ZMod L) (x : SliceSite L) (i : Fin 3) (R : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : LayerBd (wilson N hβ) x (colR x i R) ε) {T : ℕ} (hT : T ≤ L) :
    |wilsonExpectation N L β fun U => ((RH.ToricCode.rectHol U (Fin.cons t x) i.succ 0 R T : SUN N) : Mat N).trace.re| ≤ ε ^ T * N := by
  have hZ := wilsonPartitionFunction_pos N L β
  unfold wilsonExpectation
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, torus_num hβ, torus_den hβ]
  exact product_bound _ _ (continuous_loopG t x i R T) (continuous_fullW hβ) fun V =>
    loop_scaled V t x i R T (spaceW_pos β V) (field_loop t x i R hε hb hT V)

/-! ## The centre of `SU(N)` -/

/-- A central element at the distance at least `4/N` from one. -/
theorem exists_centre (hN : 2 ≤ N) : ∃ (ζ : SUN N) (c : ℂ), (ζ : Mat N) = c • (1 : Mat N) ∧ 4 / (N : ℝ) ≤ ‖1 - star c‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set θ : ℝ := 2 * Real.pi / N with hθ
  set c : ℂ := Complex.exp (Complex.I * θ) with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hss : c * star c = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; norm_num
  have hpow : c ^ N = 1 := by
    rw [hc, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨1, ?_⟩
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [hθ]; push_cast; field_simp
  have hmem : c • (1 : Mat N) ∈ specialUnitaryGroup (Fin N) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, one_mul, hss, one_smul]
    · rw [det_smul, det_one, mul_one, Fintype.card_fin, hpow]
  refine ⟨⟨_, hmem⟩, c, rfl, ?_⟩
  have h1 : ‖1 - star c‖ = ‖2 * Real.sin (θ / 2)‖ := by
    rw [← Complex.norm_exp_I_mul_ofReal_sub_one, ← hc, ← norm_star (1 - star c), star_sub, star_star, star_one, norm_sub_rev]
  have h2 : θ / 2 = Real.pi / N := by rw [hθ]; ring
  have h3 : 2 / (N : ℝ) ≤ Real.sin (θ / 2) := by
    have h4 := Real.mul_le_sin (x := θ / 2) (by rw [h2]; positivity)
      (by rw [h2]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hN2)
    refine le_trans (le_of_eq ?_) h4
    rw [h2]; field_simp
  rw [h1, Real.norm_of_nonneg (by have : 0 ≤ 2 / (N : ℝ) := by positivity
                                  linarith)]
  have : 4 / (N : ℝ) = 2 * (2 / N) := by ring
  linarith

/-! ## The area law -/

theorem chain_range (hN : 1 ≤ N) {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (h : 4 * β * (s + 5) < (N : ℝ) ^ 2) :
    6 * (β / N) < N / 2 ∧ β / N / (N / 2 - 6 * (β / N)) * (4 + 2 * s) < 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : 0 ≤ β / N := by positivity
  have h2 : β / N * (2 * (s + 5)) < N / 2 := by
    have e : β / N * (2 * (s + 5)) = 4 * β * (s + 5) / (2 * N) := by field_simp; ring
    rw [e, div_lt_iff₀ (by positivity)]
    calc _ < _ := h
      _ = _ := by ring
  have h5 : β / N * 6 ≤ β / N * (s + 5) := mul_le_mul_of_nonneg_left (by linarith) h3
  have h4 : 0 < (N : ℝ) / 2 - 6 * (β / N) := by nlinarith
  refine ⟨by linarith, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_one h4]
  linarith

/-- **The Wilson loop falls with its area**: `|⟨Re Tr W(R × T)/N⟩| ≤ (N^{3/2}/s^R)^T`, for every `N ≥ 2`, every torus, every `s ≥ 1` with
`4β (s + 5) < N²`. -/
theorem wilson_loop_le (hN : 2 ≤ N) (hL : 2 ≤ L) {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (h : 4 * β * (s + 5) < (N : ℝ) ^ 2)
    (x : LatticeSite L) (i : Fin 3) {R T : ℕ} (hR : 2 * R ≤ L) (hT : T ≤ L) :
    |wilsonExpectation N L β fun U => ((RH.ToricCode.rectHol U x i.succ 0 R T : SUN N) : Mat N).trace.re / N| ≤
      (N * Real.sqrt N / s ^ R) ^ T := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs0 : 0 < s := by linarith
  obtain ⟨h6, hα⟩ := chain_range (by omega) hβ hs h
  have hτ := lipInfl_wilson (by omega : N ≠ 0) hβ h6
  obtain ⟨ζ, c, hζ, hc4⟩ := exists_centre hN
  have hc0 : 0 < ‖1 - star c‖ := lt_of_lt_of_le (by positivity) hc4
  have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
  set y := Fin.tail x with hy
  have hcd : cd ((y i : ZMod L) - colR y i R i) = R := by
    unfold colR
    rw [Pi.add_apply, Pi.single_eq_same, sub_add_cancel_left, cd_neg, cd_natCast hR]
  set ε := 4 * Real.sqrt N / (‖1 - star c‖ * s ^ R) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεle : ε ≤ N * Real.sqrt N / s ^ R := by
    rw [hε, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 4 ≤ N * ‖1 - star c‖ := by rwa [div_le_iff₀ hN0, mul_comm] at hc4
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.sqrt N * s ^ R)
    linarith
  have h1 := torus_loop hβ (x 0) y i R hε0 (fun U V B D => by
    have := pair_bound hL hτ hs hα U V y (colR y i R) i hζ (norm_pos_iff.1 hc0) B D
    rwa [hcd] at this) hT
  rw [← hx] at h1
  have e : (wilsonExpectation N L β fun U => ((RH.ToricCode.rectHol U x i.succ 0 R T : SUN N) : Mat N).trace.re / N) =
      (wilsonExpectation N L β fun U => ((RH.ToricCode.rectHol U x i.succ 0 R T : SUN N) : Mat N).trace.re) / N := by
    unfold wilsonExpectation
    simp only [div_mul_eq_mul_div]
    rw [integral_div]; ring
  rw [e, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε0 hεle T) hN0.le)

/-- **The area law, with a lower bound for the string tension**, `log (N²/(4β) − 5)`: `|⟨Re Tr W(R × T)/N⟩| ≤ (N^{3/2} (N²/(4β) − 5)^{−R})^T` for every `SU(N)`, `N ≥ 2`, `0 < β < N²/24`. -/
theorem wilson_loop_area (hN : 2 ≤ N) (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β) (h : β < (N : ℝ) ^ 2 / 24) (x : LatticeSite L) (i : Fin 3)
    {R T : ℕ} (hR : 2 * R ≤ L) (hT : T ≤ L) :
    |wilsonExpectation N L β fun U => ((RH.ToricCode.rectHol U x i.succ 0 R T : SUN N) : Mat N).trace.re / N| ≤
      (N * Real.sqrt N / ((N : ℝ) ^ 2 / (4 * β) - 5) ^ R) ^ T := by
  set s₀ := (N : ℝ) ^ 2 / (4 * β) - 5 with hs₀
  have h1 : 1 < s₀ := by
    have : 6 < (N : ℝ) ^ 2 / (4 * β) := by rw [lt_div_iff₀ (by positivity)]; linarith
    rw [hs₀]; linarith
  have hc : ContinuousAt (fun s : ℝ => (N * Real.sqrt N / s ^ R) ^ T) s₀ :=
    ((continuousAt_const.div (continuousAt_id.pow R) (pow_ne_zero R (show id s₀ ≠ 0 from (by linarith : (0 : ℝ) < s₀).ne')))).pow T
  have hlim : Filter.Tendsto (fun s : ℝ => (N * Real.sqrt N / s ^ R) ^ T) (nhdsWithin s₀ (Set.Iio s₀)) (nhds ((N * Real.sqrt N / s₀ ^ R) ^ T)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT h1] with s hs
  refine wilson_loop_le hN hL hβ.le hs.1.le ?_ x i hR hT
  have h2 : s + 5 < (N : ℝ) ^ 2 / (4 * β) := by have := hs.2; rw [hs₀] at this; linarith
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith

end RH.CurvatureGap

#print axioms RH.CurvatureGap.pair_bound
#print axioms RH.CurvatureGap.wilson_loop_le
#print axioms RH.CurvatureGap.wilson_loop_area

end
