import Vendor.Whole.Dec25.SpectralWeight.SlabRatio
import Vendor.Whole.Dec25.YmChainJoins.LoopCut
import Vendor.Whole.Dec23.OneBox.OneBox

/-!
# The doubling defect of the torus from the influence of one plaquette, and `SmallBox`

`n` steps of the transfer kernel forget where they started, link by link: when one link of the last slice is changed, the kernel
`k_n(U, V)` is multiplied by the mean of a function of the few cells through that link, and that mean depends on `U` by at most a
constant over `s^n` (`boundary_decay`). The constant does not see the volume, and a slice has `3 L³` links, so

* **`cross_ratio`**: `k_n(U, V') k_n(U', V) ≤ e^{θ} k_n(U, V) k_n(U', V')`, `θ = 3 L³ · 48 s c^{-12}/s^n`, for the kernel of `n` steps
  of the transfer operator with any weight `ω` whose influence `τ` has `τ (s + 1/s + 12) < 1`.
* **`trace_doubling`**: so `(Tr T^n)² ≤ e^{θ} Tr T^{2n}` on a slice of side `L`: a polynomial in `L` times `s^{-n}`, where the
  bound by the ratio alone has the factor `e^{O(L³)}`.
* **`smallBox_of_infl`**: for Wilson's weight, `SmallBox N β`.
* **`smallBox_fourteenth`**: `SmallBox N β` for every `N` and `0 ≤ β ≤ 1/14` (`SU(2)` to `1/8` in `SmallBoxTwo.lean`).
* `slab_forget`: the mean of a function of `m` links of the last slice moves by at most `2 m ℓ/s^n` when the slice `0` is changed;
  the side `L` does not enter.

ym_gap's analogue on OpenAI's lattice is `CompressionDoor.doublingDefect_le_uniform` (`18 tanh β < 1`), through the derivative in
the coupling; that argument is not used here.

Used by name: `iter`, `integral_path`, `path_eq_prod`, `cyclic_eq_iter` (`KernelTrace.lean`), `iter_add` (`YmChainJoins/LoopCut.lean`),
`boxZ_cube`, `boxDefect`, `SmallBox` (`Dec23/OneBox/`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory StatementsV3 Filter Topology Function RH.TransferOperator RH.HurwitzGauge

/-! ## Both ends of a path -/

section ends

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem continuous_snoc {n : ℕ} : Continuous fun p : X × (Fin n → X) => (Fin.snoc p.2 p.1 : Fin (n + 1) → X) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact continuous_fst
  · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_snd

theorem integral_snoc {n : ℕ} {F : (Fin (n + 1) → X) → ℝ} (hF : Continuous F) :
    ∫ u, F u ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ V, ∫ x, F (Fin.snoc x V : Fin (n + 1) → X) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last n)).symm)]
  have hv : ∀ p : X × (Fin n → X),
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) (Fin.last n)).symm p : Fin (n + 1) → X) = Fin.snoc p.2 p.1 :=
    fun p => Fin.insertNth_last' p.1 p.2
  simp only [hv]
  exact integral_prod _ (int_cont (μ.prod (Measure.pi fun _ : Fin n => μ)) (hF.comp continuous_snoc))

/-- **The iterated kernel as an integral over all the slices, both ends overwritten.** -/
theorem iter_eq_ends (K : C(X × X, ℝ)) (n : ℕ) (U V : X) :
    iter μ K n (U, V) = ∫ u, ∏ t : Fin (n + 1),
      K (update (update u 0 U) (Fin.last (n + 1)) V t.castSucc, update (update u 0 U) (Fin.last (n + 1)) V t.succ)
        ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
  have hc : Continuous fun u : Fin (n + 2) → X => ∏ t : Fin (n + 1),
      K (update (update u 0 U) (Fin.last (n + 1)) V t.castSucc, update (update u 0 U) (Fin.last (n + 1)) V t.succ) := by
    have h1 : Continuous fun u : Fin (n + 2) → X => update (update u 0 U) (Fin.last (n + 1)) V :=
      (continuous_id.update 0 continuous_const).update (Fin.last (n + 1)) continuous_const
    exact continuous_finsetProd _ fun t _ =>
      K.continuous.comp (((continuous_apply t.castSucc).comp h1).prodMk ((continuous_apply t.succ).comp h1))
  rw [integral_cons μ hc]
  have hin : ∀ a : X, ∫ x : Fin (n + 1) → X, ∏ t : Fin (n + 1),
      K (update (update (Fin.cons a x : Fin (n + 2) → X) 0 U) (Fin.last (n + 1)) V t.castSucc,
        update (update (Fin.cons a x : Fin (n + 2) → X) 0 U) (Fin.last (n + 1)) V t.succ) ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      iter μ K n (U, V) := fun a => by
    have hc2 : Continuous fun x : Fin (n + 1) → X => ∏ t : Fin (n + 1),
        K (update (update (Fin.cons a x : Fin (n + 2) → X) 0 U) (Fin.last (n + 1)) V t.castSucc,
          update (update (Fin.cons a x : Fin (n + 2) → X) 0 U) (Fin.last (n + 1)) V t.succ) :=
      hc.comp (continuous_cons.comp (Continuous.prodMk_right a))
    rw [integral_snoc μ hc2]
    have h2 : ∀ (b : X) (x : Fin n → X), ∏ t : Fin (n + 1),
        K (update (update (Fin.cons a (Fin.snoc x b : Fin (n + 1) → X) : Fin (n + 2) → X) 0 U) (Fin.last (n + 1)) V t.castSucc,
          update (update (Fin.cons a (Fin.snoc x b : Fin (n + 1) → X) : Fin (n + 2) → X) 0 U) (Fin.last (n + 1)) V t.succ) =
        RH.TransferOperator.path K n U V x := fun b x => by
      rw [path_eq_prod]
      have e : update (update (Fin.cons a (Fin.snoc x b : Fin (n + 1) → X) : Fin (n + 2) → X) 0 U) (Fin.last (n + 1)) V =
          (Fin.cons U (Fin.snoc x V : Fin (n + 1) → X) : Fin (n + 2) → X) := by
        rw [Fin.update_cons_zero, Fin.cons_snoc_eq_snoc_cons, Fin.update_snoc_last, ← Fin.cons_snoc_eq_snoc_cons]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [e, Fin.cons_succ]
      congr 2
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc]
    simp only [h2]
    rw [integral_path]
    simp only [integral_const, probReal_univ, one_smul]
  simp only [hin, integral_const, probReal_univ, one_smul]

end ends

/-! ## Kernels that are averages over a group of maps -/

section average

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure Y) [IsProbabilityMeasure η] {r : Y → X → X} {K T : C(X × X, ℝ)}

theorem iter_left_invariant (hinv : ∀ W U V, K (r W U, V) = K (U, V)) (n : ℕ) (W : Y) (U V : X) :
    iter μ K n (r W U, V) = iter μ K n (U, V) := by
  cases n with
  | zero => exact hinv W U V
  | succ n =>
    show ∫ x, K (r W U, x) * iter μ K n (x, V) ∂μ = ∫ x, K (U, x) * iter μ K n (x, V) ∂μ
    simp only [hinv]

/-- **The iterates of an average are the averages of the iterates.** -/
theorem iter_of_average (hr : Continuous fun p : X × Y => r p.2 p.1) (hm : ∀ W, MeasurePreserving (r W) μ μ)
    (hK : ∀ U V, K (U, V) = ∫ W, T (U, r W V) ∂η) (hinv : ∀ W U V, K (r W U, V) = K (U, V)) (n : ℕ) (U V : X) :
    iter μ K n (U, V) = ∫ W, iter μ T n (U, r W V) ∂η := by
  induction n generalizing U with
  | zero => exact hK U V
  | succ n ih =>
    let b : C(X, ℝ) := ⟨fun x => iter μ K n (x, V), (iter μ K n).continuous.comp (Continuous.prodMk_left V)⟩
    have h1 := congrArg (fun F : C(X, ℝ) => F U) (act_of_average μ η hr hm hK b fun W x => iter_left_invariant μ hinv n W x V)
    simp only [act_apply] at h1
    have h2 : iter μ K (n + 1) (U, V) = ∫ x, T (U, x) * iter μ K n (x, V) ∂μ := h1.symm
    rw [h2]
    have hrV : Continuous fun p : X × Y => r p.2 V :=
      hr.comp (f := fun p : X × Y => (V, p.2)) (continuous_const.prodMk continuous_snd)
    have hc : Continuous (uncurry fun (x : X) (W : Y) => T (U, x) * iter μ T n (x, r W V)) :=
      (T.continuous.comp (continuous_const.prodMk continuous_fst)).mul
        ((iter μ T n).continuous.comp (continuous_fst.prodMk hrV))
    have h3 : ∀ x, T (U, x) * iter μ K n (x, V) = ∫ W, T (U, x) * iter μ T n (x, r W V) ∂η := fun x => by
      rw [ih x, integral_const_mul]
    simp only [h3]
    exact integral_integral_swap (int_cont (μ.prod η) hc)

/-- A bound of the cross ratio passes to the average. -/
theorem cross_of_average (hr : Continuous fun p : X × Y => r p.2 p.1) {k t : C(X × X, ℝ)}
    (hk : ∀ U V, k (U, V) = ∫ W, t (U, r W V) ∂η) {E : ℝ} {U U' : X}
    (ht : ∀ V V', t (U, V') * t (U', V) ≤ E * (t (U', V') * t (U, V))) (V V' : X) :
    k (U, V') * k (U', V) ≤ E * (k (U', V') * k (U, V)) := by
  have hc : ∀ A B : X, Continuous fun W : Y => t (A, r W B) := fun A B =>
    t.continuous.comp (continuous_const.prodMk (hr.comp (f := fun W : Y => (B, W)) (continuous_const.prodMk continuous_id)))
  rw [hk, hk, hk, hk, ← integral_prod_mul (fun W => t (U, r W V')) fun W => t (U', r W V),
    ← integral_prod_mul (fun W => t (U', r W V')) fun W => t (U, r W V), ← integral_const_mul]
  refine integral_mono (int_cont (η.prod η) (((hc U V').comp continuous_fst).mul ((hc U' V).comp continuous_snd)))
    (int_cont (η.prod η) (continuous_const.mul (((hc U' V').comp continuous_fst).mul ((hc U V).comp continuous_snd))))
    fun p => ht (r p.2 V) (r p.1 V')

/-- **A cross ratio near one is a trace near its square.** -/
theorem trace_of_cross (n : ℕ) {E : ℝ}
    (hE : ∀ U U' V V', iter μ K n (U, V') * iter μ K n (U', V) ≤ E * (iter μ K n (U', V') * iter μ K n (U, V))) :
    cyclic μ K (n + 1) ^ 2 ≤ E * cyclic μ K (n + n + 1 + 1) := by
  set k := iter μ K n with hk
  have hk0 : Continuous fun U : X => k (U, U) := k.continuous.comp (continuous_id.prodMk continuous_id)
  rw [cyclic_eq_iter, cyclic_eq_iter, sq, ← integral_prod_mul (fun U => k (U, U)) fun U => k (U, U)]
  have e : ∀ x, iter μ K (n + n + 1) (x, x) = ∫ z, k (x, z) * k (z, x) ∂μ := fun x => RH.YmChainJoins.iter_add μ K n n x x
  simp only [e]
  have hc : Continuous (uncurry fun x z : X => k (x, z) * k (z, x)) :=
    (k.continuous.comp (continuous_fst.prodMk continuous_snd)).mul (k.continuous.comp (continuous_snd.prodMk continuous_fst))
  have e2 : ∫ x, ∫ z, k (x, z) * k (z, x) ∂μ ∂μ = ∫ p : X × X, k (p.1, p.2) * k (p.2, p.1) ∂(μ.prod μ) :=
    (integral_prod _ (int_cont (μ.prod μ) hc)).symm
  rw [e2, ← integral_const_mul]
  refine integral_mono (int_cont (μ.prod μ) ((hk0.comp continuous_fst).mul (hk0.comp continuous_snd)))
    (int_cont (μ.prod μ) (continuous_const.mul hc)) fun p => ?_
  have h1 := hE p.1 p.2 p.2 p.1
  show k (p.1, p.1) * k (p.2, p.2) ≤ _ * (k (p.1, p.2) * k (p.2, p.1))
  rw [mul_comm (k (p.1, p.2))]
  exact h1

end average

/-! ## The slab with the last slice fixed -/

variable {N n L : ℕ} [NeZero L] (ω : PlaqWeight N)

/-- The links before the last slice. -/
def early (n L : ℕ) [NeZero L] : Finset (Lk n L) := Finset.univ.filter fun i => i.1 ≠ Fin.last n

/-- The weight of the slab with the last slice `V`. -/
def rhoV (V : SliceConfig N L) (z : Lk n L → SUN N) : ℝ := rho ω (ov (early n L) (still n V) z)

theorem continuous_rhoV (V : SliceConfig N L) : Continuous (rhoV (n := n) ω V) :=
  (continuous_rho ω).comp (continuous_ov _ _)

theorem rhoV_pos (V : SliceConfig N L) (z : Lk n L → SUN N) : 0 < rhoV ω V z := rho_pos ω _

theorem cut_early (V : SliceConfig N L) (z : Lk n L → SUN N) :
    cut N n L (ov (early n L) (still n V) z) = update (cut N n L z) (Fin.last n) V := by
  funext t x i
  rw [cut_apply]
  unfold ov still early
  by_cases ht : t = Fin.last n
  · subst ht; simp
  · simp [ht, cut_apply]

/-- **The one-link laws with the last slice fixed**: the influences are not larger. -/
theorem rhoV_moves (hL : 2 ≤ L) {τ : ℝ} (h : Infl ω τ) (V : SliceConfig N L) (J : Finset (Lk n L)) :
    Moves (sunHaar N) (rhoV (n := n) ω V) J (infC τ) := by
  intro i _ j hj z z' hzz φ d hφ hd
  by_cases hi : i ∈ early n L
  · have h1 := slab_moves (n := n) ω hL h Finset.univ i (Finset.mem_univ i) j hj (ov (early n L) (still n V) z)
      (ov (early n L) (still n V) z') (fun k hk => by unfold ov; split_ifs <;> [exact hzz k hk; rfl]) φ d hφ hd
    unfold rhoV
    simp only [ov_update _ _ hi]
    exact h1
  · have hc : ∀ (z : Lk n L → SUN N) (g : SUN N), rhoV ω V (update z i g) = rhoV ω V z * 1 := fun z g => by
      rw [mul_one]; unfold rhoV; congr 1
      funext k
      unfold ov
      split_ifs with hk
      · exact update_of_ne (fun h' : k = i => hi (h' ▸ hk)) _ _
      · rfl
    simp only [hc]
    rw [mean_const_mul _ (fun _ => (1 : ℝ)) φ (rhoV_pos ω V z).ne', mean_const_mul _ (fun _ => (1 : ℝ)) φ (rhoV_pos ω V z').ne',
      sub_self, abs_zero]
    exact mul_nonneg (infC_nonneg h.nonneg i j) ((abs_nonneg _).trans (hd 1 1))

/-- The integral over the slab with both ends fixed. -/
def endD (n : ℕ) (U V : SliceConfig N L) : ℝ :=
  ∫ z, rhoV ω V (ov (later n L) (still n U) z) ∂(Measure.pi fun _ : Lk n L => sunHaar N)

theorem endD_pos (U V : SliceConfig N L) : 0 < endD ω n U V :=
  int_pos _ ((continuous_rhoV ω V).comp (continuous_ov _ _)) fun _ => rhoV_pos ω V _

/-- **It is the kernel of `n + 1` steps of `kernelS`.** -/
theorem iter_kernelS (U V : SliceConfig N L) : iter (sliceHaar N L) (kernelS ω L) n (U, V) = endD ω (n + 1) U V := by
  rw [iter_eq_ends, ← (measurePreserving_cut N (n + 1) L).integral_comp' (f := cut N (n + 1) L)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show _ = rho ω (ov (early (n + 1) L) (still (n + 1) V) (ov (later (n + 1) L) (still (n + 1) U) z))
  rw [← prod_kernelS, cut_early, cut_ov]

/-! ## Changing one link of the last slice -/

/-- Two configurations that differ at one link: the weights differ by the cells through it. -/
theorem rho_ratio {z z' : Lk n L → SUN N} {i : Lk n L} (h : ∀ k, k ≠ i → z k = z' k) :
    rho ω z' / rho ω z = (∏ p ∈ star i, ω.w (hl p z')) / ∏ p ∈ star i, ω.w (hl p z) := by
  have hsp : ∀ y : Lk n L → SUN N, rho ω y =
      (∏ p ∈ star i, ω.w (hl p y)) * ∏ p ∈ Finset.univ.filter (fun p => ¬ i ∈ lks p), ω.w (hl p y) := fun y =>
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have he : ∏ p ∈ Finset.univ.filter (fun p => ¬ i ∈ lks p), ω.w (hl p z') =
      ∏ p ∈ Finset.univ.filter (fun p => ¬ i ∈ lks p), ω.w (hl p z) := Finset.prod_congr rfl fun p hp => by
    congr 1
    exact (hl_congr p fun k hk => h k fun h' : k = i => (Finset.mem_filter.1 hp).2 (by rw [← h']; exact hk)).symm
  rw [hsp z', hsp z, he, mul_div_mul_right _ _ (Finset.prod_pos fun _ _ => ω.w_pos _).ne']

theorem prod_star_bounds (i : Lk n L) (z : Lk n L → SUN N) :
    ω.c ^ 6 ≤ ∏ p ∈ star i, ω.w (hl p z) ∧ ∏ p ∈ star i, ω.w (hl p z) ≤ 1 := by
  constructor
  · calc ω.c ^ 6 ≤ ω.c ^ (star i).card := pow_le_pow_of_le_one ω.c_pos.le ω.c_le_one (card_star_le i)
      _ = ∏ _p ∈ star i, ω.c := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => ω.c_pos.le) fun _ _ => ω.lo _
  · exact Finset.prod_le_one (fun _ _ => (ω.w_pos _).le) fun _ _ => ω.hi _

theorem card_lks_le (p : Cl n L) : (lks p).card ≤ 4 := by
  rcases p with c | c
  · exact (Finset.card_le_two).trans (by norm_num)
  · exact Finset.card_image_le.trans (by simp)

/-- The constant of one link: `48 s c^{-12}/s^n`. -/
def theta (s : ℝ) (n : ℕ) : ℝ := 48 * s * (ω.c⁻¹) ^ 12 / s ^ n

theorem theta_nonneg {s : ℝ} (hs : 1 ≤ s) (n : ℕ) : 0 ≤ theta ω s n := by
  have := ω.c_pos
  unfold theta; positivity

/-- **One link of the last slice.** -/
theorem endD_one_link (hL : 2 ≤ L) (hn : 1 ≤ n) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1)
    (U U' : SliceConfig N L) {V V' : SliceConfig N L} {e : SliceSite L × Fin 3}
    (hV : ∀ x i, (x, i) ≠ e → V x i = V' x i) :
    endD ω n U V' * endD ω n U' V ≤ Real.exp (theta ω s n) * (endD ω n U' V' * endD ω n U V) := by
  classical
  have hs0 : 0 < s := by linarith
  have hc0 := ω.c_pos
  set K := (ω.c⁻¹) ^ 6 with hK
  have hK0 : 0 < K := by positivity
  set i₀ : Lk n L := (Fin.last n, e.1, e.2) with hi₀
  set φ : (Lk n L → SUN N) → ℝ := fun z => rhoV ω V' z / rhoV ω V z with hφ
  have hφc : Continuous φ := (continuous_rhoV ω V').div (continuous_rhoV ω V) fun z => (rhoV_pos ω V z).ne'
  have hoff : ∀ z : Lk n L → SUN N, ∀ k, k ≠ i₀ →
      ov (early n L) (still n V) z k = ov (early n L) (still n V') z k := fun z k hk => by
    unfold ov
    split_ifs with hk1
    · rfl
    · have ht : k.1 = Fin.last n := by
        by_contra hne; exact hk1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      refine hV k.2.1 k.2.2 fun h' => hk ?_
      rw [hi₀, ← h', ← ht]
  have hform : ∀ z, φ z = (∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n V') z))) /
      ∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n V) z)) := fun z => rho_ratio ω (hoff z)
  have hb : ∀ z, K⁻¹ ≤ φ z ∧ φ z ≤ K := fun z => by
    rw [hform]
    obtain ⟨a1, a2⟩ := prod_star_bounds ω i₀ (ov (early n L) (still n V') z)
    obtain ⟨b1, b2⟩ := prod_star_bounds ω i₀ (ov (early n L) (still n V) z)
    have hb0 : 0 < ∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n V) z)) := lt_of_lt_of_le (by positivity) b1
    have hKi : K⁻¹ = ω.c ^ 6 := by rw [hK, inv_pow, inv_inv]
    constructor
    · rw [le_div_iff₀ hb0, hKi]
      exact (mul_le_of_le_one_right (by positivity) b2).trans a1
    · rw [div_le_iff₀ hb0]
      calc _ ≤ 1 := a2
        _ = K * ω.c ^ 6 := by rw [← hKi, mul_inv_cancel₀ hK0.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left b1 hK0.le
  -- the links that `φ` reads
  set Λ : Finset (Lk n L) := (star i₀).biUnion lks with hΛ
  have hcard : (Λ.card : ℝ) ≤ 24 := by
    have h1 : Λ.card ≤ (star i₀).card * 4 := Finset.card_biUnion_le_card_mul _ _ 4 fun p _ => card_lks_le p
    have h2 : Λ.card ≤ 24 := h1.trans (by have := card_star_le i₀; omega)
    exact_mod_cast h2
  have hwt : ∀ k ∈ Λ, wt s k ≤ s := fun k hk => by
    obtain ⟨p, hp, hkp⟩ := Finset.mem_biUnion.1 hk
    have hip := (Finset.mem_filter.1 hp).2
    have ht : n - k.1.val ≤ 1 := by
      rcases p with c | c
      · simp only [lks, Finset.mem_insert, Finset.mem_singleton] at hip hkp
        have hlast : c.1.val + 1 = n := by
          rcases hip with hip | hip
          · have h1 := congrArg (fun j : Lk n L => j.1.val) hip
            simp only [hi₀, upL, Fin.val_last, Fin.val_succ] at h1
            omega
          · have h1 := congrArg (fun j : Lk n L => j.1.val) hip
            simp only [hi₀, loL, Fin.val_last, Fin.val_castSucc] at h1
            have := c.1.isLt
            omega
        rcases hkp with hkp | hkp
        · rw [hkp]; simp only [upL, Fin.val_succ]; omega
        · rw [hkp]; simp only [loL, Fin.val_castSucc]; omega
      · obtain ⟨m, -, hm⟩ := Finset.mem_image.1 hip
        obtain ⟨m', -, hm'⟩ := Finset.mem_image.1 hkp
        have h1 : k.1 = Fin.last n := by
          rw [← hm', sEdge_time, ← sEdge_time c m, hm]
        rw [h1]; simp
    unfold wt
    calc s ^ (n - k.1.val) ≤ s ^ 1 := pow_le_pow_right₀ hs ht
      _ = s := pow_one s
  have hosc : OscBound (X := fun _ : Lk n L => SUN N) φ fun k => if k ∈ Λ then K else 0 := fun k z z' hz => by
    show |φ z - φ z'| ≤ if k ∈ Λ then K else 0
    by_cases hk : k ∈ Λ
    · rw [if_pos hk]
      have h1 := hb z
      have h2 := hb z'
      have h3 : 0 < K⁻¹ := by positivity
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [if_neg hk, hform, hform]
      have h1 : ∀ W : SliceConfig N L, ∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n W) z)) =
          ∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n W) z')) := fun W => Finset.prod_congr rfl fun p hp => by
        congr 1
        refine hl_congr p fun j hj => ?_
        have hjk : j ≠ k := fun h' => hk (h' ▸ Finset.mem_biUnion.2 ⟨p, hp, hj⟩)
        unfold ov
        split_ifs
        · exact hz j hjk
        · rfl
      rw [h1, h1, sub_self, abs_zero]
  have hℓ0 : ∀ k : Lk n L, 0 ≤ (if k ∈ Λ then K else 0) := fun k => by split_ifs <;> [exact hK0.le; exact le_rfl]
  have hmass : mass (wt s) (fun k : Lk n L => if k ∈ Λ then K else 0) ≤ 24 * (s * K) := by
    unfold mass
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine (Finset.sum_le_card_nsmul _ _ (s * K) fun k hk => mul_le_mul_of_nonneg_right (hwt k hk) hK0.le).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hdec := boundary_decay (sunHaar N) (continuous_rhoV ω V) (rhoV_pos ω V) (rhoV_moves ω hL h V (later n L))
    (infC_nonneg h.nonneg) (w := wt s) (fun j _ => one_le_pow₀ hs) (pow_pos hs0 n) (fun j hj => by
      have : j.1 = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
      show s ^ n ≤ s ^ (n - j.1.val)
      rw [this]; simp)
    (mul_nonneg h.nonneg (by positivity)) hα (fun i _ => slab_row h.nonneg hs0 i) hφc hosc hℓ0 (still n U) (still n U')
  -- the two means are quotients of `endD`
  have hmean : ∀ U : SliceConfig N L, mean (Measure.pi fun _ : Lk n L => sunHaar N)
      (fun z => rhoV ω V (ov (later n L) (still n U) z)) (fun z => φ (ov (later n L) (still n U) z)) =
      endD ω n U V' / endD ω n U V := fun U => by
    unfold mean endD
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact div_mul_cancel₀ _ (rhoV_pos ω V _).ne'
  have hlow : K⁻¹ ≤ endD ω n U' V' / endD ω n U' V := by
    rw [le_div_iff₀ (endD_pos ω U' V), endD, endD, ← integral_const_mul]
    refine integral_mono (integrable_cont _ (continuous_const.mul ((continuous_rhoV ω V).comp (continuous_ov _ _))))
      (integrable_cont _ ((continuous_rhoV ω V').comp (continuous_ov _ _))) fun z => ?_
    exact (le_div_iff₀ (rhoV_pos ω V _)).1 (hb _).1
  rw [hmean, hmean] at hdec
  set A := endD ω n U V' / endD ω n U V with hA
  set B := endD ω n U' V' / endD ω n U' V with hB
  have h1 : A ≤ B + 2 * (24 * (s * K) / s ^ n) := by
    have h2 := (abs_le.1 hdec).2
    have h3 : 2 * (mass (wt s) (fun k : Lk n L => if k ∈ Λ then K else 0) / s ^ n) ≤ 2 * (24 * (s * K) / s ^ n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass (pow_pos hs0 n).le) two_pos.le
    linarith
  have h2 : 2 * (24 * (s * K) / s ^ n) ≤ B * theta ω s n := by
    have h3 : 2 * (24 * (s * K) / s ^ n) = K⁻¹ * theta ω s n := by
      unfold theta
      rw [show (ω.c⁻¹) ^ 12 = K * K by rw [hK]; ring]
      field_simp; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right hlow (theta_nonneg ω hs n)
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hlow
  have h3 : A ≤ B * Real.exp (theta ω s n) := by
    have := Real.add_one_le_exp (theta ω s n)
    nlinarith
  have p1 := endD_pos ω (n := n) U V
  have p2 := endD_pos ω (n := n) U' V
  rw [hA, div_le_iff₀ p1, hB] at h3
  calc endD ω n U V' * endD ω n U' V ≤
        endD ω n U' V' / endD ω n U' V * Real.exp (theta ω s n) * endD ω n U V * endD ω n U' V :=
        mul_le_mul_of_nonneg_right h3 p2.le
    _ = _ := by field_simp

theorem cross_step {a₀ a₁ b₀ b₁ c d e E : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hd : 0 < d) (hb₁ : 0 < b₁) (he : 0 < e)
    (h1 : a₁ * b₀ ≤ e * (b₁ * a₀)) (h2 : a₀ * d ≤ E * (b₀ * c)) : a₁ * d ≤ e * E * (b₁ * c) := by
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  refine le_of_mul_le_mul_left ?_ (mul_pos ha₀ hb₀)
  calc a₀ * b₀ * (a₁ * d) = a₁ * b₀ * (a₀ * d) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

theorem cross_scale {u u' v v' x y z t E : ℝ} (hu : 0 < u) (hu' : 0 < u') (hv : 0 < v) (hv' : 0 < v')
    (h : x * y ≤ E * (z * t)) : u * x / v' * (u' * y / v) ≤ E * (u' * z / v' * (u * t / v)) := by
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u * u' / (v * v'))
  calc _ = u * u' / (v * v') * (x * y) := by field_simp
    _ ≤ _ := h2
    _ = _ := by field_simp

/-- **The cross ratio of the slab with both ends fixed**, all the links of the last slice. -/
theorem endD_cross (hL : 2 ≤ L) (hn : 1 ≤ n) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1)
    (U U' V V' : SliceConfig N L) :
    endD ω n U V' * endD ω n U' V ≤ Real.exp (nLinks L * theta ω s n) * (endD ω n U' V' * endD ω n U V) := by
  classical
  let W : Finset (SliceSite L × Fin 3) → SliceConfig N L := fun T x i => if (x, i) ∈ T then V' x i else V x i
  have key : ∀ T : Finset (SliceSite L × Fin 3), endD ω n U (W T) * endD ω n U' V ≤
      Real.exp (T.card * theta ω s n) * (endD ω n U' (W T) * endD ω n U V) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : W ∅ = V := by funext x i; simp [W]
      rw [this]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      exact le_of_eq (mul_comm _ _)
    | insert e T he ih =>
      have h1 := endD_one_link ω hL hn h hs hα U U' (V := W T) (V' := W (insert e T)) (e := e) fun x i hx => by
        simp [W, hx]
      rw [Finset.card_insert_of_notMem he]
      have e1 : Real.exp (((T.card + 1 : ℕ) : ℝ) * theta ω s n) = Real.exp (theta ω s n) * Real.exp (T.card * theta ω s n) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [e1]
      exact cross_step (endD_pos ω U (W T)) (endD_pos ω U' (W T)) (endD_pos ω U' V) (endD_pos ω U' (W (insert e T)))
        (Real.exp_pos _) h1 ih
  have h1 := key Finset.univ
  have hW : W Finset.univ = V' := by funext x i; simp [W]
  rw [hW, Finset.card_univ] at h1
  exact h1

/-! ## The transfer kernel -/

theorem iter_kernelT (U V : SliceConfig N L) :
    iter (sliceHaar N L) (kernelT ω L) n (U, V) = sliceW ω U * iter (sliceHaar N L) (kernelS ω L) n (U, V) / sliceW ω V := by
  induction n generalizing U with
  | zero =>
    show sliceW ω U * timeOne ω (U, V) * sliceW ω V = sliceW ω U * (timeOne ω (U, V) * sliceW ω V ^ 2) / sliceW ω V
    have := (sliceW_pos ω V).ne'
    field_simp
  | succ n ih =>
    show ∫ X, kernelT ω L (U, X) * iter (sliceHaar N L) (kernelT ω L) n (X, V) ∂sliceHaar N L =
      sliceW ω U * (∫ X, kernelS ω L (U, X) * iter (sliceHaar N L) (kernelS ω L) n (X, V) ∂sliceHaar N L) / sliceW ω V
    rw [mul_div_assoc, ← integral_div, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [ih]
    show sliceW ω U * timeOne ω (U, X) * sliceW ω X * (sliceW ω X * iter (sliceHaar N L) (kernelS ω L) n (X, V) / sliceW ω V) =
      sliceW ω U * (timeOne ω (U, X) * sliceW ω X ^ 2 * iter (sliceHaar N L) (kernelS ω L) n (X, V) / sliceW ω V)
    ring

/-- **The kernel of `n + 1` steps of the transfer operator** is the average over the rotations of the last slice. -/
theorem iter_kernelW (U V : SliceConfig N L) : iter (sliceHaar N L) (kernelW ω L) n (U, V) =
    ∫ W, iter (sliceHaar N L) (kernelT ω L) n (U, sliceRotate W V) ∂gaugeHaar N L :=
  iter_of_average (sliceHaar N L) (gaugeHaar N L) (r := sliceRotate) continuous_rotate_swap measurePreserving_sliceRotate
    (kernelW_eq_average ω) (kernelW_rotate_left ω) n U V

/-- **The cross ratio of `n + 1` steps of the transfer operator.** -/
theorem cross_ratio (hL : 2 ≤ L) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1)
    (U U' V V' : SliceConfig N L) :
    iter (sliceHaar N L) (kernelW ω L) n (U, V') * iter (sliceHaar N L) (kernelW ω L) n (U', V) ≤
      Real.exp (nLinks L * theta ω s (n + 1)) *
        (iter (sliceHaar N L) (kernelW ω L) n (U', V') * iter (sliceHaar N L) (kernelW ω L) n (U, V)) := by
  set E := Real.exp (nLinks L * theta ω s (n + 1)) with hE
  have hT : ∀ V V' : SliceConfig N L, iter (sliceHaar N L) (kernelT ω L) n (U, V') * iter (sliceHaar N L) (kernelT ω L) n (U', V) ≤
      E * (iter (sliceHaar N L) (kernelT ω L) n (U', V') * iter (sliceHaar N L) (kernelT ω L) n (U, V)) := fun V V' => by
    simp only [iter_kernelT, iter_kernelS]
    exact cross_scale (sliceW_pos ω U) (sliceW_pos ω U') (sliceW_pos ω V) (sliceW_pos ω V')
      (endD_cross ω hL (Nat.succ_pos n) h hs hα U U' V V')
  exact cross_of_average (gaugeHaar N L) (r := sliceRotate) continuous_rotate_swap (iter_kernelW ω) hT V V'

/-- **The doubling of the time extent**: `(Tr T^{n+1})² ≤ e^{θ} Tr T^{2(n+1)}`, `θ = 3 L³ · 48 s c^{-12}/s^{n+1}`. -/
theorem trace_doubling (hL : 2 ≤ L) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1) :
    cyclic (sliceHaar N L) (kernelW ω L) (n + 1) ^ 2 ≤
      Real.exp (nLinks L * theta ω s (n + 1)) * cyclic (sliceHaar N L) (kernelW ω L) (n + n + 1 + 1) :=
  trace_of_cross (sliceHaar N L) n (cross_ratio ω hL h hs hα)

/-! ## `SmallBox` -/

/-- **The one-box input from the influence of Wilson's plaquette.** -/
theorem smallBox_of_infl {β : ℝ} (hβ : 0 ≤ β) {τ : ℝ} (h : Infl (wilson N hβ) τ) (hτ : 14 * τ < 1) :
    RH.OneBox.SmallBox N β := by
  set ω := wilson N hβ with hω
  -- one `s > 1` with `τ (s + 1/s + 12) < 1`
  set s := 2 - 14 * τ with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hα : τ * (s + s⁻¹ + 12) < 1 := by
    have h0 := h.nonneg
    have e : s + s⁻¹ ≤ 2 + (1 - 14 * τ) ^ 2 := by
      rw [← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ hs0, hs]
      nlinarith [mul_nonneg (sq_nonneg (1 - 14 * τ)) (by linarith : 0 ≤ 1 - 14 * τ)]
    calc τ * (s + s⁻¹ + 12) ≤ τ * (14 + (1 - 14 * τ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ < 1 := by nlinarith [mul_nonneg h0 (by linarith : 0 ≤ 1 - 14 * τ), sq_nonneg (1 - 14 * τ)]
  -- the exponent tends to zero
  set κ := 24 * (48 * s * (ω.c⁻¹) ^ 12) with hκ
  have ht : Tendsto (fun n : ℕ => κ * ((n : ℝ) ^ 3 / s ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 3 hs1).const_mul κ
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 80 by norm_num)))
  set n := M + 1 with hn
  have hlt := hM (n + 1) (by omega)
  refine ⟨n + 1, by omega, ?_⟩
  have : NeZero (2 * (n + 1)) := ⟨by omega⟩
  have : NeZero (n + 1) := ⟨by omega⟩
  have hd := trace_doubling (n := n) (L := 2 * (n + 1)) ω (by omega) h hs1.le hα
  rw [hω, kernelW_wilson hβ] at hd
  have hθ : nLinks (2 * (n + 1)) * theta ω s (n + 1) = κ * (((n + 1 : ℕ) : ℝ) ^ 3 / s ^ (n + 1)) := by
    have hnl : nLinks (2 * (n + 1)) = 24 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
      unfold nLinks
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ]
      push_cast; ring
    rw [hnl, hκ]; unfold theta; ring
  rw [← hω, hθ] at hd
  set θ := κ * (((n + 1 : ℕ) : ℝ) ^ 3 / s ^ (n + 1)) with hθd
  have e1 : cyclic (sliceHaar N (2 * (n + 1))) (transferKernel N (2 * (n + 1)) β) (n + n + 1 + 1) =
      RH.OneBox.boxZ N β (2 * (n + 1)) (2 * (n + 1)) (2 * (n + 1)) (2 * (n + 1)) := by
    have hcast : ∀ (m m' : ℕ) (hm : m + 1 = m') [NeZero m'], cyclic (sliceHaar N (2 * (n + 1))) (transferKernel N (2 * (n + 1)) β) (m + 1) =
        RH.OneBox.boxZ N β m' (2 * (n + 1)) (2 * (n + 1)) (2 * (n + 1)) := fun m m' hm _ => by
      subst hm; exact RH.OneBox.boxZ_cube N (2 * (n + 1)) β (m + 1)
    exact hcast (n + n + 1) (2 * (n + 1)) (by ring)
  have e2 : cyclic (sliceHaar N (2 * (n + 1))) (transferKernel N (2 * (n + 1)) β) (n + 1) =
      RH.OneBox.boxZ N β (n + 1) (2 * (n + 1)) (2 * (n + 1)) (2 * (n + 1)) := RH.OneBox.boxZ_cube N (2 * (n + 1)) β (n + 1)
  rw [e1, e2] at hd
  unfold RH.OneBox.boxDefect
  set Z1 := RH.OneBox.boxZ N β (n + 1) (2 * (n + 1)) (2 * (n + 1)) (2 * (n + 1)) with hZ1
  set Z2 := RH.OneBox.boxZ N β (2 * (n + 1)) (2 * (n + 1)) (2 * (n + 1)) (2 * (n + 1)) with hZ2
  have hZ : 0 < Z1 := RH.OneBox.siteZ_pos _ β
  have h1 : Real.exp (-θ) ≤ Z2 / Z1 ^ 2 := by
    rw [le_div_iff₀ (pow_pos hZ 2), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos θ)]
    exact hd
  have h2 := Real.add_one_le_exp (-θ)
  linarith

/-- **`SmallBox N β` for every `N` and `0 ≤ β ≤ 1/14`.** -/
theorem smallBox_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) : RH.OneBox.SmallBox N β :=
  smallBox_of_infl hβ (infl_floor _) (floor_fourteenth N hβ h)

/-- **The slab forgets its first slice, with a constant that counts only the links the observable reads.** -/
theorem slab_forget (ω : PlaqWeight N) (hL : 2 ≤ L) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1)
    {φ : (Lk n L → SUN N) → ℝ} (hφ : Continuous φ) (Λ : Finset (Lk n L)) (hΛ : ∀ i ∈ Λ, i.1 = Fin.last n) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hin : ∀ i ∈ Λ, ∀ z z' : Lk n L → SUN N, (∀ k, k ≠ i → z k = z' k) → |φ z - φ z'| ≤ ℓ)
    (hout : ∀ i ∉ Λ, ∀ z z' : Lk n L → SUN N, (∀ k, k ≠ i → z k = z' k) → φ z = φ z') (y y' : Lk n L → SUN N) :
    |mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rho ω (ov (later n L) y z)) (fun z => φ (ov (later n L) y z)) -
      mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rho ω (ov (later n L) y' z))
        fun z => φ (ov (later n L) y' z)| ≤ 2 * (Λ.card * ℓ / s ^ n) := by
  let g : Lk n L → ℝ := fun i => if i ∈ Λ then ℓ else 0
  have hg0 : ∀ k, 0 ≤ g k := fun k => by simp only [g]; split_ifs <;> simp [hℓ0]
  have hosc : OscBound (X := fun _ : Lk n L => SUN N) φ g := fun i z z' hz => by
    simp only [g]
    split_ifs with hi
    · exact hin i hi z z' hz
    · rw [hout i hi z z' hz, sub_self, abs_zero]
  have h1 := slab_decay (n := n) ω hL h hs hα hφ hosc hg0 y y'
  have hm : mass (wt s) g = Λ.card * ℓ := by
    unfold mass
    simp only [g, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_congr rfl fun i hi => by
      rw [show wt s i = 1 by unfold wt; rw [hΛ i hi]; simp, one_mul], Finset.sum_const, nsmul_eq_mul]
  rw [hm] at h1
  exact h1

end RH.SpectralWeight

#print axioms RH.SpectralWeight.cross_ratio
#print axioms RH.SpectralWeight.trace_doubling
#print axioms RH.SpectralWeight.smallBox_fourteenth
#print axioms RH.SpectralWeight.slab_forget
