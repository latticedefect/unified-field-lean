import Vendor.Whole.Dec25.SpectralWeight.DoublingDefect
import Vendor.Whole.Dec25.FixedBox.TwoDDoubling
import Vendor.Whole.Dec25.YmChainJoins.LoopCut
import Vendor.Whole.Dec23.OneBox.FluxThree
import Vendor.Whole.Dec25.WeakCoupling.BlockGap

/-!
# The one-step hypothesis in purity: blocking keeps the box condensed

Tom, 2026-12-27: "Yes, step 2"; the plan of the day: state the purity form of the one-step hypothesis, show that it gives the
gap, and test it in two dimensions, where blocking is exact.

**Used by name.** `RH.OneBox.SmallBox`, `boxDefect`, `boxZ_cube`, `uniformGap_of_smallBox`, `twAt_pos`; the plaquette weights
`RH.HurwitzGauge.PlaqWeight` and their kernels `kernelW` (`kernelW_wilson`, `kernelW_pos`); `RH.SpectralWeight.trace_doubling`
(the doubling defect of the slab from the influence of one plaquette) and the computation in `smallBox_of_infl`; the traces
`RH.TransferOperator.cyclic`, `iter`, `comp`, `cyclic_eq_iter`, `RH.YmChainJoins.iter_add`; in two dimensions
`RH.FixedBox.ker2`, `dec2`, `join2`, `two_steps`, `integral_join2`.

**New here.**
* `defW ω n`: the box defect of the 4D lattice with the plaquette weight `ω` at the box `L₀ = n + 1`, `1 − Tr T^{2L₀}/(Tr T^{L₀})²`
  on the slice of side `2L₀`; **`defW_wilson`**: for Wilson's weight it is `boxDefect N β (n + 1)`. **`defW_le_of_infl`**: for any
  weight whose influence `τ` has `τ (s + 1/s + 12) < 1`, `defW ω n ≤ κ (n + 1)³/s^{n+1}`: a flat weight's box can be made as pure as
  wanted by enlarging it.
* **`PurityStep ω ω' C n₀`**: for every `m ≥ n₀`, the defect of `ω` at the doubled box is at most `C` times that of the coarse weight
  `ω'`: `defW ω (2m + 1) ≤ C · defW ω' m`. The box `2m + 2` of the fine theory against the box `m + 1` of the blocked one.
* **`defW_chain`**: `K` such steps give `defW ω₀ (up K n) ≤ (∏ C_i) · defW ω_K n`, `up K n + 1 = 2^K (n + 1)`.
* **`smallBox_of_purityChain`**, **`uniformGap_of_purityChain`**: from Wilson's weight at `β`, a chain of `K` purity steps ending at a
  weight of small influence (`14 τ < 1`) gives `SmallBox N β`, so the uniform gap at `β`. The constants `C_i` may be anything
  finite and may depend on `β`: the coarse box is enlarged until its defect beats their product.
* **`MKPurity hβ`** (a hypothesis): the purity step along the Migdal–Kadanoff flow `mkChain` (Wilson's weight, then the
  renormalised blocked weights) at every step before the entry `blockSteps hβ`; **`uniformGap_of_mkPurity`**: it gives the gap of
  Wilson's theory at `β` (with at least one step, `entered_blockSteps` and `infl_floor` for the flat end).
* **Two dimensions** (`trace2D`, `purityStep2D`): two steps of `ω` on the side `2m` have the trace of one step of `dec2 ω` on the
  side `m` (`cyclic_double`, `cyclic_pull`), so the 2D box defect of `ω` at the box `2p` **equals** that of `dec2 ω` at the box `p`:
  the purity step holds with `C = 1`, exactly.

**Test for triviality.** `defW_chain` is an induction and `smallBox_of_purityChain` the bound of `trace_doubling` carried along it;
all the content about the 4D lattice at weak coupling is in `PurityStep`, which is not proved here. In two dimensions the step is an
identity, because blocking is exact there (`two_steps`). What the purity form changes against `OneStepAbove` (ratios, a loss
`(1 − η)` per step, products bounded below uniformly in `β`): here nothing is asked uniformly in `β` and the prefactors are free, but
the exponents may not be lost. If the fine box's defect falls like `e^{−2m_f ℓ}` and the coarse one's like `e^{−m_c ℓ}` (masses in
the lattice units of each), a constant `C` for all large `ℓ` needs `m_c ≤ 2 m_f`: blocking must not raise the mass in physical
units (my arithmetic, not a Lean statement). The step from a fixed weight is one statement on one pair of lattices.

What is not here: `PurityStep` for the Migdal–Kadanoff flow in four dimensions (steps 3 and 4 of the plan), and the invariance of
`defW` under the renormalisation of a weight.
-/

set_option autoImplicit false

namespace RH.BoxPurity

open MeasureTheory Filter Topology RH.TransferOperator RH.HurwitzGauge RH.SpectralWeight

/-! ## 0. Traces of kernels: a change of index, positivity, two steps as one, and a pull-back -/

section kernel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem cyclic_congr (K : C(X × X, ℝ)) {a b : ℕ} (h : a = b) [NeZero a] [NeZero b] : cyclic μ K a = cyclic μ K b := by
  subst h; rfl

theorem cyclic_pos {K : C(X × X, ℝ)} (hK : ∀ p, 0 < K p) (n : ℕ) : 0 < cyclic μ K (n + 1) := by
  rw [cyclic_eq_iter]
  have h := RH.OneBox.twAt_pos (μ := μ) hK continuous_id (n + 1)
  simpa [RH.OneBox.twAt] using h

/-- **`t + 1` steps of `K ⋆ K` are `2t + 2` steps of `K`.** -/
theorem iter_comp_self (K : C(X × X, ℝ)) (t : ℕ) : iter μ (comp μ K K) t = iter μ K (2 * t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext ⟨x, y⟩
    show ∫ z, comp μ K K (x, z) * iter μ (comp μ K K) t (z, y) ∂μ = iter μ K (2 * (t + 1) + 1) (x, y)
    rw [ih, show 2 * (t + 1) + 1 = 1 + (2 * t + 1) + 1 by ring, RH.YmChainJoins.iter_add μ K 1 (2 * t + 1) x y]
    rfl

theorem cyclic_double (K : C(X × X, ℝ)) (t : ℕ) [NeZero (2 * (t + 1))] :
    cyclic μ K (2 * (t + 1)) = cyclic μ (comp μ K K) (t + 1) := by
  rw [cyclic_congr μ K (show 2 * (t + 1) = (2 * t + 1) + 1 by ring), cyclic_eq_iter, cyclic_eq_iter, iter_comp_self]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure Y) [IsProbabilityMeasure ν] (j : C(X, Y)) (hj : ∀ F : C(Y, ℝ), ∫ u, F (j u) ∂μ = ∫ v, F v ∂ν)
  {KA : C(X × X, ℝ)} {KB : C(Y × Y, ℝ)} (hK : ∀ s s', KA (s, s') = KB (j s, j s'))

include hj hK in
/-- A kernel pulled back along a map that carries `μ` to `ν` has the pulled-back iterates. -/
theorem iter_pull (t : ℕ) (s s' : X) : iter μ KA t (s, s') = iter ν KB t (j s, j s') := by
  induction t generalizing s with
  | zero => exact hK s s'
  | succ t ih =>
    show ∫ z, KA (s, z) * iter μ KA t (z, s') ∂μ = ∫ v, KB (j s, v) * iter ν KB t (v, j s') ∂ν
    simp only [hK, ih]
    exact hj ⟨fun v => KB (j s, v) * iter ν KB t (v, j s'),
      (KB.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((iter ν KB t).continuous.comp (continuous_id.prodMk continuous_const))⟩

include hj hK in
/-- **And the same traces.** -/
theorem cyclic_pull (t : ℕ) : cyclic μ KA (t + 1) = cyclic ν KB (t + 1) := by
  rw [cyclic_eq_iter, cyclic_eq_iter]
  simp only [iter_pull μ ν j hj hK]
  exact hj ⟨fun v => iter ν KB t (v, v), (iter ν KB t).continuous.comp (continuous_id.prodMk continuous_id)⟩

end kernel

/-! ## 1. Two dimensions: the purity step is exact -/

/-- **Two steps on the side `2m` with `ω` have the trace of one step on the side `m` with `dec2 ω`.** -/
theorem trace2D (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] (t : ℕ) [NeZero (2 * (t + 1))] :
    cyclic (YMCentre.Toy2D.sliceHaar (2 * m)) (RH.FixedBox.ker2 ω (2 * m)) (2 * (t + 1)) =
      cyclic (YMCentre.Toy2D.sliceHaar m) (RH.FixedBox.ker2 (RH.FixedBox.dec2 ω) m) (t + 1) := by
  rw [cyclic_double]
  refine cyclic_pull _ _ (RH.FixedBox.join2 m) (fun F => ?_) (fun s s' => RH.FixedBox.two_steps m ω s s') t
  have h := RH.FixedBox.integral_join2 m F
  simpa using h

/-- The purity defect of the 2D box of side `L` at the periods `p` and `2p`. -/
noncomputable def def2D (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (p : ℕ) [NeZero p] [NeZero (2 * p)] : ℝ :=
  1 - cyclic (YMCentre.Toy2D.sliceHaar L) (RH.FixedBox.ker2 ω L) (2 * p) /
    cyclic (YMCentre.Toy2D.sliceHaar L) (RH.FixedBox.ker2 ω L) p ^ 2

/-- **In two dimensions blocking keeps the purity exactly**: the box of side `2m` at the periods `2p`, `4p` with `ω` has the defect of
the box of side `m` at the periods `p`, `2p` with `dec2 ω`. The purity step with `C = 1`. -/
theorem purityStep2D (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] (t : ℕ) [NeZero (2 * (t + 1))]
    [NeZero (2 * (2 * (t + 1)))] :
    def2D ω (2 * m) (2 * (t + 1)) = def2D (RH.FixedBox.dec2 ω) m (t + 1) := by
  have : NeZero (2 * ((2 * t + 1) + 1)) := ⟨by omega⟩
  have h2 : cyclic (YMCentre.Toy2D.sliceHaar (2 * m)) (RH.FixedBox.ker2 ω (2 * m)) (2 * (2 * (t + 1))) =
      cyclic (YMCentre.Toy2D.sliceHaar m) (RH.FixedBox.ker2 (RH.FixedBox.dec2 ω) m) (2 * (t + 1)) := by
    rw [cyclic_congr _ _ (show 2 * (2 * (t + 1)) = 2 * ((2 * t + 1) + 1) by ring), trace2D ω m (2 * t + 1)]
    exact cyclic_congr _ _ (by ring)
  unfold def2D
  rw [trace2D ω m t, h2]

/-! ## 2. Four dimensions: the defect of a weighted box -/

variable {N : ℕ}

/-- **The box defect of the 4D lattice with the plaquette weight `ω`** at the box `L₀ = n + 1`: `1 − Tr T^{2L₀}/(Tr T^{L₀})²` on the
slice of side `2L₀`. -/
noncomputable def defW (ω : PlaqWeight N) (n : ℕ) : ℝ :=
  haveI : NeZero (2 * (n + 1)) := ⟨by omega⟩
  1 - cyclic (sliceHaar N (2 * (n + 1))) (kernelW ω (2 * (n + 1))) (2 * (n + 1)) /
    cyclic (sliceHaar N (2 * (n + 1))) (kernelW ω (2 * (n + 1))) (n + 1) ^ 2

/-- **For Wilson's weight it is the box defect of `RH.OneBox`.** -/
theorem defW_wilson {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : defW (wilson N hβ) n = RH.OneBox.boxDefect N β (n + 1) := by
  have : NeZero (2 * (n + 1)) := ⟨by omega⟩
  have hcast : ∀ (m m' : ℕ) (hm : m + 1 = m') [NeZero m'],
      cyclic (sliceHaar N (2 * (n + 1))) (transferKernel N (2 * (n + 1)) β) m' =
        RH.OneBox.boxZ N β m' (2 * (n + 1)) (2 * (n + 1)) (2 * (n + 1)) := fun m m' hm _ => by
    subst hm; exact RH.OneBox.boxZ_cube N (2 * (n + 1)) β (m + 1)
  unfold defW RH.OneBox.boxDefect
  rw [kernelW_wilson hβ, hcast (2 * n + 1) (2 * (n + 1)) (by ring), hcast n (n + 1) rfl]

/-- **A flat weight's box is as pure as wanted**: `defW ω n ≤ κ (n + 1)³/s^{n+1}` when `τ (s + 1/s + 12) < 1`. -/
theorem defW_le_of_infl (ω : PlaqWeight N) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1) (n : ℕ) :
    defW ω n ≤ 24 * (48 * s * (ω.c⁻¹) ^ 12) * (((n + 1 : ℕ) : ℝ) ^ 3 / s ^ (n + 1)) := by
  have : NeZero (2 * (n + 1)) := ⟨by omega⟩
  have hd := trace_doubling (n := n) (L := 2 * (n + 1)) ω (by omega) h hs hα
  have hθ : nLinks (2 * (n + 1)) * theta ω s (n + 1) =
      24 * (48 * s * (ω.c⁻¹) ^ 12) * (((n + 1 : ℕ) : ℝ) ^ 3 / s ^ (n + 1)) := by
    have hnl : nLinks (2 * (n + 1)) = 24 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
      unfold nLinks
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ]
      push_cast; ring
    rw [hnl]; unfold theta; ring
  rw [hθ, cyclic_congr _ _ (show n + n + 1 + 1 = 2 * (n + 1) by ring)] at hd
  set θ := 24 * (48 * s * (ω.c⁻¹) ^ 12) * (((n + 1 : ℕ) : ℝ) ^ 3 / s ^ (n + 1))
  set A := cyclic (sliceHaar N (2 * (n + 1))) (kernelW ω (2 * (n + 1))) (n + 1) with hA
  set B := cyclic (sliceHaar N (2 * (n + 1))) (kernelW ω (2 * (n + 1))) (2 * (n + 1)) with hB
  have hA0 : 0 < A := cyclic_pos _ (kernelW_pos ω) n
  have h1 : Real.exp (-θ) ≤ B / A ^ 2 := by
    rw [le_div_iff₀ (pow_pos hA0 2), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos θ)]
    exact hd
  have h2 := Real.add_one_le_exp (-θ)
  show 1 - B / A ^ 2 ≤ θ
  linarith

/-! ## 3. The purity step, and the chain from Wilson's weight to a flat one -/

/-- **One blocking step, in purity**: for every `m ≥ n₀`, the fine theory's box `2m + 2` is at most `C` times as impure as the
coarse theory's box `m + 1`. -/
def PurityStep (ω ω' : PlaqWeight N) (C : ℝ) (n₀ : ℕ) : Prop := ∀ m, n₀ ≤ m → defW ω (2 * m + 1) ≤ C * defW ω' m

/-- The box index after `k` doublings: `up k n + 1 = 2^k (n + 1)`. -/
def up : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => 2 * up k n + 1

theorem le_up (k n : ℕ) : n ≤ up k n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => show n ≤ 2 * up k n + 1; omega

theorem up_succ (k n : ℕ) : up k n + 1 = 2 ^ k * (n + 1) := by
  induction k with
  | zero => simp [up]
  | succ k ih => show 2 * up k n + 1 + 1 = 2 ^ (k + 1) * (n + 1); rw [pow_succ]; nlinarith

/-- **The chain**: `K` purity steps carry the coarse defect to the fine one, multiplied by the product of the constants. -/
theorem defW_chain (k : ℕ) : ∀ (ω : ℕ → PlaqWeight N) (C : ℕ → ℝ) (n₀ : ℕ), (∀ i, 0 ≤ C i) →
    (∀ i < k, PurityStep (ω i) (ω (i + 1)) (C i) n₀) →
      ∀ n, n₀ ≤ n → defW (ω 0) (up k n) ≤ (∏ i ∈ Finset.range k, C i) * defW (ω k) n := by
  induction k with
  | zero => intro ω C n₀ _ _ n _; simp [up]
  | succ k ih =>
    intro ω C n₀ hC hst n hn
    have h1 := ih (fun i => ω (i + 1)) (fun i => C (i + 1)) n₀ (fun i => hC (i + 1))
      (fun i hi => hst (i + 1) (by omega)) n hn
    have h0 := hst 0 (by omega) (up k n) ((le_up k n).trans' hn)
    simp only [zero_add] at h0 h1
    show defW (ω 0) (2 * up k n + 1) ≤ (∏ i ∈ Finset.range (k + 1), C i) * defW (ω (k + 1)) n
    rw [Finset.prod_range_succ']
    calc defW (ω 0) (2 * up k n + 1) ≤ C 0 * defW (ω 1) (up k n) := h0
      _ ≤ C 0 * ((∏ i ∈ Finset.range k, C (i + 1)) * defW (ω (k + 1)) n) := mul_le_mul_of_nonneg_left h1 (hC 0)
      _ = (∏ i ∈ Finset.range k, C (i + 1)) * C 0 * defW (ω (k + 1)) n := by ring

/-- **A chain of purity steps from Wilson's weight to a flat weight gives the one box.** The constants are any finite numbers; the
coarse box is enlarged until its defect beats their product. -/
theorem smallBox_of_purityChain {β : ℝ} (hβ : 0 ≤ β) (ω : ℕ → PlaqWeight N) (hω0 : ω 0 = wilson N hβ) (K : ℕ)
    (C : ℕ → ℝ) (n₀ : ℕ) (hC : ∀ i, 0 ≤ C i) (hst : ∀ i < K, PurityStep (ω i) (ω (i + 1)) (C i) n₀) {τ : ℝ}
    (hinf : Infl (ω K) τ) (hτ : 14 * τ < 1) : RH.OneBox.SmallBox N β := by
  -- one `s > 1` with `τ (s + 1/s + 12) < 1`, as in `smallBox_of_infl`
  set s := 2 - 14 * τ with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hα : τ * (s + s⁻¹ + 12) < 1 := by
    have h0 := hinf.nonneg
    have e : s + s⁻¹ ≤ 2 + (1 - 14 * τ) ^ 2 := by
      rw [← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ hs0, hs]
      nlinarith [mul_nonneg (sq_nonneg (1 - 14 * τ)) (by linarith : 0 ≤ 1 - 14 * τ)]
    calc τ * (s + s⁻¹ + 12) ≤ τ * (14 + (1 - 14 * τ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ < 1 := by nlinarith [mul_nonneg h0 (by linarith : 0 ≤ 1 - 14 * τ), sq_nonneg (1 - 14 * τ)]
  set P := ∏ i ∈ Finset.range K, C i with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hC i
  set κ := 24 * (48 * s * ((ω K).c⁻¹) ^ 12) with hκ
  have ht : Tendsto (fun n : ℕ => P * (κ * ((n : ℝ) ^ 3 / s ^ n))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 3 hs1).const_mul κ).const_mul P
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 80 by norm_num)))
  set n := max n₀ (M + 1) with hn
  have hlt := hM (n + 1) (by omega)
  have hchain := defW_chain K ω C n₀ hC hst n (le_max_left _ _)
  have hflat := defW_le_of_infl (ω K) hinf hs1.le hα n
  have hd : defW (ω 0) (up K n) < 1 / 80 := by
    calc defW (ω 0) (up K n) ≤ P * defW (ω K) n := hchain
      _ ≤ P * (κ * (((n + 1 : ℕ) : ℝ) ^ 3 / s ^ (n + 1))) := mul_le_mul_of_nonneg_left hflat hP0
      _ < 1 / 80 := hlt
  rw [hω0, defW_wilson hβ] at hd
  exact ⟨up K n + 1, by have := le_up K n; omega, hd⟩

/-- **And the uniform gap at `β`.** -/
theorem uniformGap_of_purityChain {β : ℝ} (hβ : 0 ≤ β) (ω : ℕ → PlaqWeight N) (hω0 : ω 0 = wilson N hβ) (K : ℕ)
    (C : ℕ → ℝ) (n₀ : ℕ) (hC : ∀ i, 0 ≤ C i) (hst : ∀ i < K, PurityStep (ω i) (ω (i + 1)) (C i) n₀) {τ : ℝ}
    (hinf : Infl (ω K) τ) (hτ : 14 * τ < 1) : UniformGap N β :=
  RH.OneBox.uniformGap_of_smallBox hβ (smallBox_of_purityChain hβ ω hω0 K C n₀ hC hst hinf hτ)

/-! ## 4. The Migdal–Kadanoff flow: the open input in purity -/

open RH.WeakCoupling

/-- The weights of the Migdal–Kadanoff flow from Wilson's weight at `β`: Wilson's weight, then the renormalised blocked weights. -/
noncomputable def mkChain {β : ℝ} (hβ : 0 ≤ β) : ℕ → PlaqWeight 2
  | 0 => wilson 2 hβ
  | i + 1 => renorm (mkStep^[i + 1] (wilson 2 hβ))

/-- **The open input in purity, for the Migdal–Kadanoff flow** (a hypothesis, not proved): every step before the entry into the
region of the gap keeps the box condensed up to a finite factor. -/
def MKPurity {β : ℝ} (hβ : 0 ≤ β) : Prop :=
  ∃ (C : ℕ → ℝ) (n₀ : ℕ), (∀ i, 0 ≤ C i) ∧ ∀ i < blockSteps hβ, PurityStep (mkChain hβ i) (mkChain hβ (i + 1)) (C i) n₀

/-- **The gap of Wilson's theory at `β` from the purity of the blocking steps.** At least one step is assumed; with none, Wilson's
weight is already in the region of the gap. -/
theorem uniformGap_of_mkPurity {β : ℝ} (hβ : 0 ≤ β) (hK : 1 ≤ blockSteps hβ) (h : MKPurity hβ) : UniformGap 2 β := by
  obtain ⟨C, n₀, hC, hst⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, blockSteps hβ = k + 1 := ⟨blockSteps hβ - 1, by omega⟩
  have hE := entered_blockSteps hβ
  rw [hk] at hE hst
  exact uniformGap_of_purityChain hβ (mkChain hβ) rfl (k + 1) C n₀ hC hst (infl_floor _) hE

end RH.BoxPurity

#print axioms RH.BoxPurity.iter_comp_self
#print axioms RH.BoxPurity.cyclic_pull
#print axioms RH.BoxPurity.trace2D
#print axioms RH.BoxPurity.purityStep2D
#print axioms RH.BoxPurity.defW_wilson
#print axioms RH.BoxPurity.defW_le_of_infl
#print axioms RH.BoxPurity.defW_chain
#print axioms RH.BoxPurity.smallBox_of_purityChain
#print axioms RH.BoxPurity.uniformGap_of_purityChain
#print axioms RH.BoxPurity.uniformGap_of_mkPurity
