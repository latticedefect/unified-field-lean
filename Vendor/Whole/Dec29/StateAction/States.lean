import Vendor.Whole.Dec29.StateAction.Kernel
import Vendor.Whole.Dec29.StateAction.Lowest
import Vendor.Whole.Dec29.ActionBound.Step
import Vendor.Whole.Dec25.YmChainJoins.SliceRatio

/-!
# The action difference over the states of the box, and the one state that has to be bounded

Tom, 2026-12-29: "Spectral form. Write the difference over the excited states of the box and see what must be bounded".

**The action of a state.** `actOp N L β` is the transfer operator with the action of one time step inserted. **`hasDerivAt_transfer`**: it is minus the derivative of the transfer operator in `β`. `stateAct N L β v = ⟪v, actOp v⟫/⟪v, T v⟫` is the mean action of one time step in the state `v`.

**The sum.** With the eigenvalues `λ_i` of the transfer operator on the slice `(2a)³`, the weight of the state `i` on the box is `p_i = λ_i^a/Z(a)`, and on the doubled box `q_i = λ_i^{2a}/Z(2a)`.
* `meanAct_states`: the mean action of a box of period `n` is `n ∑ p_i s_i`, `s_i` the action of the state `i`.
* **`actDiff_states`**: `actDiff N β a = 2a ∑ (p_i − q_i)(s_0 − s_i)`. The vacuum drops out, and with it the volume: what is left is by how much an excited state has less action than the vacuum.

**What must be bounded.** `s_0 − s_i` is the rate at which the mass `log (λ_0/λ_i)` falls when `β` grows. So the size of the box is not in the problem: `LowestBound N L r β` asks it of one state, a lowest excited one: `s_0 − s_v ≤ r · log (Λ/σ)`, its deficit of action at most `r` times its own mass.
* **`mass_falls`**: with this from `β₁` to `β`, a mass `δ` at `β₁` leaves at least `δ e^{−(ρ β − ρ β₁)}`, `ρ' = r`, on every slice where it holds.
* **`gap_of_lowest`**: for `SU(2)`, one `R` for every `β ≥ 2/5` and every side from some `L₀` on gives `UniformGap 2 β` at every `β ≥ 0`. `gap_of_lowest_su`: for every `SU(N)`, one `R` on each bounded range from `1/14` on.
* **`mass_in_units`**: with a spacing `ε`, and `r = −ε'/ε`, the rate at which the spacing falls, the mass is at least `Δ ε(β)` with one `Δ > 0`: the gap in the units of the continuum. A step at a fixed fall cannot follow the running coupling; here the rate may run. **`twoLoop_of_lowest`**: with the two-loop spacing `β^p e^{−γβ}` and the rate `γ − p/β + c/β²`.
* **`no_gap_breaks`**: where the gap ends, the deficit of action of the lowest state passes every multiple of its mass.

**Triviality check.** The hypothesis is about one coupling at a time and is not the conclusion: it is a matrix element. Where the lowest mass has a derivative in `β`, it says `−d(mass)/dβ ≤ r · mass`, no more. What is proved is that nothing else is needed: no bound on the other states, on the number of
states or on the volume, and no derivative of an eigenvalue (`slope_lt`). On a bounded range of `β` it is not known here to follow from the gap, unlike `ActionBound`.

**Light.** A free photon on a slice of side `L` has the mass `2π/L` at every `β`, so its deficit is `0` and the bound holds; it has no start (by hand). Compact light has the start and a massless phase, so on the way to it the bound fails for every `R` (`no_gap_breaks` is `lowest` turned round, and `lowest` holds
for any family of operators).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.StateAction

open MeasureTheory StatementsV3 Filter Topology Real Set RH.TransferOperator RH.OneBox RH.ActionBound

/-! ## The transfer operator moves with the action of one time step -/

section act

variable {N L : ℕ} [NeZero L]

/-- The action of one time step: the plaquettes between two slices, and half of each slice. -/
def stepE (q : (SliceConfig N L × SliceConfig N L) × SliceGauge N L) : ℝ := sliceAction q.1.1 / 2 + timeAction q.1.1 q.2 q.1.2 + sliceAction q.1.2 / 2

theorem continuous_stepE : Continuous (stepE (N := N) (L := L)) :=
  (((continuous_sliceAction.comp (continuous_fst.comp continuous_fst)).div_const 2).add continuous_timeAction).add ((continuous_sliceAction.comp (continuous_snd.comp continuous_fst)).div_const 2)

theorem transferKernel_eq (β : ℝ) (p : SliceConfig N L × SliceConfig N L) : transferKernel N L β p = ∫ W, exp (-(β * stepE (p, W))) ∂gaugeHaar N L := by
  show exp (-(β / 2 * sliceAction p.1)) * linkKernel β p.1 p.2 * exp (-(β / 2 * sliceAction p.2)) = _
  unfold linkKernel
  rw [← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show exp _ * exp _ * exp _ = exp _
  rw [← exp_add, ← exp_add]
  congr 1
  unfold stepE; ring

/-- **The transfer kernel with the action of the time step inserted.** -/
def actKernel (N L : ℕ) [NeZero L] (β : ℝ) : C(SliceConfig N L × SliceConfig N L, ℝ) := insKer (gaugeHaar N L) continuous_stepE β

theorem actKernel_apply (β : ℝ) (p : SliceConfig N L × SliceConfig N L) : actKernel N L β p = ∫ W, stepE (p, W) * exp (-(β * stepE (p, W))) ∂gaugeHaar N L := insKer_apply _ _ _

theorem hasDerivAt_transferKernel (β : ℝ) : HasDerivAt (transferKernel N L) (-actKernel N L β) β := hasDerivAt_insKer (ν := gaugeHaar N L) continuous_stepE transferKernel_eq β

/-- The transfer operator with the action of one time step inserted. -/
def actOp (N L : ℕ) [NeZero L] (β : ℝ) : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L) := kerOp (sliceHaar N L) (actKernel N L β)

theorem kerOp_neg_act (β : ℝ) : kerOp (sliceHaar N L) (-actKernel N L β) = -actOp N L β := (kerOpL (sliceHaar N L)).map_neg _

/-- **The derivative of the transfer operator in the coupling is the inserted action.** -/
theorem hasDerivAt_transfer (β : ℝ) : HasDerivAt (fun s => transfer N L s) (-actOp N L β) β :=
  (hasDerivAt_kerOp (sliceHaar N L) (hasDerivAt_transferKernel β)).congr_deriv (kerOp_neg_act β)

/-- **The mean action of one time step in the state `v`.** -/
def stateAct (N L : ℕ) [NeZero L] (β : ℝ) (v : L2 (sliceHaar N L)) : ℝ := inner ℝ v (actOp N L β v) / inner ℝ v (transfer N L β v)

theorem stateAct_eig {β : ℝ} {v : L2 (sliceHaar N L)} {c : ℝ} (hv : ‖v‖ = 1) (he : transfer N L β v = c • v) : stateAct N L β v = inner ℝ v (actOp N L β v) / c := by
  unfold stateAct
  rw [he, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]

/-! ## The mean action over the states -/

/-- The derivative of the partition function over the states. -/
theorem hasSum_act {ι : Type} (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) {ls : ι → ℝ} {β : ℝ} (he : ∀ i, transfer N L β (e i) = ls i • e i) {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun i => n * ls i ^ (n - 1) * inner ℝ (e i) (actOp N L β (e i))) (meanAct N (boxSh n L L L) β * boxZ N β n L L L) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : Countable ι := countable_of_orthonormal e.orthonormal
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := hasDerivAt_cyclic (sliceHaar N L) (hasDerivAt_transferKernel (N := N) (L := L) β) (m + 1)
  have h2 : HasDerivAt (fun s => boxZ N s (m + 2) L L L) (∫ x, iterD (sliceHaar N L) (transferKernel N L β) (-actKernel N L β) (m + 1) (x, x) ∂sliceHaar N L) β :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (boxZ_cube N L s (m + 2)).symm)
  have h3 := h2.unique (hasDerivAt_siteZ (N := N) (boxSh (m + 2) L L L) β)
  have h4 := hasSum_cyclicD (sliceHaar N L) e (K' := -actKernel N L β) (transferKernel_symm β) he m
  rw [h3] at h4
  have h5 := h4.neg
  rw [neg_neg] at h5
  have h6 : meanAct N (boxSh (m + 2) L L L) β * boxZ N β (m + 2) L L L = ∫ U : (Fin (m + 2) × Fin L × Fin L × Fin L) → Fin 4 → SUN N, act4 (boxSh (m + 2) L L L) U * exp (-(β * act4 (boxSh (m + 2) L L L) U)) ∂Measure.pi fun _ => Measure.pi fun _ : Fin 4 => sunHaar N :=
    div_mul_cancel₀ _ (siteZ_pos _ β).ne'
  rw [h6]
  refine h5.congr_fun fun i => ?_
  rw [kerOp_neg_act, ContinuousLinearMap.neg_apply, inner_neg_right, show m + 2 - 1 = m + 1 by omega]
  push_cast; ring

/-- **The mean action of a box is the action of its states, with their weights.** -/
theorem meanAct_states {ι : Type} (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) {ls : ι → ℝ} {β : ℝ} (he : ∀ i, transfer N L β (e i) = ls i • e i) {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun i => n * (ls i ^ n / boxZ N β n L L L) * stateAct N L β (e i)) (meanAct N (boxSh n L L L) β) := by
  have hZ : boxZ N β n L L L ≠ 0 := (siteZ_pos _ β).ne'
  have h := (hasSum_act e he hn).div_const (boxZ N β n L L L)
  rw [mul_div_cancel_right₀ _ hZ] at h
  refine h.congr_fun fun i => ?_
  rw [stateAct_eig (e.orthonormal.1 i) (he i)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega]
  by_cases h0 : ls i = 0
  · rw [h0]; simp
  · field_simp
    ring

end act

/-- **The action difference over the states of the box**: `2a ∑ (p_i − q_i)(s_0 − s_i)`, with the weights `p_i` on the box and `q_i` on the doubled box, and the actions `s_i` of the states. It holds for any reference state; it is read with the vacuum. -/
theorem actDiff_states {N : ℕ} {β : ℝ} {a : ℕ} [NeZero (2 * a)] (ha : 2 ≤ a) {ι : Type} (e : HilbertBasis ι ℝ (L2 (sliceHaar N (2 * a)))) {ls : ι → ℝ} (he : ∀ i, transfer N (2 * a) β (e i) = ls i • e i)
    (hs : ∀ m, 2 ≤ m → HasSum (fun i => ls i ^ m) (boxZ N β m (2 * a) (2 * a) (2 * a))) (i₀ : ι) :
    HasSum (fun i => 2 * a * (ls i ^ a / boxZ N β a (2 * a) (2 * a) (2 * a) - ls i ^ (2 * a) / boxZ N β (2 * a) (2 * a) (2 * a) (2 * a)) * (stateAct N (2 * a) β (e i₀) - stateAct N (2 * a) β (e i))) (actDiff N β a) := by
  have h2a : 2 ≤ 2 * a := by omega
  have w : ∀ m, 2 ≤ m → HasSum (fun i => ls i ^ m / boxZ N β m (2 * a) (2 * a) (2 * a)) 1 := fun m hm => by
    have h := (hs m hm).div_const (boxZ N β m (2 * a) (2 * a) (2 * a))
    rwa [div_self (show boxZ N β m (2 * a) (2 * a) (2 * a) ≠ 0 from (siteZ_pos _ β).ne')] at h
  have h1 := ((w a ha).sub (w (2 * a) h2a)).mul_left (2 * a * stateAct N (2 * a) β (e i₀))
  have h2 := (meanAct_states e he h2a).sub ((meanAct_states e he ha).mul_left 2)
  rw [sub_self, mul_zero] at h1
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr_fun fun i => ?_
  push_cast; ring

/-! ## The vacuum and the lowest excited state exist -/

theorem low_of_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} (e : HilbertBasis ι ℝ H) {T : H →L[ℝ] H} (hT : Sym T) {ls : ι → ℝ} (he : ∀ i, T (e i) = ls i • e i) {i₀ : ι} (h0 : 0 < ls i₀) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < ls i₀)
    (hnn : ∀ i, 0 ≤ ls i) (hle : ∀ i, i ≠ i₀ → ls i ≤ s) (hat : s = 0 ∨ ∃ i, i ≠ i₀ ∧ ls i = s) : Low T (ls i₀) s (e i₀) := by
  have hei : ∀ i (g : H), inner ℝ (e i) (T g) = ls i * inner ℝ (e i) g := fun i g => by rw [← hT, he, real_inner_smul_left]
  have hnorm : ∀ g : H, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  refine ⟨⟨h0, hs0, hs1.le, e.orthonormal.1 i₀, he i₀, fun f hf => ?_⟩, hs1, ?_⟩
  · refine le_of_sq_le_sq ?_ (mul_nonneg hs0 (norm_nonneg f))
    rw [mul_pow]
    refine hasSum_le (fun i => ?_) (hnorm (T f)) ((hnorm f).mul_left (s ^ 2))
    rw [hei, mul_pow]
    by_cases hi : i = i₀
    · rw [hi, hf]; simp
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i hi) 2) (sq_nonneg _)
  · rcases hat with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e i, e.orthonormal.1 i, e.orthonormal.2 (Ne.symm hi), by rw [he, h]⟩

theorem sym_transfer (N L : ℕ) [NeZero L] (β : ℝ) : Sym (transfer N L β) := fun x y => transfer_symm N L β x y

/-- **At every `β ≥ 0` and every side the transfer operator has a vacuum and a lowest excited level.** -/
theorem transfer_low (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) : ∃ Λ s Ω, Low (transfer N L β) Λ s Ω := by
  obtain ⟨r, hr0, hr1, hr⟩ := transfer_hasRatio N L hβ
  obtain ⟨ι, e, ls, i₀, hnn, he, h0, hle, hs⟩ := RH.YmChainJoins.spectrum_of_hasRatio hβ hr1 hr
  by_cases hz : ∀ i, i ≠ i₀ → ls i = 0
  · exact ⟨_, 0, _, low_of_basis e (sym_transfer N L β) he h0 le_rfl h0 hnn (fun i hi => (hz i hi).le) (Or.inl rfl)⟩
  · push Not at hz
    obtain ⟨j, hj, hj0⟩ := hz
    have hj1 : 0 < ls j := lt_of_le_of_ne (hnn j) (Ne.symm hj0)
    have hfin : {i | i ≠ i₀ ∧ ls j ≤ ls i}.Finite := by
      have h1 := (hs 2 le_rfl).summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos hj1 2))
      refine (Filter.eventually_cofinite.1 h1).subset fun i hi => ?_
      exact not_lt.2 (pow_le_pow_left₀ hj1.le hi.2 2)
    obtain ⟨k, hk, hmax⟩ := Set.exists_max_image _ ls hfin ⟨j, hj, le_rfl⟩
    refine ⟨_, ls k, _, low_of_basis e (sym_transfer N L β) he h0 (hnn k) ?_ hnn (fun i hi => ?_) (Or.inr ⟨k, hk.1, rfl⟩)⟩
    · exact (hle k hk.1).trans_lt (by nlinarith)
    · rcases le_total (ls j) (ls i) with h | h
      · exact hmax i ⟨hi, h⟩
      · exact h.trans hk.2

/-! ## What must be bounded -/

/-- **The bound on one state, the open input**: some lowest excited state `v` of the slice of side `L` has in each time step at most `r` times its mass less action than the vacuum. -/
def LowestBound (N L : ℕ) [NeZero L] (r β : ℝ) : Prop := ∀ Λ s Ω, Low (transfer N L β) Λ s Ω → 0 < s →
  ∃ v, ‖v‖ = 1 ∧ inner ℝ Ω v = 0 ∧ transfer N L β v = s • v ∧ stateAct N L β Ω - stateAct N L β v ≤ r * log (Λ / s)

theorem LowestBound.mono {N L : ℕ} [NeZero L] {r r' β : ℝ} (h : LowestBound N L r β) (hr : r ≤ r') : LowestBound N L r' β := fun Λ s Ω hL hs => by
  obtain ⟨v, h1, h2, h3, h4⟩ := h Λ s Ω hL hs
  exact ⟨v, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right hr (log_nonneg ((one_le_div hs).2 hL.lt.le)))⟩

/-- **The mass falls no faster than the bound on one state allows**, on each slice. -/
theorem mass_falls {N L : ℕ} [NeZero L] {β₁ β δ : ℝ} {R ρ : ℝ → ℝ} (h0 : 0 ≤ β₁) (h1 : β₁ ≤ β) (hρ : ∀ s ∈ Icc β₁ β, HasDerivAt ρ (R s) s) (hb : ∀ s ∈ Icc β₁ β, LowestBound N L (R s) s) (hδ : 0 ≤ δ)
    (h : HasRatio (transfer N L β₁) (exp (-δ))) : HasRatio (transfer N L β) (exp (-(δ * exp (-(ρ β - ρ β₁))))) := by
  have h2 : ratio (transfer N L β₁) ≤ exp (-δ) := by
    obtain ⟨Λ, Ω, hΛ, hΩ, he, hf⟩ := h
    have hu : Upper (transfer N L β₁) Λ (exp (-δ) * Λ) Ω := ⟨hΛ, by positivity, mul_le_of_le_one_left hΛ.le (exp_le_one_iff.2 (by linarith)), hΩ, he, hf⟩
    unfold ratio
    rw [hu.top_eq (sym_transfer N L β₁), sub_le_iff_le_add, div_le_iff₀ hΛ]
    linarith [hu.two_le (sym_transfer N L β₁)]
  have h3 := lowest (A := fun s => transfer N L s) (A' := fun s => -actOp N L s) h1 (fun s _ => hasDerivAt_transfer s) (fun s => sym_transfer N L s) (fun s hs => transfer_low N L (h0.trans hs.1)) hρ (fun s hs Λ σ Ω hL hσ => by
    obtain ⟨v, v1, v2, v3, v4⟩ := hb s hs Λ σ Ω hL hσ
    refine ⟨v, v1, v2, v3, le_trans (le_of_eq ?_) v4⟩
    rw [stateAct_eig v1 v3, stateAct_eig hL.unit hL.eig]
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
    ring) h2
  obtain ⟨Λ, σ, Ω, hL⟩ := transfer_low N L (h0.trans h1)
  have h3 : ratio (transfer N L β) ≤ _ := h3
  rw [hL.ratio_eq (sym_transfer N L β), div_le_iff₀ hL.pos] at h3
  exact ⟨Λ, Ω, hL.pos, hL.unit, hL.eig, fun f hf => (hL.bd f hf).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg f))⟩

/-- **The uniform gap is carried from `β₁` to `β` by the bound on one state.** -/
theorem uniformGap_of_lowest {N : ℕ} {β₁ β R : ℝ} (h0 : 0 ≤ β₁) (h1 : β₁ ≤ β) (hg : UniformGap N β₁) {L₀ : ℕ} (hb : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s ∈ Icc β₁ β, LowestBound N L R s) : UniformGap N β := by
  obtain ⟨δ, hδ, L₁, h⟩ := hg
  refine ⟨δ * exp (-(R * β - R * β₁)), by positivity, max L₀ L₁, fun L _ hL => ?_⟩
  exact mass_falls (R := fun _ => R) (ρ := fun s => R * s) h0 h1 (fun s _ => by simpa using (hasDerivAt_id s).const_mul R) (hb L ((le_max_left _ _).trans hL)) hδ.le (h L ((le_max_right _ _).trans hL))

/-- **Where the gap ends, the lowest state's deficit of action passes every multiple of its mass**, on arbitrarily large slices. -/
theorem no_gap_breaks {N : ℕ} {β₁ βs : ℝ} (h0 : 0 ≤ β₁) (h1 : β₁ ≤ βs) (hg : UniformGap N β₁) (hn : ¬ UniformGap N βs) (R : ℝ) (L₀ : ℕ) : ∃ (L : ℕ) (_ : NeZero L), L₀ ≤ L ∧ ∃ s ∈ Icc β₁ βs, ¬ LowestBound N L R s := by
  by_contra hcon
  push Not at hcon
  exact hn (uniformGap_of_lowest h0 h1 hg fun L i hL s hs => hcon L i hL s hs)

/-- **The gap of the `SU(2)` lattice theory at every coupling, from one state on each slice.** -/
theorem gap_of_lowest {R : ℝ} {L₀ : ℕ} (hb : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s, 2 / 5 ≤ s → LowestBound 2 L R s) {β : ℝ} (hβ : 0 ≤ β) : UniformGap 2 β := by
  rcases le_total β (2 / 5) with h | h
  · exact RH.PatchGap.uniformGap_two_fifths hβ h
  · exact uniformGap_of_lowest (by norm_num) h (RH.PatchGap.uniformGap_two_fifths (by norm_num) le_rfl) fun L _ hL s hs => hb L hL s hs.1

/-- For every `SU(N)`, with one `R` on each bounded range. -/
theorem gap_of_lowest_su {N : ℕ} (hb : ∀ B : ℝ, ∃ (R : ℝ) (L₀ : ℕ), ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s ∈ Icc (1 / 14) B, LowestBound N L R s) {β : ℝ} (hβ : 0 ≤ β) : UniformGap N β := by
  rcases le_total β (1 / 14) with h | h
  · exact RH.SpectralWeight.uniformGap_fourteenth N hβ h
  · obtain ⟨R, L₀, h1⟩ := hb β
    exact uniformGap_of_lowest (by norm_num) h (RH.SpectralWeight.uniformGap_fourteenth N (by norm_num) le_rfl) h1

/-- **The mass in the units of a spacing `ε`.** Where the deficit of the lowest state is at most the rate `−ε'/ε` at which the spacing falls, times its mass, all the way from `β₁` to `β`, the mass at `β` is at least `Δ ε(β)`, with one `Δ` for every `β` and every side from `L₁` on. -/
theorem mass_in_units {N : ℕ} {β₁ : ℝ} (h0 : 0 ≤ β₁) (hg : UniformGap N β₁) {ε ε' : ℝ → ℝ} (hε : ∀ s, β₁ ≤ s → 0 < ε s) (hε' : ∀ s, β₁ ≤ s → HasDerivAt ε (ε' s) s) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ β, β₁ ≤ β → (∀ s ∈ Icc β₁ β, LowestBound N L (-(ε' s / ε s)) s) → HasRatio (transfer N L β) (exp (-(Δ * ε β))) := by
  obtain ⟨δ, hδ, L₁, h⟩ := hg
  have e0 := hε β₁ le_rfl
  refine ⟨δ / ε β₁, by positivity, L₁, fun L _ hL β hβ hb => ?_⟩
  have h2 := mass_falls (R := fun s => -(ε' s / ε s)) (ρ := fun s => -log (ε s)) h0 hβ (fun s hs => ((hε' s hs.1).log (hε s hs.1).ne').neg) hb hδ.le (h L hL)
  have e1 : δ * exp (-(-log (ε β) - -log (ε β₁))) = δ / ε β₁ * ε β := by
    rw [show -(-log (ε β) - -log (ε β₁)) = log (ε β) - log (ε β₁) by ring, exp_sub, exp_log (hε β hβ), exp_log e0]; ring
  rwa [e1] at h2

/-- **With the two-loop spacing** `β^p e^{−γβ}`: some bound `R` up to `β₂`, and from there on the running rate `γ − p/β`, with room for an error `c/β²`. For `SU(2)` `γ = 3π²/11` and `p = 51/121` (`RH.YMLight.oneLoop_rate_su2`, `twoLoop_exponent_su2`). A step at a
fixed fall `b ≤ (log 2)/γ` cannot follow this spacing (`RH.YMLight.fixed_rate_unbounded`); here the rate runs. -/
theorem twoLoop_of_lowest {γ p c β₂ R : ℝ} (hc : 0 ≤ c) (hβ₂ : 2 / 5 ≤ β₂) {L₀ : ℕ} (h : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s ∈ Icc (2 / 5) β₂, LowestBound 2 L R s) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ β, β₂ ≤ β → (∀ s ∈ Icc β₂ β, LowestBound 2 L (γ - p / s + c / s ^ 2) s) → HasRatio (transfer 2 L β) (exp (-(Δ * (β ^ p * exp (-(γ * β)))))) := by
  have h0 : 0 < β₂ := by linarith
  have hg := uniformGap_of_lowest (by norm_num) hβ₂ (RH.PatchGap.uniformGap_two_fifths (by norm_num) le_rfl) h
  set ε : ℝ → ℝ := fun s => exp (p * log s - γ * s + c * s⁻¹) with hε
  have hd : ∀ s, β₂ ≤ s → HasDerivAt ε (ε s * (p * s⁻¹ - γ + c * -(s ^ 2)⁻¹)) s := fun s hs => by
    have hs0 : s ≠ 0 := (h0.trans_le hs).ne'
    have h1 := (((hasDerivAt_log hs0).const_mul p).sub ((hasDerivAt_id s).const_mul γ)).add ((hasDerivAt_inv hs0).const_mul c)
    exact (h1.congr_deriv (by ring)).exp
  obtain ⟨Δ, hΔ, L₁, h2⟩ := mass_in_units (ε := ε) h0.le hg (fun s _ => exp_pos _) hd
  refine ⟨Δ, hΔ, L₁, fun L _ hL β hβ hb => (h2 L hL β hβ fun s hs => ?_).mono (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hΔ.le)))⟩
  · have e : -(ε s * (p * s⁻¹ - γ + c * -(s ^ 2)⁻¹) / ε s) = γ - p / s + c / s ^ 2 := by
      rw [mul_div_cancel_left₀ _ (exp_pos _).ne']; ring
    rw [e]; exact hb s hs
  · have hβ0 : 0 < β := h0.trans_le hβ
    rw [rpow_def_of_pos hβ0, ← exp_add]
    refine exp_le_exp.2 ?_
    have : 0 ≤ c * β⁻¹ := by positivity
    linarith

/-- **The gap in the units of the continuum**, for ym_gap's `SliceRatio`, on tori whose side may grow with `β`. -/
theorem continuum_of_lowest {β₁ : ℝ} (h0 : 0 ≤ β₁) (hg : UniformGap 2 β₁) {ε ε' : ℝ → ℝ} (hε : ∀ s, β₁ ≤ s → 0 < ε s) (hε' : ∀ s, β₁ ≤ s → HasDerivAt ε (ε' s) s) {side : ℝ → YM.Lattice.Side} (hside : Tendsto (fun β => ((side β : ℕ) : ℝ)) atTop atTop)
    (hb : ∀ᶠ β in atTop, ∀ s ∈ Icc β₁ β, LowestBound 2 (side β) (-(ε' s / ε s)) s) : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ β in atTop, RH.YmChainJoins.SliceRatio (YangMills.SpecialUnitary.suGauge 1) β (side β) (exp (-(Δ * ε β))) := by
  obtain ⟨Δ, hΔ, L₁, h⟩ := mass_in_units h0 hg hε hε'
  refine ⟨Δ / 2, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop β₁, hside.eventually (eventually_ge_atTop (L₁ : ℝ))] with β h1 h2 h3
  have := hε β h2
  exact RH.YmChainJoins.sliceRatio_of_hasRatio (n := 1) (h0.trans h2) (exp_pos _).le (exp_lt_exp.2 (by nlinarith [mul_pos hΔ this])) (h (side β) (by exact_mod_cast h3) β h2 h1)

end RH.StateAction

end

#print axioms RH.StateAction.hasDerivAt_transfer
#print axioms RH.StateAction.meanAct_states
#print axioms RH.StateAction.actDiff_states
#print axioms RH.StateAction.transfer_low
#print axioms RH.StateAction.mass_falls
#print axioms RH.StateAction.gap_of_lowest
#print axioms RH.StateAction.gap_of_lowest_su
#print axioms RH.StateAction.no_gap_breaks
#print axioms RH.StateAction.mass_in_units
#print axioms RH.StateAction.twoLoop_of_lowest
#print axioms RH.StateAction.continuum_of_lowest
