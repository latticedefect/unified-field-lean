import Vendor.Whole.Dec29.ActionBound.BoxRun
import Vendor.Whole.Dec29.TwistedTorus.Running

/-!
# The action-difference bound on one box, and the step at a fixed fall

Tom, 2026-12-29: "Bound the difference. State the action-difference bound and prove it gives the step at a fixed fall".

**The quantity.** `meanAct`: the mean of the Wilson action on a box. `actDiff N β a = ⟨S⟩ on (2a)⁴ − 2 ⟨S⟩ on a × (2a)³`: the action of the doubled box against twice the action of the box. The two have the same number of sites, so it is the volume times the
difference of the actions per site (`actDiff_eq`). **`hasDerivAt_cost`**: it is the derivative in `β` of `−log Z((2a)⁴)/Z(a; (2a)³)²`, the cost of the doubling.

**The bound** (`ActionBound N K S`, the open input): for `β` in `S`, `actDiff N β (2a) ≤ K` at every box on the edge, that is with a cost between `1/1650` and `1/900`. `K` does not know the size of the box. The volume gives `12 (2a)⁴` for nothing (`actDiff_le`).

**What it gives.**
* **`runStep_of_bound`**: the step at the fixed fall `b = 1/(2000 K)`.
* **`step_of_bound`**, **`gap_of_bound`**: for `SU(2)` the bound from `β = 2/5` on gives `RunStep b (2/5)` for one `b > 0`, and so `UniformGap 2 β` at every `β ≥ 0`. `reach_of_bound`: with a good length at most `C 2^{β/b}`.
* **`gap_of_local_bound`**: for every `SU(N)` the gap at every coupling needs only one `K` for each bounded range of `β`, from `1/14` on.

**Triviality check.** **`bound_iff`**: on a bounded range of `β` the bound with some `K` is the same as a small box at every coupling of the range. So there it is the one-box input in other words. What it says more is one `K` for all `β`, and that is what
gives the rate. **`no_box_breaks_su`**: if some coupling has no small box, the action difference of edge boxes below it is above every `K`.

**Light.** `BoxRun.lean` has the same for any theory with a reflection-positive box, so a theory with a massless phase breaks the bound at the coupling where the phase begins. The three rotors of `RunChain.lean` fail at the other end: their flux does not know the
length (`rot_same`), so a doubling gains nothing with which to pay for a fall.

**Which groups.** The theorems are for every `SU(N)`, the hypothesis need not be true for all of them. For `N ≥ 5` simulations show a first-order transition of Wilson's action at one `β` (from memory, not checked here); there two phases weigh the same, no box is
small, and the bound fails below it. `SU(2)` and `SU(3)` show none.

**What it is not.** `ActionBound` is a hypothesis above `2/5`. The fall `1/(2000 K)` is not the amount `0.2575` of asymptotic freedom, so this gives the gap at each coupling and not a gap in the units of the continuum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ActionBound

open MeasureTheory StatementsV3 Filter Topology Real Set RH.TransferOperator RH.OneBox RH.TwistedTorus

/-! ## The mean action is the derivative -/

section mean

variable {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X)

/-- **The mean of the action** at the coupling `β`. -/
def meanAct (N : ℕ) (sh : Fin 4 → X → X) (β : ℝ) : ℝ :=
  (∫ U : X → Fin 4 → SUN N, act4 sh U * exp (-(β * act4 sh U)) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) / siteZ N sh β

theorem hasDerivAt_siteZ (β : ℝ) :
    HasDerivAt (fun s => siteZ N sh s) (-∫ U : X → Fin 4 → SUN N, act4 sh U * exp (-(β * act4 sh U)) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) β := by
  set μ := Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N
  have hu : ProbabilityTheory.integrableExpSet (fun U : X → Fin 4 → SUN N => act4 sh U) μ = Set.univ := Set.eq_univ_of_forall fun t => by
    have := int_siteZ (N := N) sh (-t)
    simpa [ProbabilityTheory.integrableExpSet] using this
  have h1 := ProbabilityTheory.hasDerivAt_mgf (X := fun U : X → Fin 4 → SUN N => act4 sh U) (μ := μ) (t := -β) (by rw [hu, interior_univ]; trivial)
  have h2 := h1.scomp β (hasDerivAt_neg β)
  have e1 : (fun s => siteZ N sh s) = ProbabilityTheory.mgf (fun U : X → Fin 4 → SUN N => act4 sh U) μ ∘ Neg.neg := by
    funext s
    show ∫ U : X → Fin 4 → SUN N, exp (-(s * act4 sh U)) ∂μ = ∫ U : X → Fin 4 → SUN N, exp (-s * act4 sh U) ∂μ
    simp only [neg_mul]
  rw [e1]
  convert h2 using 1
  simp only [neg_mul, neg_smul, one_smul]

theorem hasDerivAt_log_siteZ (β : ℝ) : HasDerivAt (fun s => log (siteZ N sh s)) (-meanAct N sh β) β := by
  have h := (hasDerivAt_siteZ (N := N) sh β).log (siteZ_pos sh β).ne'
  rwa [neg_div] at h

theorem int_act (β : ℝ) : Integrable (fun U : X → Fin 4 → SUN N => act4 sh U * exp (-(β * act4 sh U))) (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) := by
  have hc := continuous_act4 (N := N) sh
  exact compact_integrable (by fun_prop)

theorem meanAct_nonneg (β : ℝ) : 0 ≤ meanAct N sh β := div_nonneg (integral_nonneg fun U => mul_nonneg (RH.OneBox.act4_nonneg sh U) (exp_pos _).le) (siteZ_pos sh β).le

/-- At most `12` for each site. -/
theorem meanAct_le (β : ℝ) : meanAct N sh β ≤ 12 * Fintype.card X := by
  unfold meanAct
  rw [div_le_iff₀ (siteZ_pos sh β)]
  unfold siteZ
  rw [← integral_const_mul]
  exact integral_mono (int_act sh β) ((int_siteZ sh β).const_mul _) fun U => mul_le_mul_of_nonneg_right (RH.OneBox.act4_le sh U) (exp_pos _).le

end mean

/-! ## The action difference -/

/-- **The action difference**: the mean action of the box twice as long, less twice the mean action of the box. -/
def actDiff (N : ℕ) (β : ℝ) (a : ℕ) : ℝ := meanAct N (boxSh (2 * a) (2 * a) (2 * a) (2 * a)) β - 2 * meanAct N (boxSh a (2 * a) (2 * a) (2 * a)) β

/-- **It is the slope of the cost of the doubling.** -/
theorem hasDerivAt_cost (N a : ℕ) (β : ℝ) : HasDerivAt (fun s => cost (boxZ N s) a) (actDiff N β a) β := by
  have h1 := hasDerivAt_log_siteZ (N := N) (boxSh a (2 * a) (2 * a) (2 * a)) β
  have h2 := hasDerivAt_log_siteZ (N := N) (boxSh (2 * a) (2 * a) (2 * a) (2 * a)) β
  have h3 : HasDerivAt (fun s => cost (boxZ N s) a) (2 * -meanAct N (boxSh a (2 * a) (2 * a) (2 * a)) β - -meanAct N (boxSh (2 * a) (2 * a) (2 * a) (2 * a)) β) β := (h1.const_mul 2).sub h2
  convert h3 using 1
  unfold actDiff; ring

/-- The volume times the difference of the actions per site. -/
theorem actDiff_eq (N : ℕ) (β : ℝ) {a : ℕ} (ha : 1 ≤ a) : actDiff N β a = (2 * a : ℝ) ^ 4 *
    (meanAct N (boxSh (2 * a) (2 * a) (2 * a) (2 * a)) β / (2 * a : ℝ) ^ 4 - meanAct N (boxSh a (2 * a) (2 * a) (2 * a)) β / (a * (2 * a : ℝ) ^ 3)) := by
  have : (0 : ℝ) < a := by exact_mod_cast ha
  unfold actDiff
  field_simp

/-- The bound by the volume, which costs nothing. -/
theorem actDiff_le (N a : ℕ) (β : ℝ) : actDiff N β a ≤ 12 * (2 * a : ℝ) ^ 4 := by
  have h1 := meanAct_nonneg (N := N) (boxSh a (2 * a) (2 * a) (2 * a)) β
  have h2 := meanAct_le (N := N) (boxSh (2 * a) (2 * a) (2 * a) (2 * a)) β
  simp only [Fintype.card_prod, Fintype.card_fin] at h2
  push_cast at h2
  unfold actDiff
  linarith [show (2 * a : ℝ) ^ 4 = 2 * a * (2 * a * (2 * a * (2 * a))) by ring]

/-- **The action-difference bound, the open input**: at every coupling of `S`, on every box `2a` on the edge, the action difference is at most `K`, whatever the size of the box. -/
def ActionBound (N : ℕ) (K : ℝ) (S : Set ℝ) : Prop := ∀ β ∈ S, ∀ a, 2 ≤ a → Edge (boxZ N β) (2 * a) → actDiff N β (2 * a) ≤ K

theorem bound_mono {N : ℕ} {K K' : ℝ} {S T : Set ℝ} (h : ActionBound N K S) (hK : K ≤ K') (hT : T ⊆ S) : ActionBound N K' T := fun β hβ a ha he => (h β (hT hβ) a ha he).trans hK

theorem bound_union {N : ℕ} {K : ℝ} {S T : Set ℝ} (h : ActionBound N K S) (h' : ActionBound N K T) : ActionBound N K (S ∪ T) := fun β hβ => hβ.elim (h β) (h' β)

/-! ## The bound and the box -/

/-- **The bound carries a small box**, for every `SU(N)`. -/
theorem smallBox_of_bound {N : ℕ} {K β₁ B : ℝ} (h1 : 0 ≤ β₁) (hs : SmallBox N β₁) (h : ActionBound N K (Icc β₁ B)) : ∀ β ∈ Icc β₁ B, SmallBox N β :=
  box_run (Z := boxZ N) (D := actDiff N) (fun _ hβ => box_boxZ N hβ) (fun a s => hasDerivAt_cost N a s) h1 hs h

/-- **If a coupling has no small box, the action difference below it is above every `K`**, on boxes on the edge. -/
theorem no_box_breaks_su {N : ℕ} {β₁ βs : ℝ} (h1 : 0 ≤ β₁) (h2 : β₁ ≤ βs) (hs : SmallBox N β₁) (hn : ¬ SmallBox N βs) (K : ℝ) :
    ∃ β ∈ Icc β₁ βs, ∃ a, 2 ≤ a ∧ Edge (boxZ N β) (2 * a) ∧ K < actDiff N β (2 * a) :=
  no_box_breaks (Z := boxZ N) (D := actDiff N) (fun _ hβ => box_boxZ N hβ) (fun a s => hasDerivAt_cost N a s) h1 h2 hs hn K

theorem bound_of_smallBox {N : ℕ} {β₁ B : ℝ} (h1 : 0 ≤ β₁) (hs : ∀ β ∈ Icc β₁ B, SmallBox N β) : ∃ K, ActionBound N K (Icc β₁ B) :=
  slope_of_small (Z := boxZ N) (D := actDiff N) (C := fun a => 12 * (2 * a : ℝ) ^ 4) (fun _ hβ => box_boxZ N hβ) (fun _ hβ => RH.WeakCoupling.extensive_boxZ N hβ) (fun a s => hasDerivAt_cost N a s)
    (fun a a' h => by have : (a : ℝ) ≤ a' := by exact_mod_cast h
                      show 12 * (2 * a : ℝ) ^ 4 ≤ 12 * (2 * a' : ℝ) ^ 4
                      gcongr) (fun a s => actDiff_le N a s) h1 hs

/-- **On a bounded range of couplings the bound with some `K` is a small box at every coupling.** -/
theorem bound_iff {N : ℕ} {β₁ B : ℝ} (h1 : 0 ≤ β₁) (hs : SmallBox N β₁) : (∃ K, ActionBound N K (Icc β₁ B)) ↔ ∀ β ∈ Icc β₁ B, SmallBox N β :=
  ⟨fun ⟨_, h⟩ => smallBox_of_bound h1 hs h, bound_of_smallBox h1⟩

/-- **The gap at every coupling, for every `SU(N)`, from one `K` on each bounded range.** -/
theorem gap_of_local_bound {N : ℕ} (h : ∀ B, ∃ K, ActionBound N K (Icc (1 / 14) B)) {β : ℝ} (hβ : 0 ≤ β) : UniformGap N β := by
  refine uniformGap_of_smallBox hβ ?_
  by_cases h1 : β ≤ 1 / 14
  · exact RH.SpectralWeight.smallBox_fourteenth N hβ h1
  · obtain ⟨K, hK⟩ := h β
    exact smallBox_of_bound (by norm_num) (RH.SpectralWeight.smallBox_fourteenth N (by norm_num) le_rfl) hK β ⟨(not_le.1 h1).le, le_rfl⟩

/-! ## The step at a fixed fall -/

/-- **The step at the fixed fall `1/(2000 K)`**, from the bound on the couplings the step crosses. -/
theorem runStep_of_bound {K β₁ : ℝ} {S : Set ℝ} (hK : 0 < K) (h1 : 0 ≤ β₁) (hS : ∀ β, β₁ < β → Icc (fall (1 / (2000 * K)) β) β ⊆ S) (h : ActionBound 2 K S) : RunStep (1 / (2000 * K)) β₁ := fun β hβ a ha hg => by
  have hβ0 : 0 < β := h1.trans_lt hβ
  have hb : 0 < 1 / (2000 * K) := by positivity
  have hf0 := (fall_pos (b := 1 / (2000 * K)) hβ0).le
  have hfl : fall (1 / (2000 * K)) β ≤ β := max_le (by linarith) (by linarith)
  have hfd : β - 1 / (2000 * K) ≤ fall (1 / (2000 * K)) β := le_max_left _ _
  have h2 : cost (boxZ 2 (fall (1 / (2000 * K)) β)) (2 * a) ≤ 1 / 1650 := (cost_le (box_boxZ 2 hf0) (u := 3 / 5000) (by norm_num) (defect_of_good hf0 ha hg)).trans (by norm_num)
  refine good_of_box hβ0.le (by omega) ((defect_le_cost (box_boxZ 2 hβ0.le) (2 * a)).trans ?_)
  refine edge_step (f := fun s => cost (boxZ 2 s) (2 * a)) (f' := fun s => actDiff 2 s (2 * a)) (K := K) (u := 1 / 1650) hfl (fun s _ => hasDerivAt_cost 2 (2 * a) s) h2 (by norm_num) ?_
    fun s hs h3 h4 => h s (hS β hβ hs) a ha ⟨h3, h4⟩
  calc K * (β - fall (1 / (2000 * K)) β) ≤ K * (1 / (2000 * K)) := mul_le_mul_of_nonneg_left (by linarith) hK.le
    _ = 1 / 2000 := by field_simp
    _ < _ := by norm_num

/-- Up to `2/5` the bound holds, with some `K`. -/
theorem bound_two_fifths : ∃ K, ActionBound 2 K (Icc 0 (2 / 5)) := bound_of_smallBox le_rfl fun _ hβ => start_two_fifths _ hβ.1 hβ.2

/-- **The step for `SU(2)` from the bound above `2/5`.** -/
theorem step_of_bound {K : ℝ} (h : ActionBound 2 K (Ici (2 / 5))) : ∃ b : ℝ, 0 < b ∧ RunStep b (2 / 5) := by
  obtain ⟨K₀, h0⟩ := bound_two_fifths
  have hK : 0 < max (max K K₀) 1 := lt_max_of_lt_right one_pos
  refine ⟨1 / (2000 * max (max K K₀) 1), by positivity, runStep_of_bound (S := Icc 0 (2 / 5) ∪ Ici (2 / 5)) hK (by norm_num) (fun β hβ s hs => ?_)
    (bound_union (bound_mono h0 ((le_max_right _ _).trans (le_max_left _ _)) subset_rfl) (bound_mono h ((le_max_left _ _).trans (le_max_left _ _)) subset_rfl))⟩
  have h2 : 0 ≤ s := (fall_pos (by linarith : 0 < β)).le.trans hs.1
  exact (le_total s (2 / 5)).elim (fun h3 => Or.inl ⟨h2, h3⟩) Or.inr

/-- **The gap of the `SU(2)` lattice theory at every coupling, in every volume, from one bound `K`.** -/
theorem gap_of_bound {K : ℝ} (h : ActionBound 2 K (Ici (2 / 5))) {β : ℝ} (hβ : 0 ≤ β) : UniformGap 2 β := by
  obtain ⟨b, hb, hs⟩ := step_of_bound h
  exact run_gap hb hs hβ

/-- **With its length**: a good box at every coupling of a side at most `C 2^{β/b}`. -/
theorem reach_of_bound {K : ℝ} (h : ActionBound 2 K (Ici (2 / 5))) : ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ β, 0 < β → ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ C * 2 ^ (β / b) ∧ Good β a := by
  obtain ⟨b, hb, hs⟩ := step_of_bound h
  obtain ⟨C, hC, h1⟩ := run_reach hb (by norm_num) start_two_fifths hs
  exact ⟨b, C, hb, hC, h1⟩

/-! ## The rotors of light -/

/-- **The flux of the three rotors does not know the length**: a doubling changes nothing. -/
theorem rot_same {β : ℝ} {a a' : ℕ} (ha : 1 ≤ a) (ha' : 1 ≤ a') (h : Rot β a) : Rot β a' := by
  obtain ⟨hβ, _, h1⟩ := h
  refine ⟨hβ, ha', h1.trans (le_of_eq ?_)⟩
  have key : ∀ {a : ℕ} (ha : 1 ≤ a) (k n : ℕ), (YMCentre.Unrestricted.compactU1RotorSpectrum β hβ a ha).lam n ^ (k * a) = exp (-(k * YMCentre.Unrestricted.rotorChargeSq n : ℝ) / (4 * β)) := fun {a} ha k n => by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    show exp (-(YMCentre.Unrestricted.rotorChargeSq n : ℝ) / (4 * β * a)) ^ (k * a) = _
    rw [← exp_nat_mul]; congr 1; push_cast; field_simp
  have hZ : ∀ k : ℕ, (YMCentre.Unrestricted.compactU1RotorSpectrum β hβ a ha).Z (k * a) = (YMCentre.Unrestricted.compactU1RotorSpectrum β hβ a' ha').Z (k * a') := fun k =>
    tsum_congr fun n => (key ha k n).trans (key ha' k n).symm
  have h2 := hZ 1
  rw [one_mul, one_mul] at h2
  show ((YMCentre.Unrestricted.compactU1RotorSpectrum β hβ a ha).Z (2 * a) / (YMCentre.Unrestricted.compactU1RotorSpectrum β hβ a ha).Z a ^ 2) ^ 3 =
    ((YMCentre.Unrestricted.compactU1RotorSpectrum β hβ a' ha').Z (2 * a') / (YMCentre.Unrestricted.compactU1RotorSpectrum β hβ a' ha').Z a' ^ 2) ^ 3
  rw [hZ 2, h2]

end RH.ActionBound

end

#print axioms RH.ActionBound.hasDerivAt_cost
#print axioms RH.ActionBound.bound_iff
#print axioms RH.ActionBound.no_box_breaks_su
#print axioms RH.ActionBound.gap_of_local_bound
#print axioms RH.ActionBound.runStep_of_bound
#print axioms RH.ActionBound.step_of_bound
#print axioms RH.ActionBound.gap_of_bound
#print axioms RH.ActionBound.reach_of_bound
#print axioms RH.ActionBound.rot_same
