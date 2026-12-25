import Vendor.Whole.Dec25.WeakCoupling.FiniteSize
import Vendor.Whole.Dec23.OneBox.FluxThree
import Vendor.Whole.Dec24.CentreFlux.SpectralBox

/-!
# The free energy of the 4D Wilson lattice at every coupling, and the one-box input as its finite-size correction

**A restatement, not a step toward the gap.** Nothing here shows `SmallBox N β` or `UniformGap N β` at a new coupling.

The two headline theorems, for `SU(N)` and every `β ≥ 0`:
* **`tendsto_freeEnergy`**: `log Z(L⁴) / L⁴` converges as `L → ∞`; the limit `f(β) = freeEnergy N β` is the free energy for each
  site in infinite volume. No hypothesis.
* **`smallBox_iff_torusExcess`**: `RH.OneBox.SmallBox N β` holds exactly when `log Z(L⁴) - L⁴ f(β) < 1/1280` for one `L ≥ 2`
  (`torusExcess`, `torusExcess_eq`); `smallBox_iff_tendsto`: exactly when this correction tends to `0`.

Consequences:
* `torusExcess_dichotomy`: at each `β ≥ 0` the correction is at least `1/1280` at every side, or it is exponentially small.
* `flux_le_torusExcess`: the weight of the states with electric flux in the box is at most `16 · torusExcess`.
* `isOpen_smallBox`, `first_failure`: the couplings with a small box form an open set, so if a coupling `β ≥ 0` has none there is
  a first one, and there the correction is at least `1/1280` at every side.

Bookkeeping, not progress: `WeakExcess` is `SmallBox 2 β` at every large `β` in these terms (`weakExcess_iff_smallBox`). It is
**not proved**; `uniformGap_weak_of_weakExcess` is `RH.OneBox.uniformGap_of_smallBox` read through that equivalence.
-/

set_option autoImplicit false

namespace RH.WeakCoupling

open MeasureTheory Filter Topology StatementsV3 RH.OneBox RH.TransferOperator

/-- The free energy for each site of the 4D Wilson lattice in infinite volume. -/
noncomputable def freeEnergy (N : ℕ) (β : ℝ) : ℝ := bulk (boxZ N β)

/-- The finite-size correction to the free energy on `(ℤ/L)⁴`. -/
noncomputable def torusExcess (N : ℕ) (β : ℝ) (L : ℕ) : ℝ := excess (boxZ N β) L

theorem torusExcess_eq (N L : ℕ) [NeZero L] (β : ℝ) :
    torusExcess N β L = Real.log (wilsonPartitionFunction N L β) - (L : ℝ) ^ 4 * freeEnergy N β := by
  rw [← boxZ_wilson]; rfl

theorem extensive_boxZ (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : Extensive (boxZ N β) := by
  refine ⟨12 * β, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h := (siteZ_bounds (N := N) (boxSh L L L L) hβ).1
  have hc : (Fintype.card (Fin L × Fin L × Fin L × Fin L) : ℝ) = (L : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hc] at h
  have h2 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at h2
  unfold site
  rw [le_div_iff₀ (by positivity)]
  calc -(12 * β) * (L : ℝ) ^ 4 = -(β * (12 * (L : ℝ) ^ 4)) := by ring
    _ ≤ _ := h2

/-- **The free energy is the limit of `log Z / L⁴`.** -/
theorem tendsto_freeEnergy (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun L : ℕ => Real.log (boxZ N β L L L L) / (L : ℝ) ^ 4) atTop (𝓝 (freeEnergy N β)) :=
  tendsto_site (box_boxZ N hβ) (extensive_boxZ N hβ)

theorem torusExcess_nonneg (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) : 0 ≤ torusExcess N β L :=
  excess_nonneg (extensive_boxZ N hβ) hL

/-- The defect of one box is at most sixteen times the correction of one torus. -/
theorem boxDefect_le_torusExcess (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) :
    boxDefect N β L ≤ 16 * torusExcess N β L :=
  defect_le_excess (box_boxZ N hβ) (extensive_boxZ N hβ) hL

/-- **The one-box input is a small finite-size correction on one torus.** -/
theorem smallBox_iff_torusExcess (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    SmallBox N β ↔ ∃ L : ℕ, 2 ≤ L ∧ torusExcess N β L < 1 / 1280 :=
  small_iff_excess (box_boxZ N hβ) (extensive_boxZ N hβ)

theorem smallBox_iff_tendsto (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : SmallBox N β ↔ Tendsto (torusExcess N β) atTop (𝓝 0) :=
  small_iff_tendsto (box_boxZ N hβ) (extensive_boxZ N hβ)

/-- `uniformGap_of_smallBox` in these terms: a finite-size correction below `1/1280` on one torus gives one spectral ratio of the
transfer operator at every large side. -/
theorem uniformGap_of_torusExcess {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L)
    (h : torusExcess N β L < 1 / 1280) : UniformGap N β :=
  uniformGap_of_smallBox hβ ((smallBox_iff_torusExcess N hβ).2 ⟨L, hL, h⟩)

/-- **The alternative at each coupling.** -/
theorem torusExcess_dichotomy (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ L : ℕ, 2 ≤ L → 1 / 1280 ≤ torusExcess N β L) ∨
      (UniformGap N β ∧ ∃ c : ℝ, 0 < c ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → torusExcess N β L ≤ Real.exp (-(c * L))) := by
  by_cases hs : SmallBox N β
  · exact Or.inr ⟨uniformGap_of_smallBox hβ hs, exp_of_small (box_boxZ N hβ) hs⟩
  · refine Or.inl fun L hL => ?_
    by_contra hcon
    exact hs ((smallBox_iff_torusExcess N hβ).2 ⟨L, hL, not_le.1 hcon⟩)

/-- **Electric flux is bounded by the finite-size correction**, at every coupling and side. -/
theorem flux_le_torusExcess {N : ℕ} {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β)
    {L : ℕ} (hL : 2 ≤ L) : fluxFrac3 N hz hz2 β L ≤ 16 * torusExcess N β L :=
  (fluxFrac3_le_boxDefect hβ hL).trans (boxDefect_le_torusExcess N hβ hL)

/-! ## The couplings with a small box form an open set -/

theorem continuous_siteZ (N : ℕ) {X : Type} [Fintype X] (sh : Fin 4 → X → X) : Continuous fun β => siteZ N sh β := by
  have hc : Continuous (Function.uncurry fun (β : ℝ) (U : X → Fin 4 → SUN N) => Real.exp (-(β * act4 sh U))) :=
    Real.continuous_exp.comp (continuous_fst.mul ((continuous_act4 sh).comp continuous_snd)).neg
  have h := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) hc isCompact_univ
  simpa only [Measure.restrict_univ, siteZ] using h

theorem continuous_boxDefect (N L₀ : ℕ) : Continuous fun β => boxDefect N β L₀ :=
  continuous_const.sub ((continuous_siteZ N _).div ((continuous_siteZ N _).pow 2) fun β =>
    (pow_pos (siteZ_pos _ β) 2).ne')

theorem isOpen_smallBox (N : ℕ) : IsOpen {β : ℝ | SmallBox N β} := by
  have e : {β : ℝ | SmallBox N β} = ⋃ L₀ : ℕ, ⋃ _ : 2 ≤ L₀, {β : ℝ | boxDefect N β L₀ < 1 / 80} := by
    ext β; simp [SmallBox]
  rw [e]
  exact isOpen_iUnion fun L₀ => isOpen_iUnion fun _ => isOpen_lt (continuous_boxDefect N L₀) continuous_const

/-- **The first coupling without a small box.** If some coupling `β ≥ 0` has no small box, there is a least one, `β₁`; it is
at least `1/20000`, below it the gap is uniform in the volume, and at it every torus has correction at least `1/1280`. -/
theorem first_failure (N : ℕ) (h : ∃ β : ℝ, 0 ≤ β ∧ ¬ SmallBox N β) :
    ∃ β₁ : ℝ, 1 / 20000 ≤ β₁ ∧ (∀ β, 0 ≤ β → β < β₁ → UniformGap N β) ∧
      ∀ L : ℕ, 2 ≤ L → 1 / 1280 ≤ torusExcess N β₁ L := by
  set F : Set ℝ := {β | 0 ≤ β} ∩ {β | SmallBox N β}ᶜ with hF
  have hcl : IsClosed F := isClosed_Ici.inter (isOpen_smallBox N).isClosed_compl
  have hbd : BddBelow F := ⟨0, fun β hβ => hβ.1⟩
  have hm : sInf F ∈ F := hcl.csInf_mem h hbd
  refine ⟨sInf F, ?_, fun β hβ hlt => ?_, fun L hL => ?_⟩
  · by_contra hcon
    exact hm.2 (RH.CentreFlux.smallBox_rate N hm.1 (not_le.1 hcon).le)
  · by_contra hcon
    have hmem : β ∈ F := ⟨hβ, fun hs => hcon (uniformGap_of_smallBox hβ hs)⟩
    exact absurd (csInf_le hbd hmem) (not_le.2 hlt)
  · by_contra hcon
    exact hm.2 ((smallBox_iff_torusExcess N hm.1).2 ⟨L, hL, not_le.1 hcon⟩)

/-! ## Weak coupling -/

/-- **The input at weak coupling (a hypothesis, not proved)**: at every large `β` some torus of the 4D `SU(2)` lattice has a
finite-size correction below `1/1280`. -/
def WeakExcess : Prop := ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ torusExcess 2 β L < 1 / 1280

/-- The uniform gap at weak coupling from the unproved input `WeakExcess`: `uniformGap_of_smallBox` in other words. -/
theorem uniformGap_weak_of_weakExcess (h : WeakExcess) : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap 2 β := by
  obtain ⟨β₀, h⟩ := h
  refine ⟨max β₀ 0, fun β hβ => ?_⟩
  obtain ⟨L, hL, he⟩ := h β ((le_max_left _ _).trans hβ)
  exact uniformGap_of_torusExcess ((le_max_right _ _).trans hβ) hL he

/-- The input is the one-box input at every large `β`. -/
theorem weakExcess_iff_smallBox : WeakExcess ↔ ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → SmallBox 2 β := by
  constructor
  · rintro ⟨β₀, h⟩
    exact ⟨max β₀ 0, fun β hβ => (smallBox_iff_torusExcess 2 ((le_max_right _ _).trans hβ)).2
      (h β ((le_max_left _ _).trans hβ))⟩
  · rintro ⟨β₀, h⟩
    exact ⟨max β₀ 0, fun β hβ => (smallBox_iff_torusExcess 2 ((le_max_right _ _).trans hβ)).1
      (h β ((le_max_left _ _).trans hβ))⟩

end RH.WeakCoupling

#print axioms RH.WeakCoupling.torusExcess_eq
#print axioms RH.WeakCoupling.tendsto_freeEnergy
#print axioms RH.WeakCoupling.boxDefect_le_torusExcess
#print axioms RH.WeakCoupling.smallBox_iff_torusExcess
#print axioms RH.WeakCoupling.smallBox_iff_tendsto
#print axioms RH.WeakCoupling.uniformGap_of_torusExcess
#print axioms RH.WeakCoupling.torusExcess_dichotomy
#print axioms RH.WeakCoupling.flux_le_torusExcess
#print axioms RH.WeakCoupling.isOpen_smallBox
#print axioms RH.WeakCoupling.first_failure
#print axioms RH.WeakCoupling.uniformGap_weak_of_weakExcess
#print axioms RH.WeakCoupling.weakExcess_iff_smallBox
