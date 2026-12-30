import Vendor.Whole.Dec29.ColourMorph.Block
import Vendor.Whole.Dec29.ColourMorph.Held
import Vendor.Whole.Dec29.PatchWide.Gap

/-!
# The `SU(N+1)` lattice morphs into the `SU(N)` lattice when one colour is held

Tom, 2026-12-29: "dude its fucking obvious that SU2 morphs to SU3".

Wilson's lattice of `SU(N+1)` at the coupling `β`, with the weight `e^{κ (Re U_{last,last} − 1)}` on every link, normalised on each link. It is the theory of the links with a unit vector of `ℂ^{N+1}` at every site, the colour that is held, in the gauge where that vector is the last one (by hand; here the weight is on the links).

* **`morph_start`**: at `κ = 0` it is the `SU(N+1)` lattice at `β`. `continuous_morphZ`: it moves continuously with `κ`.
* **`morph_end`**: as `κ → ∞` its partition function tends to that of the `SU(N)` lattice at `β N/(N+1)`, on every finite set of sites, at every `β`.
* **`defect_start`**, **`defect_end`**: so the box defect goes from that of `SU(N+1)` at `β` to that of `SU(N)` at `β N/(N+1)`.
* **`small_held`**: for `SU(3)` and `0 ≤ β ≤ 33/50` there are a box and a `κ₀` such that the box has defect below `1/80` at every `κ ≥ κ₀`. It is the proved `SU(2)` box at `β ≤ 11/25`, carried over: `(2/3)(33/50) = 11/25`. For `SU(3)` itself, `κ = 0`, the tree has `3/20`.

* **`small_held_two`**: for `SU(2)` the same at **every** `β`. It ends at `SU(1)`, which has nothing in it (`defect_one`). So the path in `κ` starts from a pure box at every coupling, weak ones included, and `κ₀` depends on `β`.

**What it is not.** Not the gap of `SU(3)` past `3/20`. That is the end `κ = 0`, and nothing here says that the box stays small on the way there. Nor is `small_held` a gap at `κ ≥ κ₀` in every volume: the criterion from one box needs reflection positivity of the lattice with the held colour, which is not proved here.
And the morph alone cannot forbid several equal vacua (`RH.TwoEnds.known_not_enough`): it joins every `SU(N)` to `SU(2)` in the same way, and `N ≥ 5` is known from simulations to have such a coupling (from memory).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourMorph

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox

variable {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X)

/-- Product Haar measure on the links. -/
abbrev links (N : ℕ) (X : Type) [Fintype X] : Measure (X → Fin 4 → SUN N) := Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N

/-- `tendsto_held` for a product of one group over the links. -/
theorem tendsto_held_links {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    {ι : (X → Fin 4 → K) →* (X → Fin 4 → G)} (hι : Continuous ι) {w f : (X → Fin 4 → G) → ℝ} (hw : Continuous w) (hf : Continuous f) (h0 : ∀ g, w g ≤ 0)
    (hz : ∀ g, w g = 0 → ∃ k, ι k = g) (h1 : ∀ k, w (ι k) = 0) (hinv : ∀ k g, w (ι k * g) = w g) :
    Tendsto (fun κ : ℝ => (∫ g, f g * Real.exp (κ * w g) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => μ) / ∫ g, Real.exp (κ * w g) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => μ)
      atTop (𝓝 (∫ k, f (ι k) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => ν)) :=
  tendsto_held _ _ hι hw hf h0 hz h1 hinv

/-- The block on every link. -/
def colourAll (N : ℕ) (X : Type) : (X → Fin 4 → SUN N) →* (X → Fin 4 → SUN (N + 1)) := (colour.compLeft (Fin 4)).compLeft X

theorem colourAll_apply (U : X → Fin 4 → SUN N) (x : X) (μ : Fin 4) : colourAll N X U x μ = colour (U x μ) := rfl

theorem continuous_colourAll : Continuous (colourAll N X) :=
  continuous_pi fun x => continuous_pi fun μ => continuous_colour.comp ((continuous_apply μ).comp (continuous_apply x))

/-- The last colour held on every link. -/
def holdAll (U : X → Fin 4 → SUN (N + 1)) : ℝ := ∑ x, ∑ μ, hold (U x μ)

theorem continuous_holdAll : Continuous (holdAll (N := N) (X := X)) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_hold.comp ((continuous_apply μ).comp (continuous_apply x))

theorem holdAll_nonpos (U : X → Fin 4 → SUN (N + 1)) : holdAll U ≤ 0 := Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => hold_nonpos _

theorem holdAll_colour (U : X → Fin 4 → SUN N) : holdAll (colourAll N X U) = 0 := by simp [holdAll, colourAll_apply, hold_colour]

theorem holdAll_mul (V : X → Fin 4 → SUN N) (U : X → Fin 4 → SUN (N + 1)) : holdAll (colourAll N X V * U) = holdAll U := by
  simp only [holdAll, Pi.mul_apply, colourAll_apply, hold_colour_mul]

theorem holdAll_zero {U : X → Fin 4 → SUN (N + 1)} (h : holdAll U = 0) : ∃ V, colourAll N X V = U := by
  have h1 : ∀ x, ∑ μ, hold (U x μ) = 0 := fun x =>
    (Finset.sum_eq_zero_iff_of_nonpos fun x _ => Finset.sum_nonpos fun _ _ => hold_nonpos _).1 h x (Finset.mem_univ x)
  have h2 : ∀ x μ, hold (U x μ) = 0 := fun x μ => (Finset.sum_eq_zero_iff_of_nonpos fun μ _ => hold_nonpos _).1 (h1 x) μ (Finset.mem_univ μ)
  choose V hV using fun x μ => hold_eq_zero (h2 x μ)
  exact ⟨V, funext fun x => funext fun μ => hV x μ⟩

/-- **The action on the block**: `N/(N+1)` of the action of `SU(N)`. -/
theorem act4_colour (U : X → Fin 4 → SUN N) : act4 sh (colourAll N X U) = N / (N + 1) * act4 sh U := by
  unfold act4
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [← plaq_colour]
  unfold plaq4
  simp only [colourAll_apply, map_mul, map_inv]

/-- **The `SU(N+1)` lattice with the last colour held with the strength `κ`.** -/
def morphZ (N : ℕ) (sh : Fin 4 → X → X) (β κ : ℝ) : ℝ :=
  (∫ U, Real.exp (-(β * act4 sh U)) * Real.exp (κ * holdAll U) ∂links (N + 1) X) / ∫ U, Real.exp (κ * holdAll U) ∂links (N + 1) X

/-- **It starts at `SU(N+1)`.** -/
theorem morph_start (β : ℝ) : morphZ N sh β 0 = siteZ (N + 1) sh β := by
  unfold morphZ siteZ
  simp

/-- **It ends at `SU(N)`**, at the coupling `β N/(N+1)`. -/
theorem morph_end (β : ℝ) : Tendsto (morphZ N sh β) atTop (𝓝 (siteZ N sh (β * (N / (N + 1))))) := by
  have h := tendsto_held_links (sunHaar (N + 1)) (sunHaar N) (ι := colourAll N X) continuous_colourAll (w := holdAll) (f := fun U => Real.exp (-(β * act4 sh U)))
    continuous_holdAll (Real.continuous_exp.comp (continuous_const.mul (continuous_act4 sh)).neg) holdAll_nonpos (fun _ => holdAll_zero) holdAll_colour holdAll_mul
  have e : ∫ V, Real.exp (-(β * act4 sh (colourAll N X V))) ∂links N X = siteZ N sh (β * (N / (N + 1))) := by
    unfold siteZ
    simp only [act4_colour, mul_assoc]
  rw [← e]; exact h

/-- **It moves continuously.** -/
theorem continuous_morphZ (β : ℝ) : Continuous (morphZ N sh β) := by
  have ca := continuous_act4 (N := N + 1) sh
  have ch := continuous_holdAll (N := N) (X := X)
  have h1 := continuous_parametric_integral_of_continuous (μ := links (N + 1) X) (f := fun (κ : ℝ) (U : X → Fin 4 → SUN (N + 1)) => Real.exp (-(β * act4 sh U)) * Real.exp (κ * holdAll U))
    (by unfold Function.uncurry; fun_prop) isCompact_univ
  have h2 := continuous_parametric_integral_of_continuous (μ := links (N + 1) X) (f := fun (κ : ℝ) (U : X → Fin 4 → SUN (N + 1)) => Real.exp (κ * holdAll U))
    (by unfold Function.uncurry; fun_prop) isCompact_univ
  simp only [Measure.restrict_univ] at h1 h2
  exact h1.div h2 fun κ => (integral_exp_pos (intc _ (by fun_prop))).ne'

/-- The box defect of the lattice with the held colour. -/
def morphDefect (N : ℕ) (β κ : ℝ) (L : ℕ) : ℝ :=
  1 - morphZ N (boxSh (2 * L) (2 * L) (2 * L) (2 * L)) β κ / morphZ N (boxSh L (2 * L) (2 * L) (2 * L)) β κ ^ 2

theorem defect_start (N : ℕ) (β : ℝ) (L : ℕ) : morphDefect N β 0 L = boxDefect (N + 1) β L := by
  unfold morphDefect boxDefect boxZ; rw [morph_start, morph_start]

theorem defect_end (N : ℕ) (β : ℝ) (L : ℕ) : Tendsto (fun κ => morphDefect N β κ L) atTop (𝓝 (boxDefect N (β * (N / (N + 1))) L)) :=
  tendsto_const_nhds.sub ((morph_end _ β).div ((morph_end _ β).pow 2) (pow_pos (siteZ_pos _ _) 2).ne')

/-- **A small box of `SU(N)` is a small box of `SU(N+1)` with one colour held hard enough.** -/
theorem small_of_block {β : ℝ} (h : SmallBox N (β * (N / (N + 1)))) : ∃ L₀, 2 ≤ L₀ ∧ ∃ κ₀, ∀ κ, κ₀ ≤ κ → morphDefect N β κ L₀ < 1 / 80 := by
  obtain ⟨L₀, h2, hs⟩ := h
  exact ⟨L₀, h2, eventually_atTop.1 ((defect_end N β L₀).eventually (gt_mem_nhds hs))⟩

/-- **`SU(3)` with one colour held has a small box for `0 ≤ β ≤ 33/50`**, from the proved box of `SU(2)`. -/
theorem small_held {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 33 / 50) : ∃ L₀, 2 ≤ L₀ ∧ ∃ κ₀, ∀ κ, κ₀ ≤ κ → morphDefect 2 β κ L₀ < 1 / 80 :=
  small_of_block (RH.PatchWide.smallBox_wide (by positivity) (by push_cast; linarith))

/-! ## All the way down: `SU(1)` -/

/-- **`SU(1)` has nothing in it**: its box is pure at every coupling. -/
theorem defect_one (β : ℝ) (L : ℕ) : boxDefect 1 β L = 0 := by
  have h : ∀ t a b c, boxZ 1 β t a b c = 1 := fun t a b c => by
    unfold boxZ siteZ
    have e : ∀ U : (Fin t × Fin a × Fin b × Fin c) → Fin 4 → SUN 1, act4 (boxSh t a b c) U = 0 := fun U => by simp [act4, plaq_one_group]
    simp [e]
  unfold boxDefect; rw [h, h]; norm_num

/-- **`SU(2)` with one colour held has a small box at every coupling.** -/
theorem small_held_two (β : ℝ) : ∃ L₀, 2 ≤ L₀ ∧ ∃ κ₀, ∀ κ, κ₀ ≤ κ → morphDefect 1 β κ L₀ < 1 / 80 :=
  small_of_block ⟨2, le_rfl, by rw [defect_one]; norm_num⟩

end RH.ColourMorph

end

#print axioms RH.ColourMorph.morph_end
#print axioms RH.ColourMorph.small_held
#print axioms RH.ColourMorph.small_held_two
