import Vendor.Whole.Jan01.UnfoldedMomentum.EveryVac

/-!
# Root II with all of Einstein's vacuum equations, on the lattice relabelled together

Last file. The table has `rootIIVacuum`, for universes in one copy of the table; `rootIIUnfolded` has the equations for `P` and `P'` across the walls. Here are both together.

* **`RootIIVacuumUnfolded`**, **`rootIIVacuumUnfolded`**: observables, evolutions and numbers of points such that, as `ħ → 0`, unit states whose energy tends to that of the metric's two waves and whose momentum round the circle tends to zero follow every Gowdy vacuum metric, and only vacuum metrics: all of Einstein's equations, `λ` included. No hypothesis.
* `wavy_thinWalls`, **`wavy_vacuum_both`**: the vacuum universe that crosses the wall `|z| = 1` meets both halves.

**What it teaches.** The momentum round the circle is made of steps and gradients, and these turn together when all of space is relabelled. So the constraint is not a statement about a room: it holds through the walls.

**What it is not.** Universes that lie on a wall on more than a null set of space and time, the polarised ones among them. The momentum is over stretches of time, not at each time. A statement at a fixed `ħ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow
open RH.GravityLaw.UnfoldedLimit (wavy_moves wavy_not_inTable wavyPt wavyPt_re wavyPt_im three_lt_mode)
open RH.GravityLaw.EinsteinLimit (ptsN ptsN_ge obsO obsO_separating VacuumPair)
open RH.GravityLaw.Gowdy (late mode wavyP wavyL)
open RH.GravityLaw.HoleTable (noCopy)
open RH.GravityLaw.WallCrossing (noCopy_iff_swap)

open scoped Topology

/-- **Root II with all of Einstein's vacuum equations, across the walls.** -/
def RootIIVacuumUnfolded : Prop := ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ),
  Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧
  (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ EveryVacuumU L f V N ∧ OnlyVacuumU L f V N

/-- The evolutions, with the first law. -/
theorem exists_firstLaw {L : ℝ} (hL : 0 < L) : ∃ V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n,
    (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ ∀ ħ, 0 < ħ → ∀ n, FirstLaw ħ n (V ħ n) := by
  classical
  have key : ∀ ħ n, ∃ V, 0 < ħ → IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V ∧ FirstLaw ħ n V := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨V, hV⟩ := exists_firstLaw_flow hL hħ n
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  exact ⟨V, fun ħ h n => (hV ħ n h).1, fun ħ h n => (hV ħ n h).2⟩

/-- **Root II with all of Einstein's vacuum equations, across the walls.** No hypothesis. -/
theorem rootIIVacuumUnfolded : RootIIVacuumUnfolded := fun L hL => by
  obtain ⟨V, hV, hF⟩ := exists_firstLaw hL
  exact ⟨obsO, V, ptsN, obsO_separating, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, everyVacuumU hL V hV hF, onlyVacuumU hL V hV⟩

/-- **The vacuum metric that crosses the wall meets the walls in a null set.** -/
theorem wavy_thinWalls {τ₀ τ₁ : ℝ} (h0 : 0 ≤ τ₀) : ThinWalls (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ := by
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × ℝ), S = {r | r.1 ∈ Ioo τ₀ τ₁ ∧ wavyPt r.1 r.2 ∈ noCopy} := ⟨_, rfl⟩
  have cw : Continuous fun r : ℝ × ℝ => wavyPt r.1 r.2 := by
    refine UpperHalfPlane.isOpenEmbedding_coe.toIsInducing.continuous_iff.2 ?_
    have h1 : Continuous (wavyP (-1)) := (Gowdy.contDiff_wavyP (-1)).continuous
    have h2 : Continuous fun r : ℝ × ℝ => Gowdy.pt r.1 r.2 := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    have h3 : (fun r : ℝ × ℝ => ((wavyPt r.1 r.2 : ℍ) : ℂ)) = fun r => ((1 / 4 : ℝ) : ℂ) + ((Real.exp (-wavyP (-1) (Gowdy.pt r.1 r.2)) : ℝ) : ℂ) * Complex.I := by
      funext r
      apply Complex.ext
      · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]; exact wavyPt_re _ _
      · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]; rfl
    show Continuous fun r : ℝ × ℝ => ((wavyPt r.1 r.2 : ℍ) : ℂ)
    rw [h3]
    have := h1.comp h2
    fun_prop
  have mS : MeasurableSet S := by
    rw [hS]
    exact (measurableSet_Ioo.preimage measurable_fst).inter ((HoleTable.isClosed_noCopy.preimage cw).measurableSet)
  have hz : volume S = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null mS]
    refine ae_of_all _ fun t => ?_
    show volume (Prod.mk t ⁻¹' S) = 0
    by_cases ht : t ∈ Ioo τ₀ τ₁
    swap
    · rw [show Prod.mk t ⁻¹' S = ∅ from eq_empty_of_forall_notMem fun θ h => ht (by rw [hS] at h; exact h.1)]; simp
    have hm := three_lt_mode (h0.trans ht.1.le)
    have hc : {θ : ℝ | wavyPt t θ ∈ noCopy}.Countable := by
      refine (countable_iUnion fun g : {g : W // chi g = -1} => (?_ : {θ : ℝ | g.1 • wavyPt t θ = wavyPt t θ}.Countable)).mono fun θ hθ => ?_
      · rcases Set.eq_empty_or_nonempty {θ : ℝ | g.1 • wavyPt t θ = wavyPt t θ} with h | ⟨θ₀, h⟩
        · rw [h]; exact countable_empty
        refine (countable_cos (Real.cos θ₀)).mono fun θ hθ => ?_
        have h1 := line_wall g.2 (wavyPt_re t θ) (wavyPt_re t θ₀) hθ h
        rw [wavyPt_im, wavyPt_im] at h1
        have h2 := Real.exp_injective h1
        exact mul_left_cancel₀ (show mode t ≠ 0 by linarith) (by linarith)
      · obtain ⟨g, hg, hf⟩ := (noCopy_iff_swap _).1 hθ
        exact mem_iUnion.2 ⟨⟨g, hg⟩, hf⟩
    exact measure_mono_null (fun θ h => by rw [hS] at h; exact h.2) (hc.measure_zero volume)
  have h1 : ∀ᵐ r : ℝ × ℝ, r ∉ S := measure_eq_zero_iff_ae_notMem.1 hz
  unfold ThinWalls
  filter_upwards [h1] with r hr hr1
  by_contra h2
  push Not at h2
  exact hr (by rw [hS]; exact ⟨hr1, h2⟩)

/-- **The vacuum universe across a wall is in both halves**: from any time of `[0, 1]` to any later time it is in no single copy of the table, and states without ripples and with momentum zero follow it. -/
theorem wavy_vacuum_both (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (hF : ∀ ħ, 0 < ħ → ∀ n, FirstLaw ħ n (V ħ n)) {τ₀ τ₁ : ℝ} (h0 : τ₀ ∈ Icc (0 : ℝ) 1) (h1 : τ₀ < τ₁) :
    ¬EinsteinLimit.InTable (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ ∧ ThinWalls (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ ∧ ∃ x, FollowsVacuumU (2 * Real.pi) obsO V ptsN x (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := wavy_vacuum_in_table (-1) (2 * Real.pi + 1) (2 * Real.pi + 1) (by linarith)
  exact ⟨wavy_not_inTable h0 h1.le, wavy_thinWalls h0.1, everyVacuumU Real.two_pi_pos V hV hF (wavyP (-1)) (fun _ => 1 / 4) (wavyL (-1)) (-1) τ₀ τ₁ a1 a2 a3 a4 (fun _ _ _ => rfl) a5 a6
    (by linarith [h0.1]) h1 (wavy_moves h0.1) (wavy_thinWalls h0.1)⟩

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded
#print axioms RH.GravityLaw.UnfoldedOnly.wavy_thinWalls
#print axioms RH.GravityLaw.UnfoldedOnly.wavy_vacuum_both
