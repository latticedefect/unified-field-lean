import Vendor.Whole.Dec25.RootIILimit.TimesPhase
import Vendor.Whole.Dec24.GravityLaw.Root.Lattice

/-!
# Observables with a bounded gradient that distinguish the points of the table

The hypothesis `Slope` of `TimesPhase.lean` is met by enough observables: **`exists_separating_slope`**, countably many observables, each a `C¹` function on the table with a
bounded hyperbolic gradient, which distinguish the points of the table (`Root.Separating`, the hypothesis of `RootII`).

`bumpObs a ρ`: the function `φ(cosh d(z, W a) − 1)` of the distance to the orbit of `a`, `φ` smooth and `0` from `cosh ρ − 1` on. When the ball of radius `ρ` round `a` lies in the
table it is, on the table, a smooth function of `z` with compact support.

Used by name: `orbObs` (`Root/Lattice.lean`), `eq_one_of_mem_tile` (`Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean`), Mathlib's `Real.smoothTransition`,
`UpperHalfPlane.cosh_dist`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology

/-- `1` at `0`, positive below `θ`, `0` from `θ` on. -/
def cut (θ t : ℝ) : ℝ := Real.smoothTransition (1 - t / θ)

theorem cut_zero {θ t : ℝ} (hθ : 0 < θ) (h : θ ≤ t) : cut θ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, one_le_div hθ]; exact h)

theorem cut_pos {θ t : ℝ} (hθ : 0 < θ) (h : t < θ) : 0 < cut θ t :=
  Real.smoothTransition.pos_of_pos (by rw [sub_pos, div_lt_one hθ]; exact h)

theorem contDiff_cut (θ : ℝ) : ContDiff ℝ 1 (cut θ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const θ))

/-- The observable `φ(cosh d(z, W a) − 1)`. -/
def bumpObs (a : ℍ) (ρ : ℝ) : Obs := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z => cut (Real.cosh ρ - 1) (Real.cosh ((orbObs a).1 z) - 1))
    ((contDiff_cut _).continuous.comp ((Real.continuous_cosh.comp (orbObs a).1.continuous).sub continuous_const)) 1 fun z => ?_, fun g z => ?_⟩
  · change ‖cut _ _‖ ≤ 1
    rw [cut, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · show cut _ (Real.cosh ((orbObs a).1 (g • z)) - 1) = cut _ (Real.cosh ((orbObs a).1 z) - 1)
    rw [(orbObs a).2 g z]

theorem bumpObs_apply (a : ℍ) (ρ : ℝ) (z : ℍ) :
    (bumpObs a ρ).1 z = cut (Real.cosh ρ - 1) (Real.cosh (min (Metric.infDist z (range fun g : W => g • a)) 1) - 1) := rfl

/-- The same function of the distance to `a`, in complex coordinates. -/
def bumpC (a : ℍ) (ρ : ℝ) (w : ℂ) : ℝ := cut (Real.cosh ρ - 1) (((w.re - a.re) ^ 2 + (w.im - a.im) ^ 2) / (2 * w.im * a.im))

theorem bumpC_apply (a : ℍ) (ρ : ℝ) (z : ℍ) : bumpC a ρ z = cut (Real.cosh ρ - 1) (Real.cosh (dist z a) - 1) := by
  rw [bumpC, cosh_dist']
  congr 1
  have h1 := z.im_pos.ne'
  have h2 := a.im_pos.ne'
  simp only [coe_re, coe_im]
  field_simp
  ring

section bump

variable {a : ℍ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
include hρ

theorem theta_pos : 0 < Real.cosh ρ - 1 := sub_pos.2 (Real.one_lt_cosh.2 hρ.ne')

theorem cosh_sub_ge {d : ℝ} (h : ρ ≤ d) : Real.cosh ρ - 1 ≤ Real.cosh d - 1 :=
  sub_le_sub_right (Real.cosh_le_cosh.2 (by rw [abs_of_pos hρ, abs_of_pos (hρ.trans_le h)]; exact h)) 1

theorem bumpC_contDiffOn : ContDiffOn ℝ 1 (bumpC a ρ) upper := by
  refine (contDiff_cut _).comp_contDiffOn (ContDiffOn.div ?_ ?_ fun w hw => ?_)
  · exact (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).contDiffOn
  · exact ((contDiff_const.mul Complex.imCLM.contDiff).mul contDiff_const).contDiffOn
  · have h1 : 0 < w.im := hw
    have := a.im_pos
    exact (by positivity : 0 < 2 * w.im * a.im).ne'

/-- Its gradient is bounded: it has compact support. -/
theorem bumpC_slope (v : ℂ) : ∃ C : ℝ, ∀ z : ℍ, |z.im * fderiv ℝ (bumpC a ρ) z v| ≤ C := by
  have hs := bumpC_contDiffOn (a := a) hρ
  have hc : Continuous fun z : ℍ => z.im * fderiv ℝ (bumpC a ρ) z v :=
    continuous_im.mul (((hs.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl).comp_continuous continuous_coe fun z => z.im_pos).clm_apply continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_closedBall a ρ).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall a ρ
  · exact (hM z hz).trans (le_max_left _ _)
  · have h1 : bumpC a ρ =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := by
      have h2 : ∀ᶠ y : ℍ in 𝓝 z, y ∉ Metric.closedBall a ρ := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz
      have h3 := isOpenEmbedding_coe.map_nhds_eq z
      rw [← h3, EventuallyEq, eventually_map]
      filter_upwards [h2] with y hy
      rw [Metric.mem_closedBall, not_le] at hy
      rw [bumpC_apply]
      exact cut_zero (theta_pos hρ) (cosh_sub_ge hρ hy.le)
    rw [h1.fderiv_eq]
    simp

include hρ1

/-- **On the table the two functions agree**, when the ball round `a` lies in the table. -/
theorem bump_eq (hb : Metric.ball a ρ ⊆ tile) {z : ℍ} (hz : z ∈ tile) : bumpC a ρ z = (bumpObs a ρ).1 z := by
  have hθ := theta_pos hρ
  have hne : (range fun g : W => g • a).Nonempty := range_nonempty _
  have hle : Metric.infDist z (range fun g : W => g • a) ≤ dist z a := Metric.infDist_le_dist_of_mem ⟨1, one_smul _ _⟩
  -- the other points of the orbit are far
  have hfar : ∀ g : W, g ≠ 1 → ρ ≤ dist z (g • a) := fun g hg => by
    by_contra hlt
    push Not at hlt
    have h1 : g⁻¹ • z ∈ tile := hb (by
      rw [Metric.mem_ball]
      have := dist_smul g (g⁻¹ • z) a
      rw [smul_inv_smul] at this
      rwa [← this])
    exact hg (inv_eq_one.1 (eq_one_of_mem_tile hz h1))
  rw [bumpC_apply, bumpObs_apply]
  rcases lt_or_ge (dist z a) ρ with h | h
  · have e : Metric.infDist z (range fun g : W => g • a) = dist z a := by
      refine le_antisymm hle ((Metric.le_infDist hne).2 ?_)
      rintro _ ⟨g, rfl⟩
      by_cases hg : g = 1
      · simp only [hg, one_smul]; exact le_rfl
      · exact h.le.trans (hfar g hg)
    rw [e, min_eq_left (h.le.trans hρ1)]
  · have h1 : ρ ≤ Metric.infDist z (range fun g : W => g • a) := (Metric.le_infDist hne).2 (by
      rintro _ ⟨g, rfl⟩
      by_cases hg : g = 1
      · simp only [hg, one_smul]; exact h
      · exact hfar g hg)
    rw [cut_zero hθ (cosh_sub_ge hρ h), cut_zero hθ (cosh_sub_ge hρ (le_min h1 hρ1))]

theorem bumpObs_slope (hb : Metric.ball a ρ ⊆ tile) : ∃ C, Slope C (bumpObs a ρ) := by
  obtain ⟨C₁, h1⟩ := bumpC_slope (a := a) hρ 1
  obtain ⟨C₂, h2⟩ := bumpC_slope (a := a) hρ Complex.I
  exact ⟨max C₁ C₂, bumpC a ρ, bumpC_contDiffOn hρ, fun z hz => bump_eq hρ hρ1 hb hz,
    fun z => ⟨(h1 z).trans (le_max_left _ _), (h2 z).trans (le_max_right _ _)⟩⟩

end bump

/-- The observable `0`. -/
def zeroObs : Obs := ⟨0, fun _ _ => rfl⟩

theorem zeroObs_slope : Slope 0 zeroObs := ⟨fun _ => 0, contDiffOn_const, fun _ _ => rfl, fun z => by simp⟩

open Classical in
/-- The observables: the bumps whose ball lies in the table, `0` for the others. -/
def smoothObs (v : ℕ) : Obs :=
  if Metric.ball (TopologicalSpace.denseSeq ℍ (Nat.unpair v).1) (1 / ((Nat.unpair v).2 + 1 : ℝ)) ⊆ tile then
    bumpObs (TopologicalSpace.denseSeq ℍ (Nat.unpair v).1) (1 / ((Nat.unpair v).2 + 1 : ℝ)) else zeroObs

theorem smoothObs_slope (v : ℕ) : ∃ C, Slope C (smoothObs v) := by
  rw [smoothObs]
  split_ifs with h
  · refine bumpObs_slope (by positivity) ?_ h
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.unpair v).2]
  · exact ⟨0, zeroObs_slope⟩

/-- **They distinguish the points of the table.** -/
theorem smoothObs_separating : Separating smoothObs := by
  intro z hz w hw hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_tile z hz
  have hd : 0 < dist z w := dist_pos.2 hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < min (r / 2) (dist z w / 2) by positivity)
  set ρ : ℝ := 1 / ((k : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have k1 := hk.trans_le (min_le_left _ _)
  have k2 := hk.trans_le (min_le_right _ _)
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℍ).exists_dist_lt z hρ0
  set a := TopologicalSpace.denseSeq ℍ j with ha
  have hb : Metric.ball a ρ ⊆ tile := fun y hy => hball (by
    rw [Metric.mem_ball] at hy ⊢
    have := dist_triangle y a z
    rw [dist_comm a z] at this
    linarith)
  have hθ := theta_pos hρ0
  refine ⟨Nat.pair j k, ?_⟩
  have e : smoothObs (Nat.pair j k) = bumpObs a ρ := by
    rw [smoothObs, Nat.unpair_pair]
    exact if_pos hb
  rw [e, ← bump_eq hρ0 hρ1 hb hz, ← bump_eq hρ0 hρ1 hb hw, bumpC_apply, bumpC_apply]
  have h1 : 0 < cut (Real.cosh ρ - 1) (Real.cosh (dist z a) - 1) := cut_pos hθ (sub_lt_sub_right
    (Real.cosh_lt_cosh.2 (by rw [abs_of_nonneg dist_nonneg, abs_of_pos hρ0]; exact hj)) 1)
  have h2 : ρ ≤ dist w a := by
    have := dist_triangle z a w
    rw [dist_comm a w] at this
    linarith
  rw [cut_zero hθ (cosh_sub_ge hρ0 h2)]
  exact h1.ne'

/-- **Countably many observables with bounded gradients distinguish the points of the table.** -/
theorem exists_separating_slope : ∃ f : ℕ → Obs, Separating f ∧ ∀ v, ∃ C, Slope C (f v) := ⟨smoothObs, smoothObs_separating, smoothObs_slope⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.exists_separating_slope
