import Vendor.Whole.Dec21.BilliardBound.KernelCalculus

/-!
# Bumps: the smoothing kernel as a parameter

The even sector's smoothing operator `KopE` (`TrackC2/EvenExt.lean`) is built on one bump, `hb u = expNegInvGlue (1/100 − u)`
(`Vendor/Whole/Dec21/BilliardBound/Kernel.lean`). Its proofs use of `hb` only that it is smooth and vanishes for `u ≥ 1/100`.
Here that is a class, `Bump b`, so that the operator, its compactness on the cusp forms, its commuting with the Laplacian and the
Hecke operators, and the even Hecke–Maaß wave it produces, can be had for any bump.

What it is for: one fixed bump can kill every even cusp form (its Selberg transform can vanish at every even eigenvalue). The
shrunk bumps `bε ε u = hb (u / ε)` cannot all kill a nonzero one: as `ε → 0` they form an approximate identity.

| tree | names | what it is |
|---|---|---|
| `Vendor/Whole/Dec21/BilliardBound/Kernel.lean` | `uu`, `uu_symm`, `Cut`, `kernel_support`, `hb`, `hb_contDiff`, `hb_cut`, `hb_nonneg`, `hb_pos` | point pair, cut-off, the bump |
| `Vendor/Whole/Dec21/BilliardBound/Smoothing.lean` | `Good`, `upper`, `coe_mem_upper` | a smooth kernel of local compact support |
| `Vendor/Whole/Dec21/BilliardBound/KernelCalculus.lean` | `Phi0`, `good_Phi0`, `uu_contDiffOn` | the proof of `good_PhiB` is `good_Phi0`'s, word for word |
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open MeasureTheory Set UpperHalfPlane Topology Filter
open RH.BilliardBound (uu uu_symm Cut kernel_support hb hb_contDiff hb_cut hb_nonneg hb_pos Good upper coe_mem_upper
  uu_contDiffOn Phi0)

open scoped ContDiff

/-- **A bump**: smooth, and zero for `u ≥ 1/100`. -/
class Bump (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  cut : Cut b

/-- The point-pair kernel `b(uu z w)` of a bump. -/
def PhiB (b : ℝ → ℝ) (p : ℂ × ℂ) : ℂ := ((b (uu p.1 p.2) : ℝ) : ℂ)

theorem PhiB_symm (b : ℝ → ℝ) (z w : ℂ) : PhiB b (z, w) = PhiB b (w, z) := by simp only [PhiB, uu_symm z w]

/-- **The kernel of a bump is smooth and of local compact support.** -/
theorem good_PhiB (b : ℝ → ℝ) [hB : Bump b] : Good (PhiB b) := by
  refine ⟨?_, fun z₀ hz₀ => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hB.smooth.comp_contDiffOn uu_contDiffOn)
  · let ζ : ℍ := ⟨z₀, hz₀⟩
    refine ⟨UpperHalfPlane.coe '' Metric.ball ζ 1, ?_, Metric.closedBall ζ 2, isCompact_closedBall _ _, ?_⟩
    · exact (isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨ζ, Metric.mem_ball_self one_pos, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ w hw
      simp only [PhiB]
      rw [kernel_support hB.cut hz hw, Complex.ofReal_zero]

/-- The tree's bump is a bump. -/
instance bump_hb : Bump hb := ⟨hb_contDiff, hb_cut⟩

/-- On the tree's bump the kernel is `Phi0`. -/
theorem PhiB_hb : PhiB hb = Phi0 := rfl

/-- **The bump shrunk by `ε`**: `bε ε u = hb (u / ε)`, supported in `u < ε/100`. -/
def bε (ε : ℝ) (u : ℝ) : ℝ := hb (u / ε)

/-- For `0 < ε ≤ 1` the shrunk bump is a bump. -/
theorem bump_bε {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : Bump (bε ε) := by
  refine ⟨hb_contDiff.comp (contDiff_id.div_const ε), hb_cut.1.comp (continuous_id.div_const ε), fun u hu => ?_⟩
  have hu0 : 0 ≤ u := le_trans (by norm_num) hu
  have : u ≤ u / ε := by rw [le_div_iff₀ h0]; nlinarith
  exact hb_cut.2 _ (le_trans hu this)

theorem bε_nonneg (ε u : ℝ) : 0 ≤ bε ε u := hb_nonneg _

/-- The shrunk bump is positive on `u < ε/100`. -/
theorem bε_pos {ε u : ℝ} (h0 : 0 < ε) (hu : u < ε / 100) : 0 < bε ε u :=
  hb_pos (by rw [div_lt_iff₀ h0]; linarith)

/-- The shrunk bump vanishes at `u ≥ ε/100`. -/
theorem bε_zero {ε u : ℝ} (h0 : 0 < ε) (hu : ε / 100 ≤ u) : bε ε u = 0 :=
  hb_cut.2 _ (by rw [le_div_iff₀ h0]; linarith)

end RH.WaveSystem.Bump
