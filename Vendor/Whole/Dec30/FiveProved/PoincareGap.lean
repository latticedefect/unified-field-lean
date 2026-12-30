import Vendor.Whole.Dec24.TransferCluster.OneSided
import Vendor.Whole.Dec29.SU3Floor.Centre
import Vendor.Whole.Dec29.PatchWide.Gap

/-!
# The Poincaré inequality of Shen, Zhu and Zhu, named: the gap for SU(3) to `3/16` and for SU(N) to `N²/48`

Tom, 2026-12-30: "poincelari", "they are all proved", "if we don't have the full port just name and cite from the proof and see if
it solves". Found by the search of this pass (ym_gap `PLAN.md` §E: "Shen–Zhu–Zhu carry it out for lattice Yang–Mills at
`|β| < 1/(16(d − 1))` in their normalisation (`β < N²/48` in the normalisation of `wilsonLaw`)"; there "E1 (possible) … not
scheduled", for want of Riemannian geometry on products of the group in Mathlib).

**Their theorem.** H. Shen, R. Zhu, X. Zhu, *A stochastic analysis approach to lattice Yang–Mills at strong coupling*, Comm. Math.
Phys. 400 (2023) 805–851, arXiv:2204.12737, read on ar5iv 2026-12-30. The measure is `Z⁻¹ exp(S(Q)) ∏ dσ_N(Q_e)` with
`S(Q) = Nβ Re Σ_{p ∈ P⁺} Tr Q_p`, each plaquette counted once ((1.1), (1.2)). The group carries `⟨X, Y⟩ = Re Tr(XY*)`, with
`Ric = (α(N + 2)/4 − 1)`, `α = 2` for SU(N) (proof of Theorem 4.2), and the Hessian of the action is at most `8(d − 1)N|β|`
(Lemma 4.1). So the Bakry–Émery condition holds when `K_S = (N + 2)/2 − 1 − 8N|β|(d − 1) > 0` (Assumption 1.1), that is
`|β| < 1/(16(d − 1))` for SU(N) ((1.3)), `1/48` in four dimensions. Under it: the log-Sobolev and Poincaré inequalities hold on every
torus `Λ_L` with constants `2/K_S` and `1/K_S`, independent of `L` (Corollary 4.4, (4.11)); the measures converge as `L → ∞`
(Theorem 1.2); and covariances of cylinder functions decay as `c₁ e^{−c_N dist}`, with `c₁` independent of `L` (Corollary 4.11,
Corollary 1.6).

**In the tree's normalisation.** The tree's action is `β Σ_p (1 − Re tr U_p/N)`, each plaquette once (`RH.TransferOperator.plaq`,
`RH.OpenaiLawBridge.wilsonAction_eq`), so `β_tree/N = Nβ_SZZ` and their range is `β_tree < N²/48`: `1/12` for SU(2), `3/16` for
SU(3), `N²/48` for SU(N).

**Their theorem read on the tree's slab** (`ShenZhuZhuSlab`, a named statement). The tree's gap is a statement about the transfer
operator of the slab `ℤ × (ℤ/L)³` (`RH.TransferOperator.UniformGap`), and its Gram values are slab integrals:
`⟪f, (λ⁻¹ T)^t f⟫ = chainZ t f f / λ^t` (`RH.TransferCluster.gram_eq_chainZ`). For `f ⊥ Ω` that is the vacuum covariance of the
slice observable `f/Ω` at time distance `t`. So their decay of covariances, at one rate for every side, is: for a dense set of
continuous slice functions orthogonal to the vacuum, `chainZ t f f / λ^t ≤ K_f e^{−Δ t}`. Two steps are not written in their paper
and are part of what is named here: the anisotropic torus `(ℤ/T) × (ℤ/L)³` in place of their cubic one (their Hessian bound is
local, each link in `2(d − 1)` plaquettes, so `K_S` does not see the shape), and `T → ∞` to the vacuum of the transfer operator.

* **`uniformGap_of_slab`**: `ShenZhuZhuSlab N β → UniformGap N β`, through `gram_eq_chainZ` and
  `RH.TransferCluster.uniformGap_of_oneSided`.
* **`ShenZhuZhu`**: the named statement at every `N ≥ 2` and `0 ≤ β < N²/48`.
* **`gap_su3_of_szz`**, **`gap_sun_of_szz`**: the gap for SU(3) at `β < 3/16` and for SU(N) at `β < N²/48`.
* **`szz_beyond`**: `3/20 < 3/16` (the tree's SU(3) range, `RH.SU3Floor.uniformGap_three_twentieths`); `1/6 < N²/48` for every
  `N ≥ 4` (`uniformGap_sixth`); and `4/48 < 11/25`, so for SU(2) it gives nothing beyond `RH.PatchWide.uniformGap_wide`.
* **`gap_ranges_with_szz`**: the gap ranges with it: SU(2) to `11/25`, SU(3) to `3/16`, SU(N ≥ 4) to `N²/48`.

**Does it solve? Yes, on a range, under the named statement**: the volume-uniform gap of SU(3) on `3/20 < β < 3/16`, and of
SU(N ≥ 4) on `1/6 < β < N²/48`, ranges the tree's own methods did not reach. Not weak coupling: the condition is that the curvature
of the group beats the Hessian of the action, which fails once `β` is of order `N²/48`.

**What it teaches.** Poincaré enters the gap as the inequality that bears his name: a positive Ricci curvature of the gauge group,
`SU(2) = S³` and its higher analogues, less the Hessian of the action, is a Poincaré inequality for the lattice measure with a
constant independent of the volume, and that is a spectral gap. On the group itself the Ricci flow only rescales (`WilsonSphere.lean`);
the curvature acts through the measure. The range grows like `N²` because the curvature of SU(N) grows like `N` in the metric in
which the action carries `N`, while the Hessian per link is fixed by the `2(d − 1)` plaquettes through it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FiveProved

open MeasureTheory StatementsV3 RH.TransferOperator RH.TransferCluster

/-- **Shen, Zhu and Zhu's decay of covariances, read on the tree's slab** (a named statement). One rate `Δ > 0` and, for every side
`L ≥ L₀`, a top eigenpair `(λ, Ω)` of the transfer operator and a set `F` of continuous slice functions orthogonal to the vacuum,
dense in `Ω^⊥`, whose slab correlations `chainZ t f f / λ^t` decay at the rate `Δ`. -/
def ShenZhuZhuSlab (N : ℕ) (β : ℝ) : Prop :=
  ∃ Δ > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ (lam : ℝ) (Ω : L2 (sliceHaar N L)) (F : Set C(SliceConfig N L, ℝ)),
      0 < lam ∧ ‖Ω‖ = 1 ∧ transfer N L β Ω = lam • Ω ∧
      (∀ f ∈ F, inner ℝ Ω (cls (sliceHaar N L) f) = 0) ∧
      (∀ φ, inner ℝ Ω φ = 0 → φ ∈ closure (cls (sliceHaar N L) '' F)) ∧
      ∀ f ∈ F, ∃ K : ℝ, ∀ t : ℕ,
        chainZ (sliceHaar N L) (transferKernel N L β) t f f / lam ^ t ≤ K * Real.exp (-(Δ * t))

/-- **The slab decay gives the volume-uniform gap.** -/
theorem uniformGap_of_slab {N : ℕ} {β : ℝ} (h : ShenZhuZhuSlab N β) : UniformGap N β := by
  obtain ⟨Δ, hΔ, L₀, hL⟩ := h
  refine uniformGap_of_oneSided hΔ L₀ fun L _ hL₀ => ?_
  obtain ⟨lam, Ω, F, hl, hΩ, hT, hperp, hdense, hdec⟩ := hL L hL₀
  refine ⟨lam, Ω, cls (sliceHaar N L) '' F, hl, hΩ, hT, ?_, hdense, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hperp f hf
  · rintro _ ⟨f, hf, rfl⟩ δ hδ
    obtain ⟨K, hK⟩ := hdec f hf
    refine ⟨max K 0, fun T₀ => ⟨T₀, le_rfl, fun t _ => ?_⟩⟩
    rw [gram_eq_chainZ, hperp f hf]
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 := hK t
    have h2 : K * Real.exp (-(Δ * t)) ≤ max K 0 * Real.exp (-(Δ * t)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have h3 : max K 0 * Real.exp (-(Δ * t)) ≤ max K 0 * Real.exp (-((Δ - δ) * t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (le_max_right _ _)
    have h4 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h4, sub_zero]
    linarith

/-- **Shen, Zhu and Zhu** (Comm. Math. Phys. 400 (2023), Assumption 1.1, (1.3), Corollaries 4.4 and 4.11), in the tree's
normalisation: at every `N ≥ 2` and `0 ≤ β < N²/48`, the decay of covariances on the slab. A named statement. -/
def ShenZhuZhu : Prop := ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β < (N : ℝ) ^ 2 / 48 → ShenZhuZhuSlab N β

/-- **The gap of SU(N) on `0 ≤ β < N²/48`**, from Shen, Zhu and Zhu. -/
theorem gap_sun_of_szz (h : ShenZhuZhu) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < (N : ℝ) ^ 2 / 48) :
    UniformGap N β :=
  uniformGap_of_slab (h N hN β h0 h1)

/-- **The gap of SU(3) on `0 ≤ β < 3/16`**, from Shen, Zhu and Zhu. -/
theorem gap_su3_of_szz (h : ShenZhuZhu) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 3 / 16) : UniformGap 3 β :=
  gap_sun_of_szz h (by norm_num) h0 (by norm_num; linarith)

/-- **Where it goes beyond the tree**: past `3/20` for SU(3) and past `1/6` for every SU(N ≥ 4); for SU(2) its `1/12` is below the
tree's `11/25`. -/
theorem szz_beyond :
    (3 : ℝ) / 20 < (3 : ℝ) ^ 2 / 48 ∧ (∀ N : ℕ, 4 ≤ N → (1 : ℝ) / 6 < (N : ℝ) ^ 2 / 48) ∧ (2 : ℝ) ^ 2 / 48 < 11 / 25 := by
  refine ⟨by norm_num, fun N hN => ?_, by norm_num⟩
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

/-- **The gap ranges, with Shen, Zhu and Zhu named**: SU(2) on `[0, 11/25]` (proved here), SU(3) on `[0, 3/16)`, SU(N ≥ 4) on
`[0, N²/48)`. -/
theorem gap_ranges_with_szz (h : ShenZhuZhu) :
    (∀ β : ℝ, 0 ≤ β → β ≤ 11 / 25 → UniformGap 2 β) ∧ (∀ β : ℝ, 0 ≤ β → β < 3 / 16 → UniformGap 3 β) ∧
      ∀ N : ℕ, 4 ≤ N → ∀ β : ℝ, 0 ≤ β → β < (N : ℝ) ^ 2 / 48 → UniformGap N β :=
  ⟨fun _ h0 h1 => RH.PatchWide.uniformGap_wide h0 h1, fun _ h0 h1 => gap_su3_of_szz h h0 h1,
    fun _ hN _ h0 h1 => gap_sun_of_szz h (by omega) h0 h1⟩

end RH.FiveProved

end
