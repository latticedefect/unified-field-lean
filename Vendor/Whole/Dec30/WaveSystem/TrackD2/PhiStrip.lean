import Vendor.Whole.Dec30.WaveSystem.TrackD2.Transform
import Vendor.FLT.Definitions.Def_AutomorphicForm_EisensteinScattering

/-!
# Layer 2c, Track D2, stage 2: the scattering function on the strip `½ ≤ Re s ≤ σ₁`

**Tree hits used by name.**
* `RH.Paths.Scattering.phi_differentiableAt_of_half_lt_re_vendored` (`Vendor/Nov01/Scattering.lean:203`): `φ` holomorphic on
  `Re s > ½`, `s ≠ 1`.
* `RH.EisensteinRung.phi_differentiableAt_line_vendored` (`Vendor/Nov07/EisensteinRung.lean:81`): `φ` holomorphic at
  `½ + ir`, `r ≠ 0`.
* `RH.Paths.Scattering.tendsto_phi_half_vendored` (`Vendor/Nov01/Scattering.lean:156`): `φ → −1` at `½`.
* `RH.Paths.Scattering.norm_phi_critical_vendored`, `norm_phi_of_re_eq_half_vendored`: `|φ| = 1` on `Re s = ½`.
* `RH.WaveSystem.norm_phi_le_two_mul` (`WaveSystem/PhiBound.lean`): `‖φ(s)‖ ≤ 2σ₀` on `½ < Re s ≤ σ₀`, `|Im s| ≥ 1`.
* `eisensteinScattering`, `eisensteinScattering_residue_one`, `differentiableAt_eisensteinScattering`
  (`Vendor/FLT/Definitions/Def_AutomorphicForm_EisensteinScattering.lean`): the same quotient `Λ(2s − 1)/Λ(2s)` (equal to
  `phi` by `rfl`), `(s − 1) φ(s) → 3/π`, and holomorphy where `Λ(2s) ≠ 0`.
* Mathlib: `completedRiemannZeta_residue_one`, `Complex.differentiableOn_compl_singleton_and_continuousAt_iff` (removable
  singularities), `continuousAt_update_same`.

**Here.**
* **`phiT`** `= φ` with its true value `−1` at `½`. **`phiT_differentiableAt`**: holomorphic at every `s` with
  `Re s ≥ ½`, `s ≠ 1`; at `½` by the removable singularity (`phiT_differentiableAt_half`; `Λ(2z) ≠ 0` near `z = ½` by the
  pole of `Λ` at `1`).
* **`norm_phiT_line`**: `‖phiT(½ + it)‖ = 1` for every `t`; **`norm_phiT_le`**: `‖phiT s‖ ≤ 2σ₀` on
  `½ ≤ Re s ≤ σ₀`, `|Im s| ≥ 1`.
* **`phi_mul_sub_pole`**: for `G` holomorphic at `1`, `φ(s)G(s) − (3/π)G(1)/(s − 1) = O(1)` near `1`: the simple pole of
  `φ` at `1` with residue `3/π`.

**What is not here.** Bounds for `|Im s| < 1` beyond continuity on compacts (used in `TrackD2/Contour.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD2

open Complex Filter Topology RH.Paths.Scattering
open scoped ComplexConjugate Real

theorem eisensteinScattering_eq_phi : eisensteinScattering = phi := rfl

/-- **`φ` with its true value at `½`**: `φ(½) = −1` (the raw quotient there is `Λ(0)/Λ(1)`). -/
def phiT : ℂ → ℂ := Function.update phi (1 / 2) (-1)

theorem phiT_of_ne {s : ℂ} (h : s ≠ 1 / 2) : phiT s = phi s := Function.update_of_ne h _ _

theorem phiT_half : phiT (1 / 2) = -1 := Function.update_self _ _ _

theorem phiT_eventuallyEq {s : ℂ} (h : s ≠ 1 / 2) : phiT =ᶠ[𝓝 s] phi := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with z hz
  exact phiT_of_ne hz

/-- `φ` is holomorphic on the closed strip `Re s ≥ ½` away from `½` and `1`. -/
theorem phi_differentiableAt_strip {s : ℂ} (hs : 1 / 2 ≤ s.re) (h1 : s ≠ 1) (hh : s ≠ 1 / 2) :
    DifferentiableAt ℂ phi s := by
  rcases hs.lt_or_eq with hlt | heq
  · exact phi_differentiableAt_of_half_lt_re_vendored hlt h1
  · have hs' : s = (1 / 2 : ℂ) + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp [← heq]
    have him : s.im ≠ 0 := by
      intro h0
      apply hh
      rw [hs', h0]
      simp
    rw [hs']
    exact RH.EisensteinRung.phi_differentiableAt_line_vendored him

/-- `Λ(2z) ≠ 0` near `z = ½`, `z ≠ ½`: `Λ` has a pole at `1`. -/
theorem completedZeta_two_mul_ne_near_half :
    ∀ᶠ z in 𝓝[≠] (1 / 2 : ℂ), completedRiemannZeta (2 * z) ≠ 0 := by
  have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * completedRiemannZeta s ≠ 0 :=
    completedRiemannZeta_residue_one.eventually_ne one_ne_zero
  have htend : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] (1 / 2)) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun z : ℂ => 2 * z) := by fun_prop
      have h := hc.tendsto (1 / 2)
      have e : (2 : ℂ) * (1 / 2) = 1 := by norm_num
      rw [e] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
      intro h
      apply hz
      linear_combination h / 2
  filter_upwards [htend.eventually hev] with z hz h0
  apply hz
  rw [h0, mul_zero]

/-- `φ` is holomorphic on a punctured neighbourhood of `½`. -/
theorem eventually_differentiableAt_phi_half : ∀ᶠ z in 𝓝[≠] (1 / 2 : ℂ), DifferentiableAt ℂ phi z := by
  have hnear : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), z ≠ 0 ∧ z ≠ 1 :=
    (continuousAt_id.eventually_ne (by norm_num)).and (continuousAt_id.eventually_ne (by norm_num))
  filter_upwards [completedZeta_two_mul_ne_near_half, self_mem_nhdsWithin, nhdsWithin_le_nhds hnear]
    with z hz hz' hz01
  obtain ⟨h0, h1⟩ := hz01
  have hzh : z ≠ 1 / 2 := hz'
  rw [← eisensteinScattering_eq_phi]
  refine differentiableAt_eisensteinScattering ?_ ?_ (mul_ne_zero two_ne_zero h0) ?_ hz
  · intro h; apply hzh; linear_combination h / 2
  · intro h; apply h1; linear_combination h / 2
  · intro h; apply hzh; linear_combination h / 2

/-- **The removable singularity at `½`.** -/
theorem phiT_differentiableAt_half : DifferentiableAt ℂ phiT (1 / 2) := by
  set U : Set ℂ := {z | z ∈ ({1 / 2} : Set ℂ)ᶜ → DifferentiableAt ℂ phi z} with hUdef
  have hU : U ∈ 𝓝 (1 / 2 : ℂ) := eventually_nhdsWithin_iff.mp eventually_differentiableAt_phi_half
  have hd : DifferentiableOn ℂ phiT (U \ {1 / 2}) := by
    rintro z ⟨hzU, hz⟩
    have hz' : z ≠ 1 / 2 := hz
    exact ((hzU hz).congr_of_eventuallyEq (phiT_eventuallyEq hz')).differentiableWithinAt
  have hc : ContinuousAt phiT (1 / 2) := by
    unfold phiT
    rw [continuousAt_update_same]
    exact tendsto_phi_half_vendored
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp ⟨hd, hc⟩).differentiableAt hU

/-- **`phiT` is holomorphic on the closed strip `Re s ≥ ½` minus the pole at `1`.** -/
theorem phiT_differentiableAt {s : ℂ} (hs : 1 / 2 ≤ s.re) (h1 : s ≠ 1) : DifferentiableAt ℂ phiT s := by
  by_cases hh : s = 1 / 2
  · rw [hh]
    exact phiT_differentiableAt_half
  · exact (phi_differentiableAt_strip hs h1 hh).congr_of_eventuallyEq (phiT_eventuallyEq hh)

/-- **Unitarity on the whole line**, the centre included: `‖phiT(½ + it)‖ = 1`. -/
theorem norm_phiT_line (t : ℝ) : ‖phiT (1 / 2 + t * I)‖ = 1 := by
  by_cases ht : (1 / 2 : ℂ) + t * I = 1 / 2
  · rw [ht, phiT_half]
    simp
  · rw [phiT_of_ne ht]
    exact norm_phi_critical_vendored t

/-- **The bound on the strip, away from the real axis**: `‖phiT s‖ ≤ 2σ₀`. -/
theorem norm_phiT_le {s : ℂ} {σ₀ : ℝ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ σ₀) (h3 : 1 ≤ |s.im|) :
    ‖phiT s‖ ≤ 2 * σ₀ := by
  have hne : s ≠ 1 / 2 := by
    intro h
    rw [h] at h3
    norm_num at h3
  rw [phiT_of_ne hne]
  rcases h1.lt_or_eq with hlt | heq
  · exact RH.WaveSystem.norm_phi_le_two_mul hlt h2 h3
  · rw [norm_phi_of_re_eq_half_vendored heq.symm]
    linarith

/-- `(s − 1)φ(s)`, with its limit `3/π` at `1`. -/
def psiOne : ℂ → ℂ := Function.update (fun s => (s - 1) * phi s) 1 (3 / π)

theorem psiOne_differentiableAt : DifferentiableAt ℂ psiOne 1 := by
  set U : Set ℂ := {s | 1 / 2 < s.re} with hUdef
  have hU : U ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
  have hd : DifferentiableOn ℂ psiOne (U \ {1}) := by
    rintro z ⟨hzU, hz⟩
    have hz' : z ≠ 1 := hz
    have h := (differentiableAt_id.sub_const 1).mul (phi_differentiableAt_of_half_lt_re_vendored hzU hz')
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hz'] with w hw
    exact Function.update_of_ne hw _ _
  have hc : ContinuousAt psiOne 1 := by
    unfold psiOne
    rw [continuousAt_update_same]
    exact eisensteinScattering_residue_one
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp ⟨hd, hc⟩).differentiableAt hU

/-- **The simple pole of `φ` at `1`, residue `3/π`**: `φ(s)G(s) − (3/π)G(1)/(s − 1) = O(1)` near `1`. -/
theorem phi_mul_sub_pole {G : ℂ → ℂ} (hG : DifferentiableAt ℂ G 1) :
    (fun s => phi s * G s - 3 / π * G 1 / (s - 1)) =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
  set Φ : ℂ → ℂ := fun s => psiOne s * G s with hΦdef
  have hΦ : DifferentiableAt ℂ Φ 1 := psiOne_differentiableAt.mul hG
  have hΦ1 : Φ 1 = 3 / π * G 1 := by simp [hΦdef, psiOne]
  obtain ⟨c, hc⟩ := hΦ.isBigO_sub.bound
  refine Asymptotics.IsBigO.of_bound c ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hc] with s hs hcs
  have hs' : s ≠ 1 := hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs'
  have e : phi s * G s - 3 / π * G 1 / (s - 1) = (Φ s - Φ 1) / (s - 1) := by
    rw [hΦ1]
    simp only [hΦdef, psiOne, Function.update_of_ne hs']
    field_simp
  rw [e, norm_div, Pi.one_apply, norm_one, mul_one, div_le_iff₀ (norm_pos_iff.mpr hs1)]
  exact hcs

/-- The same for `phiT` (which is `φ` near `1`). -/
theorem phiT_mul_sub_pole {G : ℂ → ℂ} (hG : DifferentiableAt ℂ G 1) :
    (fun s => phiT s * G s - 3 / π * G 1 / (s - 1)) =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
  refine (phi_mul_sub_pole hG).congr' ?_ EventuallyEq.rfl
  have h1 : (1 : ℂ) ≠ 1 / 2 := by norm_num
  filter_upwards [nhdsWithin_le_nhds (phiT_eventuallyEq h1)] with s hs
  rw [hs]

end RH.WaveSystem.TrackD2
