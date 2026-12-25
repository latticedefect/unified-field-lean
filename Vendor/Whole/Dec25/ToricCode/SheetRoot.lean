import Vendor.Whole.Dec25.ToricCode.MatchedArea
import Vendor.Whole.Dec25.ToricCode.SheetHole
import Vendor.Whole.Dec25.WaveDoors.Gauge
import Vendor.Whole.Dec25.PictureJoins.InnerHorizon
import Vendor.Whole.Dec25.WeakCoupling.WeakCoupling

/-!
# The area law at the roots: the prime's hole, the one-box input, and the waves' Ramanujan bound

Tom, 2026-12-25: "write it up and then drive to the root". `LIVE_PROOF.md` §3 lists the places where the Yang–Mills chain and
the gravity root meet. This file carries the area law of `WilsonArea.lean` to three of them.

**The stiffness, on the prime's hole** (strong coupling). The hole of the prime `q` has `M = (q + 1)/4`, `a = √q/2`; its inner
horizon turns at `Ω₋ = 2√q/(q + 1)` (`inner_omega_eq_ratio`), the Wilson factor at the bridge coupling. For `q ≥ 4·10⁸`, at
the matched coupling:
* `wilson_area_inner_horizon`: `|⟨W(R × T)⟩| ≤ 3 (9500 Ω₋)^{R T}` on the 4D lattice of OpenAI's statement.
* `sheet_hole_at_prime`: the hole of the time sheet (`SheetHole.lean`: its horizons are the weights of the states without
  and with flux) has mined share at most `½ (9500 Ω₋)^{m²}` and spin squared at most `2 (9500 Ω₋)^{m²}`.

**The one-box input, link 5** (every coupling). `RH.OneBox.SmallBox 2 β` is the open input of the Yang–Mills chain at weak
coupling. Where it holds:
* `boxDefect_decay_of_smallBox`: the defect of the box of side `L₀` is at most `16 e^{−c L₀}` from some side on
  (`RH.WeakCoupling.torusExcess_dichotomy`).
* **`sheet_mined_of_smallBox`**: the mined share of the hole of every seam on the side `2L₀` is at most `512 e^{−2c L₀}`: the
  sheet's hole loses its inner horizon exponentially in the side.
* **`wilson_of_smallBox`**: `|⟨W(R × T)⟩| ≤ (4^t + 1)(512 e^{−2c L₀})^t`, `t = R T/(2L₀)²`.
This is decay in the side, not in the area: the one-box input gives the gap, and the area law asks for more
(`VortexDecay.VortexArea`).

**Ramanujan, the root's open input.** `RH.WaveDoors.rp_iff_gauge` has `RamanujanPetersson` as a bound by the Wilson weight
at the matched coupling. `rp_iff_inner_omega`, `rp_iff_face_weight`: the same bound read as the inner horizon's angular
velocity of the prime's hole, and as the fundamental face weight `κ₁` of the 4D flux sum at the matched coupling.

Test for triviality. `inner_omega_eq_ratio`, `rp_iff_inner_omega`, `rp_iff_face_weight` and the `Ω₋` in the first two
bounds are one number written three ways: the matched coupling is defined by `r₁(β*) = 2√q/(q + 1)`. What is not by
definition: the 4D bounds themselves (`MatchedArea.lean`), and the two statements under `SmallBox`, which use
`seam_deficit_le_boxDefect` (doubling the period at most squares the flux weight) and the dichotomy of the free energy.
`RamanujanPetersson` is not proved and nothing here uses it as a hypothesis: no statement bounds a 4D observable by a
wave's eigenvalue.

What is not here: an area law from the one-box input; any statement at weak coupling without that input.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 RH.CubeGlue RH.OneBox RH.OpenaiLawBridge RH.PenroseProcess
open RH.KerrComplexTime (rp rm omm)
open RH.ClassGaugeBridge RH.YangMillsTheta RH.BilliardBound
open RH.GravityLaw.WaveRamanujan (RamanujanPetersson)
open YangMills (timeAxis Axis wilsonLaw)
open YangMills.WilsonDoubling (coreHaar rect)

/-! ## The prime's hole -/

/-- The inner horizon of the hole of `q` turns at Ramanujan's ratio. -/
theorem inner_omega_eq_ratio {q : ℝ} (hq : 1 < q) : omm ((q + 1) / 4) (√q / 2) = 2 * √q / (q + 1) := by
  rw [RH.PictureJoins.inner_omega_eq_wilson hq]
  exact (r1_couplingStar hq).2

/-- **The area law at the coupling of the prime's hole**: `|⟨W(R × T)⟩| ≤ 3 (9500 Ω₋)^{R T}`. -/
theorem wilson_area_inner_horizon {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) {m : ℕ+} {L : ℕ} (hL : m.val = 2 * L) {i : Axis}
    (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = m.val) (hT : 2 ^ q' * T = m.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup 1) m (matchedCoupling q) (coreHaar (suGroup 1))‖ ≤
      3 * (9500 * omm ((q + 1) / 4) (√q / 2)) ^ (R * T) := by
  rw [inner_omega_eq_ratio (by linarith)]
  exact wilson_area_matched_of_le hq hL hi p q' R T hR hT hq'

/-- **The hole of the time sheet at the coupling of the prime's hole**: its mined share is at most `½ (9500 Ω₋)^{m²}` and its
spin squared at most `2 (9500 Ω₋)^{m²}`. -/
theorem sheet_hole_at_prime {q : ℝ} (hq : 4 * 10 ^ 8 ≤ q) {m : ℕ+} (hm : 2 ≤ m.val) {i : Axis} (hi : i ≠ timeAxis) :
    1 - irrShare (wordMass m (matchedCoupling q))
          (wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) (matchedCoupling q)) ≤
        1 / 2 * (9500 * omm ((q + 1) / 4) (√q / 2)) ^ (m.val ^ 2) ∧
      (wordSpin (planeSeam (L := m) (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0) (matchedCoupling q) /
          wordMass m (matchedCoupling q)) ^ 2 ≤
        2 * (9500 * omm ((q + 1) / 4) (√q / 2)) ^ (m.val ^ 2) := by
  obtain ⟨h1, -, h3⟩ := matched_range hq
  have h0 := (matchedCoupling_pos h1).le
  have hs : (0 : ℝ) ≤ sheetBase := Nat.cast_nonneg _
  have hε := mul_le_mul_of_nonneg_left (eps_le (matchedCoupling q)) hs
  have hX0 : 0 ≤ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * matchedCoupling q)))) :=
    mul_nonneg zero_le_two (mul_nonneg hs (eps_nonneg h0))
  have hX : 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * matchedCoupling q)))) ≤ 9500 * omm ((q + 1) / 4) (√q / 2) := by
    rw [inner_omega_eq_ratio h1]
    have := matched_base_le hq
    linarith
  have hstrong : (sheetBase : ℝ) * (1 - Real.exp (-(2 * matchedCoupling q))) ≤ 1 / 2 := by linarith
  have hpow := pow_le_pow_left₀ hX0 hX (m.val ^ 2)
  exact ⟨(sheet_mined_le hm h0 hstrong hi).trans (by linarith), (sheet_spin_sq_le hm h0 hstrong hi).trans (by linarith)⟩

/-! ## The one-box input -/

/-- **Where the one-box input holds the defect of the box falls exponentially in the side**, and so does the bound it puts
on the flux: `D ≤ 16 e^{−c L₀}` and `D²/(1 − D) ≤ 512 e^{−2c L₀}`. -/
theorem boxDefect_decay_of_smallBox {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox 2 β) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₁ : ℕ, ∀ L₀ : ℕ, L₁ ≤ L₀ → 2 ≤ L₀ ∧ boxDefect 2 β L₀ ≤ 16 * Real.exp (-(c * L₀)) ∧
      0 ≤ boxDefect 2 β L₀ ^ 2 / (1 - boxDefect 2 β L₀) ∧
      boxDefect 2 β L₀ ^ 2 / (1 - boxDefect 2 β L₀) ≤ 512 * Real.exp (-(2 * c * L₀)) := by
  rcases RH.WeakCoupling.torusExcess_dichotomy 2 hβ with hbig | ⟨-, c, hc, L₁, hL₁⟩
  · obtain ⟨L, hL, hlt⟩ := (RH.WeakCoupling.smallBox_iff_torusExcess 2 hβ).1 h
    exact absurd (hbig L hL) (not_le.2 hlt)
  · refine ⟨c, hc, max (max L₁ ⌈32 / c⌉₊) 2, fun L₀ hL₀ => ?_⟩
    have h2 : 2 ≤ L₀ := le_trans (le_max_right _ _) hL₀
    have hL1 : L₁ ≤ L₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL₀
    have hL2 : ⌈32 / c⌉₊ ≤ L₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL₀
    have hcn : 32 ≤ c * L₀ := by
      have : 32 / c ≤ (L₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL2)
      rwa [div_le_iff₀ hc, mul_comm] at this
    set E := Real.exp (-(c * L₀)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : 16 * E ≤ 1 / 2 := by
      have he : c * L₀ + 1 ≤ Real.exp (c * L₀) := Real.add_one_le_exp _
      have hpos : 0 < Real.exp (c * L₀) := Real.exp_pos _
      have : E * Real.exp (c * L₀) = 1 := by rw [hE, ← Real.exp_add]; simp
      nlinarith
    have hD0 := RH.YmChainJoins.boxDefect_nonneg (N := 2) hβ h2
    have hD : boxDefect 2 β L₀ ≤ 16 * E :=
      (RH.WeakCoupling.boxDefect_le_torusExcess 2 hβ h2).trans (by have := hL₁ L₀ hL1; linarith)
    have hD2 : boxDefect 2 β L₀ ≤ 1 / 2 := hD.trans hE1
    have e : Real.exp (-(2 * c * L₀)) = E ^ 2 := by
      rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine ⟨h2, hD, div_nonneg (sq_nonneg _) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith), e]
    nlinarith [mul_nonneg hD0 hD0, mul_le_mul hD hD hD0 (by positivity : (0 : ℝ) ≤ 16 * E), sq_nonneg E]

/-- **Where the one-box input holds, the hole of every seam loses its inner horizon exponentially in the side**: on the side
`2L₀` its mined share is at most `512 e^{−2c L₀}`. -/
theorem sheet_mined_of_smallBox {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox 2 β) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₁ : ℕ, ∀ L₀ : ℕ, L₁ ≤ L₀ → ∀ (L : ℕ) [NeZero L], L = 2 * L₀ → ∀ (r : Pair) (a b : ZMod L),
      1 - irrShare (wordMass L β) (wordSpin (planeSeam r a b) β) ≤ 512 * Real.exp (-(2 * c * L₀)) := by
  obtain ⟨c, hc, L₁, hL₁⟩ := boxDefect_decay_of_smallBox hβ h
  refine ⟨c, hc, L₁, fun L₀ hL₀ L _ hL r a b => ?_⟩
  obtain ⟨h2, -, -, hle⟩ := hL₁ L₀ hL₀
  rw [(word_hole _ (wordZ_planeSeam_le (by omega) r a b hβ)).2.2.1]
  exact (seam_deficit_le_boxDefect h2 hL r a b hβ).trans hle

/-- **Where the one-box input holds, the Wilson loops of the doubled side fall exponentially in the side.** -/
theorem wilson_of_smallBox {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox 2 β) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₁ : ℕ, ∀ L₀ : ℕ, L₁ ≤ L₀ → ∀ (m : ℕ+), m.val = 2 * L₀ → ∀ (i : Axis), i ≠ timeAxis →
      ∀ p q' R T : ℕ, 2 ^ p * R = m.val → 2 ^ q' * T = m.val → 1 ≤ q' →
        ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup 1) m β (coreHaar (suGroup 1))‖ ≤
          ((4 : ℝ) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) + 1) *
            (512 * Real.exp (-(2 * c * L₀))) ^ ((R * T : ℝ) / ((m.val : ℝ) * m.val)) := by
  obtain ⟨c, hc, L₁, hL₁⟩ := boxDefect_decay_of_smallBox hβ h
  refine ⟨c, hc, L₁, fun L₀ hL₀ m hm i hi p q' R T hR hT hq' => ?_⟩
  obtain ⟨h2, -, h0, hle⟩ := hL₁ L₀ hL₀
  refine (wilson_le_boxDefect h2 hm hβ hi p q' R T hR hT hq').trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hle (by positivity)) (by positivity)

/-! ## The root's open input -/

/-- **`RamanujanPetersson` as a bound by the inner horizon's angular velocity** of the prime's hole. -/
theorem rp_iff_inner_omega : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      |(lam p).re| / (p + 1) ≤ omm (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2) := by
  rw [RH.WaveDoors.rp_iff_spin]
  refine forall_congr' fun ψ => forall_congr' fun s => forall_congr' fun lam => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun hp => ?_
  rw [RH.PictureJoins.inner_omega_eq_spin (by exact_mod_cast hp.one_lt)]

/-- **`RamanujanPetersson` as a bound by the fundamental face weight of the 4D flux sum** at the matched coupling. -/
theorem rp_iff_face_weight : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      |(lam p).re| / (p + 1) ≤ YMCentre.Toy2D.kappa (matchedCoupling p) 1 := by
  rw [rp_iff_inner_omega]
  refine forall_congr' fun ψ => forall_congr' fun s => forall_congr' fun lam => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun hp => ?_
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [inner_omega_eq_ratio h1, RH.HeckeCoupling.kappa_matched_one h1]

end RH.ToricCode
