import Vendor.Whole.Dec25.ToricCode.CentreBridge
import Vendor.Whole.Dec25.ToricCode.PublicDeletion
import Vendor.Whole.Dec25.ToricCode.OddSheetsQ
import Vendor.Whole.Dec25.ToricCode.WilsonArea

/-!
# The Wilson area law at strong coupling for every gauge group with a centre element of prime order

Tom, 2026-12-25: "be aggresive and efficient e.g. agents to prove all this stuff".

`WilsonArea.lean` is the case `SU(2)`, where the twist is by `-1` and the words on the faces are modulo 2. Here the gauge
group is any group of OpenAI's statement with a scalar centre element `z = ω · 1`, `ω = e^{2πi/q}`, `q` prime; every
`SU(N)`, `N ≥ 2`, has one (`exists_prime_centre`). Write `ε = 1 − e^{−2β}`, `sheetBase = 576`, `m` the even side. For
`β ≥ 0` with `576 ε ≤ ½`:

* **`centre_deficit_area`**: for every power `k` of the centre element, the twisted partition function of the time sheet
  has `Z − Z_k ≤ Z · m² (576 ε)^{m²}`.
* **`wilson_area_strong_centre`**: `|⟨W(R × T)⟩| ≤ ((d²)^t + 1) (1152 ε)^{R T}`, `d` the dimension of the representation,
  `t = R T / m²`, for the rectangles of `tomboulis_yaffe`.
* **`wilson_area_strong_su`**: for `SU(n + 1)`, `n ≥ 1`: `|⟨W(R × T)⟩| ≤ ((n + 1)² + 1) (1152 ε)^{R T}`.

How it goes: three files, joined by `wilson_area_of_sheets` (`CentreBridge.lean`). `PublicDeletion.lean`:
`twisted_deficit_le`, the deletion bound on the public lattice for any group and any twist. `OddSheetsQ.lean`: the sets of
faces that block a word modulo `q` (`exists_oddSheetQ_subset`, linear duality over the field `ℤ/q`), their size `≥ m²`
(`sq_le_weight` over `ℤ/q`) and their count (`sum_oddSheetsQ_plane_le`). `CentreBridge.lean`: the base of ym_gap's
Tomboulis–Yaffe inequality is the mean of the deficits of the powers of the twist (`deficit_electric`), and the public
lattice's link fields are the tree's (`undoes_iff_undoesQ`).

What is not here: weak coupling; a centre element whose order has no prime to use is not a case (any prime divisor of the
order gives a power of prime order); groups with no scalar centre element (`SO(3)`, `G₂`) are not reached by a twist.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 RH.CubeGlue RH.OpenaiLawBridge RH.PenroseProcess YangMills.SpecialUnitary
open YangMills (GaugeGroup timeAxis Axis Site Directions Configuration wilsonLaw wilsonZ IsScalar twistedPartition
  plaqCoboundary)
open YangMills.FluxSectors (chi)
open YangMills.VortexMerge (sheet)
open YangMills.WilsonDoubling (coreHaar rect)
open YangMills.KanazawaTheorem2 (pow_q_of_chi)

variable {g : GaugeGroup} {l : ℕ+}

/-- **Every power of a centre twist of prime order costs area on the time sheet**, at strong coupling. -/
theorem centre_deficit_area {β : ℝ} (hβ : 0 ≤ β) (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2)
    {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [hq : Fact q.Prime] (hωχ : ω = chi q 1) {i : Axis}
    (hi : i ≠ timeAxis) (k : ZMod q) :
    wilsonZ l β (coreHaar g) - twistedPartition β (coreHaar g) ω ((k.val : ℤ) • sheet (l := l) i 0 0) ≤
      wilsonZ l β (coreHaar g) *
        ((l.val : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (l.val ^ 2)) := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  exact centre_deficit_of_sheets hβ
    (fun n 𝒲 h𝒲 => twisted_deficit_coreHaar_le hβ hz (pow_q_of_chi hωχ) n 𝒲 h𝒲)
    oddSheetsQ (fun w S hS => exists_oddSheetQ_subset w S hS)
    (fun r a b u _ => sum_oddSheetsQ_plane_le r a b u (eps_nonneg hβ) h) hi k

/-- **The Wilson area law at strong coupling for a gauge group with a scalar centre element of prime order.** -/
theorem wilson_area_strong_centre {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ}
    [hq : Fact q.Prime] (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ≤
      (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1) *
        (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (R * T) := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  exact wilson_area_of_sheets hL hβ hz hq.out.one_lt hωχ
    (fun n 𝒲 h𝒲 => twisted_deficit_coreHaar_le hβ hz (pow_q_of_chi hωχ) n 𝒲 h𝒲)
    oddSheetsQ (fun w S hS => exists_oddSheetQ_subset w S hS)
    (fun r a b u _ => sum_oddSheetsQ_plane_le r a b u (eps_nonneg hβ) h) hi p q' R T hR hT hq'

/-- **Every `SU(N)`, `N ≥ 2`, has the Wilson area law at strong coupling**:
`|⟨W(R × T)⟩| ≤ (N² + 1) (1152 (1 − e^{−2β}))^{R T}`. -/
theorem wilson_area_strong_su (n : ℕ) (hn : 1 ≤ n) {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup n) l β (coreHaar (suGroup n))‖ ≤
      (((n : ℝ) + 1) ^ 2 + 1) * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (R * T) := by
  obtain ⟨q, hq, z, hz⟩ := exists_prime_centre n hn
  have hX : 0 ≤ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ))
  have hb := wilson_area_strong_centre hL hβ h hz rfl hi p q' R T hR hT hq'
  obtain ⟨t0, t1⟩ := area_frac l.pos hR hT
  have hd : (((suGroup n).core.repDim : ℝ) ^ 2) = ((n : ℝ) + 1) ^ 2 := by
    have : (suGroup n).core.repDim = n + 1 := rfl
    rw [this]; push_cast; ring
  rw [hd] at hb
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hfront : (((n : ℝ) + 1) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) ≤ ((n : ℝ) + 1) ^ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 t1
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hX _))

end RH.ToricCode
