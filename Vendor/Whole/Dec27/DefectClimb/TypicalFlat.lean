import Vendor.Whole.Dec27.DefectClimb.TypicalFlux

/-!
# The cube by its nearly flat fields: `L⁴ log β` in place of `β L²`

Tom, 2026-12-27: "now use typical configurations to get the exponent down".

`cube_energy_le` (`WeakExcess.lean`) bounds the energy of the flux on the cube of side `L` by `2β L²`, the cost of a flipped sheet of plaquettes. But the twist of one plane is soft: there is a field of zero twisted action (`RH.TwinObjects.flat_iff`,
't Hooft's twist eaters, through `q_single`), so the energy of the flux per `β` tends to 0 (`RH.TwinObjects.le_twistedZ_soft`, `RH.YmChainJoins.flux_twist_soft`), with no rate given there. Here is the rate.

* `twisted_near`: a field whose links are all within `r` of a flat one has a twisted action of at most `48 L⁴ r²`. `box_near`: such fields have the volume of `4 L⁴` balls.
* **`cube_typical`**: with `r = 1/√β`, for `SU(2)`, every `β ≥ 1` and every `L`: `twist ≥ exp (−L⁴ (72 + 6 log β))`. The `6 = 4 · 3 · ½`: four links a site, three dimensions of `SU(2)`, `½ log β` each.
* **`cube_energy_typical`**, **`excess_typical`**: so the energy of the flux on the cube, and the sum of the excesses of `TwistHeat.lean`, are at most `L⁴ (72 + 6 log β)`, up to the small box's own term. `cube_energy_min`: with the area bound, the smaller of the two.

**Which is better.** The new bound for `L² (36 + 3 log β) < β`, the area bound past that. So on small cubes the excess is logarithmic in `β`, and neither gives the `¼` that `flux_passes_of_heat` asks for: that is **not proved**, at any large `β`.

**Triviality check.** The bound counts only fields near one flat field and uses `Z ≤ 1`; both `Z` and the twisted `Z` have such a power of `β`, and the true ratio at a fixed `L` is expected to have much less. What it does show is that no power of `β` is left in the energy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open MeasureTheory Filter StatementsV3 RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling RH.ToricCode RH.OneBox RH.CubeGlue RH.FixedBox RH.SlicePath YMCentre.Twist
  YMCentre.Twist.ElectricRP
open RH.TwinObjects.Fano (single)
open Real

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {L : ℕ} [NeZero L]

/-- One term of the twisted action is half the square of the size of the signed plaquette. -/
theorem term_sz (s : ZMod 2) (P : SUN 2) : 1 - (-1 : ℝ) ^ s.val * (rtr P / 2) = sz (cs s * P) ^ 2 / 2 := by
  have h : plaq 2 (cs s * P) = 1 - rtr (cs s * P) / 2 := by unfold plaq rtr; norm_num
  rw [sz_sq, h, rtr_cs_mul]; ring

/-- **Near a flat field the twisted action is small.** -/
theorem twisted_near {n : Tw} {p U : LatticeConfig 2 L} (hp : twistedAction n p = 0) {r : ℝ} (h : ∀ x μ, sz ((p x μ)⁻¹ * U x μ) ≤ r) :
    twistedAction n U ≤ 48 * (L : ℝ) ^ 4 * r ^ 2 := by
  have h1 : ∀ x (μ ν : Fin 4), μ < ν → 1 - (-1 : ℝ) ^ (twBit n x μ ν).val * (rtr (plaquetteHolonomy U x μ ν) / 2) ≤ 8 * r ^ 2 := fun x μ ν hμν => by
    have hf := RH.TwinObjects.plaq_of_flat hp x hμν
    have a := four_near (cs (twBit n x μ ν) * p x μ) (p (latticeShift x μ) ν) (p (latticeShift x ν) μ) (p x ν) (cs (twBit n x μ ν) * U x μ) (U (latticeShift x μ) ν)
      (U (latticeShift x ν) μ) (U x ν) (by rw [show (cs (twBit n x μ ν) * p x μ)⁻¹ * (cs (twBit n x μ ν) * U x μ) = (p x μ)⁻¹ * U x μ by group]; exact h x μ) (h _ ν) (h _ μ) (h x ν)
    have e1 : ∀ V : LatticeConfig 2 L, cs (twBit n x μ ν) * V x μ * V (latticeShift x μ) ν * (V (latticeShift x ν) μ)⁻¹ * (V x ν)⁻¹ = cs (twBit n x μ ν) * plaquetteHolonomy V x μ ν := fun V => by
      unfold plaquetteHolonomy; group
    rw [e1, e1, hf, ← cs_add, CharTwo.add_self_eq_zero, cs_zero, sz_one, zero_add] at a
    rw [term_sz]
    have b := pow_le_pow_left₀ (sz_nonneg _) a 2
    linarith [show (4 * r) ^ 2 = 16 * r ^ 2 by ring]
  have hcard : (Fintype.card (LatticeSite L) : ℝ) = (L : ℝ) ^ 4 := by simp [LatticeSite, ZMod.card]
  unfold twistedAction sgnAction
  calc _ ≤ ∑ _x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), 8 * r ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν hν => h1 x μ ν (Finset.mem_filter.1 hν).2
    _ = _ := by
        have e : ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), 8 * r ^ 2 = 48 * r ^ 2 := by
          simp only [Finset.sum_filter, Fin.sum_univ_four]
          norm_num [Fin.lt_def]
          ring
        rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

/-- The fields near `p` are measurable, with the volume of `4 L⁴` balls. -/
theorem box_near (r : ℝ) (p : LatticeConfig 2 L) : MeasurableSet {U : LatticeConfig 2 L | ∀ x μ, sz ((p x μ)⁻¹ * U x μ) ≤ r} ∧
    (latticeHaar 2 L).real {U : LatticeConfig 2 L | ∀ x μ, sz ((p x μ)⁻¹ * U x μ) ≤ r} = (sunHaar 2).real (ball r) ^ (4 * L ^ 4) := by
  have e : {U : LatticeConfig 2 L | ∀ x μ, sz ((p x μ)⁻¹ * U x μ) ≤ r} = Set.univ.pi fun x => Set.univ.pi fun μ => (fun g => (p x μ)⁻¹ * g) ⁻¹' ball r := by
    ext U; simp [ball, Set.mem_pi]
  have hm : MeasurableSet (ball r) := (isClosed_ball r).measurableSet
  have hcard : Fintype.card (LatticeSite L) = L ^ 4 := by simp [LatticeSite, ZMod.card]
  rw [e]
  refine ⟨MeasurableSet.univ_pi fun x => MeasurableSet.univ_pi fun μ => hm.preimage (measurable_const_mul _), ?_⟩
  rw [measureReal_def, latticeHaar, Measure.pi_pi]
  simp only [Measure.pi_pi, (measurePreserving_mul_left (sunHaar 2) _).measure_preimage hm.nullMeasurableSet, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← pow_mul, ENNReal.toReal_pow, measureReal_def]

/-- **The twist on the cube is at least `β^{−6 L⁴} e^{−72 L⁴}`**: `SU(2)`, every `β ≥ 1`, every `L`, every plane. -/
theorem cube_typical {β : ℝ} (hβ : 1 ≤ β) (hβ0 : 0 ≤ β) (q : Pair) : exp (-((L : ℝ) ^ 4 * (72 + 6 * Real.log β))) ≤ twist (wilson 2 hβ0) L q := by
  obtain ⟨p, hp⟩ := (RH.TwinObjects.flat_iff L (single 0)).2 (RH.TwinObjects.q_single 0)
  have hw0 : 0 < qr β := by linarith [one_le_qr hβ]
  have hbr : β * (1 / qr β ^ 2) ^ 2 = 1 := by rw [div_pow, one_pow, ← pow_mul, (qr_pow hβ0).2]; field_simp
  obtain ⟨hBm, hBv⟩ := box_near (1 / qr β ^ 2) p
  set B := {U : LatticeConfig 2 L | ∀ x μ, sz ((p x μ)⁻¹ * U x μ) ≤ 1 / qr β ^ 2} with hB
  have hi := RH.TwinObjects.integrable_weight L β (single 0)
  have hZ := wilsonPartitionFunction_pos 2 L β
  have hZ1 : wilsonPartitionFunction 2 L β ≤ 1 := by
    rw [← boxZ_wilson, RH.YmChainJoins.boxZ_eq_twistedZ]; exact RH.TwinObjects.twistedZ_le_one L hβ0 0
  have hlow : exp (-((L : ℝ) ^ 4 * (72 + 6 * Real.log β))) ≤ twistedZ L β (single 0) := by
    calc exp (-((L : ℝ) ^ 4 * (72 + 6 * Real.log β))) = exp (-(6 + 3 / 2 * Real.log β)) ^ (4 * L ^ 4) * exp (-(48 * (L : ℝ) ^ 4)) := by
          rw [← exp_nat_mul, ← exp_add]; push_cast; congr 1; ring
      _ ≤ (sunHaar 2).real (ball (1 / qr β ^ 2)) ^ (4 * L ^ 4) * exp (-(48 * (L : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le (ball_vol hβ) _) (exp_pos _).le
      _ = ∫ _U in B, exp (-(48 * (L : ℝ) ^ 4)) ∂latticeHaar 2 L := by rw [setIntegral_const, smul_eq_mul, hBv]
      _ ≤ ∫ U in B, exp (-(β * twistedAction (single 0) U)) ∂latticeHaar 2 L :=
          setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hBm fun U hU => exp_le_exp.2 (neg_le_neg (by
            calc β * twistedAction (single 0) U ≤ β * (48 * (L : ℝ) ^ 4 * (1 / qr β ^ 2) ^ 2) := mul_le_mul_of_nonneg_left (twisted_near hp hU) hβ0
              _ = 48 * (L : ℝ) ^ 4 * (β * (1 / qr β ^ 2) ^ 2) := by ring
              _ = _ := by rw [hbr, mul_one]))
      _ ≤ twistedZ L β (single 0) := setIntegral_le_integral hi (Eventually.of_forall fun U => (exp_pos _).le)
  rw [twist_wilson, wordZ_planeSeam_eq_seamZ, RH.YmChainJoins.seamZ_eq_twistedZ, le_div_iff₀ hZ]
  exact (mul_le_of_le_one_right (exp_pos _).le hZ1).trans hlow

/-- **The energy of the flux on the cube is at most `L⁴ (72 + 6 log β)`**: no power of `β` is left. -/
theorem cube_energy_typical {β : ℝ} (hβ : 1 ≤ β) (hβ0 : 0 ≤ β) (q : Pair) : -Real.log (twist (wilson 2 hβ0) L q) ≤ (L : ℝ) ^ 4 * (72 + 6 * Real.log β) := by
  linarith [(Real.le_log_iff_exp_le (twist_pos (wilson 2 hβ0) L q)).2 (cube_typical hβ hβ0 q)]

/-- The area bound and the volume bound together. -/
theorem cube_energy_min {β : ℝ} (hβ : 1 ≤ β) (hβ0 : 0 ≤ β) (q : Pair) :
    -Real.log (twist (wilson 2 hβ0) L q) ≤ min (2 * β * (L : ℝ) ^ 2) ((L : ℝ) ^ 4 * (72 + 6 * Real.log β)) :=
  le_min (cube_energy_le hβ0 q).2 (cube_energy_typical hβ hβ0 q)

/-- **The sum of the excesses, by the typical fields**: at most `(2^k m)⁴ (72 + 6 log β)`, beyond the small box's own term. -/
theorem excess_typical {β : ℝ} (hβ : 1 ≤ β) (hβ0 : 0 ≤ β) (q : Pair) (m k : ℕ) [NeZero m] [NeZero (2 ^ k * m)] :
    totalExcess q m k (wilson 2 hβ0) ≤ ((2 ^ k * m : ℕ) : ℝ) ^ 4 * (72 + 6 * Real.log β) + Real.log (twist (mkIter k (wilson 2 hβ0)) m q) := by
  rw [excess_is_flux_energy]
  linarith [cube_energy_typical (L := 2 ^ k * m) hβ hβ0 q]

end RH.DefectClimb

end
