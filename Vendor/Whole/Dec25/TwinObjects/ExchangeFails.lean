import Vendor.Whole.Dec25.TwinObjects.TwistEaters

/-!
# ym_gap's exchange through `ℓ` fails for `SU(2)` on every lattice `L⁴` at weak coupling

**Where it meets.** ym_gap asks (`SheetColour.ColourExchangeAt`, `.lake/ym_gap/YMGap/SheetColour.lean:155`) for
`Z(s) · Z(m) ≤ Z(s + m) · Z(0)` for a sheet twist `s` on the plane `{i, a}` and a colour twist `m` on `{c, j}`. Its header of
`TwistFano` reports by numerics, on the finite groups `Q8`, `2T`, `Δ(27)` and small tori, that this fails when two twists of even
`κ` add to one of odd `κ` (the exchange through `ℓ`, `c` the fourth axis; the only failures at sheet length one), and says "the failures themselves stay
numerical". The torus side has the partition functions `twistedZ L β n` of `SU(2)` with Haar measure and never states the exchange.

**Proved here**, for `SU(2)`, every `L ≥ 1`:
* `twistedZ_hard_le` : a hard twist has `Z ≤ e^{−δβ}`; `le_twistedZ_soft`: a soft one has `Z ≥ m e^{−εβ}` for every `ε > 0`.
* **`exchange_fails`**: for `q n = q m = 0`, `q (n + m) = 1`: `Z(n + m) Z(0) < Z(n) Z(m)` for all large `β`;
  `exchange_ratio_tendsto`: the quotient tends to `0`.
* **`exchange_through_ell_fails`**: the same in ym_gap's data, the sheet's colour on `{i, a}` and the colour `c` the fourth axis.
* **`soft_iff_free_energy`**: `−log Z(n)/β → 0` as `β → ∞` exactly when `q n = 0`: the 't Hooft form is read off the partition
  function.
* `twistedZ_symm`: the spectrum `n ↦ Z(n)` satisfies `S4Symm`, which `Twist/Basic.lean` has as a hypothesis on a spectrum;
  `zHard_tendsto`: its hard average `zHard` tends to `0`.

**Used by name**: `twistedZ`, `continuous_twistedAction`, `twistedAction_axisConfig`, `integral_axisConfig`, `S4Symm`, `zHard`
(`Vendor/Whole/Dec18/SethWilsonNotes/Seth/YMCentre/Twist/`); `flat_iff`, `hard_floor` of this folder.

**Limits.** The group is `SU(2)` with the symmetric torus `L⁴`; ym_gap's statement is for its own gauge groups and tori with four
sides, not in the build, so its `ColourExchangeAt` itself is not refuted here by name. `β₀` depends on `L`. The exchanges
with `c = i, a` (soft into soft) are not decided.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

open YMCentre.Twist YMCentre.Twist.ElectricRP StatementsV3 MeasureTheory Filter Topology Finset
open Fano (single)

variable (L : ℕ) [NeZero L]

instance : Measure.IsOpenPosMeasure (latticeHaar 2 L) := by
  unfold latticeHaar; infer_instance

theorem integrable_weight (β : ℝ) (n : Tw) :
    Integrable (fun U => Real.exp (-(β * twistedAction n U))) (latticeHaar 2 L) :=
  (Real.continuous_exp.comp ((continuous_const.mul (continuous_twistedAction (L := L) n)).neg)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem twistedZ_pos (β : ℝ) (n : Tw) : 0 < twistedZ L β n :=
  integral_exp_pos (integrable_weight L β n)

/-- An action bounded below by `δ` has `Z ≤ e^{−δβ}`. -/
theorem twistedZ_le {n : Tw} {δ : ℝ} (h : ∀ U : LatticeConfig 2 L, δ ≤ twistedAction n U) {β : ℝ} (hβ : 0 ≤ β) :
    twistedZ L β n ≤ Real.exp (-(δ * β)) := by
  have h1 := integral_mono (integrable_weight L β n) (integrable_const (Real.exp (-(δ * β)))) fun U =>
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (h U) hβ])
  simpa [twistedZ] using h1

theorem twistedZ_le_one {β : ℝ} (hβ : 0 ≤ β) (n : Tw) : twistedZ L β n ≤ 1 := by
  simpa using twistedZ_le L (δ := 0) (fun U => twistedAction_nonneg n U) hβ

/-- **A hard twist is exponentially suppressed in `β`.** -/
theorem twistedZ_hard_le {n : Tw} (h : q n = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β → twistedZ L β n ≤ Real.exp (-(δ * β)) := by
  obtain ⟨δ, hδ, hU⟩ := hard_floor L h
  exact ⟨δ, hδ, fun β hβ => twistedZ_le L hU hβ⟩

/-- **A soft twist is not**: `Z ≥ m e^{−εβ}` for every `ε > 0`, with `m > 0` not depending on `β`. -/
theorem le_twistedZ_soft {n : Tw} (h : q n = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ β : ℝ, 0 ≤ β → m * Real.exp (-(ε * β)) ≤ twistedZ L β n := by
  obtain ⟨U₀, h0⟩ := (flat_iff L n).2 h
  set V : Set (LatticeConfig 2 L) := {U | twistedAction n U < ε} with hV
  have hVo : IsOpen V := isOpen_lt (continuous_twistedAction (L := L) n) continuous_const
  have hpos : 0 < (latticeHaar 2 L).real V := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hVo.measure_pos _ ⟨U₀, by rw [hV, Set.mem_ofPred_eq, h0]; exact hε⟩).ne' (measure_ne_top _ _)
  refine ⟨_, hpos, fun β hβ => ?_⟩
  calc (latticeHaar 2 L).real V * Real.exp (-(ε * β))
      = ∫ _ in V, Real.exp (-(ε * β)) ∂(latticeHaar 2 L) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ U in V, Real.exp (-(β * twistedAction n U)) ∂(latticeHaar 2 L) := by
        refine setIntegral_mono_on (integrable_const _).integrableOn (integrable_weight L β n).integrableOn
          hVo.measurableSet fun U hU => Real.exp_le_exp.2 ?_
        have : twistedAction n U < ε := hU
        nlinarith [mul_le_mul_of_nonneg_left this.le hβ]
    _ ≤ twistedZ L β n := setIntegral_le_integral (integrable_weight L β n) (Eventually.of_forall fun _ => (Real.exp_pos _).le)

/-- The quotient of the two sides of the exchange is at most `C e^{−cβ}`. -/
theorem exchange_ratio_le {n m : Tw} (hn : q n = 0) (hm : q m = 0) (hnm : q (n + m) = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ β : ℝ, 0 ≤ β →
      twistedZ L β (n + m) * twistedZ L β 0 ≤ C * Real.exp (-(c * β)) * (twistedZ L β n * twistedZ L β m) := by
  obtain ⟨δ, hδ, hhard⟩ := twistedZ_hard_le L hnm
  obtain ⟨a, ha, hsa⟩ := le_twistedZ_soft L hn (ε := δ / 4) (by positivity)
  obtain ⟨b, hb, hsb⟩ := le_twistedZ_soft L hm (ε := δ / 4) (by positivity)
  refine ⟨(a * b)⁻¹, δ / 2, by positivity, by positivity, fun β hβ => ?_⟩
  have h1 : twistedZ L β (n + m) * twistedZ L β 0 ≤ Real.exp (-(δ * β)) :=
    (mul_le_of_le_one_right (twistedZ_pos L β _).le (twistedZ_le_one L hβ 0)).trans (hhard β hβ)
  have h2 : a * Real.exp (-(δ / 4 * β)) * (b * Real.exp (-(δ / 4 * β))) ≤ twistedZ L β n * twistedZ L β m :=
    mul_le_mul (hsa β hβ) (hsb β hβ) (by positivity) (twistedZ_pos L β n).le
  calc _ ≤ Real.exp (-(δ * β)) := h1
    _ = (a * b)⁻¹ * Real.exp (-(δ / 2 * β)) * (a * Real.exp (-(δ / 4 * β)) * (b * Real.exp (-(δ / 4 * β)))) := by
        have e : Real.exp (-(δ * β)) =
            Real.exp (-(δ / 2 * β)) * (Real.exp (-(δ / 4 * β)) * Real.exp (-(δ / 4 * β))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [e]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem decay_tendsto (C : ℝ) {c : ℝ} (hc : 0 < c) : Tendsto (fun β : ℝ => C * Real.exp (-(c * β))) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
  simpa [Function.comp_def] using h

/-- **The exchange quotient tends to `0` as `β → ∞`** when two soft twists add to a hard one. -/
theorem exchange_ratio_tendsto {n m : Tw} (hn : q n = 0) (hm : q m = 0) (hnm : q (n + m) = 1) :
    Tendsto (fun β => twistedZ L β (n + m) * twistedZ L β 0 / (twistedZ L β n * twistedZ L β m)) atTop (𝓝 0) := by
  obtain ⟨C, c, -, hc, h⟩ := exchange_ratio_le L hn hm hnm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (decay_tendsto C hc)
    (Eventually.of_forall fun β => ?_) ((eventually_ge_atTop 0).mono fun β hβ => ?_)
  · exact div_nonneg (mul_nonneg (twistedZ_pos L β _).le (twistedZ_pos L β _).le)
      (mul_nonneg (twistedZ_pos L β _).le (twistedZ_pos L β _).le)
  · exact (div_le_iff₀ (mul_pos (twistedZ_pos L β _) (twistedZ_pos L β _))).2 (h β hβ)

/-- **The exchange fails into a hard twist**: `Z(n + m) Z(0) < Z(n) Z(m)` for every large `β`. -/
theorem exchange_fails {n m : Tw} (hn : q n = 0) (hm : q m = 0) (hnm : q (n + m) = 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, twistedZ L β (n + m) * twistedZ L β 0 < twistedZ L β n * twistedZ L β m := by
  obtain ⟨β₀, h⟩ := eventually_atTop.1 ((exchange_ratio_tendsto L hn hm hnm).eventually (gt_mem_nhds one_pos))
  exact ⟨β₀, fun β hβ => by
    have := h β hβ
    rwa [div_lt_one (mul_pos (twistedZ_pos L β _) (twistedZ_pos L β _))] at this⟩

set_option synthInstance.maxSize 1024 in
/-- `TwistFano.exchange_kappa` (`.lake/ym_gap/YMGap/TwistFano.lean`) with the torus side's planes: with `{i, a}`, `{c, j}`,
`a ≠ j`, `i ≠ j`, `c ≠ j`, the two twists add to a hard one exactly when `c` is the fourth axis. -/
theorem exchange_q : ∀ a j i c : Fin 4, i ≠ a → a ≠ j → i ≠ j → c ≠ j →
    (q (single (plane i a) + single (plane c j)) = 1 ↔ (c ≠ i ∧ c ≠ a)) := by
  decide +kernel

/-- **ym_gap's exchange of the sheet's colour through `ℓ` is false for `SU(2)` on every `L⁴` at weak coupling.** The sheet's
colour on the plane `{i, a}`, the colour on `{c, j}`, the four axes different. -/
theorem exchange_through_ell_fails {a j i c : Fin 4} (hia : i ≠ a) (haj : a ≠ j) (hij : i ≠ j) (hcj : c ≠ j) (hci : c ≠ i)
    (hca : c ≠ a) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
      twistedZ L β (single (plane i a) + single (plane c j)) * twistedZ L β 0 <
        twistedZ L β (single (plane i a)) * twistedZ L β (single (plane c j)) :=
  exchange_fails L (q_single _) (q_single _) ((exchange_q a j i c hia haj hij hcj).2 ⟨hci, hca⟩)

/-! ## The form read off the partition function -/

/-- **The free energy of a twist at weak coupling reads the 't Hooft form**: `−log Z(n)/β → 0` exactly when `q n = 0`. -/
theorem soft_iff_free_energy (n : Tw) :
    Tendsto (fun β => -Real.log (twistedZ L β n) / β) atTop (𝓝 0) ↔ q n = 0 := by
  constructor
  · intro h
    refine (zmod2_cases (q n)).resolve_right fun h1 => ?_
    obtain ⟨δ, hδ, hU⟩ := twistedZ_hard_le L h1
    have h2 : ∀ᶠ β : ℝ in atTop, δ ≤ -Real.log (twistedZ L β n) / β :=
      (eventually_gt_atTop 0).mono fun β hβ => by
        rw [le_div_iff₀ hβ]
        have := Real.log_le_log (twistedZ_pos L β n) (hU β hβ.le)
        rw [Real.log_exp] at this
        linarith
    exact absurd (ge_of_tendsto h h2) (not_le.2 hδ)
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm, hU⟩ := le_twistedZ_soft L h (ε := ε / 2) (by positivity)
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-Real.log m / (ε / 2))] with β hβ hβ'
    have h1 : 0 ≤ -Real.log (twistedZ L β n) := by
      have := Real.log_nonpos (twistedZ_pos L β n).le (twistedZ_le_one L hβ.le n); linarith
    have h2 := Real.log_le_log (by positivity) (hU β hβ.le)
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    rw [div_lt_iff₀ (by positivity)] at hβ'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h1 hβ.le), div_lt_iff₀ hβ]
    linarith

/-! ## The torus's own spectrum -/

/-- **The spectrum of the `SU(2)` torus has the symmetry `S4Symm`.** -/
theorem twistedZ_symm (β : ℝ) : S4Symm (twistedZ L β) := fun σ n => by
  have h := integral_axisConfig 2 L σ (fun U => Real.exp (-(β * twistedAction (act σ n) U)))
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_twistedAction (L := L) _)).neg))
  simp only [twistedAction_axisConfig] at h
  exact h.symm

/-- `Z(n)/Z(0) → 0` for a hard twist. -/
theorem hard_ratio_tendsto {n : Tw} (h : q n = 1) :
    Tendsto (fun β => twistedZ L β n / twistedZ L β 0) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hhard⟩ := twistedZ_hard_le L h
  obtain ⟨m, hm, hs⟩ := le_twistedZ_soft L (n := 0) (by decide) (ε := δ / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (decay_tendsto m⁻¹ (c := δ / 2) (by positivity))
    (Eventually.of_forall fun β => div_nonneg (twistedZ_pos L β _).le (twistedZ_pos L β _).le)
    ((eventually_ge_atTop 0).mono fun β hβ => ?_)
  rw [div_le_iff₀ (twistedZ_pos L β _)]
  calc twistedZ L β n ≤ Real.exp (-(δ * β)) := hhard β hβ
    _ = m⁻¹ * Real.exp (-(δ / 2 * β)) * (m * Real.exp (-(δ / 2 * β))) := by
        have e : Real.exp (-(δ * β)) = Real.exp (-(δ / 2 * β)) * Real.exp (-(δ / 2 * β)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs β hβ) (by positivity)

/-- **The hard average of the `SU(2)` torus tends to `0` at weak coupling**, for every `L`. -/
theorem zHard_tendsto : Tendsto (fun β => zHard (twistedZ L β)) atTop (𝓝 0) := by
  have h := (tendsto_finsetSum (univ.filter fun n : Tw => q n = 1) fun n hn =>
    hard_ratio_tendsto L (mem_filter.1 hn).2).const_mul (1 / 28 : ℝ)
  simpa [zHard] using h

end RH.TwinObjects

#print axioms RH.TwinObjects.exchange_ratio_tendsto
#print axioms RH.TwinObjects.exchange_fails
#print axioms RH.TwinObjects.exchange_through_ell_fails
#print axioms RH.TwinObjects.soft_iff_free_energy
#print axioms RH.TwinObjects.twistedZ_symm
#print axioms RH.TwinObjects.zHard_tendsto
