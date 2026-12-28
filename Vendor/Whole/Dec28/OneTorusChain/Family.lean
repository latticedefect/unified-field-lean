import Vendor.Whole.Dec28.OneTorusChain.PairDensity
import Vendor.Whole.Dec25.YmChainJoins.PhysicalBox
import Vendor.Whole.Dec25.SpectralWeight.DoublingDefect

/-!
# A family of Wilson tori: one input, each torus at its own coupling

Tom, 2026-12-28: "restate ChainOpen for SU(3) on the single input", then "not the openAI", "my stuff from the Ymgap or anything". Everything here is on the
tree's own boxes (`boxZ`, `transfer`, `pairLaw`).

`Tori`: Wilson tori `(ℤ/L)⁴` along a filter, each with its own coupling `β`, spacing `a` and even side, the physical side `P = a L` growing without bound.

* `FarSlices N T`, **the input**: on each large torus the time slices half its period apart are within `K e^{−ΔP}` of independent.
* `PeriodRate N T`: `2 log Z(L⁴) − log Z(2L, L³) ≤ e^{−ΔP}`, what Tom's door in ym_gap asks (`PeriodRateConnected.PeriodRateAt`).
* **`far_iff_periodRate`**: they are one statement, up to the rate (`Δ` against `Δ/2`).
* **`gap_of_far`**: the input gives a gap `Δ' > 0` in physical units: the transfer operator of every large torus has the ratio `e^{−Δ' a}`.
* **`far_of_physicalBox`**: one box of bounded physical size gives the input (`PhysicalBox`), so it asks no more than that.
* `far_strong`, `exists_far`: tori at a fixed coupling `β ≤ 1/14` satisfy it, so it can be met. At weak coupling it is **open**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTorusChain

open Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.OwnTorus RH.YmChainJoins

/-- **A family of Wilson tori**, each at its own coupling. -/
structure Tori where
  X : Type
  l : Filter X
  β : X → ℝ
  a : X → ℝ
  side : X → ℕ+
  β_nonneg : ∀ x, 0 ≤ β x
  a_pos : ∀ x, 0 < a x
  even : ∀ x, 2 ∣ (side x : ℕ)
  grows : Tendsto (fun x => a x * ((side x : ℕ) : ℝ)) l atTop

namespace Tori

/-- The side in physical units. -/
def period (T : Tori) (x : T.X) : ℝ := T.a x * ((T.side x : ℕ) : ℝ)

end Tori

/-- The defect of a torus at its own period. -/
def ownDefect (N : ℕ) (T : Tori) (x : T.X) : ℝ :=
  2 * Real.log (boxZ N (T.β x) (T.side x) (T.side x) (T.side x) (T.side x)) -
    Real.log (boxZ N (T.β x) (2 * (T.side x : ℕ)) (T.side x) (T.side x) (T.side x))

/-- **The one input**: slices half a period apart are independent up to `K e^{−Δ · period}`. -/
def FarSlices (N : ℕ) (T : Tori) : Prop :=
  ∃ K Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, Mixed (pairLaw N (T.side x) (T.β x) ((T.side x : ℕ) / 2)) (K * Real.exp (-(Δ * T.period x)))

/-- The defect at the own period, with a rate. -/
def PeriodRate (N : ℕ) (T : Tori) : Prop := ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, ownDefect N T x ≤ Real.exp (-(Δ * T.period x))

variable {N : ℕ} {T : Tori}

/-- A constant is absorbed by half of the rate. -/
theorem absorb (T : Tori) (K : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ᶠ x in T.l, K * Real.exp (-(Δ * T.period x)) ≤ Real.exp (-(Δ / 2 * T.period x)) := by
  have h : Tendsto (fun x => Real.exp (Δ / 2 * T.period x)) T.l atTop := Real.tendsto_exp_atTop.comp (T.grows.const_mul_atTop (by positivity))
  filter_upwards [h.eventually_ge_atTop K] with x hx
  calc K * Real.exp (-(Δ * T.period x)) ≤ Real.exp (Δ / 2 * T.period x) * Real.exp (-(Δ * T.period x)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem half_side (T : Tori) (x : T.X) : (T.side x : ℕ) = 2 * ((T.side x : ℕ) / 2) ∧ 1 ≤ (T.side x : ℕ) / 2 := by
  have h1 := T.even x
  have h2 := (T.side x).pos
  omega

/-- With a positive constant that is as large as one likes. -/
theorem FarSlices.pos (h : FarSlices N T) : ∃ K Δ : ℝ, 1 ≤ K ∧ 0 < Δ ∧
    ∀ᶠ x in T.l, Mixed (pairLaw N (T.side x) (T.β x) ((T.side x : ℕ) / 2)) (K * Real.exp (-(Δ * T.period x))) := by
  obtain ⟨K, Δ, hΔ, h⟩ := h
  exact ⟨max K 1, Δ, le_max_right _ _, hΔ, h.mono fun x hx => hx.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

theorem small_eventually (T : Tori) {Δ : ℝ} (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in T.l, Real.exp (-(Δ * T.period x)) < ε :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp (T.grows.const_mul_atTop hΔ)).eventually (gt_mem_nhds hε)

/-- **The input gives the rate of the defect.** -/
theorem periodRate_of_far (h : FarSlices N T) : PeriodRate N T := by
  obtain ⟨K, Δ, hK, hΔ, h⟩ := h.pos
  refine ⟨Δ / 2, by positivity, ?_⟩
  filter_upwards [h, absorb T (4 * K) hΔ, small_eventually T (half_pos hΔ) one_pos] with x hx h4 h1
  obtain ⟨hL, hm⟩ := half_side T x
  have e : 4 * (K * Real.exp (-(Δ * T.period x))) ≤ Real.exp (-(Δ / 2 * T.period x)) := by rw [← mul_assoc]; exact h4
  exact (own_period_log hL hm (by positivity) (by linarith) hx).trans e

/-- **The rate of the defect gives the input.** -/
theorem far_of_periodRate (h : PeriodRate N T) : FarSlices N T := by
  obtain ⟨Δ, hΔ, h⟩ := h
  refine ⟨2 * Real.sqrt 2, Δ / 2, by positivity, ?_⟩
  filter_upwards [h] with x hx
  obtain ⟨hL, hm⟩ := half_side T x
  refine (mixed_of_purity (N := N) (T.β_nonneg x) hL hm).mono ?_
  set Z := boxZ N (T.β x) (T.side x) (T.side x) (T.side x) (T.side x)
  set Z₂ := boxZ N (T.β x) (2 * (T.side x : ℕ)) (T.side x) (T.side x) (T.side x)
  have p1 : 0 < Z := siteZ_pos _ _
  have p2 : 0 < Z₂ := siteZ_pos _ _
  have hu : 1 - Z₂ / Z ^ 2 ≤ Real.exp (-(Δ * T.period x)) := by
    refine le_trans ?_ hx
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < Z ^ 2 / Z₂ by positivity)
    rw [inv_div, Real.log_div (by positivity) p2.ne', Real.log_pow] at h1
    exact_mod_cast h1
  have e : Real.sqrt (2 * Real.exp (-(Δ * T.period x))) = Real.sqrt 2 * Real.exp (-(Δ / 2 * T.period x)) := by
    rw [Real.sqrt_mul (by norm_num), ← Real.exp_half]; congr 2; ring
  calc 2 * Real.sqrt (2 * (1 - Z₂ / Z ^ 2)) ≤ 2 * Real.sqrt (2 * Real.exp (-(Δ * T.period x))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    _ = _ := by rw [e]; ring

/-- **The input and the rate of the defect are one statement.** -/
theorem far_iff_periodRate : FarSlices N T ↔ PeriodRate N T := ⟨periodRate_of_far, far_of_periodRate⟩

/-- **The input gives a gap in physical units on every large torus.** -/
theorem gap_of_far (h : FarSlices N T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer N (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) := by
  obtain ⟨K, Δ, hK, hΔ, h⟩ := h.pos
  refine ⟨Δ / 2, by positivity, ?_⟩
  filter_upwards [h, absorb T (4 * K) hΔ, small_eventually T (half_pos hΔ) one_pos] with x hx h4 h1
  obtain ⟨hL, hm⟩ := half_side T x
  set ε := K * Real.exp (-(Δ * T.period x)) with hεd
  have hε0 : 0 < ε := by positivity
  have e : 4 * ε ≤ Real.exp (-(Δ / 2 * T.period x)) := by rw [hεd, ← mul_assoc]; exact h4
  refine (own_torus_gap (T.β_nonneg x) hL hm hε0 (by linarith) hx).mono (Real.exp_le_exp.2 (neg_le_neg ?_))
  have hs : (0 : ℝ) < ((T.side x : ℕ) : ℝ) := by exact_mod_cast (T.side x).pos
  rw [le_div_iff₀ hs, Real.le_log_iff_exp_le (div_pos (by linarith) (by linarith)), le_div_iff₀ (by linarith)]
  have e1 : Δ / 2 * T.a x * ((T.side x : ℕ) : ℝ) = Δ / 2 * T.period x := by unfold Tori.period; ring
  rw [e1]
  have e2 : Real.exp (Δ / 2 * T.period x) * Real.exp (-(Δ / 2 * T.period x)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e3 := mul_le_mul_of_nonneg_left e (Real.exp_pos (Δ / 2 * T.period x)).le
  rw [e2] at e3
  linarith

/-- **One box of bounded physical size gives the input.** -/
theorem far_of_physicalBox (h : PhysicalBox N T.l T.β T.a) : FarSlices N T := by
  obtain ⟨ℓ, u, hℓ, hu0, hu, hbox⟩ := h
  have hc : 0 < -Real.log (80 * u) := neg_pos.2 (Real.log_neg (by positivity) (by linarith))
  refine far_of_periodRate ⟨-Real.log (80 * u) / (2 * ℓ), by positivity, ?_⟩
  filter_upwards [T.grows.eventually_ge_atTop (2 * ℓ), hbox] with x hpx ⟨L₀, hL₀, hsz, hd⟩
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have ha := T.a_pos x
  have hside : 2 * L₀ ≤ (T.side x : ℕ) := by
    have : T.a x * (2 * (L₀ : ℝ)) ≤ T.a x * ((T.side x : ℕ) : ℝ) := by linarith
    exact_mod_cast le_of_mul_le_mul_left this ha
  refine (periodDefect_le_of_box (T.β_nonneg x) hL₀ hu0 hu hd hside).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  unfold Tori.period
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc -Real.log (80 * u) * T.a x * (2 * L₀) = -Real.log (80 * u) * (2 * (T.a x * L₀)) := by ring
    _ ≤ -Real.log (80 * u) * (2 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) hc.le

/-- Tori at one coupling `β ≤ 1/14` and spacing at most one satisfy the input. -/
theorem far_strong {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 14) (hβ : ∀ x, T.β x = b) (ha : ∀ x, T.a x ≤ 1) : FarSlices N T := by
  obtain ⟨L₀, hL₀, hbox⟩ := RH.SpectralWeight.smallBox_fourteenth N hb0 hb
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hbox (by norm_num : (0 : ℝ) < 1 / 80))
  refine far_of_physicalBox ⟨L₀, u, by exact_mod_cast (by omega : 0 < L₀), (le_max_right _ _).trans_lt hu1, hu2, Eventually.of_forall fun x => ⟨L₀, hL₀, ?_, ?_⟩⟩
  · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (ha x)
  · rw [hβ x]; exact (le_max_left _ _).trans hu1.le

/-- **The input can be met.** -/
theorem exists_far (N : ℕ) : ∃ T : Tori, FarSlices N T :=
  ⟨{ X := ℕ, l := atTop, β := fun _ => 1 / 14, a := fun _ => 1, side := fun k => ⟨2 * (k + 1), by omega⟩, β_nonneg := fun _ => by norm_num,
     a_pos := fun _ => one_pos, even := fun k => ⟨k + 1, rfl⟩,
     grows := by
      simp only [one_mul]
      refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => ?_) tendsto_id)
      show k ≤ 2 * (k + 1); omega }, far_strong (b := 1 / 14) (by norm_num) le_rfl (fun _ => rfl) fun _ => le_rfl⟩

end RH.OneTorusChain

end

#print axioms RH.OneTorusChain.far_iff_periodRate
#print axioms RH.OneTorusChain.gap_of_far
#print axioms RH.OneTorusChain.far_of_physicalBox
#print axioms RH.OneTorusChain.exists_far
