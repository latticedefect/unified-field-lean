import Vendor.Whole.Dec29.TwistedTorus.Gap
import Vendor.Whole.Dec29.TwistedTorus.Waves
import Vendor.Whole.Dec25.YmChainJoins.PhysicalBox

/-!
# From `l` to `2l` at one length: the doubling of the twisted torus, with the flux put back

Tom, 2026-12-29: "State the doubling with the flux put back, and test it against light first", and "I don't think that is the correct picture for the glueballs".

The slice is `a × l × l` with one unit of 't Hooft flux through `l × l`. `Pass β l a`: the box of that slice at the periods `a`, `2a`, on the states with no electric flux along `a`, passes the doubling criterion. Then every such state but
the vacuum, a glueball or a line round the small torus, weighs at least `(log 2)/a` on every longer slice (`pass_gap`).

**The step** (`Step β a l`): `Pass β l a → Pass β (2l) a`. The length `a` does not change. That is what a mass fixed in physical units means: at one coupling the lattice unit is one length, and the box `2l` must pass with the same `a` as the
box `l`. Each side has **one** unit of flux. Four boxes `l` side by side have four units, which are none (`four_units`), so the box `2l` is not made of boxes `l`: its unit is put back by hand.

**The test against light, first.**
* `at_infinity`: at fixed `l` and `a` and large `β`, `SU(2)` passes or fails with the free coloured waves of `Waves.lean`.
* **`light_fails`**: those waves fail on every torus `l ≥ 2a`, at every `a`. So for `SU(2)` itself, at every fixed `a` the step fails at some `l ≤ a` once `β` is large (`step_breaks`): with `a` fixed the step is false.
* **`length_grows`**: a length `a(β)` at which the last box passes tends to infinity with `β`.
* If the length may change with `l`, there is nothing to prove: every `l` passes at some `a` (`box_passes`). The content of the step is that `a` stays.

**What it gives.** `start`: from some `β₀` on, the torus of one link passes at every `a = 2ʲ`, `j ≥ 4`; this is proved. **`gap_of_doubling`**: with the `j + 1` steps from `l = 1` to `l = 2a`, every one of those slices has the ratio
`e^{−(log 2)/a}`; and if the unit of flux costs at most `1/400` on the last box (`price`), the box with no flux is small, so `UniformGap 2 β` holds. **`gap_of_doublingStep`**: with a spacing `ε(β)` and `ε(β) a(β)` bounded, the gap is
positive in the units of the continuum.

**What is open.** `DoublingStep ε` is a hypothesis, not a theorem. It is `log₂ a + 1` inequalities between integrals on finite boxes and one price at each `β`. The price is the second thing light does not have: for light it is `1 − e^{−π²β}` at every
size (`light_price`).

**Triviality check.** `Step` is not vacuous: its first box passes (`start`) and with `a` fixed it is false at large `β` (`step_breaks`). `DoublingStep` is not weaker than what it gives: with `start`, the steps say that every box `l = 2ⁱ`,
`i ≤ j + 1`, passes, and the way out (`box_of_pass`) uses only the last. The steps are a way to that last box, one size at a time from a box that is proved, not a smaller hypothesis than `PhysicalBox`.

**The sector.** The step is asked only of the states with no flux along `a`. With a unit of flux along `a` the lowest state is a line of length `a`, not the vacuum, and what lies above it is its motion, not a mass.

**What is proved of it.** `first_steps`: any fixed number of steps, from `l = 1` to `l = 2ⁿ`, from one `β₀(n)` on, at every long enough length. What is open is the steps near the end, where `l` is of the size of `a(β)` and so grows with `β`:
there `β₀(n)` is of no use, because the number of steps grows too. `Growing.lean` gives `β₀` a rate, `K l⁶⁶`, so the steps hold up to an `l` that is a power of `β`.

**What it is not.** Nothing here proves the step for an `l` of the size of `a(β)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory StatementsV3 Filter Topology Real RH.TransferOperator RH.OneBox RH.ToricCode

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {t a l : ℕ}

/-! ## The box and the step -/

/-- **The box of the slice `a × l × l`, with one unit of flux through `l × l`, passes the criterion** on the states with no electric flux along `a`, at the periods `a` and `2a`. -/
def Pass (β : ℝ) (l a : ℕ) : Prop := 0 < Zs l β 1 a (2 * a) ∧ 1 - 1 / 160 ≤ Zs l β 1 (2 * a) (2 * a) / Zs l β 1 a (2 * a) ^ 2

/-- **The step from `l` to `2l` at the length `a`**, one unit of flux on each side. -/
def Step (β : ℝ) (a l : ℕ) : Prop := Pass β l a → Pass β (2 * l) a

/-- Four units of flux are none: this is why the unit has to be put back at each doubling. -/
theorem four_units : (negOne : SUN 2) ^ 4 = 1 ∧ (negOne : SUN 2) ≠ 1 := by
  refine ⟨by rw [show 4 = 2 + 2 from rfl, pow_add, pow_two, negOne_sq, one_mul], fun h => ?_⟩
  have h1 := congrArg (fun g => (qu g).re) h
  simp only [qu_negOne, qu_one, Quaternion.re_neg, Quaternion.re_one] at h1
  norm_num at h1

theorem box2 {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : Pass β l a) : Box2 (Zs l β 1) where
  pos _ _ ht hb := pos_everywhere (fun b _ => Zs_spec hβ (by norm_num) b) (fun t b ht hb => Zs_swap β (by norm_num) (by omega) (by omega)) ha (by omega : 2 ≤ 2 * a) h.1 ht hb
  spec b _ := Zs_spec hβ (by norm_num) b
  swap t b ht hb := Zs_swap β (by norm_num) (by omega) (by omega)

/-- A box that passes, passes at twice the length. -/
theorem pass_later {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : Pass β l a) (k : ℕ) : Pass β l (2 ^ k * a) := by
  have hB := box2 hβ ha h
  have h2 : 2 ≤ 2 ^ k * a := ha.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨hB.pos _ _ h2 (by omega), le_trans ?_ (hB.scales ha (u := 1 / 160) (by norm_num) (by norm_num) h.2 k)⟩
  have : (80 * (1 / 160) : ℝ) ^ 2 ^ k ≤ 80 * (1 / 160) := pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
  linarith

/-- **A box that passes gives a mass**: on every slice `b × l × l` with `b ≥ 2a` every state with no flux along `b`, but the vacuum, weighs at least `(log 2)/a`. -/
theorem pass_gap [NeZero l] {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : Pass β l a) {b : ℕ} (hb : 2 * a ≤ b) : HasRatio (secT b l β 1) (exp (-(log 2 / a))) := by
  obtain ⟨ι, e, lam, i₀, h0, he, -, hi, htop⟩ := sector_top ha hβ (s := 1) (by norm_num) h.1 h.2 hb
  exact hasRatio_of_eigenbasis e (secT_symm b l β 1) he h0 hi (exp_pos _).le htop

/-! ## At weak coupling the box is the box of the coloured waves -/

section limit

variable {L : ℕ} [NeZero L] [NeZero l]

theorem pos_limit : ∀ᶠ β in atTop, 0 < Zs l β 1 L (2 * L) := by
  have : NeZero (2 * L) := ⟨by have := NeZero.pos L; omega⟩
  have l1 := sector_limit (t := L) (a := 2 * L) (l := l) (s := 1) (by norm_num)
  have hpos : 0 < (√(2 * π) ^ 12) ^ Fintype.card (BX L (2 * L) l) / detB L (2 * L) l := div_pos (pow_pos (pow_pos (sqrt_pos.2 (by positivity)) _) _) detB_pos
  filter_upwards [l1.eventually (lt_mem_nhds hpos), eventually_gt_atTop 0] with β h1 h3
  exact (mul_pos_iff_of_pos_left (pow_pos (mul_pos (pow_pos (sqrt_pos.2 h3) _) (pow_pos (gam_pos h3) _)) _)).1 h1

/-- **The ratio of the criterion tends to that of the coloured waves.** -/
theorem purity_limit : Tendsto (fun β => Zs l β 1 (2 * L) (2 * L) / Zs l β 1 L (2 * L) ^ 2) atTop (𝓝 (detB L (2 * L) l ^ 2 / detB (2 * L) (2 * L) l)) := by
  have : NeZero (2 * L) := ⟨by have := NeZero.pos L; omega⟩
  set N := Fintype.card (BX L (2 * L) l) with hN
  have hN2 : Fintype.card (BX (2 * L) (2 * L) l) = N * 2 := by simp only [hN, Fintype.card_prod, Fintype.card_fin]; ring
  set κ := √(2 * π) ^ 12 with hκ
  have hκ0 : 0 < κ := pow_pos (sqrt_pos.2 (by positivity)) _
  have l1 := sector_limit (t := L) (a := 2 * L) (l := l) (s := 1) (by norm_num)
  have l2 := sector_limit (t := 2 * L) (a := 2 * L) (l := l) (s := 1) (by norm_num)
  rw [← hN] at l1
  rw [hN2] at l2
  have D1 := detB_pos (t := L) (a := 2 * L) (l := l)
  have hpos : 0 < κ ^ N / detB L (2 * L) l := div_pos (pow_pos hκ0 N) D1
  have l3 := l2.div (l1.pow 2) (pow_pos hpos 2).ne'
  have e : κ ^ (N * 2) / detB (2 * L) (2 * L) l / (κ ^ N / detB L (2 * L) l) ^ 2 = detB L (2 * L) l ^ 2 / detB (2 * L) (2 * L) l := by
    rw [pow_mul, div_pow]
    have := (pow_pos hκ0 N).ne'
    field_simp
  rw [e] at l3
  refine l3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β h3
  have hw : 0 < wS β ^ N := pow_pos (mul_pos (pow_pos (sqrt_pos.2 h3) _) (pow_pos (gam_pos h3) _)) N
  show wS β ^ (N * 2) * Zs l β 1 (2 * L) (2 * L) / (wS β ^ N * Zs l β 1 L (2 * L)) ^ 2 = _
  rw [pow_mul, mul_pow, mul_div_mul_left _ _ (pow_pos hw 2).ne']

/-- **At fixed `l` and `a` and large `β` the box of `SU(2)` passes or fails with that of the free coloured waves.** -/
theorem at_infinity : (1 - 1 / 160 < detB L (2 * L) l ^ 2 / detB (2 * L) (2 * L) l → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → Pass β l L) ∧
    (detB L (2 * L) l ^ 2 / detB (2 * L) (2 * L) l < 1 - 1 / 160 → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ¬ Pass β l L) := by
  constructor
  · intro h
    obtain ⟨β₀, h0⟩ := (((purity_limit (L := L) (l := l)).eventually (lt_mem_nhds h)).and ((pos_limit (L := L) (l := l)).and (eventually_gt_atTop 0))).exists_forall_of_atTop
    exact ⟨β₀, (h0 β₀ le_rfl).2.2, fun β hβ => ⟨(h0 β hβ).2.1, (h0 β hβ).1.le⟩⟩
  · intro h
    obtain ⟨β₀, h0⟩ := (((purity_limit (L := L) (l := l)).eventually (gt_mem_nhds h)).and (eventually_gt_atTop 0)).exists_forall_of_atTop
    exact ⟨β₀, (h0 β₀ le_rfl).2, fun β hβ hp => absurd hp.2 (not_le.2 (h0 β hβ).1)⟩

end limit

/-! ## The test against light -/

/-- **The coloured waves fail on every torus twice as wide as the length**, and with them `SU(2)` at large `β`. -/
theorem light_fails (ha : 1 ≤ a) (hl : 2 * a ≤ l) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β, β₁ ≤ β → ¬ Pass β l a := by
  have i1 : NeZero a := ⟨by omega⟩
  have i2 : NeZero l := ⟨by omega⟩
  have i3 : NeZero (2 * a) := ⟨by omega⟩
  exact (at_infinity (L := a) (l := l)).2 ((coloured_light_short (t := a) (a := 2 * a) hl).trans_lt (by norm_num))

/-- **The torus of one link passes at every length `2ʲ`, `j ≥ 4`**, from one `β₀` on. -/
theorem start : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ j, 4 ≤ j → Pass β 1 (2 ^ j) := by
  have h1 := det_purity (t := 16) (a := 2 * 16) (l := 1)
  have h2 : (1 : ℝ) - 1 / 160 < 1 - 12 * Fintype.card (Fin (2 * 16) × Fin 1 × Fin 1) * ((1 + √(4 / ((1 : ℕ) : ℝ) ^ 2)) ^ 16)⁻¹ := by
    have h3 : √(4 / ((1 : ℕ) : ℝ) ^ 2) = 2 := by rw [Nat.cast_one, one_pow, div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [h3]
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
  obtain ⟨β₀, hβ₀, h⟩ := (at_infinity (L := 16) (l := 1)).1 (h2.trans_le h1)
  refine ⟨β₀, hβ₀, fun β hβ j hj => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have := pass_later (hβ₀.le.trans hβ) (by norm_num) (h β hβ) k
  rwa [show 2 ^ (4 + k) = 2 ^ k * 16 by ring]

/-- **Each torus passes at every long enough length `2ʲ`**, from one `β₀(l)` on. -/
theorem fixed_passes (hl : 1 ≤ l) : ∃ (j₀ : ℕ) (β₀ : ℝ), 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ j, j₀ ≤ j → Pass β l (2 ^ j) := by
  have i1 : NeZero l := ⟨by omega⟩
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  set y := 1 + √(4 / (l : ℝ) ^ 2) with hy
  have hy1 : 1 < y := by have := sqrt_pos.2 (show (0 : ℝ) < 4 / (l : ℝ) ^ 2 by positivity); linarith
  obtain ⟨j₀, hq, h1⟩ : ∃ j₀ : ℕ, 24 * (l : ℝ) ^ 2 * (((2 ^ j₀ : ℕ) : ℝ) * (y⁻¹) ^ (2 ^ j₀)) < 1 / 160 ∧ 1 ≤ j₀ := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (y⁻¹) ^ n) atTop (𝓝 0) := tendsto_self_mul_const_pow_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hy1)
    have h2 := (h1.comp (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 2 by norm_num))).const_mul (24 * (l : ℝ) ^ 2)
    rw [mul_zero] at h2
    exact ((h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 160 by norm_num))).and (eventually_ge_atTop 1)).exists
  have i2 : NeZero (2 ^ j₀) := ⟨by positivity⟩
  have i3 : NeZero (2 * 2 ^ j₀) := ⟨by positivity⟩
  have h2 := det_purity (t := 2 ^ j₀) (a := 2 * 2 ^ j₀) (l := l)
  have e : 12 * (Fintype.card (Fin (2 * 2 ^ j₀) × Fin l × Fin l) : ℝ) * (y ^ (2 ^ j₀))⁻¹ = 24 * (l : ℝ) ^ 2 * (((2 ^ j₀ : ℕ) : ℝ) * (y⁻¹) ^ (2 ^ j₀)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [inv_pow]; ring
  rw [← hy, e] at h2
  obtain ⟨β₀, hβ₀, h⟩ := (at_infinity (L := 2 ^ j₀) (l := l)).1 (lt_of_lt_of_le (by linarith) h2)
  refine ⟨j₀, β₀, hβ₀, fun β hβ j hj => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h2j : 2 ≤ 2 ^ j₀ := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ j₀ := Nat.pow_le_pow_right (by norm_num) h1
  have := pass_later (hβ₀.le.trans hβ) h2j (h β hβ) k
  rwa [show 2 ^ (j₀ + k) = 2 ^ k * 2 ^ j₀ by ring]

/-- **Any fixed number of steps is a theorem**: for each `n` the steps from `l = 1` to `l = 2ⁿ` hold from one `β₀(n)` on, at every length `2ʲ`, `j ≥ j₀(n)`, also at one that grows with `β`. -/
theorem first_steps (n : ℕ) : ∃ (j₀ : ℕ) (β₀ : ℝ), 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ j, j₀ ≤ j → ∀ i, i < n → Step β (2 ^ j) (2 ^ i) := by
  induction n with
  | zero => exact ⟨0, 1, one_pos, fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨j₁, β₁, h1, h2⟩ := ih
    obtain ⟨j₂, β₂, -, h4⟩ := fixed_passes (l := 2 * 2 ^ n) (Nat.one_le_iff_ne_zero.2 (by positivity))
    refine ⟨max j₁ j₂, max β₁ β₂, lt_max_of_lt_left h1, fun β hβ j hj i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact h2 β ((le_max_left _ _).trans hβ) j ((le_max_left _ _).trans hj) i h
    · exact fun _ => h4 β ((le_max_right _ _).trans hβ) j ((le_max_right _ _).trans hj)

/-- **With the length fixed the step is false at weak coupling**: for each `a = 2ʲ` some step between `l = 1` and `l = 2a` fails from some `β` on. -/
theorem step_breaks {j : ℕ} (hj : 4 ≤ j) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β, β₁ ≤ β → ∃ i, i ≤ j ∧ ¬ Step β (2 ^ j) (2 ^ i) := by
  obtain ⟨β₀, hβ₀, h0⟩ := start
  obtain ⟨β₁, hβ₁, h1⟩ := light_fails (a := 2 ^ j) (l := 2 ^ (j + 1)) Nat.one_le_two_pow (by rw [pow_succ, mul_comm])
  refine ⟨max β₀ β₁, lt_max_of_lt_left hβ₀, fun β hβ => ?_⟩
  by_contra hcon
  push Not at hcon
  have h2 : ∀ i, i ≤ j + 1 → Pass β (2 ^ i) (2 ^ j) := fun i => by
    induction i with
    | zero => exact fun _ => h0 β ((le_max_left _ _).trans hβ) j hj
    | succ i ih =>
      intro hi
      rw [pow_succ, mul_comm]
      exact hcon i (by omega) (ih (by omega))
  exact h1 β ((le_max_right _ _).trans hβ) (h2 (j + 1) le_rfl)

/-- **A length that serves must grow with `β`**: if the last box passes at the length `a(β)` for every large `β`, then `a(β) → ∞`. -/
theorem length_grows {A : ℝ → ℕ} (h : ∀ᶠ β in atTop, 1 ≤ A β ∧ Pass β (2 * A β) (A β)) : Tendsto A atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have h1 : ∀ᶠ β : ℝ in atTop, ∀ k ∈ Finset.range n, 1 ≤ k → ¬ Pass β (2 * k) k := by
    rw [Filter.eventually_all_finset]
    intro k _
    by_cases hk : 1 ≤ k
    · obtain ⟨β₁, -, h2⟩ := light_fails (a := k) (l := 2 * k) hk le_rfl
      exact (eventually_ge_atTop β₁).mono fun β hβ _ => h2 β hβ
    · exact Eventually.of_forall fun β h => absurd h hk
  filter_upwards [h, h1] with β h2 h3
  by_contra hcon
  exact h3 (A β) (Finset.mem_range.2 (not_le.1 hcon)) h2.1 h2.2

/-! ## The box with a unit of flux is less than the box with none -/

/-- The flip across the wall of the first direction of any slice. -/
def cG {b c d : ℕ} (y : Fin b × Fin c × Fin d) (i : Fin 3) : SUN 2 := if i = 0 ∧ lastPt y.1 then negOne else 1

theorem centre_cG (b c d : ℕ) : CentreTwist (sliceSh b c d) cG where
  central q k g := by unfold cG; split_ifs <;> simp [negOne_central]
  sq q k := by unfold cG; split_ifs <;> simp [negOne_sq]
  shift p i j hji := by
    unfold cG
    by_cases hi : i = 0
    · subst hi; rw [sliceSh_fst b c d hji]
    · simp [hi]

/-- With no signs the kernel is that of Wilson's theory. -/
theorem plain (b c d : ℕ) (β : ℝ) : aKernel (sliceSh b c d) β (sAct3 (sliceSh b c d) fun _ _ _ => (1 : SUN 2)) (continuous_sAct3 _) = siteKernel 2 (sliceSh b c d) β := by
  have h : ∀ U : Links 2 (Fin b × Fin c × Fin d), sAct3 (sliceSh b c d) (fun _ _ _ => (1 : SUN 2)) U = sAct (sliceSh b c d) U := fun U => by unfold sAct3 sAct; simp only [one_mul]
  ext p
  rw [show p = (p.1, p.2) from rfl, aKernel_apply, siteKernel_apply, h, h]

/-- The small torus read as time and the first direction. -/
def turnBox (t a l : ℕ) : (Fin l × Fin l × Fin t × Fin a) ≃ BX t a l := ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩

def turnDir : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

/-- **The box with one unit of flux through the small torus is a twisted trace of the box with none.** -/
theorem Z0_eq_tw (β : ℝ) (m t a : ℕ) :
    (aTwist (β := β) (continuous_sAct3 fun _ _ _ => (1 : SUN 2)) (centre_cG (m + 1) t a) (sAct3_twist (centre_cG (m + 1) t a))).tw (m + 1) = Z0 (m + 1) β t a := by
  refine (tw_steps (centre_cG (m + 1) t a) β m).trans ?_
  refine sigZ_congr _ _ faceSign_sW (turnBox t a (m + 1)) turnDir (fun μ x => ?_) (fun x μ ν => ?_) β
  · refine Fin.cases ?_ (fun i => ?_) μ
    · exact Prod.ext rfl (Prod.ext rfl (Prod.ext (finRotate_apply (n := m + 1) x.1).symm rfl))
    · fin_cases i <;> rfl
  · have hw : ∀ i : Fin 3, (if (x.1 : ZMod (m + 1)) + 1 = 0 then cG x.2 i else 1) = if i = 0 ∧ wall 2 (turnBox t a (m + 1) x) ∧ wall 3 (turnBox t a (m + 1) x) then negOne else 1 := fun i => by
      have e : ((x.1 : ZMod (m + 1)) + 1 = 0) ↔ wall 2 (turnBox t a (m + 1) x) := last_iff (m := m) x.1
      have e1 : lastPt x.2.1 ↔ wall 3 (turnBox t a (m + 1) x) := Iff.rfl
      unfold cG
      rw [if_congr e rfl rfl]
      by_cases h0 : wall 2 (turnBox t a (m + 1) x) <;> by_cases h1 : wall 3 (turnBox t a (m + 1) x) <;> by_cases h2 : i = 0 <;> simp [e1, h0, h1, h2]
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · exact (if_neg (by rintro ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩ <;> exact absurd h (by decide))).symm
    · refine ((bothSign_time (n := m + 1) (fun _ _ _ => 1) cG x j).trans (hw j)).trans ?_
      unfold sW
      refine if_congr (and_congr ?_ Iff.rfl) rfl rfl
      revert j; decide
    · refine ((faceSign_bs' (fun _ _ _ => 1) cG x i).trans (hw i)).trans ?_
      unfold sW
      refine if_congr (and_congr ?_ Iff.rfl) rfl rfl
      revert i; decide
    · refine (bothSign_space (n := m + 1) (fun _ _ _ => 1) cG x i j).trans ?_
      refine (if_neg ?_).symm
      rintro ⟨h, -⟩
      revert h; revert i j; decide

/-- A twisted trace is at most the trace. -/
theorem tw_le {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)} (τ : Twist μ K)
    (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {n : ℕ} (hn : 2 ≤ n) : τ.tw n ≤ trZ μ K n := by
  have h := (τ.spectral_sec hK hpos (s := -1) (by norm_num)).nonneg hn
  rw [τ.tw_eq_sec, τ.trZ_eq_sec]
  linarith

/-- **The part of the twisted box with no flux along `a` is at most the untwisted box.** -/
theorem Zs_le_box {β : ℝ} (hβ : 0 ≤ β) (ht : 2 ≤ t) (hl : 2 ≤ l) (a : ℕ) : Zs l β 1 t a ≤ boxZ 2 β t a l l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l by omega)
  have h1 : Zs (m + 1) β 1 t a ≤ Z0 (m + 1) β t a := by
    have h := (Zs_spec (l := m + 1) hβ (s := -1) (by norm_num) a).nonneg ht
    rw [Zs_eq β (by norm_num) (by omega)] at h ⊢
    linarith
  have h2 := tw_le (aTwist (β := β) (continuous_sAct3 fun _ _ _ => (1 : SUN 2)) (centre_cG (m + 1) t a) (sAct3_twist (centre_cG (m + 1) t a))) (aKernel_symm _ _)
    (aKernel_nonneg _ _ hβ (sAct3_nonneg _)) hl
  rw [Z0_eq_tw, plain, ← boxZ_eq_trZ] at h2
  have hB := box_boxZ 2 hβ
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [hB.swap₂ (m + 1) (m + 1) t a, hB.swap₁ (m + 1) t (m + 1) a, hB.swap₃ t (m + 1) (m + 1) a, hB.swap₂ t (m + 1) a (m + 1)]

/-! ## What the steps give -/

/-- **The price of one unit of flux** on the last box, `a × (2a)³`: the part of the box with no flux that is missing when the unit is there. -/
def price (β : ℝ) (a : ℕ) : ℝ := 1 - Zs (2 * a) β 1 a (2 * a) / boxZ 2 β a (2 * a) (2 * a) (2 * a)

theorem price_nonneg {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) : 0 ≤ price β a :=
  sub_nonneg.2 ((div_le_one (siteZ_pos _ β)).2 (Zs_le_box hβ ha (by omega) (2 * a)))

/-- **The flux taken out at the end**: if the last box passes and the unit costs at most `1/400`, the box with no flux is small. -/
theorem box_of_pass {β : ℝ} (hβ : 0 ≤ β) (ha : 2 ≤ a) (h : Pass β (2 * a) a) (hv : price β a ≤ 1 / 400) : boxDefect 2 β a ≤ 23 / 2000 := by
  have hz : 0 < boxZ 2 β a (2 * a) (2 * a) (2 * a) := siteZ_pos _ β
  have h1 := Zs_le_box (l := 2 * a) hβ (show 2 ≤ 2 * a by omega) (by omega) (2 * a)
  obtain ⟨h2, h3⟩ := h
  unfold price at hv
  unfold boxDefect
  set Z := boxZ 2 β a (2 * a) (2 * a) (2 * a)
  set z := Zs (2 * a) β 1 a (2 * a)
  have h4 : 399 / 400 ≤ z / Z := by linarith
  have h5 : (399 / 400 : ℝ) ^ 2 ≤ (z / Z) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
  have h6 : (1 - 1 / 160) * (399 / 400 : ℝ) ^ 2 ≤ Zs (2 * a) β 1 (2 * a) (2 * a) / z ^ 2 * (z / Z) ^ 2 := mul_le_mul h3 h5 (by positivity) (le_trans (by norm_num) h3)
  have h7 : Zs (2 * a) β 1 (2 * a) (2 * a) / z ^ 2 * (z / Z) ^ 2 = Zs (2 * a) β 1 (2 * a) (2 * a) / Z ^ 2 := by field_simp
  have h8 : Zs (2 * a) β 1 (2 * a) (2 * a) / Z ^ 2 ≤ boxZ 2 β (2 * a) (2 * a) (2 * a) (2 * a) / Z ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
  rw [h7] at h6
  norm_num at h6 ⊢
  linarith

/-- **What the doubling gives.** From one `β₀` on, for every `a = 2ʲ`, `j ≥ 4`: with the steps from `l = 1` to `l = 2a` at the length `a`,
* on every slice `b × 2ⁱ × 2ⁱ`, `i ≤ j + 1`, `b ≥ 2a`, every state with no flux along `b` but the vacuum weighs at least `(log 2)/a`, one mass for every `l`;
* if the unit of flux costs at most `1/400` on the last box, Wilson's `SU(2)` theory has its gap at `β` in every volume. -/
theorem gap_of_doubling : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ j, 4 ≤ j → (∀ i, i ≤ j → Step β (2 ^ j) (2 ^ i)) →
    (∀ i, i ≤ j + 1 → ∀ b, 2 * 2 ^ j ≤ b → HasRatio (secT b (2 ^ i) β 1) (exp (-(log 2 / (2 ^ j : ℕ))))) ∧
      (price β (2 ^ j) ≤ 1 / 400 → boxDefect 2 β (2 ^ j) ≤ 23 / 2000 ∧ UniformGap 2 β) := by
  obtain ⟨β₀, hβ₀, h0⟩ := start
  refine ⟨β₀, hβ₀, fun β hβ j hj hstep => ?_⟩
  have hb : 0 ≤ β := hβ₀.le.trans hβ
  have ha : 2 ≤ 2 ^ j := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : ∀ i, i ≤ j + 1 → Pass β (2 ^ i) (2 ^ j) := fun i => by
    induction i with
    | zero => exact fun _ => h0 β hβ j hj
    | succ i ih =>
      intro hi
      rw [pow_succ, mul_comm]
      exact hstep i (by omega) (ih (by omega))
  refine ⟨fun i hi b hbb => pass_gap hb ha (h2 i hi) hbb, fun hv => ?_⟩
  have h3 := h2 (j + 1) le_rfl
  rw [pow_succ, mul_comm] at h3
  have h4 := box_of_pass hb ha h3 hv
  exact ⟨h4, uniformGap_of_box hb ha (h4.trans_lt (by norm_num))⟩

/-! ## In the units of the continuum -/

/-- **The doubling step along a spacing `ε(β)`, the open input**: at every large `β` there is a length `a = 2ʲ`, bounded in physical units, at which every step from `l = 1` to `l = 2a` holds and the last unit of flux costs at most
`1/400`. -/
def DoublingStep (ε : ℝ → ℝ) : Prop :=
  ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ᶠ β in atTop, ∃ j : ℕ, 4 ≤ j ∧ ε β * (2 ^ j : ℕ) ≤ ℓ ∧ (∀ i, i ≤ j → Step β (2 ^ j) (2 ^ i)) ∧ price β (2 ^ j) ≤ 1 / 400

/-- The step gives one box of bounded physical size. -/
theorem physicalBox_of_doublingStep {ε : ℝ → ℝ} (h : DoublingStep ε) : RH.YmChainJoins.PhysicalBox 2 atTop id ε := by
  obtain ⟨ℓ, hℓ, h⟩ := h
  obtain ⟨β₀, hβ₀, h0⟩ := gap_of_doubling
  refine ⟨ℓ, 23 / 2000, hℓ, by norm_num, by norm_num, ?_⟩
  filter_upwards [h, eventually_ge_atTop β₀] with β ⟨j, hj, h1, h2, h3⟩ hβ
  refine ⟨2 ^ j, ?_, h1, ((h0 β hβ j hj h2).2 h3).1⟩
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The gap in the units of the continuum from the doubling step**: one `Δ > 0` for every large `β`, on every family of volumes that grows in physical units. -/
theorem gap_of_doublingStep {ε : ℝ → ℝ} (hε : ∀ᶠ β in atTop, 0 < ε β) (h : DoublingStep ε) {side : ℝ → YM.Lattice.Side} (hside : Tendsto (fun β => ε β * ((side β : ℕ) : ℝ)) atTop atTop) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ β in atTop, RH.YmChainJoins.SliceRatio (YangMills.SpecialUnitary.suGauge 1) β (side β) (exp (-(Δ * ε β))) := by
  obtain ⟨Δ, hΔ, h1, -⟩ := RH.YmChainJoins.gap_of_physicalBox (n := 1) (eventually_ge_atTop 0) hε hside (physicalBox_of_doublingStep h)
  exact ⟨Δ, hΔ, h1⟩

/-- **The spacing has to vanish**: along any `ε` for which the step holds, the length in lattice units grows without bound. So a proof of the step has to read how `a(β)` grows, which light does not have. -/
theorem doubling_needs_growth {A : ℝ → ℕ} (h : ∀ᶠ β in atTop, 4 ≤ A β ∧ ∀ i, i ≤ A β → Step β (2 ^ A β) (2 ^ i)) : Tendsto (fun β => 2 ^ A β) atTop atTop := by
  obtain ⟨β₀, hβ₀, h0⟩ := start
  refine length_grows ?_
  filter_upwards [h, eventually_ge_atTop β₀] with β ⟨hA, hs⟩ hβ
  refine ⟨Nat.one_le_two_pow, ?_⟩
  have h2 : ∀ i, i ≤ A β + 1 → Pass β (2 ^ i) (2 ^ A β) := fun i => by
    induction i with
    | zero => exact fun _ => h0 β hβ _ hA
    | succ i ih =>
      intro hi
      rw [pow_succ, mul_comm]
      exact hs i (by omega) (ih (by omega))
  have h3 := h2 (A β + 1) le_rfl
  rwa [pow_succ, mul_comm] at h3

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.light_fails
#print axioms RH.TwistedTorus.first_steps
#print axioms RH.TwistedTorus.step_breaks
#print axioms RH.TwistedTorus.length_grows
#print axioms RH.TwistedTorus.gap_of_doubling
#print axioms RH.TwistedTorus.gap_of_doublingStep
#print axioms RH.TwistedTorus.doubling_needs_growth
