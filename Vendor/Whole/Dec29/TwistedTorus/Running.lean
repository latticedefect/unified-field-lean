import Vendor.Whole.Dec29.TwistedTorus.FirstStep
import Vendor.Whole.Dec29.TwistedTorus.Growing
import Vendor.Whole.Dec25.WeakCoupling.WeakCoupling
import Vendor.Whole.Dec25.YmChainJoins.RateGrowing

/-!
# The step from `l` to `2l` with the coupling running

Tom, 2026-12-29: "Run the coupling. State one step comparing 2l at β with l at a lower β, tested on light first".

**The step** (`RunStep b β₁`): for `β > β₁` and `a ≥ 2`,

  `Good (fall b β) a → Good β (2a)`:

the twisted box of side `2a` passes at the lower coupling `β − b`, with its unit of flux, so the box of side `4a` passes at `β`, with its unit. One doubling of the box is paid by an amount `b` of the inverse coupling. By asymptotic freedom the
amount that keeps the physical size is `11 log 2 / (3π²) = 0.2575` at weak coupling (known, not used here). In the crossover lattice measurements have it slower than that (from memory, not checked here), so the step is stated from any `β₁` on.

**Light first** (`RunChain.lean`). For compact light the same step is false at every `b > 0` (`light_no_run`): it passes at strong coupling and never at weak. Free waves never pass (`never_good` below, with its rate), so for them the step is
empty. The step is asked of the boxes that pass and not as "no less pure at every size". That says nothing on a mass: the purity of the free waves on the last box does not fall when it doubles, from `a = 2` to `a = 64`, and stays below `10⁻⁴`
(computed from the product of the modes, not Lean).

**What is proved without the step.**
* `start_uniform`: one length serves every `β ≤ β₁` when each of these has a small box; for `β₁ = 2/5` they do (`RH.YMLight.smallBox_two_fifths`, in `start_two_fifths`).
* **`step_two_fifths`** (`FirstStep.lean`): the step for `β ≤ 2/5`, at some rate `b > 0` and every length. So the open part of the step begins at `2/5`.
* **`never_good`**: `Good β a` needs `β < K a³³`. So the step holds, being empty, where `fall b β ≥ K a³³` (`run_empty`), and a good length grows at least like `β^{1/33}`.

**What the step gives**, for one `b > 0`:
* **`run_reach`**: at every `β > 0` a good length `a ≤ C 2^{β/b}`.
* **`run_gap`**: from `β₁ = 2/5` on, at any rate however small: `UniformGap 2 β` at every `β ≥ 0`, the gap of the lattice theory at every coupling and in every volume.
* `run_growing`: `GrowingBox 2 c` for every `c > (log 2)/b`.
* **`run_continuum`**: with a spacing `ε(β) ≤ C 2^{−β/b}`, one gap in the units of the continuum.
* **`run_two`**: the two together. A step at any small rate from `2/5` on, which crosses the crossover, and the step at the rate `b` only from some `β₁` on.

**The price of the flux is gone.** `DoublingStep` asked for the steps and, apart, for a price of the last unit of flux. Here there is one input: a good box is a small box with no flux, and back (`good_iff_small`).

**Triviality check.** The step is not weaker than what it gives and is not the same: `run_gap` needs a good length at each `β`, the step ties the lengths at two couplings, and that is where the size `2^{β/b}` comes from. It is not empty: its premise
holds on the whole start (`start_uniform`), and it is empty only where the waves are free (`run_empty`).

**What it is not.** `RunStep b β₁` is a hypothesis; above `2/5` it is proved only for a fall that shrinks with the length (`step_explicit`). It is ym_gap's `CompressionDoor.CompressionAt` asked less: only of boxes that pass, and of `SU(2)`. With the true running, which is `b` only up to corrections of the
order `1/β`, the count of the doublings changes by a power of `β`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory StatementsV3 Filter Topology Real RH.TransferOperator RH.OneBox RH.ToricCode

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {a : ℕ}

/-- **One doubling at a falling coupling, the open input**, from `β₁` on: a box that is good at `fall b β = max (β − b) (β/2)` is good at `β` when it is twice as large, one unit of flux on each side. -/
def RunStep (b β₁ : ℝ) : Prop := ∀ β, β₁ < β → ∀ a, 2 ≤ a → Good (fall b β) a → Good β (2 * a)

/-! ## Weak coupling: free waves are never good -/

/-- **At weak coupling the last box never passes**, with its rate: `β ≥ K a³³`. -/
theorem never_good : ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℕ, 1 ≤ a → ∀ β, K * (a : ℝ) ^ 33 ≤ β → ¬ Pass β (2 * a) a := by
  obtain ⟨K, hK, h⟩ := box_explicit (ε := 1 / 1000) (by norm_num) (by norm_num)
  refine ⟨K * 2 ^ 33, one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num)), fun a ha β hβ hp => ?_⟩
  have i2 : NeZero a := ⟨by omega⟩
  have i3 : NeZero (2 * a) := ⟨by omega⟩
  have hβ' : K * ((2 * a : ℕ) : ℝ) ^ 33 ≤ β := by
    refine le_trans (le_of_eq ?_) hβ
    push_cast; rw [mul_pow, mul_assoc]
  have hβ0 : 0 < β := by
    have : (1 : ℝ) ≤ ((2 * a : ℕ) : ℝ) ^ 33 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * a))
    nlinarith
  have m1 : ∀ μ, side a (2 * a) (2 * a) μ ≤ 2 * a := fun μ => by fin_cases μ <;> (simp [side]; try omega)
  have m2 : ∀ μ, side (2 * a) (2 * a) (2 * a) μ ≤ 2 * a := fun μ => by fin_cases μ <;> simp [side]
  obtain ⟨a1, -⟩ := h a (2 * a) (2 * a) (2 * a) m1 β hβ'
  obtain ⟨b1, b2⟩ := h (2 * a) (2 * a) (2 * a) (2 * a) m2 β hβ'
  have hP := coloured_light_short (t := a) (a := 2 * a) (l := 2 * a) le_rfl
  set N := Fintype.card (BX a (2 * a) (2 * a)) with hN
  have hN2 : Fintype.card (BX (2 * a) (2 * a) (2 * a)) = N * 2 := by simp only [hN, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hN2] at b1 b2
  have hw : 0 < wS β ^ N := pow_pos (mul_pos (pow_pos (sqrt_pos.2 hβ0) _) (pow_pos (gam_pos hβ0) _)) N
  have L1 := Lim_pos (t := a) (a := 2 * a) (l := 2 * a)
  have hL : Lim (2 * a) (2 * a) (2 * a) = detB a (2 * a) (2 * a) ^ 2 / detB (2 * a) (2 * a) (2 * a) * Lim a (2 * a) (2 * a) ^ 2 / 2 := by
    have D1 := detB_pos (t := a) (a := 2 * a) (l := 2 * a)
    have D2 := detB_pos (t := 2 * a) (a := 2 * a) (l := 2 * a)
    unfold Lim
    rw [hN2, ← hN, pow_mul]
    field_simp
  set P := detB a (2 * a) (2 * a) ^ 2 / detB (2 * a) (2 * a) (2 * a)
  set L := Lim a (2 * a) (2 * a)
  rw [hL] at b1 b2
  have z1' : 0 ≤ Z1 (2 * a) β a (2 * a) := by rw [Z1_eq_Zb']; exact integral_nonneg fun _ => (exp_pos _).le
  have a3 := (abs_le.1 a1).1
  have b3 := (abs_le.1 b1).2
  have e1 := Zs_eq (l := 2 * a) β (s := 1) (by norm_num) ha (2 * a)
  have e2 := Zs_eq (l := 2 * a) β (s := 1) (by norm_num) (show 1 ≤ 2 * a by omega) (2 * a)
  rw [one_mul] at e1 e2
  obtain ⟨p1, p2⟩ := hp
  rw [le_div_iff₀ (pow_pos p1 2)] at p2
  set X₁ := wS β ^ N * Zs (2 * a) β 1 a (2 * a) with hX₁
  set X₂ := wS β ^ (N * 2) * Zs (2 * a) β 1 (2 * a) (2 * a) with hX₂
  have x1 : (1 - 11 / 1000) * L / 2 ≤ X₁ := by
    have : 0 ≤ wS β ^ N * Z1 (2 * a) β a (2 * a) := mul_nonneg hw.le z1'
    have : X₁ = (wS β ^ N * Z0 (2 * a) β a (2 * a) + wS β ^ N * Z1 (2 * a) β a (2 * a)) / 2 := by rw [hX₁, e1]; ring
    linarith
  have x2 : X₂ ≤ (1 + 13 / 1000) * (P * L ^ 2 / 2) / 2 := by
    have : X₂ = (wS β ^ (N * 2) * Z0 (2 * a) β (2 * a) (2 * a) + wS β ^ (N * 2) * Z1 (2 * a) β (2 * a) (2 * a)) / 2 := by rw [hX₂, e2]; ring
    linarith
  have x3 : (1 - 1 / 160) * X₁ ^ 2 ≤ X₂ := by
    have e : X₁ ^ 2 = wS β ^ (N * 2) * Zs (2 * a) β 1 a (2 * a) ^ 2 := by rw [hX₁, mul_pow, ← pow_mul]
    rw [e, hX₂]
    have := mul_le_mul_of_nonneg_left p2 (show 0 ≤ wS β ^ (N * 2) by rw [pow_mul]; positivity)
    linarith
  have x4 : ((1 - 11 / 1000) * L / 2) ^ 2 ≤ X₁ ^ 2 := pow_le_pow_left₀ (by positivity) x1 2
  have x5 : P * L ^ 2 ≤ 5 / 8 * L ^ 2 := mul_le_mul_of_nonneg_right hP (sq_nonneg L)
  have x6 : 0 < L ^ 2 := pow_pos L1 2
  have x7 : ((1 - 11 / 1000) * L / 2) ^ 2 = (1 - 11 / 1000) ^ 2 / 4 * L ^ 2 := by ring
  rw [x7] at x4
  linarith

/-- **The step is empty where the waves are free**: for `fall b β ≥ K a³³`. -/
theorem run_empty : ∃ K : ℝ, 1 ≤ K ∧ ∀ (b β : ℝ) (a : ℕ), 1 ≤ a → K * (a : ℝ) ^ 33 ≤ fall b β → Good (fall b β) a → Good β (2 * a) := by
  obtain ⟨K, hK, h⟩ := never_good
  exact ⟨K, hK, fun b β a ha hβ hg => absurd hg.pass (h a ha _ hβ)⟩

/-! ## Strong coupling: the start -/

/-- **One length serves every coupling up to `β₁`**, when each of them has a small box. -/
theorem start_uniform {β₁ : ℝ} (hs : ∀ β, 0 ≤ β → β ≤ β₁ → SmallBox 2 β) : ∃ A₀ : ℕ, ∀ β, 0 ≤ β → β ≤ β₁ → ∃ a, 2 ≤ a ∧ a ≤ A₀ ∧ Good β a := by
  have key : ∃ A₀ : ℕ, ∀ β ∈ Set.Icc (0 : ℝ) β₁, 0 ≤ β → ∃ a, 2 ≤ a ∧ a ≤ A₀ ∧ Good β a := by
    refine isCompact_Icc.induction_on (p := fun S => ∃ A₀ : ℕ, ∀ β ∈ S, 0 ≤ β → ∃ a, 2 ≤ a ∧ a ≤ A₀ ∧ Good β a) ⟨0, fun β h => absurd h (Set.notMem_empty β)⟩ ?_ ?_ ?_
    · rintro S T hST ⟨A, hA⟩
      exact ⟨A, fun β hβ => hA β (hST hβ)⟩
    · rintro S T ⟨A, hA⟩ ⟨A', hA'⟩
      refine ⟨max A A', fun β hβ h0 => ?_⟩
      rcases hβ with hβ | hβ
      · obtain ⟨a, h1, h2, h3⟩ := hA β hβ h0
        exact ⟨a, h1, h2.trans (le_max_left _ _), h3⟩
      · obtain ⟨a, h1, h2, h3⟩ := hA' β hβ h0
        exact ⟨a, h1, h2.trans (le_max_right _ _), h3⟩
    · intro β₀ hβ₀
      obtain ⟨a, ha, h1⟩ := good_of_small hβ₀.1 (hs β₀ hβ₀.1 hβ₀.2)
      have ho : IsOpen {β : ℝ | boxDefect 2 β a < 1 / 900} := isOpen_lt (RH.WeakCoupling.continuous_boxDefect 2 a) continuous_const
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h1), a, fun β hβ h0 => ⟨a, ha, le_rfl, good_of_box h0 ha (le_of_lt hβ)⟩⟩
  obtain ⟨A₀, h⟩ := key
  exact ⟨A₀, fun β h0 h1 => h β ⟨h0, h1⟩ h0⟩

/-- Up to `2/5` every coupling has a small box. -/
theorem start_two_fifths : ∀ β : ℝ, 0 ≤ β → β ≤ 2 / 5 → SmallBox 2 β := fun _ h0 h1 => RH.YMLight.smallBox_two_fifths h0 h1

/-! ## What the step gives -/

/-- **A good length at every coupling**, at most `C 2^{β/b}`. -/
theorem run_reach {b β₁ : ℝ} (hb : 0 < b) (h1 : 1 / 8 ≤ β₁) (hs : ∀ β, 0 ≤ β → β ≤ β₁ → SmallBox 2 β) (h : RunStep b β₁) : ∃ C : ℝ, 0 < C ∧ ∀ β, 0 < β → ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ C * 2 ^ (β / b) ∧ Good β a := by
  obtain ⟨A₀, hA⟩ := start_uniform hs
  refine ⟨(A₀ + 1) * (1 + 16 * b), by positivity, fun β hβ => ?_⟩
  have h8 : 0 < β₁ := by linarith
  obtain ⟨k, β', h0, h2, h3, h4⟩ := chain (P := Good) (r := fall b) (φ := width b) (δ := min b (β₁ / 2)) (β₁ := β₁) (lt_min hb (by linarith)) (fun β hβ => fall_drop hβ h8)
    (fun β hβ => fall_pos hβ) (one_le_width hb) (fun β _ hβ => width_fall hb (h1.trans hβ.le)) h hβ
  obtain ⟨a, ha, ha0, hg⟩ := hA β' h0.le h2
  refine ⟨2 ^ k * a, ha.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, h4 a ha hg⟩
  have h5 := h3.trans (width_le hb hβ)
  have h6 : (a : ℝ) ≤ A₀ + 1 := by have : (a : ℝ) ≤ A₀ := by exact_mod_cast ha0
                                   linarith
  push_cast
  calc (2 : ℝ) ^ k * a ≤ ((1 + 16 * b) * 2 ^ (β / b)) * (A₀ + 1) := mul_le_mul h5 h6 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- Every coupling has a small box, from the step at any rate. -/
theorem run_small {b : ℝ} (hb : 0 < b) (h : RunStep b (2 / 5)) {β : ℝ} (hβ : 0 ≤ β) : SmallBox 2 β := by
  rcases hβ.eq_or_lt with rfl | h0
  · exact start_two_fifths 0 le_rfl (by norm_num)
  · obtain ⟨C, -, hC⟩ := run_reach hb (by norm_num) start_two_fifths h
    obtain ⟨a, ha, -, hg⟩ := hC β h0
    exact (good_iff_small hβ).1 ⟨a, ha, hg⟩

/-- **The gap at every coupling, in every volume**, from the step at any rate `b > 0`, however small. -/
theorem run_gap {b : ℝ} (hb : 0 < b) (h : RunStep b (2 / 5)) {β : ℝ} (hβ : 0 ≤ β) : UniformGap 2 β := uniformGap_of_smallBox hβ (run_small hb h hβ)

/-- **The box grows at most like a power of `2^β`**: the tree's `GrowingBox`, for every `c > (log 2)/b`. -/
theorem run_growing {b c β₁ : ℝ} (hb : 0 < b) (h1 : 1 / 8 ≤ β₁) (hs : ∀ β, 0 ≤ β → β ≤ β₁ → SmallBox 2 β) (h : RunStep b β₁) (hc : log 2 / b < c) : RH.YmChainJoins.GrowingBox 2 c := by
  obtain ⟨C, hC, hr⟩ := run_reach hb h1 hs h
  have ht : Tendsto (fun β : ℝ => exp ((c - log 2 / b) * β)) atTop atTop := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  obtain ⟨β₀, h0⟩ := ((ht.eventually (eventually_ge_atTop C)).and (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨h2, h3⟩ := h0 β hβ
  obtain ⟨a, ha, h4, hg⟩ := hr β h3
  refine ⟨a, ha, h4.trans ?_, (box_of_good h3.le ha hg).trans_lt (by norm_num)⟩
  have h5 : (2 : ℝ) ^ (β / b) = exp (log 2 / b * β) := by rw [rpow_def_of_pos two_pos]; congr 1; ring
  rw [h5]
  calc C * exp (log 2 / b * β) ≤ exp ((c - log 2 / b) * β) * exp (log 2 / b * β) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = exp (c * β) := by rw [← exp_add]; congr 1; ring

/-- **One box of bounded physical size**, for a spacing that falls by half at each amount `b`. -/
theorem run_physical {b β₁ : ℝ} (hb : 0 < b) (h1 : 1 / 8 ≤ β₁) (hs : ∀ β, 0 ≤ β → β ≤ β₁ → SmallBox 2 β) (h : RunStep b β₁) {ε : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁) (hε : ∀ᶠ β in atTop, ε β ≤ C₁ * 2 ^ (-(β / b))) : RH.YmChainJoins.PhysicalBox 2 atTop id ε := by
  obtain ⟨C, hC, hr⟩ := run_reach hb h1 hs h
  refine ⟨C₁ * C, 3 / 800, by positivity, by norm_num, by norm_num, ?_⟩
  filter_upwards [hε, eventually_gt_atTop 0] with β h5 h2
  obtain ⟨a, ha, h3, hg⟩ := hr β h2
  refine ⟨a, ha, ?_, box_of_good h2.le ha hg⟩
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  calc ε β * a ≤ C₁ * 2 ^ (-(β / b)) * a := mul_le_mul_of_nonneg_right h5 ha0
    _ ≤ C₁ * 2 ^ (-(β / b)) * (C * 2 ^ (β / b)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C₁ * C * (2 ^ (-(β / b)) * 2 ^ (β / b)) := by ring
    _ = C₁ * C := by rw [← rpow_add two_pos, neg_add_cancel, rpow_zero, mul_one]

/-- **The gap in the units of the continuum from one step.** -/
theorem run_continuum {b β₁ : ℝ} (hb : 0 < b) (h1 : 1 / 8 ≤ β₁) (hs : ∀ β, 0 ≤ β → β ≤ β₁ → SmallBox 2 β) (h : RunStep b β₁) {ε : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁) (hε0 : ∀ᶠ β in atTop, 0 < ε β) (hε : ∀ᶠ β in atTop, ε β ≤ C₁ * 2 ^ (-(β / b)))
    {side : ℝ → YM.Lattice.Side} (hside : Tendsto (fun β => ε β * ((side β : ℕ) : ℝ)) atTop atTop) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ β in atTop, RH.YmChainJoins.SliceRatio (YangMills.SpecialUnitary.suGauge 1) β (side β) (exp (-(Δ * ε β))) := by
  obtain ⟨Δ, hΔ, h2, -⟩ := RH.YmChainJoins.gap_of_physicalBox (n := 1) (eventually_ge_atTop 0) hε0 hside (run_physical hb h1 hs h hC₁ hε)
  exact ⟨Δ, hΔ, h2⟩

/-- **The step at any small rate through the crossover, and at the rate `b` from some `β₁` on**: one gap in the units of the continuum, for a spacing that falls by half at each amount `b`. -/
theorem run_two {b b' β₁ : ℝ} (hb : 0 < b) (hb' : 0 < b') (h1 : 1 / 8 ≤ β₁) (h' : RunStep b' (2 / 5)) (h : RunStep b β₁) {ε : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁) (hε0 : ∀ᶠ β in atTop, 0 < ε β)
    (hε : ∀ᶠ β in atTop, ε β ≤ C₁ * 2 ^ (-(β / b))) {side : ℝ → YM.Lattice.Side} (hside : Tendsto (fun β => ε β * ((side β : ℕ) : ℝ)) atTop atTop) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ β in atTop, RH.YmChainJoins.SliceRatio (YangMills.SpecialUnitary.suGauge 1) β (side β) (exp (-(Δ * ε β))) :=
  run_continuum hb h1 (fun β h0 _ => run_small hb' h' h0) h hC₁ hε0 hε hside

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.never_good
#print axioms RH.TwistedTorus.start_uniform
#print axioms RH.TwistedTorus.run_reach
#print axioms RH.TwistedTorus.run_gap
#print axioms RH.TwistedTorus.run_growing
#print axioms RH.TwistedTorus.run_continuum
#print axioms RH.TwistedTorus.run_two
