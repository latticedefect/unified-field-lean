import Vendor.Whole.Dec29.YMLight.WilsonChain

/-!
# The passage compression as a matched Wilson chain, and why its fall must run (light layer)

Tom, 2026-12-29: "The compression. Attack the passage compression, P_β(ℓs) ≤ P_P(s) + η, the matching from bare β to P".

**The compression is the weak-coupling half of the Wilson chain.** A chain of doublings from the passage coupling `P` up to the bare coupling
`β`, each step taking a good box at one coupling to a good box twice as large at the next (`ChainTo`), carries a good box `s` at `P` to a good box
`2^k s` at `β`. So `P_β(2^k s) ≤ 3/800 ≤ P_P(s) + 3/800`: the compression with the block `2^k` and `η = 3/800` (**`compression_of_chain`**,
**`compression_of_matchedAt`**). What it adds to the chain is one condition, that the block stays a bounded physical length, `a · 2^k ≤ λ`.
* **`MatchedChain P λ T`** (open): along the family, a chain from some coupling `β₀ ∈ (0, P]` up to the bare coupling with `a · 2^k ≤ λ`. Its
  couplings are free, not tied to one rate.
* **`good_uniform_below`**: TwistedTorus's step on the window `(2/5, P]` gives good boxes of one bounded side at every coupling in `(0, P]`.
* **`physicalBox_of_matched`**, **`physical_gap_of_matched`**: the window and a matched chain above give a box of bounded physical size and a gap
  for `SU(2)`. The whole descent is one Wilson chain from `2/5` to `β`: any rate on the window, matched to the spacing above `P`.

**Why the fall must run.** At weak coupling the spacing of a family that follows the running coupling is `a(β) ∝ β^p e^{−γβ}`. For `SU(2)` the
one-loop rate is `γ = 1/(8b₀) = 3π²/11` (**`oneLoop_rate_su2`**) and the two-loop exponent is `p = b₁/(2b₀²) = 51/121` (**`twoLoop_exponent_su2`**),
with `b₀ = 11N/(48π²)`, `b₁ = 34N²/(3(16π²)²)` at `N = 2`. A chain at a fixed rate `b`, each step lowering the coupling by at most `b`, needs at
least `(β − P)/b` doublings.
* **`fixed_rate_unbounded`**: if `γb ≤ log 2` and `p > 0`, then `A β^p e^{−γβ} · 2^k` exceeds every bound at large `β`.
  **`not_matched_fixed_rate`**: on a family whose spacing is at least `A β^p e^{−γβ}`, no fixed-rate chain with `b ≤ log 2/γ = 11 log 2/(3π²) =
  0.2575` stays matched. **`not_matched_oneLoop`**: the `SU(2)` numbers.
* The other side is physics, not Lean. A rate `b > log 2/γ` lowers the coupling faster than the correlation length doubles. Its step compares
  a box at `β − b` with one twice as large at `β`, which is smaller in correlation lengths, and it fails at weak coupling for boxes at the edge.
  So at a fixed rate the step is either false or unmatched. The fall has to run with the coupling: `b(β) = log 2/(γ − p/β)` keeps
  `a · 2^k` bounded to the order that matters, the two-loop running.
  TwistedTorus's `run_continuum`, which asks the spacing `≤ C 2^{−β/b}` at a fixed `b`, meets the same choice.

**What it teaches.** Below the passage the coupling map of the Wilson chain was free and nothing failed. Above it, the map is forced again, by the
spacing: the doublings must keep pace with the running coupling to two loops. A fixed rate gives either a box that grows in physical units, slower
than the running, or a step that compares boxes shrinking in correlation lengths, faster than the running. That pacing is exactly what Alpöge and
Sussman's renormalisation group supplies, a running `x(β)` carried by their expansion. Read through it, the compression asks their blocked theory at
the passage to be Wilson's theory at `P` up to `η`: the junction of `Junction.lean`, the free energy over Wilson's superadditive in the period.

**What is not trivial and what is.** `compression_of_chain` is the chain read at its two ends; `good_uniform_below` is `good_at_passage` with the
start fixed once; `fixed_rate_unbounded` is a limit; the constants are arithmetic. `MatchedChain` is open, and with a running fall it is the passage.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YMLight

open Real Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.OneTorusChain RH.YmChainJoins

/-! ## The running coupling of SU(2) -/

/-- **The one-loop rate of `SU(2)`**: `1/(8 b₀) = 3π²/11`, `b₀ = 11·2/(48π²)`. -/
theorem oneLoop_rate_su2 : 1 / (8 * (11 * 2 / (48 * π ^ 2))) = 3 * π ^ 2 / 11 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The two-loop exponent of `SU(2)`**: `b₁/(2b₀²) = 51/121`, `b₁ = 34·2²/(3(16π²)²)`. -/
theorem twoLoop_exponent_su2 : (34 * 2 ^ 2 / (3 * (16 * π ^ 2) ^ 2)) / (2 * (11 * 2 / (48 * π ^ 2)) ^ 2) = 51 / 121 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ## Chains above the passage -/

/-- **A Wilson chain of `k` doublings from `β₀` up to `β`**: a good box at `β₀` gives a good box `2^k` times as large at `β`. -/
def ChainTo (β₀ β : ℝ) (k : ℕ) : Prop :=
  ∀ a, 2 ≤ a → RH.TwistedTorus.Good β₀ a → RH.TwistedTorus.Good β (2 ^ k * a)

/-- An explicit chain of couplings gives one. -/
theorem chainTo_of_steps (βs : ℕ → ℝ) (k : ℕ)
    (h : ∀ i < k, ∀ a, 2 ≤ a → RH.TwistedTorus.Good (βs i) a → RH.TwistedTorus.Good (βs (i + 1)) (2 * a)) :
    ChainTo (βs 0) (βs k) k := by
  intro a ha hg
  have key : ∀ j ≤ k, RH.TwistedTorus.Good (βs j) (2 ^ j * a) := by
    intro j
    induction j with
    | zero => intro _; simpa using hg
    | succ j ih =>
      intro hj
      have h2 : 2 ≤ 2 ^ j * a := ha.trans (Nat.le_mul_of_pos_left _ (by positivity))
      have := h j (by omega) (2 ^ j * a) h2 (ih (by omega))
      rwa [show 2 * (2 ^ j * a) = 2 ^ (j + 1) * a by ring] at this
  exact key k le_rfl

/-- **The compression from a chain**: `P_β(2^k s) ≤ P_P(s) + 3/800` for a good box `s` at `P`. -/
theorem compression_of_chain {P β : ℝ} {k : ℕ} (hP : 0 ≤ P) (hβ : 0 ≤ β) (h : ChainTo P β k) {s : ℕ} (hs : 2 ≤ s)
    (hg : RH.TwistedTorus.Good P s) : boxDefect 2 β (2 ^ k * s) ≤ boxDefect 2 P s + 3 / 800 := by
  have h2 : 2 ≤ 2 ^ k * s := hs.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := RH.TwistedTorus.box_of_good hβ h2 (h s hs hg)
  linarith [zero_le_boxDefect hP hs]

/-- **A matched chain from the passage coupling**, along the family: eventually a chain from `P` up to the bare coupling with `a · 2^k ≤ λ`. -/
def MatchedChainAt (P lam : ℝ) (T : Tori) : Prop :=
  ∀ᶠ x in T.l, ∃ k : ℕ, T.a x * 2 ^ k ≤ lam ∧ ChainTo P (T.β x) k

/-- **The passage compression from a matched chain at `P`**, at every good box `s` at `P`, with `η = 3/800`. -/
theorem compression_of_matchedAt {P lam : ℝ} {T : Tori} (hP : 0 ≤ P) (h : MatchedChainAt P lam T) {s : ℕ} (hs : 2 ≤ s)
    (hg : RH.TwistedTorus.Good P s) : PassageCompressionAt P lam (3 / 800) s T := by
  filter_upwards [h] with x ⟨k, hk, hc⟩
  refine ⟨2 ^ k, by positivity, by push_cast; exact hk, ?_⟩
  exact compression_of_chain hP (T.β_nonneg x) hc hs hg

/-- **A matched chain**, along the family: eventually a chain from some `β₀ ∈ (0, P]` up to the bare coupling with `a · 2^k ≤ λ`. -/
def MatchedChain (P lam : ℝ) (T : Tori) : Prop :=
  ∀ᶠ x in T.l, ∃ (k : ℕ) (β₀ : ℝ), 0 < β₀ ∧ β₀ ≤ P ∧ T.a x * 2 ^ k ≤ lam ∧ ChainTo β₀ (T.β x) k

theorem matchedChain_of_at {P lam : ℝ} {T : Tori} (hP : 0 < P) (h : MatchedChainAt P lam T) : MatchedChain P lam T := by
  filter_upwards [h] with x ⟨k, hk, hc⟩
  exact ⟨k, P, hP, le_rfl, hk, hc⟩

/-- **Good boxes of one bounded side at every coupling up to the passage**, from TwistedTorus's step on the window. -/
theorem good_uniform_below {b P : ℝ} (hb : 0 < b) (h : RunStepUpTo b P) :
    ∃ M : ℝ, 0 < M ∧ ∀ β₀, 0 < β₀ → β₀ ≤ P → ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ M ∧ RH.TwistedTorus.Good β₀ a := by
  obtain ⟨A₀, hA⟩ := RH.TwistedTorus.start_uniform RH.TwistedTorus.start_two_fifths
  refine ⟨A₀ * ((1 + 16 * b) * 2 ^ (max P 1 / b)) + 1, by positivity, fun β₀ h0 hβ₀ => ?_⟩
  set Q : ℝ → ℕ → Prop := fun β a => β ≤ β₀ → RH.TwistedTorus.Good β a with hQ
  have hstep : ∀ β, 2 / 5 < β → ∀ a, 2 ≤ a → Q (RH.TwistedTorus.fall b β) a → Q β (2 * a) := fun β h1 a ha hq hββ =>
    h β h1 (hββ.trans hβ₀) a ha (hq ((fall_le hb.le (by linarith)).trans hββ))
  obtain ⟨k, β', h0', h2, h3, h4⟩ := RH.TwistedTorus.chain (P := Q) (r := RH.TwistedTorus.fall b) (φ := RH.TwistedTorus.width b)
    (δ := min b ((2 / 5 : ℝ) / 2)) (β₁ := 2 / 5) (lt_min hb (by norm_num))
    (fun β hβ => RH.TwistedTorus.fall_drop hβ (by norm_num)) (fun β hβ => RH.TwistedTorus.fall_pos hβ)
    (RH.TwistedTorus.one_le_width hb) (fun β _ hβ => RH.TwistedTorus.width_fall hb (by linarith)) hstep h0
  obtain ⟨a, ha, haA, hg⟩ := hA β' h0'.le h2
  refine ⟨2 ^ k * a, ha.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, h4 a ha (fun _ => hg) le_rfl⟩
  have h5 := h3.trans (RH.TwistedTorus.width_le hb h0)
  have h6 : (a : ℝ) ≤ A₀ := by exact_mod_cast haA
  have h7 : (2 : ℝ) ^ (β₀ / b) ≤ 2 ^ (max P 1 / b) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (hβ₀.trans (le_max_left _ _)) hb.le)
  push_cast
  calc (2 : ℝ) ^ k * a ≤ ((1 + 16 * b) * 2 ^ (max P 1 / b)) * A₀ :=
        mul_le_mul (h5.trans (mul_le_mul_of_nonneg_left h7 (by positivity))) h6 (Nat.cast_nonneg _) (by positivity)
    _ ≤ _ := by linarith

/-- **The window and a matched chain above put one box of bounded physical size on the family.** -/
theorem physicalBox_of_matched {b P lam : ℝ} {T : Tori} (hb : 0 < b) (hlam : 0 < lam) (hw : RunStepUpTo b P)
    (hm : MatchedChain P lam T) : PhysicalBox 2 T.l T.β T.a := by
  obtain ⟨M, hM, hgood⟩ := good_uniform_below hb hw
  refine ⟨lam * M, 3 / 800, by positivity, by norm_num, by norm_num, ?_⟩
  filter_upwards [hm] with x ⟨k, β₀, h0, hβ₀, hk, hc⟩
  obtain ⟨a, ha, haM, hg⟩ := hgood β₀ h0 hβ₀
  have h2 : 2 ≤ 2 ^ k * a := ha.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨2 ^ k * a, h2, ?_, RH.TwistedTorus.box_of_good (T.β_nonneg x) h2 (hc a ha hg)⟩
  have e : T.a x * ((2 ^ k * a : ℕ) : ℝ) = (T.a x * 2 ^ k) * a := by push_cast; ring
  rw [e]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  calc T.a x * 2 ^ k * a ≤ lam * a := mul_le_mul_of_nonneg_right hk ha0
    _ ≤ lam * M := mul_le_mul_of_nonneg_left haM hlam.le

/-- **A gap in physical units for `SU(2)`** from one Wilson chain: any rate on the window `(2/5, P]`, matched to the spacing above `P`. -/
theorem physical_gap_of_matched {b P lam : ℝ} {T : Tori} (hb : 0 < b) (hlam : 0 < lam) (hw : RunStepUpTo b P)
    (hm : MatchedChain P lam T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer 2 (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) :=
  gap_of_far (far_of_physicalBox (physicalBox_of_matched hb hlam hw hm))

/-! ## A fixed rate cannot follow two-loop running -/

/-- **A fixed rate at or below the one-loop rate cannot keep the block bounded under two-loop spacing**: with `γb ≤ log 2` and `p > 0`,
`A β^p e^{−γβ} · 2^k` exceeds every bound at large `β`, for every `k ≥ (β − P)/b`. -/
theorem fixed_rate_unbounded {A p b γ : ℝ} (hA : 0 < A) (hp : 0 < p) (hb : 0 < b) (hγ : γ * b ≤ log 2) (P M : ℝ) :
    ∀ᶠ β in atTop, ∀ k : ℕ, (β - P) / b ≤ k → M < A * β ^ p * Real.exp (-(γ * β)) * 2 ^ k := by
  set c := Real.exp (-(log 2 * P / b)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have ht : Tendsto (fun β : ℝ => A * c * β ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).const_mul_atTop (mul_pos hA hc0)
  filter_upwards [ht.eventually (eventually_gt_atTop M), eventually_ge_atTop (0 : ℝ)] with β hM hβ k hk
  have h1 : (2 : ℝ) ^ ((β - P) / b) ≤ 2 ^ k := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) hk
  have h2 : (2 : ℝ) ^ ((β - P) / b) = Real.exp (log 2 * ((β - P) / b)) := by rw [rpow_def_of_pos two_pos]
  have h3 : c ≤ Real.exp (-(γ * β)) * 2 ^ ((β - P) / b) := by
    rw [h2, ← Real.exp_add, hc]
    refine Real.exp_le_exp.2 ?_
    have hlb : γ * β ≤ log 2 * β / b := by
      rw [le_div_iff₀ hb]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have : log 2 * ((β - P) / b) = log 2 * β / b - log 2 * P / b := by ring
    linarith
  have hpow : 0 ≤ β ^ p := Real.rpow_nonneg hβ p
  calc M < A * c * β ^ p := hM
    _ = A * β ^ p * c := by ring
    _ ≤ A * β ^ p * (Real.exp (-(γ * β)) * 2 ^ ((β - P) / b)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ A * β ^ p * (Real.exp (-(γ * β)) * 2 ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (by positivity)
    _ = A * β ^ p * Real.exp (-(γ * β)) * 2 ^ k := by ring

/-- **No fixed-rate chain stays matched** on a family whose coupling grows and whose spacing is at least `A β^p e^{−γβ}`, when `γb ≤ log 2`
and `p > 0`. -/
theorem not_matched_fixed_rate {A p b γ P lam : ℝ} {T : Tori} [T.l.NeBot] (hA : 0 < A) (hp : 0 < p) (hb : 0 < b) (hγ : γ * b ≤ log 2)
    (hβ : Tendsto T.β T.l atTop) (ha : ∀ᶠ x in T.l, A * T.β x ^ p * Real.exp (-(γ * T.β x)) ≤ T.a x) :
    ¬ ∀ᶠ x in T.l, ∃ k : ℕ, (T.β x - P) / b ≤ k ∧ T.a x * 2 ^ k ≤ lam := by
  intro h
  have hu := hβ.eventually (fixed_rate_unbounded hA hp hb hγ P lam)
  obtain ⟨x, hx1, hx2, ⟨k, hk, hkl⟩⟩ := (hu.and (ha.and h)).exists
  have h1 := hx1 k hk
  have h2 : A * T.β x ^ p * Real.exp (-(γ * T.β x)) * 2 ^ k ≤ T.a x * 2 ^ k := mul_le_mul_of_nonneg_right hx2 (by positivity)
  linarith

/-- **The SU(2) numbers**: under two-loop spacing `A β^{51/121} e^{−(3π²/11)β}`, no chain at a fixed rate `b ≤ 11 log 2/(3π²)` stays matched. -/
theorem not_matched_oneLoop {A b P lam : ℝ} {T : Tori} [T.l.NeBot] (hA : 0 < A) (hb : 0 < b) (hb1 : b ≤ 11 * log 2 / (3 * π ^ 2))
    (hβ : Tendsto T.β T.l atTop)
    (ha : ∀ᶠ x in T.l, A * T.β x ^ ((51 : ℝ) / 121) * Real.exp (-(3 * π ^ 2 / 11 * T.β x)) ≤ T.a x) :
    ¬ ∀ᶠ x in T.l, ∃ k : ℕ, (T.β x - P) / b ≤ k ∧ T.a x * 2 ^ k ≤ lam := by
  refine not_matched_fixed_rate hA (by norm_num) hb ?_ hβ ha
  have hπ : 0 < π ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 3 * π ^ 2 / 11)
  calc 3 * π ^ 2 / 11 * b ≤ 3 * π ^ 2 / 11 * (11 * log 2 / (3 * π ^ 2)) := this
    _ = log 2 := by field_simp

end RH.YMLight
