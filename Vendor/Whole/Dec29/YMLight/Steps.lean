import Vendor.Whole.Dec29.YMLight.Junction

/-!
# The steps at the passage coupling: where the heat of a Migdal–Kadanoff step can be additive in time (light layer)

Tom, 2026-12-29: "Steps at P. Attack WilsonDescent at one coupling through purer_iff: the heat of each step at most additive in time".

`WilsonDescent P` (`Junction.lean`) asks SameTable's `Purer` at every one of the `descentSteps P` Migdal–Kadanoff steps from Wilson's weight at
`P`, down to the flat end `K ≤ 2⁻²¹`. By `purer_iff` a step is `Purer` exactly when the heat bond moving gives up is at most additive in the
period, `loss(2L₀) ≤ 2 loss(L₀)`. Equivalently, the true theory of the weight on the big table is no more impure than the true theory of the
blocked weight on the small one.

**At strong coupling the step fails, and the descent's tail is there.** The true box defect of a weight whose fundamental character coefficient
is `a` is, to leading order, `6(2L₀)³ a^{4L₀}`: tubes of four plaquettes per unit of time, winding once round the period. One Migdal–Kadanoff step
sends a small `a` to `256 a⁴`: bond moving multiplies it by four, the two convolutions raise it to the fourth power (ym_gap's laboratory,
`scratch_mkflow`: near Haar the correction is exactly `log 256`). So on the big table the defect falls like `(a⁴)^{2L₀}`, on the small table like
`((256a⁴)⁴)^{L₀}`. The second is faster exactly when `a < 1/16` (**`mk_outruns_iff`**). A faster coarse fall means `Purer` fails at every large box
(**`not_purer_of_rates`**, **`not_purer_strong`**), and ym_gap's purity step `PurityStep` fails with every constant `C`
(**`not_purityStep_of_rates`**). In masses: a blocking step must not raise the mass in physical units, `m_c ≤ 2 m_f`, and below `a = 1/16`
Migdal–Kadanoff's coarse mass `4m − log 256` exceeds the true `2m`. At the box `L₀ = 2` the leading terms give the threshold
`a ≥ 8^{1/16}/16 = 0.071`.

The flat end `K ≤ 2⁻²¹` of `descent_flat` has `a ≲ 2⁻²³` (Wilson's weight at curvature `K` has `a = I₂(K)/I₁(K) ≈ K/4`). From `a = 1/16` the
flow `a ↦ 256a⁴` reaches `10⁻⁶` in two steps, so the last steps of `WilsonDescent` are below the line, and so are those of
SameTable's `condenses_at_entry` (end `Near e₀`, `a ≈ 2⁻²⁰`), of `PassageDescent`, and, at leading order, of `MKPurity` (end `Entered`, `a < 1/56`) at about 62% of couplings: those whose flow lands in `[1/56, 1/16)`. **As stated, `WilsonDescent P` is false for every `P`**: the strong-coupling expansion converges there, and its leading tubes decide.
That is physics, not a Lean theorem. In Lean are the rates form and the crossover.

**Above the line the step is consistent.** At weak coupling Migdal–Kadanoff lowers `β` by `1/4` per doubling against asymptotic freedom's `0.2575`
(the count `4β` against `2.69β/log 2 = 3.88β`). Its blocked weight is a little weaker-coupled than the true blocked theory, so its mass is smaller
and its defect larger: `Purer` has the right sign, with a 3% margin. For `1/16 ≤ a ≤ 256^{−1/3}` the exponents agree with `Purer`
(`256a⁴ ≥ a²`).

**The repair: stop before the collapse.**
* **`chain_to`**: SameTable's `chain` with any end box `L`: `Purer` at the `j` steps at the boxes `2^{j−1−i} L` gives
  `defB ω (2^j L) ≤ defB (mkIter j ω) L`.
* **`WilsonStop P j L`**: `Purer` at the first `j` steps from Wilson's weight at `P`, with the end box `L` free, and the stopped weight's box
  `defB (mkIter j ω) L ≤ 1/100`. **`box_of_stop`**: `P_P(2^j L) ≤ 1/100`; **`uniformGap_of_stop`**: the uniform gap at `P`.
  **`stop_of_wilsonDescent`**: the old form is the case `j = descentSteps P`, `L = 2`.
* **`PassageCompressionAt P λ η s T`**, **`physicalBox_of_stop`**, **`physical_gap_of_stop`**: with the compression to the box `s = 2^j L`, a
  gap in physical units for SU(2).

Take `j` the first step with `a_j < 1/16`. Then every step before it starts at `a ≥ 1/16`, where `Purer` is consistent, and the stopped weight has
`1/256 ≤ a_j < 1/16`, influence about `4a_j < 1/4`. The end input is then a strong-coupling statement about one fixed weight: its box at a large side
is pure. The tree proves that for influence `τ < 1/14` (`RH.BoxPurity.defW_le_of_infl`, a defect `κ(n + 1)³/s^{n+1}`), and asks it here up to
`1/4`; for Wilson's weight the uniform gap is proved up to `β = 2/5`, `a ≈ 0.1` (`RH.PatchGap.uniformGap_two_fifths`).

**What it teaches.** The Migdal–Kadanoff comparison has a window. Above `a = 1/16` the flow is slower than the true theory and the step has the
right sign. Below, it collapses doubly exponentially while a 4D blocking only doubles the mass, so the big table is the more impure. The chain
from the passage has to hand over to a strong-coupling bound at the crossover, not run to Haar. The four tests:
1. *U(1).* Its flow at weak coupling is marginal, Migdal–Kadanoff's as well as the true one, so the descent never reaches the line and there is
   no stop.
2. *`L = e^{cβ}`.* The steps above the line are the descent from the passage, a fixed number.
3. *Many flavours.* No asymptotic freedom, no descent.
4. *A first-order line.* Inside the window it puts two vacua on one table, and `Purer` fails at that step.

**What is not trivial and what is.** `chain_to` is SameTable's induction. `not_purer_of_rates` and `not_purityStep_of_rates` are a limit, an
exponential beating a constant. `mk_outruns_iff` is arithmetic: `(256a⁴)⁴ = (16a)⁸ (a⁴)²`. The rate hypotheses are the leading strong-coupling
tubes, named, not proved. The assembly is the box chain. Open: `Purer` at the steps above the line, the end box of the stopped weight, and the
compression.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YMLight

open Real Filter Topology StatementsV3 RH.HurwitzGauge RH.TransferOperator RH.OneBox RH.OneTorusChain RH.OwnTorus RH.YmChainJoins
open RH.WeakCoupling RH.CurvatureBite RH.SameTable

/-- **The chain with any end box**: `Purer` at the `K` steps at the boxes `2^{K−1−i} L` carries the defect of the end down to the box `2^j L`. -/
theorem chain_to (ω₀ : PlaqWeight 2) (K L : ℕ) (h : ∀ i < K, Purer (mkIter i ω₀) (2 ^ (K - 1 - i) * L)) :
    ∀ j ≤ K, defB (mkIter (K - j) ω₀) (2 ^ j * L) ≤ defB (mkIter K ω₀) L := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hi := h (K - (j + 1)) (by omega)
    have e1 : K - 1 - (K - (j + 1)) = j := by omega
    have e2 : K - (j + 1) + 1 = K - j := by omega
    unfold Purer at hi
    rw [e1, ← mkIter_succ, e2] at hi
    calc defB (mkIter (K - (j + 1)) ω₀) (2 ^ (j + 1) * L) = defB (mkIter (K - (j + 1)) ω₀) (2 * (2 ^ j * L)) := by
          congr 1; ring
      _ ≤ defB (mkIter (K - j) ω₀) (2 ^ j * L) := hi
      _ ≤ _ := ih (by omega)

/-! ## The step against the rates of the two tables -/

/-- **A coarse table that falls faster than the fine one is not `Purer`**: if the big table's defect is at least `A (r²)^L` and the small table's
at most `B L³ ρ^L`, with `ρ < r²`, then `Purer ω L` fails at every large `L`. -/
theorem not_purer_of_rates {ω : PlaqWeight 2} {A B r ρ : ℝ} (hA : 0 < A) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ : ρ < r ^ 2) {L₁ : ℕ}
    (hfine : ∀ L, L₁ ≤ L → A * (r ^ 2) ^ L ≤ defB ω (2 * L))
    (hcoarse : ∀ L, L₁ ≤ L → defB (mkStep ω) L ≤ B * (L : ℝ) ^ 3 * ρ ^ L) :
    ∀ᶠ L in atTop, ¬ Purer ω L := by
  have hr2 : 0 < r ^ 2 := by positivity
  set q := ρ / r ^ 2 with hq
  have hq0 : 0 ≤ q := div_nonneg hρ0 hr2.le
  have hq1 : q < 1 := (div_lt_one hr2).2 hρ
  have ht : Tendsto (fun L : ℕ => B * ((L : ℝ) ^ 3 * q ^ L)) atTop (𝓝 (B * 0)) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (by rwa [abs_of_nonneg hq0])).const_mul B
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hA), eventually_ge_atTop L₁] with L hL hL1 hp
  have h1 := hfine L hL1
  have h2 := hcoarse L hL1
  unfold Purer at hp
  have hpos : 0 < (r ^ 2) ^ L := pow_pos hr2 L
  have hρL : ρ ^ L = q ^ L * (r ^ 2) ^ L := by rw [hq, div_pow, div_mul_cancel₀ _ hpos.ne']
  have h3 : A * (r ^ 2) ^ L ≤ B * ((L : ℝ) ^ 3 * q ^ L) * (r ^ 2) ^ L := by
    have : B * (L : ℝ) ^ 3 * ρ ^ L = B * ((L : ℝ) ^ 3 * q ^ L) * (r ^ 2) ^ L := by rw [hρL]; ring
    linarith
  have h4 := le_of_mul_le_mul_right h3 hpos
  linarith

/-- **The same for ym_gap's purity step, with any constant**: rates `A (r²)^{m+1}` on the fine box `2m + 2` and `B ρ^{m+1}` on the coarse box
`m + 1`, `ρ < r²`, leave no `C` with `PurityStep ω ω' C n₀`. -/
theorem not_purityStep_of_rates {ω ω' : PlaqWeight 2} {A B r ρ : ℝ} (hA : 0 < A) (hr : 0 < r) (hρ0 : 0 ≤ ρ) (hρ : ρ < r ^ 2)
    {m₁ : ℕ} (hfine : ∀ m, m₁ ≤ m → A * (r ^ 2) ^ (m + 1) ≤ RH.BoxPurity.defW ω (2 * m + 1))
    (hcoarse : ∀ m, m₁ ≤ m → RH.BoxPurity.defW ω' m ≤ B * ρ ^ (m + 1)) {C : ℝ} (hC : 0 ≤ C) (n₀ : ℕ) :
    ¬ RH.BoxPurity.PurityStep ω ω' C n₀ := by
  intro hstep
  have hr2 : 0 < r ^ 2 := by positivity
  set q := ρ / r ^ 2 with hq
  have hq0 : 0 ≤ q := div_nonneg hρ0 hr2.le
  have hq1 : q < 1 := (div_lt_one hr2).2 hρ
  have ht : Tendsto (fun m : ℕ => C * B * q ^ (m + 1)) atTop (𝓝 (C * B * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)).const_mul (C * B)
  rw [mul_zero] at ht
  obtain ⟨m, hm, hm1⟩ := ((ht.eventually (gt_mem_nhds hA)).and (eventually_ge_atTop (max n₀ m₁))).exists
  have h1 := hfine m (le_trans (le_max_right _ _) hm1)
  have h2 := hcoarse m (le_trans (le_max_right _ _) hm1)
  have h3 := hstep m (le_trans (le_max_left _ _) hm1)
  have hpos : 0 < (r ^ 2) ^ (m + 1) := pow_pos hr2 _
  have hρL : ρ ^ (m + 1) = q ^ (m + 1) * (r ^ 2) ^ (m + 1) := by rw [hq, div_pow, div_mul_cancel₀ _ hpos.ne']
  have h4 : A * (r ^ 2) ^ (m + 1) ≤ C * B * q ^ (m + 1) * (r ^ 2) ^ (m + 1) := by
    have h5 : C * RH.BoxPurity.defW ω' m ≤ C * (B * ρ ^ (m + 1)) := mul_le_mul_of_nonneg_left h2 hC
    have : C * (B * ρ ^ (m + 1)) = C * B * q ^ (m + 1) * (r ^ 2) ^ (m + 1) := by rw [hρL]; ring
    linarith
  have h6 := le_of_mul_le_mul_right h4 hpos
  linarith

/-- **The crossover**: one Migdal–Kadanoff step `a ↦ 256a⁴` makes the small table fall faster than the big one, `((256a⁴)⁴)^L` against
`(a⁴)^{2L}`, exactly when `a < 1/16`. -/
theorem mk_outruns_iff {a : ℝ} (ha : 0 < a) : (256 * a ^ 4) ^ 4 < (a ^ 4) ^ 2 ↔ a < 1 / 16 := by
  have e : (256 * a ^ 4) ^ 4 = (16 * a) ^ 8 * (a ^ 4) ^ 2 := by ring
  have h8 : 0 < (a ^ 4) ^ 2 := by positivity
  rw [e]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h16 : 1 ≤ 16 * a := by linarith
    have hp : 1 ≤ (16 * a) ^ 8 := one_le_pow₀ h16
    nlinarith
  · intro h
    have hp : (16 * a) ^ 8 < 1 := pow_lt_one₀ (by positivity) (by linarith) (by norm_num)
    nlinarith

/-- **Below `a = 1/16` the step fails**: with the leading strong-coupling tubes as rates (big table at least `A (a⁴)^{2L}`, small table at most
`B L³ ((256a⁴)⁴)^L`), `Purer ω L` fails at every large box. -/
theorem not_purer_strong {ω : PlaqWeight 2} {a A B : ℝ} (ha : 0 < a) (ha16 : a < 1 / 16) (hA : 0 < A) {L₁ : ℕ}
    (hfine : ∀ L, L₁ ≤ L → A * ((a ^ 4) ^ 2) ^ L ≤ defB ω (2 * L))
    (hcoarse : ∀ L, L₁ ≤ L → defB (mkStep ω) L ≤ B * (L : ℝ) ^ 3 * ((256 * a ^ 4) ^ 4) ^ L) :
    ∀ᶠ L in atTop, ¬ Purer ω L :=
  not_purer_of_rates hA (by positivity : (0 : ℝ) < a ^ 4) (by positivity) ((mk_outruns_iff ha).2 ha16) hfine hcoarse

/-! ## The descent stopped before the collapse -/

/-- **Wilson's descent from `P` stopped after `j` steps** (open): `Purer` at the first `j` Migdal–Kadanoff steps from Wilson's weight at `P`, at the
boxes `2^{j−1−i} L`, and the stopped weight's box `L` with defect at most `1/100`. -/
def WilsonStop (P : ℝ) (hP : 0 ≤ P) (j L : ℕ) : Prop :=
  (∀ i < j, Purer (mkIter i (wilson 2 hP)) (2 ^ (j - 1 - i) * L)) ∧ defB (mkIter j (wilson 2 hP)) L ≤ 1 / 100

/-- **The box at `P` from the stopped descent**: `P_P(2^j L) ≤ 1/100`. -/
theorem box_of_stop {P : ℝ} (hP : 0 ≤ P) {j L : ℕ} (h : WilsonStop P hP j L) : boxDefect 2 P (2 ^ j * L) ≤ 1 / 100 := by
  have hc := chain_to (wilson 2 hP) j L h.1 j le_rfl
  rw [Nat.sub_self, mkIter_zero, defB_wilson] at hc
  exact hc.trans h.2

/-- **The old descent is the stop at the flat end.** -/
theorem stop_of_wilsonDescent {P : ℝ} (hP : 1 ≤ P) (h : WilsonDescent P (zero_le_one.trans hP)) :
    WilsonStop P (zero_le_one.trans hP) (descentSteps P) 2 :=
  ⟨h, descent_flat hP (peak_wilson _)⟩

/-- **The uniform gap at `P` from the stopped descent.** -/
theorem uniformGap_of_stop {P : ℝ} (hP : 0 ≤ P) {j L : ℕ} (hL : 2 ≤ 2 ^ j * L) (h : WilsonStop P hP j L) : UniformGap 2 P :=
  uniformGap_of_smallBox hP ⟨2 ^ j * L, hL, (box_of_stop hP h).trans_lt (by norm_num)⟩

/-- **The compression to the passage at the box `s`**: eventually a block `ℓ` of physical length at most `λ` with `P_β(ℓs) ≤ P_P(s) + η`. -/
def PassageCompressionAt (P lam η : ℝ) (s : ℕ) (T : Tori) : Prop :=
  ∀ᶠ x in T.l, ∃ ℓ : ℕ, 0 < ℓ ∧ T.a x * ℓ ≤ lam ∧ boxDefect 2 (T.β x) (ℓ * s) ≤ boxDefect 2 P s + η

theorem passageCompression_iff {P lam η : ℝ} {T : Tori} :
    PassageCompression P lam η T ↔ PassageCompressionAt P lam η (2 ^ descentSteps P * 2) T := Iff.rfl

/-- **The stopped descent and the compression put one box of bounded physical size on the family.** -/
theorem physicalBox_of_stop {P lam η : ℝ} {T : Tori} (hP : 0 ≤ P) {j L : ℕ} (hL : 2 ≤ 2 ^ j * L) (hlam : 0 < lam) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 500) (hd : WilsonStop P hP j L) (h : PassageCompressionAt P lam η (2 ^ j * L) T) : PhysicalBox 2 T.l T.β T.a := by
  have hb := box_of_stop hP hd
  have hs0 : 0 < 2 ^ j * L := by omega
  have hspos : (0 : ℝ) < ((2 ^ j * L : ℕ) : ℝ) := by exact_mod_cast hs0
  refine ⟨lam * ((2 ^ j * L : ℕ) : ℝ), 1 / 100 + η, by positivity, by positivity, by linarith, ?_⟩
  filter_upwards [h] with x ⟨ℓ, hℓ, hside, hc⟩
  refine ⟨ℓ * (2 ^ j * L), hL.trans (Nat.le_mul_of_pos_left _ hℓ), ?_, by linarith⟩
  have e : T.a x * ((ℓ * (2 ^ j * L) : ℕ) : ℝ) = (T.a x * ℓ) * ((2 ^ j * L : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hside hspos.le

/-- **A gap in physical units for `SU(2)`** from the stopped descent at `P` and the compression to it. -/
theorem physical_gap_of_stop {P lam η : ℝ} {T : Tori} (hP : 0 ≤ P) {j L : ℕ} (hL : 2 ≤ 2 ^ j * L) (hlam : 0 < lam) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 500) (hd : WilsonStop P hP j L) (h : PassageCompressionAt P lam η (2 ^ j * L) T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer 2 (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) :=
  gap_of_far (far_of_physicalBox (physicalBox_of_stop hP hL hlam hη0 hη hd h))

end RH.YMLight
