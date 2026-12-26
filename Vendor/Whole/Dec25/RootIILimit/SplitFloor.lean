import Vendor.Whole.Dec25.RootIILimit.SplitHeat

/-!
# The heat floor of the split statement, in the forms that are true, and a bound on the heat at the largest slope

`split_no_small_heat` (`SplitHeat.lean`) says that the last conjunct of `GowdyExistenceSplit` fails if `ħ · Z ħ n · ℓ ħ n → 0` at **every** `ħ > 0`, where `ℓ` bounds the heat of the made states
(`UniformEnergyUpTo`). Here the quantifiers are moved to where the argument allows them. Write `z ħ n = ħ · Z ħ n · ℓ ħ n`.

**1. The floor.** `SplitFields` is an abbreviation for the last conjunct of `GowdyExistenceSplit` (`split_iff`, by `Iff.rfl`). It is a hypothesis everywhere below; no data that satisfy it are known.

* `classicalLimitEven_comp`: the classical limit of a family of fields survives a change of variable `ħ ↦ φ ħ` with `φ ħ → 0`.
* `static_frequently`: even fields that stand still at arbitrarily small `ħ` are already incompatible with the classical limit.
* **`split_heat_along`**: along every sequence of lattices there is a `δ` such that at every `ħ < δ` the product `z` does not tend to `0` along that sequence, for every admissible bound `ℓ` at that
  `ħ`. The `δ` depends on the sequence.
* **`split_heat_floor`**, `split_heat_floor_finset`: for all large `n` the product `z` is at least one `c > 0` at **one of finitely many** `ħ`, which may be taken as small as one likes. Which of
  them it is may change with `n`.
* **`split_heat_floor_mono`**: if in addition `z` at a smaller `ħ` is at most a multiple of `z` at a larger one, for all large `n`, there is a floor at every single `ħ > 0`, in the form of
  `core_heat_floor` (`WindowCore.lean`). `zLog_comparable`: the added hypothesis holds for the logarithmic point with a bound `ℓ` that does not depend on `ħ`.

**What is NOT claimed: the floor at one `ħ` for all large `n`.** The argument does not give it. At one `ħ` a small `z` only makes the even fields stand still, and that is no contradiction there: the
odd fields may still supply `signal`. The contradiction comes from the classical limit, so it needs fields that stand still, along **one** sequence, at `ħ`'s tending to `0`. The floor could fail at
each `ħ` along a sequence of its own. `floor_model` is such a pattern, checked in Lean: for `0 < ħ < 1` let `N ħ` be the numbers `2^k + ⌊2^k ħ⌋`, take `Z = zLog` and `ℓ ħ n = 1` for `n` in `N ħ`,
`ℓ ħ n = 1 + log (n + 1)` for the others. Then the floor fails at every `ħ` in `(0, 1)`, and yet along any one sequence `z → 0` at one `ħ` at most, because two of the sets `N ħ` share only
finitely many numbers. The model is about the bound `ℓ`. It is not a computed heat, and it does not show that the floor at one `ħ` is false for data of the split statement.

**2. The heat from above, with no hypothesis on the interacting theory.** `act_log`, `act_weighted` (`SpeedEnergy.lean`) and `heat_square` (`WindowStill.lean`) ask slopes bounded in the number of points
for all fields, so they do not apply to the odd fields.

* **`act_log_slope`**: `act_log` with slopes `C · S n`: the form of a made state is at most a constant times `1 + λ₀(ε_n(0)) + S n ² / (n + 1)`. The factor `1/(n + 1)` is that of `smear_cost`, which
  `act_log` drops. The induction is that of `act_log` with this factor kept.
* **`split_heat_square`**: for even slopes bounded and odd slopes `C/√(ħ Z)`, the heat is at most of the size `(n + 1)²` where `ħ Z ħ n` is bounded. It is the same bound as for bounded slopes: at the
  largest slope the statement allows, an odd insertion at most doubles the energy that is there and adds a heat bounded in `n`, at the moment it is made (by `insertion_energy`, `TimesEnergy.lean`; said here, not a theorem of this module). In this bound the size `(n + 1)²` comes from
  the lowest energy of the lattice at the time `0`; it is an upper bound, and nothing here says that the heat is that large.
* `split_lower_end`: so `ħ Z ħ n (n + 1)² ≥ c > 0` for all large `n` at one of finitely many small `ħ`. The field `window` of `RenSplit` asks more (`→ ∞` at every `ħ`), so inside `RenSplit` this says
  nothing new; here it comes from the limit fields, with the window not assumed.

**3. Two consequences.**

* **`split_heat_unbounded`**: at every small `ħ` the heat is not bounded in the number of points.
* **`split_heat_beyond_log`**, **conditional on `ExpGap T`, a named proposition that is not proved**: at every small `ħ` the heat is not at most of the size `1 + log (n + 1)`. `split_empty_of_expGap`
  refuses that bound at all `ħ` together; here it is refused at each small `ħ`.

**What is open.** No upper bound on the heat of the table between `log n` and `n²` is reached. `flips_not_heat` (`HeatLattice.lean`) finds the size `log n` for the linear lattice, and gives nothing for
the table. A heat that is small in this sense refutes data; a large heat does not give data. Everything in parts 1 and 3 is a necessary condition on data not known to exist; nothing here proves or refutes
`RootIISplit`.

**The window is not used.** The hypotheses are listed one by one (`Z > 0`, the slopes, the flows) instead of `RenSplit`, so that one sees that the field `window` does not enter.

**How thin it is.** Part 1 is a change of variable in `ħ` and a diagonal sequence on top of `even_static` and `static_no_classical`; the gain is in the quantifiers. Part 2 is an estimate, short. Part 3
is part 1 with `split_Z_zero` and `split_log_zero`.

Used by name: `even_static`, `static_no_classical`, `split_log_zero` (`SplitHeat.lean`), `split_Z_zero`, `hasFieldsOn_of_split`, `Slope.of_le` (`SplitGap.lean`), `ClassicalLimitEven`, `Adm`,
`GowdyField.IsLimitOn`, `GowdyField.ClausesOn`, `EvolutionClauseOn`, `DecouplesOn`, `RenSplit`, `GowdyExistenceSplit` (`SplitStatement.lean`), `UniformEnergyUpTo`, `upTo_one`, `logBound_gowdy`
(`SpeedGowdy.lean`), `UniformEnergy`, `enN_eq` (`TimesEnergy.lean`), `LogBound`, `flow_log`, `ground_per_point` (`SpeedEnergy.lean`), `Slope`, `phase_form`, `smear_cost`, `test_bound`
(`TimesPhase.lean`), `ExpGap`, `zLog`, `zLog_window`, `log_nonneg'` (`WindowCore.lean`), `gRen_rate`, `gRen_eps`, `gRen_data`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace RH.GravityLaw.RootIILimit
open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open scoped Topology InnerProductSpace NNReal
variable {L : ℝ}

/-! ## 1. The classical limit needs motion at all small `ħ` -/

/-- **The classical limit survives a change of variable in `ħ`** that tends to `0` with `ħ`. -/
theorem classicalLimitEven_comp {f : ℕ → Obs} {Q : ℝ → GowdyField L} {φ : ℝ → ℝ} (h0 : ∀ ħ, 0 < ħ → 0 < φ ħ) (h1 : Tendsto φ (𝓝[>] 0) (𝓝[>] 0))
    (H : ClassicalLimitEven L f Q) : ClassicalLimitEven L f fun ħ => Q (φ ħ) := by
  intro P P' lam T0 τ₀ τ₁ a1 a2 a3 a4 a5 a6 a7 a8 a9
  obtain ⟨x, hx, h⟩ := H P P' lam T0 τ₀ τ₁ a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact ⟨fun ħ => x (φ ħ), fun ħ hħ => hx _ (h0 ħ hħ), fun τ hτ k k' => (h τ hτ k k').comp h1⟩

/-- **Even fields that stand still at arbitrarily small `ħ` have no classical limit.** `static_no_classical` asks this at every `ħ`. -/
theorem static_frequently (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {Q : ℝ → GowdyField L}
    (H : ∀ δ : ℝ, 0 < δ → ∃ ħ, 0 < ħ ∧ ħ < δ ∧ ∀ (k : ℕ) (h : Test L), (Q ħ).W 1 (2 * k) h = (Q ħ).W 2 (2 * k) h) : ¬ ClassicalLimitEven L f Q := fun hcl => by
  have h1 : ∀ ħ : ℝ, ∃ s : ℝ, 0 < ħ → 0 < s ∧ s < ħ ∧ ∀ (k : ℕ) (h : Test L), (Q s).W 1 (2 * k) h = (Q s).W 2 (2 * k) h := fun ħ => by
    by_cases hħ : 0 < ħ
    · obtain ⟨s, hs⟩ := H ħ hħ
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h hħ⟩
  choose φ hφ using h1
  have ht : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ħ hħ using (hφ ħ hħ).1.le
      · filter_upwards [self_mem_nhdsWithin] with ħ hħ using (hφ ħ hħ).2.1.le
    · filter_upwards [self_mem_nhdsWithin] with ħ hħ using (hφ ħ hħ).1
  exact static_no_classical hL hf (Q := fun ħ => Q (φ ħ)) (fun ħ hħ k h => (hφ ħ hħ).2.2 k h) (classicalLimitEven_comp (fun ħ hħ => (hφ ħ hħ).1) ht hcl)

/-! ## 2. The floor -/

variable (L) in
/-- **The last conjunct of `GowdyExistenceSplit`**, as an abbreviation (`split_iff`): along every sequence of lattices, one family of limit fields with all the clauses at every `ħ > 0` and the classical
limit of the even fields. Not known to hold for any data. -/
abbrev SplitFields {κ : Type*} (T : WaveSystem κ) (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop :=
  ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimitOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).ClausesOn Adm ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClauseOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          DecouplesOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧ ClassicalLimitEven L f Q

/-- `SplitFields` is the last conjunct of `GowdyExistenceSplit`, word for word. -/
theorem split_iff {κ : Type*} (T : WaveSystem κ) : GowdyExistenceSplit T ↔ ∀ L : ℝ, 0 < L →
    ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧ RenSplit Z A f ∧
      (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧ SplitFields L T f Z A V := Iff.rfl

section floor
variable {κ : Type*} {T : WaveSystem κ} (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
  {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hZ : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) (hA : ∀ ħ, 0 < ħ → ∀ k, ∃ C : ℝ, ∀ n, Slope C (A ħ n (2 * k)))
  (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) (H : SplitFields L T f Z A V)
include hL hf hZ hA hV H

/-- **Along every sequence of lattices, at every small `ħ`, the product `ħ Z ℓ` does not tend to `0`**, for every bound `ℓ ≥ 1` of the heat at that `ħ`. How small `ħ` has to be depends on the sequence. -/
theorem split_heat_along {p : ℕ → ℕ} (hp : StrictMono p) : ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ ℓ : ℕ → ℝ, (∀ n, 1 ≤ ℓ n) →
    UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A ħ) (V ħ) (vac0 T (gRen Z ħ)) ℓ → ¬ Tendsto (fun k => ħ * Z ħ (p k) * ℓ (p k)) atTop (𝓝 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨Q, h1, h2⟩ := H p hp
  refine static_frequently hL hf (fun δ hδ => ?_) h2
  obtain ⟨ħ, hħ, hd, ℓ, hℓ, HE, hlim⟩ := hc δ hδ
  obtain ⟨q, hq, a, b, -, -⟩ := h1 ħ hħ
  exact ⟨ħ, hħ, hd, fun k h => even_static hħ (hZ ħ hħ) hL (hV ħ hħ) (hA ħ hħ) hℓ HE (hp.comp hq).tendsto_atTop (hlim.comp hq.tendsto_atTop) a b k h 1 2⟩

/-- **The floor for all large `n`, at one of finitely many `ħ`** taken from any sequence `u j → 0`. Which `j ≤ m` it is may change with `n`. -/
theorem split_heat_floor {ℓ : ℝ → ℕ → ℝ} (hℓ : ∀ ħ n, 1 ≤ ℓ ħ n)
    (HE : ∀ ħ, 0 < ħ → UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A ħ) (V ħ) (vac0 T (gRen Z ħ)) (ℓ ħ)) {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu0 : Tendsto u atTop (𝓝 0)) :
    ∃ m : ℕ, ∀ᶠ n in atTop, ∃ j ≤ m, 1 / ((m : ℝ) + 1) ≤ u j * Z (u j) n * ℓ (u j) n := by
  by_contra hc
  push Not at hc
  obtain ⟨p, hp, h1⟩ := extraction_forall_of_frequently (P := fun m n => ∀ j ≤ m, u j * Z (u j) n * ℓ (u j) n < 1 / ((m : ℝ) + 1)) hc
  obtain ⟨δ, hδ, h2⟩ := split_heat_along hL hf hZ hA hV H hp
  obtain ⟨j, hj⟩ := (hu0.eventually_lt_const hδ).exists
  refine h2 (u j) (hu j) hj (ℓ (u j)) (hℓ _) (HE _ (hu j)) (squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
  · exact mul_nonneg (mul_pos (hu j) (hZ _ (hu j) _)).le (zero_le_one.trans (hℓ _ _))
  · filter_upwards [eventually_ge_atTop j] with k hk using (h1 k j hk).le

/-- **The floor with a finite set of `ħ` as small as one likes**: below every `δ` there are finitely many `ħ` and one `c > 0` such that for all large `n` the product `ħ Z ℓ` is at least `c` at one of them.
With one `ħ` in place of the finite set this is not claimed (`floor_model`). -/
theorem split_heat_floor_finset {ℓ : ℝ → ℕ → ℝ} (hℓ : ∀ ħ n, 1 ≤ ℓ ħ n)
    (HE : ∀ ħ, 0 < ħ → UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A ħ) (V ħ) (vac0 T (gRen Z ħ)) (ℓ ħ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset ℝ) (c : ℝ), (∀ ħ ∈ F, 0 < ħ ∧ ħ < δ) ∧ 0 < c ∧ ∀ᶠ n in atTop, ∃ ħ ∈ F, c ≤ ħ * Z ħ n * ℓ ħ n := by
  classical
  have h0 : ∀ j : ℕ, (0 : ℝ) < δ / 2 * (1 / ((j : ℝ) + 1)) := fun j => by positivity
  have h1 : Tendsto (fun j : ℕ => δ / 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2)
  obtain ⟨m, hm⟩ := split_heat_floor hL hf hZ hA hV H hℓ HE h0 h1
  refine ⟨(Finset.range (m + 1)).image fun j : ℕ => δ / 2 * (1 / ((j : ℝ) + 1)), 1 / ((m : ℝ) + 1), fun ħ hħ => ?_, by positivity, ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hħ
    refine ⟨h0 j, ?_⟩
    have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hδ).le
    linarith
  · filter_upwards [hm] with n hn
    obtain ⟨j, hj, h2⟩ := hn
    exact ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩, h2⟩

/-- **The floor at every single `ħ`, if `ħ Z ℓ` is comparable downwards in `ħ`**: at a smaller `ħ` it is at most a multiple of its value at a larger one, for all large `n`. -/
theorem split_heat_floor_mono {ℓ : ℝ → ℕ → ℝ} (hℓ : ∀ ħ n, 1 ≤ ℓ ħ n)
    (HE : ∀ ħ, 0 < ħ → UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A ħ) (V ħ) (vac0 T (gRen Z ħ)) (ℓ ħ))
    (hm : ∀ ħ₁ ħ₂, 0 < ħ₁ → ħ₁ ≤ ħ₂ → ∃ K : ℝ, ∀ᶠ n in atTop, ħ₁ * Z ħ₁ n * ℓ ħ₁ n ≤ K * (ħ₂ * Z ħ₂ n * ℓ ħ₂ n)) :
    ∀ ħ, 0 < ħ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ħ * Z ħ n * ℓ ħ n := by
  intro ħ₀ h0
  by_contra hc
  push Not at hc
  have hn : ∀ ħ, 0 < ħ → ∀ n, 0 ≤ ħ * Z ħ n * ℓ ħ n := fun ħ hħ n => mul_nonneg (mul_pos hħ (hZ ħ hħ n)).le (zero_le_one.trans (hℓ _ _))
  obtain ⟨p, hp, h1⟩ := extraction_forall_of_frequently (P := fun k n => ħ₀ * Z ħ₀ n * ℓ ħ₀ n < 1 / ((k : ℝ) + 1)) fun k => hc _ (by positivity)
  have h2 : Tendsto (fun k => ħ₀ * Z ħ₀ (p k) * ℓ ħ₀ (p k)) atTop (𝓝 0) := squeeze_zero (fun k => hn _ h0 _) (fun k => (h1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨δ, hδ, h3⟩ := split_heat_along hL hf hZ hA hV H hp
  have h4 : 0 < min ħ₀ (δ / 2) := lt_min h0 (half_pos hδ)
  obtain ⟨K, hK⟩ := hm _ ħ₀ h4 (min_le_left _ _)
  refine h3 _ h4 ((min_le_right _ _).trans_lt (half_lt_self hδ)) (ℓ _) (hℓ _) (HE _ h4)
    (squeeze_zero' (Eventually.of_forall fun k => hn _ h4 _) (hp.tendsto_atTop.eventually hK) ?_)
  simpa using h2.const_mul K

end floor

/-- **At the logarithmic point `ħ Z` grows with `ħ`**, so the hypothesis `hm` of `split_heat_floor_mono` holds there with `K = 1` for a bound `ℓ` that does not depend on `ħ`. -/
theorem zLog_comparable {ħ₁ ħ₂ : ℝ} (h1 : 0 < ħ₁) (h2 : ħ₁ ≤ ħ₂) (n : ℕ) : ħ₁ * zLog ħ₁ n ≤ ħ₂ * zLog ħ₂ n := by
  have h4 := log_nonneg' n
  have h3 : 0 < ħ₂ := h1.trans_le h2
  rw [zLog, zLog, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ## 3. Why one `ħ` is not enough -/

/-- The numbers `2^k + ⌊2^k ħ⌋`. -/
def dyad (ħ : ℝ) (k : ℕ) : ℕ := 2 ^ k + ⌊(2 : ℝ) ^ k * ħ⌋₊

theorem dyad_floor_lt {ħ : ℝ} (h0 : 0 < ħ) (h1 : ħ < 1) (k : ℕ) : ⌊(2 : ℝ) ^ k * ħ⌋₊ < 2 ^ k := by
  rw [Nat.floor_lt (by positivity)]
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) h1

/-- A common number of two of these sets is at most `2/(ħ' − ħ)`. -/
theorem dyad_common {ħ ħ' : ℝ} (h0 : 0 < ħ) (hlt : ħ < ħ') (h1 : ħ' < 1) {a b : ℕ} (e : dyad ħ a = dyad ħ' b) : (dyad ħ a : ℝ) * (ħ' - ħ) < 2 := by
  have fa := dyad_floor_lt h0 (hlt.trans h1) a
  have fb := dyad_floor_lt (h0.trans hlt) h1 b
  have e' := e
  unfold dyad at e'
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, pow_succ] at this
      omega
    · exact h
    · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, pow_succ] at this
      omega
  subst hab
  have e2 : ⌊(2 : ℝ) ^ a * ħ⌋₊ = ⌊(2 : ℝ) ^ a * ħ'⌋₊ := by omega
  have k1 : (⌊(2 : ℝ) ^ a * ħ⌋₊ : ℝ) ≤ (2 : ℝ) ^ a * ħ := Nat.floor_le (by positivity)
  have k2 := Nat.lt_floor_add_one ((2 : ℝ) ^ a * ħ')
  rw [← e2] at k2
  have k3 : (dyad ħ a : ℝ) < 2 * (2 : ℝ) ^ a := by
    have : dyad ħ a < 2 * 2 ^ a := by unfold dyad; omega
    exact_mod_cast this
  have k4 : 0 < ħ' - ħ := sub_pos.2 hlt
  calc (dyad ħ a : ℝ) * (ħ' - ħ) < 2 * (2 : ℝ) ^ a * (ħ' - ħ) := mul_lt_mul_of_pos_right k3 k4
    _ = 2 * ((2 : ℝ) ^ a * ħ' - (2 : ℝ) ^ a * ħ) := by ring
    _ < 2 := by linarith

/-- **A pattern that the conclusion of `split_heat_along` does not exclude**: at the logarithmic point there is a bound `ℓ ≥ 1` for which the floor fails at every `ħ` in `(0, 1)`, while along any one sequence the product
`ħ Z ℓ` tends to `0` at one `ħ` at most. It is about numbers `ℓ`, not about the heat of any lattice. -/
theorem floor_model : ∃ ℓ : ℝ → ℕ → ℝ, (∀ ħ n, 1 ≤ ℓ ħ n) ∧
    (∀ ħ, 0 < ħ → ħ < 1 → ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ħ * zLog ħ n * ℓ ħ n) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∀ ħ ħ', 0 < ħ → ħ < 1 → 0 < ħ' → ħ' < 1 → Tendsto (fun k => ħ * zLog ħ (p k) * ℓ ħ (p k)) atTop (𝓝 0) →
      Tendsto (fun k => ħ' * zLog ħ' (p k) * ℓ ħ' (p k)) atTop (𝓝 0) → ħ = ħ' := by
  classical
  let ℓ : ℝ → ℕ → ℝ := fun ħ n => if n ∈ range (dyad ħ) then 1 else 1 + Real.log ((n : ℝ) + 1)
  have hin : ∀ ħ, 0 < ħ → ħ < 1 → ∀ p : ℕ → ℕ, Tendsto (fun k => ħ * zLog ħ (p k) * ℓ ħ (p k)) atTop (𝓝 0) → ∀ᶠ k in atTop, p k ∈ range (dyad ħ) := fun ħ h0 h1 p h => by
    filter_upwards [h.eventually_lt_const h0] with k hk
    by_contra hn
    refine absurd hk (not_lt.2 ?_)
    have h4 := log_nonneg' (p k)
    have e : ℓ ħ (p k) = 1 + Real.log ((p k : ℝ) + 1) := if_neg hn
    rw [e, zLog, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : ħ * Real.log ((p k : ℝ) + 1) ≤ 1 * Real.log ((p k : ℝ) + 1) := mul_le_mul_of_nonneg_right h1.le h4
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have key : ∀ p : ℕ → ℕ, StrictMono p → ∀ ħ ħ', 0 < ħ → ħ < ħ' → ħ' < 1 → (∀ᶠ k in atTop, p k ∈ range (dyad ħ)) → (∀ᶠ k in atTop, p k ∈ range (dyad ħ')) → False :=
    fun p hp ħ ħ' h0 hlt h1 a b => by
      obtain ⟨M, hM⟩ := exists_nat_gt (2 / (ħ' - ħ))
      obtain ⟨k, ⟨i, hi⟩, ⟨j, hj⟩, hk⟩ := (a.and (b.and (hp.tendsto_atTop.eventually_ge_atTop M))).exists
      have h2 := dyad_common h0 hlt h1 (hi.trans hj.symm)
      rw [hi] at h2
      have h3 : (M : ℝ) ≤ p k := by exact_mod_cast hk
      have h4 : 0 < ħ' - ħ := sub_pos.2 hlt
      rw [div_lt_iff₀ h4] at hM
      nlinarith
  refine ⟨ℓ, fun ħ n => ?_, fun ħ h0 h1 => ?_, fun p hp ħ ħ' h0 h1 h0' h1' a b => ?_⟩
  · show (1 : ℝ) ≤ if _ then _ else _
    split_ifs
    · exact le_rfl
    · linarith [log_nonneg' n]
  · rintro ⟨c, hc, h⟩
    have h2 := (zLog_window ħ h0).1.const_mul ħ
    rw [mul_zero] at h2
    have h3 : Tendsto (dyad ħ) atTop atTop := tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le.trans (Nat.le_add_right _ _)) tendsto_id
    obtain ⟨k, a, b⟩ := (h3.eventually (h.and (h2.eventually_lt_const hc))).exists
    have e : ℓ ħ (dyad ħ k) = 1 := if_pos ⟨k, rfl⟩
    rw [e, mul_one] at a
    exact absurd b (not_lt.2 a)
  · have ha := hin ħ h0 h1 p a
    have hb := hin ħ' h0' h1' p b
    rcases lt_trichotomy ħ ħ' with h | h | h
    · exact (key p hp ħ ħ' h0 h h1' ha hb).elim
    · exact h
    · exact (key p hp ħ' ħ h0' h h1 hb ha).elim

/-! ## 4. The heat from above, with the slope kept -/

section growth
variable {κ : Type*} (T : WaveSystem κ) {g c : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {B : ℕ → ℕ → Obs}
  (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n))
  (hV : ∀ n, IsLatticeFlow T L g c n (V n))
include T hd hr hV

/-- **The whole form of the states made by insertions of slope `C · S n`**, at every time of a bounded interval, is at most a multiple of `1 + λ₀(ε_n(0)) + S n ² / (n + 1)`. With `S` bounded it is `act_log`. -/
theorem act_log_slope (hL : 0 < L) (hlog : LogBound g) {S : ℕ → ℝ} (hB : ∀ v, ∃ C, ∀ n, Slope (C * S n) (B n v)) (w : List (Insertion L)) : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, ∀ r ∈ Icc (-R) R, ∃ q : QN (n + 1), embN (n + 1) q = V n r 0 (act n (fun _ => B) (V n) (vac0 T g n ()) w) ∧
      (⟪q, formM (n + 1) (eps g n r) q⟫_ℂ).re ≤ C * (1 + lamN T (n + 1) 0 (eps g n 0) + S n ^ 2 / ((n : ℝ) + 1)) := by
  induction w with
  | nil =>
    intro R
    obtain ⟨Λ, h0, hΛ⟩ := hlog R
    refine ⟨Real.exp (Λ * (2 * R)), by positivity, fun n r hrR => ?_⟩
    obtain ⟨q, h1, h2⟩ := isGround_vac T (n + 1) (eps_nonneg g n 0)
    have h3 := IsGround.energy h1 h2
    rw [h1, norm_vac, one_pow, mul_one] at h3
    have hR : 0 ≤ R := by linarith [hrR.1, hrR.2]
    obtain ⟨q', h4, h5⟩ := flow_log T hd hr hV h0 hΛ n (s := 0) ⟨by linarith, hR⟩ hrR q
    rw [h3] at h5
    exact ⟨q', by rw [h4, h1]; rfl, h5.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le)⟩
  | cons l w ih =>
    intro R
    obtain ⟨τ, v, h⟩ := l
    obtain ⟨C₀, hC0, hC⟩ := ih (max R |τ|)
    obtain ⟨Λ, h0, hΛ⟩ := hlog (max R |τ|)
    obtain ⟨σ, hσ⟩ := hB v
    obtain ⟨b, hb0, hb⟩ := test_bound hL h
    set G := 2 * σ ^ 2 * (L ^ 2 * b ^ 2) with hG
    have hG0 : 0 ≤ G := by positivity
    refine ⟨Real.exp (Λ * (2 * max R |τ|)) * (2 * C₀ + 2 * G), by positivity, fun n r hrR => ?_⟩
    have mτ : τ ∈ Icc (-(max R |τ|)) (max R |τ|) := abs_le.1 (le_max_right _ _)
    have mr : r ∈ Icc (-(max R |τ|)) (max R |τ|) := ⟨(neg_le_neg (le_max_left _ _)).trans hrR.1, hrR.2.trans (le_max_left _ _)⟩
    obtain ⟨q, h1, h2⟩ := hC n τ mτ
    obtain ⟨m, m', hm, hm', hE⟩ := phase_form T (hσ n) (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
    obtain ⟨q', h3, h4⟩ := flow_log T hd hr hV h0 hΛ n mτ mr (m q)
    refine ⟨q', ?_, h4.trans ?_⟩
    · have h5 := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S (phaseU (smear L B n v h) (V n τ 0 (act n (fun _ => B) (V n) (vac0 T g n ()) w))))
        ((hV n).comp τ 0 r)
      rw [h3, hm, h1]
      exact h5.symm
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have k1 := hE (eps g n τ) q
      have k2 : 0 ≤ (⟪m' q, formM (n + 1) (eps g n τ) (m' q)⟫_ℂ).re := (sq_nonneg _).trans (norm_sq_le_inner (one_le_formM (n + 1) (eps_nonneg g n τ)) _)
      have k3 : ‖embN (n + 1) q‖ ^ 2 = 1 := by
        rw [h1, LinearIsometryEquiv.norm_map, norm_act, vac0, norm_vac, one_pow]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have k4 : ∑ i, wgt L n h i ^ 2 ≤ L ^ 2 * b ^ 2 / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hn, mul_comm]; exact smear_cost n h hb
      have k7 : 2 * (σ * S n) ^ 2 * ∑ i, wgt L n h i ^ 2 ≤ G * (S n ^ 2 / ((n : ℝ) + 1)) :=
        (mul_le_mul_of_nonneg_left k4 (by positivity)).trans (le_of_eq (by rw [hG]; ring))
      have k8 : 0 ≤ lamN T (n + 1) 0 (eps g n 0) := le_trans (by positivity) (lamN_lower_bound T (n + 1) (eps_nonneg g n 0) 0)
      rw [k3, mul_one] at k1
      nlinarith [mul_nonneg hG0 k8]

end growth

/-- **The heat of the split statement's insertions is at most of the size `(n + 1)²`, with nothing assumed about the interacting theory**, where `ħ Z ħ n` is bounded: even slopes bounded, odd slopes up to
`C/√(ħ Z)`. The same size as for bounded slopes (`heat_square`). -/
theorem split_heat_square {κ : Type*} (T : WaveSystem κ) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hA : ∀ k, ∃ C : ℝ, ∀ n, Slope C (A n (2 * k)))
    (hB : ∀ k, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A n (2 * k + 1))) {M : ℝ} (hM : ∀ n, ħ * Z ħ n ≤ M) :
    UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) fun n => ((n : ℝ) + 1) ^ 2 := by
  rintro ⟨⟩ w R
  have hn := fun n => mul_pos hħ (hZ n)
  have hs : ∀ n, 0 < 1 / √(ħ * Z ħ n) := fun n => by have := hn n; positivity
  have hAB : ∀ v, ∃ C, ∀ n, Slope (C * (1 + 1 / √(ħ * Z ħ n))) (A n v) := fun v => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' v
    · obtain ⟨C, hC⟩ := hA k
      refine ⟨|C|, fun n => (hC n).of_le ?_⟩
      nlinarith [le_abs_self C, mul_nonneg (abs_nonneg C) (hs n).le]
    · obtain ⟨C, hC⟩ := hB k
      refine ⟨|C|, fun n => (hC n).of_le ?_⟩
      have := mul_le_mul_of_nonneg_right (le_abs_self C) (hs n).le
      rw [mul_one_div] at this
      linarith [abs_nonneg C]
  obtain ⟨C, hC0, hC⟩ := act_log_slope T (fun n => ⟨_, (gRen_data n (hn n) hL).1, (gRen_data n (hn n) hL).2.1⟩) (fun n => (gRen_data n (hn n) hL).2.2) hV hL
    (logBound_gowdy hħ hZ) hAB w R
  obtain ⟨K, hK0, hK⟩ := ground_per_point
  refine ⟨C * (K + 2) * (M + 1) / (2 * L), Eventually.of_forall fun n t ht => ?_⟩
  obtain ⟨q, h1, h2⟩ := hC n t ht
  refine ⟨q, h1, ?_⟩
  have h0 := hn n
  have hz := hM n
  have hm : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have e0 : √(eps (gRen Z ħ) n 0) = 1 / (ħ * Z ħ n) := by
    rw [gRen_eps n h0.le, mul_zero, Real.exp_zero, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq h0.le]
  have h3 := hK T n (eps_nonneg (gRen Z ħ) n 0)
  rw [e0] at h3
  have e : (1 / √(ħ * Z ħ n)) ^ 2 = 1 / (ħ * Z ħ n) := by rw [div_pow, one_pow, Real.sq_sqrt h0.le]
  have h4 : (1 + 1 / √(ħ * Z ħ n)) ^ 2 ≤ 2 * (1 + 1 / (ħ * Z ħ n)) := by
    rw [← e]; nlinarith [sq_nonneg (1 - 1 / √(ħ * Z ħ n))]
  have h5 : enN T n (eps (gRen Z ħ) n t) q ≤ (⟪q, formM (n + 1) (eps (gRen Z ħ) n t) q⟫_ℂ).re := by
    rw [enN_eq]
    have k8 : 0 ≤ lamN T (n + 1) 0 (eps (gRen Z ħ) n t) := le_trans (by positivity) (lamN_lower_bound T (n + 1) (eps_nonneg (gRen Z ħ) n t) 0)
    have : 0 ≤ (1 + lamN T (n + 1) 0 (eps (gRen Z ħ) n t)) * ‖embN (n + 1) q‖ ^ 2 := by positivity
    linarith
  rw [gRen_rate n h0 hL, abs_of_nonneg (by positivity)]
  set z := ħ * Z ħ n
  have h6 : (1 + 1 / √z) ^ 2 / ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) * (1 + 1 / z) := by
    rw [div_le_iff₀ (by positivity)]
    refine h4.trans ?_
    have a : 0 ≤ 1 + 1 / z := by positivity
    have b : 1 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right b a]
  have h7 : enN T n (eps (gRen Z ħ) n t) q ≤ C * ((K + 2) * ((n : ℝ) + 1) * (1 + 1 / z)) :=
    h5.trans (h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC0))
  calc z * ((n : ℝ) + 1) / (2 * L) * enN T n (eps (gRen Z ħ) n t) q ≤ z * ((n : ℝ) + 1) / (2 * L) * (C * ((K + 2) * ((n : ℝ) + 1) * (1 + 1 / z))) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = C * (K + 2) * (z + 1) / (2 * L) * ((n : ℝ) + 1) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-! ## 5. Consequences -/

section consequences
variable {κ : Type*} {T : WaveSystem κ} (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
  {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hZ : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) (hA : ∀ ħ, 0 < ħ → ∀ k, ∃ C : ℝ, ∀ n, Slope C (A ħ n (2 * k)))
  (hB : ∀ ħ, 0 < ħ → ∀ k, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A ħ n (2 * k + 1)))
  (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) (H : SplitFields L T f Z A V)
include hL hf hZ hA hB hV H

/-- **A lower end of the window from the limit fields, the window not assumed**: below every `δ` there are finitely many `ħ` and one `c > 0` such that for all large `n` one of them has
`c ≤ ħ Z ħ n (n + 1)²`. Weaker than `InWindow`, which asks that this tends to infinity at every `ħ`. -/
theorem split_lower_end {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset ℝ) (c : ℝ), (∀ ħ ∈ F, 0 < ħ ∧ ħ < δ) ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ ħ ∈ F, c ≤ ħ * Z ħ n * ((n : ℝ) + 1) ^ 2 :=
  split_heat_floor_finset hL hf hZ hA hV H (ℓ := fun _ n => ((n : ℝ) + 1) ^ 2) (fun _ n => one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (fun ħ hħ => by
    obtain ⟨M, hM⟩ := ((split_Z_zero hħ (hZ ħ hħ) hL (hV ħ hħ) (hA ħ hħ) (hB ħ hħ) (hasFieldsOn_of_split H hħ)).const_mul ħ).bddAbove_range
    exact split_heat_square T hħ (hZ ħ hħ) hL (hV ħ hħ) (hA ħ hħ) (hB ħ hħ) fun n => hM ⟨n, rfl⟩) hδ

/-- **At every small `ħ` the heat is not bounded in the number of points.** -/
theorem split_heat_unbounded : ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ¬ UniformEnergy T L (gRen Z ħ) (cCl ħ) (fun _ => A ħ) (V ħ) (vac0 T (gRen Z ħ)) := by
  obtain ⟨δ, hδ, h⟩ := split_heat_along hL hf hZ hA hV H strictMono_id
  refine ⟨δ, hδ, fun ħ hħ hd HE => h ħ hħ hd (fun _ => 1) (fun _ => le_rfl) ((upTo_one T _ _ _ _ _).2 HE) ?_⟩
  have h2 := (split_Z_zero hħ (hZ ħ hħ) hL (hV ħ hħ) (hA ħ hħ) (hB ħ hħ) (hasFieldsOn_of_split H hħ)).const_mul ħ
  rw [mul_zero] at h2
  exact h2.congr fun n => by simp

/-- **Conditional on `ExpGap T`, which is not proved: at every small `ħ` the heat is not at most of the size `1 + log (n + 1)`.** -/
theorem split_heat_beyond_log (HG : ExpGap T) : ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ →
    ¬ UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A ħ) (V ħ) (vac0 T (gRen Z ħ)) fun n => 1 + Real.log ((n : ℝ) + 1) := by
  obtain ⟨δ, hδ, h⟩ := split_heat_along hL hf hZ hA hV H strictMono_id
  refine ⟨δ, hδ, fun ħ hħ hd HE => h ħ hħ hd _ (fun n => by linarith [log_nonneg' n]) HE ?_⟩
  have h1 := split_log_zero hħ (hZ ħ hħ) hL (hV ħ hħ) (hA ħ hħ) (hB ħ hħ) (hasFieldsOn_of_split H hħ) HG
  have h2 := (split_Z_zero hħ (hZ ħ hħ) hL (hV ħ hħ) (hA ħ hħ) (hB ħ hħ) (hasFieldsOn_of_split H hħ)).const_mul ħ
  have h3 := h2.add h1
  simp only [mul_zero, add_zero] at h3
  exact h3.congr fun n => by simp only [id]; ring

end consequences

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.classicalLimitEven_comp
#print axioms RH.GravityLaw.RootIILimit.static_frequently
#print axioms RH.GravityLaw.RootIILimit.split_iff
#print axioms RH.GravityLaw.RootIILimit.split_heat_along
#print axioms RH.GravityLaw.RootIILimit.split_heat_floor
#print axioms RH.GravityLaw.RootIILimit.split_heat_floor_finset
#print axioms RH.GravityLaw.RootIILimit.split_heat_floor_mono
#print axioms RH.GravityLaw.RootIILimit.zLog_comparable
#print axioms RH.GravityLaw.RootIILimit.floor_model
#print axioms RH.GravityLaw.RootIILimit.act_log_slope
#print axioms RH.GravityLaw.RootIILimit.split_heat_square
#print axioms RH.GravityLaw.RootIILimit.split_lower_end
#print axioms RH.GravityLaw.RootIILimit.split_heat_unbounded
#print axioms RH.GravityLaw.RootIILimit.split_heat_beyond_log
