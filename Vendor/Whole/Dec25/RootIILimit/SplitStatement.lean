import Vendor.Whole.Dec25.RootIILimit.WindowStatement
import Vendor.Whole.Dec25.RootIILimit.SliceTests
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeFourier

/-!
# The window statement with the average over the circle treated apart

**`RootIISplit` is a statement, a named `Prop`, and not a theorem. It is not known to be satisfiable, and nothing here proves or refutes it.**

Why it is written. `RootIIWindow` (`WindowStatement.lean`) lets the insertions have a slope up to `C/√(ħ Z)`. Where the limit fields exist `Z ħ n → 0` is forced (`root_gap_bound`, `RunPhysical.lean`), and an
observable that is at least `c > 0` and is scaled by `1/√Z` then has no limit field, by a constant test function (`not_hasFields_scaled`, `RunTests.lean`): the average of the field over the circle
cannot carry the factor that the rest of the field may need. Here the insertions with the larger slope are tested only against test functions of mean zero, and the average is carried by the
observables themselves.

**What this does and does not repair** (found by the independent checker of this module, `SplitHeat.lean`). It removes that one argument. It does not remove the difficulty with the classical
limit: that limit is asked of the even fields, whose slope is bounded, and such fields can carry the value of the average but not its motion unless the heat of the made states grows at least
like `1/(ħ Z)`: where the heat is at most `ℓ n` with `ħ Z ℓ → 0` the even fields do not depend on the time and the last conjunct of `GowdyExistenceSplit` fails, whatever the odd insertions are
(`split_no_small_heat`). The fields with the larger slope can supply `signal`; they cannot make the even fields follow a solution that moves.

**The design.** Two families of fields, by the parity of the field number. The field `2k` stands for the observable `f k`, with a slope bounded in the number of points, smeared with any test
function. The field `2k + 1` stands for the same observable with a slope up to `C/√(ħ Z)`, smeared only with test functions of mean zero. Every clause of `GowdyExistenceWith` (`Statement.lean`) is
asked with its insertions restricted to these admissible pairs (`Adm`), and the classical limit is asked of the even fields only.

* `MeanZero`, and its lemmas: rotations (`meanZero_shift`), derivatives (`meanZero_D`), sums and multiples; a constant has mean zero only if it is `0` (`meanZero_constTest`).
* `Adm`, `AdmWord`, `AdmMade`: the admissible pairs, and the words all of whose letters are admissible, for insertions at any times and for insertions at one time.
* For any predicate `P` on pairs (field number, test function): `GowdyField.IsLimitOn P`, `GowdyField.ClausesOn P`, `EvolutionClauseOn P`, `DecouplesOn P`, copies of `GowdyField.IsLimit`,
  `GowdyField.Clauses`, `EvolutionClause`, `Decouples` with every field number, test function and word restricted to `P`; `ClassicalLimitEven`.
* The copies are verbatim: at `P = True` each is the original (`isLimitOn_true`, `clausesOn_true`, `evolutionClauseOn_true`, `decouplesOn_true`); `classicalLimitEven_of_double` for the classical limit, and in `SplitHeat.lean` the exact statement:
  `ClassicalLimitEven` is `ClassicalLimit` of the even part of the field, by `Iff.rfl` (`even_iff`).
* Monotonicity. For `P → P'` the restriction to `P'` gives the restriction to `P` for `IsLimitOn`, `DecouplesOn`, the fields `matrix`, `mixed` of `EvolutionClauseOn`, and nine fields of `ClausesOn`:
  `evolution_refl`, `evolution_comp`, `time_continuous`, `field_continuous`, the four `rotation_*`, `causal` (`ClausesOn.mono`). **Not** for `cyclic` (of either structure), `time_slice` and
  `signal`, which go the other way (fewer words have to be dense, a pair has to be found among fewer; `dense_mono`, `signal_mono`), and not for `decoupling`, which goes neither way: the
  conclusion is asked of fewer pairs, and the hypothesis on `S` is asked of fewer pairs too.
* `RenSplit`: the condition on the renormalisation and the insertions. `splitObs`: the insertions `f k` and `f k/√Z`. `renSplit_unit`, `renSplit_zLog`: the condition is not empty.
* `GowdyExistenceSplit`, **`RootIISplit`**: the statement.
* `not_adm_constTest`, `adm_even`: the pairing that `not_hasFields_scaled` uses, a constant test function against a scaled insertion, does not occur; this removes that argument and proves
  nothing about satisfiability.
* `renSplit_plain`, **`GowdyExistenceWith.split`**: what the statement does **not** ask. The slope `C/√(ħ Z)` is an upper bound, so the odd fields may be the unscaled observables again. So
  `GowdyExistenceSplit` follows from `GowdyExistenceWith` with slopes bounded in the number of points and `InWindow`: number each field twice. The statement permits insertions in units
  `√(ħ Z)`; it does not demand them. The premise of that implication is not known to be satisfiable either.

**What it is not.** `RootIISplit` is neither implied by nor implies `RootIIWindow`, `RootIIRen` or `RootII` by anything proved here: density over fewer words and a non-commuting pair that is
admissible are stronger demands, `decoupling` goes neither way, the other restricted clauses are weaker; and `RenSplit.classical` (the slope of the even insertions bounded in the number of
points) is a demand that `RenWindow` does not make. For general data in `RenSplit` the even fields are not harmless by themselves: `classical` bounds the slope and not the sup norm, and
`Renormalised'` lets an added constant grow with the number of points at a fixed `ħ`; for `splitObs` they are bounded. No theorem of the tree takes it, or its last conjunct, as a hypothesis except the necessary conditions of `SplitGap.lean`.

**A remark on paper, not in Lean.** On the lattice a test function is summed over the points. For a smooth periodic function of mean zero that sum is smaller than every power of `1/(n + 1)`, so
against a factor `1/√Z ≤ C (n + 1)` (the lower end of the window) the mean does not come back on the lattice.

Used by name: `Test`, `Test.shift` (`ManyPoints/Lattice.lean`), `Test.D`, `Test.hasDerivAt` (`ManyPoints/FreeFourier.lean`), `Test.Small`, `Apart` (`ManyPoints/Clauses.lean`), `Insertion`, `latState`, `GowdyField`,
`GowdyField.state`, `cone`, `GowdyField.IsLimit`, `GowdyField.Clauses`, `Within`, `Separating`, `ClassicalLimit`, `gowdyPt`, `gRen`, `IsLatticeFlow` (`Root/Wave.lean`), `CircleExistence`
(`Root/Theory.lean`), `latMade`, `made`, `EvolutionClause`, `Decouples`, `latFree`, `freeRate`, `Renormalised'`, `scaleObs`, `scaleObs_apply`, `GowdyExistenceWith` (`Statement.lean`), `Slope`
(`TimesPhase.lean`), `exists_separating_slope` (`TimesSmooth.lean`), `InWindow`, `zLog`, `zLog_pos`, `zLog_window`, `zLog_renormalised'` (`WindowCore.lean`), `Slope.scale` (`WindowStatement.lean`), `constTest`
(`SliceTests.lean`). The proof of `renSplit_unit` is that of `renWindow_unit`. New: everything stated here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open RH.GravityLaw.Gowdy (pt late)

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ}

/-! ## 1. Test functions of mean zero -/

/-- **A test function of mean zero** on the circle of length `L`. -/
def MeanZero (h : Test L) : Prop := ∫ θ in (0 : ℝ)..L, h.1 θ = 0

theorem meanZero_zero : MeanZero (0 : Test L) := by
  show ∫ _θ in (0 : ℝ)..L, (0 : ℝ) = 0
  simp

theorem integral_shift (a : ℝ) (h : Test L) : ∫ θ in (0 : ℝ)..L, (Test.shift a h).1 θ = ∫ θ in (0 : ℝ)..L, h.1 θ := by
  show ∫ θ in (0 : ℝ)..L, h.1 (θ - a) = _
  rw [intervalIntegral.integral_comp_sub_right (fun x => h.1 x) a]
  have k := h.2.2.intervalIntegral_add_eq (0 - a) 0
  rw [zero_add] at k
  rw [← k]
  congr 1
  ring

/-- **Rotations of the circle keep the mean**, so the odd fields are moved to odd fields with admissible test functions. -/
theorem meanZero_shift (a : ℝ) (h : Test L) : MeanZero (Test.shift a h) ↔ MeanZero h := by
  rw [MeanZero, MeanZero, integral_shift]

/-- **A derivative has mean zero.** -/
theorem meanZero_D (h : Test L) : MeanZero (Test.D h) := by
  show ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => Test.hasDerivAt h θ) ((Test.D h).2.1.continuous.intervalIntegrable _ _)]
  have := h.2.2 0
  rw [zero_add] at this
  rw [this, sub_self]

theorem MeanZero.add {h k : Test L} (hh : MeanZero h) (hk : MeanZero k) : MeanZero (h + k) := by
  show ∫ θ in (0 : ℝ)..L, (h.1 θ + k.1 θ) = 0
  rw [intervalIntegral.integral_add (h.2.1.continuous.intervalIntegrable _ _) (k.2.1.continuous.intervalIntegrable _ _), hh, hk, add_zero]

theorem MeanZero.smul (c : ℝ) {h : Test L} (hh : MeanZero h) : MeanZero (c • h) := by
  show ∫ θ in (0 : ℝ)..L, c * h.1 θ = 0
  rw [intervalIntegral.integral_const_mul, hh, mul_zero]

/-- **A constant has mean zero only if it is zero.** -/
theorem meanZero_constTest (hL : 0 < L) {a : ℝ} : MeanZero (constTest L a) ↔ a = 0 := by
  have e : ∫ θ in (0 : ℝ)..L, (constTest L a).1 θ = L * a := by
    show ∫ _θ in (0 : ℝ)..L, a = L * a
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [MeanZero, e, mul_eq_zero, or_iff_right hL.ne']

/-! ## 2. Admissible pairs and words -/

/-- **The admissible pairs**: an even field number with any test function, an odd one with a test function of mean zero. -/
def Adm (v : ℕ) (h : Test L) : Prop := Even v ∨ MeanZero h

/-- For even field numbers every test function is admissible. -/
theorem adm_even {v : ℕ} (hv : Even v) (h : Test L) : Adm v h := Or.inl hv

/-- **A constant test function is not admissible for the odd fields.** So the pairing that `not_hasFields_scaled` uses, a constant against a scaled insertion, does not occur. This removes that argument and
proves nothing about satisfiability. -/
theorem not_adm_constTest (hL : 0 < L) {a : ℝ} (ha : a ≠ 0) {v : ℕ} (hv : _root_.Odd v) : ¬ Adm v (constTest L a) := by
  rintro (h | h)
  · exact (Nat.not_even_iff_odd.2 hv) h
  · exact ha ((meanZero_constTest hL).1 h)

/-- Rotations keep the admissible pairs. -/
theorem adm_shift (a : ℝ) (v : ℕ) (h : Test L) : Adm v (Test.shift a h) ↔ Adm v h := or_congr_right (meanZero_shift a h)

/-- A word of insertions all of whose letters satisfy `P`. -/
def AdmWord (P : ℕ → Test L → Prop) (w : List (Insertion L)) : Prop := ∀ a ∈ w, P a.2.1 a.2.2

/-- A word of fields of one time all of whose letters satisfy `P`. -/
def AdmMade (P : ℕ → Test L → Prop) (u : List (ℕ × Test L)) : Prop := ∀ a ∈ u, P a.1 a.2

/-! ## 3. The definitions restricted to the pairs with `P` -/

/-- `GowdyField.IsLimit` for the words whose letters satisfy `P`. -/
def _root_.RH.GravityLaw.Root.GowdyField.IsLimitOn (Q : GowdyField L) (P : ℕ → Test L → Prop) {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ)
    (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (r : ℕ → ℕ) : Prop :=
  ∀ w w' : List (Insertion L), AdmWord P w → AdmWord P w' → Tendsto (fun n => ⟪latState T L g (r n) A (V (r n)) w,
    latState T L g (r n) A (V (r n)) w'⟫_ℂ) atTop (𝓝 ⟪Q.state w, Q.state w'⟫_ℂ)

/-- **`GowdyField.Clauses` for the pairs with `P`.** `cyclic`, `time_slice`: the admissible words make a dense set of states. `signal`: the pair that does not commute is admissible. `decoupling`: the
hypothesis on `S` is asked only for admissible fields. `evolution_refl`, `evolution_comp`, `rotation_group`, `rotation_continuous`, `rotation_vacuum` have no field number in them and are unchanged. -/
structure _root_.RH.GravityLaw.Root.GowdyField.ClausesOn (Q : GowdyField L) (P : ℕ → Test L → Prop) : Prop where
  cyclic : Dense (Submodule.span ℂ (Q.state '' {w | AdmWord P w}) : Set (Q.H 0))
  evolution_refl : ∀ τ x, Q.U τ τ x = x
  evolution_comp : ∀ ρ σ τ x, Q.U τ σ (Q.U σ ρ x) = Q.U τ ρ x
  time_continuous : ∀ v h x, P v h → Continuous fun τ => Q.W τ v h x
  field_continuous : ∀ (τ : ℝ) (v : ℕ) (x : Q.H 0) (η : ℝ), 0 < η → ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ h : Test L, P v h → Test.Small r δ h → ‖Q.W τ v h x - x‖ ≤ η
  time_slice : ∀ (σ δ : ℝ), 0 < δ →
    Dense (Submodule.span ℂ (Q.state '' {w | AdmWord P w ∧ ∀ a ∈ w, |a.1 - σ| < δ}) : Set (Q.H 0))
  rotation_group : ∀ a b, Q.R (a + b) = Q.R a * Q.R b
  rotation_continuous : ∀ x, Continuous fun a => Q.R a x
  rotation_vacuum : ∀ a, Q.R a Q.vacuum = Q.vacuum
  rotation_field : ∀ a τ v h, P v h → Q.R a * Q.W τ v h = Q.W τ v (Test.shift a h) * Q.R a
  causal : ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), P v h → P u k → Apart h k (GowdyField.cone τ σ) → Commute (Q.W τ v h) (Q.W σ u k)
  signal : ∀ q : ℝ, 0 < q → q < 1 → ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), P v h ∧ P u k ∧ Apart h k (q * GowdyField.cone τ σ) ∧
    ¬ Commute (Q.W τ v h) (Q.W σ u k)
  decoupling : ∀ d : ℝ, 0 < d → ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → ∀ (v : ℕ) (h : Test L) (δ : ℝ), P v h → 0 < δ →
    ∀ S : Q.H 0 →L[ℂ] Q.H 0, (∀ (ρ : ℝ) (u : ℕ) (k : Test L), P u k → |ρ - σ| < δ → Within h k d → ∀ x, S (Q.W ρ u k x) = Q.W ρ u k (S x)) →
      ∀ x, S (Q.W τ v h x) = Q.W τ v h (S x)

section clause

variable (P : ℕ → Test L → Prop) {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (r : ℕ → ℕ)

/-- **`EvolutionClause` for the pairs with `P`.** -/
structure EvolutionClauseOn (θ : ℕ → ℝ → ℝ) (Q : GowdyField L) (Ω : ∀ τ, Q.H τ) : Prop where
  phase_zero : ∀ n, θ n 0 = 0
  reference : Ω 0 = Q.vacuum
  cyclic : ∀ τ, Dense (Submodule.span ℂ (made Q Ω τ '' {u | AdmMade P u}) : Set (Q.H τ))
  matrix : ∀ (τ σ : ℝ) (u u' : List (ℕ × Test L)), AdmMade P u → AdmMade P u' → Tendsto (fun n => ⟪latMade T g θ A (r n) τ u,
    V (r n) τ σ (latMade T g θ A (r n) σ u')⟫_ℂ) atTop (𝓝 ⟪made Q Ω τ u, Q.U τ σ (made Q Ω σ u')⟫_ℂ)
  mixed : ∀ (τ : ℝ) (u : List (ℕ × Test L)) (w : List (Insertion L)), AdmMade P u → AdmWord P w → Tendsto (fun n => ⟪latMade T g θ A (r n) τ u,
    V (r n) τ 0 (latState T L g (r n) A (V (r n)) w)⟫_ℂ) atTop (𝓝 ⟪made Q Ω τ u, Q.U τ 0 (Q.state w)⟫_ℂ)

/-- **`Decouples` for the pairs with `P`.** -/
def DecouplesOn (ρ : ℕ → ℝ) (Q : GowdyField L) : Prop :=
  ∀ (w w' : List (Insertion L)) (v : ℕ) (h : Test L) (η : ℝ), AdmWord P w → AdmWord P w' → P v h → 0 < η → ∃ T0 : ℝ, ∀ τ s : ℝ, T0 ≤ τ → 0 ≤ s → ∀ᶠ n in atTop,
    ‖⟪latState T L g (r n) A (V (r n)) w, latFree T (r n) A (V (r n)) (ρ (r n)) τ s v h (latState T L g (r n) A (V (r n)) w')⟫_ℂ -
      ⟪Q.state w, Q.W (τ + s) v h (Q.state w')⟫_ℂ‖ ≤ η

end clause

/-- **`ClassicalLimit` with the conclusion asked of the even fields only**: the field `2k` has the value of `f k` on the solution. The odd fields are not mentioned. -/
def ClassicalLimitEven (L : ℝ) (f : ℕ → Obs) (Q : ℝ → GowdyField L) : Prop :=
  ∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
    (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
    (∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x)) → (∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x)) →
    (∀ t x, T0 < t → lam (pt t (x + L)) = lam (pt t x)) →
    IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ →
    (∃ g : W, ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (pt τ θ) ∈ tile) →
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (k : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ (2 * k) h (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f k).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I)))

/-! ## 4. The copies are verbatim -/

section faithful

variable {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {Q : GowdyField L}

theorem admWord_true (w : List (Insertion L)) : AdmWord (fun _ _ => True) w := fun _ _ => trivial

theorem admMade_true (u : List (ℕ × Test L)) : AdmMade (fun _ _ => True) u := fun _ _ => trivial

theorem isLimitOn_true : Q.IsLimitOn (fun _ _ => True) T g A V r ↔ Q.IsLimit T g A V r :=
  ⟨fun h w w' => h w w' (admWord_true w) (admWord_true w'), fun h w w' _ _ => h w w'⟩

theorem image_admWord_true : Q.state '' {w | AdmWord (fun _ _ => True) w} = range Q.state := by
  rw [show {w : List (Insertion L) | AdmWord (fun _ _ => True) w} = univ from eq_univ_of_forall admWord_true, image_univ]

theorem slice_admWord_true (σ δ : ℝ) : {w : List (Insertion L) | AdmWord (fun _ _ => True) w ∧ ∀ a ∈ w, |a.1 - σ| < δ} = {w | ∀ a ∈ w, |a.1 - σ| < δ} :=
  Set.ext fun w => and_iff_right (admWord_true w)

/-- **With no restriction the thirteen clauses are those of `GowdyField.Clauses`.** -/
theorem clausesOn_true : Q.ClausesOn (fun _ _ => True) ↔ Q.Clauses := by
  constructor
  · intro h
    exact
      { cyclic := by have := h.cyclic; rwa [image_admWord_true] at this
        evolution_refl := h.evolution_refl
        evolution_comp := h.evolution_comp
        time_continuous := fun v k x => h.time_continuous v k x trivial
        field_continuous := fun τ v x η hη => by
          obtain ⟨m, δ, h1, h2⟩ := h.field_continuous τ v x η hη
          exact ⟨m, δ, h1, fun k hk => h2 k trivial hk⟩
        time_slice := fun σ δ hδ => by have := h.time_slice σ δ hδ; rwa [slice_admWord_true] at this
        rotation_group := h.rotation_group
        rotation_continuous := h.rotation_continuous
        rotation_vacuum := h.rotation_vacuum
        rotation_field := fun a τ v k => h.rotation_field a τ v k trivial
        causal := fun v u k k' τ σ => h.causal v u k k' τ σ trivial trivial
        signal := fun q h0 h1 => by
          obtain ⟨v, u, k, k', τ, σ, -, -, a, b⟩ := h.signal q h0 h1
          exact ⟨v, u, k, k', τ, σ, a, b⟩
        decoupling := fun d hd => by
          obtain ⟨T0, h0⟩ := h.decoupling d hd
          exact ⟨T0, fun τ σ a b v k δ hδ S hS => h0 τ σ a b v k δ trivial hδ S fun ρ u k' _ => hS ρ u k'⟩ }
  · intro h
    exact
      { cyclic := by rw [image_admWord_true]; exact h.cyclic
        evolution_refl := h.evolution_refl
        evolution_comp := h.evolution_comp
        time_continuous := fun v k x _ => h.time_continuous v k x
        field_continuous := fun τ v x η hη => by
          obtain ⟨m, δ, h1, h2⟩ := h.field_continuous τ v x η hη
          exact ⟨m, δ, h1, fun k _ hk => h2 k hk⟩
        time_slice := fun σ δ hδ => by rw [slice_admWord_true]; exact h.time_slice σ δ hδ
        rotation_group := h.rotation_group
        rotation_continuous := h.rotation_continuous
        rotation_vacuum := h.rotation_vacuum
        rotation_field := fun a τ v k _ => h.rotation_field a τ v k
        causal := fun v u k k' τ σ _ _ => h.causal v u k k' τ σ
        signal := fun q h0 h1 => by
          obtain ⟨v, u, k, k', τ, σ, a, b⟩ := h.signal q h0 h1
          exact ⟨v, u, k, k', τ, σ, trivial, trivial, a, b⟩
        decoupling := fun d hd => by
          obtain ⟨T0, h0⟩ := h.decoupling d hd
          exact ⟨T0, fun τ σ a b v k δ _ hδ S hS => h0 τ σ a b v k δ hδ S fun ρ u k' => hS ρ u k' trivial⟩ }

theorem image_admMade_true {Ω : ∀ τ, Q.H τ} (τ : ℝ) : made Q Ω τ '' {u | AdmMade (fun _ _ => True) u} = range (made Q Ω τ) := by
  rw [show {u : List (ℕ × Test L) | AdmMade (fun _ _ => True) u} = univ from eq_univ_of_forall admMade_true, image_univ]

theorem evolutionClauseOn_true {θ : ℕ → ℝ → ℝ} {Ω : ∀ τ, Q.H τ} :
    EvolutionClauseOn (fun _ _ => True) T g A V r θ Q Ω ↔ EvolutionClause T g A V r θ Q Ω :=
  ⟨fun h => ⟨h.phase_zero, h.reference, fun τ => by have := h.cyclic τ; rwa [image_admMade_true] at this,
      fun τ σ u u' => h.matrix τ σ u u' (admMade_true u) (admMade_true u'), fun τ u w => h.mixed τ u w (admMade_true u) (admWord_true w)⟩,
    fun h => ⟨h.phase_zero, h.reference, fun τ => by rw [image_admMade_true]; exact h.cyclic τ,
      fun τ σ u u' _ _ => h.matrix τ σ u u', fun τ u w _ _ => h.mixed τ u w⟩⟩

theorem decouplesOn_true {ρ : ℕ → ℝ} : DecouplesOn (fun _ _ => True) T g A V r ρ Q ↔ Decouples T g A V r ρ Q :=
  ⟨fun h w w' v k η hη => h w w' v k η (admWord_true w) (admWord_true w') trivial hη, fun h w w' v k η _ _ _ hη => h w w' v k η hη⟩

/-- The classical limit of a family whose fields `2k` and `2k + 1` both stand for `f k` gives that of the even fields. -/
theorem classicalLimitEven_of_double {f : ℕ → Obs} {F : ℝ → GowdyField L} (H : ClassicalLimit L (fun v => f (v / 2)) F) : ClassicalLimitEven L f F :=
  fun P P' lam T0 τ₀ τ₁ a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    obtain ⟨x, hx, h⟩ := H P P' lam T0 τ₀ τ₁ a1 a2 a3 a4 a5 a6 a7 a8 a9
    refine ⟨x, hx, fun τ hτ k k' => ?_⟩
    have := h τ hτ (2 * k) k'
    simpa only [show 2 * k / 2 = k by omega] using this

/-! ## 5. Monotonicity -/

variable {P P' : ℕ → Test L → Prop} (hP : ∀ v h, P v h → P' v h)
include hP

theorem AdmWord.mono {w : List (Insertion L)} (h : AdmWord P w) : AdmWord P' w := fun a ha => hP _ _ (h a ha)

theorem AdmMade.mono {u : List (ℕ × Test L)} (h : AdmMade P u) : AdmMade P' u := fun a ha => hP _ _ (h a ha)

theorem isLimitOn_mono (h : Q.IsLimitOn P' T g A V r) : Q.IsLimitOn P T g A V r := fun w w' a b => h w w' (a.mono hP) (b.mono hP)

theorem decouplesOn_mono {ρ : ℕ → ℝ} (h : DecouplesOn P' T g A V r ρ Q) : DecouplesOn P T g A V r ρ Q :=
  fun w w' v k η a b c hη => h w w' v k η (a.mono hP) (b.mono hP) (hP _ _ c) hη

/-- **`EvolutionClauseOn P'` gives `EvolutionClauseOn P` but for `cyclic`**, which has to be supplied. -/
theorem EvolutionClauseOn.mono {θ : ℕ → ℝ → ℝ} {Ω : ∀ τ, Q.H τ} (h : EvolutionClauseOn P' T g A V r θ Q Ω)
    (hc : ∀ τ, Dense (Submodule.span ℂ (made Q Ω τ '' {u | AdmMade P u}) : Set (Q.H τ))) : EvolutionClauseOn P T g A V r θ Q Ω :=
  ⟨h.phase_zero, h.reference, hc, fun τ σ u u' a b => h.matrix τ σ u u' (a.mono hP) (b.mono hP), fun τ u w a b => h.mixed τ u w (a.mono hP) (b.mono hP)⟩

/-- **`ClausesOn P'` gives nine of the thirteen fields of `ClausesOn P`.** The other four, `cyclic`, `time_slice`, `signal`, `decoupling`, have to be supplied. -/
theorem _root_.RH.GravityLaw.Root.GowdyField.ClausesOn.mono (h : Q.ClausesOn P')
    (h1 : Dense (Submodule.span ℂ (Q.state '' {w | AdmWord P w}) : Set (Q.H 0)))
    (h2 : ∀ (σ δ : ℝ), 0 < δ → Dense (Submodule.span ℂ (Q.state '' {w | AdmWord P w ∧ ∀ a ∈ w, |a.1 - σ| < δ}) : Set (Q.H 0)))
    (h3 : ∀ q : ℝ, 0 < q → q < 1 → ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), P v h ∧ P u k ∧ Apart h k (q * GowdyField.cone τ σ) ∧
      ¬ Commute (Q.W τ v h) (Q.W σ u k))
    (h4 : ∀ d : ℝ, 0 < d → ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → ∀ (v : ℕ) (h : Test L) (δ : ℝ), P v h → 0 < δ →
      ∀ S : Q.H 0 →L[ℂ] Q.H 0, (∀ (ρ : ℝ) (u : ℕ) (k : Test L), P u k → |ρ - σ| < δ → Within h k d → ∀ x, S (Q.W ρ u k x) = Q.W ρ u k (S x)) →
        ∀ x, S (Q.W τ v h x) = Q.W τ v h (S x)) : Q.ClausesOn P where
  cyclic := h1
  evolution_refl := h.evolution_refl
  evolution_comp := h.evolution_comp
  time_continuous v k x a := h.time_continuous v k x (hP _ _ a)
  field_continuous τ v x η hη := by
    obtain ⟨m, δ, a, b⟩ := h.field_continuous τ v x η hη
    exact ⟨m, δ, a, fun k hk => b k (hP _ _ hk)⟩
  time_slice := h2
  rotation_group := h.rotation_group
  rotation_continuous := h.rotation_continuous
  rotation_vacuum := h.rotation_vacuum
  rotation_field a τ v k b := h.rotation_field a τ v k (hP _ _ b)
  causal v u k k' τ σ a b := h.causal v u k k' τ σ (hP _ _ a) (hP _ _ b)
  signal := h3
  decoupling := h4

/-- The other way: density over the words with `P` gives density over the words with `P'`. -/
theorem dense_mono (h : Dense (Submodule.span ℂ (Q.state '' {w | AdmWord P w}) : Set (Q.H 0))) :
    Dense (Submodule.span ℂ (Q.state '' {w | AdmWord P' w}) : Set (Q.H 0)) :=
  h.mono (Submodule.span_mono (image_mono fun _ hw => AdmWord.mono hP hw))

/-- The other way: a pair with `P` that does not commute is a pair with `P'`. -/
theorem signal_mono {q : ℝ} (h : ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), P v h ∧ P u k ∧ Apart h k (q * GowdyField.cone τ σ) ∧ ¬ Commute (Q.W τ v h) (Q.W σ u k)) :
    ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), P' v h ∧ P' u k ∧ Apart h k (q * GowdyField.cone τ σ) ∧ ¬ Commute (Q.W τ v h) (Q.W σ u k) := by
  obtain ⟨v, u, k, k', τ, σ, a, b, c⟩ := h
  exact ⟨v, u, k, k', τ, σ, hP _ _ a, hP _ _ b, c⟩

end faithful

/-! ## 6. The renormalisation and the insertions -/

/-- **The condition on the renormalisation and the insertions.** The insertions of the fields `2k` and `2k + 1` both tend to `f k` as `ħ → 0` at each number of points; the coupling factor is in the
window; the slope of the even ones is bounded in the number of points, that of the odd ones by `C/√(ħ Z)`. -/
structure RenSplit (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (f : ℕ → Obs) : Prop where
  ren : Renormalised' Z A (fun v => f (v / 2))
  window : InWindow Z
  classical : ∀ ħ, 0 < ħ → ∀ k, ∃ C : ℝ, ∀ n, Slope C (A ħ n (2 * k))
  unit : ∀ ħ, 0 < ħ → ∀ k, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A ħ n (2 * k + 1))

/-- **The insertions**: the observable itself for an even field number, the observable divided by `√Z` for an odd one. -/
def splitObs (Z : ℝ → ℕ → ℝ) (f : ℕ → Obs) (ħ : ℝ) (n v : ℕ) : Obs := if Even v then f (v / 2) else scaleObs (1 / √(Z ħ n)) (f (v / 2))

theorem splitObs_even (Z : ℝ → ℕ → ℝ) (f : ℕ → Obs) (ħ : ℝ) (n k : ℕ) : splitObs Z f ħ n (2 * k) = f k := by
  rw [splitObs, if_pos (even_two_mul k), show 2 * k / 2 = k by omega]

theorem splitObs_odd (Z : ℝ → ℕ → ℝ) (f : ℕ → Obs) (ħ : ℝ) (n k : ℕ) : splitObs Z f ħ n (2 * k + 1) = scaleObs (1 / √(Z ħ n)) (f k) := by
  rw [splitObs, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)), show (2 * k + 1) / 2 = k by omega]

/-- **Every factor in the window with the right limit as `ħ → 0` is allowed, with the insertions `f k` and `f k/√Z`.** -/
theorem renSplit_unit {Z : ℝ → ℕ → ℝ} (h0 : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) (h1 : ∀ n, Tendsto (fun ħ => Z ħ n) (𝓝[>] 0) (𝓝 1)) (hW : InWindow Z) {f : ℕ → Obs}
    (hf : ∀ v, ∃ C, Slope C (f v)) : RenSplit Z (splitObs Z f) f where
  ren :=
    { Z_pos := h0
      Z_classical := h1
      A_classical := by
        refine ⟨fun ħ n v => if Even v then 1 else 1 / √(Z ħ n), fun _ _ _ => 0, fun _ _ v => f (v / 2), fun ħ hħ n v => ?_, fun n v => ?_,
          fun _ _ => tendsto_const_nhds, fun ħ _ n v z => ?_, fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by rwa [sub_self, abs_zero]⟩⟩
        · have := h0 ħ hħ n
          dsimp only
          split_ifs <;> positivity
        · by_cases hv : Even v
          · simp only [if_pos hv]; exact tendsto_const_nhds
          · simp only [if_neg hv]; simpa using ((h1 n).sqrt).inv₀ (by simp)
        · by_cases hv : Even v
          · simp only [splitObs, if_pos hv, one_mul, add_zero]
          · simp only [splitObs, if_neg hv, scaleObs_apply, add_zero] }
  window := hW
  classical ħ _ k := by
    obtain ⟨C, hC⟩ := hf k
    exact ⟨C, fun n => by rwa [splitObs_even]⟩
  unit ħ hħ k := by
    obtain ⟨C, hC⟩ := hf k
    refine ⟨√ħ * C, fun n => ?_⟩
    have h := hC.scale (c := 1 / √(Z ħ n)) (by positivity)
    have e : √ħ * C / √(ħ * Z ħ n) = 1 / √(Z ħ n) * C := by
      have := h0 ħ hħ n
      rw [Real.sqrt_mul hħ.le]; field_simp
    rwa [splitObs_odd, e]

/-- **`RenSplit` is not empty**: the logarithmic point. -/
theorem renSplit_zLog : ∃ f : ℕ → Obs, Separating f ∧ RenSplit zLog (splitObs zLog f) f := by
  obtain ⟨f, hf, hs⟩ := exists_separating_slope
  exact ⟨f, hf, renSplit_unit (fun _ hħ n => zLog_pos hħ n) (zLog_renormalised' f).Z_classical zLog_window hs⟩

/-! ## 7. The statement -/

/-- **The quantised Gowdy wave map exists, with the average over the circle treated apart**: `GowdyExistenceWith` (`Statement.lean`), clause for clause, with `RenSplit` for the condition on the renormalisation, every
clause restricted to the admissible pairs `Adm`, and the classical limit asked of the even fields. Not known to be satisfiable. -/
def GowdyExistenceSplit {κ : Type*} (T : WaveSystem κ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
    Separating f ∧ RenSplit Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimitOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).ClausesOn Adm ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClauseOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          DecouplesOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧
        ClassicalLimitEven L f Q

/-- **The window statement with the average over the circle treated apart.** A statement, not a theorem; not known to be satisfiable. -/
def RootIISplit : Prop := ∀ T : WaveSystem ℕ, CircleExistence T ∧ GowdyExistenceSplit T

/-! ## 8. What the statement does not ask: the odd fields may be unscaled -/

/-- **`RenSplit` allows the unscaled observable for both parities**, for any `Z` in the window: the slope `C/√(ħ Z)` is an upper bound. -/
theorem renSplit_plain {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (h : Renormalised' Z A f) (hW : InWindow Z)
    (hA : ∀ ħ, 0 < ħ → ∀ v, ∃ C : ℝ, ∀ n, Slope C (A ħ n v)) : RenSplit Z (fun ħ n v => A ħ n (v / 2)) f where
  ren :=
    { Z_pos := h.Z_pos
      Z_classical := h.Z_classical
      A_classical := by
        obtain ⟨ζ, c, B, h1, h2, h3, h4, h5⟩ := h.A_classical
        refine ⟨fun ħ n v => ζ ħ n (v / 2), fun ħ n v => c ħ n (v / 2), fun ħ n v => B ħ n (v / 2), fun ħ hħ n v => h1 ħ hħ n _, fun n v => h2 n _,
          fun n v => h3 n _, fun ħ hħ n v z => h4 ħ hħ n _ z, fun ε hε => ?_⟩
        obtain ⟨δ, a, b⟩ := h5 ε hε
        exact ⟨δ, a, fun ħ u1 u2 n v z => b ħ u1 u2 n _ z⟩ }
  window := hW
  classical ħ hħ k := by
    obtain ⟨C, hC⟩ := hA ħ hħ k
    exact ⟨C, fun n => by simpa only [show 2 * k / 2 = k by omega] using hC n⟩
  unit ħ hħ k := by
    obtain ⟨C, hC⟩ := hA ħ hħ k
    obtain ⟨M, hM⟩ := (hW ħ hħ).1.bddAbove_range
    refine ⟨|C| * √(ħ * M), fun n => ?_⟩
    have hp := mul_pos hħ (h.Z_pos ħ hħ n)
    have hs : 0 < √(ħ * Z ħ n) := Real.sqrt_pos.2 hp
    have h1 : C ≤ |C| * √(ħ * M) / √(ħ * Z ħ n) := by
      rw [le_div_iff₀ hs]
      have h2 : √(ħ * Z ħ n) ≤ √(ħ * M) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) hħ.le)
      exact mul_le_mul (le_abs_self C) h2 hs.le (abs_nonneg C)
    obtain ⟨a, a1, a2, a3⟩ := hC n
    exact ⟨a, a1, fun z hz => by simpa only [show (2 * k + 1) / 2 = k by omega] using a2 z hz, fun z => ⟨(a3 z).1.trans h1, (a3 z).2.trans h1⟩⟩

/-- The field with every field number used twice: `2k` and `2k + 1` are both the old `k`. -/
def twice (Q : GowdyField L) : GowdyField L where
  H := Q.H
  normed := Q.normed
  inner := Q.inner
  complete := Q.complete
  vacuum := Q.vacuum
  φ τ v h := Q.φ τ (v / 2) h
  U := Q.U
  R := Q.R

/-- The word with the old numbers. -/
def halfWord (w : List (Insertion L)) : List (Insertion L) := w.map fun a => (a.1, a.2.1 / 2, a.2.2)

/-- The word with the even numbers. -/
def evenWord (w : List (Insertion L)) : List (Insertion L) := w.map fun a => (a.1, 2 * a.2.1, a.2.2)

def halfMade (u : List (ℕ × Test L)) : List (ℕ × Test L) := u.map fun a => (a.1 / 2, a.2)

def evenMade (u : List (ℕ × Test L)) : List (ℕ × Test L) := u.map fun a => (2 * a.1, a.2)

theorem half_evenWord (w : List (Insertion L)) : halfWord (evenWord w) = w := by
  rw [halfWord, evenWord, List.map_map]
  exact (List.map_congr_left fun a _ => by simp).trans (List.map_id w)

theorem half_evenMade (u : List (ℕ × Test L)) : halfMade (evenMade u) = u := by
  rw [halfMade, evenMade, List.map_map]
  exact (List.map_congr_left fun a _ => by simp).trans (List.map_id u)

theorem admWord_evenWord (w : List (Insertion L)) : AdmWord Adm (evenWord w) := fun a ha => by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact Or.inl (even_two_mul _)

theorem admMade_evenMade (u : List (ℕ × Test L)) : AdmMade Adm (evenMade u) := fun a ha => by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact Or.inl (even_two_mul _)

theorem twice_state (Q : GowdyField L) (w : List (Insertion L)) : (twice Q).state w = Q.state (halfWord w) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Q.W a.1 (a.2.1 / 2) a.2.2) ih

theorem twice_made (Q : GowdyField L) (Ω : ∀ τ, Q.H τ) (τ : ℝ) (u : List (ℕ × Test L)) : made (twice Q) Ω τ u = made Q Ω τ (halfMade u) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (Q.φ τ (a.1 / 2) a.2) ih

theorem twice_latState {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ) (n : ℕ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (w : List (Insertion L)) :
    latState T L g n (fun τ n v => A τ n (v / 2)) V w = latState T L g n A V (halfWord w) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (latField L n A V (a.1, a.2.1 / 2, a.2.2)) ih

theorem twice_latMade {κ : Type*} (T : WaveSystem κ) (g θ : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (n : ℕ) (τ : ℝ) (u : List (ℕ × Test L)) :
    latMade T g θ (fun τ n v => A τ n (v / 2)) n τ u = latMade T g θ A n τ (halfMade u) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (phaseU (smear L (A τ) n (a.1 / 2) a.2)) ih

theorem twice_W_even (Q : GowdyField L) (τ : ℝ) (k : ℕ) (h : Test L) : (twice Q).W τ (2 * k) h = Q.W τ k h := by
  show Q.W τ (2 * k / 2) h = _
  rw [show 2 * k / 2 = k by omega]

/-- **The clauses for the admissible pairs hold for the field with every number used twice**: the even fields alone are all the old fields, with all test functions. -/
theorem twice_clausesOn {Q : GowdyField L} (h : Q.Clauses) : (twice Q).ClausesOn Adm where
  cyclic := by
    refine h.cyclic.mono (Submodule.span_mono ?_)
    rintro _ ⟨w, rfl⟩
    exact ⟨evenWord w, admWord_evenWord w, by rw [twice_state, half_evenWord]⟩
  evolution_refl := h.evolution_refl
  evolution_comp := h.evolution_comp
  time_continuous v k x _ := h.time_continuous (v / 2) k x
  field_continuous τ v x η hη := by
    obtain ⟨m, δ, a, b⟩ := h.field_continuous τ (v / 2) x η hη
    exact ⟨m, δ, a, fun k _ hk => b k hk⟩
  time_slice σ δ hδ := by
    refine (h.time_slice σ δ hδ).mono (Submodule.span_mono ?_)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨evenWord w, ⟨admWord_evenWord w, fun a ha => ?_⟩, by rw [twice_state, half_evenWord]⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hw b hb
  rotation_group := h.rotation_group
  rotation_continuous := h.rotation_continuous
  rotation_vacuum := h.rotation_vacuum
  rotation_field a τ v k _ := h.rotation_field a τ (v / 2) k
  causal v u k k' τ σ _ _ := h.causal (v / 2) (u / 2) k k' τ σ
  signal q h0 h1 := by
    obtain ⟨v, u, k, k', τ, σ, a, b⟩ := h.signal q h0 h1
    exact ⟨2 * v, 2 * u, k, k', τ, σ, Or.inl (even_two_mul v), Or.inl (even_two_mul u), a, by rw [twice_W_even, twice_W_even]; exact b⟩
  decoupling d hd := by
    obtain ⟨T0, h0⟩ := h.decoupling d hd
    refine ⟨T0, fun τ σ a b v k δ _ hδ S hS => h0 τ σ a b (v / 2) k δ hδ S fun ρ u k' c1 c2 x => ?_⟩
    have := hS ρ (2 * u) k' (Or.inl (even_two_mul u)) c1 c2 x
    rwa [twice_W_even] at this

/-- **`GowdyExistenceSplit` follows from `GowdyExistenceWith` with slopes bounded in the number of points, inside the window**: use every field twice. So the split statement permits the odd
fields to be in units `√(ħ Z)` and does not demand it. Conditional on that existence, which is not known. -/
theorem GowdyExistenceWith.split {κ : Type*} {T : WaveSystem κ}
    (H : GowdyExistenceWith (fun Z A f => Renormalised' Z A f ∧ InWindow Z ∧ ∀ ħ, 0 < ħ → ∀ v, ∃ C : ℝ, ∀ n, Slope C (A ħ n v)) T) : GowdyExistenceSplit T := fun L hL => by
  obtain ⟨f, Z, A, V, h1, ⟨h2, h3, h4⟩, h5, h6⟩ := H L hL
  refine ⟨f, Z, fun ħ n v => A ħ n (v / 2), V, h1, renSplit_plain h2 h3 h4, h5, fun p hp => ?_⟩
  obtain ⟨Q, h7, h8⟩ := h6 p hp
  refine ⟨fun ħ => twice (Q ħ), fun ħ hħ => ?_, ?_⟩
  · obtain ⟨q, hq, a, b, ⟨θ, Ω, c⟩, d⟩ := h7 ħ hħ
    refine ⟨q, hq, fun w w' _ _ => ?_, twice_clausesOn b, ⟨θ, Ω, c.phase_zero, c.reference, fun τ => ?_, fun τ σ u u' _ _ => ?_, fun τ u w _ _ => ?_⟩,
      fun w w' v k η _ _ _ hη => ?_⟩
    · rw [twice_state, twice_state]
      exact (a (halfWord w) (halfWord w')).congr fun n => by rw [← twice_latState, ← twice_latState]
    · refine (c.cyclic τ).mono (Submodule.span_mono ?_)
      rintro _ ⟨u, rfl⟩
      exact ⟨evenMade u, admMade_evenMade u, by rw [twice_made, half_evenMade]⟩
    · rw [twice_made, twice_made]
      exact (c.matrix τ σ (halfMade u) (halfMade u')).congr fun n => by rw [← twice_latMade, ← twice_latMade]
    · rw [twice_made, twice_state]
      exact (c.mixed τ (halfMade u) (halfWord w)).congr fun n => by rw [← twice_latMade, ← twice_latState]
    · obtain ⟨T0, h0⟩ := d (halfWord w) (halfWord w') (v / 2) k η hη
      refine ⟨T0, fun τ s hτ hs => (h0 τ s hτ hs).mono fun n hn => ?_⟩
      rw [twice_state, twice_state, twice_latState T (gRen Z ħ) _ (fun _ => A ħ), twice_latState T (gRen Z ħ) _ (fun _ => A ħ)]
      exact hn
  · intro P P' lam T0 τ₀ τ₁ a1 a2 a3 a4 a5 a6 a7 a8 a9
    obtain ⟨x, hx, h⟩ := h8 P P' lam T0 τ₀ τ₁ a1 a2 a3 a4 a5 a6 a7 a8 a9
    refine ⟨x, hx, fun τ hτ k k' => (h τ hτ k k').congr fun ħ => ?_⟩
    rw [twice_W_even]
    rfl

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.meanZero_zero
#print axioms RH.GravityLaw.RootIILimit.meanZero_shift
#print axioms RH.GravityLaw.RootIILimit.meanZero_D
#print axioms RH.GravityLaw.RootIILimit.MeanZero.add
#print axioms RH.GravityLaw.RootIILimit.MeanZero.smul
#print axioms RH.GravityLaw.RootIILimit.meanZero_constTest
#print axioms RH.GravityLaw.RootIILimit.adm_even
#print axioms RH.GravityLaw.RootIILimit.not_adm_constTest
#print axioms RH.GravityLaw.RootIILimit.adm_shift
#print axioms RH.GravityLaw.RootIILimit.isLimitOn_true
#print axioms RH.GravityLaw.RootIILimit.clausesOn_true
#print axioms RH.GravityLaw.RootIILimit.evolutionClauseOn_true
#print axioms RH.GravityLaw.RootIILimit.decouplesOn_true
#print axioms RH.GravityLaw.RootIILimit.classicalLimitEven_of_double
#print axioms RH.GravityLaw.RootIILimit.isLimitOn_mono
#print axioms RH.GravityLaw.RootIILimit.decouplesOn_mono
#print axioms RH.GravityLaw.RootIILimit.EvolutionClauseOn.mono
#print axioms RH.GravityLaw.Root.GowdyField.ClausesOn.mono
#print axioms RH.GravityLaw.RootIILimit.dense_mono
#print axioms RH.GravityLaw.RootIILimit.signal_mono
#print axioms RH.GravityLaw.RootIILimit.renSplit_unit
#print axioms RH.GravityLaw.RootIILimit.renSplit_zLog
#print axioms RH.GravityLaw.RootIILimit.RootIISplit
#print axioms RH.GravityLaw.RootIILimit.renSplit_plain
#print axioms RH.GravityLaw.RootIILimit.twice_clausesOn
#print axioms RH.GravityLaw.RootIILimit.GowdyExistenceWith.split
