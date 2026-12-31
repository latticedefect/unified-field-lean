import Vendor.Whole.Dec30.ShannonGravity.StateCount
import Vendor.Whole.Dec25.RootIILimit.ActionHeatSides

/-!
# The free field from the linear lattice, and the hole's two levels from the areas of its two horizons

Tom, 2026-12-30: "Derive the levels", "Try to get the free field and its two levels from the quantised lattice".

**In plain words.** A ring of springs has as many ways to hold a given energy as a string has, once it has enough springs. A hole has two horizons; half the sum and half the difference of their areas say how
much energy goes round the ring each way.

**Same as** (what was there, by its formula):
* `S_L + S_R = A₊/4`, `S_L − S_R = A₋/4`, `S_L = 2πμ²`, `S_R = πμE`: `sides_of_readings` (`ActionHeatSides.lean`), from the hole's Gowdy fields. `sides_add` there is `area_eq_levels` of `StateCount.lean`,
  and `sides_cosh` is most of `area_ladder` of `LadderCount.lean`.
* `2πT_L`, `2πT_R` are half the sum and half the difference of `r₊/a`, `r₋/a`, whose product is one: `RH.HoleComplexTime.temps_from_horizons`; from the fields, `temps_of_readings`.
* the modes of the linear Gowdy lattice, `latW → contW`: `tendsto_latW` (`PlanckLattice.lean`).

**The field.** `upStates`, `dnStates`: the numbers of quanta in the modes of the linear lattice of `n + 1` points that move one way and the other, up to an energy. **`lattice_up`**, **`lattice_dn`**: for every
energy, from some number of points on, there are exactly as many as the free field has. **`hole_on_lattice`**: so the pairs of states of `StateCount.lean` are states of the lattice, and
**`area_on_lattice`**: the logarithm of their number is between `(1 − ε) A/4` and `A/4` for all large `M`, every spin, every length and time, and every large number of points.

**The levels.** **`levels_from_areas`**: if the two directions of one field carry the sum `A₊/4` and the difference `A₋/4`, the levels are `6((A₊ + A₋)/16π)²` and `6((A₊ − A₋)/16π)²`, and no others.
**`levels_of_readings`**: in the readings of the hole's Gowdy fields at its two horizons these are `6μ⁴` and `(3/2)(μE)²`, the `upLevel` and `dnLevel` of `StateCount.lean`; they differ by `6J²`.
**`circle_of_readings`**: with the temperatures `T_R = κ₊/2πΩ₊` and `T_L = T_R (κ₋ + κ₊)/(κ₋ − κ₊)` read from the same fields, the level `L²T²/24` of a circle of length `L`
(`level_at_temperature`) is the hole's in one direction exactly when `L = 2π · 12J`, and in the other direction exactly when `L = 2π · 12J`. So `12J` is not put in here: it is the length of the
circle, and both directions give the same one.

**What it teaches.** The number `12J` belongs to the pair of horizons: it is the one circle on which both directions have the hole's levels at the hole's temperatures. And the energy does not match: the energy
of the hole's metric is `E = 2√(M² − a²)`, while the right-moving level on that circle has the energy `(3/2)(μE)²/12J = μE²/8a` (by the formulas here, not a theorem). The two are equal only when `μE = 8a`, so
the hole's levels are not the energy of its Gowdy metric put on the circle, and a state of the lattice with the hole's energy is not by that a state at the hole's levels.

**What is still put in.** (1) That the inner horizon's area is the difference of the two directions; nothing on the lattice says so. (2) That there is one field. `cN` is all that is fixed, so with `c`
fields the levels are divided by `c`; the lattice's own field has two components (its points are points of the half-plane). (3) The lattice here is the linear one, a list of modes (`SpeedFree.lean`: the
passage from the quantised field to the modes is not formalised). The interacting lattice (`lamN`) does not have them next to its lowest state: its first gap stays bounded however strong the coupling
(`RH.StiffLattice.gap_bounded`), so its first excited state is not a vibration that goes up with the coupling. That it has them higher up is not proved, and that a state of it is the hole is not proved. Item C5
stays open.

**Triviality check.** `lattice_up` is the convergence of finitely many frequencies. `levels_from_areas` is two linear equations and a square. The content of `circle_of_readings` is `S_L/T_L = S_R/T_R` on the hole.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.StateCount

open Filter Topology Set RH.FabricEntropy RH.KerrCFT RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior RH.GravityLaw.KerrMirror
open RH.GravityLaw.RootIILimit RH.GravityLaw.RootIILimit.Planck RH.GravityLaw.RootIILimit.Heat RH.GravityLaw.RootIILimit.Free

/-! ## 1. The free field from the linear lattice -/

theorem system_eng : System eng := ⟨⟨0, by simp [eng]⟩, eng_nonneg, fun _ ht => summable_eng ht⟩

theorem count_one (N : ℝ) : count one N = count eng N := by
  have e : {n : Fin 1 → ℕ →₀ ℕ | one n ≤ N} = (fun f : ℕ →₀ ℕ => fun _ : Fin 1 => f) '' {f | eng f ≤ N} := by
    ext n
    constructor
    · intro h
      refine ⟨n 0, ?_, funext fun i => by rw [Subsingleton.elim i 0]⟩
      have h : one n ≤ N := h
      simpa [one, engC] using h
    · rintro ⟨f, hf, rfl⟩
      have hf : eng f ≤ N := hf
      show one _ ≤ N
      simpa [one, engC] using hf
  rw [count, e, Set.ncard_image_of_injective _ fun f g h => congrFun h 0, count]

/-- The unit of energy on a circle of length `L` at the time `τ`. -/
def unit (L τ : ℝ) : ℝ := 2 * Real.pi / L * Real.exp (-τ)

theorem contW_eq (L τ : ℝ) (k : ℕ) : contW L τ k = unit L τ * ((k : ℝ) + 1) := by unfold contW unit; ring

/-- The energy of the numbers of quanta `f` in the modes `1, 2, …` of the linear lattice of `n + 1` points. -/
def latUp (L τ : ℝ) (n : ℕ) (f : ℕ →₀ ℕ) : ℝ := f.sum fun j m => latW L τ n (j + 1) * m

/-- The energy of the numbers of quanta `f` in the modes `n, n − 1, …`, which move the other way. -/
def latDn (L τ : ℝ) (n : ℕ) (f : ℕ →₀ ℕ) : ℝ := f.sum fun j m => latW L τ n (n - j) * m

/-- The states of the linear lattice moving one way, up to the energy `E`: the modes `k` with `2k ≤ n + 1` (`upSum`). -/
def upStates (L τ : ℝ) (n : ℕ) (E : ℝ) : Set (ℕ →₀ ℕ) := {f | (∀ j ∈ f.support, 2 * (j + 1) ≤ n + 1) ∧ latUp L τ n f ≤ E}

/-- The states moving the other way: the modes `k = n − j` with `n + 1 < 2k` (`downSum`). -/
def dnStates (L τ : ℝ) (n : ℕ) (E : ℝ) : Set (ℕ →₀ ℕ) := {f | (∀ j ∈ f.support, 2 * (j + 1) < n + 1) ∧ latDn L τ n f ≤ E}

section field

variable {L : ℝ} (hL : 0 < L) (τ : ℝ)
include hL

theorem unit_pos : 0 < unit L τ := by unfold unit; have := Real.pi_pos; positivity

/-- **From some number of points on the lattice's states up to `E` are the free field's**, for modes that are there and are eventually all there. -/
theorem states_eq {P : ℕ → ℕ → Prop} (h1 : ∀ n j, P n j → 2 * (j + 1) ≤ n + 1) (h2 : ∀ j, ∀ᶠ n in atTop, P n j) (E : ℝ) :
    ∀ᶠ n in atTop, {f : ℕ →₀ ℕ | (∀ j ∈ f.support, P n j) ∧ latUp L τ n f ≤ E} = {f | eng f ≤ E / unit L τ} := by
  have hu := unit_pos hL τ
  have hx := Real.exp_pos (-τ)
  have hv : 0 < 4 / L * Real.exp (-τ) := by positivity
  have hi : ∀ n j : ℕ, latW L τ n (j + 1) ≤ unit L τ * ((j : ℝ) + 1) := fun n j => by
    have h := mul_le_mul_of_nonneg_right (latFreq_le hL (n := n) (k := j + 1)) hx.le
    calc latW L τ n (j + 1) = latFreq L n (j + 1) * Real.exp (-τ) := rfl
      _ ≤ _ := h
      _ = _ := by unfold unit; push_cast; ring
  have lo : ∀ n j : ℕ, 2 * (j + 1) ≤ n + 1 → 4 / L * Real.exp (-τ) * ((j : ℝ) + 1) ≤ latW L τ n (j + 1) := fun n j hj => by
    have h := mul_le_mul_of_nonneg_right (latFreq_ge hL hj) hx.le
    calc 4 / L * Real.exp (-τ) * ((j : ℝ) + 1) = 4 / L * ((j + 1 : ℕ) : ℝ) * Real.exp (-τ) := by push_cast; ring
      _ ≤ _ := h
      _ = _ := rfl
  have up : ∀ (n : ℕ) (f : ℕ →₀ ℕ), latUp L τ n f ≤ unit L τ * eng f := fun n f => by
    rw [latUp, eng, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hi n j) (Nat.cast_nonneg _)
  have dn : ∀ (n : ℕ) (f : ℕ →₀ ℕ), (∀ j ∈ f.support, 2 * (j + 1) ≤ n + 1) → 4 / L * Real.exp (-τ) * eng f ≤ latUp L τ n f := fun n f hf => by
    rw [latUp, eng, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lo n j (hf j hj)) (Nat.cast_nonneg _)
  -- the modes that a state of energy `E` can use
  have ev1 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (⌈E / unit L τ⌉₊ + 1), P n j := (Finset.eventually_all _).2 fun j _ => h2 j
  -- the states that could be on the wrong side
  have ev2 : ∀ᶠ n in atTop, ∀ f ∈ {f : ℕ →₀ ℕ | eng f ≤ E / (4 / L * Real.exp (-τ))}, E < unit L τ * eng f → E < latUp L τ n f := by
    refine (eventually_all_finite (finite_upTo system_eng _)).2 fun f _ => ?_
    by_cases hf : E < unit L τ * eng f
    · have lim : Tendsto (fun n => latUp L τ n f) atTop (𝓝 (unit L τ * eng f)) := by
        have e : unit L τ * eng f = ∑ j ∈ f.support, contW L τ j * (f j : ℝ) := by
          rw [eng, Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [contW_eq]; ring
        rw [e]
        exact tendsto_finsetSum _ fun j _ => (tendsto_latW hL τ j).mul_const _
      filter_upwards [lim.eventually (lt_mem_nhds hf)] with n hn _ using hn
    · exact Eventually.of_forall fun n h => absurd h hf
  filter_upwards [ev1, ev2] with n k1 k2
  ext f
  constructor
  · rintro ⟨g1, g2⟩
    have g3 := dn n f fun j hj => h1 n j (g1 j hj)
    have g4 : eng f ≤ E / (4 / L * Real.exp (-τ)) := by rw [le_div_iff₀' hv]; exact g3.trans g2
    show eng f ≤ E / unit L τ
    rw [le_div_iff₀' hu]
    by_contra hcon
    exact absurd (k2 f g4 (not_le.1 hcon)) (not_lt.2 g2)
  · intro g
    have g : eng f ≤ E / unit L τ := g
    refine ⟨fun j hj => k1 j (Finset.mem_range.2 ?_), (up n f).trans ((le_div_iff₀' hu).1 g)⟩
    have g5 : (j : ℝ) + 1 ≤ eng f := by
      have g6 : (1 : ℝ) ≤ f j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
      have g7 := Finset.single_le_sum (f := fun j : ℕ => ((j : ℝ) + 1) * (f j : ℝ)) (fun i _ => by positivity) hj
      exact le_trans (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) g7
    have g8 : (j : ℝ) < (⌈E / unit L τ⌉₊ + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil (E / unit L τ)]
    exact_mod_cast g8

/-- **One way.** From some number of points on, the lattice has exactly as many states moving one way up to `E` as the free field. -/
theorem lattice_up (E : ℝ) : ∀ᶠ n in atTop, (upStates L τ n E).ncard = count eng (E / unit L τ) := by
  have h := states_eq hL τ (P := fun n j => 2 * (j + 1) ≤ n + 1) (fun _ _ h => h) (fun j => by filter_upwards [eventually_ge_atTop (2 * (j + 1))] with n hn; omega) E
  filter_upwards [h] with n hn
  rw [count, ← hn, upStates]

/-- **The other way.** -/
theorem lattice_dn (E : ℝ) : ∀ᶠ n in atTop, (dnStates L τ n E).ncard = count eng (E / unit L τ) := by
  have h := states_eq hL τ (P := fun n j => 2 * (j + 1) < n + 1) (fun _ _ h => h.le) (fun j => by filter_upwards [eventually_ge_atTop (2 * (j + 1))] with n hn; omega) E
  filter_upwards [h] with n hn
  rw [count, ← hn, dnStates]
  congr 1
  ext f
  refine and_congr_right fun hf => ?_
  have e : latDn L τ n f = latUp L τ n f := by
    rw [latDn, latUp, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := hf j hj
    have h2 := latFreq_symm (L := L) (n := n) (k := j + 1) (by omega)
    rw [show n + 1 - (j + 1) = n - j by omega] at h2
    rw [latW, latW, h2]
  rw [e]

/-- **The pairs of states that count the hole are states of the lattice.** -/
theorem hole_on_lattice (M a : ℝ) : ∀ᶠ n in atTop, (upStates L τ n (unit L τ * upLevel M)).ncard * (dnStates L τ n (unit L τ * dnLevel M a)).ncard = holeCount M a := by
  have hu := (unit_pos hL τ).ne'
  filter_upwards [lattice_up hL τ (unit L τ * upLevel M), lattice_dn hL τ (unit L τ * dnLevel M a)] with n h1 h2
  rw [h1, h2, mul_div_cancel_left₀ _ hu, mul_div_cancel_left₀ _ hu, holeCount, count_one, count_one]

end field

/-- **A quarter of the area on the lattice**: for every `ε > 0` and all large `M`, at every spin, length and time, the logarithm of the number of pairs of states of the linear lattice up to the two levels is
between `(1 − ε) A/4` and `A/4` from some number of points on. -/
theorem area_on_lattice {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M a : ℝ, M₀ ≤ M → 0 ≤ a → a ≤ M → ∀ L τ : ℝ, 0 < L → ∀ᶠ n in atTop,
    (1 - ε) * (area M a / 4) ≤ Real.log (((upStates L τ n (unit L τ * upLevel M)).ncard * (dnStates L τ n (unit L τ * dnLevel M a)).ncard : ℕ) : ℝ) ∧
      Real.log (((upStates L τ n (unit L τ * upLevel M)).ncard * (dnStates L τ n (unit L τ * dnLevel M a)).ncard : ℕ) : ℝ) < area M a / 4 := by
  obtain ⟨M₀, h0, h1⟩ := holeCount_ge hε
  refine ⟨M₀, h0, fun M a hM ha h2 L τ hL => ?_⟩
  filter_upwards [hole_on_lattice hL τ M a] with n hn
  rw [hn]
  exact ⟨h1 M a hM ha h2, holeCount_lt (h0.trans_le hM) ha h2⟩

/-! ## 2. The levels from the two horizons -/

/-- **The two areas fix the two levels**: if one field carries the sum in the outer horizon and the difference in the inner one. -/
theorem levels_from_areas {A A' NL NR : ℝ} (hL : 0 ≤ NL) (hR : 0 ≤ NR) (h0 : 0 ≤ A + A') (h1 : A' ≤ A) :
    (2 * Real.pi * √(NL / 6) + 2 * Real.pi * √(NR / 6) = A / 4 ∧ 2 * Real.pi * √(NL / 6) - 2 * Real.pi * √(NR / 6) = A' / 4) ↔
      NL = 6 * ((A + A') / (16 * Real.pi)) ^ 2 ∧ NR = 6 * ((A - A') / (16 * Real.pi)) ^ 2 := by
  have hp := Real.pi_pos
  constructor
  · rintro ⟨e1, e2⟩
    have s1 : √(NL / 6) = (A + A') / (16 * Real.pi) := by rw [eq_div_iff (by positivity)]; linarith
    have s2 : √(NR / 6) = (A - A') / (16 * Real.pi) := by rw [eq_div_iff (by positivity)]; linarith
    rw [← s1, ← s2, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    constructor <;> ring
  · rintro ⟨rfl, rfl⟩
    have h2 : 0 ≤ A - A' := by linarith
    rw [mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0), mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    constructor <;> field_simp <;> ring

section readings

variable {M a k κ Ω E A J μ κ' Ω' E' A' J' μ' : ℝ} (ha : 0 < a) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
  (h : GowdyReading (kerrP M a k) (kerrQ M a k) (kerrLam M a k) k κ Ω E A J μ)
  (h' : GowdyReading (kerrPin M a k) (kerrQin M a k) (kerrLamIn M a k) k κ' Ω' E' A' J' μ')
include ha hM hk hkM h h'

/-- **The levels in the readings of the hole's fields at its two horizons**: `6μ⁴` and `(3/2)(μE)²`, the levels of the count; their difference is `6J²`. -/
theorem levels_of_readings : 6 * ((A + A') / (16 * Real.pi)) ^ 2 = 6 * μ ^ 4 ∧ 6 * ((A - A') / (16 * Real.pi)) ^ 2 = 3 / 2 * (μ * E) ^ 2 ∧
    6 * μ ^ 4 = upLevel M ∧ 3 / 2 * (μ * E) ^ 2 = dnLevel M a ∧ 6 * μ ^ 4 - 3 / 2 * (μ * E) ^ 2 = 6 * J ^ 2 := by
  have hp := Real.pi_pos.ne'
  obtain ⟨s1, s2, -, s3, s4, -⟩ := sides_of_readings ha hM hk hkM h h'
  obtain ⟨-, -, hE, -, hJ, hμ⟩ := (outer_reading_iff hM hk hkM).1 h
  have e1 : (A + A') / (16 * Real.pi) = μ ^ 2 := by rw [div_eq_iff (by positivity)]; linarith
  have e2 : (A - A') / (16 * Real.pi) = μ * E / 2 := by rw [div_eq_iff (by positivity)]; linarith
  have e3 : 3 / 2 * (μ * E) ^ 2 = dnLevel M a := by
    rw [hμ, hE, dnLevel, angMom]
    linear_combination 6 * M ^ 2 * hkM
  refine ⟨by rw [e1]; ring, by rw [e2]; ring, by rw [hμ, upLevel], e3, ?_⟩
  rw [e3, hμ, hJ, dnLevel]; ring

/-- **The circle comes out, the same in both directions**: at the temperatures read from the fields, the level `L²T²/24` of a circle of length `L` is the hole's one way exactly when `L = 2π · 12J`, and the
other way exactly when `L = 2π · 12J`. -/
theorem circle_of_readings {L : ℝ} (hL : 0 < L) :
    (L ^ 2 * (κ / (2 * Real.pi * Ω) * ((κ' + κ) / (κ' - κ))) ^ 2 / 24 = 6 * ((A + A') / (16 * Real.pi)) ^ 2 ↔ L = 2 * Real.pi * (12 * J)) ∧
      (L ^ 2 * (κ / (2 * Real.pi * Ω)) ^ 2 / 24 = 6 * ((A - A') / (16 * Real.pi)) ^ 2 ↔ L = 2 * Real.pi * (12 * J)) := by
  have hp := Real.pi_pos
  have haM := spin_lt hM hk hkM
  obtain ⟨t1, -, -, t2⟩ := temps_of_readings ha hM hk hkM h h'
  obtain ⟨l1, l2, l3, l4, -⟩ := levels_of_readings ha hM hk hkM h h'
  obtain ⟨-, -, -, -, hJ, -⟩ := (outer_reading_iff hM hk hkM).1 h
  obtain ⟨u1, u2⟩ := levels_from_temps hM haM.le ha
  have hc : 12 * J = charge M a := by rw [hJ, charge]
  have hc0 : 0 < charge M a := by unfold charge angMom; positivity
  have hrm := RH.KerrComplexTime.rm_pos haM ha
  have hg := RH.KerrComplexTime.rp_gt_rm haM ha
  have hR : 0 < tR M a := by unfold tR; exact div_pos (by linarith) (by positivity)
  have hT : 0 < tL M a := by unfold tL; exact div_pos (by linarith) (by positivity)
  have key : ∀ T N : ℝ, 0 < T → N = charge M a * (charge M a / 24 * (2 * Real.pi * T) ^ 2) → (L ^ 2 * T ^ 2 / 24 = N ↔ L = 2 * Real.pi * charge M a) := fun T N hT hN => by
    rw [hN]
    constructor
    · intro e
      have e1 : (L * T) ^ 2 = (2 * Real.pi * charge M a * T) ^ 2 := by linear_combination 24 * e
      exact mul_right_cancel₀ hT.ne' ((pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 e1)
    · rintro rfl; ring
  rw [← t1, ← t2, hc, l1, l2, l3, l4]
  exact ⟨key _ _ hT u1, key _ _ hR u2⟩

end readings

/-- **The level of a direction at a temperature**: on a long circle the mean energy of the modes of one direction, in units of `2π/L`, is `L²T²/24` to leading order. -/
theorem level_at_temperature {T : ℝ} (hT : 0 < T) :
    Tendsto (fun L => (∑' k : ℕ, contW L 0 k * bose (contW L 0 k / T)) / unit L 0 / L ^ 2) atTop (𝓝 (T ^ 2 / 24)) := by
  have hp := Real.pi_pos
  have h := cont_density nice_heatF 0 hT
  rw [integral_heatF.2] at h
  have h2 := h.const_mul (T / (2 * Real.pi))
  have e : T / (2 * Real.pi) * (T * Real.exp 0 / (2 * Real.pi) * (Real.pi ^ 2 / 6)) = T ^ 2 / 24 := by rw [Real.exp_zero]; field_simp; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have e2 : ∑' k : ℕ, contW L 0 k * bose (contW L 0 k / T) = T * ∑' k : ℕ, heatF (contW L 0 k / T) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold heatF
    field_simp
  rw [e2, unit, neg_zero, Real.exp_zero]
  field_simp

end RH.StateCount
