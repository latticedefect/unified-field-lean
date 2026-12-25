import Vendor.Whole.Dec25.RootIILimit.SplitStatement
import Vendor.Whole.Dec25.RootIILimit.RunPhysical

/-!
# What the split statement still forces: the gap of the evolution is bounded and the coupling factor runs to zero

`GowdyExistenceSplit` (`SplitStatement.lean`) is a statement that is **not known to be satisfiable**. Here are necessary conditions on any data that would prove it. Nothing here proves or refutes it.

* `line_of_nearOn`, `commute_of_nearOn`, `not_signal_of_nearOn` (G1): for any predicate `P` on pairs (field number, test function): if every state made at one time `τ` by a word with `P` tends to a multiple
  of the lowest state of that time, then in a limit field with `EvolutionClauseOn P` the space of that time is one line, all unitary operators of the space of the time `0` commute, and
  `GowdyField.ClausesOn P` fails.
* `HasFieldsOn P T g A V` (the length `L` is implicit): every sequence of lattices has a further subsequence with a limit field that has `ClausesOn P` and `EvolutionClauseOn P`. `hasFieldsOn_true`: at `P = True` it is `HasFields`.
  `gap_le_scaleOn`: `gap_le_scale` from it.
* **`split_gap_le`** (G2): with the two slopes of `RenSplit` at one `ħ`, at every time `(n + 1) · gapN ≤ C · (1 + 1/(ħ Z))`, that is `C · (1 + 1/(ħ * Z ħ n))`.
* **`split_Z_zero`** (G3): `Z ħ n → 0`. The field `window` of `RenSplit` is not used.
* **`split_rate_gap_bounded`** (G4): at every `τ` the gap of the evolution in the time `τ` is bounded in the number of points. A bound from above only.
* **`split_root_gap_bound`** (G5): the last conjunct of `GowdyExistenceSplit` with `RenSplit Z A f` and the lattice flows gives both, at every `ħ > 0`. `exists_split_gap_bound`: so does `GowdyExistenceSplit`.

**In plain words.** Treating the average over the circle apart does not change what the limit fields force on the coupling: the same two conclusions as `root_gap_bound` (`RunPhysical.lean`). For data already in
`RenSplit` the conclusion `Z → 0` is a hypothesis (`InWindow`), and only the bound on the gap is new; `split_Z_zero` says that this hypothesis is forced by the rest. The admissible pairs play no part in the
argument: G1, `gap_le_scaleOn`, G2, G3 and G4 hold for every `P`, and use of the restricted clauses only a dense set of made states, their inner products at one time, and one pair of fields that do
not commute. None of the conditions is known to be met by any data. The even fields, whose slope is bounded, also keep the obstruction that fields of bounded slope have through the classical
limit (`split_no_small_heat`, `SplitHeat.lean`).

Used by name: `made_near_line_scaled`, `HasFields` (`RunGap.lean`), `Z_zero_of_floor` (`RunPhysical.lean`), `weakGap` (`FlipGap.lean`), `gapN`, `gapN_pos` (`SeedGap.lean`), `exists_subseq_atTop`
(`SeedCollapse.lean`), `gRen_rate` (`Root/LatticeFlow.lean`), `gRen_eps` (`Root/Lattice.lean`), `Laws`, `laws_of_flow` (`Words.lean`), `latMade`, `latRef`, `made`, `norm_latMade`, `norm_latRef`, `norm_inner_self`,
`freeRate` (`Statement.lean`), `Slope` (`TimesPhase.lean`), and the definitions of `SplitStatement.lean`. **Redone for the restricted definitions**: the proofs of `line_of_nearOn`, `commute_of_nearOn`,
`not_signal_of_nearOn`, `gap_le_scaleOn` are those of `line_of_near`, `commute_of_near`, `not_signal_of_near`, `gap_le_scale` (`RunGap.lean`) with the words restricted to those with `P`; the originals take
`EvolutionClause` and `GowdyField.Clauses`, which the restricted structures do not give. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {P : ℕ → Test L → Prop}

/-! ## 1. A field whose admissible states at one time all lie near the lowest state -/

section near

variable {g : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {τ : ℝ} {Q : GowdyField L}
  {Ω : ∀ τ, Q.H τ} (hV : Laws V)
  (hnear : ∀ u : List (ℕ × Test L), AdmMade P u → ∃ c : ℕ → ℂ, Tendsto (fun n => ‖latMade T g θ A (r n) τ u - c n • latRef T g θ (r n) τ‖) atTop (𝓝 0))
  (hU : ∀ τ x, Q.U τ τ x = x) (H : EvolutionClauseOn P T g A V r θ Q Ω)
include hV hnear hU H

/-- **G1. The space of the time `τ` is one line.** The proof of `line_of_near` with the words whose letters satisfy `P`. -/
theorem line_of_nearOn (x : Q.H τ) : ∃ c : ℂ, x = c • Ω τ := by
  have hnil : AdmMade P ([] : List (ℕ × Test L)) := fun a ha => absurd ha List.not_mem_nil
  have mat : ∀ u u' : List (ℕ × Test L), AdmMade P u → AdmMade P u' →
      Tendsto (fun n => ⟪latMade T g θ A (r n) τ u, latMade T g θ A (r n) τ u'⟫_ℂ) atTop (𝓝 ⟪made Q Ω τ u, made Q Ω τ u'⟫_ℂ) :=
    fun u u' a b => by
      have := H.matrix τ τ u u' a b
      rw [hU] at this
      exact this.congr fun n => by rw [hV.1]; rfl
  have hone : ∀ u, AdmMade P u → ‖made Q Ω τ u‖ = 1 := fun u a => by
    have h1 := (mat u u a a).norm
    have h2 := tendsto_nhds_unique (h1.congr fun n => by rw [norm_inner_self, norm_latMade, one_mul]) tendsto_const_nhds
    rw [norm_inner_self] at h2
    nlinarith [norm_nonneg (made Q Ω τ u)]
  have hO : ‖Ω τ‖ = 1 := hone [] hnil
  have hO0 : Ω τ ≠ 0 := fun h => by rw [h, norm_zero] at hO; exact zero_ne_one hO
  have key : ∀ u, AdmMade P u → made Q Ω τ u ∈ Submodule.span ℂ {Ω τ} := fun u a => by
    obtain ⟨c, hc⟩ := hnear u a
    have h1 : 1 ≤ ‖⟪Ω τ, made Q Ω τ u⟫_ℂ‖ := by
      have h2 := (mat [] u hnil a).norm
      have h3 : Tendsto (fun n => 1 - 2 * ‖latMade T g θ A (r n) τ u - c n • latRef T g θ (r n) τ‖) atTop (𝓝 (1 - 2 * 0)) := (hc.const_mul 2).const_sub 1
      rw [mul_zero, sub_zero] at h3
      refine le_of_tendsto_of_tendsto' h3 h2 fun n => ?_
      set x := latMade T g θ A (r n) τ u with hx
      set y := latRef T g θ (r n) τ with hy
      have ny : ‖y‖ = 1 := norm_latRef T g θ (r n) τ
      have nx : ‖x‖ = 1 := norm_latMade T g θ A (r n) τ u
      show _ ≤ ‖⟪y, x⟫_ℂ‖
      have a1 : ⟪y, x⟫_ℂ = c n + ⟪y, x - c n • y⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ny]; simp
      have a2 : ‖⟪y, x - c n • y⟫_ℂ‖ ≤ ‖x - c n • y‖ := (norm_inner_le_norm _ _).trans (by rw [ny, one_mul])
      have a3 : 1 - ‖x - c n • y‖ ≤ ‖c n‖ := by
        have := norm_sub_norm_le x (c n • y)
        rw [norm_smul, ny, nx, mul_one] at this
        linarith
      have a4 := norm_sub_le (⟪y, x⟫_ℂ) (⟪y, x - c n • y⟫_ℂ)
      rw [show ⟪y, x⟫_ℂ - ⟪y, x - c n • y⟫_ℂ = c n by rw [a1]; ring] at a4
      linarith
    have h4 : ‖⟪Ω τ, made Q Ω τ u⟫_ℂ‖ = ‖Ω τ‖ * ‖made Q Ω τ u‖ :=
      le_antisymm (norm_inner_le_norm _ _) (by rw [hO, hone u a, one_mul]; exact h1)
    have hm0 : made Q Ω τ u ≠ 0 := fun h => by have := hone u a; rw [h, norm_zero] at this; exact zero_ne_one this
    obtain ⟨d, -, hd⟩ := (norm_inner_eq_norm_iff hO0 hm0).1 h4
    exact Submodule.mem_span_singleton.2 ⟨d, hd.symm⟩
  have hle : Submodule.span ℂ (made Q Ω τ '' {u | AdmMade P u}) ≤ Submodule.span ℂ {Ω τ} := Submodule.span_le.2 (by rintro _ ⟨u, hu, rfl⟩; exact key u hu)
  have hx : x ∈ closure (Submodule.span ℂ {Ω τ} : Set (Q.H τ)) := (H.cyclic τ).mono hle x
  rw [(Submodule.closed_of_finiteDimensional _).closure_eq] at hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨c, hc.symm⟩

/-- **G1. All unitary operators of the space of the time `0` commute.** -/
theorem commute_of_nearOn (S S' : Q.H 0 ≃ₗᵢ[ℂ] Q.H 0) : Commute S S' := by
  have h1 : ∀ x : Q.H 0, ∃ c : ℂ, x = c • Q.U 0 τ (Ω τ) := fun x => by
    obtain ⟨c, hc⟩ := line_of_nearOn hV hnear hU H ((Q.U 0 τ).symm x)
    exact ⟨c, by rw [← map_smul, ← hc, LinearIsometryEquiv.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ := h1 (S (Q.U 0 τ (Ω τ)))
  obtain ⟨b, hb⟩ := h1 (S' (Q.U 0 τ (Ω τ)))
  refine LinearIsometryEquiv.ext fun x => ?_
  obtain ⟨c, rfl⟩ := h1 x
  show S (S' _) = S' (S _)
  rw [map_smul, map_smul, map_smul, map_smul, hb, ha, map_smul, map_smul, hb, ha, smul_comm a b]

/-- **G1. The restricted clauses fail**, because `signal` asks for two admissible fields that do not commute. -/
theorem not_signal_of_nearOn : ¬ Q.ClausesOn P := fun h => by
  obtain ⟨v, u, h', k, τ', σ, -, -, -, hn⟩ := h.signal (1 / 2) (by norm_num) (by norm_num)
  exact hn (commute_of_nearOn hV hnear hU H _ _)

end near

/-! ## 2. The bound from the restricted limit fields -/

/-- **Every sequence of lattices has a further subsequence with a limit field** that has the clauses and the clause on the evolution, both for the pairs with `P`. Not known to hold for any choice
of couplings and insertions. -/
def HasFieldsOn (P : ℕ → Test L → Prop) {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop :=
  ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.ClausesOn P ∧
    ∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, Q.H τ), EvolutionClauseOn P T g A V (p ∘ q) θ Q Ω

/-- With no restriction it is `HasFields`. -/
theorem hasFieldsOn_true {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} :
    HasFieldsOn (L := L) (fun _ _ => True) T g A V ↔ HasFields T L g A V := by
  simp only [HasFieldsOn, HasFields, clausesOn_true, evolutionClauseOn_true]

/-- **`gap_le_scale` from the restricted limit fields**: slopes at most `C · S n` at the time `τ` give `(n + 1) · gapN ≤ C · S n ^ 2`. -/
theorem gap_le_scaleOn {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hL : 0 < L) (hV : Laws V) {S : ℕ → ℝ} (hS : ∀ n, 0 < S n) {τ : ℝ}
    (hA : ∀ v, ∃ C, ∀ n, Slope (C * S n) (A τ n v)) (H : HasFieldsOn P T g A V) :
    ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps g n τ) ≤ C * S n ^ 2 := by
  have key : ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps g n τ) / S n ^ 2 ≤ C := by
    by_contra h
    obtain ⟨p, hp, h1⟩ := exists_subseq_atTop h
    obtain ⟨q, hq, Q, h2, θ, Ω, h3⟩ := H p hp
    exact not_signal_of_nearOn (τ := τ) hV (fun u _ => made_near_line_scaled T hS hL hA (h1.comp hq.tendsto_atTop) u) h2.evolution_refl h3 h2
  obtain ⟨C, hC⟩ := key
  exact ⟨C, fun n => (div_le_iff₀ (pow_pos (hS n) 2)).1 (hC n)⟩

/-- A slope may be made larger. -/
theorem Slope.of_le {C C' : ℝ} {A : Obs} (h : Slope C A) (hC : C ≤ C') : Slope C' A := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨a, h1, h2, fun z => ⟨(h3 z).1.trans hC, (h3 z).2.trans hC⟩⟩

/-! ## 3. The two slopes of the split statement -/

section split

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  (hA : ∀ k, ∃ C : ℝ, ∀ n, Slope C (A n (2 * k))) (hB : ∀ k, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A n (2 * k + 1)))
  (H : HasFieldsOn P T (gRen Z ħ) (fun _ => A) V)
include hħ hZ hL hV hA hB H

/-- **G2. The gap of the lattice is at most `C (1 + 1/(ħ Z))/(n + 1)`** at every time, for even insertions of bounded slope and odd ones of slope at most `C/√(ħ Z)`. -/
theorem split_gap_le (τ : ℝ) : ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * gapN T n (eps (gRen Z ħ) n τ) ≤ C * (1 + 1 / (ħ * Z ħ n)) := by
  have hs : ∀ n, 0 < 1 / √(ħ * Z ħ n) := fun n => by have := mul_pos hħ (hZ n); positivity
  have hS : ∀ n, 0 < 1 + 1 / √(ħ * Z ħ n) := fun n => by have := hs n; positivity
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
  obtain ⟨C, hC⟩ := gap_le_scaleOn (S := fun n => 1 + 1 / √(ħ * Z ħ n)) (τ := τ) hL (laws_of_flow hV) hS hAB H
  refine ⟨2 * |C|, fun n => (hC n).trans ?_⟩
  have hp := mul_pos hħ (hZ n)
  have e : (1 / √(ħ * Z ħ n)) ^ 2 = 1 / (ħ * Z ħ n) := by rw [div_pow, one_pow, Real.sq_sqrt hp.le]
  have h1 : (1 + 1 / √(ħ * Z ħ n)) ^ 2 ≤ 2 * (1 + 1 / (ħ * Z ħ n)) := by
    rw [← e]; nlinarith [sq_nonneg (1 - 1 / √(ħ * Z ħ n))]
  calc C * (1 + 1 / √(ħ * Z ħ n)) ^ 2 ≤ |C| * (1 + 1 / √(ħ * Z ħ n)) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    _ ≤ |C| * (2 * (1 + 1 / (ħ * Z ħ n))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = 2 * |C| * (1 + 1 / (ħ * Z ħ n)) := by ring

/-- The coupling of neighbouring points stays above one `ε₀ > 0` for all large `n`, at every time: where it is at most `ε₀` the factor `1/(ħ Z)` is bounded and the gap is at least `γ`. -/
theorem split_coupling_floor : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ τ, ∀ᶠ n in atTop, ε₀ < eps (gRen Z ħ) n τ := by
  obtain ⟨ε₀, γ, h0, hγ, hg⟩ := weakGap T
  refine ⟨ε₀, h0, fun τ => ?_⟩
  obtain ⟨C, hC⟩ := split_gap_le hħ hZ hL hV hA hB H τ
  obtain ⟨M, hM⟩ := exists_nat_gt (|C| * (2 + ε₀ / Real.exp (-2 * τ)) / γ)
  filter_upwards [eventually_ge_atTop M] with n hn
  by_contra h
  push Not at h
  have hp := mul_pos hħ (hZ n)
  have k := (mul_le_mul_of_nonneg_left (hg n _ (eps_nonneg (gRen Z ħ) n τ) h) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).trans (hC n)
  rw [gRen_eps n hp.le] at h
  have hE := Real.exp_pos (-2 * τ)
  have k1 : (1 / (ħ * Z ħ n)) ^ 2 ≤ ε₀ / Real.exp (-2 * τ) := by
    rw [le_div_iff₀ hE, div_pow, one_pow, one_div, mul_comm, ← div_eq_mul_inv]; exact h
  have k2 : 1 + 1 / (ħ * Z ħ n) ≤ 2 + ε₀ / Real.exp (-2 * τ) := by nlinarith [sq_nonneg (1 / (ħ * Z ħ n) - 1), sq_nonneg (1 / (ħ * Z ħ n))]
  have k3 : C * (1 + 1 / (ħ * Z ħ n)) ≤ |C| * (2 + ε₀ / Real.exp (-2 * τ)) :=
    mul_le_mul (le_abs_self C) k2 (by positivity) (abs_nonneg C)
  have k4 : (M : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hγ] at hM
  nlinarith

/-- **G3. The renormalisation still runs to `0`** where the restricted limit fields exist. The window is not a hypothesis. -/
theorem split_Z_zero : Tendsto (fun n => Z ħ n) atTop (𝓝 0) := Z_zero_of_floor hħ hZ (split_coupling_floor hħ hZ hL hV hA hB H)

/-- **G4. The gap of the evolution in the time `τ` is still bounded in the number of points**, at every `τ`. A bound from above. -/
theorem split_rate_gap_bounded (τ : ℝ) : ∃ B : ℝ, ∀ n, rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ) ≤ B := by
  obtain ⟨C, hC⟩ := split_gap_le hħ hZ hL hV hA hB H τ
  obtain ⟨M, hM⟩ := (split_Z_zero hħ hZ hL hV hA hB H).bddAbove_range
  refine ⟨|C| * (ħ * M + 1) / (2 * L), fun n => ?_⟩
  have hp := mul_pos hħ (hZ n)
  have hM' : Z ħ n ≤ M := hM ⟨n, rfl⟩
  rw [gRen_rate n hp hL, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ħ * Z ħ n * ((n : ℝ) + 1) * gapN T n (eps (gRen Z ħ) n τ) = ħ * Z ħ n * (((n : ℝ) + 1) * gapN T n (eps (gRen Z ħ) n τ)) := by ring
    _ ≤ ħ * Z ħ n * (C * (1 + 1 / (ħ * Z ħ n))) := mul_le_mul_of_nonneg_left (hC n) hp.le
    _ = C * (ħ * Z ħ n + 1) := by have := hp.ne'; have := (hZ n).ne'; field_simp
    _ ≤ |C| * (ħ * M + 1) := mul_le_mul (le_abs_self C) (by linarith [mul_le_mul_of_nonneg_left hM' hħ.le]) (by positivity) (abs_nonneg C)

end split

/-! ## 4. The statement for Root II -/

/-- **The last conjunct of `GowdyExistenceSplit`** gives the restricted limit fields at every `ħ > 0`. -/
theorem hasFieldsOn_of_split {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (H : ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimitOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).ClausesOn Adm ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClauseOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          DecouplesOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧ ClassicalLimitEven L f Q) {ħ : ℝ} (hħ : 0 < ħ) :
    HasFieldsOn (L := L) Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) := fun p hp => by
  obtain ⟨Q, h1, -⟩ := H p hp
  obtain ⟨q, hq, -, b, c, -⟩ := h1 ħ hħ
  exact ⟨q, hq, Q ħ, b, c⟩

/-- **G5. What any proof of `GowdyExistenceSplit` must satisfy**, at every `ħ > 0`: the renormalisation runs to `0`, and at every time the gap of the evolution is bounded in the number of points. The
hypothesis `H` is the last conjunct of `GowdyExistenceSplit`. A necessary condition: no choice that meets `H` is known. The first conclusion is also the field `window` of `RenSplit`; the proof does not
use that field. -/
theorem split_root_gap_bound (hL : 0 < L) {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hR : RenSplit Z A f) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n))
    (H : ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimitOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).ClausesOn Adm ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClauseOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          DecouplesOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧ ClassicalLimitEven L f Q) {ħ : ℝ} (hħ : 0 < ħ) :
    Tendsto (fun n => Z ħ n) atTop (𝓝 0) ∧ ∀ τ, ∃ B : ℝ, ∀ n, rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ) ≤ B :=
  ⟨split_Z_zero hħ (hR.ren.Z_pos ħ hħ) hL (hV ħ hħ) (hR.classical ħ hħ) (hR.unit ħ hħ) (hasFieldsOn_of_split H hħ),
    split_rate_gap_bounded hħ (hR.ren.Z_pos ħ hħ) hL (hV ħ hħ) (hR.classical ħ hħ) (hR.unit ħ hħ) (hasFieldsOn_of_split H hħ)⟩

/-- **The data of `GowdyExistenceSplit` have `Z → 0` and the bound on the gap**, on every circle. Conditional on that existence, which is not known. -/
theorem exists_split_gap_bound (H : GowdyExistenceSplit T) : ∀ L : ℝ, 0 < L →
    ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs), Separating f ∧ RenSplit Z A f ∧ ∀ ħ, 0 < ħ → Tendsto (fun n => Z ħ n) atTop (𝓝 0) ∧
      ∀ τ, ∃ B : ℝ, ∀ n, rate L (gRen Z ħ) (cCl ħ) n τ * gapN T n (eps (gRen Z ħ) n τ) ≤ B := fun L hL => by
  obtain ⟨f, Z, A, V, h1, h2, h3, h4⟩ := H L hL
  exact ⟨f, Z, A, h1, h2, fun ħ hħ => split_root_gap_bound hL h2 h3 h4 hħ⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.line_of_nearOn
#print axioms RH.GravityLaw.RootIILimit.commute_of_nearOn
#print axioms RH.GravityLaw.RootIILimit.not_signal_of_nearOn
#print axioms RH.GravityLaw.RootIILimit.hasFieldsOn_true
#print axioms RH.GravityLaw.RootIILimit.gap_le_scaleOn
#print axioms RH.GravityLaw.RootIILimit.split_gap_le
#print axioms RH.GravityLaw.RootIILimit.split_coupling_floor
#print axioms RH.GravityLaw.RootIILimit.split_Z_zero
#print axioms RH.GravityLaw.RootIILimit.split_rate_gap_bounded
#print axioms RH.GravityLaw.RootIILimit.hasFieldsOn_of_split
#print axioms RH.GravityLaw.RootIILimit.split_root_gap_bound
#print axioms RH.GravityLaw.RootIILimit.exists_split_gap_bound
