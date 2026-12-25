import Vendor.Whole.Dec14.CodeLadder.CodeLadder
import Vendor.Whole.Dec18.TurokCmHartnollMp.CodeZeta

/-!
# The Golay code's zeta polynomial, written twice; it has a curve's first three point counts and is no curve's zeta

The list `[13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416]` and the quintic `13x⁵ + 78x⁴ + 130x³ − 118x − 36` are
defined twice, and no file named both:
* `RH.CodeZeta.golayPz`, `q13R`, `pz` (`Vendor/Whole/Dec18/TurokCmHartnollMp/CodeZeta.lean`): Duursma's relation as a coefficient
  of a generating function, the functional equation, five real traces located to a tenth, black-hole reading.
* `RH.CodeLadder.golayCoeffs`, `golayRreal`, `zetaP` (`Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`): Duursma's relation by
  formal MDS counts, its uniqueness (`duursma_unique`), the code Riemann hypothesis `CodeRH`.

**The same object**: `golayPz_eq`, `q13R_eq` (`rfl`), `pz_eq_zetaP`, `q13_eq_eval`, `hamPz_eq`; the word counts `golayA_eq`,
`hamA_eq` (one side counts a list of words, the other has a closed formula).

**The two definitions of "zeta polynomial" agree**: **`duursma_eq_mds`**, for every list of length 11, the generating-function
relation of `CodeZeta` at `[24, 12, 8]` is the MDS relation of `CodeLadder`.

**Carried across**: `golay_unique` (uniqueness, to `CodeZeta`), `golay_functional_zetaP` (the functional equation, to
`CodeLadder`), `codeRH_iff` (the two Riemann hypotheses).

**New, from both**:
* **`golay_hecke_located`**: every zero `T` has `1/T + 2T` real and in one of five intervals of length `1/10` (one side had the
  intervals but not that they catch every zero, the other every zero but only in `(−14/5, 1)`).
* **`golay_points`**: read as a curve of genus 5 over `𝔽₂` (five factors `1 − aT + 2T²`), the Golay zeta has `9` points over `𝔽₂`,
  `9` over `𝔽₄`, `9` over `𝔽₈`, and `165/13` over `𝔽₁₆`. **`golay_not_curve`**: so it is the zeta of no curve. `hamming_points`,
  `hamming_curve`: the Hamming zeta has `5, 5, 5, 25`, and `5` is the number of points of `y² + y = x³ + x` over `𝔽₂`.
  In both codes the first count is `d + 1`, `d` the minimum distance.

The identifications are renamings; `duursma_eq_mds` joins two different formulas (by the kernel, on their `11 × 25` entries).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

open Finset
open RH.CodeZeta (golayPz q13R q13 pz duursma hamPz)
open RH.CodeLadder (golayCoeffs golayRreal golayRpoly zetaP mdsA IsDuursma CodeRH)

/-! ## The same object -/

theorem golayPz_eq : golayPz = golayCoeffs := rfl

theorem q13R_eq : q13R = golayRreal := rfl

theorem hamPz_eq : hamPz = [1, 2, 2] := rfl

theorem q13_eq_eval (z : ℂ) : q13 z = golayRpoly.eval z := by
  rw [RH.CodeLadder.golayRpoly_eval, q13]

/-- **The two zeta polynomials**: `pz = 12597 · zetaP`. -/
theorem pz_eq_zetaP (T : ℂ) : pz T = 12597 * zetaP 12597 golayCoeffs T := by
  rw [RH.CodeZeta.pz_eq_list, golayPz_eq, zetaP]
  push_cast
  field_simp

theorem sum_count_le (s : Finset ℕ) (l : List ℕ) : ∑ a ∈ s, l.count a ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.count_cons, sum_add_distrib, List.length_cons, beq_iff_eq, sum_ite_eq]
    split_ifs <;> omega

/-- The Golay weight counts: the list of words of `RH.TwoSheets` against the formula of `RH.CodeLadder`. -/
theorem golayA_eq (w : ℕ) : RH.CodeZeta.golayA w = (RH.CodeLadder.golayA w : ℤ) := by
  obtain ⟨c0, c8, c12, c16, c24, hl⟩ := RH.TwoSheets.golay_enumerator
  unfold RH.CodeZeta.golayA RH.CodeLadder.golayA
  by_cases h : w = 0 ∨ w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 24
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · rw [c0]; norm_num
    · rw [c8]; norm_num
    · rw [c12]; norm_num
    · rw [c16]; norm_num
    · rw [c24]; norm_num
  · simp only [not_or] at h
    obtain ⟨h0, h8, h12, h16, h24⟩ := h
    have hs := sum_count_le {w, 0, 8, 12, 16, 24} (RH.TwoSheets.golayWords.map (RH.TwoSheets.wt 24))
    rw [sum_insert (by simp [h0, h8, h12, h16, h24]), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, c0, c8, c12, c16, c24, List.length_map, hl] at hs
    rw [show (RH.TwoSheets.golayWords.map (RH.TwoSheets.wt 24)).count w = 0 by omega]
    simp [h0, h8, h12, h16, h24]

theorem hamA_eq : ∀ w ∈ range 9, RH.CodeZeta.hamA w = (RH.CodeLadder.hamA w : ℤ) := by decide +kernel

/-! ## The two relations of Duursma -/

theorem kernel_entry : ∀ i ∈ range 11, ∀ w ∈ range 25,
    (∑ k ∈ range (16 + 1 - i), ((2 : ℤ) ^ (k + 1) - 1) * RH.CodeZeta.cf 24 (24 - w) (16 - i - k)) =
      mdsA 24 (8 + i) w - if w = 0 then 1 else 0 := by
  decide +kernel

/-- **The generating-function relation is the MDS relation**, for every coefficient list of length 11 at length 24 and distance
8. -/
theorem duursma_eq_mds (P : List ℤ) (hP : P.length = 11) {w : ℕ} (hw : w ∈ range 25) :
    duursma 24 16 P (24 - w) =
      (∑ i ∈ range P.length, P.getD i 0 * mdsA 24 (8 + i) w) - if w = 0 then ∑ i ∈ range P.length, P.getD i 0 else 0 := by
  have h : duursma 24 16 P (24 - w) = ∑ i ∈ range P.length, P.getD i 0 * (mdsA 24 (8 + i) w - if w = 0 then 1 else 0) := by
    unfold duursma
    exact sum_congr rfl fun i hi => by rw [kernel_entry i (hP ▸ hi) w hw]
  rw [h]
  split_ifs with h0
  · rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  · rw [sub_zero]; exact sum_congr rfl fun i _ => by ring

/-- **Uniqueness, for `RH.CodeZeta`'s relation**: the only list of length 11 with sum `12597` (that is `P(1) = 1`) that satisfies
it with the Golay weight counts is `golayPz` (`RH.CodeLadder.duursma_unique`). -/
theorem golay_unique (P : List ℤ) (hP : P.length = 11) (h1 : ∑ i ∈ range P.length, P.getD i 0 = 12597)
    (h : ∀ j : Fin 25, duursma 24 16 P j = 12597 * (RH.CodeZeta.golayA (24 - j) - if (j : ℕ) = 24 then 1 else 0)) :
    P = golayPz := by
  refine RH.CodeLadder.duursma_unique RH.CodeLadder.golayGen 8 12597 P golayPz (by norm_num) hP (by rw [hP]; norm_num)
    (fun w hw => ?_) RH.CodeLadder.golay_duursma
  have hw' := mem_range.1 hw
  have h2 := h ⟨24 - w, by omega⟩
  simp only at h2
  rw [duursma_eq_mds P hP hw, h1, show 24 - (24 - w) = w by omega, golayA_eq w] at h2
  rw [RH.CodeLadder.golay_wcount]
  by_cases h0 : w = 0
  · subst h0
    simp only [if_true, Nat.sub_zero] at h2
    linarith
  · rw [if_neg h0, if_neg (by omega)] at h2
    linarith

/-! ## Carried across -/

/-- **The functional equation, for `RH.CodeLadder`'s zeta polynomial.** -/
theorem golay_functional_zetaP {T : ℂ} (hT : T ≠ 0) :
    zetaP 12597 golayCoeffs T = 2 ^ 5 * T ^ 10 * zetaP 12597 golayCoeffs (1 / (2 * T)) := by
  have h := RH.CodeZeta.golay_functional hT
  rw [pz_eq_zetaP, pz_eq_zetaP] at h
  linear_combination h / 12597

/-- The two statements of the Riemann hypothesis for the Golay code are one. -/
theorem codeRH_iff : CodeRH (zetaP 12597 golayCoeffs) ↔ ∀ T : ℂ, pz T = 0 → ‖T‖ ^ 2 = 1 / 2 := by
  unfold CodeRH
  simp only [pz_eq_zetaP, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]

/-! ## Every zero, located -/

/-- **Every zero of the Golay zeta has its Hecke value in one of five intervals of length a tenth.** -/
theorem golay_hecke_located {T : ℂ} (hT : zetaP 12597 golayCoeffs T = 0) :
    ∃ a : ℝ, 1 / T + 2 * T = a ∧ golayRreal a = 0 ∧
      (a ∈ Set.Ioo (-14 / 5 : ℝ) (-27 / 10) ∨ a ∈ Set.Ioo (-12 / 5 : ℝ) (-23 / 10) ∨ a ∈ Set.Ioo (-3 / 2 : ℝ) (-7 / 5) ∨
        a ∈ Set.Ioo (-2 / 5 : ℝ) (-3 / 10) ∨ a ∈ Set.Ioo (4 / 5 : ℝ) (9 / 10)) := by
  obtain ⟨a, ha, -, -⟩ := RH.CodeLadder.golay_hecke_real T hT
  have hT0 : T ≠ 0 := by
    rintro rfl
    have h := pz_eq_zetaP 0
    rw [hT] at h
    simp [pz] at h
  have hq : q13 (a : ℂ) = 0 := by
    have h := RH.CodeZeta.pz_eq_q13 hT0
    rw [pz_eq_zetaP, hT, mul_zero, ha] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 5 hT0)
  have hR : golayRreal a = 0 := by
    have h := RH.CodeLadder.golayRreal_cast a
    rw [← q13_eq_eval, hq] at h
    exact_mod_cast h.symm
  refine ⟨a, ha, hR, ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅, e₁, e₂, e₃, e₄, e₅⟩ := RH.CodeZeta.five_traces
  have hroot : ∀ r : ℝ, golayRreal r = 0 → (r : ℂ) ∈ golayRpoly.roots := fun r hr => by
    rw [Polynomial.mem_roots RH.CodeLadder.golayRpoly_ne_zero, Polynomial.IsRoot, RH.CodeLadder.golayRreal_cast, hr,
      Complex.ofReal_zero]
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hne
  have d₁ : a ≠ a₁ := fun h => n₁ (h ▸ h₁)
  have d₂ : a ≠ a₂ := fun h => n₂ (h ▸ h₂)
  have d₃ : a ≠ a₃ := fun h => n₃ (h ▸ h₃)
  have d₄ : a ≠ a₄ := fun h => n₄ (h ▸ h₄)
  have d₅ : a ≠ a₅ := fun h => n₅ (h ▸ h₅)
  have hnd : [a, a₁, a₂, a₃, a₄, a₅].Nodup := by
    obtain ⟨l₁, u₁⟩ := h₁; obtain ⟨l₂, u₂⟩ := h₂; obtain ⟨l₃, u₃⟩ := h₃; obtain ⟨l₄, u₄⟩ := h₄; obtain ⟨l₅, u₅⟩ := h₅
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    and_intros
    any_goals assumption
    all_goals (intro h; linarith)
  have hle : (([a, a₁, a₂, a₃, a₄, a₅].map (fun x : ℝ => (x : ℂ)) : List ℂ) : Multiset ℂ) ≤ golayRpoly.roots := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.2 (hnd.map Complex.ofReal_injective))]
    intro z hz
    simp only [Multiset.mem_coe, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hroot _ hR, hroot _ e₁, hroot _ e₂, hroot _ e₃, hroot _ e₄, hroot _ e₅]
  have hc := (Multiset.card_le_card hle).trans (Polynomial.card_roots' golayRpoly)
  rw [RH.CodeLadder.golayRpoly_natDegree] at hc
  simp at hc

/-! ## The code zeta read as a curve over `𝔽₂` -/

/-- `αʳ + βʳ` for `α + β = a`, `αβ = 2`, `r ≤ 4`. -/
def powTrace (a : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => a
  | r + 2 => a * powTrace a (r + 1) - 2 * powTrace a r

theorem powTrace_eq {α β : ℂ} {a : ℝ} (h1 : α + β = a) (h2 : α * β = 2) (r : ℕ) : (powTrace a r : ℂ) = α ^ r + β ^ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => norm_num [powTrace]
    | 1 => simp [powTrace, h1]
    | r + 2 =>
      rw [powTrace]
      push_cast
      rw [ih (r + 1) (by omega), ih r (by omega), ← h1, ← h2]
      ring

/-- The number of points over `𝔽_{2^r}` of a curve over `𝔽₂` with numerator `∏ (1 − aT + 2T²)`, `a` over the list. -/
def points (l : List ℝ) (r : ℕ) : ℝ := 2 ^ r + 1 - (l.map fun a => powTrace a r).sum

/-- The Golay zeta has five real traces. -/
theorem golay_traces : ∃ l : List ℝ, l.length = 5 ∧
    ∀ T : ℂ, zetaP 12597 golayCoeffs T = 13 / 12597 * (l.map fun a : ℝ => 1 - (a : ℂ) * T + 2 * T ^ 2).prod := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, -, -, -, -, -, hf⟩ := RH.CodeZeta.golay_factor
  refine ⟨[a₁, a₂, a₃, a₄, a₅], rfl, fun T => ?_⟩
  have h := hf T
  rw [pz_eq_zetaP] at h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  linear_combination h / 12597

/-- **The Golay zeta as a curve of genus 5 over `𝔽₂`**: whatever five real traces factor it, the counts are `9, 9, 9` over
`𝔽₂, 𝔽₄, 𝔽₈` and `165/13` over `𝔽₁₆`. -/
theorem golay_points {l : List ℝ} (hl : l.length = 5)
    (hfac : ∀ T : ℂ, zetaP 12597 golayCoeffs T = 13 / 12597 * (l.map fun a : ℝ => 1 - (a : ℂ) * T + 2 * T ^ 2).prod) :
    points l 1 = 9 ∧ points l 2 = 9 ∧ points l 3 = 9 ∧ points l 4 = 165 / 13 := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, rfl⟩ : ∃ a₁ a₂ a₃ a₄ a₅, l = [a₁, a₂, a₃, a₄, a₅] := by
    match l, hl with
    | [a₁, a₂, a₃, a₄, a₅], _ => exact ⟨a₁, a₂, a₃, a₄, a₅, rfl⟩
  have hz : ∀ x : ℝ, 13 + 78 * x + 260 * x ^ 2 + 624 * x ^ 3 + 1182 * x ^ 4 + 1836 * x ^ 5 + 2364 * x ^ 6 + 2496 * x ^ 7 +
      2080 * x ^ 8 + 1248 * x ^ 9 + 416 * x ^ 10 = 13 * ((1 - a₁ * x + 2 * x ^ 2) * (1 - a₂ * x + 2 * x ^ 2) *
        (1 - a₃ * x + 2 * x ^ 2) * (1 - a₄ * x + 2 * x ^ 2) * (1 - a₅ * x + 2 * x ^ 2)) := fun x => by
    have h := pz_eq_zetaP x
    rw [hfac] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    unfold pz at h
    have h' : (13 + 78 * (x : ℂ) + 260 * x ^ 2 + 624 * x ^ 3 + 1182 * x ^ 4 + 1836 * x ^ 5 + 2364 * x ^ 6 + 2496 * x ^ 7 +
      2080 * x ^ 8 + 1248 * x ^ 9 + 416 * x ^ 10) = 13 * ((1 - a₁ * x + 2 * x ^ 2) * (1 - a₂ * x + 2 * x ^ 2) *
        (1 - a₃ * x + 2 * x ^ 2) * (1 - a₄ * x + 2 * x ^ 2) * (1 - a₅ * x + 2 * x ^ 2)) := by linear_combination h
    exact_mod_cast h'
  -- the elementary symmetric functions of the five traces
  obtain ⟨E1, hE1⟩ : ∃ e, e = a₁ + a₂ + a₃ + a₄ + a₅ := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ e, e = a₁ * a₂ + a₁ * a₃ + a₁ * a₄ + a₁ * a₅ + a₂ * a₃ + a₂ * a₄ + a₂ * a₅ + a₃ * a₄ + a₃ * a₅ +
      a₄ * a₅ := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ e, e = a₁ * a₂ * a₃ + a₁ * a₂ * a₄ + a₁ * a₂ * a₅ + a₁ * a₃ * a₄ + a₁ * a₃ * a₅ + a₁ * a₄ * a₅ +
      a₂ * a₃ * a₄ + a₂ * a₃ * a₅ + a₂ * a₄ * a₅ + a₃ * a₄ * a₅ := ⟨_, rfl⟩
  obtain ⟨E4, hE4⟩ : ∃ e, e = a₁ * a₂ * a₃ * a₄ + a₁ * a₂ * a₃ * a₅ + a₁ * a₂ * a₄ * a₅ + a₁ * a₃ * a₄ * a₅ +
      a₂ * a₃ * a₄ * a₅ := ⟨_, rfl⟩
  obtain ⟨E5, hE5⟩ : ∃ e, e = a₁ * a₂ * a₃ * a₄ * a₅ := ⟨_, rfl⟩
  have hq : ∀ x : ℝ, x ≠ 0 → 13 * (1 / x + 2 * x) ^ 5 + 78 * (1 / x + 2 * x) ^ 4 + 130 * (1 / x + 2 * x) ^ 3 -
      118 * (1 / x + 2 * x) - 36 = 13 * ((1 / x + 2 * x) ^ 5 - E1 * (1 / x + 2 * x) ^ 4 + E2 * (1 / x + 2 * x) ^ 3 -
        E3 * (1 / x + 2 * x) ^ 2 + E4 * (1 / x + 2 * x) - E5) := fun x hx => by
    have h := hz x
    subst hE1 hE2 hE3 hE4 hE5
    field_simp
    linear_combination h
  have k1 := hq 1 (by norm_num)
  have k2 := hq (-1) (by norm_num)
  have k3 := hq 2 (by norm_num)
  have k4 := hq (-2) (by norm_num)
  have k5 := hq 4 (by norm_num)
  norm_num at k1 k2 k3 k4 k5
  have e1 : E1 = -6 := by linarith
  have e2 : E2 = 10 := by linarith
  have e3 : E3 = 0 := by linarith
  have e4 : E4 = -118 / 13 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [points, powTrace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination hE1 - e1
  · have h : points [a₁, a₂, a₃, a₄, a₅] 2 = 2 ^ 2 + 1 - (E1 ^ 2 - 2 * E2 - 20) := by
      subst hE1 hE2
      simp only [points, powTrace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    rw [h, e1, e2]; norm_num
  · have h : points [a₁, a₂, a₃, a₄, a₅] 3 = 2 ^ 3 + 1 - (E1 ^ 3 - 3 * E1 * E2 + 3 * E3 - 6 * E1) := by
      subst hE1 hE2 hE3
      simp only [points, powTrace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    rw [h, e1, e2, e3]; norm_num
  · have h : points [a₁, a₂, a₃, a₄, a₅] 4 = 2 ^ 4 + 1 -
        (E1 ^ 4 - 4 * E1 ^ 2 * E2 + 2 * E2 ^ 2 + 4 * E1 * E3 - 4 * E4 - 8 * (E1 ^ 2 - 2 * E2) + 40) := by
      subst hE1 hE2 hE3 hE4
      simp only [points, powTrace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    rw [h, e1, e2, e3, e4]; norm_num

/-- **The Golay zeta is the zeta of no curve over `𝔽₂`**: its "number of points over `𝔽₁₆`" is not an integer. -/
theorem golay_not_curve {l : List ℝ} (hl : l.length = 5)
    (hfac : ∀ T : ℂ, zetaP 12597 golayCoeffs T = 13 / 12597 * (l.map fun a : ℝ => 1 - (a : ℂ) * T + 2 * T ^ 2).prod) :
    ¬ ∃ N : ℕ → ℤ, ∀ r, points l r = N r := by
  rintro ⟨N, hN⟩
  have h4 := (golay_points hl hfac).2.2.2
  rw [hN 4] at h4
  have : (13 * N 4 : ℤ) = 165 := by
    have h5 : (13 : ℝ) * N 4 = 165 := by rw [h4]; norm_num
    exact_mod_cast h5
  omega

/-- The Hamming zeta as a curve of genus 1: `5, 5, 5, 25` points. -/
theorem hamming_points :
    (∀ T : ℂ, zetaP 5 hamPz T = 1 / 5 * (1 - ((-2 : ℝ) : ℂ) * T + 2 * T ^ 2)) ∧
      points [-2] 1 = 5 ∧ points [-2] 2 = 5 ∧ points [-2] 3 = 5 ∧ points [-2] 4 = 25 := by
  refine ⟨fun T => ?_, ?_, ?_, ?_, ?_⟩
  · simp [zetaP, hamPz, sum_range_succ]; ring
  all_goals simp only [points, powTrace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num

/-- **Five points is the count of a curve**: `y² + y = x³ + x` has four affine points over `𝔽₂`, and one at infinity. -/
theorem hamming_curve :
    ((Fintype.card {p : ZMod 2 × ZMod 2 // p.2 ^ 2 + p.2 = p.1 ^ 3 + p.1} + 1 : ℕ) : ℝ) = points [-2] 1 := by
  rw [hamming_points.2.1]
  have h : Fintype.card {p : ZMod 2 × ZMod 2 // p.2 ^ 2 + p.2 = p.1 ^ 3 + p.1} = 4 := by decide +kernel
  rw [h]; norm_num

end RH.TwinObjects

#print axioms RH.TwinObjects.golayPz_eq
#print axioms RH.TwinObjects.pz_eq_zetaP
#print axioms RH.TwinObjects.golayA_eq
#print axioms RH.TwinObjects.duursma_eq_mds
#print axioms RH.TwinObjects.golay_unique
#print axioms RH.TwinObjects.golay_functional_zetaP
#print axioms RH.TwinObjects.codeRH_iff
#print axioms RH.TwinObjects.golay_hecke_located
#print axioms RH.TwinObjects.golay_traces
#print axioms RH.TwinObjects.golay_points
#print axioms RH.TwinObjects.golay_not_curve
#print axioms RH.TwinObjects.hamming_points
#print axioms RH.TwinObjects.hamming_curve
