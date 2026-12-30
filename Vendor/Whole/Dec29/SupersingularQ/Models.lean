import Vendor.Whole.Dec29.SupersingularQ.SsJ
import Vendor.Whole.Dec18.TurokCmHartnollMp.TowerCancellation

/-!
# The models `y² = x³ + Ax + B` over `𝔽_q` with a given `j`, and the supersingular models

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_supersingular_found.md`, part (b).

* `j_shortW`: `j(y² = x³ + Ax + B) = 6912A³/(4A³ + 27B²)` (`jAB`);
* **`card_fibre_jAB`**: every `j₀ ∈ F` is the `j` of exactly `q − 1` models: `A = 0` at `j₀ = 0`, `B = 0` at `j₀ = 1728`,
  and otherwise `(λ²c, λ³c)`, `λ ∈ F^×`, `c = 27j₀/(4(1728 − j₀))` (the bijection of `RH.WeilFamily.sum_generic`);
* `dvd_trace_shortW_iff`: `p ∣ a(A, B) ↔ j(A, B) ∈ ssJ` (Hasse over `𝔽_q`, `mem_ssJ_iff_hasse`);
* **`card_ssModels`**: the models with `p ∣ a` number `(q − 1)·#ssJ`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open RH.TowerCancellation

namespace RH.SupersingularQ

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `j(y² = x³ + Ax + B) = 6912A³/(4A³ + 27B²)`. -/
def jAB (A B : F) : F := 6912 * A ^ 3 / (4 * A ^ 3 + 27 * B ^ 2)

/-- The models: `(A, B)` with `4A³ + 27B² ≠ 0`. -/
def models (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (F × F) :=
  Finset.univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0

theorem mem_models {ab : F × F} : ab ∈ models F ↔ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 := by
  simp [models]

/-- `y² = x³ + Ax + B` is elliptic when `4A³ + 27B² ≠ 0` (as `RH.RankinPower.isElliptic_shortW`). -/
theorem isElliptic_shortW (h2 : (2 : F) ≠ 0) {A B : F} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (shortW A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortW A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  exact mul_ne_zero (neg_ne_zero.2 h16) h

/-- **`j(y² = x³ + Ax + B) = 6912A³/(4A³ + 27B²)`.** -/
theorem j_shortW (h2 : (2 : F) ≠ 0) {A B : F} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    @WeierstrassCurve.j F _ (shortW A B) (isElliptic_shortW h2 h) = jAB A B := by
  haveI := isElliptic_shortW h2 h
  have hΔ : (shortW A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hc4 : (shortW A B).c₄ = -48 * A := by
    simp [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hΔ, hc4, jAB]
  field_simp
  ring

theorem four_ne_zero' (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2

theorem twentyseven_ne_zero' (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  rw [show (27 : F) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3

theorem n1728_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : (1728 : F) ≠ 0 := by
  rw [show (1728 : F) = 2 ^ 6 * 3 ^ 3 by norm_num]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)

theorem n6912_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : (6912 : F) ≠ 0 := by
  rw [show (6912 : F) = 2 ^ 8 * 3 ^ 3 by norm_num]; exact mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 3 h3)

theorem jAB_eq_zero_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {A B : F} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    jAB A B = 0 ↔ A = 0 := by
  rw [jAB, div_eq_zero_iff, or_iff_left h, mul_eq_zero, or_iff_right (n6912_ne_zero h2 h3),
    pow_eq_zero_iff (by norm_num)]

theorem jAB_eq_1728_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {A B : F} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    jAB A B = 1728 ↔ B = 0 := by
  rw [jAB, div_eq_iff h]
  constructor
  · intro hj
    have hB : (1728 * 27 : F) * B ^ 2 = 0 := by linear_combination (-1 : F) * hj
    have hc : (1728 * 27 : F) ≠ 0 := mul_ne_zero (n1728_ne_zero h2 h3) (twentyseven_ne_zero' h3)
    exact (pow_eq_zero_iff (by norm_num)).1 ((mul_eq_zero.1 hB).resolve_left hc)
  · rintro rfl
    ring

/-- **Every `j₀` is the `j` of exactly `q − 1` models.** -/
theorem card_fibre_jAB (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (j₀ : F) :
    ((models F).filter fun ab => jAB ab.1 ab.2 = j₀).card = Fintype.card F - 1 := by
  have hs : (Finset.univ.filter fun l : F => l ≠ 0).card = Fintype.card F - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have h4 := four_ne_zero' h2
  have h27 := twentyseven_ne_zero' h3
  have h1728 := n1728_ne_zero h2 h3
  rw [← hs]
  symm
  by_cases hj0 : j₀ = 0
  · subst hj0
    refine Finset.card_bij' (fun l _ => ((0 : F), l)) (fun ab _ => ab.2) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hd : 4 * (0 : F) ^ 3 + 27 * l ^ 2 ≠ 0 := by simpa using mul_ne_zero h27 (pow_ne_zero 2 hl)
      simp only [Finset.mem_filter, mem_models]
      exact ⟨hd, (jAB_eq_zero_iff h2 h3 hd).2 rfl⟩
    · intro ab hab
      simp only [Finset.mem_filter, mem_models] at hab
      have hA := (jAB_eq_zero_iff h2 h3 hab.1).1 hab.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hB
      apply hab.1
      rw [hA, hB]; ring
    · intro l _; rfl
    · intro ab hab
      simp only [Finset.mem_filter, mem_models] at hab
      have hA := (jAB_eq_zero_iff h2 h3 hab.1).1 hab.2
      exact Prod.ext hA.symm rfl
  by_cases hj1 : j₀ = 1728
  · subst hj1
    refine Finset.card_bij' (fun l _ => (l, (0 : F))) (fun ab _ => ab.1) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hd : 4 * l ^ 3 + 27 * (0 : F) ^ 2 ≠ 0 := by simpa using mul_ne_zero h4 (pow_ne_zero 3 hl)
      simp only [Finset.mem_filter, mem_models]
      exact ⟨hd, (jAB_eq_1728_iff h2 h3 hd).2 rfl⟩
    · intro ab hab
      simp only [Finset.mem_filter, mem_models] at hab
      have hB := (jAB_eq_1728_iff h2 h3 hab.1).1 hab.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hA
      apply hab.1
      rw [hA, hB]; ring
    · intro l _; rfl
    · intro ab hab
      simp only [Finset.mem_filter, mem_models] at hab
      have hB := (jAB_eq_1728_iff h2 h3 hab.1).1 hab.2
      exact Prod.ext rfl hB.symm
  -- the generic `j₀`
  have h1728j : (1728 : F) - j₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hj1)
  have hden : (4 : F) * (1728 - j₀) ≠ 0 := mul_ne_zero h4 h1728j
  set c : F := 27 * j₀ / (4 * (1728 - j₀)) with hc
  have hc' : c * (4 * (1728 - j₀)) = 27 * j₀ := by rw [hc]; field_simp
  have hc0 : c ≠ 0 := by
    rw [hc]; exact div_ne_zero (mul_ne_zero h27 hj0) hden
  have hjc : 6912 * c = j₀ * (4 * c + 27) := by linear_combination hc'
  have h4c : 4 * c + 27 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hjc
    exact hc0 ((mul_eq_zero.1 hjc).resolve_left (n6912_ne_zero h2 h3))
  refine Finset.card_bij' (fun l _ => (l ^ 2 * c, l ^ 3 * c)) (fun ab _ => ab.2 / ab.1) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hd : 4 * (l ^ 2 * c) ^ 3 + 27 * (l ^ 3 * c) ^ 2 ≠ 0 := by
      rw [show 4 * (l ^ 2 * c) ^ 3 + 27 * (l ^ 3 * c) ^ 2 = l ^ 6 * c ^ 2 * (4 * c + 27) by ring]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hl) (pow_ne_zero 2 hc0)) h4c
    simp only [Finset.mem_filter, mem_models]
    refine ⟨hd, ?_⟩
    rw [jAB, div_eq_iff hd]
    linear_combination (l ^ 6 * c ^ 2) * hjc
  · intro ab hab
    simp only [Finset.mem_filter, mem_models] at hab
    have hA : ab.1 ≠ 0 := fun hA => hj0 (hab.2 ▸ (jAB_eq_zero_iff h2 h3 hab.1).2 hA)
    have hB : ab.2 ≠ 0 := fun hB => hj1 (hab.2 ▸ (jAB_eq_1728_iff h2 h3 hab.1).2 hB)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact div_ne_zero hB hA
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    field_simp
  · intro ab hab
    simp only [Finset.mem_filter, mem_models] at hab
    obtain ⟨hd, hj⟩ := hab
    have hA : ab.1 ≠ 0 := fun hA => hj0 (hj ▸ (jAB_eq_zero_iff h2 h3 hd).2 hA)
    have hjAB : 6912 * ab.1 ^ 3 = j₀ * (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) := by
      rw [jAB, div_eq_iff hd] at hj; exact hj
    have hAc : ab.1 ^ 3 = c * ab.2 ^ 2 := by
      apply mul_right_cancel₀ hden
      linear_combination hjAB - ab.2 ^ 2 * hc'
    refine Prod.ext ?_ ?_
    · dsimp only
      field_simp
      linear_combination -hAc
    · dsimp only
      field_simp
      linear_combination -ab.2 * hAc

/-- **`p ∣ a(A, B) ↔ j(A, B)` is supersingular.** -/
theorem dvd_trace_shortW_iff {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) {A B : F}
    (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (p : ℤ) ∣ (shortW A B).traceOfFrobenius ↔ jAB A B ∈ ssJ (F := F) p := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff F p] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  haveI := isElliptic_shortW h2 h
  rw [dvd_traceOfFrobenius_iff (by omega) (shortW A B), ← mem_ssJ_iff_hasse p (by omega) (shortW A B),
    j_shortW h2 h]

theorem two_ne_zero_of_char {p : ℕ} [CharP F p] (hp5 : 5 ≤ p) : (2 : F) ≠ 0 := by
  intro h0
  have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
  rw [CharP.cast_eq_zero_iff F p] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem three_ne_zero_of_char {p : ℕ} [CharP F p] (hp5 : 5 ≤ p) : (3 : F) ≠ 0 := by
  intro h0
  have : ((3 : ℕ) : F) = 0 := by exact_mod_cast h0
  rw [CharP.cast_eq_zero_iff F p] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- **The models with `p ∣ a` number `(q − 1)·#ssJ`.** -/
theorem card_ssModels {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) :
    ((models F).filter fun ab => (p : ℤ) ∣ (shortW ab.1 ab.2).traceOfFrobenius).card =
      (Fintype.card F - 1) * (ssJ (F := F) p).card := by
  have h2 := two_ne_zero_of_char (F := F) hp5
  have h3 := three_ne_zero_of_char (F := F) hp5
  have hmaps : ∀ ab ∈ (models F).filter fun ab => (p : ℤ) ∣ (shortW ab.1 ab.2).traceOfFrobenius,
      jAB ab.1 ab.2 ∈ ssJ (F := F) p := by
    intro ab hab
    simp only [Finset.mem_filter, mem_models] at hab
    exact (dvd_trace_shortW_iff hp5 hab.1).1 hab.2
  have hfib : ∀ j₀ ∈ ssJ (F := F) p,
      (((models F).filter fun ab => (p : ℤ) ∣ (shortW ab.1 ab.2).traceOfFrobenius).filter
        fun ab => jAB ab.1 ab.2 = j₀).card = Fintype.card F - 1 := by
    intro j₀ hj₀
    rw [← card_fibre_jAB h2 h3 j₀]
    congr 1
    ext ab
    simp only [Finset.mem_filter, mem_models]
    constructor
    · rintro ⟨⟨hd, -⟩, hj⟩; exact ⟨hd, hj⟩
    · rintro ⟨hd, hj⟩
      exact ⟨⟨hd, (dvd_trace_shortW_iff hp5 hd).2 (hj ▸ hj₀)⟩, hj⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ab : F × F => jAB ab.1 ab.2) (t := ssJ (F := F) p) hmaps,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

end

end RH.SupersingularQ
