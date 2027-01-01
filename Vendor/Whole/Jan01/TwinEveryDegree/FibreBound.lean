import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LocalProd

/-!
# Prop. 2 (c6), part 2: the bound on one fibre

Lichtman, p. 6: "By Lemma 3, the normalized fiber sum is bounded in absolute value by `q^{−deg A} + O_q(q^{−ϵt})`."

A function on the short interval `deg s < t` of the form
`ε · Π_{P ∈ H} [P ∤ s − a_P] · Π_{P ∈ T₁} η_P(s − a_P)^{e_P} · Π_{P ∈ T₂} η_P(s − b_P)^{e′_P}`, `|ε| ≤ 1`, is `ε Π_P u_P(s)` with
`C_P = {a_P}_{H} ∪ {a_P}_{T₁} ∪ {b_P}_{T₂}` and `S_P = {a_P}_{T₁, e odd} ∆ {b_P}_{T₂, e′ odd}` (`local_identity`, by `uLocal_mul`).
`ShortComplete`, `shortComplete_err_le` and the local averages then give

* **`fibre_local_bound`**: `|Σ_{deg s < t} G(s)| ≤ q^t (q^{−Σ_{P ∈ A′} deg P} + 2√q (600ep/√q)^t)`, where `A′ ⊆ T₁` are primes with odd
  `e_P`, not in `H`, with `a_P ≠ b_P` when also in `T₂`, and `Σ_H deg P + Σ_{T₁} deg P + Σ_{T₂} deg P ≤ 600p·t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- The punctures `C_P`. -/
def locC (H T₁ T₂ : Finset F[X]) (a b : F[X] → F[X]) (P : F[X]) : Finset F[X] :=
  ((if P ∈ H then {a P} else ∅) ∪ (if P ∈ T₁ then {a P} else ∅)) ∪ (if P ∈ T₂ then {b P} else ∅)

open Classical in
/-- The characters `S_P`: the residues of odd total exponent. -/
def locS (T₁ T₂ : Finset F[X]) (a b : F[X] → F[X]) (e₁ e₂ : F[X] → ℕ) (P : F[X]) : Finset F[X] :=
  symmDiff (if P ∈ T₁ ∧ Odd (e₁ P) then {a P} else ∅) (if P ∈ T₂ ∧ Odd (e₂ P) then {b P} else ∅)

theorem ite_sub_ite (p q : Prop) [Decidable p] [Decidable q] (c : F[X]) :
    (if p ∧ q then ({c} : Finset F[X]) else ∅) ⊆ (if p then {c} else ∅) := by
  split_ifs with h1 h2 <;> simp_all

theorem locS_sub (H T₁ T₂ : Finset F[X]) (a b : F[X] → F[X]) (e₁ e₂ : F[X] → ℕ) (P : F[X]) :
    locS T₁ T₂ a b e₁ e₂ P ⊆ locC H T₁ T₂ a b P := by
  classical
  unfold locS locC
  refine symmDiff_le_sup.trans (sup_le ?_ ?_)
  · exact (ite_sub_ite _ _ _).trans (subset_union_right.trans subset_union_left)
  · exact (ite_sub_ite _ _ _).trans subset_union_right

theorem locC_sub (H T₁ T₂ : Finset F[X]) (a b : F[X] → F[X]) (P : F[X]) :
    locC H T₁ T₂ a b P ⊆ {a P, b P} := by
  classical
  unfold locC
  refine union_subset (union_subset ?_ ?_) ?_ <;> split_ifs <;> simp

theorem locC_card_le (H T₁ T₂ : Finset F[X]) (a b : F[X] → F[X]) (P : F[X]) :
    (locC H T₁ T₂ a b P).card ≤ 2 :=
  (card_le_card (locC_sub H T₁ T₂ a b P)).trans (card_insert_le _ _)

open Classical in
theorem prod_extend {s t : Finset F[X]} (hts : t ⊆ s) (g : F[X] → ℝ) (f : F[X] → ℝ)
    (hg : ∀ P ∈ s, P ∉ t → g P = 1) (hgf : ∀ P ∈ t, g P = f P) :
    ∏ P ∈ s, g P = ∏ P ∈ t, f P := by
  rw [← Finset.prod_subset hts fun P hP hPt => hg P hP hPt]
  exact Finset.prod_congr rfl hgf

open Classical in
/-- **The function on the short interval as a product of local factors.** -/
theorem local_identity (H T₁ T₂ : Finset F[X]) (a b : F[X] → F[X]) (e₁ e₂ : F[X] → ℕ)
    (he₁ : ∀ P ∈ T₁, 1 ≤ e₁ P) (he₂ : ∀ P ∈ T₂, 1 ≤ e₂ P) (x : F[X]) :
    (∏ P ∈ H, if P ∣ x - a P then (0 : ℝ) else 1) * (∏ P ∈ T₁, quadChar P (x - a P) ^ e₁ P) *
        ∏ P ∈ T₂, quadChar P (x - b P) ^ e₂ P =
      ∏ P ∈ H ∪ T₁ ∪ T₂, uLocal P (locC H T₁ T₂ a b P) (locS T₁ T₂ a b e₁ e₂ P) x := by
  have sH : H ⊆ H ∪ T₁ ∪ T₂ := subset_union_left.trans subset_union_left
  have s1 : T₁ ⊆ H ∪ T₁ ∪ T₂ := subset_union_right.trans subset_union_left
  have s2 : T₂ ⊆ H ∪ T₁ ∪ T₂ := subset_union_right
  have e0 : (∏ P ∈ H, if P ∣ x - a P then (0 : ℝ) else 1) =
      ∏ P ∈ H ∪ T₁ ∪ T₂, uLocal P (if P ∈ H then {a P} else ∅) ∅ x :=
    (prod_extend sH _ _ (fun P _ hP => by rw [if_neg hP, uLocal_empty])
      (fun P hP => by rw [if_pos hP, uLocal_punct])).symm
  have e1 : (∏ P ∈ T₁, quadChar P (x - a P) ^ e₁ P) =
      ∏ P ∈ H ∪ T₁ ∪ T₂, uLocal P (if P ∈ T₁ then {a P} else ∅)
        (if P ∈ T₁ ∧ Odd (e₁ P) then {a P} else ∅) x :=
    (prod_extend s1 _ _ (fun P _ hP => by rw [if_neg hP, if_neg (fun h => hP h.1), uLocal_empty])
      (fun P hP => by
        rw [if_pos hP, uLocal_char_pow P (a P) x (he₁ P hP)]
        congr 1; by_cases ho : Odd (e₁ P) <;> simp [ho, hP])).symm
  have e2 : (∏ P ∈ T₂, quadChar P (x - b P) ^ e₂ P) =
      ∏ P ∈ H ∪ T₁ ∪ T₂, uLocal P (if P ∈ T₂ then {b P} else ∅)
        (if P ∈ T₂ ∧ Odd (e₂ P) then {b P} else ∅) x :=
    (prod_extend s2 _ _ (fun P _ hP => by rw [if_neg hP, if_neg (fun h => hP h.1), uLocal_empty])
      (fun P hP => by
        rw [if_pos hP, uLocal_char_pow P (b P) x (he₂ P hP)]
        congr 1; by_cases ho : Odd (e₂ P) <;> simp [ho, hP])).symm
  rw [e0, e1, e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [uLocal_mul (empty_subset _) (ite_sub_ite _ _ _), ← Finset.bot_eq_empty, bot_symmDiff,
    Finset.bot_eq_empty,
    uLocal_mul ((ite_sub_ite _ _ _).trans subset_union_right) (ite_sub_ite _ _ _)]
  rfl

theorem sum_card_ite (s t : Finset F[X]) (hts : t ⊆ s) (c : F[X] → F[X]) :
    ∑ P ∈ s, (if P ∈ t then ({c P} : Finset F[X]) else ∅).card * P.natDegree = ∑ P ∈ t, P.natDegree := by
  calc _ = ∑ P ∈ s, (if P ∈ t then P.natDegree else 0) :=
        Finset.sum_congr rfl fun P _ => by split_ifs <;> simp
    _ = ∑ P ∈ s ∩ t, P.natDegree := Finset.sum_ite_mem _ _ _
    _ = _ := by rw [inter_eq_right.2 hts]

open Classical in
/-- **The bound on one fibre.** -/
theorem fibre_local_bound (hSC : ShortComplete F) (hF : ringChar F ≠ 2)
    (hq : (600 * Real.exp 1 * ringChar F) ^ 2 < (Fintype.card F : ℝ))
    {t : ℕ} (ht : 1 ≤ t) (H T₁ T₂ : Finset F[X])
    (hprime : ∀ P ∈ H ∪ T₁ ∪ T₂, P.Monic ∧ Irreducible P)
    (a b : F[X] → F[X]) (ha : ∀ P ∈ H ∪ T₁ ∪ T₂, (a P).natDegree < P.natDegree)
    (hb : ∀ P ∈ H ∪ T₁ ∪ T₂, (b P).natDegree < P.natDegree)
    (e₁ e₂ : F[X] → ℕ) (he₁ : ∀ P ∈ T₁, 1 ≤ e₁ P) (he₂ : ∀ P ∈ T₂, 1 ≤ e₂ P)
    (A' : Finset F[X]) (hA' : ∀ P ∈ A', P ∈ T₁ ∧ Odd (e₁ P) ∧ (P ∈ T₂ → a P ≠ b P))
    (hM : ∑ P ∈ H, P.natDegree + ∑ P ∈ T₁, P.natDegree + ∑ P ∈ T₂, P.natDegree ≤ 600 * ringChar F * t)
    (ε : ℝ) (hε : |ε| ≤ 1) (G : (Fin t → F) → ℝ)
    (hG : ∀ σ, G σ = ε * ((∏ P ∈ H, if P ∣ lowPoly t σ - a P then (0 : ℝ) else 1) *
      (∏ P ∈ T₁, quadChar P (lowPoly t σ - a P) ^ e₁ P) * ∏ P ∈ T₂, quadChar P (lowPoly t σ - b P) ^ e₂ P)) :
    |∑ σ, G σ| ≤ (Fintype.card F : ℝ) ^ t * (((Fintype.card F : ℝ)⁻¹) ^ (∑ P ∈ A', P.natDegree) +
      2 * Real.sqrt (Fintype.card F) * (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F)) ^ t) := by
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have sH : H ⊆ H ∪ T₁ ∪ T₂ := subset_union_left.trans subset_union_left
  have s1 : T₁ ⊆ H ∪ T₁ ∪ T₂ := subset_union_right.trans subset_union_left
  have s2 : T₂ ⊆ H ∪ T₁ ∪ T₂ := subset_union_right
  -- the function is `ε Π u_P`
  have hsum : ∑ σ, G σ = ε * ∑ σ : Fin t → F, ∏ P ∈ H ∪ T₁ ∪ T₂,
      uLocal P (locC H T₁ T₂ a b P) (locS T₁ T₂ a b e₁ e₂ P) (lowPoly t σ) := by
    rw [mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [hG σ, local_identity H T₁ T₂ a b e₁ e₂ he₁ he₂]
  -- Lemma 3
  have hdegC : ∀ P ∈ H ∪ T₁ ∪ T₂, ∀ c ∈ locC H T₁ T₂ a b P, c.natDegree < P.natDegree := by
    intro P hP c hc
    have := locC_sub H T₁ T₂ a b P hc
    rcases Finset.mem_insert.1 this with rfl | h
    · exact ha P hP
    · rw [Finset.mem_singleton.1 h]; exact hb P hP
  have hsc := hSC hF (H ∪ T₁ ∪ T₂) (locC H T₁ T₂ a b) (locS T₁ T₂ a b e₁ e₂) t hprime
    (fun P _ => locS_sub H T₁ T₂ a b e₁ e₂ P) hdegC ht
  -- the error term
  have hMle : ∑ P ∈ H ∪ T₁ ∪ T₂, (locC H T₁ T₂ a b P).card * P.natDegree ≤
      ∑ P ∈ H, P.natDegree + ∑ P ∈ T₁, P.natDegree + ∑ P ∈ T₂, P.natDegree := by
    calc _ ≤ ∑ P ∈ H ∪ T₁ ∪ T₂, ((if P ∈ H then ({a P} : Finset F[X]) else ∅).card * P.natDegree +
          (if P ∈ T₁ then ({a P} : Finset F[X]) else ∅).card * P.natDegree +
          (if P ∈ T₂ then ({b P} : Finset F[X]) else ∅).card * P.natDegree) :=
          Finset.sum_le_sum fun P _ => by
            rw [← add_mul, ← add_mul]
            refine Nat.mul_le_mul_right _ ?_
            unfold locC
            exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_card_ite _ _ sH, sum_card_ite _ _ s1,
            sum_card_ite _ _ s2]
  have herr := shortComplete_err_le hq ht (M := ∑ P ∈ H ∪ T₁ ∪ T₂, (locC H T₁ T₂ a b P).card * P.natDegree)
    (by exact_mod_cast hMle.trans hM)
  -- the local averages
  have havg : |∏ P ∈ H ∪ T₁ ∪ T₂, avgLocal F P (locC H T₁ T₂ a b P) (locS T₁ T₂ a b e₁ e₂ P)| ≤
      ((Fintype.card F : ℝ)⁻¹) ^ (∑ P ∈ A', P.natDegree) := by
    have hA's : A' ⊆ H ∪ T₁ ∪ T₂ := fun P hP => s1 (hA' P hP).1
    rw [Finset.abs_prod]
    calc _ ≤ ∏ P ∈ H ∪ T₁ ∪ T₂, (if P ∈ A' then (polyNorm P)⁻¹ else 1) := by
          refine Finset.prod_le_prod (fun P _ => abs_nonneg _) fun P hP => ?_
          split_ifs with hPA
          · obtain ⟨hP1, hodd, hab⟩ := hA' P hPA
            obtain ⟨hPm, hPi⟩ := hprime P hP
            refine abs_avgLocal_le hF hPm hPi (locS_sub H T₁ T₂ a b e₁ e₂ P) (locC_card_le H T₁ T₂ a b P)
              ⟨a P, ?_⟩ (hdegC P hP)
            unfold locS
            rw [if_pos ⟨hP1, hodd⟩, Finset.mem_symmDiff]
            left
            refine ⟨Finset.mem_singleton_self _, ?_⟩
            split_ifs with h2
            · exact fun h => hab h2.1 (Finset.mem_singleton.1 h)
            · exact Finset.notMem_empty _
          · exact abs_avgLocal_le_one P _ _
      _ = ∏ P ∈ A', (polyNorm P)⁻¹ := by
          rw [Finset.prod_ite_mem, inter_eq_right.2 hA's]
      _ = _ := by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl fun P _ => by rw [polyNorm, inv_pow]
  -- combine
  rw [hsum, abs_mul]
  set X := ∑ σ : Fin t → F, ∏ P ∈ H ∪ T₁ ∪ T₂,
    uLocal P (locC H T₁ T₂ a b P) (locS T₁ T₂ a b e₁ e₂ P) (lowPoly t σ) with hX
  set Y := ∏ P ∈ H ∪ T₁ ∪ T₂, avgLocal F P (locC H T₁ T₂ a b P) (locS T₁ T₂ a b e₁ e₂ P) with hY
  set E := 2 * Real.sqrt (Fintype.card F) * (600 * Real.exp 1 * ringChar F / Real.sqrt (Fintype.card F)) ^ t
  have h1 : |(Fintype.card F : ℝ)⁻¹ ^ t * X| ≤ |Y| + E := by
    have := hsc.trans herr
    have h2 := abs_sub_abs_le_abs_sub ((Fintype.card F : ℝ)⁻¹ ^ t * X) Y
    linarith
  have hXe : X = (Fintype.card F : ℝ) ^ t * ((Fintype.card F : ℝ)⁻¹ ^ t * X) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow, one_mul]
  have hqt : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ t := by positivity
  calc |ε| * |X| ≤ 1 * |X| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
    _ = (Fintype.card F : ℝ) ^ t * |(Fintype.card F : ℝ)⁻¹ ^ t * X| := by
        rw [one_mul]; conv_lhs => rw [hXe]
        rw [abs_mul, abs_of_nonneg hqt]
    _ ≤ (Fintype.card F : ℝ) ^ t * (|Y| + E) := mul_le_mul_of_nonneg_left h1 hqt
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hqt

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.local_identity
#print axioms RH.TwinEveryDegree.fibre_local_bound
