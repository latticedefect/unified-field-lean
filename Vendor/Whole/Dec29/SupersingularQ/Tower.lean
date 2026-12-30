import Vendor.Whole.Dec29.SupersingularQ.Models
import Vendor.Whole.Dec29.SupersingularQ.Traces
import Vendor.Whole.Dec29.TowerShape.Exact

/-!
# The supersingular inputs of `τ`'s tower over `𝔽_{pⁿ}`

Tom, 2026-12-29: "Prove TowerShape". Route: `dag/plans/2026-12-29_towershape_route.md`, steps 3 and 4; the curve half is
`RH.TowerShape.curve_side`, the counting half `RH.TowerShape.exact_of_mass`.

For `p ≥ 5` prime, `n ≥ 1`, `q = pⁿ`, with `RH.TowerShape.models p n t` the models over `𝔽_q` of trace `t`:

* **`hss`**: every trace `t` divisible by `p` that occurs has `t² ∈ {0, q, 4q}` (`trace_sq_of_even`,
  `trace_eq_zero_of_odd`);
* **`ss_sum_even`**: for `n` even the models with `p ∣ t` number `(q − 1)·d_p`, `d_p` the Eichler–Deuring count
  `RH.TowerShape.dp p` (`card_ssJ_of_even`: every supersingular `j` lies in `𝔽_{p²} ⊆ 𝔽_q`; `ssCount_eq_dp`: the Fermat
  tree's `⌊p/12⌋ + [p ≡ 2 (3)] + [p ≡ 3 (4)]` is `dp`); `ss_sum_even_le` is the inequality form;
* **`ss_sum_odd`**: for `n` odd, `(p − 1)·#{p ∣ t over 𝔽_q} = (q − 1)·#{t = 0 over 𝔽_p}` (`card_ssJ_of_odd`: the supersingular
  `j` lie in `𝔽_p`; over `𝔽_p`, `p ∣ t ↔ t = 0` by Hasse).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open RH.TowerCancellation

namespace RH.SupersingularQ

section

variable (p n : ℕ) [hp : Fact p.Prime]

/-- The models over `𝔽_{pⁿ}` with trace divisible by `p` (instances as in `RH.TowerShape.models`). -/
def ssModelsQ : Finset (GaloisField p n × GaloisField p n) :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  Finset.univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ (p : ℤ) ∣ (shortW ab.1 ab.2).traceOfFrobenius

/-- **The supersingular traces, `t² ∈ {0, q, 4q}`.** -/
theorem hss (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    ∀ t : ℤ, (p : ℤ) ∣ t → (RH.TowerShape.models p n t).Nonempty →
      t ^ 2 = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n := by
  intro t hpt ⟨ab, hab⟩
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  simp only [RH.TowerShape.models, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  obtain ⟨hd, ht⟩ := hab
  have h2 : (2 : GaloisField p n) ≠ 0 := two_ne_zero_of_char hp5
  haveI := isElliptic_shortW h2 hd
  have hF : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p n (by omega)]
  classical
  subst ht
  rcases Nat.even_or_odd n with he | ho
  · exact trace_sq_of_even hp5 hF he _ hpt
  · left
    rw [trace_eq_zero_of_odd hp5 hF ho _ hpt]
    ring

/-- The sum over the traces divisible by `p` is the number of models with `p ∣ a`. -/
theorem sum_card_models (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    ∑ t ∈ (RH.TowerShape.hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), (RH.TowerShape.models p n t).card =
      (ssModelsQ p n).card := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  have h2 : (2 : GaloisField p n) ≠ 0 := two_ne_zero_of_char hp5
  have hmaps : ∀ ab ∈ ssModelsQ p n, (shortW ab.1 ab.2).traceOfFrobenius ∈
      (RH.TowerShape.hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t) := by
    intro ab hab
    simp only [ssModelsQ, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    obtain ⟨hd, hdv⟩ := hab
    haveI := isElliptic_shortW h2 hd
    have hb := RH.FreyStitch.hasse_bound (shortW ab.1 ab.2)
    rw [GaloisField.card p n (by omega)] at hb
    rw [Finset.mem_filter, RH.TowerShape.mem_hrc]
    push_cast at hb ⊢
    exact ⟨hb, hdv⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := (Finset.mem_filter.1 ht).2
  congr 1
  ext ab
  simp only [RH.TowerShape.models, ssModelsQ, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hd, ht'⟩
    exact ⟨⟨hd, ht' ▸ hpt⟩, ht'⟩
  · rintro ⟨⟨hd, -⟩, ht'⟩
    exact ⟨hd, ht'⟩

theorem ssModelsQ_eq :
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    letI : DecidableEq (GaloisField p n) := Classical.decEq _
    ssModelsQ p n = (models (GaloisField p n)).filter fun ab => (p : ℤ) ∣ (shortW ab.1 ab.2).traceOfFrobenius := by
  ext ab
  simp only [ssModelsQ, models, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **`n` even: `(q − 1)·d_p` models with `p ∣ a`.** -/
theorem card_ssModelsQ_even (hp5 : 5 ≤ p) (he : Even n) (hn : 1 ≤ n) :
    (ssModelsQ p n).card = (p ^ n - 1) * ssCount p := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  have hF : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p n (by omega)]
  have h1 := card_ssModels (F := GaloisField p n) (p := p) hp5
  rw [card_ssJ_of_even p hp5 hF he, hF] at h1
  rw [← h1, ssModelsQ_eq]

/-- **`n` odd: `(q − 1)·#ssJ(𝔽_p)` models with `p ∣ a`.** -/
theorem card_ssModelsQ_odd (hp5 : 5 ≤ p) (ho : Odd n) :
    (ssModelsQ p n).card = (p ^ n - 1) * (ssJ (F := ZMod p) p).card := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  have hn : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero ho)
  have hF : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p n hn]
  have h1 := card_ssModels (F := GaloisField p n) (p := p) hp5
  rw [card_ssJ_of_odd p (by omega) hF ho, hF] at h1
  rw [← h1, ssModelsQ_eq]

/-- **Over `𝔽_p` the trace-`0` models are the models with `p ∣ a`, `(p − 1)·#ssJ(𝔽_p)` of them.** -/
theorem card_modelsWithTrace_zero (hp5 : 5 ≤ p) :
    (RH.WeilES.modelsWithTrace p 0).card = (p - 1) * (ssJ (F := ZMod p) p).card := by
  have h1 := card_ssModels (F := ZMod p) (p := p) hp5
  rw [ZMod.card] at h1
  rw [← h1]
  congr 1
  ext ab
  simp only [RH.WeilES.modelsWithTrace, models, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hd, ht⟩
    exact ⟨hd, by rw [ht]; exact dvd_zero _⟩
  · rintro ⟨hd, hdv⟩
    refine ⟨hd, ?_⟩
    haveI := isElliptic_shortW (two_ne_zero_of_char (F := ZMod p) hp5) hd
    have hb := RH.FreyStitch.hasse_bound (shortW ab.1 ab.2)
    rw [Nat.card_zmod] at hb
    obtain ⟨s, hs⟩ := hdv
    rw [hs] at hb ⊢
    have hs0 : s = 0 := by
      by_contra hs0
      have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
      have hnn : 0 ≤ s ^ 2 := sq_nonneg s
      have h1' : 1 ≤ s ^ 2 := by omega
      have hp' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
      have e : ((p : ℤ) * s) ^ 2 = (p : ℤ) ^ 2 * s ^ 2 := by ring
      rw [e] at hb
      have : (p : ℤ) ^ 2 * 1 ≤ (p : ℤ) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left h1' (sq_nonneg _)
      nlinarith
    rw [hs0, mul_zero]

/-- **The Fermat tree's count is the Eichler–Deuring `d_p`**: `⌊p/12⌋ + [p ≡ 2 (3)] + [p ≡ 3 (4)] =
`(p − 1)/12 + (1 − (−4/p))/4 + (1 − (−3/p))/3`. -/
theorem ssCount_eq_dp (hp5 : 5 ≤ p) : (ssCount p : ℚ) = RH.TowerShape.dp p := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h2Z : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h4 : legendreSym p (-4) = ZMod.χ₄ p := by
    rw [legendreSym.at_neg hp2, show (4 : ℤ) = 2 ^ 2 by norm_num, legendreSym.sq_one' p h2Z, mul_one]
  have h3 : legendreSym p (-3) = jacobiSym (-3) (p % 12) := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right (-3) hodd]
    rfl
  have hmod : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    have h2' : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1 h).symm
    have h3' : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 h
      omega
    omega
  have hdm : (p : ℚ) = 12 * ((p / 12 : ℕ) : ℚ) + ((p % 12 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod p 12).symm
  unfold ssCount RH.TowerShape.dp
  rw [h4, h3]
  rcases hmod with h | h | h | h
  · rw [h, ZMod.χ₄_nat_one_mod_four (by omega), if_neg (by omega), if_neg (by omega)]
    rw [h] at hdm
    rw [hdm]
    norm_num
  · rw [h, ZMod.χ₄_nat_one_mod_four (by omega), if_pos (by omega), if_neg (by omega)]
    rw [h] at hdm
    rw [hdm]
    norm_num
    ring
  · rw [h, ZMod.χ₄_nat_three_mod_four (by omega), if_neg (by omega), if_pos (by omega)]
    rw [h] at hdm
    rw [hdm]
    norm_num
    ring
  · rw [h, ZMod.χ₄_nat_three_mod_four (by omega), if_pos (by omega), if_pos (by omega)]
    rw [h] at hdm
    rw [hdm]
    norm_num
    ring

/-- **`n` even: `Σ_{p ∣ t} c(t) = (q − 1)·d_p`.** -/
theorem ss_sum_even (hp5 : 5 ≤ p) (hn : 1 ≤ n) (he : Even n) :
    (∑ t ∈ (RH.TowerShape.hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((RH.TowerShape.models p n t).card : ℚ)) =
      ((p : ℚ) ^ n - 1) * RH.TowerShape.dp p := by
  have hq1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  rw [← Nat.cast_sum, sum_card_models p n hp5 hn, card_ssModelsQ_even p n hp5 he hn, ← ssCount_eq_dp p hp5,
    Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_pow, Nat.cast_one]

/-- **`n` even, the inequality form.** -/
theorem ss_sum_even_le (hp5 : 5 ≤ p) (hn : 1 ≤ n) (he : Even n) :
    (∑ t ∈ (RH.TowerShape.hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((RH.TowerShape.models p n t).card : ℚ)) ≤
      ((p : ℚ) ^ n - 1) * RH.TowerShape.dp p :=
  (ss_sum_even p n hp5 hn he).le

/-- **`n` odd: `(p − 1)·Σ_{p ∣ t} c(t) = (q − 1)·#{a = 0 over 𝔽_p}`.** -/
theorem ss_sum_odd (hp5 : 5 ≤ p) (hn : 1 ≤ n) (ho : Odd n) :
    (∑ t ∈ (RH.TowerShape.hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((RH.TowerShape.models p n t).card : ℚ)) *
        ((p : ℚ) - 1) =
      ((p : ℚ) ^ n - 1) * ((RH.WeilES.modelsWithTrace p 0).card : ℚ) := by
  have hq1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  have hp1 : 1 ≤ p := hp.out.pos
  rw [← Nat.cast_sum, sum_card_models p n hp5 hn, card_ssModelsQ_odd p n hp5 ho, card_modelsWithTrace_zero p hp5,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
  ring

end

end RH.SupersingularQ
