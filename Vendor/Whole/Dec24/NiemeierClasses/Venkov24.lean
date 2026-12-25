import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.Design24

/-!
# Every root of an even unimodular lattice of `ℚ²⁴` sees the same number of roots

Tom, 2026-12-24 (the Niemeier job, part (B)). Put `x = r` in Venkov's identity (`design_of_goodLat`) for a root `r`
(`r · r = 4`). Every root `s` has `s · r ∈ {0, ±2, ±4}` (even, and `|s · r| ≤ 4`), with `±4` only for `s = ±r`; so
`32 + 4 M_r = (N/6) · 4`, `M_r = #{s : (s · r)² = 4}`. Hence:

* **`roots_eq_of_root`**: `N = 6 M_r + 48` for every root `r`: the number `M_r` of roots at angle `60°` or `120°` to `r`
  is the same for all roots, `M_r = N/6 − 8`. In the classical normalisation (`⟨r, r⟩ = 2`) this is
  `#{s : ⟨s, r⟩ = ±1} = 4h − 8` with `h = N/24`, the Coxeter number of the component of `r`; so all components have one
  Coxeter number and `N = 24 h` (the rest of part (B) is the classification of root systems by Coxeter number, which
  this file does not do).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NiemeierClasses

open RH.PlaneJoins (rL)

variable {A : AddSubgroup V24}

theorem dot_sq_le {s r : V24} (hs : s ⬝ᵥ s = 4) (hr : r ⬝ᵥ r = 4) : -4 ≤ s ⬝ᵥ r ∧ s ⬝ᵥ r ≤ 4 := by
  have h1 : 0 ≤ (s - r) ⬝ᵥ (s - r) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : 0 ≤ (s + r) ⬝ᵥ (s + r) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, hs, hr, dotProduct_comm r s] at h1 h2
  constructor <;> linarith

theorem eq_of_dot_four {s r : V24} (hs : s ⬝ᵥ s = 4) (hr : r ⬝ᵥ r = 4) (h : s ⬝ᵥ r = 4) : s = r := by
  have h1 : (s - r) ⬝ᵥ (s - r) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, hs, hr, h, dotProduct_comm r s]
    ring
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h1)

/-- The values of `(s · r)²` on the roots: `0`, `4` or `16`, and `16` only at `±r`. -/
theorem dot_sq_cases (hA : GoodLatN A) {s r : V24} (hs : s ∈ rootsOf24 A) (hr : r ∈ rootsOf24 A) :
    (s ⬝ᵥ r) ^ 2 = 0 ∨ (s ⬝ᵥ r) ^ 2 = 4 ∨ ((s ⬝ᵥ r) ^ 2 = 16 ∧ (s = r ∨ s = -r)) := by
  obtain ⟨t, ht⟩ := hA.integral s hs.1 r hr.1
  obtain ⟨h1, h2⟩ := dot_sq_le hs.2 hr.2
  rw [ht] at h1 h2 ⊢
  have ht1 : -2 ≤ t := by exact_mod_cast (show ((-2 : ℤ) : ℚ) ≤ t by push_cast; linarith)
  have ht2 : t ≤ 2 := by exact_mod_cast (show (t : ℚ) ≤ ((2 : ℤ) : ℚ) by push_cast; linarith)
  interval_cases t
  · right; right
    refine ⟨by norm_num, Or.inr ?_⟩
    have := eq_of_dot_four hs.2 (show (-r) ⬝ᵥ (-r) = 4 by rw [neg_dotProduct_neg]; exact hr.2)
      (by rw [dotProduct_neg, ht]; norm_num)
    exact this
  · right; left; norm_num
  · left; norm_num
  · right; left; norm_num
  · right; right
    exact ⟨by norm_num, Or.inl (eq_of_dot_four hs.2 hr.2 (by rw [ht]; norm_num))⟩

/-- **Every root sees `N/6 − 8` roots at angle `60°` or `120°`**: `N = 6 M_r + 48`. -/
theorem roots_eq_of_root (hA : GoodLatN A) {r : V24} (hr : r ∈ rootsOf24 A) :
    ∃ hfin : (rootsOf24 A).Finite,
      (rL A 1 : ℚ) = 6 * ((hfin.toFinset.filter fun s => (s ⬝ᵥ r) ^ 2 = 4).card : ℚ) + 48 := by
  classical
  have hfin := rootsOf_finite hA
  refine ⟨hfin, ?_⟩
  have hd := design_of_goodLat hA r
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hr.2] at hd
  set F := hfin.toFinset with hF
  have hmem : ∀ s, s ∈ F ↔ s ∈ rootsOf24 A := fun s => Set.Finite.mem_toFinset hfin
  have hrF : r ∈ F := (hmem r).2 hr
  have hnF : -r ∈ F := (hmem _).2 ⟨A.neg_mem hr.1, by rw [neg_dotProduct_neg]; exact hr.2⟩
  have hrn : r ≠ -r := by
    intro h
    have : r = 0 := by
      have h2 : (2 : ℚ) • r = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel r
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    rw [this] at hr
    simp [rootsOf24] at hr
  -- split the sum by the value of `(s · r)²`
  have hsplit : ∑ s ∈ F, (s ⬝ᵥ r) ^ 2 =
      ∑ s ∈ F, ((if (s ⬝ᵥ r) ^ 2 = 4 then 4 else 0) + (if s = r ∨ s = -r then 16 else 0)) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases dot_sq_cases hA ((hmem s).1 hs) hr with h | h | ⟨h, h'⟩
    · have hne : ¬ (s = r ∨ s = -r) := by
        rintro (rfl | rfl)
        · rw [hr.2] at h; norm_num at h
        · rw [neg_dotProduct, hr.2] at h; norm_num at h
      rw [h, if_neg (by norm_num), if_neg hne]; ring
    · have hne : ¬ (s = r ∨ s = -r) := by
        rintro (rfl | rfl)
        · rw [hr.2] at h; norm_num at h
        · rw [neg_dotProduct, hr.2] at h; norm_num at h
      rw [h, if_pos rfl, if_neg hne]; ring
    · rw [h, if_neg (by norm_num), if_pos h']; ring
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
    Finset.sum_const, Finset.sum_const, add_zero, add_zero, nsmul_eq_mul, nsmul_eq_mul] at hd
  have h2 : (F.filter fun s => s = r ∨ s = -r) = {r, -r} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨hrF, Or.inl rfl⟩
      · exact ⟨hnF, Or.inr rfl⟩
  rw [h2, Finset.card_pair hrn] at hd
  push_cast at hd
  linarith

/-- **The number of roots is `24 h`**: if `A` has a root, `24 ∣ N`. The `M_r` roots with `(s · r)² = 4` split into
`s · r = 2` and `s · r = −2` (negation), and `s ↦ r − s` pairs off those with `s · r = 2` (a fixed point `2s = r` would
have `s · r = 8`); so `M_r = 4 t` and `N = 24 (t + 2)`. -/
theorem roots_24_dvd (hA : GoodLatN A) {r : V24} (hr : r ∈ rootsOf24 A) : 24 ∣ rL A 1 := by
  classical
  obtain ⟨hfin, hN⟩ := roots_eq_of_root hA hr
  have hmem : ∀ s, s ∈ hfin.toFinset ↔ s ∈ rootsOf24 A := fun s => Set.Finite.mem_toFinset hfin
  have hneg : ∀ s ∈ rootsOf24 A, -s ∈ rootsOf24 A := fun s hs =>
    ⟨A.neg_mem hs.1, by rw [neg_dotProduct_neg]; exact hs.2⟩
  set P := hfin.toFinset.filter fun s => s ⬝ᵥ r = 2 with hP
  set Q := hfin.toFinset.filter fun s => s ⬝ᵥ r = -2 with hQ
  have hsplit : hfin.toFinset.filter (fun s => (s ⬝ᵥ r) ^ 2 = 4) = P ∪ Q := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union, hP, hQ]
    constructor
    · rintro ⟨hs, h⟩
      have : (s ⬝ᵥ r - 2) * (s ⬝ᵥ r + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h1 | h1
      · exact Or.inl ⟨hs, by linarith⟩
      · exact Or.inr ⟨hs, by linarith⟩
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩) <;> exact ⟨hs, by rw [h]; norm_num⟩
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_filter, hP, hQ] at h1 h2
    linarith [h1.2, h2.2]
  have hPQ : Q.card = P.card := by
    refine Finset.card_bij (fun s _ => -s) ?_ (fun a _ b _ h => neg_injective h) ?_
    · intro s hs
      simp only [Finset.mem_filter, hP, hQ] at hs ⊢
      exact ⟨(hmem _).2 (hneg s ((hmem s).1 hs.1)), by rw [neg_dotProduct, hs.2]; norm_num⟩
    · intro s hs
      refine ⟨-s, ?_, neg_neg s⟩
      simp only [Finset.mem_filter, hP, hQ] at hs ⊢
      exact ⟨(hmem _).2 (hneg s ((hmem s).1 hs.1)), by rw [neg_dotProduct, hs.2]⟩
  have hPeven : Even P.card := by
    have h0 : ∑ s ∈ P, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun s _ => r - s) (fun s _ => by decide) ?_ ?_ ?_
      · intro s hs _ heq
        simp only [Finset.mem_filter, hP] at hs
        have h2 : r = (2 : ℚ) • s := by
          rw [two_smul]
          nth_rewrite 1 [← heq]
          abel
        have h3 := hs.2
        rw [h2, dotProduct_smul, ((hmem s).1 hs.1).2] at h3
        norm_num at h3
      · intro s hs
        simp only [Finset.mem_filter, hP] at hs ⊢
        have hs' := (hmem s).1 hs.1
        refine ⟨(hmem _).2 ⟨A.sub_mem hr.1 hs'.1, ?_⟩, ?_⟩
        · simp only [sub_dotProduct, dotProduct_sub, hr.2, hs'.2, dotProduct_comm r s, hs.2]
          norm_num
        · rw [sub_dotProduct, hr.2, hs.2]
          norm_num
      · intro s _
        simp
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
    exact ZMod.natCast_eq_zero_iff_even.1 h0
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hPQ] at hN
  obtain ⟨t, ht⟩ := hPeven
  refine ⟨t + 2, ?_⟩
  have : (rL A 1 : ℚ) = ((24 * (t + 2) : ℕ) : ℚ) := by
    rw [hN, ht]
    push_cast
    ring
  exact_mod_cast this

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.dot_sq_le
#print axioms RH.NiemeierClasses.eq_of_dot_four
#print axioms RH.NiemeierClasses.dot_sq_cases
#print axioms RH.NiemeierClasses.roots_eq_of_root
#print axioms RH.NiemeierClasses.roots_24_dvd
