import Vendor.Whole.Jan01.FromSymmetry.Groups
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# What special relativity keeps, with three, four or five places

`L` is a number made of `k` directions of space-time, linear in each, and kept by the turns of special relativity that keep the sign of time.

* **`pair_even`**: on axes it is zero unless, for any two axes together, their number is even. For two axes of space this is the half-turn in their plane. For time and one axis of space there is no half-turn: light does it. The boost by `3` makes the two directions of light in that plane three times as long and a third, and an odd number of factors `3` and `1/3` is never `1`.
* **`odd_zero`**: so with an odd number of places it is zero.
* `Two`: with four places there are two numbers: `β` on four different axes, `γ` on two pairs (`four_places`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.FromSymmetry

variable {k : ℕ} {i₀ : Fin 4}

/-- Kept by special relativity. -/
def KeptL (i₀ : Fin 4) (L : MultilinearMap ℝ (fun _ : Fin k => Fin 4 → ℝ) ℝ) : Prop := ∀ M ∈ Lorentz i₀, ∀ V, L (fun i => M *ᵥ V i) = L V

theorem half_ax (p q i : Fin 4) : half p q *ᵥ ax i = (if i = p ∨ i = q then (-1 : ℝ) else 1) • ax i := by
  funext a; rw [half, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = a
  · subst h; rfl
  · simp [ax, h]

theorem mix_ax (y z : Fin 4) (c s t : ℝ) (h : y ≠ z) (i : Fin 4) : mix y z c s t *ᵥ ax i = if i = y then c • ax y + t • ax z else if i = z then s • ax y + c • ax z else ax i := by
  funext a
  have e : (mix y z c s t *ᵥ ax i) a = mix y z c s t a i := by simp [mulVec, dotProduct, ax]
  rw [e]; unfold mix; rw [Matrix.of_apply]
  by_cases h1 : i = y
  · subst h1; by_cases h2 : a = i
    · subst h2; simp [ax, Ne.symm h]
    · by_cases h3 : a = z
      · subst h3; simp [ax, h, h2]
      · simp [ax, h2, h3, Ne.symm h2, Ne.symm h3]
  · by_cases h4 : i = z
    · subst h4; by_cases h2 : a = y
      · subst h2; simp [ax, h1]
      · by_cases h3 : a = i
        · subst h3; simp [ax, h1, Ne.symm h2]
        · simp [ax, h1, h2, h3, Ne.symm h2, Ne.symm h3]
    · by_cases h2 : a = y
      · subst h2; simp [ax, h1, h4]
      · by_cases h3 : a = z
        · subst h3; simp [ax, h1, h4, h2]
        · simp [ax, h1, h2, h3, h4, eq_comm]

/-- The boost by three. -/
theorem boost_mem (i₀ : Fin 4) {z : Fin 4} (h : i₀ ≠ z) : mix i₀ z (5 / 3) (4 / 3) (4 / 3) ∈ Lorentz i₀ := by
  refine ⟨turn_mix h ?_ ?_ ?_, by rw [det_mix h]; norm_num, by simp [mix]⟩ <;> simp [lz, Ne.symm h] <;> norm_num

/-- **Any two axes together come an even number of times.** -/
theorem pair_even {L : MultilinearMap ℝ (fun _ : Fin k => Fin 4 → ℝ) ℝ} (hL : KeptL i₀ L) {y z : Fin 4} (hyz : y ≠ z) {q : Fin k → Fin 4} (hq : L (fun i => ax (q i)) ≠ 0) :
    Even (univ.filter fun i => q i = y ∨ q i = z).card := by
  -- two axes of space
  have space : ∀ y z, y ≠ z → y ≠ i₀ → z ≠ i₀ → Even (univ.filter fun i => q i = y ∨ q i = z).card := fun y z hyz hy hz => by
    have hm : half y z ∈ Lorentz i₀ := ⟨turn_half _ _, det_half hyz, by rw [half, diagonal_apply_eq, if_neg (by rintro (e | e) <;> [exact hy e.symm; exact hz e.symm])]; exact one_pos⟩
    have h := hL _ hm fun i => ax (q i)
    simp only [half_ax] at h
    rw [L.map_smul_univ, smul_eq_mul, prod_ite, prod_const_one, mul_one, prod_const] at h
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at h; exact hq (by linarith)
  -- time and one axis of space
  have time : ∀ z, i₀ ≠ z → Even (univ.filter fun i => q i = i₀ ∨ q i = z).card := fun z hz => by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    refine hq ?_
    let E : Fin k → Bool → Fin 4 → ℝ := fun i b => if q i = i₀ ∨ q i = z then (if b then ax i₀ + ax z else ax i₀ - ax z) else ax (q i)
    let cf : Fin k → Bool → ℝ := fun i b => if q i = i₀ then 1 / 2 else if q i = z then (if b then 1 / 2 else -1 / 2) else if b then 1 else 0
    have ex : (fun i => (ax (q i) : Fin 4 → ℝ)) = fun i => ∑ b, cf i b • E i b := by
      funext i; rw [Fintype.sum_bool]; simp only [cf, E]
      by_cases h1 : q i = i₀
      · simp only [h1, if_pos, true_or]; simp only [if_true, Bool.false_eq_true, if_false]; module
      · by_cases h2 : q i = z
        · simp only [h2, if_neg (Ne.symm hz), or_true, if_true, Bool.false_eq_true, if_false]; module
        · simp [h1, h2]
    rw [ex, L.map_sum]
    refine sum_eq_zero fun σ _ => ?_
    rw [L.map_smul_univ]
    have z0 : L (fun i => E i (σ i)) = 0 := by
      have h := hL _ (boost_mem i₀ hz) fun i => E i (σ i)
      have w : ∀ i, mix i₀ z (5 / 3) (4 / 3) (4 / 3) *ᵥ E i (σ i) = (if q i = i₀ ∨ q i = z then (if σ i then (3 : ℝ) else 3⁻¹) else 1) • E i (σ i) := fun i => by
        simp only [E]
        by_cases h1 : q i = i₀ ∨ q i = z
        · simp only [if_pos h1]
          cases σ i
          · simp only [Bool.false_eq_true, if_false]
            rw [mulVec_sub, mix_ax _ _ _ _ _ hz, mix_ax _ _ _ _ _ hz, if_pos rfl, if_neg (Ne.symm hz), if_pos rfl]; module
          · simp only [if_true]
            rw [mulVec_add, mix_ax _ _ _ _ _ hz, mix_ax _ _ _ _ _ hz, if_pos rfl, if_neg (Ne.symm hz), if_pos rfl]; module
        · simp only [if_neg h1]
          push Not at h1
          rw [mix_ax _ _ _ _ _ hz, if_neg h1.1, if_neg h1.2, one_smul]
      simp only [w] at h
      rw [L.map_smul_univ, smul_eq_mul, prod_ite, prod_const_one, mul_one, prod_ite, prod_const, prod_const] at h
      obtain ⟨a, ha⟩ : ∃ a, a = ((univ.filter fun i => q i = i₀ ∨ q i = z).filter fun i => σ i = true).card := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = ((univ.filter fun i => q i = i₀ ∨ q i = z).filter fun i => ¬σ i = true).card := ⟨_, rfl⟩
      have hab : a + b = (univ.filter fun i => q i = i₀ ∨ q i = z).card := by rw [ha, hb]; exact card_filter_add_card_filter_not _
      rw [← ha, ← hb] at h
      have ne : a ≠ b := fun e => by rw [← hab, e] at hodd; exact (Nat.not_even_iff_odd.2 hodd) ⟨b, rfl⟩
      have : ((3 : ℝ) ^ a * 3⁻¹ ^ b - 1) * L (fun i => E i (σ i)) = 0 := by linarith
      refine (mul_eq_zero.1 this).resolve_left fun e => ne ?_
      have e' : (3 : ℝ) ^ a = 3 ^ b := by rw [inv_pow] at e; field_simp at e; linarith
      exact pow_right_injective₀ (by norm_num) (by norm_num) e'
    rw [z0, smul_zero]
  by_cases h1 : y = i₀
  · subst h1; exact time z hyz
  · by_cases h2 : z = i₀
    · subst h2
      have := time y (Ne.symm h1)
      simpa only [or_comm] using this
    · exact space y z hyz h1 h2

/-- A multilinear number in the axes. -/
theorem multi_expand (L : MultilinearMap ℝ (fun _ : Fin k => Fin 4 → ℝ) ℝ) (V : Fin k → Fin 4 → ℝ) : L V = ∑ s : Fin k → Fin 4, (∏ i, V i (s i)) * L fun i => ax (s i) := by
  have e : V = fun l => ∑ q, V l q • ax q := by funext l a; simp [ax]
  conv_lhs => rw [e]
  rw [MultilinearMap.map_sum]; simp only [MultilinearMap.map_smul_univ, smul_eq_mul]

/-- **With an odd number of places nothing is kept but zero.** -/
theorem odd_zero (hk : Odd k) {L : MultilinearMap ℝ (fun _ : Fin k => Fin 4 → ℝ) ℝ} (hL : KeptL i₀ L) (V : Fin k → Fin 4 → ℝ) : L V = 0 := by
  rw [multi_expand]
  refine sum_eq_zero fun q _ => ?_
  by_contra h
  have hq := right_ne_zero_of_mul h
  have h1 := pair_even hL (show (0 : Fin 4) ≠ 1 by decide) hq
  have h2 := pair_even hL (show (2 : Fin 4) ≠ 3 by decide) hq
  have hd : Disjoint (univ.filter fun i => q i = 0 ∨ q i = 1) (univ.filter fun i => q i = 2 ∨ q i = 3) := by
    rw [disjoint_left]; intro i a b
    have a := (mem_filter.1 a).2; have b := (mem_filter.1 b).2
    rcases a with a | a <;> rcases b with b | b <;> rw [a] at b <;> exact absurd b (by decide)
  have hu : (univ.filter fun i => q i = 0 ∨ q i = 1) ∪ (univ.filter fun i => q i = 2 ∨ q i = 3) = univ := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    generalize q i = a; fin_cases a <;> simp
  have hc := card_union_of_disjoint hd
  rw [hu, card_univ, Fintype.card_fin] at hc
  rw [hc] at hk
  exact (Nat.not_even_iff_odd.2 hk) (h1.add h2)

/-! ## Four places -/

/-- A sum over four places. -/
theorem sum_four (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ∑ q : Fin 4 → Fin 4, f (q 0) (q 1) (q 2) (q 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun q => (q 0, q 1, q 2, q 3), invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun q => by funext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [Fintype.sum_equiv e (fun q => f (q 0) (q 1) (q 2) (q 3)) (fun t => f t.1 t.2.1 t.2.2.1 t.2.2.2) fun q => rfl]
  simp only [Fintype.sum_prod_type]

/-- The number on four axes. -/
def on4 (L : MultilinearMap ℝ (fun _ : Fin 4 => Fin 4 → ℝ) ℝ) (a b c d : Fin 4) : ℝ := L ![ax a, ax b, ax c, ax d]

section Four

variable {L : MultilinearMap ℝ (fun _ : Fin 4 => Fin 4 → ℝ) ℝ}

theorem on4_eq (q : Fin 4 → Fin 4) : L (fun i => ax (q i)) = on4 L (q 0) (q 1) (q 2) (q 3) := by
  unfold on4; congr 1; funext i; fin_cases i <;> rfl

variable (hL : KeptL i₀ L)
include hL

/-- Zero by counting. -/
theorem on4_zero {a b c d y z : Fin 4} (hyz : y ≠ z) (h : ¬Even ((if a = y ∨ a = z then 1 else 0) + (if b = y ∨ b = z then 1 else 0) + (if c = y ∨ c = z then 1 else 0) + if d = y ∨ d = z then 1 else 0)) : on4 L a b c d = 0 := by
  by_contra hne
  have := pair_even hL hyz (q := ![a, b, c, d]) (by rw [on4_eq]; exact hne)
  rw [card_filter, Fin.sum_univ_four] at this
  exact h this

theorem on4_kept {M : Mat 4} (hM : M ∈ Lorentz i₀) (a b c d : Fin 4) : ∑ p, M p a * ∑ q, M q b * ∑ r, M r c * ∑ s, M s d * on4 L p q r s = on4 L a b c d := by
  have h := hL M hM ![ax a, ax b, ax c, ax d]
  rw [multi_expand] at h
  rw [show on4 L a b c d = L ![ax a, ax b, ax c, ax d] from rfl, ← h]
  simp only [on4_eq, Fin.prod_univ_four]
  rw [sum_four fun p q r s => (M *ᵥ (![ax a, ax b, ax c, ax d] : Fin 4 → Fin 4 → ℝ) 0) p * (M *ᵥ (![ax a, ax b, ax c, ax d] : Fin 4 → Fin 4 → ℝ) 1) q * (M *ᵥ (![ax a, ax b, ax c, ax d] : Fin 4 → Fin 4 → ℝ) 2) r * (M *ᵥ (![ax a, ax b, ax c, ax d] : Fin 4 → Fin 4 → ℝ) 3) s * on4 L p q r s]
  have col : ∀ j p : Fin 4, (M *ᵥ ax j) p = M p j := fun j p => by simp [mulVec, dotProduct, ax]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, col, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring

/-- Two places exchanged, on four different axes: the last two. -/
theorem on4_swap23 {a b y z : Fin 4} (hay : a ≠ y) (haz : a ≠ z) (hby : b ≠ y) (hbz : b ≠ z) (hab : a ≠ b) (hyz : y ≠ z) : on4 L a b z y = -on4 L a b y z := by
  obtain ⟨c, s, t, hc, hs, hm⟩ := (enough_lorentz le_rfl i₀).slant y z hyz
  obtain ⟨h1, h2⟩ := slant_numbers (lz_sq i₀) hyz hs hc hm.1
  have h := on4_kept hL hm a b y z
  simp only [col_mix y z c s t hyz, if_neg hay, if_neg haz, if_neg hby, if_neg hbz, if_true, if_neg (Ne.symm hyz)] at h
  have z1 : on4 L a b y y = 0 := on4_zero hL hay (by simp [hby, Ne.symm hab] <;> decide)
  have z2 : on4 L a b z z = 0 := on4_zero hL haz (by simp [hbz, Ne.symm hab] <;> decide)
  rw [z1, z2] at h
  have st : t ≠ 0 := by
    have ne : ∀ a, lz i₀ a ≠ 0 := fun a e => by have := lz_sq i₀ a; rw [e] at this; norm_num at this
    rw [h1]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hs (ne _)) (ne _))
  have hd : c ^ 2 - s * t = 1 := by rw [h1]; linear_combination h2
  have : s * t * (on4 L a b z y + on4 L a b y z) = 0 := by linear_combination h - on4 L a b y z * hd
  linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero hs st)]

theorem on4_swap12 {a b y z : Fin 4} (hay : a ≠ y) (haz : a ≠ z) (hby : b ≠ y) (hbz : b ≠ z) (hab : a ≠ b) (hyz : y ≠ z) : on4 L a z y b = -on4 L a y z b := by
  obtain ⟨c, s, t, hc, hs, hm⟩ := (enough_lorentz le_rfl i₀).slant y z hyz
  obtain ⟨h1, h2⟩ := slant_numbers (lz_sq i₀) hyz hs hc hm.1
  have h := on4_kept hL hm a y z b
  simp only [col_mix y z c s t hyz, if_neg hay, if_neg haz, if_neg hby, if_neg hbz, if_true, if_neg (Ne.symm hyz)] at h
  have z1 : on4 L a y y b = 0 := on4_zero hL hay (by simp [hby, Ne.symm hab] <;> decide)
  have z2 : on4 L a z z b = 0 := on4_zero hL haz (by simp [hbz, Ne.symm hab] <;> decide)
  rw [z1, z2] at h
  have st : t ≠ 0 := by
    have ne : ∀ a, lz i₀ a ≠ 0 := fun a e => by have := lz_sq i₀ a; rw [e] at this; norm_num at this
    rw [h1]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hs (ne _)) (ne _))
  have hd : c ^ 2 - s * t = 1 := by rw [h1]; linear_combination h2
  have : s * t * (on4 L a z y b + on4 L a y z b) = 0 := by linear_combination h - on4 L a y z b * hd
  linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero hs st)]

/-- Two pairs: one axis changed. -/
theorem on4_pair {a y z : Fin 4} (hay : a ≠ y) (haz : a ≠ z) (hyz : y ≠ z) : lz i₀ z * on4 L a z a z = lz i₀ y * on4 L a y a y ∧ lz i₀ z * on4 L z a z a = lz i₀ y * on4 L y a y a := by
  obtain ⟨c, s, t, hc, hs, hm⟩ := (enough_lorentz le_rfl i₀).slant y z hyz
  have hε := lz_sq i₀
  obtain ⟨h1, h2⟩ := slant_numbers hε hyz hs hc hm.1
  have t2 : t ^ 2 = s ^ 2 := by rw [h1]; linear_combination s ^ 2 * lz i₀ z ^ 2 * hε y + s ^ 2 * hε z
  have hc2 : 1 - c ^ 2 = s ^ 2 * (lz i₀ y * lz i₀ z) := by linarith
  constructor
  · have h := on4_kept hL hm a y a y
    simp only [col_mix y z c s t hyz, if_neg hay, if_neg haz, if_true] at h
    have z1 : on4 L a y a z = 0 := on4_zero hL hay (by simp [hay, haz, Ne.symm hyz, Ne.symm haz] <;> decide)
    have z2 : on4 L a z a y = 0 := on4_zero hL hay (by simp [hay, haz, Ne.symm hyz, Ne.symm haz] <;> decide)
    rw [z1, z2] at h
    have : s ^ 2 * (on4 L a z a z - lz i₀ y * lz i₀ z * on4 L a y a y) = 0 := by linear_combination h - on4 L a z a z * t2 + on4 L a y a y * hc2
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hs)
    linear_combination lz i₀ z * this + lz i₀ y * on4 L a y a y * hε z
  · have h := on4_kept hL hm y a y a
    simp only [col_mix y z c s t hyz, if_neg hay, if_neg haz, if_true] at h
    have z1 : on4 L y a z a = 0 := on4_zero hL hay (by simp [hay, haz, Ne.symm hyz, Ne.symm haz] <;> decide)
    have z2 : on4 L z a y a = 0 := on4_zero hL hay (by simp [hay, haz, Ne.symm hyz, Ne.symm haz] <;> decide)
    rw [z1, z2] at h
    have : s ^ 2 * (on4 L z a z a - lz i₀ y * lz i₀ z * on4 L y a y a) = 0 := by linear_combination h - on4 L z a z a * t2 + on4 L y a y a * hc2
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hs)
    linear_combination lz i₀ z * this + lz i₀ y * on4 L y a y a * hε z

end Four

end RH.TorsionForms
