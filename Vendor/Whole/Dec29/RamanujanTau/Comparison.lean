import Mathlib

/-!
# The comparison: an eigenvalue of the tower must sit in odd degree, where Weil II bounds it

Tom, 2026-12-29: "Go after Sym¹⁰". On the surface `U = {4A³ + 27B² ≠ 0}` the Lefschetz trace formula writes `τ`'s tower sum as
`Σ_{i ≤ 4} (−1)ⁱ Σ_{z ∈ Mᵢ} zᴺ`, `Mᵢ` the (untwisted) Frobenius eigenvalues on `Hⁱ_c` with `‖z‖ ≤ p^{5 + i/2}` (Weil II), and
the tower identity writes it as `−(pᴺ − 1)(1 + γ₁ᴺ + γ₂ᴺ)`. Exponential sums with distinct bases are independent
(`exp_coeff_eq_zero`, from Dedekind's independence of characters), so the base `pγ₂`, which the tower carries with a negative
sign and nothing else can cancel when `‖γ₂‖ > p^{11/2}`, sits in an odd degree `i ≤ 3`: `‖pγ₂‖ ≤ p^{13/2}`.

* `exp_coeff_eq_zero`: if `Σ_{u ∈ S} c u · uᴺ = 0` for every `N ≥ 1`, then `c u = 0` for every `u ≠ 0` in `S`;
* **`gamma_bound`**: `‖γ₁‖, ‖γ₂‖ ≤ p^{11/2}`;
* **`tau_bound_of_traces`**: `‖γ₁ + γ₂‖ ≤ 2p^{11/2}`.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace RH.RamanujanTau

/-- `n ↦ uⁿ` as a monoid hom from `Multiplicative ℕ`. -/
def powHom (u : ℂ) : Multiplicative ℕ →* ℂ where
  toFun n := u ^ (Multiplicative.toAdd n)
  map_one' := by simp
  map_mul' a b := by simp [pow_add]

theorem powHom_injective : Function.Injective powHom := by
  intro u v h
  have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  simpa [powHom] using this

/-- **Exponential sums with distinct bases are independent** (for `N ≥ 1`). -/
theorem exp_coeff_eq_zero (S : Finset ℂ) (c : ℂ → ℂ) (h : ∀ N : ℕ, 1 ≤ N → ∑ u ∈ S, c u * u ^ N = 0) :
    ∀ u ∈ S, u ≠ 0 → c u = 0 := by
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp
    (fun u : S => powHom (u : ℂ)) (fun a b hab => Subtype.ext (powHom_injective hab))
  rw [Fintype.linearIndependent_iff] at hli
  have key := hli (fun u => c u * u) (by
    funext n
    simp only [Finset.sum_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have := h (Multiplicative.toAdd n + 1) (by omega)
    rw [← Finset.sum_coe_sort S] at this
    simpa [powHom, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this)
  intro u hu hu0
  have := key ⟨u, hu⟩
  exact (mul_eq_zero.1 this).resolve_right hu0

/-- The signed count of `u` in the tower's exponential sum `−p^N − (pγ₁)^N − (pγ₂)^N + 1 + γ₁^N + γ₂^N`. -/
def towerCoeff (p : ℕ) (γ₁ γ₂ u : ℂ) : ℂ :=
  -(if u = p then 1 else 0) - (if u = p * γ₁ then 1 else 0) - (if u = p * γ₂ then 1 else 0) +
    (if u = 1 then 1 else 0) + (if u = γ₁ then 1 else 0) + (if u = γ₂ then 1 else 0)

/-- The tower's bases. -/
def towerBases (p : ℕ) (γ₁ γ₂ : ℂ) : Finset ℂ := {(p : ℂ), p * γ₁, p * γ₂, 1, γ₁, γ₂}

theorem tower_sum_eq (p : ℕ) (γ₁ γ₂ : ℂ) (N : ℕ) (S : Finset ℂ) (hS : towerBases p γ₁ γ₂ ⊆ S) :
    ∑ u ∈ S, towerCoeff p γ₁ γ₂ u * u ^ N = -(((p : ℂ) ^ N - 1) * (1 + γ₁ ^ N + γ₂ ^ N)) := by
  have hmem : ∀ v ∈ towerBases p γ₁ γ₂, v ∈ S := fun v hv => hS hv
  simp only [towerCoeff, add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', towerBases] at hmem ⊢
  rw [if_pos (hmem _ (by simp)), if_pos (hmem _ (by simp)), if_pos (hmem _ (by simp)), if_pos (hmem _ (by simp)),
    if_pos (hmem _ (by simp)), if_pos (hmem _ (by simp))]
  ring

/-- The signed count of `u` in the cohomology side `Σ_{i < 5} (−1)ⁱ Σ_{z ∈ Mᵢ} zᴺ`. -/
def cohCoeff (M : ℕ → Multiset ℂ) (u : ℂ) : ℂ := ∑ i ∈ range 5, (-1) ^ i * ((M i).count u : ℂ)

theorem coh_sum_eq (M : ℕ → Multiset ℂ) (N : ℕ) (S : Finset ℂ) (hS : ∀ i ∈ range 5, ∀ z ∈ M i, z ∈ S) :
    ∑ u ∈ S, cohCoeff M u * u ^ N = ∑ i ∈ range 5, (-1) ^ i * ((M i).map fun z => z ^ N).sum := by
  simp only [cohCoeff, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum]
  congr 1
  symm
  rw [Finset.sum_multiset_map_count, Finset.sum_subset (fun z hz => hS i hi z (Multiset.mem_toFinset.1 hz))
    (fun u _ hu => by rw [Multiset.count_eq_zero.2 (fun h => hu (Multiset.mem_toFinset.2 h))]; simp)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [nsmul_eq_mul]

/-- **The comparison.** If the Frobenius eigenvalues `Mᵢ` (`i < 5`) on `Hⁱ_c` satisfy Weil II's bound `‖z‖ ≤ p^{5 + i/2}` and
`Σ_{i<5} (−1)ⁱ Σ_{z ∈ Mᵢ} zᴺ = −(pᴺ − 1)(1 + γ₁ᴺ + γ₂ᴺ)` for every `N ≥ 1`, then `‖γ₁‖, ‖γ₂‖ ≤ p^{11/2}`. -/
theorem gamma_bound (p : ℕ) (hp : 1 < p) (γ₁ γ₂ : ℂ) (M : ℕ → Multiset ℂ)
    (hw : ∀ i ∈ range 5, ∀ z ∈ M i, ‖z‖ ≤ (p : ℝ) ^ ((5 : ℝ) + i / 2))
    (htr : ∀ N : ℕ, 1 ≤ N → ∑ i ∈ range 5, (-1) ^ i * ((M i).map fun z => z ^ N).sum =
      -(((p : ℂ) ^ N - 1) * (1 + γ₁ ^ N + γ₂ ^ N))) :
    ‖γ₁‖ ≤ (p : ℝ) ^ ((11 : ℝ) / 2) ∧ ‖γ₂‖ ≤ (p : ℝ) ^ ((11 : ℝ) / 2) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  -- one bound, for the larger of the two
  have key : ∀ a b : ℂ, ‖a‖ ≤ ‖b‖ →
      (∀ N : ℕ, 1 ≤ N → ∑ i ∈ range 5, (-1) ^ i * ((M i).map fun z => z ^ N).sum =
        -(((p : ℂ) ^ N - 1) * (1 + a ^ N + b ^ N))) → ‖b‖ ≤ (p : ℝ) ^ ((11 : ℝ) / 2) := by
    intro a b hab htr'
    by_contra hb
    push_neg at hb
    set S : Finset ℂ := towerBases p a b ∪ (range 5).biUnion fun i => (M i).toFinset with hSdef
    have hS1 : towerBases p a b ⊆ S := Finset.subset_union_left
    have hS2 : ∀ i ∈ range 5, ∀ z ∈ M i, z ∈ S := fun i hi z hz =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, Multiset.mem_toFinset.2 hz⟩)
    have hzero := exp_coeff_eq_zero S (fun u => cohCoeff M u - towerCoeff p a b u) (fun N hN => by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [coh_sum_eq M N S hS2, tower_sum_eq p a b N S hS1, htr' N hN, sub_self])
    set w : ℂ := p * b with hw'
    have hpow : (0 : ℝ) < (p : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos hp0 _
    have hbpos : 0 < ‖b‖ := lt_trans hpow hb
    have hwn : ‖w‖ = p * ‖b‖ := by rw [hw', norm_mul, Complex.norm_natCast]
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hwn; nlinarith
    have hwS : w ∈ S := hS1 (by simp [towerBases, hw'])
    have hc := hzero w hwS hw0
    -- the tower's coefficient at `w` is negative
    have hbig : (p : ℝ) ^ ((13 : ℝ) / 2) < ‖w‖ := by
      rw [hwn, show (13 : ℝ) / 2 = 1 + 11 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
      exact mul_lt_mul_of_pos_left hb hp0
    have h13 : (p : ℝ) < (p : ℝ) ^ ((13 : ℝ) / 2) := by
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hp1 (by norm_num)
    have h1 : (1 : ℝ) < (p : ℝ) ^ ((13 : ℝ) / 2) := lt_trans hp1 h13
    have hne_p : w ≠ (p : ℂ) := fun h => by
      rw [h, Complex.norm_natCast] at hbig; linarith
    have hne_1 : w ≠ 1 := fun h => by rw [h, norm_one] at hbig; linarith
    have hne_a : w ≠ a := fun h => by
      have : ‖w‖ ≤ ‖b‖ := by rw [h]; exact hab
      rw [hwn] at this; nlinarith
    have hne_b : w ≠ b := fun h => by
      have : ‖w‖ = ‖b‖ := by rw [h]
      rw [hwn] at this; nlinarith
    have htc : towerCoeff p a b w = -(if w = p * a then 1 else 0) - 1 := by
      simp only [towerCoeff, if_neg hne_p, if_neg hne_1, if_neg hne_a, if_neg hne_b, if_pos hw']
      ring
    -- so the cohomology carries `w` in an odd degree
    have hcoh : cohCoeff M w = -(if w = p * a then 1 else 0) - 1 := by
      have := sub_eq_zero.1 hc; rw [this, htc]
    have hodd : ∃ i ∈ range 5, Odd i ∧ w ∈ M i := by
      by_contra hno
      push_neg at hno
      have hnn : 0 ≤ (cohCoeff M w).re := by
        simp only [cohCoeff, Complex.re_sum]
        refine Finset.sum_nonneg fun i hi => ?_
        rcases Nat.even_or_odd i with he | ho
        · rw [he.neg_one_pow, one_mul]; simp
        · have : (M i).count w = 0 := Multiset.count_eq_zero.2 (hno i hi ho)
          simp [this]
      rw [hcoh] at hnn
      split_ifs at hnn <;> norm_num at hnn
    obtain ⟨i, hi, hoi, hwi⟩ := hodd
    have hi3 : i ≤ 3 := by
      have := Finset.mem_range.1 hi
      rcases hoi with ⟨j, rfl⟩; omega
    have hwb := hw i hi w hwi
    have : (p : ℝ) ^ ((5 : ℝ) + i / 2) ≤ (p : ℝ) ^ ((13 : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le hp1.le
      have : (i : ℝ) ≤ 3 := by exact_mod_cast hi3
      linarith
    linarith
  rcases le_total ‖γ₁‖ ‖γ₂‖ with h | h
  · have h2 := key γ₁ γ₂ h htr
    exact ⟨h.trans h2, h2⟩
  · have h1 := key γ₂ γ₁ h (fun N hN => by rw [htr N hN]; ring)
    exact ⟨h1, h.trans h1⟩

/-- **The bound for `τ`**: `‖γ₁ + γ₂‖ ≤ 2p^{11/2}`. -/
theorem tau_bound_of_traces (p : ℕ) (hp : 1 < p) (γ₁ γ₂ : ℂ) (M : ℕ → Multiset ℂ)
    (hw : ∀ i ∈ range 5, ∀ z ∈ M i, ‖z‖ ≤ (p : ℝ) ^ ((5 : ℝ) + i / 2))
    (htr : ∀ N : ℕ, 1 ≤ N → ∑ i ∈ range 5, (-1) ^ i * ((M i).map fun z => z ^ N).sum =
      -(((p : ℂ) ^ N - 1) * (1 + γ₁ ^ N + γ₂ ^ N))) :
    ‖γ₁ + γ₂‖ ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  obtain ⟨h1, h2⟩ := gamma_bound p hp γ₁ γ₂ M hw htr
  calc ‖γ₁ + γ₂‖ ≤ ‖γ₁‖ + ‖γ₂‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end RH.RamanujanTau
