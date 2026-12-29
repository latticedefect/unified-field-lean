import Vendor.Whole.Dec29.WeilES.EichlerShimura12

/-!
# The first floor from Deuring's count and the Eichler–Selberg trace formula, at every prime

Tom, 2026-12-29: "one on weight-12 Eichler–Shimura from FLT's weight-2 version".

`TowerOne p` (`towerSum p 1 = (p − 1)(−1 − τ(p))`, `EichlerShimura12.lean`) is the arithmetic half of `TowerLefschetz`.
Classically it is two theorems, named here in their standard form:

* **Deuring's count by trace** (`DeuringCount p`): for `t² < 4p`, the number of `𝔽_p`-isomorphism classes of elliptic
  curves with `a_E = t`, each weighted by `1/#Aut(E)`, is `H(4p − t²)/2`, with `H` the Hurwitz class number. A class
  with automorphism group `Aut(E)` has `(p − 1)/#Aut(E)` short Weierstrass models `(A, B)` (`(A, B) ↦ (u⁴A, u⁶B)`), so
  the number of models with trace `t` is `(p − 1)/2 · H(4p − t²)`; that is the statement.
* **The Eichler–Selberg trace formula for `T_p` on `S₁₂(SL₂(ℤ))`** (`EichlerSelberg12 p`):
  `tr(T_p | S_k) = −½ Σ_{t² < 4p} P_k(t, p) H(4p − t²) − ½ Σ_{dd' = p} min(d, d')^{k−1}` with
  `P_k(t, p) = (ρ^{k−1} − ρ̄^{k−1})/(ρ − ρ̄) = h_{k−2}(t, p)`, at `k = 12`, where `tr(T_p | S₁₂) = τ(p)` (`S₁₂ = ℂΔ`).

Proved:
* **`towerOne_of_deuring_eichlerSelberg`**: `DeuringCount p` and `EichlerSelberg12 p` give `TowerOne p` at every prime
  `p ≥ 5`: regroup `towerSum p 1` by the trace (`Finset.sum_fiberwise_of_maps_to'`), every trace in the Hasse range
  (`RH.FreyStitch.hasse_bound`, and `t² ≠ 4p` for `p` prime);
* `eichlerSelberg12_iff`: the standard form is the tree's integer form; **`eichlerSelberg12_small`**,
  **`deuringCount_small`**: both hold at `p ∈ {5, 7, 11, 13, 17, 19}`, from the kernel's `eichler_selberg_tau` and
  `deuring_count` (`card_modelsWithTrace`: the tree's list count is the count over `ZMod p`).
-/

set_option autoImplicit false

noncomputable section

open Finset RH.TowerCancellation RH.LefschetzTau RH.Rank16Holonomy

namespace RH.WeilES

/-! ## The Hasse range -/

theorem mem_hasseRange (p : ℕ) (t : ℤ) : t ∈ hasseRange p ↔ t ^ 2 < 4 * p := by
  unfold hasseRange
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    have hle : t.natAbs ≤ Nat.sqrt (4 * p) := by
      rw [Nat.le_sqrt]
      have h' : (t.natAbs : ℤ) * t.natAbs < 4 * p := by
        rw [Int.natCast_natAbs, abs_mul_abs_self]; nlinarith
      exact_mod_cast h'.le
    have hle' : |t| ≤ (Nat.sqrt (4 * p) : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
    obtain ⟨h1, h2⟩ := abs_le.1 hle'
    simp
    exact ⟨(t + (Nat.sqrt (4 * p) : ℤ)).toNat, by omega, by omega⟩

theorem nodup_hasseRange (p : ℕ) : (hasseRange p).Nodup := by
  unfold hasseRange
  refine List.Nodup.filter _ (List.Nodup.map (fun i j h => by simpa using h) ?_)
  rw [show (do let a ← List.range (2 * Nat.sqrt (4 * p) + 1); pure (a : ℤ)) =
    (List.range (2 * Nat.sqrt (4 * p) + 1)).map (Nat.cast : ℕ → ℤ) by simp [List.map_eq_flatMap]]
  exact List.nodup_range.map Nat.cast_injective

/-- For a prime `p`, `t² ≠ 4p`. -/
theorem sq_ne_four_mul_prime {p : ℕ} (hp : p.Prime) (t : ℤ) : t ^ 2 ≠ 4 * p := by
  intro h
  have hm : t.natAbs ^ 2 = 4 * p := by
    have := Int.natAbs_pow t 2
    rw [h] at this
    exact_mod_cast this.symm.trans (by norm_cast)
  have h2 : 2 ∣ t.natAbs := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * p, by rw [hm]; ring⟩
  obtain ⟨s, hs⟩ := h2
  rw [hs] at hm
  have hps : p = s * s := by nlinarith
  rcases (Nat.prime_mul_iff.1 (hps ▸ hp)) with ⟨-, h1⟩ | ⟨-, h1⟩ <;> (subst h1; simp at hps; exact hp.ne_one hps)

/-- **Hasse at a prime**: every nonsingular `y² = x³ + Ax + B` over `ZMod p` has its trace in `hasseRange p`. -/
theorem trace_mem_hasseRange (p : ℕ) [hp : Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (A B : ZMod p)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (shortW A B).traceOfFrobenius ∈ hasseRange p := by
  haveI : (shortW A B).IsElliptic := RH.RankinPower.isElliptic_shortW h2 A B hΔ
  have hb := RH.FreyStitch.hasse_bound (shortW A B)
  rw [Nat.card_zmod] at hb
  rw [mem_hasseRange]
  exact lt_of_le_of_ne hb (sq_ne_four_mul_prime hp.out _)

/-! ## The two classical theorems -/

/-- The Hurwitz class number `H(D)`: `RH.Gross23.hurwitz12 D / 12`. -/
def hurwitzH (D : ℕ) : ℚ := (RH.Gross23.hurwitz12 D : ℚ) / 12

/-- The short Weierstrass models `(A, B) ∈ 𝔽_p²`, `4A³ + 27B² ≠ 0`, with trace of Frobenius `t`. -/
def modelsWithTrace (p : ℕ) [Fact p.Prime] (t : ℤ) : Finset (ZMod p × ZMod p) :=
  univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ (shortW ab.1 ab.2).traceOfFrobenius = t

/-- **Deuring's count by trace at `p`**: for every `t` with `t² < 4p`, the number of short Weierstrass models over `𝔽_p`
with trace `t` is `(p − 1)/2 · H(4p − t²)`; equivalently `Σ_{E/𝔽_p, a_E = t} 1/#Aut(E) = H(4p − t²)/2`. -/
def DeuringCount (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ t ∈ hasseRange p, ((modelsWithTrace p t).card : ℚ) = ((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat

/-- **The Eichler–Selberg trace formula for `T_p` on `S₁₂(SL₂(ℤ))`**: `tr(T_p | S₁₂) = τ(p)` is
`−½ Σ_{t² < 4p} h₁₀(t, p) H(4p − t²) − ½ Σ_{dd' = p} min(d, d')¹¹`. -/
def EichlerSelberg12 (p : ℕ) : Prop :=
  (tau p : ℚ) = -(1 / 2) * ((hasseRange p).map fun t => (symTrace 10 t p : ℚ) * hurwitzH (4 * p - t ^ 2).toNat).sum
    - (1 / 2) * ∑ d ∈ p.divisors, ((min d (p / d) : ℕ) : ℚ) ^ 11

/-- The divisor term at a prime: `Σ_{dd' = p} min(d, d')¹¹ = 2`. -/
theorem divisor_term_prime {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, ((min d (p / d) : ℕ) : ℚ) ^ 11 = 2 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair (Ne.symm hp.ne_one), Nat.div_one, Nat.div_self hp.pos]
  have h1 : min 1 p = 1 := min_eq_left hp.one_lt.le
  have h2 : min p 1 = 1 := min_eq_right hp.one_lt.le
  push_cast [h1, h2]
  norm_num

/-- **The standard form is the tree's integer form**: `Σ_t 12H(4p − t²) h₁₀(t, p) = 24(−1 − τ(p))`. -/
theorem eichlerSelberg12_iff {p : ℕ} (hp : p.Prime) :
    EichlerSelberg12 p ↔ ((hasseRange p).map fun t => (RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat : ℤ) *
      symTrace 10 t p).sum = 24 * (-1 - tau p) := by
  unfold EichlerSelberg12
  rw [divisor_term_prime hp]
  have e : ((hasseRange p).map fun t => (symTrace 10 t p : ℚ) * hurwitzH (4 * p - t ^ 2).toNat).sum =
      (1 / 12) * ((((hasseRange p).map fun t => (RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat : ℤ) *
        symTrace 10 t p).sum : ℤ) : ℚ) := by
    rw [Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, hurwitzH]
    push_cast
    ring
  rw [e]
  generalize ((hasseRange p).map fun t => (RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat : ℤ) *
    symTrace 10 t p).sum = S
  constructor
  · intro h
    have h' : (S : ℚ) = ((24 * (-1 - tau p) : ℤ) : ℚ) := by
      push_cast; linear_combination 24 * h
    exact_mod_cast h'
  · intro h
    rw [h]
    push_cast
    ring

/-! ## Deuring and Eichler–Selberg give the first floor -/

/-- **Deuring's count and the Eichler–Selberg trace formula give `TowerOne p`**, at every prime `p ≥ 5`. -/
theorem towerOne_of_deuring_eichlerSelberg (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (hD : DeuringCount p)
    (hE : EichlerSelberg12 p) : TowerOne p := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  set N : Finset (ZMod p × ZMod p) := univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 with hN
  set tr : ZMod p × ZMod p → ℤ := fun ab => (shortW ab.1 ab.2).traceOfFrobenius with htr
  -- `towerSum p 1` as a sum over the nonsingular models
  have hsum : towerSum p 1 = ∑ ab ∈ N, symTrace 10 (tr ab) p := by
    rw [towerSum_one_eq_lefschetzSum p h5, lefschetzSum_eq_zmod p hp2, ← Fintype.sum_prod_type', hN,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases h : 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0
    · rw [if_pos h, if_neg (not_not.2 h)]
    · rw [if_neg h, if_pos h]
      simp only [htr]
      rw [RH.WeilFamily.traceOfFrobenius_shortW hF _ _ h, charSum]
  -- regroup by the trace
  have hmaps : ∀ ab ∈ N, tr ab ∈ (hasseRange p).toFinset := fun ab hab =>
    List.mem_toFinset.2 (trace_mem_hasseRange p h2 ab.1 ab.2 (Finset.mem_filter.1 hab).2)
  have hfib : ∑ ab ∈ N, symTrace 10 (tr ab) p =
      ∑ t ∈ (hasseRange p).toFinset, ((modelsWithTrace p t).card : ℤ) * symTrace 10 t p := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun t => symTrace 10 t p)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hN, Finset.filter_filter]
    rfl
  -- into ℚ
  show towerSum p 1 = ((p : ℤ) - 1) * (-1 - tau p)
  apply Int.cast_injective (α := ℚ)
  rw [hsum, hfib, List.sum_toFinset _ (nodup_hasseRange p), Int.cast_list_sum, List.map_map]
  unfold EichlerSelberg12 at hE
  rw [divisor_term_prime hp.out] at hE
  have e : ((hasseRange p).map (Int.cast ∘ fun t => ((modelsWithTrace p t).card : ℤ) * symTrace 10 t p)).sum =
      ((p : ℚ) - 1) / 2 * ((hasseRange p).map fun t => (symTrace 10 t p : ℚ) *
        hurwitzH (4 * p - t ^ 2).toNat).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [hD t ht]
    ring
  rw [e]
  push_cast
  linear_combination ((p : ℚ) - 1) * hE

/-! ## Both classical theorems at `p ≤ 19`, from the kernel -/

/-- **Eichler–Selberg at `p ∈ {5, …, 19}`**, from the kernel's `eichler_selberg_tau`. -/
theorem eichlerSelberg12_small (p : ℕ) [hp : Fact p.Prime] (hmem : p ∈ [5, 7, 11, 13, 17, 19]) :
    EichlerSelberg12 p :=
  (eichlerSelberg12_iff hp.out).2 (eichler_selberg_tau p hmem)

theorem list_length_filter {α : Type*} (l : List α) (q : α → Bool) :
    ((l.filter q).length : ℤ) = (l.map fun x => if q x then (1 : ℤ) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with h <;> simp [ih] <;> ring

/-- **The tree's list count is the count over `ZMod p`**: `deuringCount p t = #(modelsWithTrace p t)`. -/
theorem card_modelsWithTrace (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (t : ℤ) :
    ((modelsWithTrace p t).card : ℤ) = deuringCount p t := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold deuringCount modelsWithTrace
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Nat.cast_list_sum, List.map_map]
  rw [list_sum_range, ← sum_zmod_val p]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp_apply]
  rw [list_length_filter, list_sum_range, ← sum_zmod_val p]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : ((4 * a.val ^ 3 + 27 * b.val ^ 2 : ℕ) : ZMod p) = 4 * a ^ 3 + 27 * b ^ 2 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hiff : (4 * a.val ^ 3 + 27 * b.val ^ 2) % p = 0 ↔ 4 * a ^ 3 + 27 * b ^ 2 = 0 := by
    rw [← hc, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  by_cases h : 4 * a ^ 3 + 27 * b ^ 2 = 0
  · have h' : ¬ ((4 * a.val ^ 3 + 27 * b.val ^ 2) % p ≠ 0) := not_not.2 (hiff.2 h)
    simp [h, h']
  · have h' : (4 * a.val ^ 3 + 27 * b.val ^ 2) % p ≠ 0 := fun h'' => h (hiff.1 h'')
    have htr : (shortW a b).traceOfFrobenius = -charSum a b := by
      rw [RH.WeilFamily.traceOfFrobenius_shortW hF a b h, charSum]
    rw [frobTrace_eq p hp2, htr]
    simp [h, h']

/-- **Deuring's count at `p ∈ {5, …, 19}`**, from the kernel's `deuring_count`. -/
theorem deuringCount_small (p : ℕ) [hp : Fact p.Prime] (hmem : p ∈ [5, 7, 11, 13, 17, 19]) : DeuringCount p := by
  have h5 : 5 ≤ p := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
  intro t ht
  have hk := deuring_count p hmem t ht
  have hc := card_modelsWithTrace p h5 t
  have hk' : (24 : ℚ) * (deuringCount p t : ℚ) = ((p : ℚ) - 1) * (RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat : ℚ) := by
    have : ((24 * deuringCount p t : ℕ) : ℚ) = (((p - 1) * RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat : ℕ) : ℚ) := by
      rw [hk]
    push_cast [Nat.cast_sub hp.out.one_lt.le] at this
    exact this
  have hc' : ((modelsWithTrace p t).card : ℚ) = (deuringCount p t : ℚ) := by exact_mod_cast hc
  rw [hc', hurwitzH]
  linear_combination (1 / 24 : ℚ) * hk'

/-- **The first floor at `p ∈ {5, …, 19}` through Deuring and Eichler–Selberg** (a second derivation of
`towerSum_one_small`, through the two classical theorems). -/
theorem towerOne_small_of_classical (p : ℕ) [Fact p.Prime] (hmem : p ∈ [5, 7, 11, 13, 17, 19]) : TowerOne p := by
  have h5 : 5 ≤ p := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
  exact towerOne_of_deuring_eichlerSelberg p h5 (deuringCount_small p hmem) (eichlerSelberg12_small p hmem)

end RH.WeilES
