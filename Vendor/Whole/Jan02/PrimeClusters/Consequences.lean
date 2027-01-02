import Vendor.Whole.Jan02.PrimeClusters.ProgressionClusters

/-!
# Many primes close together, in any progression, and arbitrarily large Polignac numbers

What the Maynard–Tao theorem gives, with Bombieri–Vinogradov as its one input (`Chebyshev.ThetaBombieriVinogradov`). The admissible tuple may be
chosen with all its members divisible by any `q`, and that choice is what puts the primes in one class and the differences in `qℤ`.

* `clusters_in_class`: for `a` prime to `q` and every `m`, intervals of one bounded length hold `m` primes `≡ a mod q`, past every bound.
* `pair_in_class`: two primes `≡ a mod q` at a bounded distance, past every bound.
* `recurring_difference`: every admissible set with enough members has two whose difference is the difference of two primes infinitely often.
* `recurring_multiple`: for every `q` there is such a difference divisible by `q`; `recurring_infinite`: there are infinitely many.
-/

set_option autoImplicit false

namespace RH.PrimeClusters

open Finset

variable (hBV : Chebyshev.ThetaBombieriVinogradov)
include hBV

/-- **`m` primes in one class, in a bounded interval, past every bound.** -/
theorem clusters_in_class {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (m : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ m ≤ #{p ∈ Icc n (n + B) | p.Prime ∧ p ≡ a [MOD q]} := by
  obtain ⟨k, -, hk⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq_ge hBV m
  obtain ⟨H, hc, hadm, -, hdiv⟩ := Nat.exists_admissible_mul_finset_zero_mem (K := max k 2) hq (le_max_right _ _)
  have hcop : ∀ h ∈ H, (a + h).Coprime q := fun h hh => by
    obtain ⟨c, rfl⟩ := hdiv h hh
    exact (Nat.coprime_add_mul_left_left a q c).2 ha
  refine ⟨H.sup id, fun N => ?_⟩
  obtain ⟨n, hN, hna, hm⟩ := hk H (hc ▸ le_max_left _ _) hadm hq hcop N
  refine ⟨n, hN, hm.trans ?_⟩
  refine card_le_card_of_injOn (fun h => n + h) (fun h hh => ?_) fun x _ y _ hxy => Nat.add_left_cancel hxy
  obtain ⟨hH, hp⟩ := mem_filter.1 hh
  have hle : h ≤ H.sup id := le_sup (f := id) hH
  refine mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨Nat.le_add_right _ _, Nat.add_le_add_left hle n⟩, hp, ?_⟩)
  have h0 : h ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).2 (hdiv h hH)
  simpa using hna.add h0

/-- **Bounded gaps between primes in one class.** -/
theorem pair_in_class {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ p p' : ℕ, N ≤ p ∧ p < p' ∧ p' ≤ p + B ∧ p.Prime ∧ p'.Prime ∧ p ≡ a [MOD q] ∧ p' ≡ a [MOD q] := by
  obtain ⟨B, hB⟩ := clusters_in_class hBV hq ha 2
  refine ⟨B, fun N => ?_⟩
  obtain ⟨n, hN, h2⟩ := hB N
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.1 h2
  obtain ⟨hx1, hx2, hx3⟩ := mem_filter.1 hx
  obtain ⟨hy1, hy2, hy3⟩ := mem_filter.1 hy
  rw [mem_Icc] at hx1 hy1
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, y, by omega, h, by omega, hx2, hy2, hx3, hy3⟩
  · exact ⟨y, x, by omega, h, by omega, hy2, hx2, hy3, hx3⟩

/-- **Every admissible set with enough members holds a difference that recurs**: `b − a` with infinitely many primes `p`, `p + (b − a)` prime. -/
theorem recurring_difference : ∃ k : ℕ, ∀ H : Finset ℕ, k ≤ H.card → H.IsPrimeAdmissible →
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ {p : ℕ | p.Prime ∧ (p + (b - a)).Prime}.Infinite := by
  obtain ⟨k, -, hk⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq_ge hBV 2
  refine ⟨k, fun H hc hadm => ?_⟩
  by_contra hne
  have hfin : ∀ x ∈ (H ×ˢ H).filter (fun x => x.1 < x.2), {p : ℕ | p.Prime ∧ (p + (x.2 - x.1)).Prime}.Finite := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    exact Set.not_infinite.1 fun hi => hne ⟨x.1, h3, x.2, h4, h2, hi⟩
  obtain ⟨M, hM⟩ := (Set.Finite.biUnion ((H ×ˢ H).filter (fun x => x.1 < x.2)).finite_toSet hfin).bddAbove
  obtain ⟨n, hN, -, h2⟩ := hk H hc hadm (W₀ := 1) (b₀ := 0) le_rfl (fun _ _ => Nat.coprime_one_right _) (M + 1)
  have key : ∀ x ∈ H, ∀ y ∈ H, (n + x).Prime → (n + y).Prime → x < y → False := fun x hx y hy px py hxy => by
    have h3 : n + x ≤ M := hM (Set.mem_iUnion₂.2 ⟨(x, y), mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩), px, by
      show (n + x + (y - x)).Prime
      rwa [show n + x + (y - x) = n + y by omega]⟩)
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h2
  obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
  obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x hx1 y hy1 hx2 hy2 h
  · exact key y hy1 x hx1 hy2 hx2 h

/-- **A recurring difference divisible by any given `q`.** -/
theorem recurring_multiple {q : ℕ} (hq : 1 ≤ q) :
    ∃ h : ℕ, 0 < h ∧ q ∣ h ∧ {p : ℕ | p.Prime ∧ (p + h).Prime}.Infinite := by
  obtain ⟨k, hk⟩ := recurring_difference hBV
  obtain ⟨H, hc, hadm, -, hdiv⟩ := Nat.exists_admissible_mul_finset_zero_mem (K := max k 2) hq (le_max_right _ _)
  obtain ⟨a, ha, b, hb, hab, hi⟩ := hk H (hc ▸ le_max_left _ _) hadm
  exact ⟨b - a, Nat.sub_pos_of_lt hab, Nat.dvd_sub (hdiv b hb) (hdiv a ha), hi⟩

/-- **Infinitely many differences recur.** -/
theorem recurring_infinite : {h : ℕ | 0 < h ∧ {p : ℕ | p.Prime ∧ (p + h).Prime}.Infinite}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => ?_
  obtain ⟨h, h0, hd, hi⟩ := recurring_multiple hBV (q := M + 1) (by omega)
  have h1 := Nat.le_of_dvd h0 hd
  have h2 : h ≤ M := hM ⟨h0, hi⟩
  omega

end RH.PrimeClusters
