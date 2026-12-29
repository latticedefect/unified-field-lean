import Vendor.Whole.Dec14.AbcRow.AbcRow
import OAI.NumberTheory.Beal.Main

/-!
# Problems of Formal Conjectures that follow from the tree's abc and Beal

Andrew Sutherland's page of 2026-12-16 (math.mit.edu/~drew/alpoge-anon-claude/bridges) joins further theorems of the
Alpöge–Anonymous–Claude release to statements of Formal Conjectures (google-deepmind/formal-conjectures @dafc97c4), each
bridge taking a theorem of that release as a hypothesis. Here nothing is a hypothesis: the inputs are OpenAI's abc
(`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, through `RH.AbcRow`) and OpenAI's Beal
(`OAI.NumberTheory.Beal.conjecture`), both compiled in this tree.

**In full here, partial on the page** (there only for exponents at least 7):
* `fermatCatalan`: the Fermat–Catalan conjecture; `darmonGranville`: finiteness at each fixed signature;
* `beal`: Beal's conjecture.

**In full on the page too, there from `ExplicitAbcConsequences`; here from abc with any constant:**
* `erdos_393`: the least width `f(n)` of a factorisation of `n!` into distinct factors tends to infinity;
  `not_erdos_393_infinitely_often_one`: `n!` is a product of two consecutive integers only finitely often;
* `erdos_977_factorial`: the largest prime factor of `n! + 1`, divided by `n`, tends to infinity.

**Partial, as on the page; here finiteness, there an explicit bound:**
* `brocard_finite`: `n! + 1 = m²` has finitely many solutions (Erdős 398 says `n = 4, 5, 7`);
* `full_pairs_finite`: finitely many `n` with one of `n, n + 1` 2-full and the other 3-full (Erdős 366).

One estimate does the factorial problems, `lt_of_close`: if `x + d = y` and every prime of `x d y` is at most `n`, then
`y < K d 16ⁿ`. The primes up to `n` multiply to at most `4ⁿ` (`primorial_le_four_pow`) and abc at `ε = 1` squares that.
A factorial has only primes up to `n` but outgrows every `Cⁿ`, so it is not a product of boundedly many close numbers.

The statements under `FC` are copied from Formal Conjectures (Apache-2.0), with `Nat.maxPrimeFac` and `Nat.Full` placed in
the namespaces that use them. `le_maxPrimeFac`, `le_two_of_pow_add_pow_eq_pow` and the argument of `lt_f_of_spread` are from
Sutherland's bridge files `FactorialBridge.lean` and `FermatCatalanBridge.lean`.
-/

set_option autoImplicit false

open scoped Function

namespace RH.FormalConjectures

/-! ## The statements, as Formal Conjectures has them -/

namespace FC

namespace FermatCatalanConjecture

/-- The solutions `(a, b, c, m, n, k)` of `a^m + b^n = c^k` with `1/m + 1/n + 1/k < 1`. -/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

/-- The triples of powers of those solutions. -/
def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

/-- Darmon–Granville: at fixed `m, n, k` with `1/m + 1/n + 1/k < 1`, finitely many coprime `(a, b, c)`. -/
def darmon_granville_statement : Prop :=
    ∀ (m n k : ℕ), 0 < m → 0 < n → 0 < k →
    (1 / m : ℝ) + 1 / n + 1 / k < 1 →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a^m + b^n = c^k ∧
      ({a, b, c} : Set _).Pairwise Nat.Coprime}.Finite

end FermatCatalanConjecture

namespace BealConjecture

/-- Beal's conjecture: with exponents above two, `A^x + B^y = C^z` forces a common factor. -/
def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

end BealConjecture

namespace Erdos393

open Filter
open scoped Nat

/-- The least `m ≥ 1` such that `n! = a₁ ⋯ a_t` with `a₁ < ⋯ < a_t = a₁ + m`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n !}

/-- Erdős 393, as formalised: `f(n) → ∞`. -/
def erdos_393_statement : Prop := Tendsto f atTop atTop

/-- The question of Erdős and Graham: is `f(n) = 1` infinitely often? -/
def erdos_393_infinitely_often_one_statement : Prop :=
    {n : ℕ | f n = 1}.Infinite

end Erdos393

namespace Erdos977

open Filter

/-- The greatest prime divisor of `n > 1` (`0` at `0`, `1` at `1`). -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

/-- Every prime factor of a nonzero natural number is at most its greatest prime factor. -/
lemma le_maxPrimeFac {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h_dvd : p ∣ n) : p ≤ maxPrimeFac n := by
  have hmem : p ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn).2 ⟨hp, h_dvd⟩
  have hlist : n.primeFactorsList ≠ [] := List.ne_nil_of_mem hmem
  have hn_one : n ≠ 1 := ((Nat.primeFactorsList_ne_nil n).1 hlist).ne'
  have hp_last : p ≤ n.primeFactorsList.getLast hlist :=
    (Nat.primeFactorsList_sorted n).pairwise.rel_getLast hmem
  simpa [maxPrimeFac, hn_one, List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hlist] using hp_last

/-- Erdős 977 for factorials: `P(n! + 1) / n → ∞`. -/
def erdos_977_factorial_statement : Prop :=
    Tendsto (fun n : ℕ ↦ (maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop

end Erdos977

namespace Erdos366

/-- `n` is `k`-full: `p^k ∣ n` for every prime factor `p` of `n`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

end Erdos366

end FC

/-! ## Fermat–Catalan and Beal -/

/-- **The Fermat–Catalan conjecture**, as Formal Conjectures states it: `RH.AbcRow.fermat_catalan`. -/
theorem fermatCatalan : FC.FermatCatalanConjecture.fermatCatalanConjecture := by
  refine RH.AbcRow.fermat_catalan.subset ?_
  rintro _ ⟨f, ⟨hpos, hpw, heq, hsum⟩, rfl⟩
  have hcop : Nat.Coprime (f 0) (f 1) := hpw (by simp) (by simp) (by decide)
  have hI : (Finset.Icc 3 5 : Finset (Fin 6)) = {3, 4, 5} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc] at hsum
  exact ⟨f 0, f 1, f 2, f 3, f 4, f 5, hpos 0, hpos 1, hpos 3, hpos 4, hpos 5, hcop, hsum, heq, rfl⟩

/-- `a^m + a^n = a^k` forces `a ≤ 2` (Sutherland's `FermatCatalanBridge`). -/
theorem le_two_of_pow_add_pow_eq_pow {a m n k : ℕ} (ha : 0 < a) (h : a ^ m + a ^ n = a ^ k) : a ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have ha2 : 1 < a := by omega
  wlog hmn : m ≤ n generalizing m n
  · exact this (by rw [add_comm]; exact h) (by omega)
  have hkn : n < k := by
    have : a ^ n < a ^ k := by
      have : 0 < a ^ m := by positivity
      omega
    exact (Nat.pow_lt_pow_iff_right (by omega)).1 this
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_lt hmn hkn)
  have hpos : 0 < a ^ m := by positivity
  have h' : 1 + a ^ e = a ^ (f + 1) := by
    have : a ^ m * (1 + a ^ e) = a ^ m * a ^ (f + 1) := by
      rw [mul_add, mul_one, ← pow_add, ← pow_add, ← add_assoc m f 1]
      exact h
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have : a ≤ a ^ (f + 1) := Nat.le_self_pow (by omega) a
    simp at h'
    omega
  · have h1 : a ∣ a ^ (f + 1) := dvd_pow_self a (by omega)
    have h2 : a ∣ a ^ e := dvd_pow_self a (by omega)
    rw [← h'] at h1
    have : a ∣ 1 := (Nat.dvd_add_right h2).1 (by rwa [add_comm] at h1)
    have := Nat.le_of_dvd one_pos this
    omega

/-- **Darmon–Granville at every signature**, as Formal Conjectures states it: `RH.AbcRow.fermat_catalan_fixed`. Their set
also admits `a = b = c`, where the pairwise condition is empty; there `a ≤ 2`. -/
theorem darmonGranville : FC.FermatCatalanConjecture.darmon_granville_statement := by
  intro m n k hm hn hk hμ
  refine ((RH.AbcRow.fermat_catalan_fixed hm hn hk hμ).union (Set.finite_Iic ((2, 2, 2) : ℕ × ℕ × ℕ))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, heq, hpw⟩
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      have := le_two_of_pow_add_pow_eq_pow ha heq
      exact Or.inr ⟨this, this, this⟩
    · left
      have hco : Nat.Coprime a c := hpw (by simp) (by simp) hac
      have hd : a ∣ c ^ k := heq ▸ Dvd.dvd.add (dvd_pow_self a hm.ne') (dvd_pow_self a hn.ne')
      have h1 : a = 1 := Nat.Coprime.eq_one_of_dvd (hco.pow_right k) hd
      exact ⟨ha, hb, by rw [h1]; exact Nat.coprime_one_left 1, heq⟩
  · exact Or.inl ⟨ha, hb, hpw (by simp) (by simp) hab, heq⟩

/-- **Beal's conjecture**, as Formal Conjectures states it: OpenAI's `OAI.NumberTheory.Beal.conjecture`. -/
theorem beal : FC.BealConjecture.bealConjecture := by
  intro A B C x y z hA hB hC hx hy hz h
  obtain ⟨p, hp, h1, h2, h3⟩ := OAI.NumberTheory.Beal.conjecture A B C x y z (Nat.pos_of_ne_zero hA)
    (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hC) hx hy hz h
  have hd : p ∣ Finset.gcd {A, B, C} id := by
    refine Finset.dvd_gcd fun q hq => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hne : Finset.gcd {A, B, C} id ≠ 0 := fun h0 => hA (Finset.gcd_eq_zero_iff.1 h0 A (by simp))
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)

/-! ## The one estimate -/

open OAI.NumberTheory.ABC (radical)

/-- A number all of whose primes are at most `n` has radical at most `4ⁿ`. -/
theorem radical_le_four_pow {N n : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ N → p ≤ n) : radical N ≤ 4 ^ n := by
  refine le_trans ?_ (primorial_le_four_pow n)
  change ∏ p ∈ N.primeFactors, p ≤ ∏ p ∈ Finset.range (n + 1) with p.Prime, p
  refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
  · intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (h p hp'.1 hp'.2.1)), hp'.1⟩
  · intro p hp _
    exact (Finset.mem_filter.1 hp).2.one_lt.le

/-- abc at `ε = 1`, over `ℕ`: `c < K · rad(abc)²`. -/
theorem abc_sq : ∃ K : ℕ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    c < K * radical (a * b * c) ^ 2 := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul 1 one_pos
  refine ⟨⌈K⌉₊ + 1, Nat.succ_pos _, fun a b c ha hb hab h => ?_⟩
  have hc : 0 < c := by omega
  have key := hK a b c ha hb hc (RH.AbcRow.pairwise_coprime_of_add hab h) h
  have e : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 : ℝ) = ((radical (a * b * c) : ℕ) : ℝ) ^ 2 := by
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at key
  have hle : K ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil K]
  have h2 : (c : ℝ) < ((⌈K⌉₊ + 1 : ℕ) : ℝ) * ((radical (a * b * c) : ℕ) : ℝ) ^ 2 :=
    key.trans_le (mul_le_mul_of_nonneg_right hle (by positivity))
  exact_mod_cast h2

/-- **Close numbers with small primes are small**: if `x + d = y` and every prime of `x d y` is at most `n`, then
`y < K d 16ⁿ`. -/
theorem lt_of_close : ∃ K : ℕ, 0 < K ∧ ∀ x y d n : ℕ, 0 < x → 0 < d → x + d = y →
    (∀ p : ℕ, p.Prime → p ∣ x * d * y → p ≤ n) → y < K * d * 16 ^ n := by
  obtain ⟨K, hK0, hK⟩ := abc_sq
  refine ⟨K, hK0, fun x y d n hx hd h hp => ?_⟩
  obtain ⟨g, x', d', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left d hx)
  subst h
  have hx' : 0 < x' := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hd' : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have h1 := hK x' d' (x' + d') hx' hd' hcop rfl
  have hr : radical (x' * d' * (x' + d')) ≤ 4 ^ n :=
    radical_le_four_pow fun p hpp hdvd => hp p hpp (hdvd.trans ⟨g ^ 3, by ring⟩)
  calc x' * g + d' * g = (x' + d') * g := by ring
    _ < K * radical (x' * d' * (x' + d')) ^ 2 * g := Nat.mul_lt_mul_of_pos_right h1 hg
    _ ≤ K * (4 ^ n) ^ 2 * (d' * g) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hr 2)) (Nat.le_mul_of_pos_left g hd')
    _ = K * (d' * g) * 16 ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring

/-- `n!` outgrows `C · cⁿ`. -/
theorem exists_pow_lt_factorial (C c : ℕ) : ∃ N : ℕ, ∀ n ≥ N, C * c ^ n < n.factorial := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop (c : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((C : ℝ) + 1) by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_lt_div_iff₀ hf (by positivity)] at h2
  have h3 : (C : ℝ) * (c : ℝ) ^ n < n.factorial := by
    have : (0 : ℝ) ≤ (c : ℝ) ^ n := by positivity
    nlinarith
  exact_mod_cast h3

/-! ## Factorials -/

/-- **A factorial is not a product of close numbers**: for each `m`, once `n` is large, any two or more distinct numbers
with product `n!` include two more than `m` apart. -/
theorem factorial_spread (m : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ s : Finset ℕ, 2 ≤ s.card →
    ∏ a ∈ s, a = n.factorial → ∃ a ∈ s, ∃ b ∈ s, a + m < b := by
  obtain ⟨K, hK0, hK⟩ := lt_of_close
  obtain ⟨N, hN⟩ := exists_pow_lt_factorial ((K * m + m + 1) ^ (m + 1)) (16 ^ (m + 1))
  refine ⟨max N m, fun n hn s hs hprod => ?_⟩
  by_contra hcon
  push Not at hcon
  have hmn : m ≤ n := le_of_max_le_right hn
  have hdvd : ∀ a ∈ s, a ∣ n.factorial := fun a ha => hprod ▸ Finset.dvd_prod_of_mem (fun a => a) ha
  have hpos : ∀ a ∈ s, 0 < a := fun a ha => Nat.pos_of_dvd_of_pos (hdvd a ha) n.factorial_pos
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hs
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ s, ∃ y ∈ s, x < y := by
    rcases lt_or_gt_of_ne huv with h | h
    exacts [⟨u, hu, v, hv, h⟩, ⟨v, hv, u, hu, h⟩]
  have hd : y - x ≤ m := by have := hcon x hx y hy; omega
  have hylt : y < K * (y - x) * 16 ^ n := by
    refine hK x y (y - x) n (hpos x hx) (by omega) (by omega) fun p hp hpd => ?_
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact (Nat.Prime.dvd_factorial hp).1 (h.trans (hdvd x hx))
      · exact ((Nat.le_of_dvd (by omega) h).trans hd).trans hmn
    · exact (Nat.Prime.dvd_factorial hp).1 (h.trans (hdvd y hy))
  have hall : ∀ a ∈ s, a ≤ (K * m + m + 1) * 16 ^ n := by
    intro a ha
    have h1 := hcon x hx a ha
    have h2 : K * (y - x) * 16 ^ n ≤ K * m * 16 ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hd)
    have h3 : 1 ≤ 16 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h4 : m ≤ m * 16 ^ n := Nat.le_mul_of_pos_right m (by omega)
    have h5 : (K * m + m + 1) * 16 ^ n = K * m * 16 ^ n + m * 16 ^ n + 16 ^ n := by ring
    omega
  have hcard : s.card ≤ m + 1 := by
    have hne : s.Nonempty := ⟨x, hx⟩
    have hsub : s ⊆ Finset.Icc (s.min' hne) (s.min' hne + m) := fun a ha =>
      Finset.mem_Icc.2 ⟨s.min'_le a ha, hcon _ (s.min'_mem hne) a ha⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hlt := hN n (le_of_max_le_left hn)
  have hle : n.factorial ≤ ((K * m + m + 1) * 16 ^ n) ^ (m + 1) := by
    rw [← hprod]
    exact (Finset.prod_le_pow_card s (fun a => a) _ hall).trans (Nat.pow_le_pow_right (by positivity) hcard)
  have e : ((K * m + m + 1) * 16 ^ n) ^ (m + 1) = (K * m + m + 1) ^ (m + 1) * (16 ^ (m + 1)) ^ n := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n (m + 1)]
  rw [e] at hle
  exact absurd hle (not_le.2 hlt)

/-- For each `M`, once `n` is large, `M < f n`. -/
theorem lt_f_of_spread (M : ℕ) : ∃ N : ℕ, ∀ n ≥ N, M < FC.Erdos393.f n := by
  obtain ⟨N, hN⟩ := factorial_spread M
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hne : {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n.factorial}.Nonempty := by
    refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, Finset.prod_Ico_id_eq_factorial n⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
      exact Finset.mem_Icc.2 ⟨h1, by omega⟩
    · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  have hmem := Nat.sInf_mem hne
  change M < sInf _
  obtain ⟨h1, a, s, hs, ha, hb, hprod⟩ := hmem
  set w := sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n.factorial} with hw
  have hcard : 2 ≤ s.card := Finset.one_lt_card.2 ⟨a, ha, a + w, hb, by omega⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hN n (le_of_max_le_left hn) s hcard hprod
  have hx' := Finset.mem_Icc.1 (hs hx)
  have hy' := Finset.mem_Icc.1 (hs hy)
  omega

/-- **Erdős 393**: `f(n) → ∞`. -/
theorem erdos_393 : FC.Erdos393.erdos_393_statement := by
  rw [FC.Erdos393.erdos_393_statement, Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := lt_f_of_spread M
  exact ⟨N, fun n hn => (hN n hn).le⟩

/-- **Erdős 393, the question of Erdős and Graham, answered no**: `f(n) = 1` only finitely often. -/
theorem not_erdos_393_infinitely_often_one : ¬ FC.Erdos393.erdos_393_infinitely_often_one_statement := by
  obtain ⟨N, hN⟩ := lt_f_of_spread 1
  refine fun hinf => hinf ((Set.finite_Iio N).subset fun n hn => ?_)
  have h1 : FC.Erdos393.f n = 1 := hn
  by_contra hge
  have := hN n (not_lt.1 hge)
  omega

/-- **Brocard's equation `n! + 1 = m²` has finitely many solutions** (Erdős 398 asks for `n ∈ {4, 5, 7}`). -/
theorem brocard_finite : {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2}.Finite := by
  obtain ⟨N, hN⟩ := factorial_spread 2
  refine (Set.finite_Iio N).subset ?_
  rintro n ⟨m, hm⟩
  by_contra hge
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hm)
  have hprod : ∏ a ∈ ({k, k + 2} : Finset ℕ), a = n.factorial := by
    rw [Finset.prod_pair (by omega)]
    have : (k + 1) ^ 2 = k * (k + 2) + 1 := by ring
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hN n (not_lt.1 hge) _ (by rw [Finset.card_pair (by omega)]) hprod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  omega

/-- **Erdős 977 for factorials**: the largest prime factor of `n! + 1`, over `n`, tends to infinity. -/
theorem erdos_977_factorial : FC.Erdos977.erdos_977_factorial_statement := by
  obtain ⟨K, hK0, hK⟩ := lt_of_close
  rw [FC.Erdos977.erdos_977_factorial_statement, Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_pow_lt_factorial K (16 ^ ⌈b⌉₊)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  set P := FC.Erdos977.maxPrimeFac (n.factorial + 1) with hPdef
  have hq : ∃ q : ℕ, q.Prime ∧ q ∣ n.factorial + 1 ∧ n < q := by
    have hne : n.factorial + 1 ≠ 1 := by have := n.factorial_pos; omega
    refine ⟨(n.factorial + 1).minFac, Nat.minFac_prime hne, Nat.minFac_dvd _, ?_⟩
    by_contra hle
    have h1 := (Nat.Prime.dvd_factorial (Nat.minFac_prime hne)).2 (not_lt.1 hle)
    exact (Nat.minFac_prime hne).one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 (Nat.minFac_dvd _)))
  obtain ⟨q, hqp, hqd, hnq⟩ := hq
  have hqP : q ≤ P := FC.Erdos977.le_maxPrimeFac (Nat.succ_ne_zero _) hqp hqd
  have h1 : n.factorial + 1 < K * 1 * 16 ^ P := by
    refine hK n.factorial (n.factorial + 1) 1 P n.factorial_pos one_pos rfl fun p hp hpd => ?_
    rw [mul_one] at hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · exact ((Nat.Prime.dvd_factorial hp).1 h).trans (hnq.le.trans hqP)
    · exact FC.Erdos977.le_maxPrimeFac (Nat.succ_ne_zero _) hp h
  have h2 := hN n (le_of_max_le_left hn)
  rw [← pow_mul] at h2
  rw [mul_one] at h1
  have h3 : 16 ^ (⌈b⌉₊ * n) < 16 ^ P := Nat.lt_of_mul_lt_mul_left (a := K) (by omega)
  have h4 : ⌈b⌉₊ * n < P := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [le_div_iff₀ hn0]
  have h5 : ((⌈b⌉₊ * n : ℕ) : ℝ) ≤ P := by exact_mod_cast h4.le
  push_cast at h5
  nlinarith [Nat.le_ceil b]

/-! ## Full numbers side by side -/

/-- The `k`-th power of the radical of a `k`-full number divides it. -/
theorem radical_pow_dvd {k n : ℕ} (hn : n ≠ 0) (h : FC.Erdos366.Full k n) : radical n ^ k ∣ n := by
  have e : radical n ^ k = ∏ p ∈ n.primeFactors, p ^ k := by
    change (∏ p ∈ n.primeFactors, p) ^ k = _
    rw [Finset.prod_pow]
  have e2 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rfl
  rw [e]
  conv_rhs => rw [e2]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
  exact ((Nat.mem_primeFactors.1 hp).1.pow_dvd_iff_le_factorization hn).1 (h p hp)

/-- The radical of a product of coprime numbers is the product of the radicals. -/
theorem radical_mul {a b : ℕ} (h : Nat.Coprime a b) : radical (a * b) = radical a * radical b := by
  change ∏ p ∈ (a * b).primeFactors, p = (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

/-- **One of `n, n + 1` 2-full and the other 3-full: finitely many `n`** (Erdős 366 asks whether 2-full then 3-full ever
happens; 3-full then 2-full does, at `8, 9` and at `12167, 12168`). -/
theorem full_pairs_finite :
    {n : ℕ | 0 < n ∧ ((FC.Erdos366.Full 2 n ∧ FC.Erdos366.Full 3 (n + 1)) ∨
      (FC.Erdos366.Full 3 n ∧ FC.Erdos366.Full 2 (n + 1)))}.Finite := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul (1 / 10) (by norm_num)
  refine (Set.finite_Iic ⌈K ^ 60⌉₊).subset ?_
  rintro n ⟨hn, hfull⟩
  have hcop : Nat.Coprime n (n + 1) := (Nat.coprime_self_add_right).2 (Nat.coprime_one_right n)
  have key := hK n 1 (n + 1) hn one_pos n.succ_pos
    (RH.AbcRow.pairwise_coprime_of_add (Nat.coprime_one_right n) rfl) rfl
  rw [mul_one, radical_mul hcop] at key
  have hle : ∀ {k m : ℕ}, 0 < m → FC.Erdos366.Full k m → radical m ^ k ≤ m := fun hm h =>
    Nat.le_of_dvd hm (radical_pow_dvd hm.ne' h)
  have h6 : (radical n * radical (n + 1)) ^ 6 ≤ (n + 1) ^ 5 := by
    rcases hfull with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 := (hle hn h1).trans n.le_succ
      have a2 := hle n.succ_pos h2
      calc (radical n * radical (n + 1)) ^ 6 = (radical n ^ 2) ^ 3 * (radical (n + 1) ^ 3) ^ 2 := by ring
        _ ≤ (n + 1) ^ 3 * (n + 1) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left a1 3) (Nat.pow_le_pow_left a2 2)
        _ = (n + 1) ^ 5 := by ring
    · have a1 := (hle hn h1).trans n.le_succ
      have a2 := hle n.succ_pos h2
      calc (radical n * radical (n + 1)) ^ 6 = (radical n ^ 3) ^ 2 * (radical (n + 1) ^ 2) ^ 3 := by ring
        _ ≤ (n + 1) ^ 2 * (n + 1) ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left a1 2) (Nat.pow_le_pow_left a2 3)
        _ = (n + 1) ^ 5 := by ring
  set R : ℝ := ((radical n * radical (n + 1) : ℕ) : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  have h6' : R ^ 6 ≤ ((n + 1 : ℕ) : ℝ) ^ 5 := by rw [hR]; exact_mod_cast h6
  have hc1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast n.succ_pos
  set c : ℝ := ((n + 1 : ℕ) : ℝ) with hc
  have hpow : (R ^ (1 + 1 / 10 : ℝ)) ^ 60 = (R ^ 6) ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, ← pow_mul, ← Real.rpow_natCast]
    norm_num
  have h7 : c ^ 60 ≤ K ^ 60 * c ^ 55 := by
    calc c ^ 60 ≤ (K * R ^ (1 + 1 / 10 : ℝ)) ^ 60 := pow_le_pow_left₀ (by linarith) key.le 60
      _ = K ^ 60 * (R ^ 6) ^ 11 := by rw [mul_pow, hpow]
      _ ≤ K ^ 60 * (c ^ 5) ^ 11 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hR0 6) h6' 11) (Even.pow_nonneg ⟨30, rfl⟩ K)
      _ = K ^ 60 * c ^ 55 := by rw [← pow_mul]
  have h8 : c ^ 5 ≤ K ^ 60 := by
    have hpos : 0 < c ^ 55 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rwa [← pow_add]
  have h9 : c ≤ K ^ 60 := (le_self_pow₀ hc1 (by norm_num)).trans h8
  have h10 : ((n : ℕ) : ℝ) ≤ (⌈K ^ 60⌉₊ : ℝ) := by
    have : (n : ℝ) ≤ c := by rw [hc]; push_cast; linarith
    exact (this.trans h9).trans (Nat.le_ceil _)
  exact Set.mem_Iic.2 ((Nat.cast_le (α := ℝ)).1 h10)

/-- **Two consecutive 3-full numbers: finitely many** (the weaker variant of Erdős 366 asks whether any exist). -/
theorem cubefull_pairs_finite :
    {n : ℕ | 0 < n ∧ FC.Erdos366.Full 3 n ∧ FC.Erdos366.Full 3 (n + 1)}.Finite :=
  full_pairs_finite.subset fun _ ⟨hn, h1, h2⟩ =>
    ⟨hn, Or.inl ⟨fun p hp => (pow_dvd_pow p (by norm_num)).trans (h1 p hp), h2⟩⟩

end RH.FormalConjectures
