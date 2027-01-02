import Vendor.Whole.Jan01.AlmostEveryGap.Assembly
import Vendor.Whole.Dec31.MeetIntegers.Legs
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Jan01.TwinParity.Close
import Vendor.Whole.Dec30.FreyChain.Chain
import Vendor.Whole.Dec30.TwinPrime.TwinFrey

/-!
# Prime pairs on the shtuka of `ℤ`: a pair at gap `h` is a Frey shtuka with exactly two simple legs off `h`

Tom, 2027-01-01: "connec to the stuka of z".

The tree's shtuka over `Spec ℤ ∪ {∞}` changes a lattice at a finite set of primes, its legs, and balances the change at `∞`
(`RH.AbsoluteShtuka.LegModification`, `RH.EveryLeg.rungAll`). The sum `n + h = n + h` has its Frey modification
(`RH.AbsoluteShtuka.freyMod n h (n + h)`): the lattice `16 (n h (n + h))² ℤ` below `ℤ`, whose legs are the primes of `n h (n + h)`, and whose curve
is `y² = x(x − n)(x + h)`, at `h = 2` the tree's twin Frey curve (`RH.TwinPrime.twinFrey`).

* **`pair_iff_two_simple_legs`**: for an even gap `h`, `n ≥ 2` prime to `h`: `n` and `n + h` are both prime exactly when the Frey shtuka of
  `n + h = n + h` has two legs off the primes of `h`, and each is simple (the discriminant `16 (n h (n + h))²` has order `2` there).
* **`pair_degree`**, **`pair_weight`**: at a pair, the Frey shtuka's degree is `log 16 + 2 log h` plus twice the degree of the shtuka of `E₈^{k+1}`
  with the two legs `n`, `n + h` (`rungAll`); `Λ(n) + Λ(n + h)` is that degree, and `Λ(n) Λ(n + h)`, the weight the pair count gives the pair, is
  the product of the prime measure's atoms at `log n` and `log (n + h)`: the two closed orbits of the flow of the integers
  (`RH.MeetIntegers.primeMeasure_at_prime`, `primeMeasure_eq_returns`).
* **`frey_legs_almost_every_gap`**: past `2⁴¹`, all but `C x^{3/4} log¹⁶ x` of the even gaps `h ≤ x/2` have a Frey shtuka of `n + h = n + h`,
  `n + h ≤ x`, with exactly two simple legs off `h` (`RH.AlmostEveryGap.prime_pairs_almost_every_gap`).
* **`sign_eq_legs`**, **`nodeSigns_eq_legs`**: for odd `n` with `n(n + 2)` squarefree, the twin parity `μ(n) μ(n + 2)`, which the tree put on the node
  signs of the twin Frey curve (`RH.FreyChain.twin_parity_nodes`), is `(−1)` to the number of legs off `2`.
* **`legs_parity_average`**: the number of legs off `2` of the twin Frey shtukas `(m − 1) + 2 = m + 1` is even as often as odd, in the mean
  (`RH.TwinParity.twinParityZ`, from OpenAI's two-point Chowla).

**What it says about the twin gap.** On the shtuka, the pair count at `h` counts Frey shtukas with exactly two simple legs off `h`. What the tree proves
about those legs at a single `h`: their number is even as often as odd (`legs_parity_average`), and the sign of the curve's functional equation sees that
number mod 2 (`nodeSigns_eq_legs`). Two legs and four legs have the same sign. Selberg's parity obstruction is exactly this, on the shtuka. Averaged over
`h`, the count is right at almost every gap. At `h = 2` the count of shtukas with exactly two legs is the open step.

**Triviality check.** `pair_iff_two_simple_legs` is the factorisation of `n(n + h)` read on the legs of `freyMod`: its content is that coprimality keeps
the legs of `n`, `h`, `n + h` apart and that the order `2v_p` at a leg off `h` is `2` exactly at a prime. `pair_degree` and `pair_weight` are equalities
of `Σ log p` from theorems about different objects (an index of lattices, the atoms of constantterm/gln's measure), as in `RH.MeetIntegers.Legs`.
The bound itself is `prime_pairs_almost_every_gap`, used by name; nothing here strengthens it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlmostEveryGap.FreyLegs

open RH.AbsoluteShtuka RH.EveryLeg RH.MeetIntegers Filter Topology

/-! ## 1. The Frey shtuka of a pair and its legs -/

/-- **The legs off the gap**: the legs of the Frey shtuka of `n + h = n + h` that are not primes of `h`. -/
def offLegs (n h : ℕ) : Finset ℕ := (n * h * (n + h)).primeFactors \ h.primeFactors

/-- **Two simple legs off the gap**: exactly two, and the discriminant `16 (n h (n + h))²` has order `2` at each. -/
def TwoSimpleLegs (n h : ℕ) : Prop :=
  (offLegs n h).card = 2 ∧ ∀ p ∈ offLegs n h, (16 * (n * h * (n + h)) ^ 2).factorization p = 2

/-- These are the legs of the tree's Frey modification `freyMod n h (n + h)` off the primes of `h`. -/
theorem offLegs_eq_legs {n h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    offLegs n h = (freyMod n h (n + h) hn hh rfl).legs \ h.primeFactors := rfl

/-- Its step up is `16 (n h (n + h))²`, the discriminant of `y² = x(x − n)(x + h)`. -/
theorem pair_up {n h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    (freyMod n h (n + h) hn hh rfl).up = 16 * (n * h * (n + h)) ^ 2 := freyMod_up hn hh rfl

/-- **At `h = 2` its curve is the twin Frey curve** `y² = x(x − n)(x + 2)`. -/
theorem pair_curve_two (n : ℕ) : RH.FreyStitch.freyAB (n : ℚ) ((2 : ℕ) : ℚ) = RH.TwinPrime.twinFrey (n : ℚ) := by
  rw [RH.TwinPrime.twinFrey]; norm_num

theorem legs_union {n h : ℕ} (hn : n ≠ 0) (hh : h ≠ 0) :
    (n * h * (n + h)).primeFactors = n.primeFactors ∪ h.primeFactors ∪ (n + h).primeFactors := by
  rw [Nat.primeFactors_mul (mul_ne_zero hn hh) (by omega), Nat.primeFactors_mul hn hh]

/-- **The legs off the gap are the primes of `n` and of `n + h`.** -/
theorem offLegs_eq {n h : ℕ} (hn : n ≠ 0) (hh : h ≠ 0) (hc : n.Coprime h) :
    offLegs n h = n.primeFactors ∪ (n + h).primeFactors := by
  have d1 := Finset.disjoint_left.1 hc.disjoint_primeFactors
  have d2 := Finset.disjoint_left.1 (Nat.coprime_add_self_left.2 hc).disjoint_primeFactors
  rw [offLegs, legs_union hn hh]
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨(h1 | h1) | h1, h2⟩
    · exact Or.inl h1
    · exact absurd h1 h2
    · exact Or.inr h1
  · rintro (h1 | h1)
    · exact ⟨Or.inl (Or.inl h1), d1 h1⟩
    · exact ⟨Or.inr h1, d2 h1⟩

theorem offLegs_card {n h : ℕ} (hn : n ≠ 0) (hh : h ≠ 0) (hc : n.Coprime h) :
    (offLegs n h).card = n.primeFactors.card + (n + h).primeFactors.card := by
  rw [offLegs_eq hn hh hc, Finset.card_union_of_disjoint (Nat.coprime_self_add_right.2 hc).disjoint_primeFactors]

/-- **The order of the discriminant at a leg off the gap** is twice the order of `n(n + h)` there. -/
theorem up_factorization {n h p : ℕ} (hn : n ≠ 0) (hh : h ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) (hph : ¬ p ∣ h) :
    (16 * (n * h * (n + h)) ^ 2).factorization p = 2 * (n.factorization p + (n + h).factorization p) := by
  have h0 : n * h * (n + h) ≠ 0 := mul_ne_zero (mul_ne_zero hn hh) (by omega)
  have h16 : ¬ p ∣ 16 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by norm_num; exact hd)))
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero _ h0), Nat.factorization_pow,
    Nat.factorization_mul (mul_ne_zero hn hh) (by omega), Nat.factorization_mul hn hh]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Nat.factorization_eq_zero_of_not_dvd h16, Nat.factorization_eq_zero_of_not_dvd hph]
  ring

/-- A number with one prime factor, to the first power, is that prime. -/
theorem prime_of_single {m : ℕ} (hm : m ≠ 0) (hk : m.primeFactors.card = 1)
    (hv : ∀ p ∈ m.primeFactors, m.factorization p = 1) : m.Prime := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hk
  have hpm : p ∈ m.primeFactors := hp ▸ Finset.mem_singleton_self p
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have e := Nat.eq_prime_pow_of_unique_prime_dvd hm (p := p) fun {d} hd hdm => by
    have : d ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hd, hdm, hm⟩
    rw [hp] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨L, hL⟩ : ∃ L, m = p ^ L := ⟨_, e⟩
  have h1 := hv p hpm
  rw [hL, hpp.factorization_pow, Finsupp.single_eq_same] at h1
  rw [hL, h1, pow_one]
  exact hpp

/-- **A pair at an even gap is a Frey shtuka with exactly two simple legs off the gap.** For even `h > 0` and `n ≥ 2` prime to `h`:
`n` and `n + h` are both prime exactly when the Frey shtuka of `n + h = n + h` has two legs off the primes of `h`, each simple. -/
theorem pair_iff_two_simple_legs {n h : ℕ} (hn : 2 ≤ n) (hh : 0 < h) (he : Even h) (hc : n.Coprime h) :
    (n.Prime ∧ (n + h).Prime) ↔ TwoSimpleLegs n h := by
  have hn0 : n ≠ 0 := by omega
  have hh0 : h ≠ 0 := by omega
  have hc' : n.Coprime (n + h) := Nat.coprime_self_add_right.2 hc
  have hoff : ∀ p ∈ offLegs n h, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ h := by
    intro p hp
    rw [offLegs, Finset.mem_sdiff] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    have hph : ¬ p ∣ h := fun hd => hp.2 (Nat.mem_primeFactors.2 ⟨hpp, hd, hh0⟩)
    exact ⟨hpp, fun h2 => hph (h2 ▸ even_iff_two_dvd.1 he), hph⟩
  -- at a prime of `n` the order of `n + h` is `0`, and the other way round
  have hz1 : ∀ p ∈ n.primeFactors, (n + h).factorization p = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc' (Nat.dvd_of_mem_primeFactors hp) hd)
  have hz2 : ∀ p ∈ (n + h).primeFactors, n.factorization p = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc' hd (Nat.dvd_of_mem_primeFactors hp))
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : n.primeFactors = {n} := h1.primeFactors
    have e2 : (n + h).primeFactors = {n + h} := h2.primeFactors
    refine ⟨?_, fun p hp => ?_⟩
    · rw [offLegs_card hn0 hh0 hc, e1, e2]; rfl
    · obtain ⟨hpp, hp2, hph⟩ := hoff p hp
      rw [up_factorization hn0 hh0 hpp hp2 hph]
      rw [offLegs_eq hn0 hh0 hc] at hp
      rcases Finset.mem_union.1 hp with hp' | hp'
      · have hpn : p = n := Finset.mem_singleton.1 (e1 ▸ hp')
        rw [hz1 p hp', hpn, h1.factorization_self]
      · have hpn : p = n + h := Finset.mem_singleton.1 (e2 ▸ hp')
        rw [hz2 p hp', hpn, h2.factorization_self]
  · rintro ⟨hcard, hv⟩
    rw [offLegs_card hn0 hh0 hc] at hcard
    have k1 := (Nat.nonempty_primeFactors.2 (show 1 < n by omega)).card_pos
    have k2 := (Nat.nonempty_primeFactors.2 (show 1 < n + h by omega)).card_pos
    have hsub1 : n.primeFactors ⊆ offLegs n h := by rw [offLegs_eq hn0 hh0 hc]; exact Finset.subset_union_left
    have hsub2 : (n + h).primeFactors ⊆ offLegs n h := by rw [offLegs_eq hn0 hh0 hc]; exact Finset.subset_union_right
    refine ⟨prime_of_single hn0 (by omega) fun p hp => ?_, prime_of_single (by omega) (by omega) fun p hp => ?_⟩
    · obtain ⟨hpp, hp2, hph⟩ := hoff p (hsub1 hp)
      have := hv p (hsub1 hp)
      rw [up_factorization hn0 hh0 hpp hp2 hph, hz1 p hp] at this
      omega
    · obtain ⟨hpp, hp2, hph⟩ := hoff p (hsub2 hp)
      have := hv p (hsub2 hp)
      rw [up_factorization hn0 hh0 hpp hp2 hph, hz2 p hp] at this
      omega

/-! ## 2. Degrees and weights at a pair -/

theorem pair_legs_prime {n h : ℕ} (h1 : n.Prime) (h2 : (n + h).Prime) : ∀ p ∈ ({n, n + h} : Finset ℕ), p.Prime := by
  intro p hp
  rcases Finset.mem_insert.1 hp with rfl | hp
  · exact h1
  · rw [Finset.mem_singleton.1 hp]; exact h2

/-- **The Frey shtuka's degree at a pair** is `log 16 + 2 log h` plus twice the degree of the shtuka of `E₈^{k+1}` with the two legs `n`, `n + h`. -/
theorem pair_degree {n h : ℕ} (hh : 0 < h) (h1 : n.Prime) (h2 : (n + h).Prime) (k : ℕ) :
    Real.log ((freyMod n h (n + h) h1.pos hh rfl).up : ℝ) =
      Real.log 16 + 2 * Real.log h + 2 * Real.log ((rungAll k {n, n + h} (pair_legs_prime h1 h2)).down : ℝ) := by
  have hne : n ≠ n + h := by omega
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h1.ne_zero
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hnh : ((n + h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h2.ne_zero
  rw [freyMod_up, rungAll_degree, Finset.sum_pair hne]
  push_cast
  push_cast at hnh
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hn hh') hnh)), Real.log_pow,
    Real.log_mul (mul_ne_zero hn hh') hnh, Real.log_mul hn hh']
  push_cast
  ring

/-- **The weights at a pair are the legs' degrees.** `Λ(n) Λ(n + h)` is the product of the prime measure's atoms at `log n` and `log (n + h)`, the
two closed orbits; `Λ(n) + Λ(n + h)` is the degree of the shtuka of `E₈^{k+1}` with the two legs. -/
theorem pair_weight {n h : ℕ} (hh : 0 < h) (h1 : n.Prime) (h2 : (n + h).Prime) (k : ℕ) :
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) =
        (primeMeasure {Real.log n}).toReal * (primeMeasure {Real.log ((n + h : ℕ) : ℝ)}).toReal ∧
      ArithmeticFunction.vonMangoldt n + ArithmeticFunction.vonMangoldt (n + h) =
        Real.log ((rungAll k {n, n + h} (pair_legs_prime h1 h2)).down : ℝ) := by
  have hne : n ≠ n + h := by omega
  refine ⟨?_, ?_⟩
  · rw [primeMeasure_at_prime h1, primeMeasure_at_prime h2,
      ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast h1.one_le)),
      ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast h2.one_le)),
      ArithmeticFunction.vonMangoldt_apply_prime h1, ArithmeticFunction.vonMangoldt_apply_prime h2]
  · rw [rungAll_degree, Finset.sum_pair hne, ArithmeticFunction.vonMangoldt_apply_prime h1,
      ArithmeticFunction.vonMangoldt_apply_prime h2]

/-! ## 3. Almost every gap, on the shtuka -/

open Classical in
/-- **At almost every even gap there is a Frey shtuka with exactly two simple legs off the gap.** Past `x₀`, all but `C x^{3/4} log¹⁶ x` of the
even `h ≤ x/2` have `n ≥ 2` prime to `h`, `n + h ≤ x`, whose Frey shtuka of `n + h = n + h` has two simple legs off `h`. -/
theorem frey_legs_almost_every_gap : ∃ C : ℝ, ∃ x₀ : ℕ, 0 ≤ C ∧ ∀ x : ℕ, x₀ ≤ x →
    (((Finset.Icc 1 (x / 2)).filter (fun h => Even h ∧
        ¬ ∃ n : ℕ, 2 ≤ n ∧ n + h ≤ x ∧ n.Coprime h ∧ TwoSimpleLegs n h)).card : ℝ) ≤
      C * (x : ℝ) ^ (3 / 4 : ℝ) * Real.log x ^ 16 := by
  obtain ⟨C, x₀, hC, hb⟩ := prime_pairs_almost_every_gap
  refine ⟨C, x₀, hC, fun x hx => le_trans ?_ (hb x hx)⟩
  refine Nat.cast_le.2 (Finset.card_le_card fun h hm => ?_)
  rw [Finset.mem_filter] at hm ⊢
  obtain ⟨hI, he, hno⟩ := hm
  refine ⟨hI, he, fun ⟨p, hp, hph, hle⟩ => hno ⟨p, hp.two_le, hle, ?_, ?_⟩⟩
  · have hh : 0 < h := (Finset.mem_Icc.1 hI).1
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_
    have := (Nat.prime_dvd_prime_iff_eq hp hph).1 ((Nat.dvd_add_right (dvd_refl p)).2 hd)
    omega
  · have hh : 0 < h := (Finset.mem_Icc.1 hI).1
    have hc : p.Coprime h := (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp hph).1 ((Nat.dvd_add_right (dvd_refl p)).2 hd)
      omega
    exact (pair_iff_two_simple_legs hp.two_le hh he hc).1 ⟨hp, hph⟩

/-! ## 4. The twin parity counts the legs mod 2 -/

theorem cardFactors_eq_card {n : ℕ} (hs : Squarefree n) : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
  rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).2 hs,
    ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  rfl

/-- **The twin parity is `(−1)` to the number of legs off `2`.** For odd `n` with `n(n + 2)` squarefree. -/
theorem sign_eq_legs {n : ℕ} (hn : Odd n) (hs : Squarefree (n * (n + 2))) :
    ArithmeticFunction.moebius n * ArithmeticFunction.moebius (n + 2) = (-1) ^ (offLegs n 2).card := by
  have hs1 : Squarefree n := hs.of_mul_left
  have hs2 : Squarefree (n + 2) := hs.of_mul_right
  have hn0 : n ≠ 0 := hs1.ne_zero
  rw [ArithmeticFunction.moebius_apply_of_squarefree hs1, ArithmeticFunction.moebius_apply_of_squarefree hs2,
    cardFactors_eq_card hs1, cardFactors_eq_card hs2, ← pow_add, offLegs_card hn0 two_ne_zero (Nat.coprime_two_right.2 hn)]

/-- **The node signs of the twin Frey curve are `(−1)` to the number of legs of its shtuka off `2`.** -/
theorem nodeSigns_eq_legs {n : ℕ} (hn : Odd n) (hs : Squarefree (n * (n + 2))) :
    RH.FreyChain.nodeSigns n = (-1) ^ (offLegs n 2).card := by
  rw [← RH.FreyChain.twin_parity_nodes hn hs, sign_eq_legs hn hs]

theorem sq_sub_one (m : ℕ) (hm : 1 ≤ m) : m ^ 2 - 1 = (m - 1) * (m - 1 + 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have e : (j + 1) ^ 2 = j * (j + 2) + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

/-- `μ(m² − 1)` is `(−1)` to the number of legs off `2` of the twin Frey shtuka of `(m − 1) + 2 = m + 1`, and `0` off the squarefree. -/
theorem moebius_sq_sub_one (m : ℕ) : ArithmeticFunction.moebius (m ^ 2 - 1) =
    if Squarefree (m ^ 2 - 1) then (-1) ^ (offLegs (m - 1) 2).card else 0 := by
  split_ifs with hs
  · have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd hs (by simp)
      · exact h
    rw [sq_sub_one m hm] at hs ⊢
    have hodd : Odd (m - 1) := by
      rcases Nat.even_or_odd (m - 1) with he | ho
      · exfalso
        have h2 : 2 ∣ m - 1 := even_iff_two_dvd.1 he
        have h3 : 2 ∣ m - 1 + 2 := by omega
        have := hs 2 (mul_dvd_mul h2 h3)
        norm_num at this
      · exact ho
    have hc : (m - 1).Coprime (m - 1 + 2) := Nat.coprime_self_add_right.2 (Nat.coprime_two_right.2 hodd)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc]
    exact sign_eq_legs hodd hs
  · exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs

/-- **The twin Frey shtukas have an even number of legs off `2` as often as odd**, in the mean over `m < x`, on OpenAI's two-point Chowla. -/
theorem legs_parity_average (hL : OAI.TwoPointCorrelations.LiouvilleLogSaving) :
    Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x,
      (((if Squarefree (m ^ 2 - 1) then (-1) ^ (offLegs (m - 1) 2).card else 0 : ℤ)) : ℝ)) / x) atTop (𝓝 0) := by
  have h := RH.TwinParity.twinParityZ hL
  unfold RH.TwinPrime.TwinParityZ at h
  refine h.congr fun x => ?_
  congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [moebius_sq_sub_one m]

end RH.AlmostEveryGap.FreyLegs

end

#print axioms RH.AlmostEveryGap.FreyLegs.pair_iff_two_simple_legs
#print axioms RH.AlmostEveryGap.FreyLegs.pair_degree
#print axioms RH.AlmostEveryGap.FreyLegs.pair_weight
#print axioms RH.AlmostEveryGap.FreyLegs.frey_legs_almost_every_gap
#print axioms RH.AlmostEveryGap.FreyLegs.sign_eq_legs
#print axioms RH.AlmostEveryGap.FreyLegs.nodeSigns_eq_legs
#print axioms RH.AlmostEveryGap.FreyLegs.legs_parity_average
