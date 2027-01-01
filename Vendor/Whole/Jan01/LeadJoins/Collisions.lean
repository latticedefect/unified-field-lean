import Mathlib

/-!
# What collisions keep: for light one temperature, for the primes one for each prime

**In plain words.** Let two quanta meet and become two others with the same total energy. Wait until nothing changes: every meeting is balanced by its reverse. What is left? For light in a closed universe the energies are
the whole numbers and a meeting keeps a sum, `m + n = k + l`; the gas ends with one temperature. For the primes the energies are `log n` and a meeting keeps a product, `mn = kl`. That keeps the number of factors `2`, the
number of factors `3`, and so on, each on its own. So the gas of the primes settles with **a temperature of its own for each prime**, and heat never passes from one prime to another. It is one temperature only
if the less costly state is never the rarer one.

* `Settled`: the balance of every meeting with its reverse, for Bose (`s = 1`), Fermi (`s = −1`) and classical (`s = 0`) quanta. `activity`: `N/(1 + sN)`. `settled_iff`.
* **`primes_settled`**: the primon gas is settled iff its activity is `z ∏_p p^{−β_p v_p(n)}` for some temperatures `1/β_p`.
* **`primes_one_temperature`**: it is then `z n^{−β}` with one `β ≥ 0` iff the activity never grows with the energy.
* `primes_partition`: its partition function is the Euler product `∏_p (1 − p^{−β_p})⁻¹`.
* **`sums_settled`**: where the energies are `0, 1, 2, …` the gas is settled iff its activity is `z r^n`: one temperature.

**Triviality.** `primes_settled` is unique factorisation; what it adds is the reading. Balance is asked and not derived: no equation of motion is here, and nothing says that a gas reaches it.

`gibbs_eq_iff`, `kms_iff` reach the thermal law from the entropy and from the flow. The question, which law collisions leave alone, is that of `KineticFlow` (github.com/emad-ii/physics); his meetings keep energy only, and there
the law has one temperature.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeadJoins

/-- The activity of a mode with `N` quanta: `N/(1 + sN)`. For Bose quanta in heat balance it is `e^{−β(E − μ)}`. -/
def activity (s : ℝ) (N : ℕ → ℝ) (n : ℕ) : ℝ := N n / (1 + s * N n)

/-- **Every meeting `m, n → k, l` is balanced by its reverse**, for the meetings that `R` allows. -/
def Settled (R : ℕ → ℕ → ℕ → ℕ → Prop) (s : ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ m n k l, R m n k l → N m * N n * ((1 + s * N k) * (1 + s * N l)) = N k * N l * ((1 + s * N m) * (1 + s * N n))

/-- The meetings of the primon gas: `log m + log n = log k + log l`. -/
def Products (m n k l : ℕ) : Prop := m * n ≠ 0 ∧ m * n = k * l

/-- The meetings where the energies are the whole numbers. -/
def Sums (m n k l : ℕ) : Prop := m + n = k + l

/-- The meetings of the primon gas are those that keep the energy `log n`. -/
theorem products_iff {m n k l : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    Products m n k l ↔ Real.log m + Real.log n = Real.log k + Real.log l := by
  have c : ∀ a : ℕ, a ≠ 0 → (0 : ℝ) < a := fun a ha => by exact_mod_cast Nat.pos_of_ne_zero ha
  rw [← Real.log_mul (c m hm).ne' (c n hn).ne', ← Real.log_mul (c k hk).ne' (c l hl).ne']
  constructor
  · intro h; congr 1; exact_mod_cast h.2
  · intro h
    exact ⟨mul_ne_zero hm hn, by exact_mod_cast Real.log_injOn_pos (mul_pos (c m hm) (c n hn)) (mul_pos (c k hk) (c l hl)) h⟩

theorem settled_iff {R : ℕ → ℕ → ℕ → ℕ → Prop} {s : ℝ} {N : ℕ → ℝ} (h1 : ∀ n, 0 < 1 + s * N n) :
    Settled R s N ↔ ∀ m n k l, R m n k l → activity s N m * activity s N n = activity s N k * activity s N l := by
  refine forall₄_congr fun m n k l => imp_congr_right fun _ => ?_
  have a := (h1 m).ne'; have b := (h1 n).ne'; have c := (h1 k).ne'; have d := (h1 l).ne'
  rw [activity, activity, activity, activity, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero a b) (mul_ne_zero c d)]

/-! ## 1. Products -/

/-- The law with the temperature `1/β p` at the prime `p`. -/
def primeLaw (β : ℕ → ℝ) (n : ℕ) : ℝ := n.factorization.prod fun p k => ((p : ℝ) ^ (-β p)) ^ k

theorem primeLaw_one (β : ℕ → ℝ) : primeLaw β 1 = 1 := by rw [primeLaw, Nat.factorization_one, Finsupp.prod_zero_index]

theorem primeLaw_mul (β : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : primeLaw β (m * n) = primeLaw β m * primeLaw β n := by
  rw [primeLaw, primeLaw, primeLaw, Nat.factorization_mul hm hn, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]

theorem primeLaw_prime (β : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : primeLaw β p = (p : ℝ) ^ (-β p) := by
  rw [primeLaw, hp.factorization, Finsupp.prod_single_index (h := fun (p : ℕ) k => ((p : ℝ) ^ (-β p)) ^ k) (pow_zero _), pow_one]

theorem primeLaw_pos (β : ℕ → ℝ) (n : ℕ) : 0 < primeLaw β n := by
  rw [primeLaw, Finsupp.prod]
  refine Finset.prod_pos fun p hp => pow_pos (Real.rpow_pos_of_pos ?_ _) _
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos

/-- A positive law that turns products into products is a law of the primes. -/
theorem law_of_mul {y : ℕ → ℝ} (h0 : ∀ n, n ≠ 0 → 0 < y n) (h1 : y 1 = 1) (hm : ∀ m n, m ≠ 0 → n ≠ 0 → y (m * n) = y m * y n) : ∃ β : ℕ → ℝ, ∀ n, n ≠ 0 → y n = primeLaw β n := by
  refine ⟨fun p => -(Real.log (y p) / Real.log p), fun n hn => ?_⟩
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => rw [h1, primeLaw_one]
  | prime p hp =>
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [primeLaw_prime _ hp, neg_neg, Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos hp1).ne', Real.exp_log (h0 p hn)]
  | mul a b ha hb =>
    have h := mul_ne_zero_iff.1 hn
    rw [hm a b h.1 h.2, primeLaw_mul _ h.1 h.2, ha h.1, hb h.2]

/-- **The primon gas settles with a temperature of its own for each prime.** -/
theorem primes_settled {s : ℝ} {N : ℕ → ℝ} (h0 : ∀ n, 0 < N n) (h1 : ∀ n, 0 < 1 + s * N n) :
    Settled Products s N ↔ ∃ β : ℕ → ℝ, ∀ n, n ≠ 0 → activity s N n = activity s N 1 * primeLaw β n := by
  have ap : ∀ n, 0 < activity s N n := fun n => div_pos (h0 n) (h1 n)
  rw [settled_iff h1]
  constructor
  · intro h
    obtain ⟨β, hβ⟩ := law_of_mul (y := fun n => activity s N n / activity s N 1) (fun n _ => div_pos (ap n) (ap 1)) (div_self (ap 1).ne') fun m n hm hn => by
      have h2 := h m n (m * n) 1 ⟨mul_ne_zero hm hn, (mul_one _).symm⟩
      have h3 := (ap 1).ne'
      field_simp
      linarith
    exact ⟨β, fun n hn => by rw [← hβ n hn, mul_div_cancel₀ _ (ap 1).ne']⟩
  · rintro ⟨β, hβ⟩ m n k l ⟨h2, h3⟩
    have h4 := mul_ne_zero_iff.1 h2
    have h5 := mul_ne_zero_iff.1 (h3 ▸ h2)
    have h6 : primeLaw β m * primeLaw β n = primeLaw β k * primeLaw β l := by rw [← primeLaw_mul β h4.1 h4.2, ← primeLaw_mul β h5.1 h5.2, h3]
    rw [hβ m h4.1, hβ n h4.2, hβ k h5.1, hβ l h5.2]
    linear_combination activity s N 1 ^ 2 * h6

/-- A law of the primes that never grows is a power. -/
theorem power_of_antitone {y : ℕ → ℝ} (h0 : ∀ n, n ≠ 0 → 0 < y n) (h1 : y 1 = 1) (hm : ∀ m n, m ≠ 0 → n ≠ 0 → y (m * n) = y m * y n) (ha : ∀ m n, m ≠ 0 → m ≤ n → y n ≤ y m) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ n, n ≠ 0 → y n = (n : ℝ) ^ (-β) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n => -Real.log (y n) := ⟨_, rfl⟩
  have fm : ∀ m n, m ≠ 0 → m ≤ n → f m ≤ f n := fun m n h h' => by
    rw [hf]; exact neg_le_neg (Real.log_le_log (h0 n (by omega)) (ha m n h h'))
  have fp : ∀ n, n ≠ 0 → ∀ k : ℕ, f (n ^ k) = k * f n := fun n hn k => by
    induction k with
    | zero => rw [hf]; simp [h1]
    | succ k ih =>
      have h2 : f (n ^ k * n) = f (n ^ k) + f n := by
        rw [hf]; beta_reduce
        rw [hm _ _ (pow_ne_zero k hn) hn, Real.log_mul (h0 _ (pow_ne_zero k hn)).ne' (h0 n hn).ne']; ring
      rw [pow_succ, h2, ih]; push_cast; ring
  have f2 : 0 ≤ f 2 := by
    have h2 : f 1 = 0 := by rw [hf]; simp [h1]
    rw [← h2]; exact fm 1 2 one_ne_zero one_le_two
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨f 2 / Real.log 2, div_nonneg f2 l2.le, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨c, hc⟩ : ∃ c, c = f 2 / Real.log 2 := ⟨_, rfl⟩
  have hc2 : f 2 = c * Real.log 2 := by rw [hc, div_mul_cancel₀ _ l2.ne']
  have hc0 : 0 ≤ c := hc ▸ div_nonneg f2 l2.le
  have key : ∀ k : ℕ, |(k : ℝ) * (f n - c * Real.log n)| ≤ f 2 := fun k => by
    have hk : n ^ k ≠ 0 := pow_ne_zero k hn
    obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 (n ^ k) := ⟨_, rfl⟩
    have a1 : 2 ^ j ≤ n ^ k := hj ▸ Nat.pow_log_le_self 2 hk
    have a2 : n ^ k ≤ 2 ^ (j + 1) := (hj ▸ Nat.lt_pow_succ_log_self one_lt_two (n ^ k)).le
    have b1 := fm _ _ (pow_ne_zero j two_ne_zero) a1
    have b2 := fm _ _ hk a2
    rw [fp 2 two_ne_zero, fp n hn] at b1 b2
    have c1 : (j : ℝ) * Real.log 2 ≤ k * Real.log n := by
      rw [← Real.log_pow, ← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast a1)
    have c2 : (k : ℝ) * Real.log n ≤ (j + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast a2)
    push_cast at b2 c2
    have d1 := mul_le_mul_of_nonneg_left c1 hc0
    have d2 := mul_le_mul_of_nonneg_left c2 hc0
    rw [hc2] at b1 b2 ⊢
    rw [abs_le]; constructor <;> nlinarith
  have h2 : f n - c * Real.log n = 0 := by
    by_contra h
    obtain ⟨k, hk⟩ := exists_nat_gt (f 2 / |f n - c * Real.log n|)
    have := key k
    rw [abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ (abs_pos.2 h)] at hk
    linarith
  rw [← hc, Real.rpow_def_of_pos hn0, ← Real.exp_log (h0 n hn)]
  congr 1
  have h3 : f n = -Real.log (y n) := by rw [hf]
  linarith

/-- **The settled primon gas has one temperature iff its activity never grows with the energy.** -/
theorem primes_one_temperature {s : ℝ} {N : ℕ → ℝ} (h0 : ∀ n, 0 < N n) (h1 : ∀ n, 0 < 1 + s * N n) (h : Settled Products s N) :
    (∀ m n, m ≠ 0 → m ≤ n → activity s N n ≤ activity s N m) ↔ ∃ β : ℝ, 0 ≤ β ∧ ∀ n, n ≠ 0 → activity s N n = activity s N 1 * (n : ℝ) ^ (-β) := by
  have ap : ∀ n, 0 < activity s N n := fun n => div_pos (h0 n) (h1 n)
  constructor
  · intro ha
    obtain ⟨β, hβ⟩ := (primes_settled h0 h1).1 h
    have e : ∀ n, n ≠ 0 → primeLaw β n = activity s N n / activity s N 1 := fun n hn => by rw [hβ n hn, mul_div_cancel_left₀ _ (ap 1).ne']
    obtain ⟨b, hb, h2⟩ := power_of_antitone (fun n _ => primeLaw_pos β n) (primeLaw_one β) (fun m n => primeLaw_mul β) fun m n hm hmn => by
      rw [e m hm, e n (by omega)]; exact div_le_div_of_nonneg_right (ha m n hm hmn) (ap 1).le
    exact ⟨b, hb, fun n hn => by rw [hβ n hn, h2 n hn]⟩
  · rintro ⟨β, hb, h2⟩ m n hm hmn
    rw [h2 m hm, h2 n (by omega)]
    refine mul_le_mul_of_nonneg_left ?_ (ap 1).le
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hm) (by exact_mod_cast hmn) (neg_nonpos.2 hb)

/-- **Its partition function is an Euler product with a temperature for each prime.** -/
theorem primes_partition {β : ℕ → ℝ} (hs : Summable fun n : ℕ => primeLaw β (n + 1)) :
    HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℝ) ^ (-β p))⁻¹) (∑' n : ℕ, primeLaw β (n + 1)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => if n = 0 then 0 else primeLaw β n
      map_zero' := if_pos rfl
      map_one' := by rw [if_neg one_ne_zero, primeLaw_one]
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · simp [hm]
        by_cases hn : n = 0
        · simp [hn]
        rw [if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn), primeLaw_mul β hm hn] }
  have f0 : f 0 = 0 := map_zero f
  have f1 : ∀ n, n ≠ 0 → f n = primeLaw β n := fun n hn => by
    show (if n = 0 then (0 : ℝ) else primeLaw β n) = _
    rw [if_neg hn]
  have f1' : ∀ n : ℕ, f (n + 1) = primeLaw β (n + 1) := fun n => f1 _ n.succ_ne_zero
  have sf : Summable fun n => f n := (summable_nat_add_iff 1).1 (by simpa only [f1'] using hs)
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f) sf.norm
  rw [sf.tsum_eq_zero_add, f0, zero_add] at h
  simp only [f1'] at h
  refine h.congr_fun fun p => ?_
  have h2 : f p = ((p : ℕ) : ℝ) ^ (-β p) := (f1 _ p.2.ne_zero).trans (primeLaw_prime β p.2)
  rw [h2]

/-! ## 2. Sums -/

/-- **Where the energies are the whole numbers the gas settles with one temperature.** -/
theorem sums_settled {s : ℝ} {N : ℕ → ℝ} (h0 : ∀ n, 0 < N n) (h1 : ∀ n, 0 < 1 + s * N n) :
    Settled Sums s N ↔ ∃ r : ℝ, 0 < r ∧ ∀ n, activity s N n = activity s N 0 * r ^ n := by
  have ap : ∀ n, 0 < activity s N n := fun n => div_pos (h0 n) (h1 n)
  rw [settled_iff h1]
  constructor
  · intro h
    refine ⟨activity s N 1 / activity s N 0, div_pos (ap 1) (ap 0), fun n => ?_⟩
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih =>
      have h2 := h (n + 1) 0 n 1 (add_zero _)
      have h3 := (ap 0).ne'
      rw [pow_succ, ← mul_assoc, ← ih]
      field_simp
      linarith
  · rintro ⟨r, -, hr⟩ m n k l h
    have h : m + n = k + l := h
    rw [hr m, hr n, hr k, hr l]
    have e : r ^ m * r ^ n = r ^ k * r ^ l := by rw [← pow_add, ← pow_add, h]
    linear_combination activity s N 0 ^ 2 * e

end RH.LeadJoins

#print axioms RH.LeadJoins.primes_settled
#print axioms RH.LeadJoins.primes_one_temperature
#print axioms RH.LeadJoins.primes_partition
#print axioms RH.LeadJoins.sums_settled
