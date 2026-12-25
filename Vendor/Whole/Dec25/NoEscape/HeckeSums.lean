import Vendor.Whole.Dec22.HartnollAdelic.WaveEuler

/-!
# Partial sums of `|b(n)|²` for a Hecke-multiplicative `b`

The first part of Soundararajan's arithmetic theorem (Annals 172, 2010, §3), for any `b : ℕ → ℂ` with Hecke's recursion
(`RH.BilliardBound.HeckeRec`, `Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean`). No bound on the size of `b` is assumed.

Used by name: `HeckeRec`, `HeckeRec.hecke`, `HeckeRec.one`, `HeckeRec.coprime_prime`, `HeckeRec.pow_two_step`
(`WaveEuler.lean`).

New here:
* `box X = {1 ≤ n ≤ X}`, `A b X = ∑_{n ∈ box X} |b n|²`, `G b X e = ∑_{n ∈ box X, e ∣ n} |b n|²`.
* `sq_mul`: `b(p²m) = b(p²) b(m) − [p ∣ m] b(m) − [p² ∣ m] b(m/p²)`.
* `G_prime_le`: `G X (p e) ≤ 2 (1 + |b p|²) G (X/p) e` for `p ∤ e` (Soundararajan's Proposition 3.2 (A), one prime);
  `G_sq_le`: `G X (p² e) ≤ 3 (2 + |b(p²)|²) G (X/p²) e` (Proposition 3.2 (B), one prime).
* `G_prod_le`, `G_prod_sq_le`: the same for a finite set of primes, `G X (∏ p) ≤ ∏ 2(1 + |b p|²) · A(X/∏ p)` and
  `G X (∏ p²) ≤ ∏ 3(2 + |b(p²)|²) · A(X/∏ p²)`.
* `sq_A_le`: `|b(p²)|² A(X/p²) ≤ 9 A(X)` (Lemma 3.1).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open Finset RH.BilliardBound

/-! ## 1. Boxes and sums -/

/-- The integers `1 ≤ n ≤ X`. -/
def box (X : ℝ) : Finset ℕ := Icc 1 ⌊X⌋₊

theorem mem_box {X : ℝ} {n : ℕ} : n ∈ box X ↔ 1 ≤ n ∧ (n : ℝ) ≤ X := by
  rw [box, mem_Icc]
  rcases lt_or_ge X 0 with hX | hX
  · rw [Nat.floor_eq_zero.2 (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2⟩
      have : (1 : ℝ) ≤ n := by exact_mod_cast h1
      linarith
  · rw [Nat.le_floor_iff hX]

theorem box_mono {X X' : ℝ} (h : X ≤ X') : box X ⊆ box X' := fun n hn => by
  rw [mem_box] at hn ⊢
  exact ⟨hn.1, hn.2.trans h⟩

/-- `∑_{1 ≤ n ≤ X} |b n|²`. -/
def A (b : ℕ → ℂ) (X : ℝ) : ℝ := ∑ n ∈ box X, ‖b n‖ ^ 2

/-- `∑_{1 ≤ n ≤ X, e ∣ n} |b n|²`. -/
def G (b : ℕ → ℂ) (X : ℝ) (e : ℕ) : ℝ := ∑ n ∈ (box X).filter (e ∣ ·), ‖b n‖ ^ 2

variable {b : ℕ → ℂ}

theorem A_nonneg (X : ℝ) : 0 ≤ A b X := sum_nonneg fun _ _ => by positivity

theorem G_nonneg (X : ℝ) (e : ℕ) : 0 ≤ G b X e := sum_nonneg fun _ _ => by positivity

theorem A_mono {X X' : ℝ} (h : X ≤ X') : A b X ≤ A b X' :=
  sum_le_sum_of_subset_of_nonneg (box_mono h) fun _ _ _ => by positivity

theorem G_mono {X X' : ℝ} (h : X ≤ X') (e : ℕ) : G b X e ≤ G b X' e :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (box_mono h)) fun _ _ _ => by positivity

theorem G_le_A (X : ℝ) (e : ℕ) : G b X e ≤ A b X :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem G_one (X : ℝ) : G b X 1 = A b X := by
  rw [G, A, filter_true_of_mem fun n _ => one_dvd n]

theorem A_eq_zero {X : ℝ} (hX : X < 1) : A b X = 0 := by
  have : box X = ∅ := by
    rw [box, Nat.floor_eq_zero.2 hX]
    rfl
  rw [A, this, sum_empty]

theorem one_le_A (hb : HeckeRec b) {X : ℝ} (hX : 1 ≤ X) : 1 ≤ A b X := by
  have h1 : (1 : ℕ) ∈ box X := mem_box.2 ⟨le_rfl, by simpa using hX⟩
  have := single_le_sum (f := fun n => ‖b n‖ ^ 2) (fun _ _ => by positivity) h1
  simp only [hb.one, norm_one, one_pow] at this
  exact this

/-- A sum over an injective image. -/
theorem sum_comp_le {s t : Finset ℕ} (e : ℕ → ℕ) (he : Set.InjOn e s) (hm : ∀ a ∈ s, e a ∈ t) (g : ℕ → ℝ)
    (hg : ∀ x, 0 ≤ g x) : ∑ a ∈ s, g (e a) ≤ ∑ x ∈ t, g x := by
  rw [← sum_image he]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hg x
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  exact hm a ha

/-- A sum over a set covered by an injective image. -/
theorem sum_le_sum_comp {s t : Finset ℕ} (e : ℕ → ℕ) (he : Set.InjOn e t) (hc : ∀ x ∈ s, ∃ a ∈ t, e a = x)
    (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) : ∑ x ∈ s, g x ≤ ∑ a ∈ t, g (e a) := by
  rw [← sum_image he]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hg x
  obtain ⟨a, ha, rfl⟩ := hc x hx
  exact mem_image_of_mem e ha

theorem norm_ite_sq (c : Prop) [Decidable c] (z : ℂ) : ‖(if c then z else 0)‖ ^ 2 = if c then ‖z‖ ^ 2 else 0 := by
  split_ifs <;> simp

/-- `∑_{m ∈ box Y, e ∣ m, k ∣ m} |b(m/k)|² ≤ G (Y/k) e` when `e` and `k` are coprime. -/
theorem sum_div_le {Y : ℝ} {k e : ℕ} (hk : 0 < k) (hke : Nat.Coprime k e) :
    ∑ m ∈ (box Y).filter (e ∣ ·), (if k ∣ m then ‖b (m / k)‖ ^ 2 else 0) ≤ G b (Y / k) e := by
  rw [← sum_filter]
  refine sum_comp_le (fun m => m / k) ?_ ?_ (fun n => ‖b n‖ ^ 2) fun _ => by positivity
  · intro m hm m' hm' h
    rw [mem_coe, mem_filter] at hm hm'
    have := congrArg (· * k) h
    simp only [Nat.div_mul_cancel hm.2, Nat.div_mul_cancel hm'.2] at this
    exact this
  · intro m hm
    simp only [mem_filter, mem_box] at hm ⊢
    obtain ⟨⟨⟨h1, h2⟩, he⟩, hkm⟩ := hm
    obtain ⟨q, rfl⟩ := hkm
    have hq : 0 < q := Nat.pos_of_mul_pos_left (by omega : 0 < k * q)
    rw [Nat.mul_div_cancel_left q hk]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨⟨hq, ?_⟩, hke.symm.dvd_of_dvd_mul_left he⟩
    rw [le_div_iff₀ hk']
    push_cast at h2
    linarith

/-- `∑_{m ∈ box (Y/k), e ∣ m} g(k m) ≤ ∑_{n ∈ box Y, e ∣ n} g n`. -/
theorem sum_mul_le {Y : ℝ} {k e : ℕ} (hk : 0 < k) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ m ∈ (box (Y / k)).filter (e ∣ ·), g (k * m) ≤ ∑ n ∈ (box Y).filter (e ∣ ·), g n := by
  refine sum_comp_le (fun m => k * m) (fun m _ m' _ h => Nat.eq_of_mul_eq_mul_left hk h) ?_ g hg
  intro m hm
  simp only [mem_filter, mem_box] at hm ⊢
  obtain ⟨⟨h1, h2⟩, he⟩ := hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨⟨by nlinarith, ?_⟩, he.mul_left k⟩
  push_cast
  rw [le_div_iff₀ hk'] at h2
  linarith

/-! ## 2. Hecke's recursion at `p` and `p²` -/

theorem sq_eq (hb : HeckeRec b) {p : ℕ} (hp : p.Prime) : b (p ^ 2) = b p * b p - 1 := by
  have := hb.pow_two_step hp 0
  simpa [hb.one] using this

theorem prime_mul (hb : HeckeRec b) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) :
    b (p * m) = b p * b m - (if p ∣ m then b (m / p) else 0) := by
  have := hb.hecke p hp m hm
  linear_combination -this

/-- **Hecke's recursion at `p²`**: `b(p²m) = b(p²) b(m) − [p ∣ m] b(m) − [p² ∣ m] b(m/p²)`. -/
theorem sq_mul (hb : HeckeRec b) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) :
    b (p ^ 2 * m) = b (p ^ 2) * b m - (if p ∣ m then b m else 0) - (if p ^ 2 ∣ m then b (m / p ^ 2) else 0) := by
  have e1 := hb.hecke p hp (p * m) (Nat.mul_pos hp.pos hm)
  rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos] at e1
  have e2 := hb.hecke p hp m hm
  have hpm : p ^ 2 * m = p * (p * m) := by ring
  rw [hpm, sq_eq hb hp]
  by_cases hd : p ∣ m
  · obtain ⟨k, rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p * k)
    rw [if_pos (dvd_mul_right p k), Nat.mul_div_cancel_left k hp.pos] at e2
    have e3 := hb.hecke p hp k hk
    have hdd : (p ^ 2 ∣ p * k) ↔ p ∣ k := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_iff_left hp.pos
    rw [if_pos (dvd_mul_right p k)]
    by_cases hk2 : p ∣ k
    · rw [if_pos (hdd.2 hk2)]
      rw [if_pos hk2] at e3
      have : p * k / p ^ 2 = k / p := by
        rw [pow_two, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left k hp.pos]
      rw [this]
      linear_combination -e1 - b p * e2 - e3
    · rw [if_neg (fun h => hk2 (hdd.1 h))]
      rw [if_neg hk2] at e3
      linear_combination -e1 - b p * e2 - e3
  · rw [if_neg hd] at e2
    rw [if_neg hd, if_neg (fun h => hd ((dvd_pow_self p two_ne_zero).trans h))]
    linear_combination -e1 - b p * e2

/-! ## 3. Soundararajan's Proposition 3.2, one prime at a time -/

theorem norm_sub_sq_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_sub_le u v
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u - v), sq_nonneg (‖u‖ - ‖v‖)]

theorem norm_sub_sub_sq_le (u v w : ℂ) : ‖u - v - w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 := norm_sub_le (u - v) w
  have h2 := norm_sub_le u v
  have h3 : ‖u - v - w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by linarith
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg w, norm_nonneg (u - v - w), sq_nonneg (‖u‖ - ‖v‖),
    sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

theorem norm_add_add_sq_le (u v w : ℂ) : ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have := norm_sub_sub_sq_le u (-v) (-w)
  simpa [sub_neg_eq_add] using this

/-- The `m = n/k` substitution on a divisibility sum: `G X (k e) ≤ ∑_{m ∈ box (X/k), e ∣ m} |b(k m)|²`, `k, e` coprime. -/
theorem G_mul_le {X : ℝ} {k e : ℕ} (hk : 0 < k) (hke : Nat.Coprime k e) :
    G b X (k * e) ≤ ∑ m ∈ (box (X / k)).filter (e ∣ ·), ‖b (k * m)‖ ^ 2 := by
  refine sum_le_sum_comp (fun m => k * m) (fun m _ m' _ h => Nat.eq_of_mul_eq_mul_left hk h) ?_
    (fun n => ‖b n‖ ^ 2) fun _ => by positivity
  intro n hn
  simp only [mem_filter, mem_box] at hn
  obtain ⟨⟨h1, h2⟩, hd⟩ := hn
  obtain ⟨q, rfl⟩ := (dvd_mul_right k e).trans hd
  refine ⟨q, ?_, rfl⟩
  simp only [mem_filter, mem_box]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < q := Nat.pos_of_mul_pos_left (by omega : 0 < k * q)
  refine ⟨⟨hq, ?_⟩, Nat.dvd_of_mul_dvd_mul_left hk hd⟩
  rw [le_div_iff₀ hk']
  push_cast at h2
  linarith

/-- **Proposition 3.2 (A), one prime**: `G X (p e) ≤ 2 (1 + |b p|²) G (X/p) e` for a prime `p ∤ e`. -/
theorem G_prime_le (hb : HeckeRec b) {X : ℝ} (hX : 0 ≤ X) {p e : ℕ} (hp : p.Prime) (hpe : Nat.Coprime p e) :
    G b X (p * e) ≤ 2 * (1 + ‖b p‖ ^ 2) * G b (X / p) e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine (G_mul_le hp.pos hpe).trans ?_
  have hpt : ∀ m ∈ (box (X / p)).filter (e ∣ ·), ‖b (p * m)‖ ^ 2 ≤
      2 * ‖b p‖ ^ 2 * ‖b m‖ ^ 2 + 2 * (if p ∣ m then ‖b (m / p)‖ ^ 2 else 0) := by
    intro m hm
    have hm1 : 0 < m := (mem_box.1 (mem_filter.1 hm).1).1
    rw [prime_mul hb hp hm1, ← norm_ite_sq]
    refine (norm_sub_sq_le _ _).trans (le_of_eq ?_)
    rw [norm_mul]; ring
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := sum_div_le (b := b) (Y := X / p) hp.pos hpe
  have h2 : G b (X / p / p) e ≤ G b (X / p) e :=
    G_mono (div_le_self (div_nonneg hX hp0.le) (by exact_mod_cast hp.one_lt.le)) e
  have h3 : 0 ≤ G b (X / p) e := G_nonneg _ _
  change 2 * ‖b p‖ ^ 2 * G b (X / p) e + 2 * _ ≤ _
  nlinarith

/-- **Proposition 3.2 (B), one prime**: `G X (p² e) ≤ 3 (2 + |b(p²)|²) G (X/p²) e` for a prime `p ∤ e`. -/
theorem G_sq_le (hb : HeckeRec b) {X : ℝ} (hX : 0 ≤ X) {p e : ℕ} (hp : p.Prime) (hpe : Nat.Coprime p e) :
    G b X (p ^ 2 * e) ≤ 3 * (2 + ‖b (p ^ 2)‖ ^ 2) * G b (X / (p ^ 2 : ℕ)) e := by
  have hq : 0 < p ^ 2 := pow_pos hp.pos 2
  have hq0 : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (p ^ 2 : ℕ) := by exact_mod_cast hq
  have hqe : Nat.Coprime (p ^ 2) e := Nat.Coprime.pow_left 2 hpe
  refine (G_mul_le hq hqe).trans ?_
  have hpt : ∀ m ∈ (box (X / (p ^ 2 : ℕ))).filter (e ∣ ·), ‖b (p ^ 2 * m)‖ ^ 2 ≤
      3 * (‖b (p ^ 2)‖ ^ 2 * ‖b m‖ ^ 2 + (if p ∣ m then ‖b m‖ ^ 2 else 0) +
        (if p ^ 2 ∣ m then ‖b (m / p ^ 2)‖ ^ 2 else 0)) := by
    intro m hm
    have hm1 : 0 < m := (mem_box.1 (mem_filter.1 hm).1).1
    rw [sq_mul hb hp hm1, ← norm_ite_sq, ← norm_ite_sq]
    refine (norm_sub_sub_sq_le _ _ _).trans (le_of_eq ?_)
    rw [norm_mul, mul_pow]
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h1 := sum_div_le (b := b) (Y := X / (p ^ 2 : ℕ)) hq hqe
  have h2 : G b (X / (p ^ 2 : ℕ) / (p ^ 2 : ℕ)) e ≤ G b (X / (p ^ 2 : ℕ)) e :=
    G_mono (div_le_self (div_nonneg hX hq0.le) hq1) e
  have h4 : ∑ m ∈ (box (X / (p ^ 2 : ℕ))).filter (e ∣ ·), (if p ∣ m then ‖b m‖ ^ 2 else 0) ≤ G b (X / (p ^ 2 : ℕ)) e :=
    sum_le_sum fun m _ => by split_ifs <;> first | exact le_rfl | positivity
  have h3 : 0 ≤ G b (X / (p ^ 2 : ℕ)) e := G_nonneg _ _
  change 3 * (‖b (p ^ 2)‖ ^ 2 * G b (X / (p ^ 2 : ℕ)) e + _ + _) ≤ _
  nlinarith

/-! ## 4. Products of primes -/

theorem coprime_prod {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) {p : ℕ} (hp : p.Prime) (hpT : p ∉ T) (k : ℕ) :
    Nat.Coprime p (∏ q ∈ T, q ^ k) := by
  refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow_right k ?_
  exact (Nat.coprime_primes hp (hT q hq)).2 fun h => hpT (h ▸ hq)

/-- **Proposition 3.2 (A)**: for a finite set `T` of primes, `G X (∏_T p) ≤ ∏_T 2 (1 + |b p|²) · A (X / ∏_T p)`. -/
theorem G_prod_le (hb : HeckeRec b) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) {X : ℝ} (hX : 0 ≤ X) :
    G b X (∏ q ∈ T, q) ≤ (∏ q ∈ T, 2 * (1 + ‖b q‖ ^ 2)) * A b (X / (∏ q ∈ T, q : ℕ)) := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp [G_one]
  | insert p T hpT ih =>
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hp := hT p (mem_insert_self p T)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [prod_insert hpT, prod_insert hpT]
    have hc : Nat.Coprime p (∏ q ∈ T, q) := by
      simpa using coprime_prod hT' hp hpT 1
    refine (G_prime_le hb hX hp hc).trans ?_
    have := ih hT' (X := X / p) (div_nonneg hX hp0.le)
    rw [div_div] at this
    push_cast at this ⊢
    have h0 : 0 ≤ 2 * (1 + ‖b p‖ ^ 2) := by positivity
    calc 2 * (1 + ‖b p‖ ^ 2) * G b (X / p) (∏ q ∈ T, q)
        ≤ 2 * (1 + ‖b p‖ ^ 2) * ((∏ q ∈ T, 2 * (1 + ‖b q‖ ^ 2)) * A b (X / (p * ∏ q ∈ T, (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring

/-- **Proposition 3.2 (B)**: for a finite set `T` of primes, `G X (∏_T p²) ≤ ∏_T 3 (2 + |b(p²)|²) · A (X / ∏_T p²)`. -/
theorem G_prod_sq_le (hb : HeckeRec b) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) {X : ℝ} (hX : 0 ≤ X) :
    G b X (∏ q ∈ T, q ^ 2) ≤ (∏ q ∈ T, 3 * (2 + ‖b (q ^ 2)‖ ^ 2)) * A b (X / (∏ q ∈ T, q ^ 2 : ℕ)) := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp [G_one]
  | insert p T hpT ih =>
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hp := hT p (mem_insert_self p T)
    have hq0 : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast pow_pos hp.pos 2
    rw [prod_insert hpT, prod_insert hpT]
    refine (G_sq_le hb hX hp (coprime_prod hT' hp hpT 2)).trans ?_
    have := ih hT' (X := X / (p ^ 2 : ℕ)) (div_nonneg hX hq0.le)
    rw [div_div] at this
    push_cast at this ⊢
    have h0 : 0 ≤ 3 * (2 + ‖b (p ^ 2)‖ ^ 2) := by positivity
    calc 3 * (2 + ‖b (p ^ 2)‖ ^ 2) * G b (X / (p : ℝ) ^ 2) (∏ q ∈ T, q ^ 2)
        ≤ 3 * (2 + ‖b (p ^ 2)‖ ^ 2) *
            ((∏ q ∈ T, 3 * (2 + ‖b (q ^ 2)‖ ^ 2)) * A b (X / ((p : ℝ) ^ 2 * ∏ q ∈ T, (q : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring

/-! ## 5. Lemma 3.1 -/

/-- **Soundararajan's Lemma 3.1**: `|b(p²)|² A(X/p²) ≤ 9 A(X)`. -/
theorem sq_A_le (hb : HeckeRec b) {X : ℝ} (hX : 0 ≤ X) {p : ℕ} (hp : p.Prime) :
    ‖b (p ^ 2)‖ ^ 2 * A b (X / (p ^ 2 : ℕ)) ≤ 9 * A b X := by
  have hq : 0 < p ^ 2 := pow_pos hp.pos 2
  have hq0 : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (p ^ 2 : ℕ) := by exact_mod_cast hq
  have hpt : ∀ m ∈ box (X / (p ^ 2 : ℕ)), ‖b (p ^ 2)‖ ^ 2 * ‖b m‖ ^ 2 ≤
      3 * (‖b (p ^ 2 * m)‖ ^ 2 + (if p ∣ m then ‖b m‖ ^ 2 else 0) +
        (if p ^ 2 ∣ m then ‖b (m / p ^ 2)‖ ^ 2 else 0)) := by
    intro m hm
    have hm1 : 0 < m := (mem_box.1 hm).1
    have e : b (p ^ 2) * b m = b (p ^ 2 * m) + (if p ∣ m then b m else 0) + (if p ^ 2 ∣ m then b (m / p ^ 2) else 0) := by
      rw [sq_mul hb hp hm1]; ring
    rw [← norm_ite_sq, ← norm_ite_sq, ← mul_pow, ← norm_mul, e]
    exact norm_add_add_sq_le _ _ _
  have hsum := sum_le_sum hpt
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib] at hsum
  -- the three sums
  have s1 : ∑ m ∈ box (X / (p ^ 2 : ℕ)), ‖b (p ^ 2 * m)‖ ^ 2 ≤ A b X := by
    have := sum_mul_le (Y := X) (k := p ^ 2) (e := 1) hq (fun n => ‖b n‖ ^ 2) fun _ => by positivity
    rw [filter_true_of_mem (fun n _ => one_dvd n), filter_true_of_mem (fun n _ => one_dvd n)] at this
    exact this
  have s2 : ∑ m ∈ box (X / (p ^ 2 : ℕ)), (if p ∣ m then ‖b m‖ ^ 2 else 0) ≤ A b X := by
    refine (sum_le_sum (g := fun m => ‖b m‖ ^ 2) fun m _ => ?_).trans (A_mono (div_le_self hX hq1))
    split_ifs <;> first | exact le_rfl | positivity
  have s3 : ∑ m ∈ box (X / (p ^ 2 : ℕ)), (if p ^ 2 ∣ m then ‖b (m / p ^ 2)‖ ^ 2 else 0) ≤ A b X := by
    have := sum_div_le (b := b) (Y := X / (p ^ 2 : ℕ)) (e := 1) hq (Nat.coprime_one_right _)
    rw [filter_true_of_mem (fun n _ => one_dvd n), G_one] at this
    exact this.trans (A_mono (div_le_self (div_nonneg hX hq0.le) hq1) |>.trans (A_mono (div_le_self hX hq1)))
  change ‖b (p ^ 2)‖ ^ 2 * ∑ m ∈ box (X / (p ^ 2 : ℕ)), ‖b m‖ ^ 2 ≤ _
  linarith

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.sq_mul
#print axioms RH.GravityLaw.NoEscapeProof.G_prod_le
#print axioms RH.GravityLaw.NoEscapeProof.G_prod_sq_le
#print axioms RH.GravityLaw.NoEscapeProof.sq_A_le
