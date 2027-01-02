import Mathlib
import Vendor.Whole.Jan01.AlmostEveryGap.Defs

/-!
# Prime pairs at almost every gap: the bright fringes multiplied out

Tom, 2027-01-01: "Almost-every-gap pairs", "I think you're not seeing the heck waves and interference", "fucking think", "Go ahead".

The bright fringes at denominator `q` carry the share `μ(q)² c_q(h)/φ(q)²` of gap `h` (`fringeTerm`). Ramanujan's sum is the
Dirichlet convolution `c_·(h) = μ * g_h`, `g_h(d) = d·[d ∣ h]`, so the share is multiplicative in `q`; it lives on squarefree `q`, and at
a prime it is `1/(p − 1)` (`p ∣ h`) or `−1/(p − 1)²` (`p ∤ h`): the clock at `p` either ticks with the gap or against it.

* **`fringeTerm_summable`**: the shares are summable (Rankin's trick with weight `√q`: `Σ_q |share|·√q ≤ e^S ∏_{p ∣ h} (1 + √p/(p − 1))`).
* **`singSeries_odd`**: at odd `h` the clock at `2` kills every pair: the Euler factor at `2` is `1 + c_2(h) = 0`.
* **`singSeries_even`**: at even `h`, `𝔖(h) = 2 C₂ ∏_{p ∣ h, p > 2} (p − 1)/(p − 2)` (Euler product, `EulerProduct.eulerProduct_hasProd`).
* **`half_lt_twinConst`**: `C₂ > 1/2` (each partial product is `≥ ∏_{m ≤ M, m ≠ 3} (1 − 1/m²) = (9/8)(M + 1)/(2M) ≥ 9/16`).
* **`singSeries_tail`**: the fringes past `Q` carry, in mean square over the gaps `h ≤ x`, at most `C x log⁸(x + Q + 2)/Q`
  (pointwise `|Σ_{q > Q}| ≤ e^S A(h)/√Q`, and `Σ_{h ≤ x} A(h)² ≤ e^S x`).
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace RH.AlmostEveryGap

namespace SingularSeries

/-! ## Ramanujan's sum is multiplicative -/

/-- `g_h(d) = d` if `d ∣ h`, else `0`: so that `c_·(h) = μ * g_h`. -/
def gh (h : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun d => if d ∣ h then (d : ℤ) else 0, by simp⟩

theorem gh_apply (h d : ℕ) : gh h d = if d ∣ h then (d : ℤ) else 0 := rfl

theorem isMultiplicative_gh (h : ℕ) : (gh h).IsMultiplicative := by
  refine ⟨by simp [gh_apply], fun {m n} hmn => ?_⟩
  simp only [gh_apply]
  by_cases hm : m ∣ h
  · by_cases hn : n ∣ h
    · rw [if_pos (hmn.mul_dvd_of_dvd_of_dvd hm hn), if_pos hm, if_pos hn]; push_cast; ring
    · rw [if_neg (fun h' => hn (dvd_of_mul_left_dvd h')), if_neg hn]; simp
  · rw [if_neg (fun h' => hm (dvd_of_mul_right_dvd h')), if_neg hm]; simp

/-- **Ramanujan's sum is a Dirichlet convolution**: `c_q(h) = (μ * g_h)(q)`. -/
theorem ramanujanSum_eq (q h : ℕ) : ramanujanSum q h = (ArithmeticFunction.moebius * gh h) q := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun a b => ArithmeticFunction.moebius a * gh h b)]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [ramanujanSum]
  unfold ramanujanSum
  simp only [gh_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, hq.ne'⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left h hq).ne'⟩

/-- **Ramanujan's sum is multiplicative in `q`.** -/
theorem ramanujanSum_mul {m n : ℕ} (hmn : m.Coprime n) (h : ℕ) :
    ramanujanSum (m * n) h = ramanujanSum m h * ramanujanSum n h := by
  simp only [ramanujanSum_eq]
  exact (ArithmeticFunction.isMultiplicative_moebius.mul (isMultiplicative_gh h)).map_mul_of_coprime hmn

/-- `c_p(h) = p − 1` if `p ∣ h`, `−1` otherwise. -/
theorem ramanujanSum_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ramanujanSum p h = if p ∣ h then (p : ℤ) - 1 else -1 := by
  unfold ramanujanSum
  by_cases hd : p ∣ h
  · rw [if_pos hd, Nat.gcd_eq_left hd, hp.divisors, Finset.sum_pair hp.one_lt.ne]
    simp [Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · rw [if_neg hd, show Nat.gcd p h = 1 from (Nat.Prime.coprime_iff_not_dvd hp).2 hd]
    simp [ArithmeticFunction.moebius_apply_prime hp]

/-! ## The share of gap `h` at denominator `q` is multiplicative in `q` -/

theorem fringeTerm_zero (h : ℕ) : fringeTerm 0 h = 0 := by simp [fringeTerm]

theorem fringeTerm_one (h : ℕ) : fringeTerm 1 h = 1 := by simp [fringeTerm, ramanujanSum]

theorem fringeTerm_mul {m n : ℕ} (hmn : m.Coprime n) (h : ℕ) :
    fringeTerm (m * n) h = fringeTerm m h * fringeTerm n h := by
  unfold fringeTerm
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, ramanujanSum_mul hmn h,
    Nat.totient_mul hmn]
  push_cast
  ring

theorem fringeTerm_of_not_squarefree {q : ℕ} (hq : ¬ Squarefree q) (h : ℕ) : fringeTerm q h = 0 := by
  simp [fringeTerm, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

/-- At a prime the share is `1/(p − 1)` (`p ∣ h`) or `−1/(p − 1)²` (`p ∤ h`). -/
theorem fringeTerm_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    fringeTerm p h = if p ∣ h then 1 / ((p : ℝ) - 1) else -1 / ((p : ℝ) - 1) ^ 2 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold fringeTerm
  rw [ArithmeticFunction.moebius_apply_prime hp, ramanujanSum_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le]
  split_ifs
  · push_cast
    field_simp
  · push_cast
    ring

/-! ## Multiplicative functions on squarefree numbers -/

/-- `f` is multiplicative on coprime arguments, with `f 1 = 1`. -/
def IsMultFn (f : ℕ → ℝ) : Prop := f 1 = 1 ∧ ∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n

theorem IsMultFn.prod_primes {f : ℕ → ℝ} (hf : IsMultFn f) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    f (∏ p ∈ t, p) = ∏ p ∈ t, f p := by
  induction t using Finset.induction_on with
  | empty => simpa using hf.1
  | insert a t ha ih =>
    have hta : ∀ p ∈ t, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hf.2, ih hta]
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes (ht a (Finset.mem_insert_self a t)) (hta p hp)).2 (fun e => ha (e ▸ hp))

theorem IsMultFn.eq_prod {f : ℕ → ℝ} (hf : IsMultFn f) {n : ℕ} (hn : Squarefree n) :
    f n = ∏ p ∈ n.primeFactors, f p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  exact hf.prod_primes _ fun p hp => Nat.prime_of_mem_primeFactors hp

/-- **A squarefree sum is at most its Euler product**: `Σ_{n < N} f(n) ≤ ∏_{p < N} (1 + f(p))`. -/
theorem sum_range_le_prod {f : ℕ → ℝ} (hf : IsMultFn f) (h0 : ∀ n, 0 ≤ f n)
    (hsq : ∀ n, ¬ Squarefree n → f n = 0) (N : ℕ) :
    ∑ n ∈ range N, f n ≤ ∏ p ∈ N.primesBelow, (1 + f p) := by
  classical
  rw [Finset.prod_one_add]
  calc ∑ n ∈ range N, f n = ∑ n ∈ (range N).filter Squarefree, f n := by
        rw [Finset.sum_filter_of_ne]
        intro n _ hn
        by_contra hs
        exact hn (hsq n hs)
    _ = ∑ n ∈ (range N).filter Squarefree, ∏ p ∈ n.primeFactors, f p :=
        Finset.sum_congr rfl fun n hn => hf.eq_prod (Finset.mem_filter.1 hn).2
    _ = ∑ t ∈ ((range N).filter Squarefree).image Nat.primeFactors, ∏ p ∈ t, f p := by
        rw [Finset.sum_image]
        intro m hm n hn hmn
        rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.1 hm).2,
          ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.1 hn).2]
        rw [hmn]
    _ ≤ ∑ t ∈ N.primesBelow.powerset, ∏ p ∈ t, f p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => Finset.prod_nonneg fun p _ => h0 p)
        intro t ht
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
        rw [Finset.mem_powerset]
        intro p hp
        have hnN := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
        have hpn : p ≤ n := Nat.le_of_mem_primeFactors hp
        exact Nat.mem_primesBelow.2 ⟨by omega, Nat.prime_of_mem_primeFactors hp⟩

theorem summable_of_prod_le {f : ℕ → ℝ} (hf : IsMultFn f) (h0 : ∀ n, 0 ≤ f n)
    (hsq : ∀ n, ¬ Squarefree n → f n = 0) {B : ℝ} (hB : ∀ N : ℕ, ∏ p ∈ N.primesBelow, (1 + f p) ≤ B) :
    Summable f ∧ ∑' n, f n ≤ B :=
  ⟨summable_of_sum_range_le h0 fun N => (sum_range_le_prod hf h0 hsq N).trans (hB N),
    Real.tsum_le_of_sum_range_le h0 fun N => (sum_range_le_prod hf h0 hsq N).trans (hB N)⟩

/-! ## The prime weights and `8 p^{−3/2}` -/

/-- `w(n) = 8 n^{−3/2}`. -/
def wt (n : ℕ) : ℝ := 8 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹

theorem summable_wt : Summable wt :=
  (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 8

theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by unfold wt; positivity

/-- `S = Σ_n 8 n^{−3/2}`. -/
def Ssum : ℝ := ∑' n, wt n

theorem sum_le_Ssum {β : ℕ → ℝ} (s : Finset ℕ) (hβ : ∀ p ∈ s, β p ≤ wt p) : ∑ p ∈ s, β p ≤ Ssum :=
  (Finset.sum_le_sum hβ).trans (summable_wt.sum_le_tsum s fun n _ => wt_nonneg n)

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `a(p) = √p/(p − 1)`: the Rankin factor of a clock that ticks with the gap. -/
def ap (p : ℕ) : ℝ := √(p : ℝ) / ((p : ℝ) - 1)

/-- `γ(p) = √p/(p − 1)²`: the Rankin factor of a clock that ticks against it. -/
def gp (p : ℕ) : ℝ := √(p : ℝ) / ((p : ℝ) - 1) ^ 2

/-- `b(p) = (1 + a(p))² − 1`. -/
def bp (p : ℕ) : ℝ := 2 * ap p + ap p ^ 2

theorem ap_nonneg (p : ℕ) : 0 ≤ ap p := by
  unfold ap
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (Real.sqrt_nonneg _) (by linarith)

theorem gp_nonneg (p : ℕ) : 0 ≤ gp p := by unfold gp; positivity

theorem bp_nonneg (p : ℕ) : 0 ≤ bp p := by unfold bp; have := ap_nonneg p; positivity

theorem gp_le_wt {p : ℕ} (hp : p.Prime) : gp p ≤ wt p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hs0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by linarith)
  unfold gp wt
  rw [rpow_three_halves (Nat.cast_nonneg _), ← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith) (by positivity)]
  have e : √(p : ℝ) * ((p : ℝ) * √(p : ℝ)) = (p : ℝ) * (p : ℝ) := by rw [mul_left_comm, hs]
  rw [e]
  nlinarith

theorem ap_le {p : ℕ} (hp : p.Prime) : ap p ≤ 2 / √(p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hs0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by linarith)
  unfold ap
  rw [div_le_div_iff₀ (by linarith) hs0, hs]
  linarith

theorem bp_div_le_wt {p : ℕ} (hp : p.Prime) : bp p / p ≤ wt p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hs0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have ha := ap_le hp
  have ha0 := ap_nonneg p
  have h1 : ap p ^ 2 ≤ (2 / √(p : ℝ)) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h2 : (2 / √(p : ℝ)) ^ 2 = 4 / p := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
  have hsp : √(p : ℝ) ≤ p := by nlinarith
  have h3 : (4 : ℝ) / p ≤ 4 / √(p : ℝ) := div_le_div_of_nonneg_left (by norm_num) hs0 hsp
  have key : bp p ≤ 8 / √(p : ℝ) := by
    unfold bp
    have : 2 * ap p ≤ 2 * (2 / √(p : ℝ)) := by linarith
    calc 2 * ap p + ap p ^ 2 ≤ 2 * (2 / √(p : ℝ)) + 4 / √(p : ℝ) := by linarith
      _ = 8 / √(p : ℝ) := by ring
  unfold wt
  rw [rpow_three_halves (Nat.cast_nonneg _)]
  calc bp p / p ≤ (8 / √(p : ℝ)) / p := div_le_div_of_nonneg_right key (Nat.cast_nonneg _)
    _ = 8 * ((p : ℝ) * √(p : ℝ))⁻¹ := by ring

/-! ## Rankin's trick: the weighted shares -/

/-- The weighted share `u_h(q) = |μ(q)² c_q(h)/φ(q)²| · √q`. -/
def uh (h q : ℕ) : ℝ := |fringeTerm q h| * √(q : ℝ)

/-- `A(h) = ∏_{p ∣ h} (1 + √p/(p − 1))`. -/
def Afac (h : ℕ) : ℝ := ∏ p ∈ h.primeFactors, (1 + ap p)

theorem uh_mult (h : ℕ) : IsMultFn (uh h) :=
  ⟨by simp [uh, fringeTerm_one], fun m n hmn => by
    unfold uh
    rw [fringeTerm_mul hmn, abs_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    ring⟩

theorem uh_nonneg (h q : ℕ) : 0 ≤ uh h q := by unfold uh; positivity

theorem uh_of_not_squarefree (h q : ℕ) (hq : ¬ Squarefree q) : uh h q = 0 := by
  simp [uh, fringeTerm_of_not_squarefree hq]

theorem uh_prime (h : ℕ) {p : ℕ} (hp : p.Prime) : uh h p = if p ∣ h then ap p else gp p := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold uh ap gp
  rw [fringeTerm_prime hp]
  split_ifs
  · rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
    ring
  · rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _)]
    ring

/-- **Rankin's bound**: `Σ_q u_h(q) ≤ e^S A(h)`. -/
theorem rankin (h : ℕ) (hh : 1 ≤ h) : Summable (uh h) ∧ ∑' q, uh h q ≤ Real.exp Ssum * Afac h := by
  classical
  refine summable_of_prod_le (uh_mult h) (uh_nonneg h) (uh_of_not_squarefree h) fun N => ?_
  have hP : ∀ p ∈ N.primesBelow, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
  calc ∏ p ∈ N.primesBelow, (1 + uh h p)
      ≤ ∏ p ∈ N.primesBelow, ((1 + gp p) * (if p ∣ h then 1 + ap p else 1)) := by
        apply Finset.prod_le_prod (fun p _ => by linarith [uh_nonneg h p])
        intro p hp
        rw [uh_prime h (hP p hp)]
        have := gp_nonneg p
        have := ap_nonneg p
        split_ifs <;> nlinarith
    _ = (∏ p ∈ N.primesBelow, (1 + gp p)) * ∏ p ∈ N.primesBelow, (if p ∣ h then 1 + ap p else 1) :=
        Finset.prod_mul_distrib
    _ ≤ Real.exp Ssum * Afac h := by
        apply mul_le_mul _ _ (Finset.prod_nonneg fun p _ => by split_ifs <;> linarith [ap_nonneg p])
          (Real.exp_pos _).le
        · exact (Real.prod_one_add_le_exp_sum _ gp_nonneg).trans
            (Real.exp_le_exp.2 (sum_le_Ssum _ fun p hp => gp_le_wt (hP p hp)))
        · rw [← Finset.prod_filter]
          unfold Afac
          apply Finset.prod_le_prod_of_subset_of_one_le
          · intro p hp
            rw [Finset.mem_filter] at hp
            exact Nat.mem_primeFactors.2 ⟨hP p hp.1, hp.2, by omega⟩
          · intro p _; linarith [ap_nonneg p]
          · intro p _ _; linarith [ap_nonneg p]

end SingularSeries

open SingularSeries

/-- **The shares of gap `h` are summable over the denominators.** -/
theorem fringeTerm_summable (h : ℕ) (hh : 1 ≤ h) : Summable (fun q => fringeTerm q h) := by
  have hu := (rankin h hh).1
  refine summable_abs_iff.1 (Summable.of_nonneg_of_le (fun q => abs_nonneg _) (fun q => ?_) hu)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [uh, fringeTerm_zero]
  · unfold uh
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.2 (by exact_mod_cast hq))

namespace SingularSeries

/-! ## The fringes past `Q` -/

/-- **The fringes past `Q` are faint at every gap**: `|𝔖(h) − Σ_{q ≤ Q}| ≤ e^S A(h)/√Q`. -/
theorem tail_le (h : ℕ) (hh : 1 ≤ h) (Q : ℕ) (hQ : 1 ≤ Q) :
    |singSeries h - ∑ q ∈ Icc 1 Q, fringeTerm q h| ≤ Real.exp Ssum * Afac h / √(Q : ℝ) := by
  have hs := fringeTerm_summable h hh
  obtain ⟨hu, huB⟩ := rankin h hh
  have e1 : ∑ q ∈ Icc 1 Q, fringeTerm q h = ∑ q ∈ range (Q + 1), fringeTerm q h := by
    apply Finset.sum_subset
    · intro q hq
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_range]
      omega
    · intro q hq hq'
      rw [Finset.mem_range] at hq
      rw [Finset.mem_Icc] at hq'
      have : q = 0 := by omega
      subst this
      exact fringeTerm_zero h
  have e2 := hs.sum_add_tsum_nat_add (Q + 1)
  have e3 : singSeries h - ∑ q ∈ Icc 1 Q, fringeTerm q h = ∑' i, fringeTerm (i + (Q + 1)) h := by
    rw [e1, singSeries, ← e2]
    ring
  rw [e3]
  have hsq : (0 : ℝ) < √(Q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hQ)
  have hu' : Summable (fun i => uh h (i + (Q + 1))) := (summable_nat_add_iff (Q + 1)).2 hu
  have habs : Summable (fun i => |fringeTerm (i + (Q + 1)) h|) :=
    ((summable_nat_add_iff (Q + 1)).2 hs).abs
  calc |∑' i, fringeTerm (i + (Q + 1)) h| ≤ ∑' i, |fringeTerm (i + (Q + 1)) h| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => fringeTerm (i + (Q + 1)) h)
          (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ ∑' i, uh h (i + (Q + 1)) / √(Q : ℝ) := by
        refine Summable.tsum_le_tsum (fun i => ?_) habs (hu'.div_const _)
        rw [le_div_iff₀ hsq]
        unfold uh
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
        push_cast
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    _ = (∑' i, uh h (i + (Q + 1))) / √(Q : ℝ) := tsum_div_const
    _ ≤ (∑' q, uh h q) / √(Q : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hsq.le
        rw [← hu.sum_add_tsum_nat_add (Q + 1)]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => uh_nonneg h i)
    _ ≤ Real.exp Ssum * Afac h / √(Q : ℝ) := by gcongr

/-- **The mean square of `A` over the gaps**: `Σ_{h ≤ x} A(h)² ≤ e^S x`. -/
theorem sum_Afac_sq_le (x : ℕ) : ∑ h ∈ Icc 1 x, Afac h ^ 2 ≤ Real.exp Ssum * x := by
  classical
  set P := (x + 1).primesBelow with hPdef
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
  have hA : ∀ h ∈ Icc 1 x, Afac h ^ 2 =
      ∑ t ∈ P.powerset, if t ⊆ h.primeFactors then ∏ p ∈ t, bp p else 0 := by
    intro h hh
    have hsub : h.primeFactors ⊆ P := by
      intro p hp
      rw [Nat.mem_primesBelow]
      have := Nat.le_of_mem_primeFactors hp
      rw [Finset.mem_Icc] at hh
      exact ⟨by omega, Nat.prime_of_mem_primeFactors hp⟩
    rw [Afac, ← Finset.prod_pow,
      Finset.prod_congr rfl (fun p _ => (by unfold bp; ring : (1 + ap p) ^ 2 = 1 + bp p)),
      Finset.prod_one_add, ← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ht => ⟨ht.trans hsub, ht⟩, fun ht => ht.2⟩
  rw [Finset.sum_congr rfl hA, Finset.sum_comm]
  have hIcc : Icc 1 x = Ioc 0 x := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  calc ∑ t ∈ P.powerset, ∑ h ∈ Icc 1 x, (if t ⊆ h.primeFactors then ∏ p ∈ t, bp p else 0)
      ≤ ∑ t ∈ P.powerset, (∏ p ∈ t, bp p) * ((x : ℝ) / ∏ p ∈ t, (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro t ht
        have htP : ∀ p ∈ t, p.Prime := fun p hp => hPp p (Finset.mem_powerset.1 ht hp)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun p _ => bp_nonneg p)
        calc ((#{h ∈ Icc 1 x | t ⊆ h.primeFactors} : ℕ) : ℝ)
            ≤ ((#{h ∈ Icc 1 x | (∏ p ∈ t, p) ∣ h} : ℕ) : ℝ) := by
              refine Nat.cast_le.2 (Finset.card_le_card fun h hh => ?_)
              rw [Finset.mem_filter] at hh ⊢
              refine ⟨hh.1, Finset.prod_primes_dvd h (fun p hp => (htP p hp).prime) fun p hp => ?_⟩
              exact Nat.dvd_of_mem_primeFactors (hh.2 hp)
          _ = ((x / ∏ p ∈ t, p : ℕ) : ℝ) := by rw [hIcc, Nat.Ioc_filter_dvd_card_eq_div]
          _ ≤ (x : ℝ) / ∏ p ∈ t, (p : ℝ) := by
              rw [← Nat.cast_prod]
              exact Nat.cast_div_le
    _ = x * ∏ p ∈ P, (1 + bp p / p) := by
        rw [Finset.prod_one_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.prod_div_distrib]
        ring
    _ ≤ x * Real.exp Ssum := by
        gcongr
        exact (Real.prod_one_add_le_exp_sum _ fun p => div_nonneg (bp_nonneg p) (Nat.cast_nonneg _)).trans
          (Real.exp_le_exp.2 (sum_le_Ssum _ fun p hp => bp_div_le_wt (hPp p hp)))
    _ = Real.exp Ssum * x := mul_comm _ _

/-! ## The Euler product -/

theorem euler_factor (h : ℕ) {p : ℕ} (hp : p.Prime) : ∑' e, fringeTerm (p ^ e) h = 1 + fringeTerm p h := by
  rw [tsum_eq_sum (s := range 2)]
  · simp [Finset.sum_range_succ, fringeTerm_one]
  · intro e he
    rw [Finset.mem_range, not_lt] at he
    apply fringeTerm_of_not_squarefree
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    intro h'
    have := h'.2
    omega

/-- **`𝔖(h)` is the product over the clocks** `∏_p (1 + c_p(h)/(p − 1)²)`. -/
theorem hasProd_singSeries (h : ℕ) (hh : 1 ≤ h) :
    HasProd (fun p : Nat.Primes => 1 + fringeTerm p h) (singSeries h) := by
  have hs := fringeTerm_summable h hh
  have := EulerProduct.eulerProduct_hasProd (f := fun q => fringeTerm q h) (fringeTerm_one h)
    (fun {m n} hmn => fringeTerm_mul hmn h) (by simpa only [Real.norm_eq_abs] using hs.abs) (fringeTerm_zero h)
  have key : (fun p : Nat.Primes => 1 + fringeTerm p h) = fun p : Nat.Primes => ∑' e, fringeTerm ((p : ℕ) ^ e) h :=
    funext fun p => (euler_factor h p.prop).symm
  rw [key]
  exact this

/-- The factor of `twinConst` at `p`. -/
def tfac (p : Nat.Primes) : ℝ := if (p : ℕ) = 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2

theorem multipliable_tfac : Multipliable tfac := by
  have hsum : Summable (fun p : Nat.Primes => tfac p - 1) := by
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes => wt p)
      (summable_wt.comp_injective Subtype.val_injective) fun p => ?_
    unfold tfac
    split_ifs with h2
    · simp only [sub_self, norm_zero]; exact wt_nonneg _
    · have hp := p.prop
      have h1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
      rw [Real.norm_eq_abs, show (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 - 1 = -(1 / ((p : ℝ) - 1) ^ 2) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      refine le_trans ?_ (gp_le_wt hp)
      unfold gp
      exact div_le_div_of_nonneg_right (Real.one_le_sqrt.2 h1.le) (sq_nonneg _)
  simpa using Real.multipliable_one_add_of_summable hsum

/-- `1 − 1/m²`. -/
def kfac (m : ℕ) : ℝ := 1 - 1 / (m : ℝ) ^ 2

theorem prod_kfac_Icc (M : ℕ) (hM : 1 ≤ M) : ∏ m ∈ Icc 2 M, kfac m = ((M : ℝ) + 1) / (2 * M) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1), ih]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold kfac
    push_cast
    field_simp
    ring

/-- **Every partial product of `C₂` is at least `9/16`.** -/
theorem prod_tfac_ge (s : Finset Nat.Primes) : 9 / 16 ≤ ∏ p ∈ s, tfac p := by
  classical
  set s' := s.filter (fun p : Nat.Primes => (p : ℕ) ≠ 2) with hs'
  have e1 : ∏ p ∈ s, tfac p = ∏ p ∈ s', kfac ((p : ℕ) - 1) := by
    rw [hs', Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold tfac kfac
    by_cases h2 : (p : ℕ) = 2
    · simp [h2]
    · rw [if_neg h2, if_pos h2, Nat.cast_sub p.prop.one_le]
      simp
  have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ) - 1) s' := by
    intro a _ b _ hab
    have ha := a.prop.two_le
    have hb := b.prop.two_le
    simp only at hab
    exact Subtype.ext (by omega)
  rw [e1, ← Finset.prod_image hinj]
  set t := s'.image (fun p : Nat.Primes => (p : ℕ) - 1) with ht
  set M := max 3 (t.sup id) with hM
  have hM3 : 3 ≤ M := le_max_left _ _
  have hsub : t ⊆ (Icc 2 M).erase 3 := by
    intro m hm
    have hmM : m ≤ M := le_trans (Finset.le_sup (f := id) hm) (le_max_right _ _)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
    have hp2 : (p : ℕ) ≠ 2 := (Finset.mem_filter.1 hp).2
    have hpp := p.prop
    have h3 : 3 ≤ (p : ℕ) := by have := hpp.two_le; omega
    have h4 : (p : ℕ) ≠ 4 := by
      intro h
      rw [h] at hpp
      norm_num at hpp
    rw [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hk0 : ∀ m ∈ (Icc 2 M).erase 3, 0 ≤ kfac m ∧ kfac m ≤ 1 := by
    intro m hm
    have : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hm)).1
    unfold kfac
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    · have : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
      linarith
  calc (9 : ℝ) / 16 ≤ ∏ m ∈ (Icc 2 M).erase 3, kfac m := by
        have e2 := Finset.prod_erase_mul (Icc 2 M) kfac (show 3 ∈ Icc 2 M by rw [Finset.mem_Icc]; omega)
        rw [prod_kfac_Icc M (by omega)] at e2
        have e3 : kfac 3 = 8 / 9 := by unfold kfac; norm_num
        rw [e3] at e2
        have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM3
        have hX : ∏ m ∈ (Icc 2 M).erase 3, kfac m = ((M : ℝ) + 1) / (2 * M) * (9 / 8) := by
          rw [← e2]
          ring
        rw [hX, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
    _ ≤ ∏ m ∈ t, kfac m :=
        Finset.prod_le_prod_of_subset_of_le_one hsub (fun m hm => (hk0 m hm).1) (fun m hm _ => (hk0 m hm).2)

/-- The factor at `p ∣ h` that turns `C₂`'s factor into `𝔖`'s: `2` at `p = 2`, `(p − 1)/(p − 2)` at odd `p`. -/
def rnat (h n : ℕ) : ℝ := if n ∣ h then (if n = 2 then 2 else ((n : ℝ) - 1) / ((n : ℝ) - 2)) else 1

theorem factor_eq (h : ℕ) (h2 : 2 ∣ h) {p : ℕ} (hp : p.Prime) :
    1 + fringeTerm p h = (if p = 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) * rnat h p := by
  rw [fringeTerm_prime hp]
  unfold rnat
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos h2, if_pos rfl, if_pos h2, if_pos rfl]
    norm_num
  · have h3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    rw [if_neg hp2]
    by_cases hd : p ∣ h
    · rw [if_pos hd, if_pos hd, if_neg hp2]
      have e1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have e2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp
      ring
    · rw [if_neg hd, if_neg hd]
      ring

end SingularSeries

/-- **At odd gaps the clock at `2` forbids every pair**: `𝔖(h) = 0`. -/
theorem singSeries_odd (h : ℕ) (hodd : Odd h) : singSeries h = 0 := by
  have hh : 1 ≤ h := hodd.pos
  have hE := hasProd_singSeries h hh
  have h2 : ¬ 2 ∣ h := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hodd
  have hz : (fun p : Nat.Primes => 1 + fringeTerm p h) ⟨2, Nat.prime_two⟩ = 0 := by
    show 1 + fringeTerm 2 h = 0
    rw [fringeTerm_prime Nat.prime_two, if_neg h2]
    norm_num
  exact hE.unique (hasProd_zero_of_exists_eq_zero ⟨_, hz⟩)

/-- **The singular series at an even gap**: `𝔖(h) = 2 C₂ ∏_{p ∣ h, p > 2} (p − 1)/(p − 2)`. -/
theorem singSeries_even (h : ℕ) (hh : 1 ≤ h) (he : Even h) :
    singSeries h = 2 * twinConst * ∏ p ∈ h.primeFactors, (if p = 2 then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  classical
  have h2 : 2 ∣ h := even_iff_two_dvd.1 he
  have h0 : h ≠ 0 := by omega
  have hE := hasProd_singSeries h hh
  have hT : HasProd tfac twinConst := multipliable_tfac.hasProd
  set Sp : Finset Nat.Primes :=
    h.primeFactors.preimage (fun p : Nat.Primes => (p : ℕ)) (fun a _ b _ hab => Subtype.ext hab) with hSp
  have hR : HasProd (fun p : Nat.Primes => rnat h p) (∏ p ∈ Sp, rnat h p) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    unfold rnat
    rw [if_neg]
    intro hd
    apply hp
    exact Finset.mem_preimage.2 (Nat.mem_primeFactors.2 ⟨p.prop, hd, h0⟩)
  have hprod := hT.mul hR
  have hfun : (fun p : Nat.Primes => tfac p * rnat h p) = (fun p : Nat.Primes => 1 + fringeTerm p h) := by
    funext p
    exact (factor_eq h h2 p.prop).symm
  rw [hfun] at hprod
  rw [hE.unique hprod]
  have h2mem : 2 ∈ h.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, h0⟩
  have e0 : ∏ p ∈ Sp, rnat h p = ∏ n ∈ h.primeFactors, rnat h n :=
    Finset.prod_preimage (fun p : Nat.Primes => (p : ℕ)) h.primeFactors _ (rnat h)
      (fun n hn hr => absurd ⟨⟨n, Nat.prime_of_mem_primeFactors hn⟩, rfl⟩ hr)
  have e : ∏ p ∈ Sp, rnat h p =
      2 * ∏ p ∈ h.primeFactors, (if p = 2 then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [e0, ← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ h2mem]
    unfold rnat
    rw [if_pos h2, if_pos rfl, if_pos rfl, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 := Finset.ne_of_mem_erase hp
    rw [if_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)), if_neg hp2, if_neg hp2]
  rw [e]
  ring

/-- **The twin constant exceeds one half**: `C₂ ≥ 9/16`. -/
theorem half_lt_twinConst : 1 / 2 < twinConst := by
  have hT : HasProd tfac twinConst := multipliable_tfac.hasProd
  have : (9 : ℝ) / 16 ≤ twinConst := ge_of_tendsto' hT prod_tfac_ge
  linarith

/-- **The fringes past `Q` carry little of the pair counts in mean square**:
`Σ_{h ≤ x} (𝔖(h) − Σ_{q ≤ Q} μ(q)² c_q(h)/φ(q)²)² ≤ C x log⁸(x + Q + 2)/Q`. -/
theorem singSeries_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x Q : ℕ), 1 ≤ Q →
    ∑ h ∈ Finset.Icc 1 x, (singSeries h - ∑ q ∈ Finset.Icc 1 Q, fringeTerm q h) ^ 2 ≤
      C * x * Real.log (x + Q + 2) ^ 8 / Q := by
  refine ⟨Real.exp Ssum ^ 3, by positivity, fun x Q hQ => ?_⟩
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL : 1 ≤ Real.log ((x : ℝ) + Q + 2) ^ 8 := by
    apply one_le_pow₀
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he := Real.exp_one_lt_d9
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    norm_num at he
    linarith
  calc ∑ h ∈ Finset.Icc 1 x, (singSeries h - ∑ q ∈ Finset.Icc 1 Q, fringeTerm q h) ^ 2
      ≤ ∑ h ∈ Finset.Icc 1 x, Real.exp Ssum ^ 2 / Q * Afac h ^ 2 := by
        apply Finset.sum_le_sum
        intro h hh
        have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
        have := tail_le h hh1 Q hQ
        calc (singSeries h - ∑ q ∈ Finset.Icc 1 Q, fringeTerm q h) ^ 2
            = |singSeries h - ∑ q ∈ Finset.Icc 1 Q, fringeTerm q h| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.exp Ssum * Afac h / √(Q : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = Real.exp Ssum ^ 2 / Q * Afac h ^ 2 := by
              rw [div_pow, Real.sq_sqrt hQ0.le]
              ring
    _ = Real.exp Ssum ^ 2 / Q * ∑ h ∈ Finset.Icc 1 x, Afac h ^ 2 := by rw [Finset.mul_sum]
    _ ≤ Real.exp Ssum ^ 2 / Q * (Real.exp Ssum * x) := by
        gcongr
        exact sum_Afac_sq_le x
    _ = Real.exp Ssum ^ 3 * x * 1 / Q := by ring
    _ ≤ Real.exp Ssum ^ 3 * x * Real.log (x + Q + 2) ^ 8 / Q := by gcongr

end RH.AlmostEveryGap

#print axioms RH.AlmostEveryGap.fringeTerm_summable
#print axioms RH.AlmostEveryGap.singSeries_odd
#print axioms RH.AlmostEveryGap.singSeries_even
#print axioms RH.AlmostEveryGap.half_lt_twinConst
#print axioms RH.AlmostEveryGap.singSeries_tail
