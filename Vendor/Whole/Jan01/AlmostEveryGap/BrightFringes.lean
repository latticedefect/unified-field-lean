import Vendor.Whole.Jan01.AlmostEveryGap.Defs
import Vendor.Whole.Dec26.PrimesInAP.PrimesInAP
import Mathlib

/-!
# Prime pairs at almost every gap: the bright fringes and the faint background (A2)

Tom, 2027-01-01: "Almost-every-gap pairs", "I think you're not seeing the heck waves and interference".

* **`bright_fringe`**: near a rational angle the primes are in step. For `(a, q) = 1`, `q ≤ x`,
  `S(a/q + β) = μ(q)/φ(q) · T(β) + O(√(qx) log⁴ x (1 + |β| x))`, one constant for every `x, q, a, β`.
* **`faint_background`**: off the bright fringes (`¬ IsBright x α`) the wave is faint, `|S(α)| ≤ C x^{7/8} log⁴ x`.

The proof of `bright_fringe`. For `n` prime to `q`, `e(na/q) = φ(q)⁻¹ Σ_χ χ(na) τ(χ̄)` (`sum_char_mul_gS`, orthogonality of
characters), so `S(a/q + β)` is the prime powers not prime to `q` (at most `2 log(q+1) log x`, the tree's `sumW_bad_le`)
plus `φ(q)⁻¹ Σ_χ χ(a) τ(χ̄) Σ_{n ≤ x} χ(n)Λ(n) e(nβ)`. The principal character carries `τ(1) = μ(q)` (`gS_one`, the sum of
the primitive `q`-th roots of unity) and `Σ_{n ≤ x, (n,q)=1} Λ(n) e(nβ) = T(β) + O(√x log² x (1 + |β| x))`, by partial
summation (`abel_ee`) from RH for `ψ` (`psiAP_bound_uniform` at modulus 1). Each other character has
`|Σ_{n ≤ t} χ(n)Λ(n)| ≤ C (1 + log(q+1))² √x log² x` for `t ≤ x` (`psiChi_bound`: the tree's GRH `riesz_error_chi`, de-smoothed
at `h = √t`), and the Gauss sums have `Σ_χ |τ(χ̄)| ≤ φ(q)^{3/2}` (Parseval `Σ_χ |τ(χ̄)|² = φ(q)²`, `sum_sq_norm_gS`, and
Cauchy–Schwarz): the characters together cost `√φ(q) ≤ √q`.

The proof of `faint_background`. Dirichlet's approximation at `N = ⌊x/Q⌋`, `Q = arcQ x`, reduced to lowest terms, gives
`α = a/q + β` with `q ≤ N`, `|β| ≤ 1/(q(N + 1))`; off the fringes `q > Q`, so `|β| x ≤ 1`, `√(qx) ≤ 2 x^{7/8}` and
`x/φ(q) ≤ 2 x^{7/8}` (`two_totient_sq`, `n ≤ 2 φ(n)²`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlmostEveryGap

open Complex

namespace BrightFringes

open scoped ArithmeticFunction.vonMangoldt

/-! ### The wave `e(t)` -/

theorem ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [show (2 * Real.pi * I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_ee_sub_one (β : ℝ) : ‖ee β - 1‖ ≤ 2 * Real.pi * |β| := by
  unfold ee
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * β)
  rw [show (2 * Real.pi * I * (β : ℂ)) = I * ((2 * Real.pi * β : ℝ) : ℂ) by push_cast; ring]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-! ### Partial summation against `e(nβ)` -/

/-- **Partial summation**: if every partial sum of `c` up to `x` has norm at most `M`, then
`‖Σ_{n ≤ x} cₙ e(nβ)‖ ≤ M (1 + 2π|β| x)`. -/
theorem abel_ee (c : ℕ → ℂ) (x : ℕ) (β M : ℝ)
    (hM : ∀ m ≤ x, ‖∑ n ∈ Finset.Icc 1 m, c n‖ ≤ M) :
    ‖∑ n ∈ Finset.Icc 1 x, c n * ee (n * β)‖ ≤ M * (1 + 2 * Real.pi * |β| * x) := by
  have hM0 : 0 ≤ M := by simpa using hM 0 (Nat.zero_le _)
  set A : ℕ → ℂ := fun m => ∑ n ∈ Finset.Icc 1 m, c n with hA
  set F : ℕ → ℂ := fun m => ∑ n ∈ Finset.Icc 1 m, c n * ee (n * β) with hF
  have hD : ∀ m, m ≤ x → ‖F m - A m * ee (m * β)‖ ≤ m * (M * (2 * Real.pi * |β|)) := by
    intro m
    induction m with
    | zero => intro _; simp [hF, hA]
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hF1 : F (m + 1) = F m + c (m + 1) * ee (((m + 1 : ℕ) : ℝ) * β) := by
        simp only [hF]; rw [Finset.sum_Icc_succ_top (by omega)]
      have hA1 : A (m + 1) = A m + c (m + 1) := by
        simp only [hA]; rw [Finset.sum_Icc_succ_top (by omega)]
      have hee : ee (((m + 1 : ℕ) : ℝ) * β) = ee (m * β) * ee β := by
        rw [← ee_add]; congr 1; push_cast; ring
      have e : F (m + 1) - A (m + 1) * ee (((m + 1 : ℕ) : ℝ) * β) =
          (F m - A m * ee (m * β)) - A m * (ee (m * β) * (ee β - 1)) := by
        rw [hF1, hA1, hee]; ring
      rw [e]
      have hAm : ‖A m‖ ≤ M := hM m (by omega)
      have hw : ‖ee (m * β) * (ee β - 1)‖ ≤ 2 * Real.pi * |β| := by
        rw [norm_mul, norm_ee, one_mul]; exact norm_ee_sub_one β
      calc ‖(F m - A m * ee (m * β)) - A m * (ee (m * β) * (ee β - 1))‖
          ≤ ‖F m - A m * ee (m * β)‖ + ‖A m * (ee (m * β) * (ee β - 1))‖ := norm_sub_le _ _
        _ ≤ m * (M * (2 * Real.pi * |β|)) + M * (2 * Real.pi * |β|) := by
            rw [norm_mul]
            exact add_le_add ih' (mul_le_mul hAm hw (norm_nonneg _) hM0)
        _ = ((m + 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) := by push_cast; ring
  have h1 := hD x le_rfl
  have h2 : ‖A x * ee (x * β)‖ ≤ M := by rw [norm_mul, norm_ee, mul_one]; exact hM x le_rfl
  show ‖F x‖ ≤ _
  calc ‖F x‖ = ‖(F x - A x * ee (x * β)) + A x * ee (x * β)‖ := by rw [sub_add_cancel]
    _ ≤ ‖F x - A x * ee (x * β)‖ + ‖A x * ee (x * β)‖ := norm_add_le _ _
    _ ≤ x * (M * (2 * Real.pi * |β|)) + M := add_le_add h1 h2
    _ = M * (1 + 2 * Real.pi * |β| * x) := by ring

/-! ### Sums over `ZMod q` and Ramanujan's sum at `1` -/

variable {q : ℕ} [NeZero q]

/-- A sum over `ZMod q` is a sum over `1 ≤ n ≤ q`. -/
theorem sum_zmod_eq_sum_Icc (F : ZMod q → ℂ) : ∑ b : ZMod q, F b = ∑ n ∈ Finset.Icc 1 q, F n := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  symm
  refine Finset.sum_nbij' (fun n => (n : ZMod q)) (fun b => if b = 0 then q else b.val) ?_ ?_ ?_ ?_ ?_
  · intro n _; exact Finset.mem_univ _
  · intro b _
    simp only [Finset.mem_Icc]
    split_ifs with hb
    · exact ⟨hq, le_rfl⟩
    · refine ⟨Nat.one_le_iff_ne_zero.mpr fun h => hb ((ZMod.val_eq_zero b).mp h), (ZMod.val_lt b).le⟩
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    split_ifs with h0
    · rw [ZMod.natCast_eq_zero_iff] at h0
      exact (Nat.le_antisymm hn.2 (Nat.le_of_dvd (by omega) h0)).symm
    · rw [ZMod.val_natCast]
      refine Nat.mod_eq_of_lt (lt_of_le_of_ne hn.2 fun h => h0 ?_)
      rw [h, ZMod.natCast_self]
  · intro b _
    split_ifs with hb
    · rw [hb, ZMod.natCast_self]
    · exact ZMod.natCast_zmod_val b
  · intro n _; rfl

theorem stdAddChar_natCast (n : ℕ) :
    (ZMod.stdAddChar (n : ZMod q) : ℂ) = Complex.exp (2 * Real.pi * I * n / q) := by
  have h := ZMod.stdAddChar_coe (N := q) (n : ℤ)
  simp only [Int.cast_natCast] at h
  exact h

/-- Multiples of `d ≠ 0` in `[1, N]` are `d m`, `m ∈ [1, N / d]`. -/
theorem sum_filter_dvd_Icc {d : ℕ} (hd : d ≠ 0) (N : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 1 N with d ∣ k, f k = ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) := by
  symm
  refine Finset.sum_nbij' (fun m => d * m) (fun k => k / d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd (by omega)), ?_⟩, Nat.dvd_mul_right d m⟩
    calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hm.2
      _ ≤ N := Nat.mul_div_le N d
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, c, rfl⟩ := hk
    have hc : c ≠ 0 := by rintro rfl; simp at hk1
    simp only [Finset.mem_Icc, Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hd)]
    exact ⟨Nat.one_le_iff_ne_zero.mpr hc, (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr
      (by rw [mul_comm]; exact hkN)⟩
  · intro m _; exact Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd)
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro m _; rfl

/-- Swap `Σ_{k ∈ [1, N]} Σ_{d ∣ gcd(k, M)}` into `Σ_{d ∣ M} Σ_{k ∈ [1, N], d ∣ k}`. -/
theorem sum_Icc_gcd_divisors_comm {M : ℕ} (hM : M ≠ 0) (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ (Nat.gcd k M).divisors, F k d =
      ∑ d ∈ M.divisors, ∑ k ∈ Finset.Icc 1 N with d ∣ k, F k d := by
  refine Finset.sum_comm' ?_
  intro k d
  simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hk, ⟨hdk, hdM⟩, -⟩
    exact ⟨⟨hk, hdk⟩, hdM, hM⟩
  · rintro ⟨⟨hk, hdk⟩, hdM, -⟩
    exact ⟨hk, ⟨hdk, hdM⟩, Nat.gcd_ne_zero_right hM⟩

/-- The coprimality indicator by Möbius over the divisors of the gcd. -/
theorem sum_moebius_gcd_divisors (k M : ℕ) :
    ∑ d ∈ (Nat.gcd k M).divisors, (ArithmeticFunction.moebius d : ℂ) =
      if Nat.Coprime k M then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply
    (f := ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (x := Nat.gcd k M)
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
  simp only [ArithmeticFunction.intCoe_apply] at h
  rw [← h]

/-- `Σ_{1 ≤ m ≤ M} e(m/M) = [M = 1]`. -/
theorem sum_roots_Icc {M : ℕ} (hM : M ≠ 0) :
    ∑ m ∈ Finset.Icc 1 M, Complex.exp (2 * Real.pi * I * m / M) = if M = 1 then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp M hM
  have hpow : ∀ m : ℕ, Complex.exp (2 * Real.pi * I * m / M) = (Complex.exp (2 * Real.pi * I / M)) ^ m := by
    intro m; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hI : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range, show M + 1 - 1 = M by omega]
  simp_rw [pow_add, pow_one, ← Finset.mul_sum]
  split_ifs with h1
  · subst h1; simp
  · rw [hζ.geom_sum_eq_zero (by omega), mul_zero]

/-- **Ramanujan's sum at `1`**: `Σ_{1 ≤ n ≤ q, (n, q) = 1} e(n/q) = μ(q)`, the sum of the primitive `q`-th roots of unity. -/
theorem sum_coprime_roots (q : ℕ) (hq : q ≠ 0) :
    ∑ n ∈ Finset.Icc 1 q, (if Nat.Coprime n q then Complex.exp (2 * Real.pi * I * n / q) else 0) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have h1 : ∀ n ∈ Finset.Icc 1 q, (if Nat.Coprime n q then Complex.exp (2 * Real.pi * I * n / q) else 0) =
      ∑ d ∈ (Nat.gcd n q).divisors, (ArithmeticFunction.moebius d : ℂ) * Complex.exp (2 * Real.pi * I * n / q) := by
    intro n _
    rw [← Finset.sum_mul, sum_moebius_gcd_divisors]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, sum_Icc_gcd_divisors_comm hq]
  have h2 : ∀ d ∈ q.divisors, ∑ k ∈ Finset.Icc 1 q with d ∣ k,
      (ArithmeticFunction.moebius d : ℂ) * Complex.exp (2 * Real.pi * I * k / q) =
        if d = q then (ArithmeticFunction.moebius d : ℂ) else 0 := by
    intro d hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    obtain ⟨M, hM⟩ := Nat.dvd_of_mem_divisors hd
    have hM0 : M ≠ 0 := by rintro rfl; simp at hM; exact hq hM
    rw [sum_filter_dvd_Icc hd0, ← Finset.mul_sum]
    have hqd : q / d = M := by rw [hM, Nat.mul_div_cancel_left M (Nat.pos_of_ne_zero hd0)]
    have h3 : ∀ m : ℕ, Complex.exp (2 * Real.pi * I * ((d * m : ℕ) : ℂ) / q) =
        Complex.exp (2 * Real.pi * I * m / M) := by
      intro m
      congr 1
      rw [hM]; push_cast
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      have : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
      field_simp
    simp_rw [hqd, h3, sum_roots_Icc hM0]
    by_cases hdq : d = q
    · have : M = 1 := by
        have h := hM; rw [hdq] at h
        exact (Nat.mul_eq_left hq).mp h.symm
      simp [hdq, this]
    · have : M ≠ 1 := by intro h; apply hdq; rw [hM, h, mul_one]
      simp [hdq, this]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  simp [Nat.mem_divisors, hq]

/-! ### Gauss sums: the expansion of `e(m/q)` and Parseval -/

/-- The Gauss sum `τ(χ̄) = Σ_{b mod q} χ̄(b) e(b/q)`. -/
def gS (χ : DirichletCharacter ℂ q) : ℂ := ∑ b : ZMod q, star (χ b) * ZMod.stdAddChar b

theorem sum_char_mul_star (m b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ m * star (χ b) =
      if IsUnit b ∧ b = m then (q.totient : ℂ) else 0 := by
  simp_rw [MulChar.star_apply']
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    have : ∀ χ : DirichletCharacter ℂ q, χ m * χ⁻¹ (u : ZMod q) = χ (u : ZMod q)⁻¹ * χ m := by
      intro χ
      rw [MulChar.inv_apply, Ring.inverse_unit, ← ZMod.inv_coe_unit, mul_comm]
    simp_rw [this]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit m]
    simp [u.isUnit]
  · have : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ b = 0 := fun χ => MulChar.map_nonunit _ hb
    simp [this, hb]

/-- **The expansion of `e(m/q)`**: `Σ_χ χ(m) τ(χ̄) = φ(q) e(m/q)` for `m` a unit, and `0` otherwise. -/
theorem sum_char_mul_gS (m : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ m * gS χ =
      if IsUnit m then (q.totient : ℂ) * ZMod.stdAddChar m else 0 := by
  by_cases hm : IsUnit m
  · rw [if_pos hm]
    simp only [gS, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ m * (star (χ b) * ZMod.stdAddChar b) =
        (if b = m then (q.totient : ℂ) else 0) * ZMod.stdAddChar b := by
      intro b
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, sum_char_mul_star]
      congr 1
      by_cases hbm : b = m
      · simp [hbm, hm]
      · simp [hbm]
    simp_rw [this]
    simp
  · rw [if_neg hm]
    simp [MulChar.map_nonunit _ hm]

theorem norm_stdAddChar (b : ZMod q) : ‖(ZMod.stdAddChar b : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Parseval for the Gauss sums**: `Σ_χ |τ(χ̄)|² = φ(q)²`. -/
theorem sum_sq_norm_gS : ∑ χ : DirichletCharacter ℂ q, ‖gS χ‖ ^ 2 = (q.totient : ℝ) ^ 2 := by
  have hc : ((∑ χ : DirichletCharacter ℂ q, ‖gS χ‖ ^ 2 : ℝ) : ℂ) = ((q.totient : ℝ) ^ 2 : ℝ) := by
    push_cast
    simp_rw [← Complex.ofReal_pow, ← mul_star_eq_norm_sq]
    have e1 : ∀ χ : DirichletCharacter ℂ q, gS χ * star (gS χ) =
        ∑ b : ZMod q, ∑ c : ZMod q, (ZMod.stdAddChar c * star (ZMod.stdAddChar b : ℂ)) *
          (χ b * star (χ c)) := by
      intro χ
      simp only [gS, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    have e1' : ∑ χ : DirichletCharacter ℂ q, gS χ * star (gS χ) =
        ∑ b : ZMod q, ∑ c : ZMod q, (ZMod.stdAddChar c * star (ZMod.stdAddChar b : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q, (χ b * star (χ c)) := by
      simp_rw [e1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    rw [e1']
    simp_rw [sum_char_mul_star]
    have e2 : ∀ b : ZMod q, ∑ c : ZMod q, (ZMod.stdAddChar c * star (ZMod.stdAddChar b : ℂ)) *
        (if IsUnit c ∧ c = b then (q.totient : ℂ) else 0) =
          if IsUnit b then (q.totient : ℂ) else 0 := by
      intro b
      rw [Finset.sum_eq_single b]
      · rw [mul_star_eq_norm_sq, norm_stdAddChar]; simp
      · intro c _ hcb; simp [hcb]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp_rw [e2]
    have e3 : ∑ b : ZMod q, (if IsUnit b then (q.totient : ℂ) else 0) =
        (q.totient : ℂ) * ∑ b : ZMod q, (1 : DirichletCharacter ℂ q) b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : IsUnit b
      · rw [if_pos hb, MulChar.one_apply hb, mul_one]
      · rw [if_neg hb, MulChar.map_nonunit _ hb, mul_zero]
    rw [e3, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    ring
  exact_mod_cast hc

/-- **Cauchy–Schwarz**: `Σ_χ |τ(χ̄)| ≤ φ(q)^{3/2}`. -/
theorem sum_norm_gS_le :
    ∑ χ : DirichletCharacter ℂ q, ‖gS χ‖ ≤ (q.totient : ℝ) * Real.sqrt q.totient := by
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
    (f := fun χ => ‖gS χ‖)
  rw [hcard, sum_sq_norm_gS] at hcs
  have h0 : 0 ≤ ∑ χ : DirichletCharacter ℂ q, ‖gS χ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hφ0 : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
  calc ∑ χ : DirichletCharacter ℂ q, ‖gS χ‖ = Real.sqrt ((∑ χ : DirichletCharacter ℂ q, ‖gS χ‖) ^ 2) :=
        (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt ((q.totient : ℝ) * (q.totient : ℝ) ^ 2) := Real.sqrt_le_sqrt hcs
    _ = (q.totient : ℝ) * Real.sqrt q.totient := by
        rw [show (q.totient : ℝ) * (q.totient : ℝ) ^ 2 = (q.totient : ℝ) ^ 2 * q.totient by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hφ0]

/-- **`τ(1) = μ(q)`**: the Gauss sum of the principal character is Ramanujan's sum at `1`. -/
theorem gS_one : gS (1 : DirichletCharacter ℂ q) = (ArithmeticFunction.moebius q : ℂ) := by
  have hq := NeZero.ne q
  have e : ∀ b : ZMod q, star ((1 : DirichletCharacter ℂ q) b) * ZMod.stdAddChar b =
      if IsUnit b then (ZMod.stdAddChar b : ℂ) else 0 := by
    intro b
    by_cases hb : IsUnit b
    · rw [if_pos hb, MulChar.one_apply hb, star_one, one_mul]
    · rw [if_neg hb, MulChar.map_nonunit _ hb, star_zero, zero_mul]
  rw [gS, Finset.sum_congr rfl fun b _ => e b, sum_zmod_eq_sum_Icc (fun b => if IsUnit b then
    (ZMod.stdAddChar b : ℂ) else 0), ← sum_coprime_roots q hq]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [ZMod.isUnit_iff_coprime, stdAddChar_natCast]

/-! ### GRH for `ψ(t, χ)`, de-smoothed -/

theorem log_sixteen_ge : 2 ≤ Real.log 16 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_gt_d9]

theorem log_ge_two {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x :=
  log_sixteen_ge.trans (Real.log_le_log (by norm_num) hx)

theorem sqrt_ge_four {x : ℝ} (hx : 16 ≤ x) : 4 ≤ Real.sqrt x := by
  rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hx

/-- `8 log x ≤ √x log² x` for `x ≥ 16`. -/
theorem eight_log_le {x : ℝ} (hx : 16 ≤ x) : 8 * Real.log x ≤ Real.sqrt x * Real.log x ^ 2 := by
  have h1 := log_ge_two hx
  have h2 := sqrt_ge_four hx
  have : 8 * Real.log x ≤ 4 * Real.log x * Real.log x := by nlinarith
  nlinarith

/-- `√m log² m ≤ √x log² x` for `1 ≤ m ≤ x`. -/
theorem sqrt_log_sq_mono {m x : ℝ} (hm : 1 ≤ m) (hmx : m ≤ x) :
    Real.sqrt m * Real.log m ^ 2 ≤ Real.sqrt x * Real.log x ^ 2 := by
  have hl0 : 0 ≤ Real.log m := Real.log_nonneg hm
  have hl : Real.log m ≤ Real.log x := Real.log_le_log (by linarith) hmx
  exact mul_le_mul (Real.sqrt_le_sqrt hmx) (pow_le_pow_left₀ hl0 hl 2) (by positivity) (Real.sqrt_nonneg _)

theorem norm_chiLam_le (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖RH.PrimesInAP.chiLam χ n‖ ≤ Λ n := by
  rw [RH.PrimesInAP.chiLam_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)

/-- The trivial bound: `Σ_{n ≤ m} Λ(n) ≤ m log x` for `m ≤ x`. -/
theorem sum_vonMangoldt_le {m x : ℕ} (hmx : m ≤ x) : ∑ n ∈ Finset.Icc 1 m, Λ n ≤ m * Real.log x := by
  have h : ∀ n ∈ Finset.Icc 1 m, Λ n ≤ Real.log x := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn.1) ?_)
    exact_mod_cast hn.2.trans hmx
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp

/-- **The Riesz difference minus `h ψ(m, χ)`** is the terms between `m` and `m + h`: at most `h² log(m + h)`. -/
theorem psi1Chi_sub_nat (χ : DirichletCharacter ℂ q) (m : ℕ) {h : ℝ} (hh : 0 ≤ h) (hm1 : 1 ≤ (m : ℝ) + h) :
    ‖RH.PrimesInAP.psi1Chi χ (m + h) - RH.PrimesInAP.psi1Chi χ m -
      (h : ℂ) * ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n‖ ≤ h * (h * Real.log (m + h)) := by
  set N := ⌊(m : ℝ) + h⌋₊ with hN
  have hmN : m ≤ N := Nat.le_floor (by simp; linarith)
  have hNr : (N : ℝ) ≤ m + h := Nat.floor_le (by positivity)
  have hsplit : ∑ n ∈ Finset.Icc 1 N, RH.PrimesInAP.chiLam χ n * (((m + h : ℝ) : ℂ) - n) =
      ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n * (((m + h : ℝ) : ℂ) - n) +
      ∑ n ∈ Finset.Icc (m + 1) N, RH.PrimesInAP.chiLam χ n * (((m + h : ℝ) : ℂ) - n) := by
    rw [← Finset.sum_union]
    · congr 1; ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hlow : ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n * (((m + h : ℝ) : ℂ) - n) =
      ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n * ((m : ℂ) - n) +
        (h : ℂ) * ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  have e : RH.PrimesInAP.psi1Chi χ (m + h) - RH.PrimesInAP.psi1Chi χ m -
      (h : ℂ) * ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n =
        ∑ n ∈ Finset.Icc (m + 1) N, RH.PrimesInAP.chiLam χ n * (((m + h : ℝ) : ℂ) - n) := by
    simp only [RH.PrimesInAP.psi1Chi, Nat.floor_natCast, ← hN]
    rw [hsplit, hlow]
    push_cast
    ring
  rw [e]
  have hterm : ∀ n ∈ Finset.Icc (m + 1) N,
      ‖RH.PrimesInAP.chiLam χ n * (((m + h : ℝ) : ℂ) - n)‖ ≤ h * Real.log (m + h) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.2
    rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    have hΛ : ‖RH.PrimesInAP.chiLam χ n‖ ≤ Real.log (m + h) :=
      (norm_chiLam_le χ n).trans (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by linarith) (by linarith)))
    have hlog0 : 0 ≤ Real.log (m + h) := Real.log_nonneg hm1
    calc ‖RH.PrimesInAP.chiLam χ n‖ * (m + h - n) ≤ Real.log (m + h) * h :=
          mul_le_mul hΛ (by linarith) (by linarith) hlog0
      _ = h * Real.log (m + h) := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show N + 1 - (m + 1) = N - m by omega,
    Nat.cast_sub hmN]
  have hlog0 : 0 ≤ Real.log (m + h) := Real.log_nonneg hm1
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **GRH for `ψ(t, χ)`, every `χ ≠ 1`, one constant for every modulus**: for `x ≥ 16` and `m ≤ x`,
`‖Σ_{n ≤ m} χ(n) Λ(n)‖ ≤ C (1 + log(q + 1))² √x log² x` (`riesz_error_chi` at `h = √m`). -/
theorem psiChi_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x m : ℕ, 16 ≤ x → m ≤ x →
      ‖∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n‖ ≤
        C * (1 + Real.log (q + 1)) ^ 2 * (Real.sqrt x * Real.log x ^ 2) := by
  obtain ⟨Cχ, hCχ, hE⟩ := RH.PrimesInAP.riesz_error_chi
  refine ⟨11 * Cχ + 2, by positivity, fun q _ χ hχ x m hx hm => ?_⟩
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hℓ0 : 0 ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg q : (0 : ℝ) ≤ q); linarith)
  set W := (1 + Real.log ((q : ℝ) + 1)) ^ 2 with hW
  have hW1 : 1 ≤ W := by rw [hW]; nlinarith
  have hX0 : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
  by_cases hm16 : 16 ≤ m
  · have hmr : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    have hm0 : (0 : ℝ) < m := by linarith
    obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt m := ⟨_, rfl⟩
    have hh0 : 0 < h := by rw [hh]; exact Real.sqrt_pos.mpr hm0
    have hh4 : 4 ≤ h := by rw [hh]; exact sqrt_ge_four hmr
    have hsq : h * h = m := by rw [hh]; exact Real.mul_self_sqrt hm0.le
    have hhm : h ≤ m / 4 := by nlinarith
    set L := Real.log m with hL
    have hL2 : 2 ≤ L := log_ge_two hmr
    have hy : (m : ℝ) + h ≤ 2 * m := by linarith
    have hsy : Real.sqrt (m + h) ≤ 2 * h := by
      calc Real.sqrt (m + h) ≤ Real.sqrt (4 * m) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * h := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), hh]
    have hly : Real.log (m + h) ≤ 2 * L := by
      rw [hL, ← Real.log_rpow hm0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hly0 : 0 ≤ Real.log (m + h) := Real.log_nonneg (by linarith)
    have hq : Real.sqrt h * ((m : ℝ) + h) ^ (3 / 4 : ℝ) ≤ 2 * m := by
      calc Real.sqrt h * ((m : ℝ) + h) ^ (3 / 4 : ℝ) ≤ Real.sqrt h * (2 * m) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hy (by norm_num)) (Real.sqrt_nonneg _)
        _ ≤ 2 * m := by rw [hh]; exact RH.NFExplicit.sqrt_sqrt_mul_le hm0
    have hP : h * Real.sqrt (m + h) * Real.log (m + h) ^ 2 ≤ h * (8 * (h * L ^ 2)) := by
      have h4 : Real.log (m + h) ^ 2 ≤ 4 * L ^ 2 := by
        calc Real.log (m + h) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hly0 hly 2
          _ = 4 * L ^ 2 := by ring
      calc h * Real.sqrt (m + h) * Real.log (m + h) ^ 2 ≤ h * (2 * h) * (4 * L ^ 2) := by gcongr
        _ = h * (8 * (h * L ^ 2)) := by ring
    have hLL : L ≤ L ^ 2 := by nlinarith
    have hmL : (m : ℝ) ≤ h * (h * L ^ 2) := by
      rw [← mul_assoc, hsq]; exact le_mul_of_one_le_right hm0.le (by nlinarith)
    have hone : (1 : ℝ) ≤ h * (h * L ^ 2) := by linarith
    have hE1 := hE q χ hχ m h (by linarith) hh0 (by linarith)
    have hE2 : ‖RH.PrimesInAP.psi1Chi χ (m + h) - RH.PrimesInAP.psi1Chi χ m‖ ≤
        h * (11 * Cχ * W * (h * L ^ 2)) := by
      refine hE1.trans ?_
      have : h * Real.sqrt (m + h) * Real.log (m + h) ^ 2 + Real.sqrt h * ((m : ℝ) + h) ^ (3 / 4 : ℝ) + 1 ≤
          h * (11 * (h * L ^ 2)) := by nlinarith
      calc Cχ * (1 + Real.log (q + 1)) ^ 2 *
            (h * Real.sqrt (m + h) * Real.log (m + h) ^ 2 + Real.sqrt h * ((m : ℝ) + h) ^ (3 / 4 : ℝ) + 1)
          ≤ Cχ * W * (h * (11 * (h * L ^ 2))) := by
            rw [← hW]; exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = h * (11 * Cχ * W * (h * L ^ 2)) := by ring
    have hT := psi1Chi_sub_nat χ m hh0.le (by linarith)
    have hT2 : h * (h * Real.log (m + h)) ≤ h * (2 * (h * L ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hh0.le
      calc h * Real.log (m + h) ≤ h * (2 * L) := mul_le_mul_of_nonneg_left hly hh0.le
        _ = 2 * (h * L) := by ring
        _ ≤ 2 * (h * L ^ 2) := by
            have := mul_le_mul_of_nonneg_left hLL hh0.le
            linarith
    set S := ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n with hS
    have hhS : h * ‖S‖ ≤ h * ((11 * Cχ * W + 2) * (h * L ^ 2)) := by
      have e1 : (h : ℂ) * S = (RH.PrimesInAP.psi1Chi χ (m + h) - RH.PrimesInAP.psi1Chi χ m) -
          (RH.PrimesInAP.psi1Chi χ (m + h) - RH.PrimesInAP.psi1Chi χ m - (h : ℂ) * S) := by ring
      have e2 : ‖(h : ℂ) * S‖ = h * ‖S‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
      rw [← e2, e1]
      refine (norm_sub_le _ _).trans ?_
      have : h * ((11 * Cχ * W + 2) * (h * L ^ 2)) = h * (11 * Cχ * W * (h * L ^ 2)) + h * (2 * (h * L ^ 2)) := by
        ring
      rw [this]
      exact add_le_add hE2 (hT.trans hT2)
    have hS1 : ‖S‖ ≤ (11 * Cχ * W + 2) * (h * L ^ 2) := le_of_mul_le_mul_left hhS hh0
    have hmono : h * L ^ 2 ≤ Real.sqrt x * Real.log x ^ 2 := by
      rw [hh, hL]; exact sqrt_log_sq_mono (by linarith) (by exact_mod_cast hm)
    calc ‖S‖ ≤ (11 * Cχ * W + 2) * (h * L ^ 2) := hS1
      _ ≤ (11 * Cχ * W + 2 * W) * (Real.sqrt x * Real.log x ^ 2) :=
          mul_le_mul (by nlinarith) hmono (by positivity) (by positivity)
      _ = (11 * Cχ + 2) * (1 + Real.log (q + 1)) ^ 2 * (Real.sqrt x * Real.log x ^ 2) := by rw [hW]; ring
  · push_neg at hm16
    have h1 : ‖∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.chiLam χ n‖ ≤ 16 * Real.log x := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => norm_chiLam_le χ n).trans ?_)
      refine (sum_vonMangoldt_le hm).trans ?_
      have : (m : ℝ) ≤ 16 := by exact_mod_cast hm16.le
      exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by linarith))
    have h2 := eight_log_le hxr
    calc _ ≤ 16 * Real.log x := h1
      _ ≤ 2 * (Real.sqrt x * Real.log x ^ 2) := by linarith
      _ ≤ (11 * Cχ + 2) * (1 + Real.log (q + 1)) ^ 2 * (Real.sqrt x * Real.log x ^ 2) := by
          rw [← hW]
          refine mul_le_mul_of_nonneg_right ?_ hX0
          nlinarith

/-- **RH for `ψ`**: `|Σ_{n ≤ m} (Λ(n) − 1)| ≤ C √x log² x` for `m ≤ x`, `x ≥ 16` (`psiAP_bound_uniform` at modulus 1). -/
theorem psi_sub_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x m : ℕ, 16 ≤ x → m ≤ x →
    |∑ n ∈ Finset.Icc 1 m, (Λ n - 1)| ≤ C * (Real.sqrt x * Real.log x ^ 2) := by
  obtain ⟨C, hC, hb⟩ := RH.PrimesInAP.psiAP_bound_uniform
  refine ⟨C * (1 + Real.log 2) ^ 2 + 3, by positivity, fun x m hx hm => ?_⟩
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hX0 : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
  have hsum : ∑ n ∈ Finset.Icc 1 m, (Λ n - 1) = ∑ n ∈ Finset.Icc 1 m, Λ n - m := by
    rw [Finset.sum_sub_distrib]; simp
  rw [hsum]
  by_cases hm16 : 16 ≤ m
  · have hmr : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    have h1 := hb 1 (1 : ZMod 1) isUnit_one m hmr
    have hres : ∀ n : ℕ, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1) n = Λ n :=
      fun n => Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) (fun n : ℕ => Λ n)
    have e : RH.PrimesInAP.psiAP (1 : ZMod 1) m = ∑ n ∈ Finset.Icc 1 m, Λ n := by
      simp only [RH.PrimesInAP.psiAP, RH.PrimesInAP.sumW, Nat.floor_natCast, hres]
    rw [e, Nat.totient_one, Nat.cast_one, div_one] at h1
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h1
    calc _ ≤ C * (1 + Real.log 2) ^ 2 * Real.sqrt m * Real.log m ^ 2 := h1
      _ = C * (1 + Real.log 2) ^ 2 * (Real.sqrt m * Real.log m ^ 2) := by ring
      _ ≤ C * (1 + Real.log 2) ^ 2 * (Real.sqrt x * Real.log x ^ 2) :=
          mul_le_mul_of_nonneg_left (sqrt_log_sq_mono (by linarith) (by exact_mod_cast hm)) (by positivity)
      _ ≤ _ := by nlinarith
  · push_neg at hm16
    have hΛ0 : 0 ≤ ∑ n ∈ Finset.Icc 1 m, Λ n := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hΛ := sum_vonMangoldt_le hm
    have hm' : (m : ℝ) ≤ 16 := by exact_mod_cast hm16.le
    have hlx := log_ge_two hxr
    have h8 := eight_log_le hxr
    have hml : (m : ℝ) * Real.log x ≤ 16 * Real.log x := mul_le_mul_of_nonneg_right hm' (by linarith)
    have hX3 : 3 * (Real.sqrt x * Real.log x ^ 2) ≤ (C * (1 + Real.log 2) ^ 2 + 3) * (Real.sqrt x * Real.log x ^ 2) := by
      have : 0 ≤ C * (1 + Real.log 2) ^ 2 * (Real.sqrt x * Real.log x ^ 2) := by positivity
      linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]
    constructor <;> linarith

/-! ### The bright fringe -/

theorem isUnit_of_isCoprime {a : ℤ} (hcop : IsCoprime a (q : ℤ)) : IsUnit (a : ZMod q) := by
  obtain ⟨u, v, huv⟩ := hcop
  have h := congrArg (Int.cast : ℤ → ZMod q) huv
  push_cast at h
  rw [ZMod.natCast_self, mul_zero, add_zero] at h
  exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact h)

theorem ee_fringe (a : ℤ) (β : ℝ) (n : ℕ) :
    ee (n * ((a : ℝ) / q + β)) = ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) * ee (n * β) := by
  rw [mul_add, ee_add]
  congr 1
  have h := ZMod.stdAddChar_coe (N := q) ((n : ℤ) * a)
  push_cast at h
  rw [h, ee]
  congr 1
  push_cast
  ring

/-- The term of the expansion: `Λ(n) e(na/q) = Λ_{bad}(n) e(na/q) + φ(q)⁻¹ Σ_χ χ(a) τ(χ̄) χ(n) Λ(n)`. -/
theorem term_expand {a : ZMod q} (ha : IsUnit a) (n : ℕ) :
    (Λ n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * a) =
      (RH.PrimesInAP.badW q n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * a) +
        ∑ χ : DirichletCharacter ℂ q, ((q.totient : ℂ))⁻¹ * (χ a * gS χ) * RH.PrimesInAP.chiLam χ n := by
  have hφ : ((q.totient : ℂ)) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hsum : ∑ χ : DirichletCharacter ℂ q, ((q.totient : ℂ))⁻¹ * (χ a * gS χ) * RH.PrimesInAP.chiLam χ n =
      ((q.totient : ℂ))⁻¹ * (∑ χ : DirichletCharacter ℂ q, χ ((n : ZMod q) * a) * gS χ) * (Λ n : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [RH.PrimesInAP.chiLam_apply, map_mul]
    ring
  rw [hsum, sum_char_mul_gS]
  unfold RH.PrimesInAP.badW
  by_cases hn : IsUnit (n : ZMod q)
  · rw [if_pos hn, if_pos (hn.mul ha), inv_mul_cancel_left₀ hφ]
    push_cast
    ring
  · have hna : ¬ IsUnit ((n : ZMod q) * a) := fun h => hn (isUnit_of_mul_isUnit_left h)
    rw [if_neg hn, if_neg hna]
    ring

/-- `χ₀(n) Λ(n) = Λ(n) − Λ_{bad}(n)`. -/
theorem chiLam_one (n : ℕ) :
    RH.PrimesInAP.chiLam (1 : DirichletCharacter ℂ q) n = ((Λ n - RH.PrimesInAP.badW q n : ℝ) : ℂ) := by
  rw [RH.PrimesInAP.chiLam_apply]
  unfold RH.PrimesInAP.badW
  by_cases hu : IsUnit (n : ZMod q)
  · rw [MulChar.one_apply hu, if_pos hu]; push_cast; ring
  · rw [MulChar.map_nonunit _ hu, if_neg hu]; push_cast; ring

/-- The bad prime powers up to `m ≤ x`: at most `2 log(q + 1) log x`. -/
theorem sum_badW_le {m x : ℕ} (hmx : m ≤ x) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.badW q n ≤ 2 * Real.log ((q : ℝ) + 1) * Real.log x := by
  have hℓ0 : 0 ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg q : (0 : ℝ) ≤ q); linarith)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp; positivity
  · have h := RH.PrimesInAP.sumW_bad_le (Q := q) (y := (m : ℝ)) (by exact_mod_cast hpos)
    simp only [RH.PrimesInAP.sumW, Nat.floor_natCast] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hpos) ?_) (by positivity))
    exact_mod_cast hmx

theorem badW_nonneg' (n : ℕ) : 0 ≤ RH.PrimesInAP.badW q n := RH.PrimesInAP.badW_nonneg n

/-- `1 + log(q + 1) ≤ 3 log x` and `log(q + 1) ≤ 2 log x` for `q ≤ x`, `x ≥ 16`. -/
theorem log_q_le {x : ℕ} (hx : 16 ≤ x) (hqx : q ≤ x) :
    Real.log ((q : ℝ) + 1) ≤ 2 * Real.log x ∧ 1 + Real.log ((q : ℝ) + 1) ≤ 3 * Real.log x := by
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hL := log_ge_two hxr
  have h1 : Real.log ((q : ℝ) + 1) ≤ 2 * Real.log x := by
    rw [← Real.log_rpow (by linarith), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine Real.log_le_log (by positivity) ?_
    have : (q : ℝ) ≤ x := by exact_mod_cast hqx
    nlinarith
  exact ⟨h1, by linarith⟩

end BrightFringes

open BrightFringes in
/-- **The bright fringe**: near `a/q`, `(a, q) = 1`, `q ≤ x`, the prime wave is `μ(q)/φ(q)` times the flat wave, up to
`C √(qx) log⁴ x (1 + |β| x)`, one constant for every `x`, `q`, `a`, `β`. From the tree's GRH for every character mod `q`
(`psiChi_bound`), RH for `ψ` (`psi_sub_bound`), the Gauss sums' Parseval (`sum_norm_gS_le`) and `τ(1) = μ(q)` (`gS_one`). -/
theorem bright_fringe : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x q : ℕ) (a : ℤ) (β : ℝ), 16 ≤ x → 1 ≤ q → q ≤ x → IsCoprime a (q : ℤ) →
    ‖primeWave x (a / q + β) - ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * flatWave x β‖ ≤
      C * Real.sqrt (q * x) * Real.log x ^ 4 * (1 + |β| * x) := by
  obtain ⟨Cχ, hCχ, hχb⟩ := psiChi_bound
  obtain ⟨Cψ, hCψ, hψb⟩ := psi_sub_bound
  refine ⟨7 * (9 * Cχ + Cψ + 8), by positivity, fun x q a β hx hq1 hqx hcop => ?_⟩
  haveI : NeZero q := ⟨by omega⟩
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : 1 ≤ x := by omega
  set L := Real.log x with hL
  have hL2 : 2 ≤ L := log_ge_two hxr
  obtain ⟨hlq, hlq3⟩ := log_q_le hx hqx
  rw [← hL] at hlq hlq3
  have hℓ0 : 0 ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg q : (0 : ℝ) ≤ q); linarith)
  set W := (1 + Real.log ((q : ℝ) + 1)) ^ 2 with hW
  have hW9 : W ≤ 9 * L ^ 2 := by
    rw [hW]
    calc (1 + Real.log ((q : ℝ) + 1)) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ (by linarith) hlq3 2
      _ = 9 * L ^ 2 := by ring
  set r := Real.sqrt x with hr
  have hr1 : 1 ≤ r := by have := sqrt_ge_four hxr; linarith
  set s := Real.sqrt q with hs
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq1)
  set K' := 1 + |β| * x with hK'
  have hK'1 : 1 ≤ K' := by
    rw [hK']
    have : 0 ≤ |β| * x := by positivity
    linarith
  set K := 1 + 2 * Real.pi * |β| * x with hK
  have hK7 : K ≤ 7 * K' := by
    rw [hK, hK']
    have h0 : 0 ≤ |β| * x := by positivity
    have hπ : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    have h1 := mul_le_mul_of_nonneg_right hπ h0
    calc 1 + 2 * Real.pi * |β| * x = 1 + 2 * Real.pi * (|β| * x) := by ring
      _ ≤ 1 + 7 * (|β| * x) := by linarith
      _ ≤ 7 * (1 + |β| * x) := by linarith
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set X := s * r * L ^ 4 * K' with hX
  have hX0 : 0 ≤ X := by positivity
  have hbase : r * L ^ 2 ≤ s * r * L ^ 4 := by
    have h1 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : r * L ^ 2 ≤ r * L ^ 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : r * L ^ 4 ≤ s * (r * L ^ 4) := le_mul_of_one_le_left (by positivity) hs1
    calc r * L ^ 2 ≤ s * (r * L ^ 4) := h2.trans h3
      _ = s * r * L ^ 4 := by ring
  have hL2X : L ^ 2 ≤ X := by
    have h1 : L ^ 2 ≤ r * L ^ 2 := le_mul_of_one_le_left (by positivity) hr1
    have h3 : s * r * L ^ 4 ≤ X := by
      rw [hX]; exact le_mul_of_one_le_right (by positivity) hK'1
    linarith
  have hrLK : r * L ^ 2 * K ≤ 7 * X := by
    calc r * L ^ 2 * K ≤ (s * r * L ^ 4) * (7 * K') :=
          mul_le_mul hbase hK7 hK0 (by positivity)
      _ = 7 * X := by rw [hX]; ring
  -- the expansion of the wave
  have ha : IsUnit (a : ZMod q) := isUnit_of_isCoprime hcop
  set φc : ℂ := (q.totient : ℂ) with hφc
  set w : ℕ → ℂ := fun n => ee (n * β) with hw
  have hw1 : ∀ n, ‖w n‖ = 1 := fun n => norm_ee _
  set B := ∑ n ∈ Finset.Icc 1 x,
    (RH.PrimesInAP.badW q n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) * w n with hB
  set Sχ : DirichletCharacter ℂ q → ℂ := fun χ => ∑ n ∈ Finset.Icc 1 x, RH.PrimesInAP.chiLam χ n * w n
    with hSχ
  set F : DirichletCharacter ℂ q → ℂ := fun χ => φc⁻¹ * (χ (a : ZMod q) * gS χ) * Sχ χ with hF
  have hexp : primeWave x (a / q + β) = B + ∑ χ : DirichletCharacter ℂ q, F χ := by
    have h1 : ∀ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * ee (n * ((a : ℝ) / q + β)) =
        (RH.PrimesInAP.badW q n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) * w n +
          ∑ χ : DirichletCharacter ℂ q, φc⁻¹ * (χ (a : ZMod q) * gS χ) * (RH.PrimesInAP.chiLam χ n * w n) := by
      intro n _
      rw [ee_fringe, ← mul_assoc, term_expand ha n, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    rw [primeWave, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [hF, hSχ, Finset.mul_sum]
  -- split off the principal character
  have hsplit : ∑ χ : DirichletCharacter ℂ q, F χ =
      F 1 + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), F χ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm
  set μq : ℂ := (ArithmeticFunction.moebius q : ℂ) with hμq
  have hF1 : F 1 = μq / φc * Sχ 1 := by
    rw [hF]
    simp only
    rw [MulChar.one_apply ha, one_mul, gS_one]
    ring
  have hT : flatWave x β = ∑ n ∈ Finset.Icc 1 x, 1 * w n := by
    rw [flatWave]; simp [hw]
  have hS1T : Sχ 1 - flatWave x β =
      ∑ n ∈ Finset.Icc 1 x, (RH.PrimesInAP.chiLam (1 : DirichletCharacter ℂ q) n - 1) * w n := by
    rw [hT, hSχ]
    simp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hdecomp : primeWave x (a / q + β) - μq / φc * flatWave x β =
      B + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), F χ + μq / φc * (Sχ 1 - flatWave x β) := by
    rw [hexp, hsplit, hF1]; ring
  -- the bad prime powers
  have hBb : ‖B‖ ≤ 4 * X := by
    have h1 : ‖B‖ ≤ ∑ n ∈ Finset.Icc 1 x, RH.PrimesInAP.badW q n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, norm_mul, hw1, norm_stdAddChar, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (badW_nonneg' n)]
      simp
    have h2 := sum_badW_le (q := q) le_rfl hx1
    have h3 : 2 * Real.log ((q : ℝ) + 1) * L ≤ 4 * L ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlq (by linarith : (0 : ℝ) ≤ L)
      nlinarith
    linarith
  -- the characters `χ ≠ 1`
  have hSχb : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖Sχ χ‖ ≤ Cχ * W * (r * L ^ 2) * K := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
    exact abel_ee _ x β _ fun m hm => by
      have := hχb q χ hχ1 x m hx hm
      rw [← hW] at this
      calc _ ≤ Cχ * W * (Real.sqrt x * Real.log x ^ 2) := this
        _ = Cχ * W * (r * L ^ 2) := by rw [hr, hL]
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ0 : (0 : ℝ) < q.totient := by linarith
  have hφs : Real.sqrt q.totient ≤ s := by
    rw [hs]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
  have hEb : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), F χ‖ ≤ 63 * Cχ * X := by
    set M := Cχ * W * (r * L ^ 2) * K with hM
    have hM0 : 0 ≤ M := by
      rw [hM]; exact mul_nonneg (by positivity) hK0
    have h1 : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), F χ‖ ≤
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ((q.totient : ℝ))⁻¹ * ‖gS χ‖ * M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
      rw [hF]
      simp only
      rw [norm_mul, norm_mul, norm_mul, norm_inv, hφc, Complex.norm_natCast]
      have hχa : ‖χ (a : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have := hSχb χ hχ
      calc ((q.totient : ℝ))⁻¹ * (‖χ (a : ZMod q)‖ * ‖gS χ‖) * ‖Sχ χ‖
          ≤ ((q.totient : ℝ))⁻¹ * (1 * ‖gS χ‖) * M := by gcongr
        _ = ((q.totient : ℝ))⁻¹ * ‖gS χ‖ * M := by ring
    have h2 : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ((q.totient : ℝ))⁻¹ * ‖gS χ‖ * M ≤
        ((q.totient : ℝ))⁻¹ * (∑ χ : DirichletCharacter ℂ q, ‖gS χ‖) * M := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hM0
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _
    have h3 : ((q.totient : ℝ))⁻¹ * (∑ χ : DirichletCharacter ℂ q, ‖gS χ‖) ≤ s := by
      calc ((q.totient : ℝ))⁻¹ * (∑ χ : DirichletCharacter ℂ q, ‖gS χ‖)
          ≤ ((q.totient : ℝ))⁻¹ * ((q.totient : ℝ) * Real.sqrt q.totient) :=
            mul_le_mul_of_nonneg_left sum_norm_gS_le (by positivity)
        _ = Real.sqrt q.totient := by field_simp
        _ ≤ s := hφs
    have h4 : M ≤ 63 * Cχ * (r * L ^ 4 * K') := by
      rw [hM]
      calc Cχ * W * (r * L ^ 2) * K ≤ Cχ * (9 * L ^ 2) * (r * L ^ 2) * (7 * K') := by gcongr
        _ = 63 * Cχ * (r * L ^ 4 * K') := by ring
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ s * M := mul_le_mul_of_nonneg_right h3 hM0
      _ ≤ s * (63 * Cχ * (r * L ^ 4 * K')) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 63 * Cχ * X := by rw [hX]; ring
  -- the principal character
  have hPb : ‖μq / φc * (Sχ 1 - flatWave x β)‖ ≤ 7 * (Cψ + 4) * X := by
    have hμφ : ‖μq / φc‖ ≤ 1 := by
      rw [norm_div, hμq, hφc, Complex.norm_natCast, Complex.norm_intCast]
      rw [div_le_one hφ0]
      have := ArithmeticFunction.abs_moebius_le_one (n := q)
      have h' : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
      linarith
    have hpart : ∀ m ≤ x, ‖∑ n ∈ Finset.Icc 1 m, (RH.PrimesInAP.chiLam (1 : DirichletCharacter ℂ q) n - 1)‖ ≤
        (Cψ + 4) * (r * L ^ 2) := by
      intro m hm
      have e : ∑ n ∈ Finset.Icc 1 m, (RH.PrimesInAP.chiLam (1 : DirichletCharacter ℂ q) n - 1) =
          ((∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt n - 1) - ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.badW q n : ℝ) : ℂ) := by
        push_cast
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [chiLam_one]; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hψb x m hx hm
      have h2 := sum_badW_le (q := q) hm hx1
      have h3 : 0 ≤ ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.badW q n :=
        Finset.sum_nonneg fun n _ => badW_nonneg' n
      have h4 : 2 * Real.log ((q : ℝ) + 1) * L ≤ 4 * (r * L ^ 2) := by
        have h5 := mul_le_mul_of_nonneg_right hlq (by linarith : (0 : ℝ) ≤ L)
        have h6 : L ^ 2 ≤ r * L ^ 2 := le_mul_of_one_le_left (by positivity) hr1
        nlinarith
      rw [← hr, ← hL] at h1
      calc |∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt n - 1) - ∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.badW q n|
          ≤ |∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt n - 1)| + |∑ n ∈ Finset.Icc 1 m, RH.PrimesInAP.badW q n| := abs_sub _ _
        _ ≤ Cψ * (r * L ^ 2) + 4 * (r * L ^ 2) := by
            rw [abs_of_nonneg h3]; linarith
        _ = (Cψ + 4) * (r * L ^ 2) := by ring
    have hab := abel_ee _ x β _ hpart
    rw [hS1T, norm_mul]
    calc ‖μq / φc‖ * ‖∑ n ∈ Finset.Icc 1 x,
          (RH.PrimesInAP.chiLam (1 : DirichletCharacter ℂ q) n - 1) * ee (n * β)‖
        ≤ 1 * ((Cψ + 4) * (r * L ^ 2) * K) := mul_le_mul hμφ hab (norm_nonneg _) zero_le_one
      _ = (Cψ + 4) * (r * L ^ 2 * K) := by ring
      _ ≤ (Cψ + 4) * (7 * X) := mul_le_mul_of_nonneg_left hrLK (by positivity)
      _ = 7 * (Cψ + 4) * X := by ring
  -- together
  have hsqrt : Real.sqrt ((q : ℝ) * x) = s * r := by rw [hs, hr, Real.sqrt_mul (Nat.cast_nonneg q)]
  rw [hdecomp, hsqrt]
  calc ‖B + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), F χ + μq / φc * (Sχ 1 - flatWave x β)‖
      ≤ ‖B‖ + ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), F χ‖ +
          ‖μq / φc * (Sχ 1 - flatWave x β)‖ := norm_add₃_le
    _ ≤ 4 * X + 63 * Cχ * X + 7 * (Cψ + 4) * X := by linarith
    _ = (63 * Cχ + 7 * Cψ + 32) * X := by ring
    _ ≤ (63 * Cχ + 7 * Cψ + 56) * X := mul_le_mul_of_nonneg_right (by linarith) hX0
    _ = 7 * (9 * Cχ + Cψ + 8) * X := by ring
    _ = 7 * (9 * Cχ + Cψ + 8) * (s * r) * L ^ 4 * K' := by rw [hX]; ring

namespace BrightFringes

/-! ### `n ≤ 2 φ(n)²` -/

/-- `∏_{p ∈ P} p ≤ c_P (∏_{p ∈ P} (p − 1))²`, `c_P = 2` if `2 ∈ P`, else `1`, for a finite set `P` of primes. -/
theorem prod_primes_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (p : ℝ)) ≤ (if 2 ∈ P then 2 else 1) * (∏ p ∈ P, ((p : ℝ) - 1)) ^ 2 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp := hP p (Finset.mem_insert_self p P)
    have ih' := ih (fun r hr => hP r (Finset.mem_insert_of_mem hr))
    rw [Finset.prod_insert hpP, Finset.prod_insert hpP]
    have hA : 0 ≤ ∏ r ∈ P, (r : ℝ) := Finset.prod_nonneg fun r _ => Nat.cast_nonneg r
    have hc0 : (0 : ℝ) ≤ (if 2 ∈ P then 2 else 1) := by split_ifs <;> norm_num
    by_cases h2 : p = 2
    · subst h2
      have h2P : (2 : ℕ) ∉ P := hpP
      rw [if_neg h2P] at ih'
      rw [if_pos (Finset.mem_insert_self 2 P)]
      push_cast
      nlinarith
    · have h3 : (3 : ℝ) ≤ p := by
        have := hp.two_le
        have : 3 ≤ p := by omega
        exact_mod_cast this
      have hmem : (2 ∈ insert p P) ↔ 2 ∈ P := by
        rw [Finset.mem_insert]; constructor
        · rintro (h | h)
          · exact absurd h.symm h2
          · exact h
        · exact Or.inr
      have hite : (if 2 ∈ insert p P then (2 : ℝ) else 1) = if 2 ∈ P then 2 else 1 := by
        by_cases h : 2 ∈ P
        · rw [if_pos (hmem.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hmem.mp h')), if_neg h]
      rw [hite]
      set c : ℝ := if 2 ∈ P then 2 else 1
      set B := ∏ r ∈ P, ((r : ℝ) - 1)
      have hpp : (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      calc (p : ℝ) * ∏ r ∈ P, (r : ℝ) ≤ p * (c * B ^ 2) := mul_le_mul_of_nonneg_left ih' (by linarith)
        _ ≤ ((p : ℝ) - 1) ^ 2 * (c * B ^ 2) := mul_le_mul_of_nonneg_right hpp (by positivity)
        _ = c * (((p : ℝ) - 1) * B) ^ 2 := by ring

/-- **`n ≤ 2 φ(n)²`** for every `n ≥ 1`. -/
theorem two_totient_sq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
  have hP : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set A := ∏ p ∈ n.primeFactors, (p : ℝ) with hA
  set B := ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) with hB
  have hAB : A ≤ 2 * B ^ 2 := by
    have h := prod_primes_le n.primeFactors hP
    have hc : (if 2 ∈ n.primeFactors then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
    calc A ≤ (if 2 ∈ n.primeFactors then (2 : ℝ) else 1) * B ^ 2 := h
      _ ≤ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg B)
  have hA0 : 0 < A := Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).pos
  have hAn : A ≤ n := by
    have h := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    have h' : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ n := by exact_mod_cast h
    push_cast at h'
    rw [hA]; exact h'
  have he : (n.totient : ℝ) * A = n * B := by
    have h := Nat.totient_mul_prod_primeFactors n
    have h' : ((n.totient * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) = ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [hA, hB]
    rw [h']
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (hP p hp).one_le, Nat.cast_one]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `2 φ² A² = 2 n² B² ≥ n A²`
  have h1 : (n : ℝ) * A ^ 2 ≤ 2 * (n.totient : ℝ) ^ 2 * A ^ 2 := by
    have e : 2 * (n.totient : ℝ) ^ 2 * A ^ 2 = (n : ℝ) * (n * (2 * B ^ 2)) := by
      have h2 : ((n.totient : ℝ) * A) ^ 2 = ((n : ℝ) * B) ^ 2 := by rw [he]
      calc 2 * (n.totient : ℝ) ^ 2 * A ^ 2 = 2 * ((n.totient : ℝ) * A) ^ 2 := by ring
        _ = 2 * ((n : ℝ) * B) ^ 2 := by rw [h2]
        _ = (n : ℝ) * (n * (2 * B ^ 2)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hn0.le
    calc A ^ 2 = A * A := by ring
      _ ≤ n * (2 * B ^ 2) := mul_le_mul hAn hAB hA0.le hn0.le
  have hA2 : 0 < A ^ 2 := by positivity
  exact le_of_mul_le_mul_right h1 hA2

end BrightFringes

open BrightFringes in
/-- **The faint background**: off the bright fringes the prime wave is at most `C x^{7/8} log⁴ x`. Dirichlet's approximation
at `N = ⌊x/Q⌋` puts `α` within `1/(q(N + 1))` of a reduced `a/q`, `q ≤ N`; off the fringes `q > Q = ⌊x^{1/4}⌋`, and
`bright_fringe` with `|β| x ≤ 1`, `√(qx) ≤ 2 x^{7/8}` and `x/φ(q) ≤ 2 x^{7/8}` (`two_totient_sq`) gives the bound. -/
theorem faint_background : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ) (α : ℝ), 16 ≤ x → ¬ IsBright x α →
    ‖primeWave x α‖ ≤ C * (x : ℝ) ^ (7 / 8 : ℝ) * Real.log x ^ 4 := by
  obtain ⟨C, hC, hbf⟩ := bright_fringe
  refine ⟨4 * C + 2, by positivity, fun x α hx hnb => ?_⟩
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  set y : ℝ := (x : ℝ) ^ (1 / 8 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hypow : ∀ k : ℕ, y ^ k = (x : ℝ) ^ ((k : ℝ) / 8) := by
    intro k
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1; ring
  have hy8 : y ^ 8 = x := by rw [hypow]; norm_num
  have hy2 : y ^ 2 = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [hypow]; norm_num
  have hy7 : y ^ 7 = (x : ℝ) ^ (7 / 8 : ℝ) := by rw [hypow]; norm_num
  have hy22 : 2 ≤ y ^ 2 := by
    have : (2 : ℝ) ^ 4 ≤ (y ^ 2) ^ 4 := by
      rw [← pow_mul]; norm_num; rw [hy8]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  have hy1 : 1 ≤ y := by
    have : (1 : ℝ) ^ 2 ≤ y ^ 2 := by linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hy0.le this
  set L := Real.log x with hL
  have hL1 : 1 ≤ L := by linarith [log_ge_two hxr]
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  -- the clocks read, `Q = ⌊y²⌋`
  set Q := arcQ x with hQ
  have hQdef : Q = ⌊y ^ 2⌋₊ := by rw [hQ, arcQ, hy2]
  have hQle : (Q : ℝ) ≤ y ^ 2 := by rw [hQdef]; exact Nat.floor_le (by positivity)
  have hQgt : y ^ 2 < Q + 1 := by rw [hQdef]; exact Nat.lt_floor_add_one _
  have hQhalf : y ^ 2 / 2 ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ Q := by linarith
    exact_mod_cast this
  have hQx : Q ≤ x := by
    have h6 : y ^ 2 ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
    have : (Q : ℝ) ≤ x := by linarith
    exact_mod_cast this
  -- Dirichlet's approximation at `N = ⌊x/Q⌋`
  set N := x / Q with hN
  have hN1 : 1 ≤ N := Nat.div_pos hQx (by omega)
  have hNQ : N * Q ≤ x := Nat.div_mul_le_self x Q
  have hxlt : x < Q * (N + 1) := Nat.lt_mul_div_succ x (by omega)
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α (n := N) (by omega)
  obtain ⟨g, j', k', hg0, hgcd, hj, hk⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right j hk0.ne')
  have hk'0 : 0 < k' := by
    rw [hk] at hk0
    exact pos_of_mul_pos_left hk0 (by exact_mod_cast hg0.le)
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ, k' = q' := ⟨k'.toNat, (Int.toNat_of_nonneg hk'0.le).symm⟩
  subst hq'
  have hq'1 : 1 ≤ q' := by exact_mod_cast hk'0
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have hq'N : q' ≤ N := by
    have h1 : (q' : ℤ) ≤ k := by
      rw [hk]; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hg0)
    have : (q' : ℤ) ≤ N := h1.trans hkN
    exact_mod_cast this
  have hq'x : q' ≤ x := hq'N.trans (Nat.div_le_self x Q)
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast hq'1
  have hNr : (0 : ℝ) < N + 1 := by positivity
  -- the reduced approximation
  have happ : |(q' : ℝ) * α - j'| ≤ 1 / (N + 1) := by
    have e : (k : ℝ) * α - j = g * ((q' : ℝ) * α - j') := by
      rw [hj, hk]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < g)] at hjk
    have h0 : 0 ≤ |(q' : ℝ) * α - j'| := abs_nonneg _
    calc |(q' : ℝ) * α - j'| = 1 * |(q' : ℝ) * α - j'| := (one_mul _).symm
      _ ≤ g * |(q' : ℝ) * α - j'| := mul_le_mul_of_nonneg_right hgr h0
      _ ≤ 1 / (N + 1) := hjk
  have happrox : |α - j' / q'| ≤ 1 / (q' * (N + 1)) := by
    have e : α - j' / q' = ((q' : ℝ) * α - j') / q' := by field_simp
    rw [e, abs_div, abs_of_pos hq'0, div_le_iff₀ hq'0]
    calc |(q' : ℝ) * α - j'| ≤ 1 / (N + 1) := happ
      _ = 1 / (q' * (N + 1)) * q' := by field_simp
  have hxQN : (x : ℝ) ≤ Q * (N + 1) := by exact_mod_cast hxlt.le
  -- off the fringes, `q' > Q`
  have hQq : Q < q' := by
    by_contra hle
    push_neg at hle
    apply hnb
    refine ⟨q', j', hq'1, hle, ?_⟩
    have hcast : ((j' : ℤ) : ℝ) / ((q' : ℕ) : ℝ) = (j' : ℝ) / (q' : ℝ) := rfl
    refine happrox.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * ((q' : ℝ) * x) = q' * x := one_mul _
      _ ≤ q' * (Q * (N + 1)) := mul_le_mul_of_nonneg_left hxQN (by positivity)
      _ = Q * (q' * (N + 1)) := by ring
  set β := α - j' / q' with hβ
  have hα : α = (j' : ℝ) / (q' : ℝ) + β := by rw [hβ]; ring
  have hcop : IsCoprime j' ((q' : ℕ) : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hb := hbf x q' j' β hx hq'1 hq'x hcop
  rw [← hα] at hb
  -- `|β| x ≤ 1`
  have hβx : |β| * x ≤ 1 := by
    have hQq' : (Q : ℝ) + 1 ≤ q' := by exact_mod_cast hQq
    calc |β| * x ≤ 1 / (q' * (N + 1)) * (Q * (N + 1)) :=
          mul_le_mul happrox hxQN (by positivity) (by positivity)
      _ = Q / q' := by field_simp
      _ ≤ 1 := by rw [div_le_one hq'0]; linarith
  -- the flat wave and `1/φ(q')`
  have hT : ‖flatWave x β‖ ≤ x := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_ee, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  have hφ1 : (1 : ℝ) ≤ q'.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ0 : (0 : ℝ) < q'.totient := by linarith
  have hyq' : y ^ 2 ≤ q' := by
    have : (Q : ℝ) + 1 ≤ q' := by exact_mod_cast hQq
    linarith
  have hyφ : y ≤ 2 * q'.totient := by
    have h := two_totient_sq hq'1
    have : y ^ 2 ≤ (2 * (q'.totient : ℝ)) ^ 2 := by
      have e : (2 * (q'.totient : ℝ)) ^ 2 = 4 * (q'.totient : ℝ) ^ 2 := by ring
      have : 0 ≤ (q'.totient : ℝ) ^ 2 := sq_nonneg _
      rw [e]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  have hmain : ‖((ArithmeticFunction.moebius q' : ℂ) / (q'.totient : ℂ)) * flatWave x β‖ ≤ 2 * y ^ 7 := by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_intCast]
    have hμ : |((ArithmeticFunction.moebius q' : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q')
    calc |((ArithmeticFunction.moebius q' : ℤ) : ℝ)| / (q'.totient : ℝ) * ‖flatWave x β‖
        ≤ 1 / (q'.totient : ℝ) * x := by
          gcongr
      _ = y ^ 8 / q'.totient := by rw [hy8]; ring
      _ ≤ 2 * y ^ 7 := by
          rw [div_le_iff₀ hφ0]
          have : y ^ 8 = y * y ^ 7 := by ring
          rw [this]
          calc y * y ^ 7 ≤ (2 * q'.totient) * y ^ 7 := mul_le_mul_of_nonneg_right hyφ (by positivity)
            _ = 2 * y ^ 7 * q'.totient := by ring
  -- `√(q' x) ≤ 2 y⁷`
  have hsq : Real.sqrt (q' * x) ≤ 2 * y ^ 7 := by
    have h1 : (q' : ℝ) * Q ≤ x := by
      have : q' * Q ≤ x := (Nat.mul_le_mul_right Q hq'N).trans hNQ
      exact_mod_cast this
    have h2 : (q' : ℝ) * y ^ 2 ≤ 2 * y ^ 8 := by
      calc (q' : ℝ) * y ^ 2 ≤ q' * (2 * Q) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ = 2 * (q' * Q) := by ring
        _ ≤ 2 * x := by linarith
        _ = 2 * y ^ 8 := by rw [hy8]
    have h3 : (q' : ℝ) ≤ 2 * y ^ 6 := by
      have : (q' : ℝ) * y ^ 2 ≤ (2 * y ^ 6) * y ^ 2 := by
        calc (q' : ℝ) * y ^ 2 ≤ 2 * y ^ 8 := h2
          _ = (2 * y ^ 6) * y ^ 2 := by ring
      exact le_of_mul_le_mul_right this (by positivity)
    have h4 : (q' : ℝ) * x ≤ (2 * y ^ 7) ^ 2 := by
      rw [← hy8]
      calc (q' : ℝ) * y ^ 8 ≤ 2 * y ^ 6 * y ^ 8 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 2 * y ^ 14 := by ring
        _ ≤ (2 * y ^ 7) ^ 2 := by
            have : 0 < y ^ 14 := pow_pos hy0 14
            have e : (2 * y ^ 7) ^ 2 = 4 * y ^ 14 := by ring
            rw [e]; linarith
    calc Real.sqrt (q' * x) ≤ Real.sqrt ((2 * y ^ 7) ^ 2) := Real.sqrt_le_sqrt h4
      _ = 2 * y ^ 7 := Real.sqrt_sq (by positivity)
  -- together
  rw [← hy7]
  have hfr : C * Real.sqrt (q' * x) * L ^ 4 * (1 + |β| * x) ≤ C * (2 * y ^ 7) * L ^ 4 * 2 := by
    gcongr
    linarith
  have hy7L : 2 * y ^ 7 ≤ 2 * y ^ 7 * L ^ 4 := le_mul_of_one_le_right (by positivity) hL4
  set M := ((ArithmeticFunction.moebius q' : ℂ) / (q'.totient : ℂ)) * flatWave x β with hM
  calc ‖primeWave x α‖ = ‖(primeWave x α - M) + M‖ := by rw [sub_add_cancel]
    _ ≤ ‖primeWave x α - M‖ + ‖M‖ := norm_add_le _ _
    _ ≤ C * (2 * y ^ 7) * L ^ 4 * 2 + 2 * y ^ 7 := add_le_add (hb.trans hfr) hmain
    _ ≤ C * (2 * y ^ 7) * L ^ 4 * 2 + 2 * y ^ 7 * L ^ 4 := by linarith
    _ = (4 * C + 2) * y ^ 7 * L ^ 4 := by ring

#print axioms bright_fringe
#print axioms faint_background

end RH.AlmostEveryGap
