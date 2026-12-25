import Vendor.Whole.Dec25.CongruentNumbers.TunnellCounts

/-!
# Tunnell's weight-`3/2` forms as power series

Tunnell (1983) attaches to the congruent number problem the two forms of weight `3/2`
`g = η(8z) η(16z) θ(2z)` and `h = η(8z) η(16z) θ(4z)`, that is, in `q = e^{2πiz}`,
`g = q ∏_{j ≥ 1} (1 − q^{8j})(1 − q^{16j}) · Σ_{y ∈ ℤ} q^{2y²}` and the same with `q^{4y²}` (`tunnellSeries 2`, `tunnellSeries 4`).

* `etaSeries`: `q ∏_{j ≥ 1} (1 − q^{8j})(1 − q^{16j})`, its coefficient of `qᵐ` read off the product of the first `m` factors
  (`etaPartial`); `coeff_etaPartial_stable`: the factors past `j = m` do not change it.
* `thetaSeries t = Σ_y q^{t y²}`; `tunnellSeries t = etaSeries · thetaSeries t`.
* `oddThetaSeries = Σ_{x odd} q^{x²}`, `signedThetaEight = Σ_z (−1)^z q^{8z²}`, and **`coeff_theta_product`**: the coefficient of
  `qᵐ` in `(Σ_{x odd} q^{x²})(Σ_z (−1)^z q^{8z²}) θ(q^t)` is `signedCount t m = Σ (−1)^z` over `x² + t y² + 8z² = m`, `x` odd.
  The product of finite sums of monomials is the finite sum over pairs (`finSeries_mul`), and a coefficient of a product needs
  only the coefficients below it (`coeff_mul_congr`), so the infinite series are cut to the box `[−m, m]`.
* `EtaThetaIdentity`: `2 q ∏_{j ≥ 1}(1 − q^{8j})(1 − q^{16j}) = (Σ_{x odd} q^{x²})(Σ_z (−1)^z q^{8z²})`, Jacobi's triple product in
  Gauss's two forms (`ψ(Q) = ∏(1 − Q^{2j})/(1 − Q^{2j−1})`, `φ(−Q) = ∏(1 − Q^j)/(1 + Q^j)`, `Q = q⁸`). Under it,
  **`two_mul_coeff_tunnellSeries`**: `2 a_t(m) = signedCount t m`, so for `m` odd `a_t(m) = R(t, 32; m) − R(t, 8; m)/2`.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open PowerSeries Finset

/-! ## 1. The series -/

/-- `q ∏_{j < N} (1 − q^{8(j+1)})(1 − q^{16(j+1)})`. -/
noncomputable def etaPartial (N : ℕ) : PowerSeries ℤ :=
  X * ∏ j ∈ range N, (1 - X ^ (8 * (j + 1))) * (1 - X ^ (16 * (j + 1)))

theorem coeff_mul_one_sub_X_pow {f : PowerSeries ℤ} {m k : ℕ} (h : m < k) :
    coeff m (f * (1 - X ^ k)) = coeff m f := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_neg (by omega), sub_zero]

theorem coeff_etaPartial_succ {m N : ℕ} (h : m ≤ N) : coeff m (etaPartial (N + 1)) = coeff m (etaPartial N) := by
  rw [etaPartial, etaPartial, prod_range_succ, ← mul_assoc, ← mul_assoc,
    coeff_mul_one_sub_X_pow (by omega), coeff_mul_one_sub_X_pow (by omega)]

/-- The factors past `j = m` do not change the coefficient of `qᵐ`. -/
theorem coeff_etaPartial_stable {m N : ℕ} (h : m ≤ N) : coeff m (etaPartial N) = coeff m (etaPartial m) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [coeff_etaPartial_succ hN, ih]

/-- **`η(8z) η(16z) = q ∏_{j ≥ 1} (1 − q^{8j})(1 − q^{16j})`**: its coefficient of `qᵐ` is that of every partial product past
`j = m` (`coeff_etaPartial_stable`). -/
noncomputable def etaSeries : PowerSeries ℤ := mk fun m => coeff m (etaPartial m)

theorem coeff_etaSeries {m N : ℕ} (h : m ≤ N) : coeff m etaSeries = coeff m (etaPartial N) := by
  rw [etaSeries, coeff_mk, coeff_etaPartial_stable h]

/-- `Σ_{x ∈ ℤ} w(x) q^{d(x)}`, for a degree `d` with `|x| ≤ d(x)` (so the coefficient of `qᵏ` is a sum over `[−k, k]`). -/
noncomputable def zSeries (d : ℤ → ℕ) (w : ℤ → ℤ) : PowerSeries ℤ :=
  mk fun k => ∑ x ∈ (Icc (-(k : ℤ)) k).filter (fun x => d x = k), w x

/-- `θ(q^t) = Σ_{y ∈ ℤ} q^{t y²}`. -/
noncomputable def thetaSeries (t : ℕ) : PowerSeries ℤ := zSeries (fun y => t * y.natAbs ^ 2) 1

/-- `Σ_{x odd} q^{x²} = 2 Σ_{k ≥ 0} q^{(2k+1)²}`. -/
noncomputable def oddThetaSeries : PowerSeries ℤ :=
  zSeries (fun x => x.natAbs ^ 2) (fun x => if x % 2 = 1 then 1 else 0)

/-- `Σ_{z ∈ ℤ} (−1)^z q^{8z²} = 2 θ(q^{32}) − θ(q⁸)`. -/
noncomputable def signedThetaEight : PowerSeries ℤ := zSeries (fun z => 8 * z.natAbs ^ 2) (fun z => (-1) ^ z.natAbs)

/-- **Tunnell's forms**: `tunnellSeries 2 = η(8z)η(16z)θ(2z) = Σ a(n) qⁿ`, `tunnellSeries 4 = η(8z)η(16z)θ(4z) = Σ b(n) qⁿ`. -/
noncomputable def tunnellSeries (t : ℕ) : PowerSeries ℤ := etaSeries * thetaSeries t

theorem coeff_thetaSeries (t k : ℕ) :
    coeff k (thetaSeries t) = ((Icc (-(k : ℤ)) k).filter fun y => t * y.natAbs ^ 2 = k).card := by
  simp [thetaSeries, zSeries, coeff_mk]

/-! ## 2. Coefficients of products of theta series -/

/-- A finite sum of monomials `Σ_{a ∈ U} w(a) q^{d(a)}`. -/
noncomputable def finSeries {α : Type*} (U : Finset α) (d : α → ℕ) (w : α → ℤ) : PowerSeries ℤ :=
  ∑ a ∈ U, monomial (d a) (w a)

theorem coeff_finSeries {α : Type*} (U : Finset α) (d : α → ℕ) (w : α → ℤ) (m : ℕ) :
    coeff m (finSeries U d w) = ∑ a ∈ U, if d a = m then w a else 0 := by
  rw [finSeries, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_monomial]
  by_cases h : d a = m
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem finSeries_mul {α β : Type*} (U : Finset α) (V : Finset β) (d : α → ℕ) (e : β → ℕ) (w : α → ℤ) (u : β → ℤ) :
    finSeries U d w * finSeries V e u =
      finSeries (U ×ˢ V) (fun p => d p.1 + e p.2) (fun p => w p.1 * u p.2) := by
  rw [finSeries, finSeries, finSeries, sum_mul_sum, sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [monomial_mul_monomial]

/-- A coefficient of a product needs only the coefficients of the factors below it. -/
theorem coeff_mul_congr {F F' G G' : PowerSeries ℤ} {m : ℕ} (hF : ∀ k ≤ m, coeff k F = coeff k F')
    (hG : ∀ k ≤ m, coeff k G = coeff k G') : coeff m (F * G) = coeff m (F' * G') := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [hF p.1 (by omega), hG p.2 (by omega)]

/-- Below `qᵐ`, `zSeries d w` is the finite sum over `[−m, m]`. -/
theorem coeff_zSeries_eq_finSeries {d : ℤ → ℕ} (hd : ∀ x, x.natAbs ≤ d x) (w : ℤ → ℤ) {m k : ℕ} (hk : k ≤ m) :
    coeff k (zSeries d w) = coeff k (finSeries (Icc (-(m : ℤ)) m) d w) := by
  rw [zSeries, coeff_mk, coeff_finSeries, ← sum_filter]
  apply sum_subset
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, hx.2⟩
  · intro x hx hx'
    simp only [mem_filter, mem_Icc, not_and] at hx hx'
    have := hd x
    exfalso
    have hk' := hx.2
    have : -(k : ℤ) ≤ x ∧ x ≤ k := by omega
    exact hx' this hx.2

theorem natAbs_le_sq (x : ℤ) : x.natAbs ≤ x.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _

theorem natAbs_le_mul_sq {c : ℕ} (hc : 1 ≤ c) (x : ℤ) : x.natAbs ≤ c * x.natAbs ^ 2 :=
  (natAbs_le_sq x).trans (Nat.le_mul_of_pos_left _ hc)

theorem natAbs_form_iff (t m : ℕ) (x y z : ℤ) :
    x.natAbs ^ 2 + 8 * z.natAbs ^ 2 + t * y.natAbs ^ 2 = m ↔ x ^ 2 + (t : ℤ) * y ^ 2 + 8 * z ^ 2 = (m : ℤ) := by
  have hx : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hy : ((y.natAbs ^ 2 : ℕ) : ℤ) = y ^ 2 := by rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hz : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  rw [← hx, ← hy, ← hz]
  generalize x.natAbs ^ 2 = A
  generalize y.natAbs ^ 2 = B
  generalize z.natAbs ^ 2 = C
  constructor
  · intro h; rw [← h]; push_cast; ring
  · intro h; exact_mod_cast (show ((A + 8 * C + t * B : ℕ) : ℤ) = m by push_cast; linear_combination h)

/-- **The coefficient of `qᵐ` in `(Σ_{x odd} q^{x²})(Σ_z (−1)^z q^{8z²}) θ(q^t)` is the signed count**
`Σ (−1)^z` over `x² + t y² + 8 z² = m` with `x` odd, for `t ≥ 1`. -/
theorem coeff_theta_product {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    coeff m (oddThetaSeries * signedThetaEight * thetaSeries t) = signedCount t m := by
  set I := Icc (-(m : ℤ)) m
  have h1 : ∀ k ≤ m, coeff k oddThetaSeries =
      coeff k (finSeries I (fun x => x.natAbs ^ 2) (fun x => if x % 2 = 1 then 1 else 0)) :=
    fun k hk => coeff_zSeries_eq_finSeries natAbs_le_sq _ hk
  have h2 : ∀ k ≤ m, coeff k signedThetaEight =
      coeff k (finSeries I (fun z => 8 * z.natAbs ^ 2) (fun z => (-1) ^ z.natAbs)) :=
    fun k hk => coeff_zSeries_eq_finSeries (natAbs_le_mul_sq (by norm_num)) _ hk
  have h3 : ∀ k ≤ m, coeff k (thetaSeries t) = coeff k (finSeries I (fun y => t * y.natAbs ^ 2) 1) :=
    fun k hk => coeff_zSeries_eq_finSeries (natAbs_le_mul_sq ht) _ hk
  have h12 : ∀ k ≤ m, coeff k (oddThetaSeries * signedThetaEight) =
      coeff k (finSeries I (fun x => x.natAbs ^ 2) (fun x => if x % 2 = 1 then 1 else 0) *
        finSeries I (fun z => 8 * z.natAbs ^ 2) (fun z => (-1) ^ z.natAbs)) :=
    fun k hk => coeff_mul_congr (fun j hj => h1 j (hj.trans hk)) (fun j hj => h2 j (hj.trans hk))
  rw [coeff_mul_congr h12 h3, finSeries_mul, finSeries_mul, coeff_finSeries, signedCount, tripleBox, sum_filter,
    sum_product, sum_product, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [Pi.one_apply, mul_one]
  have hiff := natAbs_form_iff t m x y z
  by_cases hc : x.natAbs ^ 2 + 8 * z.natAbs ^ 2 + t * y.natAbs ^ 2 = m
  · rw [if_pos hc]
    by_cases hx : x % 2 = 1
    · rw [if_pos hx, if_pos ⟨hx, hiff.1 hc⟩, one_mul]
    · rw [if_neg hx, if_neg (fun h => hx h.1), zero_mul]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h.2))]

/-! ## 3. Jacobi's triple product, as Tunnell uses it -/

/-- **The `η`-product as a theta product**: `2 q ∏_{j ≥ 1}(1 − q^{8j})(1 − q^{16j}) = (Σ_{x odd} q^{x²})(Σ_z (−1)^z q^{8z²})`.
With `Q = q⁸` it is `∏(1 − Q^j)(1 − Q^{2j}) = ψ(Q) φ(−Q)`, the product of Gauss's two specialisations of Jacobi's triple product
`ψ(Q) = Σ_{k ≥ 0} Q^{k(k+1)/2} = ∏ (1 − Q^{2j})/(1 − Q^{2j−1})` and `φ(−Q) = Σ_z (−1)^z Q^{z²} = ∏ (1 − Q^j)/(1 + Q^j)`, with Euler's
`∏ (1 + Q^j)(1 − Q^{2j−1}) = 1`. -/
def EtaThetaIdentity : Prop := 2 • etaSeries = oddThetaSeries * signedThetaEight

/-- **Under the triple product, twice Tunnell's coefficient is the signed count**: `2 a_t(m) = signedCount t m`. -/
theorem two_mul_coeff_tunnellSeries (hJ : EtaThetaIdentity) {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    2 * coeff m (tunnellSeries t) = signedCount t m := by
  rw [← coeff_theta_product ht, ← hJ, tunnellSeries, smul_mul_assoc, map_nsmul, two_nsmul, two_mul]

/-- For `m` odd and `t ∈ {2, 4}`, Tunnell's coefficient is `R(t, 32; m) − R(t, 8; m)/2`. -/
theorem two_mul_coeff_tunnellSeries_eq (hJ : EtaThetaIdentity) {t m : ℕ} (ht : Even t) (ht1 : 1 ≤ t)
    (hm : m % 2 = 1) : 2 * coeff m (tunnellSeries t) = 2 * (repCount t 32 m : ℤ) - repCount t 8 m := by
  rw [two_mul_coeff_tunnellSeries hJ ht1, signedCount_eq ht ht1 hm]

end RH.CongruentNumber
