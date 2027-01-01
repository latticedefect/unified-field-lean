import Vendor.Whole.Jan01.DeepCentre.CentreIntegral
import Vendor.Whole.Dec31.DeepLine.CharJoin
import Vendor.Whole.Dec28.DensityFabric.MertensCentre

/-!
# DeepCentre.CentreEuler: the log of Birch and Swinnerton-Dyer's product against the Euler log at the centre

For an elliptic curve over `ℚ`, with `c_p = a_p/√p` (`coefE`) and `a(n) = c(n) n^{−½}/log n`, `c(n) = Λ_E(n)/√n` (`aC`):

* **`logP_add_eulerLog`**: `log ∏_{p ≤ N} (1 − c_p/√p + 1/p) + Re Σ_{n ≤ N} a(n) = Σ_{p ≤ N} e_p − tail(N) + Re Σ_{n ≤ N} g(n)`,
  where `e_p = log(1 − c_p/√p + 1/p) + c_p/√p + Re a(p²)` is `O(p^{−3/2})` at the good primes (`abs_eP_le`), so summable over the
  primes, the finitely many bad ones included (`summable_eP`); `g` the prime powers `p^k`, `k ≥ 3`, absolutely summable
  (`summable_gC`, as `RH.DeepLine.CharJoin.summable_gE`); `tail(N) = Σ_{√N < p ≤ N} Re a(p²)`, the prime squares past the cutoff.
* **`tail_bounded`**: `|tail(N)| ≤ 2 Σ_{√N < p ≤ N} 1/p`, bounded (`RH.DeepLine.CharJoin.primeSum_diff_tendsto 0`).
* **`tail_tendsto`**: under `SymSquarePNT E` (`Σ_{√N<p≤N} (c_p² − 1)/p → 0`, the prime number theorem for `L(Sym² E)`, named: not in
  the tree) the tail converges (to `−½ log 2`: Conrad's `√2`), since at a good prime `Re a(p²) = (c_p² − 2)/(2p)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepCentre.Centre

open Filter Topology RH.CurveExplicit RH.DeepLine.ZeroDist RH.DeepLine.EulerLog RH.DensityFabric
open RH.DeepLine.CharJoin (IsPSq isPSq_mul not_prime_of_isPSq sum_tail sum_Icc_one_eq_range tendsto_sqrt)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The curve's coefficient at the centre, `c_p = a_p/√p` (`RH.DeepCentre.cE`). -/
def coefE (p : ℕ) : ℝ := (curveC E p).re / Real.log p

/-- The summand of the Euler log at the centre, `c(n) n^{−½}/log n`. -/
def aC (n : ℕ) : ℂ := curveC E n * Gw 0 n

/-- The log of the truncated product. -/
def logP (N : ℕ) : ℝ := ∑ p ∈ primesUpTo N, Real.log (eulerInvCentre (coefE E p) p)

/-- The prime squares past the cutoff, `Σ_{√N < p ≤ N} Re a(p²)`. -/
def tailE (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt N < p) (Finset.range (N + 1)), (aC E (p * p)).re

/-- The convergent part at a prime, `e_p = log(1 − c_p/√p + 1/p) + Re a(p) + Re a(p²)`. -/
def eP (p : ℕ) : ℝ := Real.log (eulerInvCentre (coefE E p) p) + (aC E p).re + (aC E (p * p)).re

/-- The prime powers `p^k`, `k ≥ 3`. -/
def gC (n : ℕ) : ℂ := if n.Prime ∨ IsPSq n then 0 else aC E n

/-- **The prime number theorem for the symmetric square** (named, not in the tree): `Σ_{√N < p ≤ N} (c_p² − 1)/p → 0`. -/
def SymSquarePNT : Prop :=
  Tendsto (fun N : ℕ => ∑ p ∈ Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt N < p) (Finset.range (N + 1)),
    ((coefE E p) ^ 2 - 1) / p) atTop (𝓝 0)

/-! ### The coefficients -/

omit [E.IsElliptic] in
theorem curveC_im (n : ℕ) : (curveC E n).im = 0 := by
  unfold curveC curveVM
  split_ifs
  · rw [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_im, Complex.intCast_im]; ring
  · simp

omit [E.IsElliptic] in
theorem curveC_eq_re (n : ℕ) : curveC E n = ((curveC E n).re : ℂ) :=
  Complex.ext (by simp) (by simp [curveC_im])

omit [E.IsElliptic] in
theorem curveC_zero : curveC E 0 = 0 := by simp [curveC, curveVM_zero]

omit [E.IsElliptic] in
theorem curveC_one : curveC E 1 = 0 := by simp [curveC, curveVM_one]

theorem Gw_nat (n : ℕ) : Gw 0 n = (((n : ℝ) ^ (-(1 / 2 : ℝ)) / Real.log n : ℝ) : ℂ) := by
  unfold Gw
  rw [sPt_zero, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  ring_nf

omit [E.IsElliptic] in
theorem aC_eq (n : ℕ) : aC E n = (((curveC E n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) / Real.log n : ℝ) : ℂ) := by
  unfold aC
  rw [Gw_nat]
  conv_lhs => rw [curveC_eq_re E n]
  push_cast
  ring

omit [E.IsElliptic] in
theorem aC_re (n : ℕ) : (aC E n).re = (curveC E n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) / Real.log n := by
  rw [aC_eq, Complex.ofReal_re]

omit [E.IsElliptic] in
theorem aC_im (n : ℕ) : (aC E n).im = 0 := by rw [aC_eq, Complex.ofReal_im]

theorem norm_aC_le (n : ℕ) : ‖aC E n‖ ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [aC, curveC_zero]
    · simp [aC, curveC_one]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos hn1
  unfold aC
  rw [norm_mul, norm_Gw 0 hn1, show (-(1 : ℝ) / 2) = -(1 / 2) by ring]
  have h1 := norm_curveC_le E n
  have hr : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  calc ‖curveC E n‖ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) / Real.log n) ≤
        2 * Real.log n * ((n : ℝ) ^ (-(1 / 2 : ℝ)) / Real.log n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by field_simp

theorem abs_coefE_le (p : ℕ) : |coefE E p| ≤ 2 := by
  unfold coefE
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p <;> simp
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
  exact (Complex.abs_re_le_norm _).trans (norm_curveC_le E p)

lemma rpow_neg_half (p : ℕ) : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt p)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg p), Real.sqrt_eq_rpow]

theorem aC_prime_re {p : ℕ} (hp : p.Prime) : (aC E p).re = coefE E p / Real.sqrt p := by
  rw [aC_re, rpow_neg_half, coefE]; ring

theorem curveC_prime_re {p : ℕ} (hp : p.Prime) :
    (curveC E p).re = ((pairN E p).1 : ℝ) * Real.log p / Real.sqrt p := by
  have h := curveVM_prime_pow E hp (k := 1) one_pos
  rw [pow_one] at h
  unfold curveC
  rw [h]
  simp [RH.CurveZeta.powerSum, Complex.div_ofReal_re, Complex.log_re, Complex.norm_natCast]

theorem coefE_prime {p : ℕ} (hp : p.Prime) : coefE E p = ((pairN E p).1 : ℝ) / Real.sqrt p := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [coefE, curveC_prime_re E hp]
  field_simp

/-- At a good prime `Re a(p²) = (c_p² − 2)/(2p)`. -/
theorem aC_sq_re_good {p : ℕ} (hp : p.Prime) (hgood : (pairN E p).2 = p) :
    (aC E (p * p)).re = (coefE E p ^ 2 - 2) / (2 * p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hss : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have h := curveVM_prime_pow E hp (k := 2) two_pos
  have hpp : ((p * p : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
  have hsq : Real.sqrt ((p * p : ℕ) : ℝ) = p := by rw [hpp, Real.sqrt_sq hp0.le]
  have hlog : Real.log ((p * p : ℕ) : ℝ) = 2 * Real.log p := by rw [hpp, Real.log_pow]; norm_num
  have hre : (curveC E (p * p)).re = (((pairN E p).1 : ℝ) ^ 2 - 2 * p) * Real.log p / p := by
    unfold curveC
    rw [show p * p = p ^ 2 by ring, h, ← show p * p = p ^ 2 by ring, hsq]
    simp [RH.CurveZeta.powerSum, Complex.div_ofReal_re, hgood, Complex.log_re, Complex.norm_natCast]
    ring
  rw [aC_re, hre, coefE_prime E hp, hlog]
  rw [show ((p * p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (p : ℝ)⁻¹ by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, hsq]]
  field_simp
  rw [hss]
  ring

/-- The bad primes are finitely many. -/
theorem eventually_good : ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p → (pairN E p).2 = p := by
  classical
  obtain ⟨A, -, hA⟩ := OAI.NumberTheory.RankCircuits.XL.Reef.Pier.exists_atlas E
  have hfin : {q : Nat.Primes | ¬ A.good q}.Finite := Filter.eventually_cofinite.1 A.often
  refine ⟨hfin.toFinset.sup (fun q => (q : ℕ)), fun p hp hP => ?_⟩
  rw [pairN_prime E hp, pair_eq_atlas E A hA ⟨p, hp⟩]
  have hg : A.good (⟨p, hp⟩ : Nat.Primes) := by
    by_contra hbad
    have hm : (⟨p, hp⟩ : Nat.Primes) ∈ hfin.toFinset := hfin.mem_toFinset.2 hbad
    have := Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hm
    simp only at this
    omega
  simp [OAI.NumberTheory.RankCircuits.XL.Classic.Atlas.det, hg]

theorem eulerInvCentre_pos {c : ℝ} (hc : |c| ≤ 2) {p : ℕ} (hp : 2 ≤ p) : 0 < eulerInvCentre c p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hs1 : 1 < Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < p))
  have hs0 : 0 < Real.sqrt p := by linarith
  have hss : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  unfold eulerInvCentre
  have hcl : c / Real.sqrt p ≤ 2 / Real.sqrt p := div_le_div_of_nonneg_right (le_of_abs_le hc) hs0.le
  have e : 1 - 2 / Real.sqrt p + 1 / (p : ℝ) = (1 - 1 / Real.sqrt p) ^ 2 := by
    rw [show (1 : ℝ) / p = 1 / Real.sqrt p ^ 2 by rw [hss]]; field_simp; ring
  have hpos : 0 < (1 - 1 / Real.sqrt p) ^ 2 := by
    have : 1 / Real.sqrt p < 1 := by rw [div_lt_one hs0]; exact hs1
    nlinarith
  linarith

/-- **`e_p = O(p^{−3/2})` at the good primes `p ≥ 36`.** -/
theorem abs_eP_le {p : ℕ} (hp : p.Prime) (hgood : (pairN E p).2 = p) (h36 : 36 ≤ p) :
    |eP E p| ≤ 60 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set s := Real.sqrt p with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hp0
  have hss : s ^ 2 = p := Real.sq_sqrt hp0.le
  have hs6 : 6 ≤ s := by
    rw [hsdef, show (6 : ℝ) = Real.sqrt 36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h36)
  have hp32 : (p : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / s ^ 3 := by
    rw [Real.rpow_neg hp0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one,
      ← Real.sqrt_eq_rpow, ← hsdef, ← hss]
    ring
  set c := coefE E p with hc
  have hc2 : |c| ≤ 2 := abs_coefE_le E p
  set y := c / s - 1 / s ^ 2 with hy
  have hyb : |y| ≤ 3 / s := by
    have h1 : |c / s| ≤ 2 / s := by rw [abs_div, abs_of_pos hs0]; exact div_le_div_of_nonneg_right hc2 hs0.le
    have h2 : |1 / s ^ 2| ≤ 1 / s := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hs0]; nlinarith
    calc |y| ≤ |c / s| + |1 / s ^ 2| := abs_sub _ _
      _ ≤ 3 / s := by rw [show (3 : ℝ) / s = 2 / s + 1 / s by ring]; linarith
  have hy12 : |y| ≤ 1 / 2 := hyb.trans (by rw [div_le_iff₀ hs0]; linarith)
  have hlog := Real.abs_log_sub_add_sum_range_le (show |y| < 1 by linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlog
  norm_num at hlog
  have hinv : eulerInvCentre c p = 1 - y := by
    unfold eulerInvCentre; rw [hy, show (1 : ℝ) / p = 1 / s ^ 2 by rw [hss]]
    rw [← hsdef]; ring
  have hre1 : (aC E p).re = c / s := by rw [aC_prime_re E hp]
  have hre2 : (aC E (p * p)).re = (c ^ 2 - 2) / (2 * s ^ 2) := by rw [aC_sq_re_good E hp hgood, hss]
  have hsplit : eP E p = (y + y ^ 2 / 2 + Real.log (1 - y)) + (c / s ^ 3 - 1 / (2 * s ^ 4)) := by
    unfold eP
    rw [← hc, hinv, hre1, hre2, hy]
    field_simp
    ring
  have hcube : |y| ^ 3 / (1 - |y|) ≤ 54 / s ^ 3 := by
    have hy0 := abs_nonneg y
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have h3 : |y| ^ 3 ≤ (3 / s) ^ 3 := pow_le_pow_left₀ hy0 hyb 3
    have : (3 / s) ^ 3 * s ^ 3 = 27 := by field_simp; norm_num
    have h4 : |y| ^ 3 * s ^ 3 ≤ (3 / s) ^ 3 * s ^ 3 := mul_le_mul_of_nonneg_right h3 (pow_pos hs0 3).le
    nlinarith
  have hrest : |c / s ^ 3 - 1 / (2 * s ^ 4)| ≤ 3 / s ^ 3 := by
    have hs3 : 0 < s ^ 3 := pow_pos hs0 3
    have hs4 : 0 < s ^ 4 := pow_pos hs0 4
    have h1 : |c / s ^ 3| ≤ 2 / s ^ 3 := by
      rw [abs_div, abs_of_pos hs3]; exact div_le_div_of_nonneg_right hc2 hs3.le
    have h2 : |1 / (2 * s ^ 4)| ≤ 1 / s ^ 3 := by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * s ^ 4)), div_le_div_iff₀ (by linarith) hs3]
      have : s ^ 4 = s * s ^ 3 := by ring
      nlinarith
    calc _ ≤ |c / s ^ 3| + |1 / (2 * s ^ 4)| := abs_sub _ _
      _ ≤ 3 / s ^ 3 := by rw [show (3 : ℝ) / s ^ 3 = 2 / s ^ 3 + 1 / s ^ 3 by ring]; linarith
  rw [hsplit, hp32]
  calc _ ≤ |y + y ^ 2 / 2 + Real.log (1 - y)| + |c / s ^ 3 - 1 / (2 * s ^ 4)| := abs_add_le _ _
    _ ≤ 54 / s ^ 3 + 3 / s ^ 3 := add_le_add (hlog.trans hcube) hrest
    _ ≤ 60 * (1 / s ^ 3) := by
        have : 0 < 1 / s ^ 3 := one_div_pos.2 (pow_pos hs0 3)
        rw [show 54 / s ^ 3 + 3 / s ^ 3 = 57 * (1 / s ^ 3) by ring]; nlinarith

/-- **The convergent part is summable over the primes.** -/
theorem summable_eP : Summable (fun n : ℕ => if n.Prime then eP E n else 0) := by
  obtain ⟨P, hP⟩ := eventually_good E
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => 60 * (n : ℝ) ^ (-(3 / 2 : ℝ)))
    ((Real.summable_nat_rpow.2 (by norm_num)).mul_left 60) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (max P 36)] with n hn
  split_ifs with hp
  · rw [Real.norm_eq_abs]
    exact abs_eP_le E hp (hP n hp (lt_of_le_of_lt (le_max_left _ _) hn)) (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn))
  · simp only [norm_zero]; positivity

/-- **The cubes on converge absolutely.** -/
theorem summable_gC : Summable (gC E) := by
  let φ : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 3)
  have hφ : Function.Injective φ := by
    rintro ⟨p, j⟩ ⟨r, k⟩ h
    simp only [φ] at h
    have hpr : (p : ℕ) = r := by
      have : (p : ℕ) ∣ (r : ℕ) ^ (k + 3) := h ▸ dvd_pow_self _ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq p.2 r.2).1 (p.2.dvd_of_dvd_pow this)
    have hpr' : p = r := Subtype.ext hpr
    subst hpr'
    have := Nat.pow_right_injective p.2.two_le h
    simp only [Prod.mk.injEq, true_and]
    omega
  have hz : ∀ n ∉ Set.range φ, gC E n = 0 := by
    intro n hn
    unfold gC
    split_ifs with h
    · rfl
    · by_contra hne
      have hpp : IsPrimePow n := by
        by_contra hnp
        apply hne
        simp [aC, curveC, curveVM_of_not E hnp]
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
      push Not at h
      apply hn
      have hk1 : k ≠ 1 := by rintro rfl; exact h.1 (by simpa using hp)
      have hk2 : k ≠ 2 := by rintro rfl; apply h.2; rw [sq]; exact isPSq_mul hp
      exact ⟨(⟨p, hp⟩, k - 3), by simp only [φ]; congr 1; omega⟩
  rw [← hφ.summable_iff hz]
  have hf : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(3 / 2 : ℝ))) := Nat.Primes.summable_rpow.2 (by norm_num)
  have hg : Summable (fun j : ℕ => ((3 : ℝ) / 4) ^ j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded ((hf.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)).mul_left 2) ?_
  rintro ⟨p, j⟩
  show ‖gC E ((p : ℕ) ^ (j + 3))‖ ≤ 2 * ((p : ℝ) ^ (-(3 / 2 : ℝ)) * ((3 : ℝ) / 4) ^ j)
  have h1 : ‖gC E ((p : ℕ) ^ (j + 3))‖ ≤ ‖aC E ((p : ℕ) ^ (j + 3))‖ := by
    unfold gC; split_ifs <;> simp
  refine h1.trans ((norm_aC_le E _).trans ?_)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  have hw : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := RH.DRHDoors.rpow_neg_le_three_quarters p.2.two_le le_rfl
  have e : (((p : ℕ) ^ (j + 3) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
      (p : ℝ) ^ (-(3 / 2 : ℝ)) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      ← Real.rpow_add hp0]
    congr 1
    push_cast
    ring
  rw [e]
  gcongr

/-! ### The identity -/

/-- **The log of the product plus the Euler log**: `log ∏ + Re Σ a = Σ e_p − tail + Re Σ g`. -/
theorem logP_add_eulerLog (N : ℕ) :
    logP E N + (eulerLogC (curveC E) N).re =
      ∑ p ∈ primesUpTo N, eP E p - tailE E N + (∑ n ∈ Finset.Icc 1 N, gC E n).re := by
  classical
  have hEL : eulerLogC (curveC E) N = ∑ n ∈ Finset.Icc 1 N, aC E n := by
    unfold eulerLogC aC; rw [Nat.floor_natCast]
  have hpt : ∀ n, aC E n = (if n.Prime then aC E n else 0) + (if IsPSq n then aC E n else 0) + gC E n := by
    intro n
    unfold gC
    by_cases h1 : n.Prime
    · have h2 : ¬ IsPSq n := fun h => not_prime_of_isPSq h h1
      simp [h1, h2]
    · by_cases h2 : IsPSq n <;> simp [h1, h2]
  have hsplit : ∑ n ∈ Finset.Icc 1 N, aC E n = ∑ n ∈ Finset.Icc 1 N, (if n.Prime then aC E n else 0) +
      ∑ n ∈ Finset.Icc 1 N, (if IsPSq n then aC E n else 0) + ∑ n ∈ Finset.Icc 1 N, gC E n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => hpt n
  have hprime : ∑ n ∈ Finset.Icc 1 N, (if n.Prime then aC E n else 0) = ∑ p ∈ primesUpTo N, aC E p := by
    rw [sum_Icc_one_eq_range _ (by simp [Nat.not_prime_zero]), primesUpTo, Finset.sum_filter]
  have himg : Finset.filter IsPSq (Finset.Icc 1 N) =
      Finset.image (fun p => p * p) (Finset.filter Nat.Prime (Finset.range (Nat.sqrt N + 1))) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, hx⟩, hp, hsq⟩
      refine ⟨Nat.sqrt n, ⟨?_, hp⟩, hsq⟩
      have : Nat.sqrt n * Nat.sqrt n ≤ N := by rw [hsq]; exact hx
      have := Nat.le_sqrt.2 this
      omega
    · rintro ⟨p, ⟨hpx, hp⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.ne_zero hp.ne_zero), ?_⟩, isPSq_mul hp⟩
      exact Nat.le_sqrt.1 (by omega)
  have hsq : ∑ n ∈ Finset.Icc 1 N, (if IsPSq n then aC E n else 0) =
      ∑ p ∈ Finset.filter Nat.Prime (Finset.range (Nat.sqrt N + 1)), aC E (p * p) := by
    rw [← Finset.sum_filter, himg, Finset.sum_image]
    intro a _ b _ h
    exact Nat.mul_self_inj.1 h
  have htail : ((tailE E N : ℝ) : ℂ) = ∑ p ∈ primesUpTo N, aC E (p * p) -
      ∑ p ∈ Finset.filter Nat.Prime (Finset.range (Nat.sqrt N + 1)), aC E (p * p) := by
    unfold tailE
    push_cast
    rw [primesUpTo, ← sum_tail _ _ (Nat.sqrt_le_self N)]
    exact Finset.sum_congr rfl fun p _ => Complex.ext (by simp) (by simp [aC_im])
  have hre : (∑ n ∈ Finset.Icc 1 N, aC E n).re = ∑ p ∈ primesUpTo N, (aC E p).re + ∑ p ∈ primesUpTo N, (aC E (p * p)).re
      - tailE E N + (∑ n ∈ Finset.Icc 1 N, gC E n).re := by
    have h := congrArg Complex.re htail
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.re_sum] at h
    rw [hsplit, hprime, hsq]
    simp only [Complex.add_re, Complex.re_sum]
    linarith
  rw [hEL, hre]
  unfold logP eP
  simp only [Finset.sum_add_distrib]
  ring

/-! ### The tail -/

/-- `Σ_{√N < p ≤ N} 1/p` converges. -/
theorem recipTail_tendsto : ∃ ℓ : ℝ, Tendsto (fun N : ℕ =>
    ∑ p ∈ Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt N < p) (Finset.range (N + 1)), (1 / (p : ℝ))) atTop (𝓝 ℓ) := by
  obtain ⟨ℓ, hℓ⟩ := RH.DeepLine.CharJoin.primeSum_diff_tendsto 0
  refine ⟨ℓ.re, ((Complex.continuous_re.tendsto _).comp hℓ).congr fun N => ?_⟩
  simp only [Function.comp, RH.DeepRH.primeSum, Nat.primesBelow]
  rw [← sum_tail _ _ (Nat.sqrt_le_self N)]
  simp only [Complex.re_sum, RH.DeepLine.CharJoin.sTwo]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Complex.cpow_neg_one]

theorem tail_bounded : ∃ M : ℝ, ∀ N : ℕ, |tailE E N| ≤ M := by
  obtain ⟨ℓ, hℓ⟩ := recipTail_tendsto
  obtain ⟨M, hM⟩ := hℓ.bddAbove_range
  refine ⟨2 * M, fun N => ?_⟩
  have hb : |tailE E N| ≤ 2 * ∑ p ∈ Finset.filter (fun p => Nat.Prime p ∧ Nat.sqrt N < p) (Finset.range (N + 1)),
      (1 / (p : ℝ)) := by
    unfold tailE
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := (Finset.mem_filter.1 hp).2.1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    refine (Complex.abs_re_le_norm _).trans ((norm_aC_le E _).trans (le_of_eq ?_))
    rw [show ((p * p : ℕ) : ℝ) = (p : ℝ) ^ 2 by push_cast; ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hp0.le]
    ring
  exact hb.trans (by have := hM ⟨N, rfl⟩; linarith)

/-- **Under `SymSquarePNT` the tail converges.** -/
theorem tail_tendsto (hS : SymSquarePNT E) : ∃ τ : ℝ, Tendsto (tailE E) atTop (𝓝 τ) := by
  obtain ⟨ℓ, hℓ⟩ := recipTail_tendsto
  obtain ⟨P, hP⟩ := eventually_good E
  refine ⟨(0 - ℓ) / 2, ((hS.sub hℓ).div_const 2).congr' ?_⟩
  filter_upwards [tendsto_sqrt.eventually_ge_atTop P] with N hN
  unfold tailE
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpP, hpN⟩ := (Finset.mem_filter.1 hp).2
  rw [aC_sq_re_good E hpP (hP p hpP (by omega))]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpP.ne_zero
  field_simp
  ring

end RH.DeepCentre.Centre
