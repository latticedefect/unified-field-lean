import Vendor.Whole.Dec25.TorusJoins.OrbitSelberg

/-!
# The zeta function of the prime holes converges for `Re s > 1/3`

Serves the join C4 of `dag/plans/2026-12-25_big_picture.md` (§5 C), stretch target: the sub-product of the Selberg product
over the holes of all primes, as a function of `s`.

**Used by name.**
* `RH.GravityLaw.ClassicalLimit.factor`, `term`, `norm_term`, `len`, `Orb` (`ClassicalLimit/SelbergProduct.lean`).
* `RH.TorusJoins.holeOrb`, `len_holeOrb`, `arcosh_eps`, `holeMu`, `sqN`, `norm_exp_lt_one`, `holeOrb_injective`,
  `hole_subproduct` (`OrbitSelberg.lean`); `axN`, `axN_E`, `axN_pos`, `ax_facts`, `eps`, `eps_fund` (`OrbitRoot.lean`).

**New here.**
* `axN_ge`: `p³ ≤ 4N(p)`; `len_ge_logN`: `len (holeOrb p) ≥ log N(p)`; so the primitive length of the hole of `p` is at least
  `3 log p − log 4` (`len_ge`).
* `hasSum_log_factor'`: the logarithm of a factor of the Selberg product as the sum over turns, for `Re s > 0` (the tree's
  `hasSum_log_factor` is stated for `Re s > 1`; the proof is the same).
* **`holeZeta_summable`**, **`holeZeta_hasProd`**: `holeZeta s = ∏_p ∏_{k ≥ 0} (1 − e^{−(s+k) ℓ₀(p)})` converges absolutely,
  and is nonzero, for `Re s > 1/3`: a third of the way to the line where the tree's full product converges (`Re s > 1`),
  because the holes' lengths grow at least like `3 log p`. For `Re s > 1` it is the sub-product of `selbergZeta` of
  `hole_subproduct`.

**Observed by computation, not proved.** The bound `ℓ₀(p) ≥ 3 log p − log 4` is far from the truth for most primes: the
fundamental units `s₁ + u₁ √N` are mostly huge (at `p = 13` already `> 10¹²`), so the true abscissa of `holeZeta` is likely `0`;
whether infinitely many primes have `u₁` small enough to keep it above `0` is not decided here. Its logarithmic derivative is
`Σ_p Σ_n ℓ₀(p) e^{−n s ℓ₀(p)}/(1 − e^{−n ℓ₀(p)})` term by term (`OrbitSelberg.hasSum_levels`), a Dirichlet series over primes in
the frequencies `ℓ₀(p) = 2 log μ_p` (not in `log p`): `e^{−s ℓ₀(p)} = μ_p^{−2s}`; this file does not differentiate under the
product.

**Triviality check.** The convergence is not inherited from `selbergZeta` (which is only known for `Re s > 1`): it is proved from
the lower bound on the holes' lengths, which uses the arithmetic of the axis (`N E² = 4p(p + 1)²`).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TorusJoins

open Real Filter Set RH.BilliardBound RH.GravityLaw RH.GravityLaw.HoleBilliard RH.GravityLaw.ClassicalLimit

variable {p : ℕ}

/-- `p³ ≤ 4 N(p)`. -/
theorem axN_ge (hp : p.Prime) : (p : ℝ) ^ 3 ≤ 4 * axN p := by
  have h := axN_E hp
  have hE : axE p ≤ 4 := by unfold axE; split_ifs <;> norm_num
  have hE0 := (ax_facts hp).2.2.2.1
  have hN := axN_pos hp
  have h1 : (p : ℤ) ^ 3 ≤ 4 * axN p := by
    have h2 : axE p ^ 2 ≤ 16 := by nlinarith
    have h3 : axN p * axE p ^ 2 ≤ axN p * 16 := mul_le_mul_of_nonneg_left h2 hN.le
    have hp0 : (0 : ℤ) ≤ p := by positivity
    nlinarith
  exact_mod_cast h1

/-- **The primitive length is at least `log N`.** -/
theorem len_ge_logN (hp : p.Prime) : Real.log (axN p) ≤ len (holeOrb hp) := by
  rw [len_holeOrb, arcosh_eps]
  have hN : (0 : ℝ) < axN p := by exact_mod_cast axN_pos hp
  have hx : (0 : ℝ) < (eps hp).x := by exact_mod_cast (eps_fund hp).x_pos
  have hy : (1 : ℝ) ≤ (eps hp).y := by exact_mod_cast (eps_fund hp).2.1
  have hμ : √(axN p : ℝ) ≤ holeMu hp := by
    unfold holeMu
    have := Real.sqrt_nonneg (axN p : ℝ)
    nlinarith
  have e : Real.log (axN p) = 2 * Real.log (√(axN p : ℝ)) := by rw [Real.log_sqrt hN.le]; ring
  rw [e]
  have := Real.log_le_log (Real.sqrt_pos.2 hN) hμ
  linarith

/-- **`ℓ₀(p) ≥ 3 log p − log 4` and `ℓ₀(p) ≥ log 2`.** -/
theorem len_ge (hp : p.Prime) :
    3 * Real.log p - Real.log 4 ≤ len (holeOrb hp) ∧ Real.log 2 ≤ len (holeOrb hp) := by
  have hN : (0 : ℝ) < axN p := by exact_mod_cast axN_pos hp
  have hp1 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 := axN_ge hp
  have h2 := len_ge_logN hp
  have h3 : Real.log ((p : ℝ) ^ 3) ≤ Real.log (4 * axN p) := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul (by norm_num) hN.ne'] at h3
  refine ⟨by push_cast at h3; linarith, ?_⟩
  have h5 : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp1 3
  have h4 : (2 : ℝ) ≤ axN p := by linarith
  have := Real.log_le_log (by norm_num) h4
  linarith

/-- The logarithm of a factor as a sum over the turns, for `Re s > 0`. -/
theorem hasSum_log_factor' {s : ℂ} (hs : 0 < s.re) (O : Orb) (k : ℕ) :
    HasSum (fun r : ℕ => term s ((O, r), k)) (-Complex.log (factor s (O, k))) := by
  have h1 : ‖Complex.exp (-((s + k) * (len O : ℝ)))‖ < 1 := norm_exp_lt_one O (by simp; positivity)
  have h2 := Complex.hasSum_taylorSeries_neg_log h1
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h3
  refine h3.congr_fun fun r => ?_
  rw [term, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem factor_ne_zero' {s : ℂ} (hs : 0 < s.re) (q : Orb × ℕ) : factor s q ≠ 0 := by
  intro h
  have h1 := norm_exp_lt_one q.1 (w := s + q.2) (by simp; positivity)
  have h2 : Complex.exp (-((s + q.2) * (len q.1 : ℝ))) = 1 := (sub_eq_zero.1 h).symm
  rw [h2, norm_one] at h1
  exact lt_irrefl _ h1

/-- **The triple series of the prime holes converges absolutely for `Re s > 1/3`.** -/
theorem holeZeta_summable {s : ℂ} (hs : 1 / 3 < s.re) :
    Summable fun x : (Nat.Primes × ℕ) × ℕ => ‖term s ((holeOrb x.1.1.2, x.2), x.1.2)‖ := by
  set σ := s.re with hσdef
  have hσ : 0 < σ := by linarith
  set c := Real.log 2
  have hc : 0 < c := Real.log_pos one_lt_two
  let a : Nat.Primes → ℝ := fun P => (4 : ℝ) ^ σ * ((P.1 : ℕ) : ℝ) ^ (-(3 * σ))
  have ha : Summable a := by
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ (-(3 * σ)) := Real.summable_nat_rpow.2 (by linarith)
    exact (h1.comp_injective Subtype.val_injective).mul_left _
  have hb : Summable fun r : ℕ => Real.exp (-(σ * c)) ^ r :=
    summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.2 (by nlinarith))
  have hk : Summable fun k : ℕ => Real.exp (-c) ^ k :=
    summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.2 (by linarith))
  have hak : Summable fun y : Nat.Primes × ℕ => a y.1 * Real.exp (-c) ^ y.2 :=
    ha.mul_of_nonneg hk (fun P => by positivity) (fun k => by positivity)
  have hall : Summable fun x : (Nat.Primes × ℕ) × ℕ => (a x.1.1 * Real.exp (-c) ^ x.1.2) * Real.exp (-(σ * c)) ^ x.2 :=
    hak.mul_of_nonneg hb (fun y => by positivity) (fun r => by positivity)
  refine hall.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_)
  obtain ⟨⟨P, k⟩, r⟩ := x
  simp only
  set ℓ := len (holeOrb P.2) with hℓdef
  obtain ⟨hl1, hl2⟩ := len_ge P.2
  have hP : (0 : ℝ) < (P.1 : ℕ) := by exact_mod_cast P.2.pos
  have e1 : ‖term s ((holeOrb P.2, r), k)‖ ≤ Real.exp (-((r + 1) * ((σ + k) * ℓ))) := by
    rw [norm_term]
    exact div_le_self (Real.exp_pos _).le (by simp)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e2 : Real.exp (-((r + 1) * ((σ + k) * ℓ))) ≤ Real.exp (-(σ * ℓ) + r * (-(σ * c)) + k * (-c)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : σ * c ≤ σ * ℓ := mul_le_mul_of_nonneg_left hl2 hσ.le
    nlinarith [mul_nonneg hr hk0, mul_nonneg (mul_nonneg hr hk0) (hc.le.trans hl2)]
  have e3 : Real.exp (-(σ * ℓ) + r * (-(σ * c)) + k * (-c)) =
      Real.exp (-(σ * ℓ)) * Real.exp (-(σ * c)) ^ r * Real.exp (-c) ^ k := by
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  have e4 : Real.exp (-(σ * ℓ)) ≤ a P := by
    have ha' : a P = Real.exp (σ * Real.log 4 - 3 * σ * Real.log (P.1 : ℕ)) := by
      simp only [a]
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hP, ← Real.exp_add]
      congr 1; ring
    rw [ha']
    refine Real.exp_le_exp.2 ?_
    nlinarith
  calc ‖term s ((holeOrb P.2, r), k)‖ ≤ Real.exp (-(σ * ℓ)) * Real.exp (-(σ * c)) ^ r * Real.exp (-c) ^ k := by
        rw [← e3]; exact e1.trans e2
    _ ≤ a P * Real.exp (-(σ * c)) ^ r * Real.exp (-c) ^ k := by gcongr
    _ = (a P * Real.exp (-c) ^ k) * Real.exp (-(σ * c)) ^ r := by ring

/-- **The zeta function of the prime holes**: `∏_p ∏_{k ≥ 0} (1 − e^{−(s+k) ℓ₀(p)})`. -/
def holeZeta (s : ℂ) : ℂ := ∏' x : Nat.Primes × ℕ, factor s (holeOrb x.1.2, x.2)

/-- **The product converges, to a nonzero value, for `Re s > 1/3`.** -/
theorem holeZeta_hasProd {s : ℂ} (hs : 1 / 3 < s.re) :
    HasProd (fun x : Nat.Primes × ℕ => factor s (holeOrb x.1.2, x.2)) (holeZeta s) ∧ holeZeta s ≠ 0 := by
  have hσ : 0 < s.re := by linarith
  have hsum := (holeZeta_summable hs).of_norm
  have h1 := hsum.hasSum.prod_fiberwise fun b => hasSum_log_factor' hσ (holeOrb b.1.2) b.2
  have h2 : HasProd (fun x : Nat.Primes × ℕ => factor s (holeOrb x.1.2, x.2))
      (Complex.exp (-(∑' x : (Nat.Primes × ℕ) × ℕ, term s ((holeOrb x.1.1.2, x.2), x.1.2)))) := by
    refine h1.neg.cexp.congr_fun fun x => ?_
    simp only [Function.comp, neg_neg]
    exact (Complex.exp_log (factor_ne_zero' hσ _)).symm
  have h3 : holeZeta s = _ := h2.tprod_eq
  refine ⟨h3 ▸ h2, ?_⟩
  rw [h3]; exact Complex.exp_ne_zero _

end RH.TorusJoins

#print axioms RH.TorusJoins.axN_ge
#print axioms RH.TorusJoins.len_ge_logN
#print axioms RH.TorusJoins.len_ge
#print axioms RH.TorusJoins.hasSum_log_factor'
#print axioms RH.TorusJoins.holeZeta_summable
#print axioms RH.TorusJoins.holeZeta_hasProd
