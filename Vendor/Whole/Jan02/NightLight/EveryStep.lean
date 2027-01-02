import Theorems.Thm_RH_BrandtTower_cusp_bound_full
import Theorems.Thm_RH_BrandtTower_ip_self_re_eq
import Theorems.Thm_RH_BrandtTower_mass_pos

/-!
# Light outruns every other wave at every step, prime or composite

Tom's §9.5.10b: the Eisenstein value of `T_n` is `σ₁(n)`, the cusp values are at most `d(n)√n`, and the gap widens at the composite steps.

**What the tree had**, used by name. The bound `d(n)√n` on the waves at right angles to light, at every `n ≥ 1` (`RH.BrandtTower.cusp_bound_full`, `pairing_bound_full`), light's own value (`photon_eigen`); and that the bound is below `σ₁(n)` for three numbers, `28`, `60`, `210` (`RH.ThesisCh9Sept.CompositeBound.photon_above_bound`).

* **`bound_below_light`**: `d(n)√n < σ₁(n)` for every `n > 1`.
* **`light_above`**: so at every step `n > 1`, for every network of the tree's towers, every wave at right angles to light has `|λ| < σ₁(n)`.
* **`light_alone`**: and for `n` prime to the level, a wave with light's value at the single step `n` is light: the same at every place.

**What it teaches.** The divisors of `n` come in pairs `d`, `n/d`. Light adds the two; a wave can have at most twice their geometric mean `√n`. They agree only for `d = n/d`, and the pair `1, n` never does.

**Triviality check.** `bound_below_light` is the inequality of the two means, pair by pair. Ramanujan's bound at the primes is a field of `RH.BrandtTower`; the tree has such towers (`tower167`).

**What it is not.** For `n` divisible by the level light's value is smaller than `σ₁(n)`, so `light_alone` asks that `n` be prime to it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.EveryStep

open Finset Matrix RH.BrandtTower

/-- **The bound of the other waves is below light, at every step.** -/
theorem bound_below_light {n : ℕ} (hn : 1 < n) : (n.divisors.card : ℝ) * √(n : ℝ) < ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt h0.le
  have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have e1 : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) = ∑ d ∈ n.divisors, (d : ℝ) := by rw [ArithmeticFunction.sigma_one_apply]; push_cast; rfl
  have e2 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) = ∑ d ∈ n.divisors, (d : ℝ) := Nat.sum_div_divisors n fun d => (d : ℝ)
  have key : ∀ d ∈ n.divisors, 2 * √(n : ℝ) ≤ (d : ℝ) + ((n / d : ℕ) : ℝ) ∧ (((d : ℝ) - ((n / d : ℕ) : ℝ)) ≠ 0 → 2 * √(n : ℝ) < (d : ℝ) + ((n / d : ℕ) : ℝ)) := by
    intro d hd
    have h : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have h1 : (0 : ℝ) ≤ (d : ℝ) + ((n / d : ℕ) : ℝ) := by positivity
    constructor
    · refine abs_le_of_sq_le_sq' ?_ h1 |>.2
      nlinarith [sq_nonneg ((d : ℝ) - ((n / d : ℕ) : ℝ))]
    · intro hne
      refine abs_lt_of_sq_lt_sq' ?_ h1 |>.2
      have := pow_pos (abs_pos.2 hne) 2
      rw [sq_abs] at this
      nlinarith
  have h1 : ∑ _d ∈ n.divisors, 2 * √(n : ℝ) < ∑ d ∈ n.divisors, ((d : ℝ) + ((n / d : ℕ) : ℝ)) := by
    refine sum_lt_sum (fun d hd => (key d hd).1) ⟨1, Nat.one_mem_divisors.2 (by omega), (key 1 (Nat.one_mem_divisors.2 (by omega))).2 ?_⟩
    have : (1 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.div_one]; push_cast; linarith
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, e2, ← e1] at h1
  linarith

variable {p : ℕ} (B : RH.BrandtTower p)

theorem ip_pos {w : Fin B.H → ℂ} (h0 : w ≠ 0) : 0 < (B.ip w w).re := by
  have e : B.ip w w = ((∑ i, ‖w i‖ ^ 2 * (B.weight i)⁻¹ : ℝ) : ℂ) := by
    simp only [RH.BrandtTower.ip, eip]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [e, Complex.ofReal_re]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  refine sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (B.weight_pos i).le)) ⟨i, mem_univ _, ?_⟩
  have := B.weight_pos i
  have := norm_pos_iff.2 hi
  positivity

theorem ip_smul (u w : Fin B.H → ℂ) (c : ℂ) : B.ip u (c • w) = c * B.ip u w := by
  simp only [RH.BrandtTower.ip, eip, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

/-- **Every other wave is slower than light, at every step.** -/
theorem light_above {n : ℕ} (hn : 1 < n) {w : Fin B.H → ℂ} (h0 : w ≠ 0) (hw : B.ip (photon B.H) w = 0) {lam : ℂ} (h : B.T n *ᵥ w = lam • w) :
    ‖lam‖ < sigma n := by
  have hp := ip_pos B h0
  have h1 := B.cusp_bound_full n (by omega) w hw
  rw [h, ip_smul, norm_mul] at h1
  have h2 : (B.ip w w).re ≤ ‖B.ip w w‖ := Complex.re_le_norm _
  refine lt_of_le_of_lt ?_ (bound_below_light hn)
  refine le_of_mul_le_mul_right ?_ hp
  exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1

/-- **A wave with light's value at one step is light.** -/
theorem light_alone {n : ℕ} (hn : 1 < n) (hc : Nat.Coprime n p) {v : Fin B.H → ℂ} (h : B.T n *ᵥ v = ((sigma n : ℝ) : ℂ) • v) :
    ∃ c : ℂ, v = c • photon B.H := by
  refine ⟨B.photonCoeff v, ?_⟩
  by_contra hne
  have h0 : B.cusp v ≠ 0 := sub_ne_zero.2 hne
  have hH : 0 < B.H := by
    rcases Nat.eq_zero_or_pos B.H with h1 | h1
    · exact absurd (funext fun i => (Fin.elim0 (h1 ▸ i) : B.cusp v i = 0)) h0
    · exact h1
  have hm := B.mass_pos hH
  have hpp : B.ip (photon B.H) (photon B.H) = (B.mass : ℂ) := by
    simp [RH.BrandtTower.ip, eip, photon, RH.BrandtTower.mass]
  have hw : B.ip (photon B.H) (B.cusp v) = 0 := by
    have e : B.ip (photon B.H) (B.cusp v) = B.ip (photon B.H) v - B.ip (photon B.H) (B.photonCoeff v • photon B.H) := by
      simp only [RH.BrandtTower.ip, eip, cusp, Pi.sub_apply, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hm0 : (B.mass : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [e, ip_smul, hpp, photonCoeff, div_mul_cancel₀ _ hm0, sub_self]
  have hT : B.T n *ᵥ B.cusp v = ((sigma n : ℝ) : ℂ) • B.cusp v := by
    have e := B.photon_eigen n hc
    rw [cusp, mulVec_sub, mulVec_smul, h, e, smul_sub, smul_comm]; rfl
  have h3 := light_above B hn h0 hw hT
  rw [Complex.norm_real, Real.norm_of_nonneg (show (0 : ℝ) ≤ sigma n from Nat.cast_nonneg _)] at h3
  exact lt_irrefl _ h3

end RH.NightLight.EveryStep

#print axioms RH.NightLight.EveryStep.bound_below_light
#print axioms RH.NightLight.EveryStep.light_above
#print axioms RH.NightLight.EveryStep.light_alone
