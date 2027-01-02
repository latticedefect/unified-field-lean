import Vendor.Whole.Dec18.TurokCmHartnollMp.EtaExpansion
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTauWire
import Vendor.Whole.Jan01.OneTheory.DeltaRoot
import Vendor.Whole.Jan02.FourRungs.Codes

/-!
# Compression by a prime: the pattern of eight is all light, and at twenty-four a mass enters

Tom, 2027-01-02: "interference of the codes and relativistic compression", "keep chasing this".

**What the tree had**, used by name. The bright points of a code of length 8 count the primes (`RH.FourRungs.bright_counts_primes`, join 1117). Hecke's `p + 1` matrices at `p` are a boost by `log p`, a shear and a scale `p` (`RH.NightLight.HeckeBoost.hecke_is_boost`); on the `q`-coefficients of a form of weight `k` they act as `a(pm) + p^{k−1} a(m/p)`.
For a code of length 24 the shells are Leech's plus the number of roots times `τ` (`RH.PlaneJoins.rA_twentyfour`), and Leech's are `(65520/691)(σ₁₁ − τ)` (`RH.LeechLock.leech_coeff`). Deligne's bound on constantterm/gln's accepted statements (`RH.GLnGalois.deligneBound_of_gln`). What is left of staying against a step (`RH.FourRungs.left`, join 1113).

* **`sigma_hecke`**: `σ_k(pm) + p^k σ_k(m/p) = (1 + p^k) σ_k(m)`, the second term only when `p ∣ m`.
* **`bright_compress`**: so for every doubly-even self-dual code of length 8, Hecke's step at any prime gives the bright pattern back, times `1 + p³`: squeezed by `p` and sheared `p` ways it is what it was. `1 + p³` is light's value: the pattern of eight is all light.
* **`leech_at_prime`**: the Leech lattice has `(65520/691)(1 + p¹¹ − τ(p))` vectors of the `p`-th shell.
* **`leech_is_mass`**: with Deligne's bound that is `(65520/691)‖1 − α‖²`, `α` the Frobenius of `Δ`, `‖α‖² = p¹¹`: the points of the Leech lattice at a prime are what is left of staying against the step of `Δ`, as the points of a curve are against its Frobenius (`points_are_left`). So they lie between `(65520/691)(p^{11/2} − 1)²` and `(65520/691)(p^{11/2} + 1)²`.
* **`code24_split`**: for every doubly-even self-dual code of length 24 with `r` roots, the `p`-th shell is `r (1 + p¹¹) + (65520/691 − r) ‖1 − α‖²`: light, weighted by the roots, and mass. `golay_split`: 48 roots. `leech_is_mass_gln`, `code24_split_gln`: on gln's statements.

**What it teaches.** Lengths 8 and 16 have no room for a cusp form, and their patterns are pure light: every prime's compression returns them. At 24 there is room for one, `Δ`, and it enters as a mass: its Frobenius is a step of size `p^{11/2}` that never cancels against staying. Leech's lattice, with no roots, is that mass alone.

**Triviality check.** `sigma_hecke` is the multiplicativity of `σ`; the split is `rA_twentyfour` with `σ₁₁(p) = 1 + p¹¹` and `τ(p) = 2 Re α`. New is the reading of the counts as light and mass by the law of join 1113.

**What it is not.** That Hecke's operator on forms is the boost of space-time acting on the lattice: the coefficients are related here, and `hecke_is_boost` is about the matrices; nothing joins the two actions (`Boost.lean` has the same matrices acting on `τ`, and the theta function given back). A physical mass.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open Finset Matrix RH.PlaneJoins RH.OpenAIERH.Tensor RH.LeechLattice UpperHalfPlane
open ArithmeticFunction (sigma)

/-! ## 1. Compression of the pattern of eight -/

theorem geom_succ (P : ℕ) (j : ℕ) : 1 + P * ∑ i ∈ range (j + 1), P ^ i = ∑ i ∈ range (j + 2), P ^ i := by
  rw [sum_range_succ' _ (j + 1), mul_sum, add_comm]
  simp only [pow_succ, pow_zero, mul_comm P]

theorem sigma_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) : sigma k (p ^ j) = ∑ i ∈ range (j + 1), (p ^ k) ^ i := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  exact sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]

/-- **Hecke's relation for `σ`.** -/
theorem sigma_hecke (k : ℕ) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    sigma k (p * m) + (if p ∣ m then p ^ k * sigma k (m / p) else 0) = (1 + p ^ k) * sigma k m := by
  obtain ⟨e, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have cop : ∀ j, Nat.Coprime (p ^ j) b := fun j => Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hb)
  have mul : ∀ j, sigma k (p ^ j * b) = sigma k (p ^ j) * sigma k b := fun j => ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop j)
  have e1 : p * (p ^ e * b) = p ^ (e + 1) * b := by ring
  rw [e1, mul, mul]
  rcases e with _ | e
  · have nd : ¬ p ∣ p ^ 0 * b := by simpa using hb
    rw [if_neg nd, sigma_pow k hp, sigma_pow k hp, add_zero]
    all_goals simp [sum_range_succ]
  · have d : p ∣ p ^ (e + 1) * b := Dvd.dvd.mul_right (dvd_pow_self p e.succ_ne_zero) b
    have q : p ^ (e + 1) * b / p = p ^ e * b := by
      rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
    rw [if_pos d, q, mul, sigma_pow k hp, sigma_pow k hp, sigma_pow k hp]
    rw [← geom_succ (p ^ k) (e + 1), ← geom_succ (p ^ k) e]
    ring

variable {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)}

/-- **The pattern of eight is all light**: Hecke's step at any prime gives it back, times `1 + p³`. -/
theorem bright_compress (h : TypeII gen 1) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) :
    (brightShell gen (p * m)).ncard + (if p ∣ m then p ^ 3 * (brightShell gen (m / p)).ncard else 0) = (1 + p ^ 3) * (brightShell gen m).ncard := by
  have hpm : 1 ≤ p * m := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp.ne_zero (by omega))
  rw [bright_shell h hpm, bright_shell h hm]
  have s := sigma_hecke 3 hp (m := m) (by omega)
  split_ifs with hd
  · have hq : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    rw [bright_shell h hq]
    rw [if_pos hd] at s
    calc 240 * sigma 3 (p * m) + p ^ 3 * (240 * sigma 3 (m / p)) = 240 * (sigma 3 (p * m) + p ^ 3 * sigma 3 (m / p)) := by ring
      _ = _ := by rw [s]; ring
  · rw [if_neg hd, add_zero] at s
    rw [add_zero, s]; ring

/-! ## 2. Twenty-four: the mass of `Δ` -/

theorem tau_cast {p : ℕ} (hp : p.Prime) : (RH.Rank16Holonomy.tau p : ℂ) = RH.LeechLock.tau p :=
  (RH.EtaExpansion.tauLink p hp.pos).trans (RH.HeckeTau.leech_tau_eq p).symm

theorem sigma_prime (k : ℕ) {p : ℕ} (hp : p.Prime) : sigma k p = 1 + p ^ k := by
  have h := sigma_pow k hp 1
  rw [pow_one] at h
  rw [h]; simp [sum_range_succ]

/-- **Leech's lattice at a prime**: `(65520/691)(1 + p¹¹ − τ(p))` vectors in the `p`-th shell. -/
theorem leech_at_prime {p : ℕ} (hp : p.Prime) :
    (qExpansion 1 RH.LeechLock.ThetaLeech).coeff p = 65520 / 691 * (1 + (p : ℂ) ^ 11 - (RH.Rank16Holonomy.tau p : ℂ)) := by
  rw [RH.LeechLock.leech_coeff hp.ne_zero, sigma_prime 11 hp, tau_cast hp]; push_cast; ring

/-- The Frobenius of `Δ` at `p`, with Deligne's bound: a step of size `p^{11/2}` whose trace is `τ(p)`. -/
theorem delta_step (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    ∃ α : ℂ, ‖α‖ ^ 2 = (p : ℝ) ^ 11 ∧ 2 * α.re = (RH.Rank16Holonomy.tau p : ℝ) ∧ (1 + (p : ℂ) ^ 11 - (RH.Rank16Holonomy.tau p : ℂ)) = ((left α : ℝ) : ℂ) := by
  have hb : ((RH.Rank16Holonomy.tau p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by exact_mod_cast RH.MatterFlip.sq_le_of_deligne hD hp
  obtain ⟨α, h1, h2⟩ := turn_of_band hb
  refine ⟨α, h1, h2, ?_⟩
  rw [left_eq, h1, h2]; push_cast; ring

/-- **The points of Leech's lattice at a prime are the mass of `Δ`**: what is left of staying against its Frobenius, times `65520/691`, between `(65520/691)(p^{11/2} ∓ 1)²`. -/
theorem leech_is_mass (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    ∃ α : ℂ, ‖α‖ ^ 2 = (p : ℝ) ^ 11 ∧ 2 * α.re = (RH.Rank16Holonomy.tau p : ℝ) ∧
      (qExpansion 1 RH.LeechLock.ThetaLeech).coeff p = 65520 / 691 * ((left α : ℝ) : ℂ) ∧
      (√((p : ℝ) ^ 11) - 1) ^ 2 ≤ left α ∧ left α ≤ (√((p : ℝ) ^ 11) + 1) ^ 2 := by
  obtain ⟨α, h1, h2, h3⟩ := delta_step hD hp
  exact ⟨α, h1, h2, by rw [leech_at_prime hp, h3], (left_bounds h1).1, (left_bounds h1).2⟩

/-- **A code of length 24 at a prime**: light, weighted by its roots, and the mass of `Δ`. -/
theorem code24_split (h : TypeII gen 3) (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    ∃ α : ℂ, ‖α‖ ^ 2 = (p : ℝ) ^ 11 ∧ 2 * α.re = (RH.Rank16Holonomy.tau p : ℝ) ∧
      (rA gen p : ℂ) = (rA gen 1 : ℂ) * (1 + (p : ℂ) ^ 11) + (65520 / 691 - (rA gen 1 : ℂ)) * ((left α : ℝ) : ℂ) := by
  obtain ⟨α, h1, h2, h3⟩ := delta_step hD hp
  refine ⟨α, h1, h2, ?_⟩
  rw [rA_twentyfour h, leech_at_prime hp, ← tau_cast hp, h3]
  have e : (RH.Rank16Holonomy.tau p : ℂ) = 1 + (p : ℂ) ^ 11 - ((left α : ℝ) : ℂ) := by rw [← h3]; ring
  rw [e]; ring

/-- **Golay's code**: 48 roots of light, and the rest mass. -/
theorem golay_split (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    ∃ α : ℂ, ‖α‖ ^ 2 = (p : ℝ) ^ 11 ∧ (rA golayLeech p : ℂ) = 48 * (1 + (p : ℂ) ^ 11) + (65520 / 691 - 48) * ((left α : ℝ) : ℂ) := by
  obtain ⟨α, h1, -, h3⟩ := code24_split typeII_golay hD hp
  rw [roots_twentyfour.1] at h3
  exact ⟨α, h1, by exact_mod_cast h3⟩

/-- `leech_is_mass` on constantterm/gln's accepted statements. -/
theorem leech_is_mass_gln (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan) {p : ℕ} (hp : p.Prime) :
    ∃ α : ℂ, ‖α‖ ^ 2 = (p : ℝ) ^ 11 ∧ 2 * α.re = (RH.Rank16Holonomy.tau p : ℝ) ∧
      (qExpansion 1 RH.LeechLock.ThetaLeech).coeff p = 65520 / 691 * ((left α : ℝ) : ℂ) ∧
      (√((p : ℝ) ^ 11) - 1) ^ 2 ≤ left α ∧ left α ≤ (√((p : ℝ) ^ 11) + 1) ^ 2 :=
  leech_is_mass (RH.GLnGalois.deligneBound_of_gln hR hT) hp

/-- `code24_split` on constantterm/gln's accepted statements. -/
theorem code24_split_gln (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan) (h : TypeII gen 3) {p : ℕ} (hp : p.Prime) :
    ∃ α : ℂ, ‖α‖ ^ 2 = (p : ℝ) ^ 11 ∧ 2 * α.re = (RH.Rank16Holonomy.tau p : ℝ) ∧
      (rA gen p : ℂ) = (rA gen 1 : ℂ) * (1 + (p : ℂ) ^ 11) + (65520 / 691 - (rA gen 1 : ℂ)) * ((left α : ℝ) : ℂ) :=
  code24_split h (RH.GLnGalois.deligneBound_of_gln hR hT) hp

end RH.FourRungs

#print axioms RH.FourRungs.sigma_hecke
#print axioms RH.FourRungs.bright_compress
#print axioms RH.FourRungs.leech_at_prime
#print axioms RH.FourRungs.leech_is_mass
#print axioms RH.FourRungs.code24_split
#print axioms RH.FourRungs.golay_split
#print axioms RH.FourRungs.leech_is_mass_gln
#print axioms RH.FourRungs.code24_split_gln
