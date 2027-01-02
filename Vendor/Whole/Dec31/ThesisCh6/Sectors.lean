import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec26.LightCoupling.DressedLight
import Vendor.Whole.Dec29.LightMass.LightMass
import Vendor.Whole.Dec31.ThesisCh4.CharPoly

/-!
# Thesis chapter 6 (September text), §6.2.3, §6.3.2, §6.6.5: the cavity and the resolvent, sector by sector

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Items 51, 150 and 59–63 of `dag/plans/2026-12-31_thesis_ch6_lean_todo.md`.

**The join.** The tree has the fifteen eigenvalues twice: as `RH.GapSurvival.spec167` (the spectral theorem for the
mass-symmetrised matrix, the variable of the α map `RH.AlphaDigits.alphaFull` and of `RH.DressedLight.steps`), and as the
roots of the characteristic polynomial, `RH.ThesisCh4.charpoly_roots`: `3`, the golden pair `gp = 1/φ`, `gm = −φ`, and the
twelve roots of `Q_b`. `roots_eq_spec` says these are the same multiset (from `RH.GapSurvival.B167_diag`, `Q_mul_P` and
Mathlib's `charpoly_mul_comm`, `charpoly_diagonal`), so every sum over `spec167` splits into the chapter's three sectors
(`spec_sum`). Nothing here is recomputed: the inputs are `RH.AlphaDigits.sum_pow_spec167` and `sigma_values`.

* **The cavity by sector (§6.2.3 "one polynomial, two evaluations"; §6.6.5 "the backbone is the hyperbolic term").**
  `N_{B₆} = Tr p₆(B) = 144` with `p₆ = T₆₄ = B⁶ − 10B⁴ + 24B² − 8` splits as `144 = 127 + 4 + 13` (`cavity_by_sector`): the
  photon gives `p₆(3) = 127 = σ₁(64)`, the Eisenstein eigenvalue `1 + 2 + ⋯ + 64` of `T₆₄` (`photon_is_sigma64`); on the
  golden pair `p₆(λ) = 1 − 2λ` (from `λ² = 1 − λ`), so the pair gives `2 − 2(−1) = 4` (`golden_p6`); the twelve orbit-b modes
  give `13`. So the cavity is the trace formula's `σ₁(2⁶)` plus the two newforms' `a₆₄`, and the orbit-a polynomial
  `T² + T − 1` enters it only through its own `4`.
* **The resolvent by sector (§6.3.2).** `Tr[B(βI − B)⁻¹] = 3/(β − 3) + (2 − β)/(β² + β − 1) + (βQ_b′(β)/Q_b(β) − 12)`
  for `β > 3` (`resolvent_sectors`): the photon's pole, the golden pair's resolvent (`golden_closed`), and the
  log-derivative of `Q_b` (`wild_logDeriv`). At `β = 137` the photon gives `3/134`, the golden pair `−135/18905`
  (`at_137`), and the whole is in `(0.03187506, 0.03187507)` (`resolvent_137`). Over the two real places of `ℚ(√5)` the
  golden row is `−φ/(β + φ)` and `φ⁻¹/(β − φ⁻¹)` (`golden_places`).

**Physics logic (the chapter's; speculative reading, beyond the derivation).** The resolvent is the lattice's linear response to one flip: the `k`-step term is the
disturbance going out `k` cells and coming back. The photon term is the parabolic mode (the one the Dirichlet wall removes);
the golden term is the root-number-odd sector, and it lowers `α⁻¹` by `135/18905`; the wild term is the even cuspidal
remainder. The response is small because `β` is far above every pole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh6.Sectors

open Matrix Polynomial Real
open RH.GapSurvival (spec167 P167 Q167 Q_mul_P B167_diag)
open RH.ThesisCh4 (gp gm qb charpoly_roots qb_roots_eq)

/-! ## 1. The two spectra are one -/

/-- The two real forms of `B₂(167)` in the tree are one matrix. -/
theorem BR_eq : RH.GapSurvival.BR = RH.ThesisCh4.BR := by
  have h : RH.Thesis.Ramanujan167.brandt167 = RH.Connect.BrandtCharpoly.brandt167 := by decide +kernel
  ext i j; simp [RH.ThesisCh4.BR, RH.GapSurvival.BR, RH.GapSurvival.B167_eq_brandt, h]

/-- **The roots of the characteristic polynomial are the spectral-theorem eigenvalues `spec167`.** -/
theorem roots_eq_spec : RH.ThesisCh4.BR.charpoly.roots = Finset.univ.val.map spec167 := by
  rw [← BR_eq, B167_diag, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Q_mul_P, Matrix.mul_one,
    Matrix.charpoly_diagonal]
  have e : (∏ i, (X - C (spec167 i))) = ((Finset.univ.val.map spec167).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [e, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Every sum over the fifteen eigenvalues splits into the photon, the golden pair and orbit-b.** -/
theorem spec_sum (f : ℝ → ℝ) : ∑ i, f (spec167 i) = f 3 + f gp + f gm + (qb.roots.map f).sum := by
  have h : ∑ i, f (spec167 i) = ((Finset.univ.val.map spec167).map f).sum := by
    rw [Multiset.map_map]; rfl
  rw [h, ← roots_eq_spec, charpoly_roots, Multiset.map_add, Multiset.sum_add]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  ring

/-! ## 2. The golden pair -/

theorem gp_sq : gp ^ 2 = 1 - gp := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold gp; nlinarith [h]

theorem gm_sq : gm ^ 2 = 1 - gm := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold gm; nlinarith [h]

theorem gp_add_gm : gp + gm = -1 := by unfold gp gm; ring

theorem gp_mul_gm : gp * gm = -1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold gp gm; nlinarith [h]

/-- The golden pair is `1/φ` and `−φ`. -/
theorem gp_eq : gp = goldenRatio⁻¹ := by
  rw [inv_goldenRatio]; unfold gp goldenConj; ring

theorem gm_eq : gm = -goldenRatio := by unfold gm goldenRatio; ring

/-! ## 3. The cavity by sector -/

/-- `p₆ = T₆₄` as a polynomial function: `t⁶ − 10t⁴ + 24t² − 8`. -/
def p6 (t : ℝ) : ℝ := t ^ 6 - 10 * t ^ 4 + 24 * t ^ 2 - 8

/-- **`N_{B₆} = Σ p₆(λ) = 144`** over the fifteen eigenvalues (from `RH.AlphaDigits.sum_pow_spec167`). -/
theorem cavity_spec : ∑ i, p6 (spec167 i) = 144 := by
  have e : ∑ i, p6 (spec167 i) =
      ∑ i, spec167 i ^ 6 - 10 * ∑ i, spec167 i ^ 4 + 24 * ∑ i, spec167 i ^ 2 - 8 * 15 := by
    simp only [p6, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]; ring
  obtain ⟨-, -, h2, -, h4, -, h6, -⟩ := RH.AlphaDigits.sigma_values
  rw [e, RH.AlphaDigits.sum_pow_spec167, RH.AlphaDigits.sum_pow_spec167, RH.AlphaDigits.sum_pow_spec167, h2, h4, h6]
  norm_num

/-- The photon's share: `p₆(3) = 127`. -/
theorem photon_p6 : p6 3 = 127 := by norm_num [p6]

/-- `127 = σ₁(64) = 1 + 2 + 4 + ⋯ + 64`: the Eisenstein eigenvalue of `T₆₄`. -/
theorem photon_is_sigma64 : (Nat.divisors 64).sum id = 127 := by decide

/-- **On the golden pair `p₆(λ) = 1 − 2λ`**, so the pair gives `4`. -/
theorem golden_p6 : p6 gp = 1 - 2 * gp ∧ p6 gm = 1 - 2 * gm ∧ p6 gp + p6 gm = 4 := by
  have h1 : p6 gp = 1 - 2 * gp := by
    unfold p6; linear_combination (gp ^ 4 - gp ^ 3 - 8 * gp ^ 2 + 7 * gp + 9) * gp_sq
  have h2 : p6 gm = 1 - 2 * gm := by
    unfold p6; linear_combination (gm ^ 4 - gm ^ 3 - 8 * gm ^ 2 + 7 * gm + 9) * gm_sq
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; linarith [gp_add_gm]

/-- **The cavity by sector: `144 = 127 + 4 + 13`.** The photon `σ₁(64) = 127`, the golden pair `4`, the twelve orbit-b
modes `13`. -/
theorem cavity_by_sector :
    p6 3 = 127 ∧ p6 gp + p6 gm = 4 ∧ (qb.roots.map p6).sum = 13 ∧
      ∑ i, p6 (spec167 i) = p6 3 + (p6 gp + p6 gm) + (qb.roots.map p6).sum := by
  have hs := spec_sum p6
  have hg := golden_p6.2.2
  rw [cavity_spec, photon_p6] at hs
  refine ⟨photon_p6, hg, by linarith, ?_⟩
  rw [spec_sum p6]; ring

/-! ## 4. The resolvent by sector -/

/-- The golden pair's resolvent. -/
def golden (β : ℝ) : ℝ := gp / (β - gp) + gm / (β - gm)

/-- The orbit-b resolvent. -/
def wild (β : ℝ) : ℝ := (qb.roots.map fun t => t / (β - t)).sum

theorem golden_factor (β : ℝ) : (β - gp) * (β - gm) = β ^ 2 + β - 1 := by
  linear_combination (-β) * gp_add_gm + gp_mul_gm

/-- **The golden term in closed form**: `Σ_{λ² + λ − 1 = 0} λ/(β − λ) = (2 − β)/(β² + β − 1)`. -/
theorem golden_closed {β : ℝ} (hp : β ≠ gp) (hm : β ≠ gm) : golden β = (2 - β) / (β ^ 2 + β - 1) := by
  have h1 : β - gp ≠ 0 := sub_ne_zero.2 hp
  have h2 : β - gm ≠ 0 := sub_ne_zero.2 hm
  rw [golden, ← golden_factor, div_add_div _ _ h1 h2, div_left_inj' (mul_ne_zero h1 h2)]
  linear_combination β * gp_add_gm - 2 * gp_mul_gm

theorem gp_lt_three : gp < 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have := Real.sqrt_nonneg 5
  unfold gp; nlinarith

theorem gm_lt_three : gm < 3 := by
  have := Real.sqrt_nonneg 5; unfold gm; linarith

/-- **The golden row over the two real places**: `−φ/(β + φ)` at the matter place `a₂ = −φ` and `φ⁻¹/(β − φ⁻¹)` at the
Galois place `a₂ = 1/φ`. -/
theorem golden_places (β : ℝ) : golden β = goldenRatio⁻¹ / (β - goldenRatio⁻¹) + -goldenRatio / (β + goldenRatio) := by
  rw [golden, gp_eq, gm_eq, sub_neg_eq_add]

/-- A split monic polynomial: `Σ 1/(β − t)` over its roots is `P′(β)/P(β)`. -/
theorem sum_inv_sub_roots (s : Multiset ℝ) {β : ℝ} (hs : ∀ t ∈ s, t ≠ β) :
    (s.map fun t => 1 / (β - t)).sum =
      ((s.map fun a => X - C a).prod.derivative.eval β) / ((s.map fun a => X - C a).prod.eval β) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : β - a ≠ 0 := sub_ne_zero.2 (hs a (Multiset.mem_cons_self a s)).symm
    have hs' : ∀ t ∈ s, t ≠ β := fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    have hQ : (s.map fun a => X - C a).prod.eval β ≠ 0 := by
      rw [eval_multiset_prod, Multiset.map_map]
      apply Multiset.prod_ne_zero
      intro h
      obtain ⟨t, ht, h0⟩ := Multiset.mem_map.1 h
      simp only [Function.comp, eval_sub, eval_X, eval_C] at h0
      exact hs' t ht (by linarith)
    rw [Multiset.map_cons, Multiset.sum_cons, ih hs', Multiset.map_cons, Multiset.prod_cons, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X,
      eval_C]
    field_simp

/-- `Q_b` is monic. -/
theorem qb_monic : qb.Monic := by
  have hZ : RH.ThesisCh4.qbZ.Monic := by unfold RH.ThesisCh4.qbZ; monicity!
  rw [← RH.ThesisCh4.qbZ_map]; exact hZ.map _

/-- `Q_b` splits: it is the product of `X − t` over its twelve real roots. -/
theorem qb_prod : (qb.roots.map fun a => X - C a).prod = qb := by
  apply prod_multiset_X_sub_C_of_monic_of_roots_card_eq qb_monic
  obtain ⟨x, -, hx, -⟩ := qb_roots_eq
  rw [hx, RH.ThesisCh4.qb_natDegree]; simp

theorem qb_roots_lt_three : ∀ t ∈ qb.roots, t < 3 := by
  obtain ⟨x, -, hx, -, -, -, -, h3⟩ := qb_roots_eq
  intro t ht
  rw [hx] at ht
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
  exact (abs_lt.1 (h3 i)).2

theorem sum_div_sub (s : Multiset ℝ) {β : ℝ} (hs : ∀ t ∈ s, t ≠ β) :
    (s.map fun t => t / (β - t)).sum = β * (s.map fun t => 1 / (β - t)).sum - s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : β - a ≠ 0 := sub_ne_zero.2 (hs a (Multiset.mem_cons_self a s)).symm
    rw [Multiset.map_cons, Multiset.sum_cons, ih fun t ht => hs t (Multiset.mem_cons_of_mem ht), Multiset.map_cons,
      Multiset.sum_cons, Multiset.card_cons]
    push_cast
    field_simp
    ring

/-- **The wild term is the log-derivative of `Q_b`**: `Σ t/(β − t) = βQ_b′(β)/Q_b(β) − 12` for `β > 3`. -/
theorem wild_logDeriv {β : ℝ} (hβ : 3 < β) :
    wild β = β * (qb.derivative.eval β / qb.eval β) - 12 := by
  have hne : ∀ t ∈ qb.roots, t ≠ β := fun t ht => by linarith [qb_roots_lt_three t ht]
  have h1 := sum_inv_sub_roots qb.roots hne
  rw [qb_prod] at h1
  have hcard : qb.roots.card = 12 := by
    obtain ⟨x, -, hx, -⟩ := qb_roots_eq; rw [hx]; simp
  rw [wild, sum_div_sub qb.roots hne, h1, hcard]; norm_num

/-- **The resolvent by sector (§6.3.2)**: for `β > 3`,
`Tr[B(βI − B)⁻¹] = 3/(β − 3) + (2 − β)/(β² + β − 1) + (βQ_b′(β)/Q_b(β) − 12)`. -/
theorem resolvent_sectors {β : ℝ} (hβ : 3 < β) :
    RH.DressedLight.steps β = 3 / (β - 3) + (2 - β) / (β ^ 2 + β - 1) + (β * (qb.derivative.eval β / qb.eval β) - 12) ∧
      RH.DressedLight.steps β = RH.LightMass.light β + golden β + wild β := by
  have hs : RH.DressedLight.steps β = 3 / (β - 3) + golden β + wild β := by
    have h := spec_sum (fun t => t / (β - t))
    unfold RH.DressedLight.steps; rw [h, golden, wild]; ring
  refine ⟨?_, by rw [hs]; rfl⟩
  rw [hs, golden_closed (by linarith [gp_lt_three]) (by linarith [gm_lt_three]), wild_logDeriv hβ]

/-- **At `β = 137`**: the photon gives `3/134`, the golden pair `(2 − 137)/(137² + 137 − 1) = −135/18905`. -/
theorem at_137 : (3 : ℝ) / (137 - 3) = 3 / 134 ∧ golden 137 = -135 / 18905 := by
  refine ⟨by norm_num, ?_⟩
  rw [golden_closed (by linarith [gp_lt_three]) (by linarith [gm_lt_three])]; norm_num

/-- **The resolvent at `β = 137`** is in `(0.03187506, 0.03187507)` (chapter: `0.031875065404`), from the tree's walk-series
bounds `RH.AlphaDigits.alphaFull_lower`, `alphaFull_upper` with the traces `σ₁ … σ₆`. -/
theorem resolvent_137 : (0.03187506 : ℝ) < RH.DressedLight.steps 137 ∧ RH.DressedLight.steps 137 < 0.03187507 := by
  obtain ⟨-, s1, s2, s3, s4, s5, s6, -⟩ := RH.AlphaDigits.sigma_values
  have hl := RH.AlphaDigits.alphaFull_lower (β := (137 : ℝ)) (by norm_num) (N := 5) (by decide)
  have hu := RH.AlphaDigits.alphaFull_upper (β := (137 : ℝ)) (by norm_num) (N := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s1, s2, s3, s4, s5, s6] at hl hu
  rw [RH.DressedLight.steps_shift]
  constructor
  · have : (0.03187506 : ℝ) < ((4 : ℤ) : ℝ) / 137 ^ 1 + ((50 : ℤ) : ℝ) / 137 ^ 2 + ((34 : ℤ) : ℝ) / 137 ^ 3 +
        ((278 : ℤ) : ℝ) / 137 ^ 4 + ((284 : ℤ) : ℝ) / 137 ^ 5 := by norm_num
    linarith
  · have : ((4 : ℤ) : ℝ) / 137 ^ 1 + ((50 : ℤ) : ℝ) / 137 ^ 2 + ((34 : ℤ) : ℝ) / 137 ^ 3 + ((278 : ℤ) : ℝ) / 137 ^ 4 +
        ((284 : ℤ) : ℝ) / 137 ^ 5 + ((1844 : ℤ) : ℝ) / (137 ^ 5 * (137 - 3)) < 0.03187507 := by norm_num
    linarith

end RH.ThesisCh6.Sectors
