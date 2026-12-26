import Vendor.Whole.Dec25.PositiveGeometry.AssociahedronHecke
import Vendor.Whole.Dec25.SpinCharacters.HurwitzMoments
import Vendor.Whole.Dec25.SpinCharacters.Pairs
import Vendor.Whole.Dec25.EichlerLink.Check

/-!
# The associahedron counts the Hurwitz quaternions, up to the first cusp form

Tom, 2026-12-25: "so prove it".

There are `24(p + 1)` Hurwitz quaternions `x` of norm `p`, `p` an odd prime (the tree's `RH.DLadder.Four.S p`), and `N(x − 1)` is an
integer: the squared distance from `x` to the identity, the Hecke gap `p + 1 − tr x` of that half step
(`nrm_sub_one`; for integer quaternions this is ym_gap's `QuaternionLadder.rotEnergy_eq_normSq`).

* **`sum_nrm_sub_one_pow`**: for every odd prime `p` and every `n ≤ 5`,
  `Σ_{N x = p} N(x − 1)ⁿ = 24 (p + 1) · Σ_F (p − 1)^{dim F}`, the sum over the faces `F` of the associahedron of the `(n + 3)`-gon.
  No hypothesis.
* **`sum_nrm_sub_one_pow_six`**: at `n = 6` the two sides differ by exactly `heckeTr 6 p`, and **`sum_nrm_sub_one_pow_six_form`**:
  that is `24 a(p)` for one normalized Hecke eigenform of weight 8 on `Γ₀(2)`. `six_ne`: at `p = 3` the difference is `288`, not zero.

**Why.** Multiplication by the gap is tridiagonal on the characters `χ_k`, so the `n`-th power of the gap reaches `χ_n` and no further.
Over the quaternions of norm `p` the mean of `χ_k` is that of Haar's measure exactly when there is no cusp form of weight `k + 2` on
`Γ₀(2)` seen by the Hurwitz units: for `k ≤ 5` there is none (`RH.SpinCharacters.hurwitzMean_eq_zero`), at `k = 6` there is one. And Haar's
moments of the gap are the faces of the associahedron (`faces_weight_eq_moment`).

**Used by name.** `RH.SpinCharacters.hurwitzMean`, `hurwitzMean_one`, `hurwitzMean_eq_zero`, `hurwitzMean_su2Char`, `hurwitzMean_sub`,
`hurwitzMean_smul`, `two_sqrt_mul_cos_hurwitzAngle`, `card_S_odd`; `RH.EichlerHurwitz.htr`, `heckeTr`; `RH.EichlerLink.eichler_link_one`,
`invDim_checks`, `heckeTr_six_three`; `faces_weight_eq_moment`, `mom_zero`, `mom_succ_zero`, `mom_succ_succ` of `AssociahedronHecke`.

The instances: as in `HurwitzMoments` (grh-compact's `Classical.decEq` erased).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.PositiveGeometry

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four RH.SpinCharacters Finset CongruenceSubgroup UpperHalfPlane
open RH.BoostRotation (su2Char su2Char_zero su2Char_one su2Char_succ_succ)
open LadderGap (rotEnergy)
open scoped Quaternion

/-! ## 1. The gap of a Hurwitz quaternion -/

/-- **`N(x − 1) = N(x) − tr x + 1`** in the Hurwitz order. -/
theorem nrm_sub_one (x : ℌ) : ((nrm (x - 1) : ℕ) : ℤ) = nrm x - htr x + 1 := by
  have h : ((nrm (x - 1) : ℕ) : ℚ) = nrm x - ((htr x : ℤ) : ℚ) + 1 := by
    have h1 : ((x - 1 : ℌ) : ℍ[ℚ]) = (x : ℍ[ℚ]) - 1 := rfl
    rw [nrm_cast, nrm_cast, htr_cast, h1]
    generalize (x : ℍ[ℚ]) = a
    rw [Quaternion.normSq_def', Quaternion.normSq_def']
    have e0 : (a - 1).re = a.re - 1 := rfl
    have e1 : (a - 1).imI = a.imI - 0 := rfl
    have e2 : (a - 1).imJ = a.imJ - 0 := rfl
    have e3 : (a - 1).imK = a.imK - 0 := rfl
    rw [e0, e1, e2, e3]
    ring
  exact_mod_cast h

/-- The gap at the class angle of `x` is `N(x − 1)`. -/
theorem rotEnergy_hurwitz {p : ℕ} (hp : 0 < p) {x : ℌ} (hx : x ∈ S p) :
    rotEnergy p (hurwitzAngle p x) = ((nrm (x - 1) : ℕ) : ℝ) := by
  have h : ((nrm (x - 1) : ℕ) : ℝ) = ((p : ℝ) - ((htr x : ℤ) : ℝ) + 1) := by
    have h1 := nrm_sub_one x
    rw [mem_S.mp hx] at h1
    exact_mod_cast h1
  unfold rotEnergy
  rw [two_sqrt_mul_cos_hurwitzAngle hp hx, h]
  ring

/-! ## 2. The moments over the quaternions of norm `p` -/

/-- The mean over the Hurwitz quaternions of norm `p` of the gap to the `n`, against `χ_k`. -/
def momH (p n k : ℕ) : ℝ := hurwitzMean p fun θ => rotEnergy p θ ^ n * su2Char k θ

theorem momH_zero (p k : ℕ) : momH p 0 k = hurwitzMean p (su2Char k) := by simp [momH]

theorem momH_succ_zero (p n : ℕ) : momH p (n + 1) 0 = ((p : ℝ) + 1) * momH p n 0 - √(p : ℝ) * momH p n 1 := by
  unfold momH
  rw [← hurwitzMean_smul, ← hurwitzMean_smul, ← hurwitzMean_sub]
  congr 1
  funext θ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, su2Char_zero, su2Char_one, pow_succ]
  unfold rotEnergy
  ring

theorem momH_succ_succ (p n k : ℕ) :
    momH p (n + 1) (k + 1) = ((p : ℝ) + 1) * momH p n (k + 1) - √(p : ℝ) * (momH p n (k + 2) + momH p n k) := by
  unfold momH
  rw [← hurwitzMean_add, ← hurwitzMean_smul, ← hurwitzMean_smul, ← hurwitzMean_sub]
  congr 1
  funext θ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, su2Char_succ_succ, pow_succ]
  unfold rotEnergy
  ring

/-- Below the first cusp form the quaternions of norm `p` have Haar's moments. -/
theorem momH_eq_mom {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ∀ n k : ℕ, n + k ≤ 5 → momH p n k = mom p n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [momH_zero, mom_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [if_pos rfl, hurwitzMean_one hp hp2]
    · rw [if_neg hk0.ne']
      refine hurwitzMean_eq_zero ?_ hp hp2
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (by decide)
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · rw [momH_succ_zero, mom_succ_zero, ih 0 (by omega), ih 1 (by omega)]
    · rw [momH_succ_succ, mom_succ_succ, ih (k + 1) (by omega), ih (k + 2) (by omega), ih k (by omega)]

/-- At total degree six the difference is the mean of `χ_6`, carried down by `n` steps. -/
theorem momH_six {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ∀ n k : ℕ, n + k = 6 →
    momH p n k = mom p n k + (-√(p : ℝ)) ^ n * hurwitzMean p (su2Char 6) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 6 := by omega
    rw [momH_zero, mom_zero]
    simp
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · rw [momH_succ_zero, mom_succ_zero, momH_eq_mom hp hp2 n 0 (by omega), ih 1 (by omega)]
      ring
    · rw [momH_succ_succ, mom_succ_succ, momH_eq_mom hp hp2 n (k + 1) (by omega), ih (k + 2) (by omega),
        momH_eq_mom hp hp2 n k (by omega)]
      ring

/-- The sum of `N(x − 1)ⁿ` is `24(p + 1)` times the mean. -/
theorem sum_eq_momH {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    ∑ x ∈ S p, ((nrm (x - 1) : ℕ) : ℝ) ^ n = 24 * ((p : ℝ) + 1) * momH p n 0 := by
  have hc := card_S_pos hp hp2
  rw [← card_S_odd hp hp2, momH, hurwitzMean, mul_div_cancel₀ _ hc.ne']
  refine sum_congr rfl fun x hx => ?_
  rw [rotEnergy_hurwitz hp.pos hx, su2Char_zero, mul_one]

theorem mom_eq_faces (p n : ℕ) : mom p n 0 = ∑ F ∈ faces (n + 1), ((p : ℝ) - 1) ^ F.dim := by
  rw [faces_weight_eq_moment (Nat.cast_nonneg p)]
  simp only [mom, su2Char_zero, mul_one]

/-! ## 3. The count -/

/-- **The associahedron counts the Hurwitz quaternions.** For every odd prime `p` and `n ≤ 5`,
`Σ_{N x = p} N(x − 1)ⁿ = 24 (p + 1) Σ_F (p − 1)^{dim F}`, over the faces of the associahedron of the `(n + 3)`-gon. -/
theorem sum_nrm_sub_one_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ} (hn : n ≤ 5) :
    ∑ x ∈ S p, ((nrm (x - 1) : ℕ) : ℤ) ^ n = 24 * ((p : ℤ) + 1) * ∑ F ∈ faces (n + 1), ((p : ℤ) - 1) ^ F.dim := by
  have h := sum_eq_momH hp hp2 n
  rw [momH_eq_mom hp hp2 n 0 (by omega), mom_eq_faces] at h
  apply Int.cast_injective (α := ℝ)
  push_cast
  exact h

/-- **At `n = 6` the difference is the Hecke trace of spin three.** -/
theorem sum_nrm_sub_one_pow_six {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ x ∈ S p, ((nrm (x - 1) : ℕ) : ℤ) ^ 6
      = 24 * ((p : ℤ) + 1) * ∑ F ∈ faces (6 + 1), ((p : ℤ) - 1) ^ F.dim + heckeTr 6 p := by
  have h := sum_eq_momH hp hp2 6
  rw [momH_six hp hp2 6 0 rfl, mom_eq_faces, hurwitzMean_su2Char 6 hp hp2] at h
  have hs : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have key : ∀ A T : ℝ, 24 * ((p : ℝ) + 1) * (A + (-√(p : ℝ)) ^ 6 * (T / (24 * ((p : ℝ) + 1) * √(p : ℝ) ^ 6)))
      = 24 * ((p : ℝ) + 1) * A + T := by
    intro A T
    have h6 : (-√(p : ℝ)) ^ 6 = √(p : ℝ) ^ 6 := by ring
    rw [h6, mul_add]
    congr 1
    field_simp
  rw [key] at h
  apply Int.cast_injective (α := ℝ)
  push_cast
  exact h

/-- **The first departure is a cusp form**: one normalized Hecke eigenform of weight 8 on `Γ₀(2)` gives the difference `24 a(p)` at every
odd prime. -/
theorem sum_nrm_sub_one_pow_six_form :
    ∃ g : CuspForm (Gamma0 2) (((6 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((6 : ℕ) : ℤ) + 2) 2 g ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 →
        ((∑ x ∈ S p, ((nrm (x - 1) : ℕ) : ℤ) ^ 6 : ℤ) : ℂ)
          = ((24 * ((p : ℤ) + 1) * ∑ F ∈ faces (6 + 1), ((p : ℤ) - 1) ^ F.dim : ℤ) : ℂ) + 24 * (qExpansion 1 g).coeff p := by
  obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 6) (by norm_num) invDim_checks.1
  refine ⟨g, hg, fun p hp hp2 => ?_⟩
  rw [sum_nrm_sub_one_pow_six hp hp2, Int.cast_add, hc p]

/-- The departure is real: at `p = 3` it is `288`. -/
theorem six_ne : ∑ x ∈ S 3, ((nrm (x - 1) : ℕ) : ℤ) ^ 6
    ≠ 24 * (((3 : ℕ) : ℤ) + 1) * ∑ F ∈ faces (6 + 1), (((3 : ℕ) : ℤ) - 1) ^ F.dim := by
  intro h
  rw [sum_nrm_sub_one_pow_six Nat.prime_three (by norm_num), heckeTr_six_three] at h
  exact absurd (add_eq_left.mp h) (by norm_num)

end RH.PositiveGeometry

#print axioms RH.PositiveGeometry.sum_nrm_sub_one_pow
#print axioms RH.PositiveGeometry.sum_nrm_sub_one_pow_six
#print axioms RH.PositiveGeometry.sum_nrm_sub_one_pow_six_form
#print axioms RH.PositiveGeometry.six_ne
