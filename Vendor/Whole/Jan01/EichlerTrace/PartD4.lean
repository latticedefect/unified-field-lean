import Vendor.Whole.Jan01.EichlerTrace.Defs
import Vendor.Whole.Jan01.EichlerTrace.PartD4c

/-!
# Part D4: the Picard group of `O_e` counts the primitive reduced forms

`#Pic(O_e) = h(−e)`, Gauss's correspondence for orders (Cox, *Primes of the form x² + ny²*, Thm 7.7): a proper (invertible)
ideal `𝔞 = [A, (−B + √−e)/2]` of `O_e` goes to `N(x − yτ)/N(𝔞)`, the primitive form `(A, B, C)` of discriminant `−e`;
equivalence of forms under `SL₂(ℤ)` is equality of ideal classes in `Pic⁺ = Pic` (imaginary); and every class has exactly
one reduced form (Gauss reduction). The tree has the reduction half on lattices: `RH.DeuringCount.exists_halfFD`,
`exists_reducedForm`, `eq_of_root`, `jLattice_eq_of_form_eq` (`Vendor/Whole/Dec29/DeuringCount/Forms.lean`), and
`RH.DeuringCount.reducedForms`, `mem_reducedForms`, `sum_reducedForms` for the index set (`Upper.lean`); the ideal ↔ lattice
step is `𝔞 ↦ 𝔞 ⊂ ℂ`, `τ = (−B + √−e)/2A`. New: primitivity ↔ invertibility, and the bijection (~1200 lines).

**Proof.** `O_e = ℤ[ω_e] ≅ QuadraticAlgebra ℤ (−n) t` (`ordEquiv`: `ω ↦ omegaDisc e`, `t = e mod 2`, `4n = e + t`), and
`#ClassGroup ℤ[ω] = primClassNumber e` is `RH.EichlerTrace.D4.card_classGroup_ord` (Parts D4a–c): the map
`(a, b) ↦ [(a, (b − t)/2 + ω)]` from primitive reduced forms is a bijection, by the Hermite normal form of ideals, the
norm form `N(xa + yσ) = a·f(x, y)`, the orientation `Im(x̄y)`, and the tree's Gauss reduction
`RH.HurwitzP2.exists_reduced`, `RH.HurwitzP2.eq_of_reduced` (`Vendor/Whole/Dec29/HurwitzP2/Reduction.lean`). `ClassGroup`
is Mathlib's: invertible fractional ideals modulo principal ones, for any domain, so it is `Pic(O_e)` for every conductor.
-/

set_option autoImplicit false

namespace RH.EichlerTrace

open QuadraticAlgebra

/-- `t = e mod 2`, the trace of `ω_e`. -/
def tE (e : ℕ) : ℤ := ((e % 2 : ℕ) : ℤ)

/-- `n = (e + t)/4`, the norm of `ω_e`. -/
def nE (e : ℕ) : ℤ := (((e + e % 2) / 4 : ℕ) : ℤ)

theorem tn_spec (e : ℕ) (he4 : e % 4 = 0 ∨ e % 4 = 3) : (e : ℤ) = 4 * nE e - tE e ^ 2 := by
  unfold tE nE
  rcases he4 with h | h
  · have h2 : e % 2 = 0 := by omega
    have h4 : (e + e % 2) / 4 * 4 = e := by omega
    rw [h2]; rw [h2] at h4
    have : (((e + 0) / 4 : ℕ) : ℤ) * 4 = e := by exact_mod_cast h4
    push_cast; linarith
  · have h2 : e % 2 = 1 := by omega
    have h4 : (e + e % 2) / 4 * 4 = e + 1 := by omega
    rw [h2]; rw [h2] at h4
    have : (((e + 1) / 4 : ℕ) : ℤ) * 4 = e + 1 := by exact_mod_cast h4
    push_cast; linarith

theorem omegaDisc_sq (e : ℕ) (he4 : e % 4 = 0 ∨ e % 4 = 3) :
    omegaDisc e * omegaDisc e = (-nE e) • (1 : ℂ) + tE e • omegaDisc e := by
  have hE := tn_spec e he4
  rcases he4 with h | h
  · have ht : tE e = 0 := by unfold tE; have : e % 2 = 0 := by omega
                             rw [this]; rfl
    rw [ht] at hE
    have hN : ((nE e : ℤ) : ℂ) * 4 = e := by
      have : (nE e : ℤ) * 4 = e := by linarith
      exact_mod_cast this
    rw [omegaDisc, if_pos h, ht]
    set s : ℂ := (Real.sqrt ((e : ℝ) / 4) : ℂ)
    have hs : s * s = (e : ℂ) / 4 := by
      simp only [s]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; ring
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (s * s) * Complex.I_mul_I - hs + (1 / 4) * hN
  · have ht : tE e = 1 := by unfold tE; have : e % 2 = 1 := by omega
                             rw [this]; rfl
    rw [ht] at hE
    have hN : ((nE e : ℤ) : ℂ) * 4 = e + 1 := by
      have : (nE e : ℤ) * 4 = e + 1 := by linarith
      exact_mod_cast this
    rw [omegaDisc, if_neg (by omega), ht]
    set r : ℂ := (Real.sqrt e : ℂ)
    have hr : r * r = (e : ℂ) := by
      simp only [r]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; ring
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (r * r / 4) * Complex.I_mul_I - (1 / 4) * hr + (1 / 4) * hN

theorem omegaDisc_im_pos (e : ℕ) (he : 0 < e) : 0 < (omegaDisc e).im := by
  unfold omegaDisc
  split_ifs
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      one_mul, zero_add]
    exact Real.sqrt_pos.2 (by positivity)
  · simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
    have := Real.sqrt_pos.2 (show (0 : ℝ) < e by exact_mod_cast he)
    linarith

/-- `ℤ[ω] → ℂ`, `ω ↦ ω_e`. -/
noncomputable def toC (e : ℕ) (he4 : e % 4 = 0 ∨ e % 4 = 3) : D4.Ord (tE e) (nE e) →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨omegaDisc e, omegaDisc_sq e he4⟩

theorem toC_apply (e : ℕ) (he4 : e % 4 = 0 ∨ e % 4 = 3) (z : D4.Ord (tE e) (nE e)) :
    toC e he4 z = z.re • (1 : ℂ) + z.im • omegaDisc e := rfl

theorem toC_injective (e : ℕ) (he : 0 < e) (he4 : e % 4 = 0 ∨ e % 4 = 3) : Function.Injective (toC e he4) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [toC_apply, zsmul_eq_mul, zsmul_eq_mul] at hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.one_im,
    Complex.one_re, Complex.zero_im, zero_mul, mul_zero, add_zero, zero_add] at him
  have hpos := omegaDisc_im_pos e he
  have h1 : z.im = 0 := by
    have : (z.im : ℝ) = 0 := by
      rcases mul_eq_zero.1 him with h | h
      · exact h
      · linarith
    exact_mod_cast this
  rw [h1] at hz
  simp only [Int.cast_zero, zero_mul, add_zero, mul_one] at hz
  have h2 : z.re = 0 := by exact_mod_cast hz
  exact QuadraticAlgebra.ext h2 h1

theorem range_toC (e : ℕ) (he4 : e % 4 = 0 ∨ e % 4 = 3) : (toC e he4).range = quadOrder e := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    change z.re • (1 : ℂ) + z.im • omegaDisc e ∈ quadOrder e
    rw [zsmul_eq_mul, zsmul_eq_mul]
    exact add_mem (mul_mem (intCast_mem _ _) (one_mem _))
      (mul_mem (intCast_mem _ _) (Algebra.subset_adjoin (Set.mem_singleton _)))
  · rw [quadOrder, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    refine ⟨QuadraticAlgebra.omega, ?_⟩
    change (QuadraticAlgebra.omega : D4.Ord (tE e) (nE e)).re • (1 : ℂ) +
      (QuadraticAlgebra.omega : D4.Ord (tE e) (nE e)).im • omegaDisc e = omegaDisc e
    simp [omega_re, omega_im]

/-- **`O_e ≅ ℤ[ω]`**, `ω² = tω − n`. -/
noncomputable def ordEquiv (e : ℕ) (he : 0 < e) (he4 : e % 4 = 0 ∨ e % 4 = 3) :
    D4.Ord (tE e) (nE e) ≃+* quadOrder e :=
  ((AlgEquiv.ofInjective (toC e he4) (toC_injective e he he4)).trans
    (Subalgebra.equivOfEq _ _ (range_toC e he4))).toRingEquiv

/-- **Part D4.** -/
theorem card_classGroup_quadOrder (e : ℕ) (he : 0 < e) (he4 : e % 4 = 0 ∨ e % 4 = 3) :
    Nat.card (ClassGroup (quadOrder e)) = primClassNumber e := by
  have hE := tn_spec e he4
  have : Fact (0 < 4 * nE e - tE e ^ 2) := ⟨by rw [← hE]; exact_mod_cast he⟩
  rw [← D4.card_classGroup_ord e hE]
  exact (Nat.card_congr (ClassGroup.mulEquiv (ordEquiv e he he4)).toEquiv).symm

end RH.EichlerTrace
