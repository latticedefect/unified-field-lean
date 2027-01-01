import Vendor.Whole.Jan01.EichlerTrace.PartD3b

/-!
# Part D3c: the local factor at `p`, the rescaled embedding, and the statements of the local–global steps

* `isQuadraticDatum_rescale`: from a root `α` of discriminant `−e` (D0's), `α₀ = (s − f t)/2 + f α` is a root of
  `X² − sX + m`, discriminant `−f²e = −(4m − s²)`.
* `centralizer_rescale`: `α₀` and `α` have the same centraliser in `B_v^×`; so the double cosets
  `ℚ_p(α₀)^× \ B_v^× / Λ_v^×` are D2b's (`card_localFactor`: `1 − {O/p}`).
* `localFactor Λ α₀ v`: those double cosets.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

/-! ## Rescaling D0's root -/

theorem two_mul_half_of_even {z : ℤ} (hz : z % 2 = 0) : ((2 : ℚ) * ((z / 2 : ℤ) : ℚ)) = z := by
  have : 2 * (z / 2) = z := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)
  exact_mod_cast this

/-- **The rescaled root.** `α₀ = r + f α`, `2r = s − f t`, is a root of `X² − sX + m` when `t² − 4n' = −e` and
`4m − s² = f² e`. -/
theorem isQuadraticDatum_rescale {t n' : ℤ} {α : ℍ[ℚ, a, b]} (hα : IsQuadraticDatum t n' α) (s m : ℤ) (f : ℕ)
    (e : ℤ) (he : t ^ 2 - 4 * n' = -e) (hN : 4 * m - s ^ 2 = f * f * e) (hpar : (s - f * t) % 2 = 0) :
    IsQuadraticDatum s m ((((s - f * t) / 2 : ℤ) : ℚ) • (1 : ℍ[ℚ, a, b]) + (f : ℚ) • α) := by
  set r : ℚ := (((s - f * t) / 2 : ℤ) : ℚ) with hr
  have h2r : 2 * r = s - f * t := by rw [hr, two_mul_half_of_even hpar]; push_cast; ring
  have hsq := sq_of_datum hα
  have key : (r • (1 : ℍ[ℚ, a, b]) + (f : ℚ) • α) * (r • (1 : ℍ[ℚ, a, b]) + (f : ℚ) • α) -
      (s : ℚ) • (r • (1 : ℍ[ℚ, a, b]) + (f : ℚ) • α) + (m : ℚ) • (1 : ℍ[ℚ, a, b]) =
      (r ^ 2 - (f : ℚ) ^ 2 * n' - s * r + m) • (1 : ℍ[ℚ, a, b]) + (2 * r * f + (f : ℚ) ^ 2 * t - s * f) • α := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hsq]
    module
  have he' : (t : ℚ) ^ 2 - 4 * n' = -e := by exact_mod_cast he
  have hN' : 4 * (m : ℚ) - s ^ 2 = f * f * e := by exact_mod_cast hN
  have hA : r ^ 2 - (f : ℚ) ^ 2 * n' - s * r + m = 0 := by
    have : 4 * (r ^ 2 - (f : ℚ) ^ 2 * n' - s * r + m) = 0 := by
      have hr' : r = (s - f * t) / 2 := by linarith
      rw [hr']
      linear_combination (f : ℚ) ^ 2 * he' + hN'
    linarith
  have hB : 2 * r * f + (f : ℚ) ^ 2 * t - s * f = 0 := by
    linear_combination (f : ℚ) * h2r
  show _ = _
  rw [key, hA, hB, zero_smul, zero_smul, add_zero]

/-- The parity condition of the rescaling: `s ≡ f t (mod 2)` when `t ≡ e`, `4m − s² = f² e`. -/
theorem rescale_parity (s m : ℤ) (f e : ℕ) (hN : 4 * m - s ^ 2 = f * f * e) :
    (s - f * ((e % 2 : ℕ) : ℤ)) % 2 = 0 := by
  have h1 : (s ^ 2) % 2 = (f * f * e : ℤ) % 2 := by omega
  have hs : (s ^ 2) % 2 = s % 2 := by
    rcases Int.emod_two_eq_zero_or_one s with h | h <;> simp [pow_two, Int.mul_emod, h]
  have hf : ((f : ℤ) * f * e) % 2 = ((f : ℤ) * ((e % 2 : ℕ) : ℤ)) % 2 := by
    push_cast
    rcases Int.emod_two_eq_zero_or_one (f : ℤ) with h | h <;>
      rcases Int.emod_two_eq_zero_or_one (e : ℤ) with h' | h' <;>
      simp [Int.mul_emod, Int.emod_emod_of_dvd, h, h']
  omega

/-! ## The local factor at `p` -/

/-- `ℚ_p(α₀)^× \ B_v^× / Λ_v^×`. -/
def localFactor (Λ : Submodule ℤ ℍ[ℚ, a, b]) (α₀ : ℍ[ℚ, a, b]) (v : HeightOneSpectrum (𝓞 ℚ)) : Type :=
  DoubleCoset.Quotient
    {x : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ |
      (x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) * (α₀ ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) =
        (α₀ ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) * x}
    (Submodule.localBoxUnits Λ v)

/-- **`r + f α` and `α` have the same centraliser** (`f ≠ 0`). -/
theorem centralizer_rescale (v : HeightOneSpectrum (𝓞 ℚ)) (r f : ℚ) (hf : f ≠ 0) (α : ℍ[ℚ, a, b])
    (x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) :
    x * ((r • (1 : ℍ[ℚ, a, b]) + f • α) ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) =
        ((r • (1 : ℍ[ℚ, a, b]) + f • α) ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) * x ↔
      x * (α ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) = (α ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) * x := by
  have e : ((r • (1 : ℍ[ℚ, a, b]) + f • α) ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) =
      r • (1 : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) + f • (α ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) := by
    rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]
  rw [e, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    add_right_inj]
  constructor
  · intro h
    have := congrArg (fun y => f⁻¹ • y) h
    simpa [smul_smul, inv_mul_cancel₀ hf] using this
  · intro h
    rw [h]

end RH.EichlerTrace.D3
