import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussInterface
import Vendor.Whole.Dec25.InputJoins.DedekindFE
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Gauss's sign of the quadratic Gauss sum, from Hecke's functional equation of `ℚ(ζ_p)`

`GaussSign` (`GaussInterface.lean`): `ε_p⁻¹ ∑_{y mod p} (y/p) e(y/p) = √p` for every odd prime `p`. No hypothesis.

## The route

The completed Dedekind zeta function of `K = ℚ(ζ_p)` is `Λ_K(s) = ξ(s) ∏_{χ ≠ 1 mod p} p^{s/2} Λ(χ, s)`. The equation
`Λ_K(1 − s) = Λ_K(s)` holds for every number field with no hypothesis on root numbers, and the equations of `ξ` and of the
`L(χ, ·)` give `Λ_K(1 − s) = (∏_{χ ≠ 1} ε(χ)) Λ_K(s)`. At `s = 3/2` nothing vanishes, so `∏_{χ ≠ 1} ε(χ) = 1`
(`prod_rootNumber_eq_one`). The non-real characters pair off with `ε(χ) ε(χ⁻¹) = 1`, and the only real `χ ≠ 1` is the
quadratic one, as `(ℤ/p)ˣ` is cyclic. So its root number is `1` (`rootNumber_quad`), which is Gauss's sign.

**Used by name.**
* `RH.InputJoins.DedekindFE.completedDedekind_one_sub` (`Vendor/Whole/Dec25/InputJoins/DedekindFE.lean`): Hecke's equation for
  every number field, from Alpöge's port;
* `completedDedekind_eq`, `isPrimitive_of_ne_one`, `rootNumber_mul_rootNumber_inv`, `prod_erase_inv`, `gammaR_ne_zero`,
  `natCast_cpow_half` (`Vendor/Whole/Dec24/CyclotomicStitch/CyclotomicFE.lean`);
* `RH.OpenAIERH.dedekindZeta_criticalLine`, only for the existence of a continuation of `(s − 1) ζ_K(s)`;
* `oddG`, `GaussSign` (`GaussInterface.lean`), `epsD` (`Interface.lean`);
* Mathlib's functional equations of `ξ` and `Λ(χ, ·)`, non-vanishing on `Re s ≥ 1`, `quadraticChar`, `MulChar.eq_iff`.

**New.** `prod_rootNumber_eq_one`, `eq_quad_of_inv_eq`, `rootNumber_quad`, `rootNumber_real`, `gaussSum_quad`, `gaussSign`.
`CyclotomicFE.lean` had the implication from the sign to Hecke's equation, with the sign checked at `p = 3, 5`; this is the
converse, with Hecke's equation supplied, so the sign holds at every odd prime (`rootNumber_real` is its hypothesis `hsign`).

The interface's formula was checked numerically at the 77 odd primes below `400`: largest error `1.3·10⁻¹⁴` (stdout, 2026-12-25).
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

namespace GaussSignAux

open Complex RH.CyclotomicStitch.FE

attribute [local instance 1000] ZMod.decidableEq

variable (p : ℕ) [hp : Fact p.Prime]

attribute [local instance] neZero_of_prime

/-- `Λ(χ, 3/2) ≠ 0` for `χ ≠ 1` mod `p`. -/
theorem completedLFunction_ne_zero {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    χ.completedLFunction (3 / 2) ≠ 0 := by
  intro h
  have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (3 / 2) (Or.inr hp.out.ne_one)
  rw [h, zero_div] at h1
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num) h1

theorem completedZeta_ne_zero : completedRiemannZeta (3 / 2) ≠ 0 := by
  intro h
  have h1 := riemannZeta_def_of_ne_zero (s := 3 / 2) (by norm_num)
  rw [h, zero_div] at h1
  exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h1

theorem three_half_ne_int (n : ℤ) : (3 / 2 : ℂ) ≠ n := by
  intro h
  have h2 : ((3 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; linear_combination 2 * h
  have h3 : (3 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- **`∏_{χ ≠ 1 mod p} ε(χ) = 1`**, from Hecke's functional equation of `ℚ(ζ_p)`. -/
theorem prod_rootNumber_eq_one (hp2 : p ≠ 2) :
    ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.rootNumber = 1 := by
  obtain ⟨g, hgd, -, hg, -⟩ := RH.OpenAIERH.dedekindZeta_criticalLine (CyclotomicField p ℚ)
  have hs := three_half_ne_int
  have hs' : ∀ n : ℤ, 1 - (3 / 2 : ℂ) ≠ n := fun n h => hs (1 - n) (by push_cast; linear_combination -h)
  have h := RH.InputJoins.DedekindFE.completedDedekind_one_sub g hgd hg (3 / 2) hs
  rw [completedDedekind_eq p hp2 g hgd hg hs', completedDedekind_eq p hp2 g hgd hg hs,
    completedRiemannZeta_one_sub] at h
  have h := mul_left_cancel₀ completedZeta_ne_zero h
  have hfe : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
      (p : ℂ) ^ ((1 - (3 / 2 : ℂ)) / 2) * χ.completedLFunction (1 - 3 / 2) =
        χ.rootNumber * ((p : ℂ) ^ ((3 / 2 : ℂ) / 2) * χ⁻¹.completedLFunction (3 / 2)) := by
    intro χ hχ
    rw [(isPrimitive_of_ne_one p (Finset.ne_of_mem_erase hχ)).completedLFunction_one_sub]
    have h5 : (p : ℂ) ^ ((1 - (3 / 2 : ℂ)) / 2) * (p : ℂ) ^ ((3 / 2 : ℂ) - 1 / 2) = (p : ℂ) ^ ((3 / 2 : ℂ) / 2) := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hp.out.ne_zero)]
      congr 1
      ring
    rw [← h5]
    ring
  rw [Finset.prod_congr rfl hfe, Finset.prod_mul_distrib,
    prod_erase_inv p (fun χ => (p : ℂ) ^ ((3 / 2 : ℂ) / 2) * χ.completedLFunction (3 / 2))] at h
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun χ hχ => mul_ne_zero ?_
    (completedLFunction_ne_zero p (Finset.ne_of_mem_erase hχ))) (h.trans (one_mul _).symm)
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => hp.out.ne_zero (Nat.cast_eq_zero.1 h.1)

/-- The quadratic character mod `p` with complex values. -/
def quad : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem quad_apply (a : ZMod p) : quad p a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := rfl

theorem quad_inv : (quad p)⁻¹ = quad p :=
  ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).inv

theorem quad_ne_one (hp2 : p ≠ 2) : quad p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  intro h
  have h1 : quad p a = 1 := by rw [h, MulChar.one_apply a.isUnit]
  rw [quad_apply, ha] at h1
  norm_num at h1

/-- The quadratic character is the only real character `≠ 1` mod `p`. -/
theorem eq_quad_of_inv_eq (hp2 : p ≠ 2) {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hinv : χ⁻¹ = χ) :
    χ = quad p := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have key : ∀ ψ : DirichletCharacter ℂ p, ψ ≠ 1 → ψ⁻¹ = ψ → ψ g = -1 := by
    intro ψ h1 h2
    have h3 : ψ g * ψ g = 1 := by
      have : (ψ⁻¹ * ψ) g = ψ g * ψ g := by rw [h2, MulChar.mul_apply]
      rw [← this, inv_mul_cancel, MulChar.one_apply g.isUnit]
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · exact absurd ((MulChar.eq_iff hg ψ 1).2 (by rw [h, MulChar.one_apply g.isUnit])) h1
    · exact h
  exact (MulChar.eq_iff hg χ (quad p)).2 (by rw [key χ hχ hinv, key _ (quad_ne_one p hp2) (quad_inv p)])

/-- **The root number of the quadratic character mod `p` is `1`**. -/
theorem rootNumber_quad (hp2 : p ≠ 2) : (quad p).rootNumber = 1 := by
  classical
  have hq : quad p ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p) :=
    Finset.mem_erase.2 ⟨quad_ne_one p hp2, Finset.mem_univ _⟩
  have h := prod_rootNumber_eq_one p hp2
  rw [← Finset.mul_prod_erase _ _ hq] at h
  have h2 : ∏ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ p)).erase (quad p), χ.rootNumber = 1 := by
    refine Finset.prod_involution (fun χ _ => χ⁻¹) (fun χ hχ => rootNumber_mul_rootNumber_inv p
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hχ))) (fun χ hχ _ hfix => ?_) (fun χ hχ => ?_)
      (fun χ _ => inv_inv χ)
    · exact Finset.ne_of_mem_erase hχ
        (eq_quad_of_inv_eq p hp2 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hχ)) hfix)
    · refine Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase hχ ?_, Finset.mem_erase.2
        ⟨inv_ne_one.2 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hχ)), Finset.mem_univ _⟩⟩
      rw [← inv_inv χ, h, quad_inv]
  rwa [h2, mul_one] at h

/-- Every real character `χ ≠ 1` mod an odd prime has root number `1`: the hypothesis `hsign` of `CyclotomicFE.lean`. -/
theorem rootNumber_real (hp2 : p ≠ 2) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (hinv : χ⁻¹ = χ) :
    χ.rootNumber = 1 := by
  rw [eq_quad_of_inv_eq p hp2 hχ hinv, rootNumber_quad p hp2]

theorem quad_even_iff (hp2 : p ≠ 2) : (quad p).Even ↔ (p : ℤ) % 4 = 1 := by
  have h1 : (quad p).Even ↔ quadraticChar (ZMod p) (-1) = 1 := by
    show quad p (-1) = 1 ↔ _
    rw [quad_apply]
    exact_mod_cast Iff.rfl
  rw [h1, quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero), ZMod.exists_sq_eq_neg_one_iff]
  have := hp.out.eq_two_or_odd
  omega

/-- **Gauss**: `∑_{a mod p} (a/p) e(a/p) = ε_p √p`. -/
theorem gaussSum_quad (hp2 : p ≠ 2) :
    gaussSum (quad p) (ZMod.stdAddChar (N := p)) = epsD p * ((Real.sqrt p : ℝ) : ℂ) := by
  have h := rootNumber_quad p hp2
  have hs : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.out.pos : (0 : ℝ) < p)).ne'
  rw [DirichletCharacter.rootNumber, natCast_cpow_half, div_eq_iff hs, one_mul] at h
  unfold epsD
  by_cases he : (p : ℤ) % 4 = 1
  · rw [if_pos ((quad_even_iff p hp2).2 he), pow_zero, div_one] at h
    rw [if_pos he, one_mul, h]
  · rw [if_neg (mt (quad_even_iff p hp2).1 he), pow_one, div_eq_iff I_ne_zero] at h
    rw [if_neg he, h, mul_comm]

/-- The sum over representatives `0 ≤ y < p` is the Gauss sum over `ℤ/p`. -/
theorem sum_range_eq :
    ∑ y ∈ Finset.range p, (jacobiSym y p : ℂ) *
        cexp (2 * Real.pi * I * ((((1 : ℤ) : ℝ) * y / p : ℝ) : ℂ)) =
      gaussSum (quad p) (ZMod.stdAddChar (N := p)) := by
  rw [gaussSum]
  refine Finset.sum_nbij' (fun y => (y : ZMod p)) (fun a => a.val) (fun _ _ => Finset.mem_univ _)
    (fun a _ => Finset.mem_range.2 (ZMod.val_lt a)) (fun y hy => ZMod.val_cast_of_lt (Finset.mem_range.1 hy))
    (fun a _ => ZMod.natCast_zmod_val a) (fun y _ => ?_)
  rw [quad_apply, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 2
  push_cast
  ring

end GaussSignAux

/-- **Gauss's sign**: `ε_p⁻¹ ∑_{y mod p} (y/p) e(y/p) = √p` for every odd prime `p`. -/
theorem gaussSign : GaussSign := by
  intro p hp hp2
  have : Fact p.Prime := ⟨hp⟩
  have he : epsD p ≠ 0 := by
    unfold epsD
    split_ifs
    · exact one_ne_zero
    · exact Complex.I_ne_zero
  rw [oddG, GaussSignAux.sum_range_eq p, GaussSignAux.gaussSum_quad p hp2, inv_mul_cancel_left₀ he]

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.GaussSignAux.prod_rootNumber_eq_one
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.GaussSignAux.rootNumber_real
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.GaussSignAux.gaussSum_quad
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.gaussSign
