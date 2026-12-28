import Vendor.Whole.Dec28.TauSheaf.TauSheaf
import Vendor.Whole.Dec28.HurwitzWeil.HurwitzWeil
import Vendor.Whole.Dec28.PhaseJoin.PhaseJoin
import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas

/-!
# Today's joins as imaginary chemical potentials

Tom, 2026-12-28: "why aren't we using teh chemical potentials as well", "Wire today's joins to imaginary potentials, then
attempt the Hurwitz Lee–Yang model".

The tree's charged gas (`RH.ChemicalPotential`, December 23): Hartnoll–Yang's gas at `q` for a Hecke eigenvalue
`λ = 2√q cosh m` is a charged pair of energy `(s − ½) log q` and chemical potential `m`; Ramanujan's bound is exactly an
imaginary `m` (`ramanujan_iff_imaginary`), and a pole of the gas lies at distance `|Re m|/log q` from `Re s = ½` (`pole_re`).
At the level of one Frobenius root of size `q^{w/2}` the potential is `log (x/q^{w/2})`, imaginary exactly when `x` is
`q^{w/2}` times a phase.

* `eq_mul_exp_of_norm_eq`: a root of size `r` is `r e^{iθ}`;
* **`weil_potentials`**: every root of every Weil multiset `A i` is `q^{i/2} e^{iθ}` (`WeilRoots`, §159);
* **`phase_potential`**: an `n`-th root of unity is `e^{2πik/n}`, a rational turn of the imaginary potential (`PhaseJoin`,
  §162; at `N`-th roots the step `2π/N` is the centre of `SU(N)`, `RH.ChemicalPotential.colour_twist`);
* **`forms_roots_potential`**: the Satake roots of the level-2 eigenforms are `p^{(n+1)/2} e^{iθ}`, from the Weil conjectures
  and the occurrence (`HurwitzWeil`, §164);
* **`potential_of_deligne_at`**, **`tau_potential_imaginary`**, **`tau_potentials_of_sheaf`**: `τ(p)/p⁵ = 2√p cosh(iθ_p)`,
  `τ`'s potential imaginary, from the `Sym¹⁰` sheaf and the tower identity (`TauSheaf`, §166);
* **`tau_local_on_line`**: so every zero of `1 − (τ(p)/p⁵) p^{−s} + p · p^{−2s}` is on `Re s = ½` (`pole_re` at `Re m = 0`).
-/

set_option autoImplicit false

noncomputable section

open Complex
open RH.Rank16Holonomy RH.TowerCancellation
open RH.GLnPolarized.WeilRoots (WeilBody weil_roots InCohomology roots_of_inCohomology)
open RH.EichlerHurwitz RH.EichlerLink CongruenceSubgroup UpperHalfPlane ModularFormClass

namespace RH.PotentialJoin

/-- A complex number of size `r` is `r` times a phase. -/
theorem eq_mul_exp_of_norm_eq {x : ℂ} {r : ℝ} (h : ‖x‖ = r) : ∃ θ : ℝ, x = (r : ℂ) * exp (θ * Complex.I) :=
  ⟨x.arg, by rw [← h]; exact (norm_mul_exp_arg_mul_I x).symm⟩

/-- **The Weil multisets have imaginary potentials**: every root of every `A i` of every smooth proper geometrically
irreducible `X` over a field with `q` elements is `q^{i/2} e^{iθ}`. -/
theorem weil_potentials (hW : RHIntake.WeilDeligne.WeilConjecturesStatement)
    (F : Type) [Finite F] [Field F] (X : CategoryTheory.Over (AlgebraicGeometry.Spec (.of F)))
    [AlgebraicGeometry.GeometricallyIrreducible X.hom] [AlgebraicGeometry.IsProper X.hom]
    (d : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension d X.hom] :
    ∃ A : ℕ → Multiset ℂ, WeilBody F X d A ∧ ∀ i ≤ 2 * d, ∀ x ∈ A i,
      ∃ θ : ℝ, x = (((Nat.card F : ℝ) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * exp (θ * Complex.I) := by
  obtain ⟨A, hA, h⟩ := weil_roots hW F X d
  refine ⟨A, hA, fun i hi x hx => eq_mul_exp_of_norm_eq ?_⟩
  simpa using (h i hi).1 x hx (RingHom.id ℂ)

/-- **Phases are rational imaginary potentials**: an `n`-th root of unity is `e^{2πik/n}` for some `k < n`. -/
theorem phase_potential {n : ℕ} (hn : 0 < n) {x : ℂ} (h : x ^ n = 1) :
    ∃ k : ℕ, k < n ∧ x = exp (2 * Real.pi * Complex.I * (k / n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hx : x ≠ 0 := fun h0 => by simp [h0, hn.ne'] at h
  have hmem : Units.mk0 x hx ∈ rootsOfUnity n ℂ := by
    rw [_root_.mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    exact h
  obtain ⟨k, hk, he⟩ := (Complex.mem_rootsOfUnity n _).1 hmem
  exact ⟨k, hk, by rw [he]; rfl⟩

/-- **The level-2 forms' Satake roots are imaginary potentials**: given the Weil conjectures and the occurrence, at every odd
prime `p` each normalized Hecke eigenform of weight `n + 2` on `Γ₀(2)` has Satake roots `p^{(n+1)/2} e^{iθ}`,
`p^{(n+1)/2} e^{iφ}`. -/
theorem forms_roots_potential (hW : RHIntake.WeilDeligne.WeilConjecturesStatement)
    (hC : RH.HurwitzWeil.FormsInCohomology) (n : ℕ) (hn : 1 ≤ n)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : IsNormalizedEigenformWt (n + 2) 2 g)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ α β : ℂ, α + β = (qExpansion 1 g).coeff p ∧ α * β = (p : ℂ) ^ (n + 1) ∧
      ∃ θ φ : ℝ, α = (((p : ℝ) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * exp (θ * Complex.I) ∧
        β = (((p : ℝ) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * exp (φ * Complex.I) := by
  obtain ⟨α, β, hs, hm, hcoh⟩ := hC n hn g hg p hp hp2
  obtain ⟨hpure, -⟩ := roots_of_inCohomology hW hcoh
  obtain ⟨θ, hθ⟩ := eq_mul_exp_of_norm_eq (by simpa using hpure α (by simp) (RingHom.id ℂ))
  obtain ⟨φ, hφ⟩ := eq_mul_exp_of_norm_eq (by simpa using hpure β (by simp) (RingHom.id ℂ))
  exact ⟨α, β, hs, hm, θ, φ, hθ, hφ⟩

/-- `p^{11/2} = p⁵ √p`. -/
theorem rpow_eleven_half (p : ℕ) : (p : ℝ) ^ ((11 : ℝ) / 2) = (p : ℝ) ^ 5 * √(p : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add' (Nat.cast_nonneg p) (by norm_num)]
  norm_num

/-- **Deligne's bound at `p` is an imaginary potential**: `|τ(p)| ≤ 2p^{11/2}` gives `τ(p)/p⁵ = 2√p cosh(iθ)`. -/
theorem potential_of_deligne_at (p : ℕ) (hp : p.Prime) (h : |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) :
    ∃ θ : ℝ, ((((tau p : ℝ) / (p : ℝ) ^ 5 : ℝ)) : ℂ) = 2 * (√(p : ℝ) : ℂ) * cosh (θ * Complex.I) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h5 : (0 : ℝ) < (p : ℝ) ^ 5 := by positivity
  refine (RH.ChemicalPotential.ramanujan_iff_imaginary hp0 _).1 ?_
  rw [abs_div, abs_of_pos h5, div_le_iff₀ h5]
  rw [rpow_eleven_half] at h
  linarith

/-- **`τ`'s chemical potential is imaginary**, from the `Sym¹⁰` sheaf and the tower identity at `p`. -/
theorem tau_potential_imaginary (p : ℕ) [hp : Fact p.Prime] (hS : RH.TauSheaf.Sym10Sheaf p) (hT : TowerLefschetz p) :
    ∃ θ : ℝ, ((((tau p : ℝ) / (p : ℝ) ^ 5 : ℝ)) : ℂ) = 2 * (√(p : ℝ) : ℂ) * cosh (θ * Complex.I) :=
  potential_of_deligne_at p hp.out (RH.TauSheaf.ramanujan_of_sheaf p hS hT)

/-- **Every potential of `τ` is imaginary**, from the sheaf and the tower at every `p ≥ 5`. -/
theorem tau_potentials_of_sheaf
    (h : ∀ p, ∀ hp : p.Prime, 5 ≤ p → @RH.TauSheaf.Sym10Sheaf p ⟨hp⟩ ∧ @TowerLefschetz p ⟨hp⟩) :
    ∀ p : ℕ, p.Prime → ∃ θ : ℝ, ((((tau p : ℝ) / (p : ℝ) ^ 5 : ℝ)) : ℂ) = 2 * (√(p : ℝ) : ℂ) * cosh (θ * Complex.I) :=
  fun p hp => potential_of_deligne_at p hp (RH.TauSheaf.deligneBound_of_sheaf h p hp)

/-- **`τ`'s local factor has its poles on the line**: with the potential imaginary, every zero of
`1 − (τ(p)/p⁵) p^{−s} + p · p^{−2s}` has `Re s = ½` (`pole_re` at `Re m = 0`). -/
theorem tau_local_on_line (p : ℕ) [hp : Fact p.Prime] (hS : RH.TauSheaf.Sym10Sheaf p) (hT : TowerLefschetz p) {s : ℂ}
    (h0 : 1 - ((((tau p : ℝ) / (p : ℝ) ^ 5 : ℝ)) : ℂ) * (((p : ℝ) : ℂ)) ^ (-s) +
      ((p : ℝ) : ℂ) * ((((p : ℝ) : ℂ)) ^ (-s)) ^ 2 = 0) :
    s.re = 1 / 2 := by
  obtain ⟨θ, hθ⟩ := tau_potential_imaginary p hS hT
  rw [hθ] at h0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h := RH.ChemicalPotential.pole_re hp1 h0
  have hl : 0 < Real.log p := Real.log_pos hp1
  have hre : ((θ : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, abs_zero] at h
  have : |s.re - 1 / 2| = 0 := by
    rcases mul_eq_zero.1 h with h' | h'
    · exact h'
    · exact absurd h' hl.ne'
  linarith [abs_eq_zero.1 this]

end RH.PotentialJoin
