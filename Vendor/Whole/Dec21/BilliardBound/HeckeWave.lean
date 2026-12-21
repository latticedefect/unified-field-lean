import Vendor.Whole.Dec21.BilliardBound.HeckeSymm

/-!
# A Hecke eigenform on Hartnoll–Yang's table

* `exists_common_eigenvector`: commuting operators on a nonzero finite-dimensional complex space have a common
  eigenvector. Take a nonzero subspace invariant under all of them, of least dimension; an eigenspace of one operator
  inside it is again invariant, so it is all of it.
* `exists_hecke_eigenfunction`: on a nonzero eigenspace of the squared smoothing operator, the Laplacian and every
  `T_p` act and commute (`Kop_Hop`, `Lop_Hop`, `Hop_comm`), so they have a common eigenvector.
* `exists_hecke_wave`: the wave of `RH.BilliardBound.exists_wave` can be taken to satisfy, for every prime `p`,
  `ψ(pz) + ∑_{j<p} ψ((z + j)/p) = λ_p ψ(z)` with `λ_p` real (`T_p` is symmetric, `RH.BilliardBound.Hop_isSymmetric`),
  and for distinct primes `∑_{ad = pq, 0 ≤ b < d} ψ((az + b)/d) = λ_p λ_q ψ(z)`.

On the proof path: a wave with Hecke eigenvalues at every prime, the input an `L`-function of the wave is built from.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Filter

open scoped ENNReal ComplexConjugate MatrixGroups

/-- **Commuting operators on a finite-dimensional complex space have a common eigenvector.** -/
theorem exists_common_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {ι : Type*} (B : ι → Module.End ℂ V) (hc : ∀ i j, B i ∘ₗ B j = B j ∘ₗ B i) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, B i v = c • v := by
  classical
  let P : Set (Submodule ℂ V) := {M | M ≠ ⊥ ∧ ∀ i, ∀ x ∈ M, B i x ∈ M}
  have hP : (⊤ : Submodule ℂ V) ∈ P := ⟨top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨M, hM, hmin⟩ := (measure fun M : Submodule ℂ V => Module.finrank ℂ M).wf.has_min P ⟨⊤, hP⟩
  obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM.1
  refine ⟨v, hv0, fun i => ?_⟩
  haveI : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 hM.1
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue ((B i).restrict (hM.2 i))
  obtain ⟨x, hx⟩ := hc'.exists_hasEigenvector
  have hxv : B i (x : V) = c • (x : V) := by
    simpa [LinearMap.restrict_coe_apply] using congrArg Subtype.val hx.apply_eq_smul
  let Ei : Submodule ℂ V := M ⊓ Module.End.eigenspace (B i) c
  have hEP : Ei ∈ P := by
    refine ⟨fun hbot => ?_, fun j y hy => ?_⟩
    · have hxE : (x : V) ∈ Ei := Submodule.mem_inf.2 ⟨x.2, Module.End.mem_eigenspace_iff.2 hxv⟩
      rw [hbot, Submodule.mem_bot] at hxE
      exact hx.2 (Subtype.ext hxE)
    · obtain ⟨hyM, hyE⟩ := Submodule.mem_inf.1 hy
      rw [Module.End.mem_eigenspace_iff] at hyE
      refine Submodule.mem_inf.2 ⟨hM.2 j y hyM, ?_⟩
      rw [Module.End.mem_eigenspace_iff]
      have h := LinearMap.congr_fun (hc i j) y
      simp only [LinearMap.comp_apply] at h
      rw [h, hyE, map_smul]
  have hEq : Ei = M := Submodule.eq_of_le_of_finrank_le inf_le_left (not_lt.1 (hmin Ei hEP))
  have hv : v ∈ Ei := hEq ▸ hvM
  exact ⟨c, Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hv).2⟩

theorem restrict_comm {V : Submodule ℂ H} {A A' : H →ₗ[ℂ] H} (hA : ∀ v ∈ V, A v ∈ V) (hA' : ∀ v ∈ V, A' v ∈ V)
    (h : ∀ v, A (A' v) = A' (A v)) : A.restrict hA ∘ₗ A'.restrict hA' = A'.restrict hA' ∘ₗ A.restrict hA :=
  LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_coe_apply, h])

/-- The Hecke operator of a prime, as a function of the prime. -/
noncomputable def HopP (p : {p : ℕ // p.Prime}) : H →L[ℂ] H := @Hop p.1 ⟨p.2⟩

/-- **A smoothed function that is an eigenfunction of the Laplacian and of every Hecke operator.** -/
theorem exists_hecke_eigenfunction : ∃ (g : H) (ν : ℂ) (lam : ℕ → ℂ), (∃ z ∈ tile, psi g z ≠ 0) ∧
    (∀ z : ℍ, Lh (psi g) z = ν * psi g z) ∧
    (∀ (p : ℕ) [Fact p.Prime] (z : ℍ), heckeOp p (fun w : ℍ => psi g w) z = lam p * psi g z) ∧
    ∀ (p : ℕ) [Fact p.Prime], (lam p).im = 0 := by
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ : ℂ, Module.End.HasEigenvalue (Pop : Module.End ℂ H) μ ∧ μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact Pop_ne_zero ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero Pop_compact Pop_symm).1 hc)
  let V := Module.End.eigenspace (Pop : Module.End ℂ H) μ
  have hfd : FiniteDimensional ℂ V := ContinuousLinearMap.finite_dimensional_eigenspace Pop_compact μ hμ0
  have hnt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hμ
  have hV : ∀ v : H, v ∈ V ↔ Kop (Kop v) = μ • v := fun v => Module.End.mem_eigenspace_iff
  -- the Laplacian and the Hecke operators on the eigenspace
  let T : H →ₗ[ℂ] H := μ⁻¹ • (Lop ∘ₗ (Kop : H →ₗ[ℂ] H))
  have hT : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    rw [hV] at hv ⊢
    show Kop (Kop (μ⁻¹ • Lop (Kop v))) = μ • (μ⁻¹ • Lop (Kop v))
    rw [map_smul, map_smul, Kop_Lop, Kop_Lop, hv, map_smul, map_smul, smul_comm]
  have hH : ∀ (p : {p : ℕ // p.Prime}), ∀ v ∈ V, (HopP p : H →ₗ[ℂ] H) v ∈ V := by
    intro p v hv
    haveI : Fact p.1.Prime := ⟨p.2⟩
    rw [hV] at hv ⊢
    show Kop (Kop (Hop p.1 v)) = μ • Hop p.1 v
    rw [Kop_Hop, Kop_Hop, hv, map_smul]
  have cTH : ∀ (p : {p : ℕ // p.Prime}) (v : H), T ((HopP p : H →ₗ[ℂ] H) v) = (HopP p : H →ₗ[ℂ] H) (T v) := by
    intro p v
    haveI : Fact p.1.Prime := ⟨p.2⟩
    show μ⁻¹ • Lop (Kop (Hop p.1 v)) = Hop p.1 (μ⁻¹ • Lop (Kop v))
    rw [Kop_Hop, Lop_Hop, map_smul]
  have cHH : ∀ (p q : {p : ℕ // p.Prime}) (v : H),
      (HopP p : H →ₗ[ℂ] H) ((HopP q : H →ₗ[ℂ] H) v) = (HopP q : H →ₗ[ℂ] H) ((HopP p : H →ₗ[ℂ] H) v) := by
    intro p q v
    haveI : Fact p.1.Prime := ⟨p.2⟩
    haveI : Fact q.1.Prime := ⟨q.2⟩
    exact Hop_comm p.1 q.1 v
  let B : Option {p : ℕ // p.Prime} → Module.End ℂ V
    | none => T.restrict hT
    | some p => (HopP p : H →ₗ[ℂ] H).restrict (hH p)
  have hc : ∀ i j, B i ∘ₗ B j = B j ∘ₗ B i := by
    rintro (_ | p) (_ | q)
    · rfl
    · exact restrict_comm _ _ fun v => (cTH q v)
    · exact restrict_comm _ _ fun v => (cTH p v).symm
    · exact restrict_comm _ _ fun v => cHH p q v
  obtain ⟨v, hv0, hcv⟩ := exists_common_eigenvector B hc
  have hv0' : (v : H) ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨ν, hν⟩ := hcv none
  have hLv : μ⁻¹ • Lop (Kop (v : H)) = ν • (v : H) := by
    have h := congrArg Subtype.val hν
    simp only [B, LinearMap.restrict_coe_apply, Submodule.coe_smul] at h
    exact h
  have hKv : Kop (Kop (v : H)) = μ • (v : H) := (hV v).1 v.2
  obtain ⟨-, hrep, hne, hL⟩ := eigen_of_vector hμ0 hv0' hKv hLv
  set g : H := Kop (μ⁻¹ • (v : H)) with hg
  let lam : ℕ → ℂ := fun p => if hp : p.Prime then Classical.choose (hcv (some ⟨p, hp⟩)) else 0
  have hc1 : ∀ (p : ℕ) [Fact p.Prime], Hop p (v : H) = lam p • (v : H) := by
    intro p _
    have hp : p.Prime := Fact.out
    have h := Classical.choose_spec (hcv (some ⟨p, hp⟩))
    have h2 := congrArg Subtype.val h
    simp only [B, LinearMap.restrict_coe_apply, Submodule.coe_smul] at h2
    simp only [lam, dif_pos hp]
    exact h2
  have hreal : ∀ (p : ℕ) [Fact p.Prime], (lam p).im = 0 := by
    intro p _
    have hev : Module.End.HasEigenvalue (Hop p : Module.End ℂ H) (lam p) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (hc1 p), hv0'⟩
    exact Complex.conj_eq_iff_im.1 ((Hop_isSymmetric p).conj_eigenvalue_eq_self hev)
  refine ⟨g, ν, lam, hne, hL, fun p _ z => ?_, hreal⟩
  have hEv : E (v : H) =ᵐ[volume] fun z : ℍ => psi g z := E_ae (psi_odd g) hrep
  have h1 : heckeOp p (fun w : ℍ => psi g w) =ᵐ[volume.restrict tile] fun z : ℍ => lam p * psi g z := by
    filter_upwards [ae_restrict_of_ae (heckeOp_ae p hEv), Hop_ae p (v : H), Lp.coeFn_smul (lam p) (v : H), hrep]
      with z a b d e
    rw [← a, ← b, hc1 p, d, Pi.smul_apply, e, smul_eq_mul]
  have hodd : Odd fun z : ℍ => lam p * psi g z := fun a z => by
    have h := psi_odd g a z
    simp only at h
    show lam p * psi g (a • z : ℍ) = chi a * (lam p * psi g z)
    rw [h]; ring
  have h2 := (heckeOp_odd (psi_odd g)).ae_eq hodd h1
  exact congrFun (eq_of_ae (continuous_heckeOp p (psi_continuous g)) (continuous_const.mul (psi_continuous g)) h2) z

/-- **A Hecke wave exists.** There is a nonzero smooth function `ψ` on the upper half plane, invariant under `SL₂(ℤ)`
and odd under `z ↦ −z̄`, that vanishes on the three walls of Hartnoll–Yang's table and has finite energy on it, with
`−y²Δψ = s(1 − s)ψ`, `Re s = ½` and `(Im s)² ≥ 4π² − ¼`, and numbers `λ_p` with
`ψ(pz) + ∑_{j<p} ψ((z + j)/p) = λ_p ψ(z)` for every prime `p`, `λ_p` real, and, for distinct primes,
`∑_{ad = pq, 0 ≤ b < d} ψ((az + b)/d) = λ_p λ_q ψ(z)`. -/
theorem exists_hecke_wave : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ Walls ψ ∧ IntegrableOn (energy ψ) table ∧
    (∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z) ∧ (∀ z : ℍ, ψ (-conj (z : ℂ)) = -ψ z) ∧
    (∀ z : ℍ, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    s.re = 1 / 2 ∧ 4 * Real.pi ^ 2 - 1 / 4 ≤ s.im ^ 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : ℍ, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ z : ℍ,
      ψ (p * q * z) + ∑ b ∈ Finset.range p, ψ ((q * z + b) / p) + ∑ b ∈ Finset.range q, ψ ((p * z + b) / q) +
        ∑ b ∈ Finset.range (p * q), ψ ((z + b) / (p * q)) = lam p * lam q * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0) := by
  obtain ⟨g, ν, lam, hne, hL, hH, hreal⟩ := exists_hecke_eigenfunction
  obtain ⟨s, h⟩ := wave_of_eigen g ν hne hL
  have hprime : ∀ p : ℕ, p.Prime → ∀ z : ℍ,
      psi g (p * z) + ∑ j ∈ Finset.range p, psi g ((z + j) / p) = lam p * psi g z := by
    intro p hp z
    haveI : Fact p.Prime := ⟨hp⟩
    have h1 := hH p z
    simp only [heckeOp, RH.HeckeTau.coe_up, RH.HeckeTau.coe_down, Int.cast_natCast] at h1
    exact h1
  refine ⟨psi g, s, lam, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, hprime, fun p q hp hq hpq z => ?_,
    fun p hp => by haveI : Fact p.Prime := ⟨hp⟩; exact hreal p⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hfun : heckeOp q (fun w : ℍ => psi g w) = fun w : ℍ => lam q * psi g w := funext (hH q)
  have h1 := heckeOp_heckeOp (p := p) (q := q) (psi_odd g).per hpq z
  rw [hfun, heckeOp_smul, hH p z] at h1
  simp only [heckePQ, coe_gen, PNat.mul_coe, coe_pp, PNat.one_coe, Nat.cast_one, Nat.cast_mul, Int.cast_zero,
    add_zero, div_one, one_mul, Int.cast_natCast] at h1
  rw [← h1]
  ring

end RH.BilliardBound
