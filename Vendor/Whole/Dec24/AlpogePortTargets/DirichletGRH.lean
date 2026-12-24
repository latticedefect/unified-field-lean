import Vendor.Whole.Dec24.AlpogePortTargets.ArtinGRH
import Vendor.Whole.Dec12.OpenaiErh.RootCheck

/-!
# GRH for Dirichlet L-functions from Alpöge's Artin ERH

A Dirichlet character `χ mod N` is the one-dimensional representation `galRep N χ` of `Gal(ℚ(ζ_N)/ℚ) ≃ (ℤ/N)ˣ`
(`RH.CyclotomicStitch.Artin.galRep`). project-zeros' Artin ERH (`artinERH`) gives it an entire `f` with every zero of
`Re s > 0` on `Re s = ½` and `∏_v P_v(p^{−s})⁻¹ = f(s)/(s − 1)^m` on `Re s > 1`. Here:

- `det_one_sub_smul_scalar`, `eulerFactor_galRep_shape`: every Euler factor of `galRep N χ` is `(1 − z c)^d` with
  `‖c‖ ≤ 1`, since the representation is one-dimensional.
- `eulerFactor_galRep_unramified`: at `p ∤ N` it is `1 − χ(p) z` (the Frobenius at `p` is `p mod N`).
- `dirichlet_zero_re`: so `L(χ, s) = E(s) f(s)/(s − 1)^m` on `ℂ ∖ {1}`, with `E` the finitely many Artin factors at
  `p ∣ N`, nonzero on `Re s > 0`, and every zero of Mathlib's `L(χ, s)` with `Re s > 0` has `Re s = ½`.
- `dirichletCriticalLine`, `generalized_riemann_hypothesis`: OpenAI's Dirichlet node and the statement of the GRH root
  `RH.generalized_riemann_hypothesis`, on Alpöge's Artin ERH.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlpogePortTargets

open NumberField IsDedekindDomain Filter Topology Alpoge.ArtinHolomorphy.ArtinLSeries
open RH.CyclotomicStitch.Artin (galRep galRep_apply frob_data galEquivZMod_inertia)
open RH.OpenAIERH.Join (Kc unitOf)

/-- On a submodule `W` of `ℂ`, an endomorphism that is multiplication by `c` has `det(1 − z A) = (1 − z c)^{dim W}`. On
the proof path: the Euler factors of a one-dimensional representation. -/
theorem det_one_sub_smul_scalar {W : Submodule ℂ ℂ} (A : Module.End ℂ W) (c : ℂ)
    (hA : ∀ x : W, (A x : ℂ) = c * x) (z : ℂ) :
    LinearMap.det (1 - z • A) = (1 - z * c) ^ Module.finrank ℂ W := by
  have h : 1 - z • A = (1 - z * c) • (1 : Module.End ℂ W) := by
    ext x
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, Submodule.coe_sub,
      Submodule.coe_smul, hA, smul_eq_mul]
    ring
  rw [h, LinearMap.det_smul, map_one, mul_one]

variable (N : ℕ) [NeZero N]

/-- Every Euler factor of `galRep N χ` at every prime `v` of `𝓞 ℚ` is `z ↦ (1 − z c)^d` for some `c` with `‖c‖ ≤ 1`. On
the proof path: it keeps the Euler factors at `p ∣ N` nonzero on `Re s > 0`. -/
theorem eulerFactor_galRep_shape (χ : DirichletCharacter ℂ N) (v : HeightOneSpectrum (𝓞 ℚ)) {P : ℂ → ℂ}
    (hP : IsEulerFactor (galRep N χ) v P) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∃ d : ℕ, ∀ z, P z = (1 - z * c) ^ d := by
  obtain ⟨Q, -, -, σ, -, A, hA, hPA⟩ := hP
  refine ⟨χ ((IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) σ : (ZMod N)ˣ) : ZMod N), χ.norm_le_one _,
    Module.finrank ℂ (inertiaInvariants (galRep N χ) Q), fun z => ?_⟩
  rw [hPA z]
  exact det_one_sub_smul_scalar A (χ ((IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) σ : (ZMod N)ˣ) : ZMod N)) (fun x => by rw [hA x, galRep_apply]) z

/-- At a prime `v = (p)` of `𝓞 ℚ` with `p ∤ N`, every Euler factor of `galRep N χ` is `z ↦ 1 − z χ(p)`. On the proof
path: it makes the Artin `L`-function of `galRep N χ` Mathlib's `L(χ, s)` up to the primes dividing `N`. -/
theorem eulerFactor_galRep_unramified (χ : DirichletCharacter ℂ N) (v : HeightOneSpectrum (𝓞 ℚ)) {P : ℂ → ℂ}
    (hP : IsEulerFactor (galRep N χ) v P) (hv : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N)) (z : ℂ) :
    P z = 1 - z * χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) := by
  obtain ⟨Q, hQ, hQv, σ, hσ, A, hA, hPA⟩ := hP
  haveI : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  let w : RH.OpenAIERH.FinitePrime (Kc N) := ⟨Q, hQ, hQ0⟩
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨hQv.symm⟩
  have hg : IsArithFrobAt (𝓞 ℚ) σ w.asIdeal := by
    intro x
    have hu : w.asIdeal.under (𝓞 ℚ) = v.asIdeal := hQv
    rw [hu, MulSemiringAction.toAlgHom_apply]
    exact hσ x
  obtain ⟨hres, hfrob⟩ := frob_data N v w hw σ hg
  have hcop : (OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime w : ℕ).Coprime N := by
    rw [hres]
    exact (ZMod.isUnit_iff_coprime _ _).1 hv
  have hgal := RH.OpenAIERH.Join.galEquivZMod_eq_of_frob N _ hcop w rfl σ hfrob
  have htop : inertiaInvariants (galRep N χ) Q = ⊤ := by
    rw [eq_top_iff]
    intro x _
    show x ∈ Representation.invariants ((galRep N χ).comp (Q.inertia Gal(Kc N/ℚ)).subtype)
    rw [Representation.mem_invariants]
    rintro ⟨τ, hτ⟩
    show galRep N χ τ x = x
    rw [galRep_apply, galEquivZMod_inertia N v w hw hv σ hg τ hτ, Units.val_one, map_one, one_mul]
  rw [hPA z, det_one_sub_smul_scalar A (χ ((IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) σ : (ZMod N)ˣ) : ZMod N)) (fun x => by rw [hA x, galRep_apply]) z, htop, finrank_top,
    Module.finrank_self, pow_one, hgal, unitOf, ZMod.coe_unitOfCoprime, hres]

/-- `(1 − z c)^d ≠ 0` when `‖z‖ < 1` and `‖c‖ ≤ 1`. -/
theorem one_sub_mul_pow_ne_zero {z c : ℂ} (hz : ‖z‖ < 1) (hc : ‖c‖ ≤ 1) (d : ℕ) : (1 - z * c) ^ d ≠ 0 := by
  refine pow_ne_zero _ fun h => ?_
  have h1 : z * c = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖z * c‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖c‖ ≤ ‖z‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hz
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- `‖p^{−s}‖ < 1` for `p` the norm of a prime of `𝓞 ℚ` and `Re s > 0`. -/
theorem norm_absNorm_cpow_lt_one (v : HeightOneSpectrum (𝓞 ℚ)) {s : ℂ} (hs : 0 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hp := RH.OpenAIERH.absNorm_prime v
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- **ERH for Dirichlet `L`-functions, from Alpöge's Artin ERH.** For every Dirichlet character `χ mod N`, every zero
`s ≠ 1` of Mathlib's `L(χ, s)` with `Re s > 0` has `Re s = ½`. On the proof path: project-zeros' Artin ERH at
`galRep N χ`, the input of `dirichletCriticalLine` and so of the GRH root. -/
theorem dirichlet_zero_re (χ : DirichletCharacter ℂ N) {s : ℂ} (h0 : 0 < s.re) (hs1 : s ≠ 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  classical
  choose P hP using (w920300.v556251.w750324 ℚ (Kc N) ℂ (galRep N χ)).1
  obtain ⟨f, hf, hfz, hprod⟩ := artinERH ℚ (Kc N) ℂ (galRep N χ) P hP
  set m := Module.finrank ℂ (galRep N χ).invariants
  have hfin : {v : RH.OpenAIERH.FinitePrime ℚ | Ideal.absNorm v.asIdeal ∣ N}.Finite := by
    have := (N.divisors.finite_toSet).preimage (f := fun v : RH.OpenAIERH.FinitePrime ℚ => Ideal.absNorm v.asIdeal)
      (fun v _ w _ hvw => RH.OpenAIERH.primeEquiv.injective (Subtype.ext hvw))
    refine this.subset fun v hv => ?_
    simpa [Nat.mem_divisors, NeZero.ne N] using hv
  set S := hfin.toFinset with hS
  choose c hc d hcd using fun v => eulerFactor_galRep_shape N χ v (hP v)
  -- the Artin factors at the primes dividing `N`
  let E : ℂ → ℂ := fun t => ∏ v ∈ S, P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t))
  have hPne : ∀ v {t : ℂ}, 0 < t.re → P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t)) ≠ 0 := fun v t ht => by
    rw [hcd v]
    exact one_sub_mul_pow_ne_zero (norm_absNorm_cpow_lt_one v ht) (hc v) (d v)
  have hEdiff : Differentiable ℂ E := by
    have hE : E = ∏ v ∈ S, fun t : ℂ => P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t)) := by
      funext t
      simp only [E, Finset.prod_apply]
    rw [hE]
    refine Differentiable.finsetProd fun v _ => ?_
    have hfun : (fun t : ℂ => P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t))) =
        fun t => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-t) * c v) ^ d v := funext fun t => hcd v _
    rw [hfun]
    have hp0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by exact_mod_cast (RH.OpenAIERH.absNorm_prime v).ne_zero
    have h1 : Differentiable ℂ (fun t : ℂ => (Ideal.absNorm v.asIdeal : ℂ) ^ (-t)) :=
      differentiable_id.neg.const_cpow (Or.inl hp0)
    exact ((differentiable_const (1 : ℂ)).sub (h1.mul (differentiable_const (c v)))).pow (d v)
  have hEne : ∀ {t : ℂ}, 0 < t.re → E t ≠ 0 := fun ht => Finset.prod_ne_zero_iff.2 fun v _ => hPne v ht
  -- on `Re t > 1`, Mathlib's `L(χ, t)` is the Artin product times `E t`
  have heq : ∀ t : ℂ, 1 < t.re → DirichletCharacter.LFunction χ t = f t / (t - 1) ^ m * E t := by
    intro t ht
    have ht0 : 0 < t.re := by linarith
    have hM : HasProd (fun v : RH.OpenAIERH.FinitePrime ℚ =>
        (1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-t))⁻¹)
        (DirichletCharacter.LFunction χ t) := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ ht]
      exact RH.OpenAIERH.primeEquiv.hasProd_iff.2 (DirichletCharacter.LSeries_eulerProduct_hasProd χ ht)
    have hH : HasProd (fun v => if v ∈ S then P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t)) else 1) (E t) := by
      have := hasProd_prod_of_ne_finset_one (s := S) (L := SummationFilter.unconditional _)
        (f := fun v => if v ∈ S then P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t)) else 1)
        (fun v hv => if_neg hv)
      convert this using 1
      exact Finset.prod_congr rfl fun v hv => (if_pos hv).symm
    have hfun : (fun v : RH.OpenAIERH.FinitePrime ℚ =>
        (1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-t))⁻¹) =
        fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t)))⁻¹ *
          if v ∈ S then P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t)) else 1 := by
      funext v
      by_cases hv : v ∈ S
      · rw [if_pos hv, inv_mul_cancel₀ (hPne v ht0)]
        have hdvd : Ideal.absNorm v.asIdeal ∣ N := by simpa [hS] using hv
        rw [MulChar.map_nonunit χ ?_, zero_mul, sub_zero, inv_one]
        rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (RH.OpenAIERH.absNorm_prime v)]
        exact fun h => h hdvd
      · rw [if_neg hv, mul_one]
        have hu : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) := by
          rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (RH.OpenAIERH.absNorm_prime v)]
          simpa [hS] using hv
        rw [eulerFactor_galRep_unramified N χ v (hP v) hu, mul_comm (χ _)]
    rw [hfun] at hM
    exact hM.unique ((hprod t ht).mul hH)
  -- the identity theorem on `ℂ ∖ {1}`
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hLan : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      (DirichletCharacter.differentiableAt_LFunction χ w (Or.inl hw)).differentiableWithinAt) hU
  have hRan : AnalyticOnNhd ℂ (fun t => f t / (t - 1) ^ m * E t) {1}ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU
    have hw1 : (w - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hw)
    exact (((hf w).div ((differentiableAt_id.sub_const 1).pow m) hw1).mul (hEdiff w)).differentiableWithinAt
  have hEq := hLan.eqOn_of_preconnected_of_eventuallyEq hRan
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
    (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)) fun t ht => heq t ht)
  have hR0 : f s / (s - 1) ^ m * E s = 0 := (hEq hs1).symm.trans hz
  have hf0 : f s = 0 := by
    rcases mul_eq_zero.1 hR0 with h | h
    · rcases div_eq_zero_iff.1 h with h' | h'
      · exact h'
      · exact absurd h' (pow_ne_zero _ (sub_ne_zero.2 hs1))
    · exact absurd h (hEne h0)
  exact hfz s h0 hf0

/-- OpenAI's Dirichlet node `DirichletCriticalLine`: every zero of every Dirichlet `L(χ, s)` in `0 < Re s < 1` has
`Re s = ½`, by `dirichlet_zero_re`. On the proof path: door (b) takes it to the GRH root. -/
theorem dirichletCriticalLine : RH.OpenAIERH.DirichletCriticalLine := by
  intro N _ χ s h0 h1 hz
  exact dirichlet_zero_re N χ h0 (fun e => by rw [e] at h1; norm_num at h1) hz

/-- **The statement of the GRH root, from Alpöge's Artin ERH**: for every modulus `N ≠ 0`, every Dirichlet character
`χ mod N` and every `s` with `½ < Re s`, `L(χ, s) ≠ 0`, except the pole of the trivial character at `s = 1`. On the
proof path: `RH.generalized_riemann_hypothesis` by door (b) on `dirichletCriticalLine`. -/
theorem generalized_riemann_hypothesis : type_of% @RH.generalized_riemann_hypothesis :=
  RH.OpenAIERH.generalized_riemann_hypothesis_of_dirichletCriticalLine dirichletCriticalLine

end RH.AlpogePortTargets
