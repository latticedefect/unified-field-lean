import Vendor.Whole.Dec27.SyntheticRR.ArtinHP
import Vendor.Whole.Dec27.SyntheticRR.DirichletMeet
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Artin.ComparatorBridge
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# OpenAI's Artin order of `χ` is the order of `L(χ, s)`; the χ-block of the Artin operator is χ's (2026-12-27)

Tom, 2026-12-27: "Build the bridge", "Join SAC Artin.order to galRep so the χ-block equals χ's operator".

**The Euler factors.** The SAC's Artin `L`-function (`BSDSpec.Artin`) is built from Euler factors at absolute values of
`ℚ̄`, with arithmetic Frobenius in `Gal(ℚ̄/ℚ)`. For a Dirichlet character `χ` mod `N`, `galRep N χ` (the tree's `χ` on
`Gal(ℚ(ζ_N)/ℚ)`) inflated to `Gal(ℚ̄/ℚ)` through any `j : ℚ(ζ_N) → ℚ̄` acts by `χ(cycMod g)`, OpenAI's mod-`N` cyclotomic
character (`galEquivZMod_restrict`, `inflate_galRep_apply`). At OpenAI's canonical prolongation of each place
(`BSDSpec.Abelian.Prolong.canon`), their `cycMod_inertia` and `cycMod_arithFrob` compute every Euler factor of every
`Factors`: `(1 − χ(p) p^{−s})^{−1}` at `p ∤ N` (`finite_galRep_unram`) and `((1 − c p^{−s})^d)^{−1}`, `‖c‖ ≤ 1`, at `p ∣ N`
(`finite_galRep`). So OpenAI's `L D` is Mathlib's `L(χ, s)` times finitely many factors with no zeros or poles on
`Re s > 0` (`LD_eq`).

**The order.** OpenAI's `OrderSpec` (in their public `BSDSpec.Artin.headline`) says `Artin.order ρ s` is the analytic order
of any completed `ξ` that matches `L D` on `Re s > 1` up to `(s(s − 1))^a Γ_D(s)`. The identity theorem on `Re s > 0` then
gives **`Artin.order (galRep N χ) s = ord_s L(χ, ·)` in the critical strip, for `χ ≠ 1`** (`order_galRep`).

**The χ-block.** `χ` is an irreducible character of `Gal(ℚ(ζ_N)/ℚ)` (`chiChar`); OpenAI's multiplicity there is the Artin
order (`mult_chiChar`, their `Formula.multiplicity`), so on the critical line it is nonzero exactly at the zeros of
`L(χ, s)` (`mult_chiChar_ne_zero_iff`), and every model of `chiChar` is `1 × 1` (`model_chiChar_d`). The indices of the
Artin operator of `ℚ(ζ_N)` with character `chiChar` are then in ordinate-preserving bijection with the zeros of `L(χ, s)`
in the strip (`chiBlock_equiv`); the relabelling is a unitary of `ℓ²` and intertwines the generators (`reindex_gGen`), so
**the χ-block of the Artin Hilbert–Pólya operator is χ's operator** (`chiBlock_eq_chi_operator`, outright from OpenAI's
proof: `chiBlock_eq_chi_operator_sac`), and for even `χ` its eigenvalues are the real zeros of the transform of Laugesen's
F series (`chiBlock_F_series_sac`).
-/

open MeasureTheory Filter Topology NumberField IsDedekindDomain
open RH.CyclotomicStitch.Artin (galRep galRep_apply)
open RH.OpenAIERH.Join (Kc)
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

namespace RH.SyntheticRR.ArtinBridge

variable (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)

section Bridge

open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- **Mathlib's `galEquivZMod` of the restriction is OpenAI's cyclotomic character**: both are the exponent by which `g`
acts on the `N`-th roots of unity. -/
theorem galEquivZMod_restrict (j : Kc N →ₐ[ℚ] AlgebraicClosure ℚ) (g : Gal(AlgebraicClosure ℚ/ℚ)) :
    letI := j.toRingHom.toAlgebra
    IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) (AlgEquiv.restrictNormalHom (Kc N) g) = cycMod ℚ N g := by
  letI := j.toRingHom.toAlgebra
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Kc N, IsPrimitiveRoot ζ N :=
    ⟨IsCyclotomicExtension.zeta N ℚ (Kc N), IsCyclotomicExtension.zeta_spec N ℚ (Kc N)⟩
  have hζ' : IsPrimitiveRoot (j ζ) N := hζ.map_of_injective j.injective
  have hpow : ζ ^ N = 1 := hζ.pow_eq_one
  set a := IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) (AlgEquiv.restrictNormalHom (Kc N) g)
  have h1 : g (j ζ) = (j ζ) ^ (a : ZMod N).val := by
    have hr := AlgEquiv.restrictNormal_commutes g (Kc N) ζ
    have hc : algebraMap (Kc N) (AlgebraicClosure ℚ) ζ = j ζ := rfl
    rw [hc] at hr
    rw [← hr, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq N (Kc N) _ hpow, map_pow]
    rfl
  have h2 : g (j ζ) = (j ζ) ^ (cycMod ℚ N g : ZMod N).val := cycMod_spec g (by rw [← map_pow, hpow, map_one])
  rw [h1] at h2
  apply Units.ext
  exact ZMod.val_injective N (hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2)

/-- **The inflated `galRep N χ` acts by `χ(cycMod g)`.** -/
theorem inflate_galRep_apply (j : Kc N →ₐ[ℚ] AlgebraicClosure ℚ) (g : BSDSpec.Artin.G ℚ) (x : ℂ) :
    BSDSpec.Artin.inflate (galRep N χ) j g x = χ ((cycMod ℚ N g : (ZMod N)ˣ) : ZMod N) * x := by
  unfold BSDSpec.Artin.inflate
  letI := j.toRingHom.toAlgebra
  show galRep N χ (AlgEquiv.restrictNormalHom (Kc N) g) x = _
  rw [galRep_apply]
  have h := galEquivZMod_restrict N j g
  exact congrArg (fun u : (ZMod N)ˣ => χ (u : ZMod N) * x) h

/-! ## The Euler factors -/

section Euler

variable (j : Kc N →ₐ[ℚ] AlgebraicClosure ℚ)

/-- The inflated representation. -/
noncomputable abbrev rho : Representation ℂ (BSDSpec.Artin.G ℚ) ℂ := BSDSpec.Artin.inflate (galRep N χ) j

/-- OpenAI's canonical prolongation of a finite place, as a `BSDSpec.Artin.Prolong` (`BSDSpec.Abelian.Prolong.canon`). -/
noncomputable def prolonged (v : FPlace ℚ) : BSDSpec.Artin.Prolong v.toPrime :=
  ⟨(BSDSpec.Abelian.Prolong.canon v).abs, (BSDSpec.Abelian.Prolong.canon v).nonarch,
    (BSDSpec.Abelian.Prolong.canon v).above, (BSDSpec.Abelian.Prolong.canon v).normalization⟩

theorem prolonged_arithmetic (v : FPlace ℚ) : BSDSpec.Artin.arithmetic (prolonged v) v.arithFrob :=
  BSDSpec.Abelian.Prolong.canon_arithmetic v

theorem prolonged_inertia (v : FPlace ℚ) (τ : BSDSpec.Artin.G ℚ) :
    BSDSpec.Artin.inertia (prolonged v) τ ↔ τ ∈ v.inertia :=
  BSDSpec.Abelian.Prolong.canon_inertia v τ

/-- **Every Euler factor of OpenAI's `Factors` is `((1 − c q^{−s})^d)^{−1}` with `‖c‖ ≤ 1`**: on the inertia invariants (a
subspace of `ℂ`) arithmetic Frobenius is the scalar `χ(cycMod Frob)`. -/
theorem finite_galRep (D : BSDSpec.Artin.Factors (rho N χ j)) (v : FPlace ℚ) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∃ d : ℕ, ∀ s : ℂ,
      D.finite v.toPrime s = ((1 - ((BSDSpec.Artin.q v.toPrime : ℕ) : ℂ) ^ (-s) * c) ^ d)⁻¹ := by
  obtain ⟨W, F, -, hF, he⟩ := D.euler (prolonged v) v.arithFrob (prolonged_arithmetic v)
  refine ⟨χ ((cycMod ℚ N v.arithFrob : (ZMod N)ˣ) : ZMod N), DirichletCharacter.norm_le_one χ _,
    Module.finrank ℂ W, fun s => ?_⟩
  rw [he s, RH.AlpogePortTargets.det_one_sub_smul_scalar F _ (fun x => by rw [hF x, inflate_galRep_apply])]

/-- **At `p ∤ N` the Euler factor is `(1 − χ(p) p^{−s})^{−1}`**: inertia acts trivially (`cycMod_inertia`) and arithmetic
Frobenius acts by `χ(p)` (`cycMod_arithFrob`). -/
theorem finite_galRep_unram (D : BSDSpec.Artin.Factors (rho N χ j)) (v : FPlace ℚ) (hv : ¬ v.p.val ∣ N) (s : ℂ) :
    D.finite v.toPrime s =
      (1 - ((BSDSpec.Artin.q v.toPrime : ℕ) : ℂ) ^ (-s) * χ ((BSDSpec.Artin.q v.toPrime : ℕ) : ZMod N))⁻¹ := by
  obtain ⟨W, F, hW, hF, he⟩ := D.euler (prolonged v) v.arithFrob (prolonged_arithmetic v)
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [hW]
    intro g hg
    rw [inflate_galRep_apply, cycMod_inertia v hv ((prolonged_inertia v g).mp hg), Units.val_one, map_one, one_mul]
  have hfrob : ((cycMod ℚ N v.arithFrob : (ZMod N)ˣ) : ZMod N) = ((BSDSpec.Artin.q v.toPrime : ℕ) : ZMod N) := by
    rw [cycMod_arithFrob v hv, FPlace.q_eq]
    rfl
  subst htop
  rw [he s, RH.AlpogePortTargets.det_one_sub_smul_scalar F (χ ((BSDSpec.Artin.q v.toPrime : ℕ) : ZMod N))
    (fun x => by rw [hF x, inflate_galRep_apply, hfrob]), finrank_top, Module.finrank_self, pow_one]

end Euler

/-! ## The Artin order is the order of `L(χ, s)` -/

theorem absNorm_eq_p (v : FPlace ℚ) : (v.p : ℕ) = Ideal.absNorm v.toPrime.asIdeal := by
  have hq := RH.OpenAIERH.absNorm_prime v.toPrime
  have hd : (v.p : ℕ) ∣ BSDSpec.Artin.q v.toPrime := (BSDSpec.Abelian.Prolong.dvd_q_iff v v.p).mpr rfl
  exact (Nat.prime_dvd_prime_iff_eq v.p.2 hq).mp hd

/-- **OpenAI's `L D` is `L(χ, s)` times the Euler factors at the primes dividing `N`**, on `Re s > 1`. -/
theorem LD_eq (j : Kc N →ₐ[ℚ] AlgebraicClosure ℚ) (D : BSDSpec.Artin.Factors (rho N χ j))
    (hprod : ∀ s : ℂ, 1 < s.re → HasProd (fun v => D.finite v s) (BSDSpec.Artin.L D s))
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hS : ∀ v, v ∈ S ↔ Ideal.absNorm v.asIdeal ∣ N) {s : ℂ} (hs : 1 < s.re) :
    BSDSpec.Artin.L D s = DirichletCharacter.LFunction χ s * ∏ v ∈ S, D.finite v s := by
  have hM : HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction χ s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact RH.OpenAIERH.primeEquiv.hasProd_iff.2 (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs)
  have hH : HasProd (fun v => if v ∈ S then D.finite v s else 1) (∏ v ∈ S, D.finite v s) := by
    have := hasProd_prod_of_ne_finset_one (s := S) (L := SummationFilter.unconditional _)
      (f := fun v => if v ∈ S then D.finite v s else 1) (fun v hv => if_neg hv)
    convert this using 1
    exact Finset.prod_congr rfl fun v hv => (if_pos hv).symm
  have hfun : (fun v => D.finite v s) = fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹ *
        if v ∈ S then D.finite v s else 1 := by
    funext v
    by_cases hv : v ∈ S
    · rw [if_pos hv]
      have hdvd := (hS v).mp hv
      rw [MulChar.map_nonunit χ ?_, zero_mul, sub_zero, inv_one, one_mul]
      rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (RH.OpenAIERH.absNorm_prime v)]
      exact fun h => h hdvd
    · rw [if_neg hv, mul_one]
      set w := FPlace.equivPrime.symm v with hw
      have hwv : w.toPrime = v := FPlace.equivPrime.apply_symm_apply v
      have hpN : ¬ w.p.val ∣ N := by
        rw [absNorm_eq_p, hwv]
        exact fun h => hv ((hS v).mpr h)
      have := finite_galRep_unram N χ j D w hpN s
      rw [hwv] at this
      rw [this, mul_comm (((BSDSpec.Artin.q v : ℕ) : ℂ) ^ (-s))]
      rfl
  have h := hprod s hs
  rw [hfun] at h
  exact h.unique (hM.mul hH)

/-- The half-plane `Re s > 0` is preconnected. -/
theorem isPreconnected_re_pos : IsPreconnected {t : ℂ | 0 < t.re} :=
  (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected

theorem differentiableAt_Gammaℝ {t : ℂ} (ht : 0 < t.re) : DifferentiableAt ℂ Complex.Gammaℝ t := by
  have h := (Complex.differentiable_Gammaℝ_inv t).inv (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ht))
  convert h using 1
  funext x
  simp

/-- **OpenAI's Artin order of `galRep N χ` is the order of `L(χ, s)`** in the critical strip, for `χ ≠ 1`. -/
theorem order_galRep (hχ : χ ≠ 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ((BSDSpec.Artin.order (galRep N χ) s : ℕ) : ℕ∞) = analyticOrderAt (DirichletCharacter.LFunction χ) s := by
  classical
  obtain ⟨hH, hO, -⟩ := BSDSpec.Artin.headline
  obtain ⟨⟨j⟩, hO'⟩ := hO (Kc N)
  obtain ⟨hopen, hord⟩ := hO' ℂ (galRep N χ) j
  obtain ⟨-, -, hρ⟩ := hH ℚ
  obtain ⟨⟨D⟩, hD⟩ := hρ ℂ (rho N χ j) hopen
  obtain ⟨hprodne, hxi, -⟩ := hD D
  obtain ⟨ξ, hξ, -⟩ := hxi 0
  rw [← hord D 0 ξ hξ s]
  -- the primes dividing `N`
  have hfin : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∣ N}.Finite := by
    have := (N.divisors.finite_toSet).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal)
      (fun v _ w _ hvw => RH.OpenAIERH.primeEquiv.injective (Subtype.ext hvw))
    refine this.subset fun v hv => ?_
    simpa [Nat.mem_divisors, NeZero.ne N] using hv
  set S := hfin.toFinset with hS
  have hSmem : ∀ v, v ∈ S ↔ Ideal.absNorm v.asIdeal ∣ N := fun v => by simp [hS]
  -- the Euler factors at `p ∣ N`: analytic and nonzero on `Re t > 0`
  have hfac : ∀ v : HeightOneSpectrum (𝓞 ℚ), ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∃ d : ℕ, ∀ t : ℂ,
      D.finite v t = ((1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-t) * c) ^ d)⁻¹ := by
    intro v
    obtain ⟨c, hc, d, h⟩ := finite_galRep N χ j D (FPlace.equivPrime.symm v)
    have hwv : (FPlace.equivPrime.symm v).toPrime = v := FPlace.equivPrime.apply_symm_apply v
    rw [hwv] at h
    exact ⟨c, hc, d, h⟩
  choose c hc d hcd using hfac
  have hbase : ∀ v {t : ℂ}, 0 < t.re → (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-t) * c v) ^ d v ≠ 0 :=
    fun v t ht => RH.AlpogePortTargets.one_sub_mul_pow_ne_zero (RH.AlpogePortTargets.norm_absNorm_cpow_lt_one v ht)
      (hc v) (d v)
  set E : ℂ → ℂ := fun t => ∏ v ∈ S, D.finite v t with hE
  have hEne : ∀ {t : ℂ}, 0 < t.re → E t ≠ 0 := fun ht => Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [hcd v]; exact inv_ne_zero (hbase v ht)
  have hEdiff : ∀ {t : ℂ}, 0 < t.re → DifferentiableAt ℂ E t := by
    intro t ht
    have : E = ∏ v ∈ S, fun t : ℂ => D.finite v t := by funext t; simp [hE, Finset.prod_apply]
    rw [this]
    refine DifferentiableAt.finsetProd fun v _ => ?_
    have hfun : (fun t : ℂ => D.finite v t) =
        fun t => ((1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-t) * c v) ^ d v)⁻¹ := funext (hcd v)
    rw [hfun]
    have hp0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (RH.OpenAIERH.absNorm_prime v).ne_zero
    have h1 : Differentiable ℂ (fun t : ℂ => ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-t)) :=
      differentiable_id.neg.const_cpow (Or.inl hp0)
    exact ((((differentiable_const (1 : ℂ)).sub (h1.mul (differentiable_const (c v)))).pow (d v)) t).inv
      (hbase v ht)
  -- the right-hand side `u · L`
  set a := BSDSpec.Artin.a (rho N χ j)
  set u : ℂ → ℂ := fun t => (t * (t - 1)) ^ a * BSDSpec.Artin.Gamma D t * E t with hu
  have hudiff : ∀ {t : ℂ}, 0 < t.re → DifferentiableAt ℂ u t := by
    intro t ht
    have hG : DifferentiableAt ℂ (BSDSpec.Artin.Gamma D) t := by
      unfold BSDSpec.Artin.Gamma
      have h1 := differentiableAt_Gammaℝ ht
      have h2 : DifferentiableAt ℂ (fun t => Complex.Gammaℝ (t + 1)) t :=
        (differentiableAt_Gammaℝ (by simp; linarith)).comp t (differentiableAt_id.add_const 1)
      exact (h1.pow _).mul (h2.pow _)
    exact (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).pow a).mul hG).mul (hEdiff ht)
  have hune : u s ≠ 0 := by
    have h1 : s * (s - 1) ≠ 0 := mul_ne_zero (fun h => by rw [h] at hs0; simp at hs0)
      (sub_ne_zero.mpr fun h => by rw [h] at hs1; simp at hs1)
    have hG : BSDSpec.Artin.Gamma D s ≠ 0 := by
      unfold BSDSpec.Artin.Gamma
      exact mul_ne_zero (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs0))
        (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)))
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) hG) (hEne hs0)
  have hLdiff := DirichletCharacter.differentiable_LFunction hχ
  -- the identity theorem on `Re t > 0`
  have hU : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hξan : AnalyticOnNhd ℂ ξ {t : ℂ | 0 < t.re} :=
    DifferentiableOn.analyticOnNhd (hξ.1.differentiableOn) hU
  have hRan : AnalyticOnNhd ℂ (fun t => u t * DirichletCharacter.LFunction χ t) {t : ℂ | 0 < t.re} :=
    DifferentiableOn.analyticOnNhd (fun t ht => ((hudiff ht).mul (hLdiff t)).differentiableWithinAt) hU
  have heq : ∀ t : ℂ, 1 < t.re → ξ t = u t * DirichletCharacter.LFunction χ t := by
    intro t ht
    rw [hξ.2 t ht, LD_eq N χ j D (fun t ht => (hprodne t ht).1) S hSmem ht]
    simp only [hu, hE, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    ring
  have hEq := hξan.eqOn_of_preconnected_of_eventuallyEq hRan isPreconnected_re_pos
    (show (2 : ℂ) ∈ {t : ℂ | 0 < t.re} by simp)
    (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)) fun t ht => heq t ht)
  have hloc : ξ =ᶠ[𝓝 s] fun t => u t * DirichletCharacter.LFunction χ t :=
    Filter.eventually_of_mem (hU.mem_nhds hs0) fun t ht => hEq ht
  have huan : AnalyticAt ℂ u s :=
    (DifferentiableOn.analyticAt (fun t ht => (hudiff ht).differentiableWithinAt) (hU.mem_nhds hs0))
  have hLan : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := hLdiff.analyticAt s
  rw [analyticOrderAt_congr hloc, show (fun t => u t * DirichletCharacter.LFunction χ t) =
    u * DirichletCharacter.LFunction χ from rfl, analyticOrderAt_mul huan hLan,
    huan.analyticOrderAt_eq_zero.mpr hune, zero_add]

end Bridge

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## The character of `galRep`, and OpenAI's multiplicity -/

/-- A one-dimensional representation is irreducible. -/
theorem galRep_irreducible : (galRep N χ).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have := congrArg Subrepresentation.toSubmodule h
    exact (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤) this
  · rcases Ideal.eq_bot_or_top W.toSubmodule with h | h
    · left; exact Subrepresentation.toSubmodule_injective h
    · right; exact Subrepresentation.toSubmodule_injective h

/-- `χ` as an irreducible character of `Gal(ℚ(ζ_N)/ℚ)` in OpenAI's sense. -/
noncomputable def chiChar : Spectral.Character (Kc N) :=
  ⟨(galRep N χ).character, ℂ, inferInstance, inferInstance, inferInstance, galRep N χ, galRep_irreducible N χ, rfl⟩

/-- **OpenAI's multiplicity at `chiChar` is the Artin order of `galRep N χ`** (their `Formula.multiplicity`). -/
theorem mult_chiChar {w : Weights} (hF : Spectral.Formula w (Kc N)) (z : ℂ) :
    Spectral.mult (chiChar N χ) z = OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Artin.order (galRep N χ) z :=
  ((hF.multiplicity (chiChar N χ) z).1 ℂ (galRep N χ) (galRep_irreducible N χ) rfl).symm

/-- **On the critical line, OpenAI's multiplicity is nonzero exactly at the zeros of `L(χ, s)`.** -/
theorem mult_chiChar_ne_zero_iff {w : Weights} (hF : Spectral.Formula w (Kc N)) (hχ : χ ≠ 1) (v : ℝ) :
    Spectral.mult (chiChar N χ) (Spectral.critical v) ≠ 0 ↔
      DirichletCharacter.LFunction χ (Spectral.critical v) = 0 := by
  have hre : (Spectral.critical v).re = 1 / 2 := by simp [Spectral.critical]
  have ho := order_galRep N χ hχ (s := Spectral.critical v) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  have han : AnalyticAt ℂ (DirichletCharacter.LFunction χ) (Spectral.critical v) :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt _
  rw [mult_chiChar N χ hF, ← han.analyticOrderAt_ne_zero, ← ho]
  exact_mod_cast Iff.rfl

/-- The dimension of a model is the character's value at `1`. -/
theorem model_d_eq {K : Type} [Field K] [NumberField K] {ψ : Spectral.Character K} (M : Spectral.Model ψ) :
    (M.d : ℂ) = ψ.fn 1 := by
  have h1 := M.trace 1
  rw [map_one, Matrix.trace_one, Fintype.card_fin] at h1
  exact h1

/-- The model of `chiChar` is one-by-one. -/
theorem model_chiChar_d (M : Spectral.Model (chiChar N χ)) : M.d = 1 := by
  have h1 := model_d_eq M
  have : (chiChar N χ).fn 1 = 1 := by
    show (galRep N χ).character 1 = 1
    rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_self]
    simp
  rw [this] at h1
  exact_mod_cast h1

/-! ## The χ-block of the Artin operator is χ's operator -/

section Reindex

variable {ι κ : Type} (e : ι ≃ κ)

/-- Relabelling `ℓ²` along a bijection of indices. -/
noncomputable def reindex (f : Generic.HI κ) : Generic.HI ι :=
  ⟨fun i => (f : Generic.HI κ) (e i), by
    show Memℓp (fun i => (f : Generic.HI κ) (e i)) 2
    have hf := lp.memℓp f
    rw [memℓp_gen_iff (by norm_num)] at hf ⊢
    exact (e.summable_iff.mpr hf)⟩

theorem reindex_apply (f : Generic.HI κ) (i : ι) : (reindex e f : Generic.HI ι) i = (f : Generic.HI κ) (e i) := rfl

theorem norm_reindex (f : Generic.HI κ) : ‖reindex e f‖ = ‖f‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1
  exact e.tsum_eq (fun k => ‖(f : Generic.HI κ) k‖ ^ (2 : ENNReal).toReal)

theorem reindex_bijective : Function.Bijective (reindex e) := by
  refine ⟨fun f g h => ?_, fun g => ⟨reindex e.symm g, ?_⟩⟩
  · apply lp.ext; funext k
    have := congrArg (fun F : Generic.HI ι => (F : Generic.HI ι) (e.symm k)) h
    simpa [reindex_apply] using this
  · apply lp.ext; funext i
    simp [reindex_apply]

/-- **Relabelling intertwines the generators**: if `ord_κ ∘ e = ord_ι`, the relabelled domain is the domain and
`A_ι (R f) = R (A_κ f)`. -/
theorem reindex_gGen (ordκ : κ → ℝ) (ordι : ι → ℝ) (h : ∀ i, ordκ (e i) = ordι i) (f : (Generic.gGen ordκ).domain) :
    ∃ hf : reindex e (f : Generic.HI κ) ∈ (Generic.gGen ordι).domain,
      (Generic.gGen ordι ⟨_, hf⟩ : Generic.HI ι) = reindex e (Generic.gGen ordκ f : Generic.HI κ) := by
  have hcoord : (fun i => (ordι i : ℂ) * (reindex e (f : Generic.HI κ) : Generic.HI ι) i) =
      ⇑(reindex e (Generic.gGen ordκ f : Generic.HI κ) : Generic.HI ι) := by
    funext i
    rw [reindex_apply, reindex_apply, Generic.gGen_apply, h]
  refine ⟨?_, ?_⟩
  · show Memℓp (fun i => (ordι i : ℂ) * (reindex e (f : Generic.HI κ) : Generic.HI ι) i) 2
    rw [hcoord]
    exact lp.memℓp _
  · apply lp.ext
    exact hcoord

end Reindex

/-- The χ-block of the Artin index for `ℚ(ζ_N)`: the indices whose character is `chiChar`. -/
def chiBlock (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) :=
  {x : artinIdx M // x.1.1.1 = chiChar N χ}

/-- **The χ-block of the Artin index is in bijection with the zeros of `L(χ, s)`, ordinates kept.** -/
theorem chiBlock_equiv {w : Weights} (hF : Spectral.Formula w (Kc N)) (hχ : χ ≠ 1)
    (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) :
    ∃ e : chiBlock N χ M ≃ RH.SyntheticRR.DirichletF.zerosChi χ,
      ∀ x, RH.SyntheticRR.DirichletF.ordChi χ (e x) = artinOrd M x.1 := by
  have hd : ∀ a : ArtinZero (Kc N), a.1.1 = chiChar N χ → (M a.1.1).d = 1 := by
    intro a ha
    rw [ha]
    exact model_chiChar_d N χ _
  let f : chiBlock N χ M → RH.SyntheticRR.DirichletF.zerosChi χ := fun x =>
    ⟨Spectral.critical x.1.1.1.2, by
      have hm := x.1.1.2
      rw [x.2] at hm
      exact (mult_chiChar_ne_zero_iff N χ hF hχ _).mp hm, by simp [Spectral.critical], by
      simp [Spectral.critical]; norm_num⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun s => ?_⟩
    · obtain ⟨⟨a, i⟩, ha⟩ := x
      obtain ⟨⟨b, k⟩, hb⟩ := y
      have hv : a.1.2 = b.1.2 := by
        have := congrArg (fun z : RH.SyntheticRR.DirichletF.zerosChi χ => z.1.im) hxy
        simpa [f, Spectral.critical] using this
      have hab : a = b := Subtype.ext (Prod.ext (ha.trans hb.symm) hv)
      subst hab
      have hd1 := hd a ha
      have hik : i = k := by
        apply Prod.ext <;> apply Fin.ext
        · have h1 := i.1.isLt; have h2 := k.1.isLt; omega
        · have h1 := i.2.isLt; have h2 := k.2.isLt; omega
      subst hik
      rfl
    · have hline := RH.SyntheticRR.DirichletF.zerosChi_line χ s
      have hm : Spectral.mult (chiChar N χ) (Spectral.critical s.1.im) ≠ 0 := by
        rw [mult_chiChar_ne_zero_iff N χ hF hχ]
        have : Spectral.critical s.1.im = s.1 := by
          rw [hline]; simp [Spectral.critical, RH.SyntheticRR.DirichletF.ordChi]; ring
        rw [this]
        exact s.2.1
      have hd0 : 0 < (M (chiChar N χ)).d := by rw [model_chiChar_d]; norm_num
      refine ⟨⟨⟨⟨(chiChar N χ, s.1.im), hm⟩, (⟨0, hd0⟩, ⟨0, hd0⟩)⟩, rfl⟩, ?_⟩
      apply Subtype.ext
      show Spectral.critical s.1.im = s.1
      rw [hline]; simp [Spectral.critical, RH.SyntheticRR.DirichletF.ordChi]; ring
  refine ⟨Equiv.ofBijective f hf, fun x => ?_⟩
  show (Spectral.critical x.1.1.1.2).im = x.1.1.1.2
  simp [Spectral.critical]

/-- **The χ-block of the Artin Hilbert–Pólya operator of `ℚ(ζ_N)` is χ's operator**: an ordinate-preserving bijection of
indices, a unitary relabelling of `ℓ²`, and the generators intertwined. -/
theorem chiBlock_eq_chi_operator {w : Weights} (hF : Spectral.Formula w (Kc N)) (hχ : χ ≠ 1)
    (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) :
    ∃ e : chiBlock N χ M ≃ RH.SyntheticRR.DirichletF.zerosChi χ,
      (∀ x, RH.SyntheticRR.DirichletF.ordChi χ (e x) = artinOrd M x.1) ∧
      Function.Bijective (reindex e) ∧ (∀ f, ‖reindex e f‖ = ‖f‖) ∧
      (∀ f : (Generic.gGen (RH.SyntheticRR.DirichletF.ordChi χ)).domain,
        ∃ hf : reindex e (f : Generic.HI _) ∈ (Generic.gGen fun x : chiBlock N χ M => artinOrd M x.1).domain,
          (Generic.gGen (fun x : chiBlock N χ M => artinOrd M x.1) ⟨_, hf⟩ : Generic.HI _) =
            reindex e (Generic.gGen (RH.SyntheticRR.DirichletF.ordChi χ) f : Generic.HI _)) ∧
      ∀ t : ℝ, Generic.GIsEigenvalue (fun x : chiBlock N χ M => artinOrd M x.1) t ↔
        Generic.GIsEigenvalue (RH.SyntheticRR.DirichletF.ordChi χ) t := by
  obtain ⟨e, he⟩ := chiBlock_equiv N χ hF hχ M
  refine ⟨e, he, reindex_bijective e, norm_reindex e, fun f => reindex_gGen e _ _ he f, fun t => ?_⟩
  rw [Generic.gIsEigenvalue_iff, Generic.gIsEigenvalue_iff]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨e x, he x⟩
  · rintro ⟨s, rfl⟩; exact ⟨e.symm s, by rw [← he, Equiv.apply_symm_apply]⟩

/-- **Outright**: with OpenAI's formula for `ℚ(ζ_N)` from their proof, the χ-block of the Artin operator is χ's operator
for every Dirichlet character `χ ≠ 1`, and so, for even `χ`, its eigenvalues are the real zeros of the F series' transform. -/
theorem chiBlock_eq_chi_operator_sac (hχ : χ ≠ 1) (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) :
    ∃ e : chiBlock N χ M ≃ RH.SyntheticRR.DirichletF.zerosChi χ,
      (∀ x, RH.SyntheticRR.DirichletF.ordChi χ (e x) = artinOrd M x.1) ∧
      ∀ t : ℝ, Generic.GIsEigenvalue (fun x : chiBlock N χ M => artinOrd M x.1) t ↔
        Generic.GIsEigenvalue (RH.SyntheticRR.DirichletF.ordChi χ) t := by
  obtain ⟨w, A, hA⟩ := OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.result
  obtain ⟨e, he, -, -, -, heig⟩ := chiBlock_eq_chi_operator N χ (hA.energy (Kc N)) hχ M
  exact ⟨e, he, heig⟩

theorem chiBlock_F_series_sac (hN : 1 < N) (hχ : χ ≠ 1) (heven : χ.Even)
    (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) (t : ℝ) :
    Generic.GIsEigenvalue (fun x : chiBlock N χ M => artinOrd M x.1) t ↔
      RH.SyntheticRR.DirichletF.Fhat χ t = 0 := by
  obtain ⟨-, -, heig⟩ := chiBlock_eq_chi_operator_sac N χ hχ M
  rw [heig, RH.SyntheticRR.DirichletF.eigenvalue_iff_Fhat χ hN hχ heven]

end RH.SyntheticRR.ArtinBridge
