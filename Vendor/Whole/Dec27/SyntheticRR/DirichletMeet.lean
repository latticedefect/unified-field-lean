import Vendor.Whole.Dec27.SyntheticRR.DirichletF
import Vendor.Whole.Dec27.SyntheticRR.GenericHP
import Vendor.Whole.Dec24.AlpogePortTargets.DirichletGRH

/-!
# The F series, the Hilbert–Pólya operator and the Artin `L`-function of a Dirichlet character meet (2026-12-27)

Tom, 2026-12-27: "and with artin do we have the F series now", "so both they should meet".

For an even Dirichlet character `χ ≠ 1` mod `N > 1`:

* **the F series and `L(χ, s)`** (`zero_iff_Fhat`): for real `t`, `L(χ, ½ + it) = 0` iff `F̂_χ(t) = ∫ F_χ(x) e^{itx} dx = 0`,
  since `L = Λ/Γℝ` (Mathlib) and `Λ(½ + it, χ) = N^{−½−it} F̂_χ(t)` (`DirichletF.completedLFunction_line`);
* **the Hilbert–Pólya operator of `χ`** (`GenericHP` over the zeros of `L(χ, s)` in the strip, ordinate `Im s`): self-adjoint
  (`chiGen_isSelfAdjoint`), every zero on the line by the tree's `RH.AlpogePortTargets.dirichletCriticalLine`, and **its
  eigenvalues are exactly the real zeros of the F series' transform** (`eigenvalue_iff_Fhat`);
* **the Artin `L`-function** (`dirichlet_eq_artin`, the decomposition inside the tree's `dirichlet_zero_re`, exported):
  `L(χ, s) = E(s) f(s)/(s − 1)^m` on `ℂ ∖ {1}`, with `f` Alpöge's entire Artin function of `galRep N χ`, `χ` as a
  representation of `Gal(ℚ(ζ_N)/ℚ)`, and `E` the finitely many Euler factors at `p ∣ N`, nonzero on `Re s > 0`. So
  `L(χ, s)` and the Artin `L`-function of `galRep N χ` have the same zeros in the strip (`zero_iff_artin`).

**They meet** (`meet`): `t` is an eigenvalue of the Hilbert–Pólya operator of `χ` ⟺ the F series' transform vanishes at `t`
⟺ the Artin `L`-function of `galRep N χ` vanishes at `½ + it`. Not joined: OpenAI's `BSDSpec.Artin.order` for `galRep N χ`
(the SAC's Artin `L`, `ArtinHP.lean`), which is defined from Euler factors at the absolute values of `ℚ̄`; the tree's
bridges reach the ERH port's `HasArtinEulerFactors` (`artinERH_openai`) and Alpöge's `IsEulerFactor`, not the SAC's.
-/

open Complex MeasureTheory Set Filter Topology NumberField IsDedekindDomain
open Alpoge.ArtinHolomorphy.ArtinLSeries
open RH.CyclotomicStitch.Artin (galRep)
open RH.OpenAIERH.Join (Kc)

namespace RH.SyntheticRR.DirichletF

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-! ## The F series and `L(χ, s)` -/

/-- The transform of the F series on the line, `F̂_χ(z) = ∫ F_χ(x) e^{izx} dx`. -/
noncomputable def Fhat (z : ℂ) : ℂ := ∫ t : ℝ, Fchi χ t * Complex.exp (z * Complex.I * t)

theorem cpow_ne_zero_nat {w : ℂ} : (N : ℂ) ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast NeZero.ne N)]
  exact Complex.exp_ne_zero _

/-- **`L(χ, ½ + iz) = N^{−½−iz} F̂_χ(z)/Γℝ(½ + iz)`.** -/
theorem LFunction_line_eq (hN : 1 < N) (hχ : χ ≠ 1) (heven : χ.Even) (z : ℂ) :
    DirichletCharacter.LFunction χ (1 / 2 + z * Complex.I) =
      (N : ℂ) ^ (-(1 / 2 + z * Complex.I)) * Fhat χ z / Complex.Gammaℝ (1 / 2 + z * Complex.I) := by
  rw [DirichletCharacter.LFunction, ZMod.LFunction_eq_completed_div_gammaFactor_even heven.to_fun _
    (.inr (chi_zero χ hN)), ← DirichletCharacter.completedLFunction, completedLFunction_line χ hN hχ heven]
  rfl

/-- **The zeros of `L(χ, s)` on the line are the real zeros of the F series' transform.** -/
theorem zero_iff_Fhat (hN : 1 < N) (hχ : χ ≠ 1) (heven : χ.Even) (t : ℝ) :
    DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * Complex.I) = 0 ↔ Fhat χ t = 0 := by
  rw [LFunction_line_eq χ hN hχ heven]
  have hG : Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
  rw [div_eq_zero_iff, mul_eq_zero, or_iff_left hG]
  simp [cpow_ne_zero_nat]

/-! ## The Hilbert–Pólya operator of `χ` -/

/-- The zeros of `L(χ, s)` in the critical strip. -/
def zerosChi : Type :=
  {s : ℂ // DirichletCharacter.LFunction χ s = 0 ∧ 0 < s.re ∧ s.re < 1}

/-- Their ordinates. -/
def ordChi (s : zerosChi χ) : ℝ := s.1.im

/-- **The Hilbert–Pólya operator of `χ`** is self-adjoint. -/
theorem chiGen_isSelfAdjoint : IsSelfAdjoint (Generic.gGen (ordChi χ)) := Generic.gGen_isSelfAdjoint _

/-- Every zero is on the line (the tree's `dirichletCriticalLine`). -/
theorem zerosChi_line (s : zerosChi χ) : s.1 = 1 / 2 + (ordChi χ s : ℂ) * Complex.I := by
  have hre := RH.AlpogePortTargets.dirichletCriticalLine N χ s.1 s.2.2.1 s.2.2.2 s.2.1
  apply Complex.ext <;> simp [hre, ordChi]

/-- **The eigenvalues of the Hilbert–Pólya operator of `χ` are the real zeros of the F series' transform.** -/
theorem eigenvalue_iff_Fhat (hN : 1 < N) (hχ : χ ≠ 1) (heven : χ.Even) (t : ℝ) :
    Generic.GIsEigenvalue (ordChi χ) t ↔ Fhat χ t = 0 := by
  rw [Generic.gIsEigenvalue_iff, ← zero_iff_Fhat χ hN hχ heven]
  constructor
  · rintro ⟨s, rfl⟩
    rw [← zerosChi_line χ s]
    exact s.2.1
  · intro h
    exact ⟨⟨_, h, by simp, by norm_num⟩, by simp [ordChi]⟩

/-! ## The Artin `L`-function of `galRep N χ` -/

/-- **`L(χ, s) = E(s) f(s)/(s − 1)^m` on `ℂ ∖ {1}`**, with `f` the entire Artin function of `galRep N χ` (Alpöge's ERH) and
`E` the Euler factors at `p ∣ N`, nonzero on `Re s > 0`: the decomposition of the tree's `dirichlet_zero_re`, exported. -/
theorem dirichlet_eq_artin :
    ∃ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ) (_ : ∀ v, IsEulerFactor (galRep N χ) v (P v)) (f : ℂ → ℂ) (E : ℂ → ℂ),
      Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ (galRep N χ).invariants)) ∧
      (∀ t : ℂ, 0 < t.re → E t ≠ 0) ∧
      ∀ s : ℂ, s ≠ 1 →
        DirichletCharacter.LFunction χ s = f s / (s - 1) ^ Module.finrank ℂ (galRep N χ).invariants * E s := by
  classical
  choose P hP using (w920300.v556251.w750324 ℚ (Kc N) ℂ (galRep N χ)).1
  obtain ⟨f, hf, hfz, hprod⟩ := RH.AlpogePortTargets.artinERH ℚ (Kc N) ℂ (galRep N χ) P hP
  set m := Module.finrank ℂ (galRep N χ).invariants
  have hfin : {v : RH.OpenAIERH.FinitePrime ℚ | Ideal.absNorm v.asIdeal ∣ N}.Finite := by
    have := (N.divisors.finite_toSet).preimage (f := fun v : RH.OpenAIERH.FinitePrime ℚ => Ideal.absNorm v.asIdeal)
      (fun v _ w _ hvw => RH.OpenAIERH.primeEquiv.injective (Subtype.ext hvw))
    refine this.subset fun v hv => ?_
    simpa [Nat.mem_divisors, NeZero.ne N] using hv
  set S := hfin.toFinset with hS
  choose c hc d hcd using fun v => RH.AlpogePortTargets.eulerFactor_galRep_shape N χ v (hP v)
  let E : ℂ → ℂ := fun t => ∏ v ∈ S, P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t))
  have hPne : ∀ v {t : ℂ}, 0 < t.re → P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-t)) ≠ 0 := fun v t ht => by
    rw [hcd v]
    exact RH.AlpogePortTargets.one_sub_mul_pow_ne_zero (RH.AlpogePortTargets.norm_absNorm_cpow_lt_one v ht) (hc v) (d v)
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
        rw [RH.AlpogePortTargets.eulerFactor_galRep_unramified N χ v (hP v) hu, mul_comm (χ _)]
    rw [hfun] at hM
    exact hM.unique ((hprod t ht).mul hH)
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
  exact ⟨P, hP, f, E, hf, hfz, hprod, fun t ht => hEne ht, fun s hs1 => hEq hs1⟩

/-- **`L(χ, s)` and the Artin `L`-function of `galRep N χ` have the same zeros in `Re s > 0`, `s ≠ 1`.** -/
theorem zero_iff_artin {f E : ℂ → ℂ} {m : ℕ} (hE : ∀ t : ℂ, 0 < t.re → E t ≠ 0)
    (hLf : ∀ s : ℂ, s ≠ 1 → DirichletCharacter.LFunction χ s = f s / (s - 1) ^ m * E s)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : DirichletCharacter.LFunction χ s = 0 ↔ f s = 0 := by
  rw [hLf s hs1]
  have h1 : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs1)
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h' | h'
    · rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' h1
    · exact absurd h' (hE s hs)
  · intro h
    rw [h, zero_div, zero_mul]

/-- **They meet.** For an even Dirichlet character `χ ≠ 1` mod `N > 1`, with `f` the Artin function of `galRep N χ`: `t` is
an eigenvalue of the Hilbert–Pólya operator of `χ` iff the F series' transform vanishes at `t` iff the Artin `L`-function
of `galRep N χ` vanishes at `½ + it`. -/
theorem meet (hN : 1 < N) (hχ : χ ≠ 1) (heven : χ.Even) :
    ∃ (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ) (_ : ∀ v, IsEulerFactor (galRep N χ) v (P v)) (f : ℂ → ℂ),
      Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ (galRep N χ).invariants)) ∧
      ∀ t : ℝ, (Generic.GIsEigenvalue (ordChi χ) t ↔ Fhat χ t = 0) ∧
        (Fhat χ t = 0 ↔ f (1 / 2 + (t : ℂ) * Complex.I) = 0) := by
  obtain ⟨P, hP, f, E, hf, -, hprod, hE, hLf⟩ := dirichlet_eq_artin χ
  refine ⟨P, hP, f, hf, hprod, fun t => ⟨eigenvalue_iff_Fhat χ hN hχ heven t, ?_⟩⟩
  rw [← zero_iff_Fhat χ hN hχ heven]
  refine zero_iff_artin χ hE hLf (by simp) ?_
  intro h
  have := congrArg Complex.re h
  norm_num at this

end RH.SyntheticRR.DirichletF
