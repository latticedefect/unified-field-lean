import Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicZeta
import Lib.Analytic.Primes.AuxiliaryPrimes
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev
import New.Endgame.PrimeError
import Lib.Analytic.PolyaVinogradov.PolyaVinogradov
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaRungs

/-!
# grh-compact's primes and Gauss sums in OpenAI's and the record's terms

- `splits_cyclotomic_of_modEq_one`, `auxPrime_cyclotomic_of_grhCompact`: a prime `p ≡ 1 mod N` splits completely in
  `ℚ(ζ_N)` (OpenAI's `Primes.Splits`), so grh-compact's prime in a log-window (`exists_prime_modEq_one_log_mem`) is the
  auxiliary split prime of OpenAI's `Chebotarev.auxPrime` at every cyclotomic field.
- `lambdaClass_eq_mass`: grh-compact's endgame weight `λ(p) = Λ(p)(1 − (p/d))[p ≡ 1 mod M]` is `2 log p` times OpenAI's
  Frobenius mass on `ℚ(ζ_{Md})` summed over the classes `a ≡ 1 mod M` with `(a/d) = −1`.
- `gaussSum_primitive_on_spin_circle`: the Gauss sum of every primitive character mod `q > 1` is the Satake point
  `√q e^{iθ}` of the record's rungs, on the spin circle of rung `q + 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CyclotomicStitch.Primes

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Filter

/-! ## The auxiliary split prime -/

/-- **A prime `p ≡ 1 mod N` splits completely in `ℚ(ζ_N)`**: every place over `p` has `e f = 1` (OpenAI's
`Primes.Splits`). -/
theorem splits_cyclotomic_of_modEq_one (N : ℕ) [NeZero N] (p : Nat.Primes) (hp : (p : ℕ) ≡ 1 [MOD N]) :
    Splits (CyclotomicField N ℚ) p := by
  intro v hv
  have hnd : ¬ (p : ℕ) ∣ N := by
    intro hd
    have hpp : (p : ℕ) ≡ 1 [MOD (p : ℕ)] := Nat.ModEq.of_dvd hd hp
    unfold Nat.ModEq at hpp
    rw [Nat.mod_self, Nat.mod_eq_of_lt p.prop.one_lt] at hpp
    exact zero_ne_one hpp
  have h1 : ((p : ℕ) : ZMod N) = 1 := by
    rw [← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hp
  rw [(RH.CyclotomicStitch.absNorm_eq_and_deg_eq p hnd v hv).2, h1, orderOf_one]

/-- **grh-compact's prime in a window is OpenAI's auxiliary split prime.** For every `N ≥ 1`, eventually in `m` there is
a prime `p` with `m² ≤ log p ≤ 2m²` that splits completely in `ℚ(ζ_N)`: the `auxPrime` field of OpenAI's
`Primes.Chebotarev (CyclotomicField N ℚ)`. It is grh-compact's `exists_prime_modEq_one_log_mem` at `M = 4N`, `k = 2`,
`U = W = m²`. On the proof path: a grh-compact theorem supplies the `auxPrime` input of OpenAI's `Chebotarev` at every
cyclotomic field. -/
theorem auxPrime_cyclotomic_of_grhCompact (N : ℕ) [NeZero N] :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits (CyclotomicField N ℚ) p := by
  have h4 : 4 ∣ 4 * N := dvd_mul_right 4 N
  have : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  have hW := exists_prime_modEq_one_log_mem (4 * N) 1 h4
  have hsq : Tendsto (fun m : ℝ => m ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hbig : ∀ᶠ m : ℝ in atTop, (((4 * N : ℕ) : ℝ)) ^ 2 ≤ m ^ 2 := hsq.eventually (eventually_ge_atTop _)
  filter_upwards [hsq.eventually hW, hbig] with m hm hb
  obtain ⟨p, hpp, hpmod, hlog⟩ := hm 2 (by norm_num) (by rw [pow_one]; exact_mod_cast hb) (m ^ 2)
    ⟨le_rfl, le_of_eq (pow_one _).symm⟩
  have hdvd : N ∣ (4 * N) ^ 2 := (dvd_mul_left N 4).trans (dvd_pow_self _ two_ne_zero)
  refine ⟨⟨p, hpp⟩, hlog.1, ?_, splits_cyclotomic_of_modEq_one N ⟨p, hpp⟩ (Nat.ModEq.of_dvd hdvd hpmod)⟩
  have h2 := hlog.2
  show Real.log (p : ℝ) ≤ 2 * m ^ 2
  linarith

/-! ## grh-compact's endgame weight as OpenAI's Frobenius mass -/

/-- **grh-compact's prime weight is OpenAI's Frobenius count.** For a prime `d`, `M ≥ 1` and a prime `p` prime to `Md`,
grh-compact's `lambdaClass d M p = Λ(p)(1 − (p/d))[p ≡ 1 mod M]` is `2 log p` times the sum of OpenAI's Frobenius mass
`mass σ_a p` on `ℚ(ζ_{Md})` over the classes `a mod Md` with `a ≡ 1 mod M` and `(a/d) = −1`. On the proof path: the
prime sum of grh-compact's inequality (⋆) is a one-sided count of primes in Frobenius classes of `ℚ(ζ_{Md})`, OpenAI's
central count. -/
theorem lambdaClass_eq_mass (d M : ℕ) [Fact d.Prime] [NeZero M] [NeZero (M * d)] (p : Nat.Primes)
    (hp : Nat.Coprime p (M * d)) :
    lambdaClass d M p = 2 * Real.log p *
      ∑ a ∈ Finset.univ.filter (fun a : (ZMod (M * d))ˣ =>
          ZMod.castHom (dvd_mul_right M d) (ZMod M) a = 1 ∧
          legendreSym d ((ZMod.castHom (dvd_mul_left d M) (ZMod d) a).val) = -1),
        mass (RH.OpenAIERH.Join.galPow (M * d) a) p := by
  have hpp := p.prop
  set u := RH.OpenAIERH.Join.unitOf (M * d) p hp with hu
  have hmu : mass (RH.OpenAIERH.Join.galPow (M * d) u) p = 1 := by
    rw [RH.OpenAIERH.Join.mass_galPow (M * d) p hp, if_pos rfl]
  have hma : ∀ a : (ZMod (M * d))ˣ, a ≠ u → mass (RH.OpenAIERH.Join.galPow (M * d) a) p = 0 := fun a ha => by
    rw [RH.OpenAIERH.Join.mass_galPow (M * d) p hp,
      if_neg (fun h => ha ((RH.OpenAIERH.Join.galPow (M * d)).injective h))]
  have hcoe : (u : ZMod (M * d)) = ((p : ℕ) : ZMod (M * d)) := by
    rw [hu, RH.OpenAIERH.Join.unitOf, ZMod.coe_unitOfCoprime]
  have hcond : (ZMod.castHom (dvd_mul_right M d) (ZMod M) (u : ZMod (M * d)) = 1 ∧
      legendreSym d ((ZMod.castHom (dvd_mul_left d M) (ZMod d) (u : ZMod (M * d))).val) = -1) ↔
      (((p : ℕ) : ZMod M) = 1 ∧ legendreSym d ((p : ℕ) : ℤ) = -1) := by
    have hl : legendreSym d (((p : ℕ) % d : ℕ) : ℤ) = legendreSym d ((p : ℕ) : ℤ) := by
      rw [Int.natCast_mod, ← legendreSym.mod]
    rw [hcoe, map_natCast, map_natCast, ZMod.val_natCast, hl]
  have hsum : ∑ a ∈ Finset.univ.filter (fun a : (ZMod (M * d))ˣ =>
          ZMod.castHom (dvd_mul_right M d) (ZMod M) a = 1 ∧
          legendreSym d ((ZMod.castHom (dvd_mul_left d M) (ZMod d) a).val) = -1),
        mass (RH.OpenAIERH.Join.galPow (M * d) a) p =
      if (((p : ℕ) : ZMod M) = 1 ∧ legendreSym d ((p : ℕ) : ℤ) = -1) then 1 else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcond.2 h⟩)
        (fun a _ ha => hma a ha), hmu]
    · refine Finset.sum_eq_zero fun a ha => hma a ?_
      rintro rfl
      exact h (hcond.1 (Finset.mem_filter.1 ha).2)
  have hlam : lambdaClass d M p = Set.indicator {n : ℕ | (n : ZMod M) = 1}
      (fun n => ArithmeticFunction.vonMangoldt n) (p : ℕ) * (1 - ((legendreSym d ((p : ℕ) : ℤ) : ℤ) : ℝ)) := by
    rw [lambdaClass, chiK_eq_legendreSym]
  have hne : (((p : ℕ) : ℤ) : ZMod d) ≠ 0 := by
    rw [Int.cast_natCast]
    exact ((ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.coprime_dvd_right (dvd_mul_left d M) hp)).ne_zero
  rw [hlam, hsum]
  rcases legendreSym.eq_one_or_neg_one d hne with hL | hL
  · rw [hL, if_neg (fun h => absurd h.2 (by decide))]
    simp only [Int.cast_one, sub_self, mul_zero]
  · rw [hL]
    by_cases h1 : ((p : ℕ) : ZMod M) = 1
    · rw [Set.indicator_of_mem (show (p : ℕ) ∈ {n : ℕ | (n : ZMod M) = 1} from h1), if_pos ⟨h1, rfl⟩,
        ArithmeticFunction.vonMangoldt_apply_prime hpp]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (show (p : ℕ) ∉ {n : ℕ | (n : ZMod M) = 1} from h1),
        if_neg (fun h => h1 h.1)]
      ring

/-! ## Primitive Gauss sums on the spin circle -/

/-- **Every primitive Gauss sum is a Satake point on the spin circle of rung `q + 1`.** For a primitive Dirichlet
character `χ mod q`, `q > 1`, the Gauss sum `g = g(χ, e(·/q))` is `√q e^{iθ}` with `θ = arg g` (the record's
`RH.ShtukaRungs.satake`), `g` and `ḡ` are the roots of `X² − 2√q cos θ · X + q`, `‖g‖ = 2 · rungSpin (q + 1)`,
`ḡ = q/g`, and `g = q^s` with `Re s = ½`. It is grh-compact's `norm_gaussSum_of_isPrimitive` (`‖g‖ = √q` at every
conductor) on the rungs' `satake_facts`. -/
theorem gaussSum_primitive_on_spin_circle {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar = RH.ShtukaRungs.satake q (Complex.arg (gaussSum χ ZMod.stdAddChar)) ∧
    (∀ x : ℂ, x ^ 2 - ((2 * Real.sqrt q * Real.cos (Complex.arg (gaussSum χ ZMod.stdAddChar)) : ℝ) : ℂ) * x + q =
      (x - gaussSum χ ZMod.stdAddChar) * (x - (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar))) ∧
    ‖gaussSum χ ZMod.stdAddChar‖ = 2 * RH.OpenAIERH.Tensor.rungSpin ((q : ℝ) + 1) ∧
    (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) = q / gaussSum χ ZMod.stdAddChar ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ gaussSum χ ZMod.stdAddChar = (q : ℂ) ^ s := by
  have hn : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := norm_gaussSum_of_isPrimitive hχ
  have hsat : gaussSum χ ZMod.stdAddChar =
      RH.ShtukaRungs.satake q (Complex.arg (gaussSum χ ZMod.stdAddChar)) := by
    apply Complex.ext
    · simp only [RH.ShtukaRungs.satake, ← hn, Complex.norm_mul_cos_arg]
    · simp only [RH.ShtukaRungs.satake, ← hn, Complex.norm_mul_sin_arg]
  have h := RH.ShtukaRungs.satake_facts q hq (Complex.arg (gaussSum χ ZMod.stdAddChar))
  rw [← hsat] at h
  exact ⟨hsat, h⟩

end RH.CyclotomicStitch.Primes
