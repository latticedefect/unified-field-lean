import Vendor.Whole.Dec12.OpenaiErh.CountJoin
import Vendor.Whole.Dec12.OpenaiErh.ERHNodes
import Vendor.Whole.Dec14.ERHBridge.ERHBridge
import Vendor.Whole.Dec16.DedekindLine.DedekindLine
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import New.Main
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# `ζ` of `ℚ(ζ_N)` without the places over `N` is `∏_{χ mod N} L(χ, s)`

For `Re s > 1` the Euler product of Mathlib's `NumberField.dedekindZeta (CyclotomicField N ℚ)` with the factors at the
places over the primes dividing `N` removed has the value `∏_χ L(χ, s)` over the Dirichlet characters mod `N`
(`hasProd_omit_eq_prod_LFunction`), so `ζ_{ℚ(ζ_N)}(s) · ∏_{v | N}(1 − Nv^{−s}) = ∏_χ L(χ, s)`
(`dedekindZeta_mul_omitDen`). The ingredients:
- at `p ∤ N` the places over `p` have norm `p^f`, `f = ord_N(p)`, and there are `φ(N)/f` of them (Mathlib's cyclotomic
  `inertiaDeg_eq_of_not_dvd`, `ramificationIdx_eq_of_not_dvd`, and `RH.OpenAIERH.Join.sum_deg_pPlaces`);
- `∏_χ (1 − χ(a) x) = (1 − x^f)^{φ(N)/f}` for a unit `a` of order `f` (`prod_one_sub_char_mul`, by orthogonality);
- OpenAI's Euler product `OAI.NumberTheory.Transcendence.Artin.Dedekind.euler`, regrouped by the prime below.

Then the Formal Conjectures ERH for `ℚ(ζ_N)` is equivalent to the strip zeros of every `L(χ, s)`, `χ mod N`, lying on
`Re s = ½` (`fc_cyclotomic_iff`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CyclotomicStitch

open NumberField IsDedekindDomain OAI.NumberTheory.Transcendence.Arith

/-! ## The characters mod `N` evaluated at one unit -/

section Characters

variable {N : ℕ} [NeZero N]

/-- For a unit `a` mod `N` of order `f` and `ζ` with `ζ^f = 1`, exactly `φ(N)/f` Dirichlet characters mod `N` take the
value `ζ` at `a`: `#{χ : χ(a) = ζ} · f = φ(N)`. On the proof path: the count of characters behind the splitting of a
prime in `ℚ(ζ_N)`, from Mathlib's orthogonality `DirichletCharacter.sum_characters_eq`. -/
theorem card_filter_apply_eq_mul_orderOf (a : (ZMod N)ˣ) {ζ : ℂ} (hζ : ζ ^ orderOf a = 1) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (a : ZMod N) = ζ)).card * orderOf a =
      N.totient := by
  classical
  have hf0 : 0 < orderOf a := orderOf_pos a
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hf0.ne'] at hζ
    exact zero_ne_one hζ
  have geom : ∀ z : ℂ, z ^ orderOf a = 1 →
      ∑ k ∈ Finset.range (orderOf a), z ^ k = if z = 1 then ((orderOf a : ℕ) : ℂ) else 0 := by
    intro z hz
    split_ifs with h
    · simp [h]
    · rw [geom_sum_eq h, hz, sub_self, zero_div]
  have hapow : ∀ χ : DirichletCharacter ℂ N, χ (a : ZMod N) ^ orderOf a = 1 := by
    intro χ
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  have hpow : ∀ χ : DirichletCharacter ℂ N, (χ (a : ZMod N) * ζ⁻¹) ^ orderOf a = 1 := by
    intro χ
    rw [mul_pow, inv_pow, hζ, inv_one, mul_one, hapow χ]
  have hk : ∀ k ∈ Finset.range (orderOf a),
      ∑ χ : DirichletCharacter ℂ N, (χ (a : ZMod N) * ζ⁻¹) ^ k =
        if k = 0 then (N.totient : ℂ) else 0 := by
    intro k hk
    have hmap : ∀ χ : DirichletCharacter ℂ N, (χ (a : ZMod N) * ζ⁻¹) ^ k =
        χ ((a : ZMod N) ^ k) * ζ⁻¹ ^ k := fun χ => by rw [mul_pow, map_pow]
    rw [Finset.sum_congr rfl fun χ _ => hmap χ, ← Finset.sum_mul, DirichletCharacter.sum_characters_eq ℂ]
    have hiff : (a : ZMod N) ^ k = 1 ↔ k = 0 := by
      rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← orderOf_dvd_iff_pow_eq_one]
      constructor
      · intro hd
        exact Nat.eq_zero_of_dvd_of_lt hd (Finset.mem_range.1 hk)
      · rintro rfl
        exact dvd_zero _
    by_cases h0 : k = 0
    · subst h0
      simp
    · rw [if_neg (fun h => h0 (hiff.1 h)), if_neg h0, zero_mul]
  have lhs : ∑ χ : DirichletCharacter ℂ N, ∑ k ∈ Finset.range (orderOf a), (χ (a : ZMod N) * ζ⁻¹) ^ k =
      ((Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (a : ZMod N) = ζ)).card : ℂ) *
        ((orderOf a : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl fun χ _ => geom _ (hpow χ), Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul,
      Finset.filter_congr (fun χ _ => mul_inv_eq_one₀ hζ0)]
  have rhs : ∑ χ : DirichletCharacter ℂ N, ∑ k ∈ Finset.range (orderOf a), (χ (a : ZMod N) * ζ⁻¹) ^ k =
      (N.totient : ℂ) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl hk]
    simp [hf0]
  rw [lhs] at rhs
  exact_mod_cast rhs

/-- `∏_{ζ^f = 1} (1 − ζ x) = 1 − x^f` in `ℂ`. -/
theorem prod_nthRootsFinset_one_sub_mul {f : ℕ} (hf : 0 < f) (x : ℂ) :
    ∏ ζ ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - ζ * x) = 1 - x ^ f := by
  have hprim := Complex.isPrimitiveRoot_exp f hf.ne'
  have hcard := hprim.card_nthRootsFinset
  by_cases hx : x = 0
  · subst hx
    simp [zero_pow hf.ne']
  have h := congrArg (Polynomial.eval x⁻¹) (Polynomial.X_pow_sub_one_eq_prod hf hprim)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at h
  have hc : ∏ ζ ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - ζ * x) =
      ∏ ζ ∈ Polynomial.nthRootsFinset f (1 : ℂ), (x * (x⁻¹ - ζ)) :=
    Finset.prod_congr rfl fun ζ _ => by rw [mul_sub, mul_inv_cancel₀ hx, mul_comm x ζ]
  rw [hc, Finset.prod_mul_distrib, Finset.prod_const, hcard, ← h, mul_sub, ← mul_pow, mul_inv_cancel₀ hx,
    one_pow, mul_one]

/-- **The character identity.** For a unit `a` mod `N` of order `f`, `∏_{χ mod N} (1 − χ(a) x) = (1 − x^f)^{φ(N)/f}`.
On the proof path: it turns the product of the Euler factors of the `L(χ, s)` at `p ∤ N` into the Euler factor of
`ζ_{ℚ(ζ_N)}` at `p`. -/
theorem prod_one_sub_char_mul (a : (ZMod N)ˣ) (x : ℂ) :
    ∏ χ : DirichletCharacter ℂ N, (1 - χ (a : ZMod N) * x) = (1 - x ^ orderOf a) ^ (N.totient / orderOf a) := by
  classical
  have hf0 : 0 < orderOf a := orderOf_pos a
  have hmaps : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      χ (a : ZMod N) ∈ Polynomial.nthRootsFinset (orderOf a) (1 : ℂ) := by
    intro χ _
    rw [Polynomial.mem_nthRootsFinset hf0, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
      Units.val_one, map_one]
  rw [← Finset.prod_fiberwise_of_maps_to' hmaps (fun z : ℂ => 1 - z * x)]
  have hfib : ∀ ζ ∈ Polynomial.nthRootsFinset (orderOf a) (1 : ℂ),
      ∏ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (a : ZMod N) = ζ), (1 - ζ * x) =
        (1 - ζ * x) ^ (N.totient / orderOf a) := by
    intro ζ hζ
    rw [Finset.prod_const]
    congr 1
    have h := card_filter_apply_eq_mul_orderOf a ((Polynomial.mem_nthRootsFinset hf0 1).1 hζ)
    exact (Nat.div_eq_of_eq_mul_left hf0 h.symm).symm
  rw [Finset.prod_congr rfl hfib, Finset.prod_pow, prod_nthRootsFinset_one_sub_mul hf0]

end Characters

/-! ## The places over the primes dividing `N` -/

section Places

variable (K : Type) [Field K] [NumberField K] (N : ℕ)

/-- The finite places of `K` over the primes dividing `N`. -/
def placesOver : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K) := N.primeFactors.biUnion fun p => pPlaces K p

/-- `∏_{v | N} (1 − Nv^{−s})`, the Euler denominators at the places over `N`. -/
def omitDen (s : ℂ) : ℂ := ∏ v ∈ placesOver K N, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

/-- The Euler factor at `v` of `ζ_K` with the places over the primes dividing `N` removed. -/
def omitLocal (s : ℂ) (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K) : ℂ :=
  if (Ideal.absNorm (v.asIdeal.under ℤ)).Coprime N then (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ else 1

variable {K N}

theorem mem_placesOver [NeZero N] (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K) :
    v ∈ placesOver K N ↔ ¬ (v.resPrime : ℕ).Coprime N := by
  rw [placesOver, Finset.mem_biUnion, Nat.Prime.coprime_iff_not_dvd v.resPrime.prop, not_not]
  constructor
  · rintro ⟨p, hp, hv⟩
    rw [mem_pPlaces] at hv
    rw [hv]
    exact Nat.dvd_of_mem_primeFactors hp
  · intro h
    exact ⟨v.resPrime, Nat.mem_primeFactors.2 ⟨v.resPrime.prop, h, NeZero.ne N⟩, mem_pPlaces.2 rfl⟩

/-- The absolute norm of a finite place is at least `2`. -/
theorem one_lt_absNorm (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

/-- `1 − Nv^{−s} ≠ 0` for `Re s > 0`. -/
theorem one_sub_cpow_ne_zero (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  have h1 := one_lt_absNorm v
  intro h
  have h' : (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
  have hn := Complex.norm_natCast_cpow_of_pos (by omega : 0 < Ideal.absNorm v.asIdeal) (-s)
  rw [h', norm_one, Complex.neg_re] at hn
  have hlt : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h1) (by linarith)
  linarith

/-- The Euler denominators at the places over `N` do not vanish on `Re s > 0`. -/
theorem omitDen_ne_zero {s : ℂ} (hs : 0 < s.re) : omitDen K N s ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => one_sub_cpow_ne_zero v hs

/-- `s ↦ ∏_{v | N} (1 − Nv^{−s})` is entire. -/
theorem differentiable_omitDen : Differentiable ℂ (omitDen K N) := by
  intro s
  show DifferentiableAt ℂ (fun s => ∏ v ∈ placesOver K N, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) s
  refine DifferentiableAt.fun_finsetProd fun v _ => ?_
  have hn : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    have := one_lt_absNorm v
    exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
  exact (differentiableAt_const _).sub (differentiableAt_id.neg.const_cpow (Or.inl hn))

end Places

/-! ## The splitting of `p ∤ N` in `ℚ(ζ_N)` -/

section Cyclotomic

variable {N : ℕ} [NeZero N]

/-- A place of `K` with residue prime `p` lies over `pℤ`. -/
theorem liesOver_of_resPrime {K : Type} [Field K] [NumberField K] (p : Nat.Primes)
    (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K)
    (hv : v.resPrime = p) : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
  ⟨by rw [v.under_int, hv]⟩

/-- At a place `v` of `ℚ(ζ_N)` over a prime `p ∤ N`: `Nv = p^f` and `deg v = e f = f`, with `f = ord_N(p)`. -/
theorem absNorm_eq_and_deg_eq (p : Nat.Primes) (hp : ¬ (p : ℕ) ∣ N)
    (v : OAI.NumberTheory.Transcendence.Arith.FinPlace (CyclotomicField N ℚ))
    (hv : v.resPrime = p) :
    Ideal.absNorm v.asIdeal = (p : ℕ) ^ orderOf ((p : ℕ) : ZMod N) ∧ v.deg = orderOf ((p : ℕ) : ZMod N) := by
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  have := liesOver_of_resPrime p v hv
  have he : v.e = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (p : ℕ) (CyclotomicField N ℚ) v.asIdeal hp
  have hf : v.f = orderOf ((p : ℕ) : ZMod N) :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (p : ℕ) (CyclotomicField N ℚ) v.asIdeal hp
  refine ⟨?_, ?_⟩
  · rw [v.absNorm_eq, hv, hf]
  · rw [OAI.NumberTheory.Transcendence.Arith.FinPlace.deg, he, hf, one_mul]

/-- At `p ∤ N` there are `φ(N)/f` places of `ℚ(ζ_N)` over `p`: `#{v | p} · ord_N(p) = φ(N)`. -/
theorem card_pPlaces_mul_orderOf (p : Nat.Primes) (hp : ¬ (p : ℕ) ∣ N) :
    (pPlaces (CyclotomicField N ℚ) p).card * orderOf ((p : ℕ) : ZMod N) = N.totient := by
  have h := RH.OpenAIERH.Join.sum_deg_pPlaces (K := CyclotomicField N ℚ) p
  rw [Finset.sum_congr rfl fun v hv => (absNorm_eq_and_deg_eq p hp v (Subtype.ext (mem_pPlaces.1 hv))).2,
    Finset.sum_const, smul_eq_mul, IsCyclotomicExtension.Rat.finrank N (CyclotomicField N ℚ)] at h
  exact h

/-- `(p^f)^s = (p^s)^f` in `ℂ` for natural `p`, `f`. -/
theorem natCast_pow_cpow (p f : ℕ) (s : ℂ) : (((p ^ f : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

/-- **The local factor.** At every prime `p`, the product over the places of `ℚ(ζ_N)` over `p` of the omitted Euler
factors is `∏_{χ mod N} (1 − χ(p) p^{−s})⁻¹`: both are `(1 − p^{−fs})^{−φ(N)/f}` for `p ∤ N` and `1` for `p | N`. -/
theorem prod_pPlaces_omitLocal (p : Nat.Primes) (s : ℂ) :
    ∏ v ∈ pPlaces (CyclotomicField N ℚ) p, omitLocal (CyclotomicField N ℚ) N s v =
      ∏ χ : DirichletCharacter ℂ N, (1 - χ ((p : ℕ) : ZMod N) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
  rw [Finset.prod_inv_distrib]
  by_cases hc : (p : ℕ).Coprime N
  · have hnd : ¬ (p : ℕ) ∣ N := (Nat.Prime.coprime_iff_not_dvd p.prop).1 hc
    have h1 : ∀ v ∈ pPlaces (CyclotomicField N ℚ) p, omitLocal (CyclotomicField N ℚ) N s v =
        (1 - (((p : ℕ) : ℂ) ^ (-s)) ^ orderOf ((p : ℕ) : ZMod N))⁻¹ := by
      intro v hv
      have hv' : v.resPrime = p := Subtype.ext (mem_pPlaces.1 hv)
      have hcop : (Ideal.absNorm (v.asIdeal.under ℤ)).Coprime N := by
        change (v.resPrime : ℕ).Coprime N
        rw [hv']
        exact hc
      rw [omitLocal, if_pos hcop, (absNorm_eq_and_deg_eq p hnd v hv').1, natCast_pow_cpow]
    have hchar := prod_one_sub_char_mul (RH.OpenAIERH.Join.unitOf N p hc) (((p : ℕ) : ℂ) ^ (-s))
    rw [RH.OpenAIERH.Join.unitOf, ZMod.coe_unitOfCoprime, ← orderOf_units, ZMod.coe_unitOfCoprime] at hchar
    have hf0 : 0 < orderOf ((p : ℕ) : ZMod N) := by
      rw [← ZMod.coe_unitOfCoprime (p : ℕ) hc, orderOf_units]
      exact orderOf_pos _
    rw [Finset.prod_congr rfl h1, Finset.prod_const, inv_pow, hchar,
      Nat.div_eq_of_eq_mul_left hf0 (card_pPlaces_mul_orderOf p hnd).symm]
  · have h1 : ∀ v ∈ pPlaces (CyclotomicField N ℚ) p, omitLocal (CyclotomicField N ℚ) N s v = 1 := by
      intro v hv
      have hv' : v.resPrime = p := Subtype.ext (mem_pPlaces.1 hv)
      have hcop : ¬ (Ideal.absNorm (v.asIdeal.under ℤ)).Coprime N := by
        change ¬ (v.resPrime : ℕ).Coprime N
        rw [hv']
        exact hc
      rw [omitLocal, if_neg hcop]
    have hu : ¬ IsUnit ((p : ℕ) : ZMod N) := by rwa [ZMod.isUnit_iff_coprime]
    rw [Finset.prod_eq_one h1]
    simp [MulChar.map_nonunit _ hu]

/-- The omitted Euler product over the places of `ℚ(ζ_N)` has the value `ζ_{ℚ(ζ_N)}(s) · ∏_{v | N}(1 − Nv^{−s})` for
`Re s > 1`, from OpenAI's Euler product for the Dedekind zeta function. -/
theorem hasProd_omitLocal_mul {s : ℂ} (hs : 1 < s.re) :
    HasProd (omitLocal (CyclotomicField N ℚ) N s)
      (dedekindZeta (CyclotomicField N ℚ) s * omitDen (CyclotomicField N ℚ) N s) := by
  set K := CyclotomicField N ℚ
  have h1 := OAI.NumberTheory.Transcendence.Artin.Dedekind.euler K hs
  have h2 : HasProd (fun v : OAI.NumberTheory.Transcendence.Arith.FinPlace K =>
      if v ∈ placesOver K N then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1)
      (∏ v ∈ placesOver K N,
        (if v ∈ placesOver K N then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1)) :=
    hasProd_prod_of_ne_finset_one fun v hv => if_neg hv
  have hval : (∏ v ∈ placesOver K N,
      (if v ∈ placesOver K N then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1)) = omitDen K N s :=
    Finset.prod_congr rfl fun v hv => if_pos hv
  rw [hval] at h2
  convert h1.mul h2 using 1
  funext v
  have hw : OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K s v.asIdeal =
      (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := rfl
  rw [hw]
  by_cases hv : v ∈ placesOver K N
  · have hcop : ¬ (Ideal.absNorm (v.asIdeal.under ℤ)).Coprime N := (mem_placesOver v).1 hv
    rw [omitLocal, if_neg hcop, if_pos hv, inv_mul_cancel₀ (one_sub_cpow_ne_zero v (by linarith))]
  · have hcop : (Ideal.absNorm (v.asIdeal.under ℤ)).Coprime N := by
      have := (mem_placesOver v).not.1 hv
      exact not_not.1 this
    rw [omitLocal, if_pos hcop, if_neg hv, mul_one]

/-- The omitted Euler product regrouped by the rational prime below. -/
theorem hasProd_primes_omitLocal {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∏ v ∈ pPlaces (CyclotomicField N ℚ) p, omitLocal (CyclotomicField N ℚ) N s v)
      (dedekindZeta (CyclotomicField N ℚ) s * omitDen (CyclotomicField N ℚ) N s) := by
  set K := CyclotomicField N ℚ
  have h := hasProd_omitLocal_mul (N := N) hs
  rw [← (Equiv.sigmaFiberEquiv (fun v : OAI.NumberTheory.Transcendence.Arith.FinPlace K => v.resPrime)).hasProd_iff] at h
  refine h.sigma fun p => ?_
  have hmem : ∀ v : OAI.NumberTheory.Transcendence.Arith.FinPlace K, v ∈ pPlaces K p ↔ v.resPrime = p := fun v => by
    rw [mem_pPlaces]
    exact Subtype.ext_iff.symm
  let _ : Fintype {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K // v.resPrime = p} := Fintype.subtype (pPlaces K p) hmem
  rw [Finset.prod_subtype (pPlaces K p) hmem]
  exact hasProd_fintype _

/-- **`ζ_{ℚ(ζ_N)} · ∏_{v | N}(1 − Nv^{−s}) = ∏_{χ mod N} L(χ, s)`** for `Re s > 1`. On the proof path: it puts Mathlib's
Dedekind zeta function of every cyclotomic field and Mathlib's Dirichlet `L`-functions on one identity, the meeting
point of OpenAI's ERH (Dedekind zeta functions) and grh-compact's GRH (Dirichlet `L`-functions). -/
theorem dedekindZeta_mul_omitDen {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (CyclotomicField N ℚ) s * omitDen (CyclotomicField N ℚ) N s =
      ∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s := by
  have hL : HasProd (fun p : Nat.Primes =>
      ∏ χ : DirichletCharacter ℂ N, (1 - χ ((p : ℕ) : ZMod N) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s) := by
    refine hasProd_prod fun χ _ => ?_
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  refine (hasProd_primes_omitLocal hs).unique ?_
  simpa only [prod_pPlaces_omitLocal] using hL

/-- **The Euler product of `ζ_{ℚ(ζ_N)}` without the places over `N` is `∏_{χ mod N} L(χ, s)`**, for `Re s > 1`. The
factor at a finite place `v` is `(1 − Nv^{−s})⁻¹` when the prime below `v` is prime to `N`, and `1` otherwise. On the
proof path: the Dedekind side (OpenAI's Euler product over places) and the Dirichlet side (Mathlib's `L(χ, s)`) of the
cyclotomic join. -/
theorem hasProd_omit_eq_prod_LFunction {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 (CyclotomicField N ℚ)) =>
        if (Ideal.absNorm (v.asIdeal.under ℤ)).Coprime N then (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ else 1)
      (∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s) := by
  rw [← dedekindZeta_mul_omitDen hs]
  exact hasProd_omitLocal_mul hs

/-! ## ERH for `ℚ(ζ_N)` and GRH mod `N` -/

/-- `∏_χ L(χ, ·)` is holomorphic on `ℂ ∖ {1}`. -/
theorem differentiableOn_prod_LFunction :
    DifferentiableOn ℂ (fun s => ∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s) {1}ᶜ :=
  fun s hs => (DifferentiableAt.fun_finsetProd fun χ _ =>
    DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt

/-- Every continuation `Z` of `ζ_{ℚ(ζ_N)}` to `ℂ ∖ {1}` satisfies `Z(s) · ∏_{v | N}(1 − Nv^{−s}) = ∏_χ L(χ, s)` on
`ℂ ∖ {1}` (identity theorem, `RH.ERHBridge.ERHBridge.eqOn_compl_one`). -/
theorem eqOn_continuation (Z : ℂ → ℂ) (hZ : RH.ERHBridge.FC.ERH.IsDedekindZeta (CyclotomicField N ℚ) Z) :
    Set.EqOn (fun s => Z s * omitDen (CyclotomicField N ℚ) N s)
      (fun s => ∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s) {1}ᶜ :=
  RH.ERHBridge.ERHBridge.eqOn_compl_one
    (fun s => ∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s) _ _
    (hZ.1.mul differentiable_omitDen.differentiableOn)
    (fun s hs => by
      show Z s * _ = _
      rw [hZ.2 s hs, dedekindZeta_mul_omitDen hs])
    differentiableOn_prod_LFunction (fun _ _ => rfl)

/-- **ERH for `ℚ(ζ_N)` gives GRH mod `N`.** If every continuation of `ζ_{ℚ(ζ_N)}` has its strip zeros on `Re s = ½`
(Formal Conjectures' `ExtendedRiemannHypothesis`), then so does every `L(χ, s)` with `χ mod N`. A strip zero of `L(χ, ·)`
is a zero of `Z · ∏_{v | N}(1 − Nv^{−s})` for the continuation `Z` of `RH.DedekindLine.exists_continuation`, and the
second factor has no zero on `Re s > 0`. -/
theorem dirichletZerosOnLine_of_fc
    (h : RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis (CyclotomicField N ℚ))
    (χ : DirichletCharacter ℂ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  obtain ⟨Z, hZd, hZeq, -⟩ := RH.DedekindLine.exists_continuation (CyclotomicField N ℚ)
  have hZ : RH.ERHBridge.FC.ERH.IsDedekindZeta (CyclotomicField N ℚ) Z := ⟨hZd, hZeq⟩
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  have heq : Z s * omitDen (CyclotomicField N ℚ) N s =
      ∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s :=
    eqOn_continuation Z hZ (show s ∈ ({1}ᶜ : Set ℂ) from hs1)
  rw [Finset.prod_eq_zero (Finset.mem_univ χ) hz] at heq
  have hZs : Z s = 0 := (mul_eq_zero.1 heq).resolve_right (omitDen_ne_zero h0)
  exact h Z hZ s h0 h1 hZs

/-- **GRH mod `N` gives ERH for `ℚ(ζ_N)`.** If every `L(χ, s)` with `χ mod N` has its strip zeros on `Re s = ½`, then
every continuation of `ζ_{ℚ(ζ_N)}` does: a strip zero of `Z` is a zero of `∏_χ L(χ, ·)`. -/
theorem fc_of_dirichletZerosOnLine
    (h : ∀ (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis (CyclotomicField N ℚ) := by
  intro Z hZ s h0 h1 hZs
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  have heq : Z s * omitDen (CyclotomicField N ℚ) N s =
      ∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s :=
    eqOn_continuation Z hZ (show s ∈ ({1}ᶜ : Set ℂ) from hs1)
  rw [hZs, zero_mul] at heq
  obtain ⟨χ, -, hχ⟩ := Finset.prod_eq_zero_iff.1 heq.symm
  exact h χ s h0 h1 hχ

/-- **ERH for `ℚ(ζ_N)` ⇔ GRH mod `N`.** Formal Conjectures' extended Riemann hypothesis for `ℚ(ζ_N)` holds exactly when
every Dirichlet `L`-function mod `N` has its strip zeros on `Re s = ½`. On the proof path: OpenAI's ERH and
grh-compact's GRH are one statement at every cyclotomic field. -/
theorem fc_cyclotomic_iff :
    RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis (CyclotomicField N ℚ) ↔
      ∀ (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
        DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  ⟨dirichletZerosOnLine_of_fc, fc_of_dirichletZerosOnLine⟩

end Cyclotomic

/-- `DirichletCriticalLine` gives ERH for every cyclotomic field `ℚ(ζ_N)`. -/
theorem fc_cyclotomic_of_dirichletCriticalLine (h : RH.OpenAIERH.DirichletCriticalLine) (N : ℕ) [NeZero N] :
    RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis (CyclotomicField N ℚ) :=
  fc_of_dirichletZerosOnLine fun χ s => h N χ s

/-- ERH for every cyclotomic field gives `DirichletCriticalLine`. -/
theorem dirichletCriticalLine_of_fc_cyclotomic
    (h : ∀ (N : ℕ) [NeZero N], RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis (CyclotomicField N ℚ)) :
    RH.OpenAIERH.DirichletCriticalLine :=
  fun N _ χ s => dirichletZerosOnLine_of_fc (h N) χ s

/-- **ERH for every cyclotomic field from grh-compact.** `New.grh` (through `New.zeros_on_line`) gives Formal
Conjectures' ERH for `ℚ(ζ_N)`, by `fc_of_dirichletZerosOnLine`. The route is grh-compact's GRH and the identity
`dedekindZeta_mul_omitDen`, whose proof uses OpenAI's Euler product lemma
`OAI.NumberTheory.Transcendence.Artin.Dedekind.euler` and none of OpenAI's critical-line theorems. -/
theorem fc_cyclotomic_grhCompact (N : ℕ) [NeZero N] :
    RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis (CyclotomicField N ℚ) :=
  fc_cyclotomic_of_dirichletCriticalLine (New.zeros_on_line New.grh) N

/-- **`DirichletCriticalLine` from OpenAI's Dedekind theorem through the cyclotomic fields.** OpenAI's
`dedekindZeta_criticalLine` at every `ℚ(ζ_N)` (through `RH.ERHBridge.fc_of_openai`) gives the strip zeros of every
Dirichlet `L`-function on `Re s = ½`, by `dirichletZerosOnLine_of_fc`, without OpenAI's Hecke and Artin strip theorems. -/
theorem dirichletCriticalLine_dedekind_openai : RH.OpenAIERH.DirichletCriticalLine :=
  dirichletCriticalLine_of_fc_cyclotomic fun N _ => RH.ERHBridge.fc_of_openai (CyclotomicField N ℚ)

end RH.CyclotomicStitch
