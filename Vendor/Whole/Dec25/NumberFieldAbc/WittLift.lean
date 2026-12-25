import Vendor.Whole.Dec25.NumberFieldAbc.Data
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Witt-lift primes

`witt_lift_primes : WittLiftPrimes`: for a number field `F`, `s`, and a finite set `S` of nonzero integers of `F`, there
are infinitely many primes `p` with a ring hom `𝓞 F →+* ZMod (p ^ s)` under which every element of `S` is a unit.

* an integral primitive element `θ`, `f = minpoly ℤ θ` (`exists_integral_primitive`);
* Schur: infinitely many primes divide a value of `f` (`schur`);
* a Bézout constant `D ≠ 0` with `A f + B f' = D` (`exists_bezout`): at `p ∤ D` a root of `f` modulo `p` is simple;
* Hensel (`hensels_lemma`): a root of `f` in `ℤ_p`, hence a field hom `F →+* ℚ_p` (`AdjoinRoot.lift`);
* it maps `𝓞 F` into `ℤ_p` (`ℤ_p` is integrally closed), and an element `x ≠ 0` of `𝓞 F` divides the constant term
  `c₀(x)` of its minimal polynomial, so `x` goes to a unit when `p ∤ c₀(x)`;
* compose with `ℤ_p →+* ZMod (p ^ s)` (`PadicInt.toZModPow`).
-/

set_option autoImplicit false

noncomputable section

open Polynomial Filter NumberField
open scoped IntermediateField

namespace RH.NumberFieldAbc

/-! ## Schur's theorem -/

/-- **Schur.** A nonconstant integer polynomial has a root modulo some prime above any bound. -/
theorem schur (f : ℤ[X]) (hf : 0 < f.natDegree) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n := by
  by_cases h0 : f.eval 0 = 0
  · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (N + 1)
    refine ⟨p, by omega, hpp, p, ?_⟩
    have := sub_dvd_eval_sub (p : ℤ) 0 f
    rwa [sub_zero, h0, sub_zero] at this
  set c := f.eval 0 with hc
  let Q : ℤ := (N.factorial : ℤ) * c * c
  have hQ : 0 < Q := by
    have hN : (0 : ℤ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have : 0 < c * c := mul_self_pos.mpr h0
    simp only [Q]
    nlinarith
  -- `|f|` is unbounded along `Q * t`.
  have hdeg : 0 < (f.map (Int.castRingHom ℝ)).degree := by
    rw [degree_map_eq_of_injective (RingHom.injective_int _)]
    exact natDegree_pos_iff_degree_pos.mp hf
  have ht : Tendsto (fun t : ℕ => |(f.map (Int.castRingHom ℝ)).eval ((Q : ℝ) * t)|) atTop atTop :=
    (Polynomial.abs_tendsto_atTop _ hdeg).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast hQ))
  obtain ⟨t, ht⟩ := (ht.eventually_gt_atTop (|(c : ℝ)|)).exists
  have hev : (f.map (Int.castRingHom ℝ)).eval ((Q : ℝ) * t) = ((f.eval (Q * t) : ℤ) : ℝ) := by
    rw [show ((Q : ℝ) * t) = ((Q * t : ℤ) : ℝ) by push_cast; ring, eval_intCast_map]
    rfl
  rw [hev] at ht
  -- `f (Q t) = c (1 + N! c t k)`.
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (Q * t) 0 f
  rw [sub_zero, ← hc] at hk
  set u : ℤ := 1 + (N.factorial : ℤ) * c * t * k with hu
  have hfu : f.eval (Q * t) = c * u := by
    rw [hu]
    simp only [Q] at hk
    linear_combination hk
  have hu2 : 2 ≤ u.natAbs := by
    have hc0 : (0 : ℝ) < |(c : ℝ)| := by positivity
    rw [hfu, Int.cast_mul, abs_mul] at ht
    have h1 : 1 < |(u : ℝ)| := by
      by_contra h
      push Not at h
      nlinarith [abs_nonneg (u : ℝ)]
    have h2 : (1 : ℤ) < |u| := by
      have := h1
      rw [← Int.cast_abs] at this
      exact_mod_cast this
    rw [Int.abs_eq_natAbs] at h2
    omega
  set q := u.natAbs.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqu : (q : ℤ) ∣ u := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
  refine ⟨q, ?_, hq, Q * t, ?_⟩
  · by_contra hle
    push Not at hle
    have hqf : (q : ℤ) ∣ (N.factorial : ℤ) := Int.natCast_dvd_natCast.mpr
      ((hq.dvd_factorial).mpr hle)
    have h1 : (q : ℤ) ∣ 1 := by
      have : (q : ℤ) ∣ u - (N.factorial : ℤ) * c * t * k :=
        dvd_sub hqu (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqf _) _) _)
      rwa [hu, add_sub_cancel_right] at this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact hq.one_lt.ne' (by exact_mod_cast this)
  · rw [hfu]
    exact dvd_mul_of_dvd_right hqu _

/-! ## A Bézout constant -/

/-- For a separable integer polynomial, `A f + B f' = D` with `D ≠ 0`. -/
theorem exists_bezout (f : ℤ[X]) (hf : (f.map (algebraMap ℤ ℚ)).Separable) :
    ∃ (A B : ℤ[X]) (D : ℤ), D ≠ 0 ∧ A * f + B * derivative f = C D := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨ba, hba, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨bb, hbb, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  set A' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) a
  set B' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) b
  refine ⟨C bb * A', C ba * B', ba * bb, mul_ne_zero (nonZeroDivisors.ne_zero hba)
    (nonZeroDivisors.ne_zero hbb), ?_⟩
  apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ha, hb]
  rw [← derivative_map]
  simp only [Algebra.smul_def, map_mul, Polynomial.algebraMap_apply]
  have key : C ((algebraMap ℤ ℚ) bb) * (C ((algebraMap ℤ ℚ) ba) * a) * map (algebraMap ℤ ℚ) f +
      C ((algebraMap ℤ ℚ) ba) * (C ((algebraMap ℤ ℚ) bb) * b) * derivative (map (algebraMap ℤ ℚ) f)
      = C ((algebraMap ℤ ℚ) ba) * C ((algebraMap ℤ ℚ) bb) *
        (a * map (algebraMap ℤ ℚ) f + b * derivative (map (algebraMap ℤ ℚ) f)) := by
    ring
  rw [key, hab, mul_one]

/-! ## A root in `ℤ_p` -/

/-- At a prime not dividing the Bézout constant, a root of `f` modulo `p` lifts to `ℤ_p`. -/
theorem exists_padic_root (f : ℤ[X]) {A B : ℤ[X]} {D : ℤ}
    (hAB : A * f + B * derivative f = C D) {p : ℕ} [Fact p.Prime] (hpD : ¬ (p : ℤ) ∣ D)
    {n : ℤ} (hn : (p : ℤ) ∣ f.eval n) : ∃ r : ℤ_[p], f.aeval r = 0 := by
  have hd : ¬ (p : ℤ) ∣ (derivative f).eval n := by
    intro h
    apply hpD
    have := congrArg (eval n) hAB
    simp only [eval_add, eval_mul, eval_C] at this
    rw [← this]
    exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right h _)
  have hcast : ∀ g : ℤ[X], g.aeval (n : ℤ_[p]) = ((g.eval n : ℤ) : ℤ_[p]) := by
    intro g
    rw [← eq_intCast (algebraMap ℤ ℤ_[p]), ← eq_intCast (algebraMap ℤ ℤ_[p]),
      aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
  have h1 : ‖f.aeval (n : ℤ_[p])‖ < 1 := by
    rw [hcast]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hn
  have h2 : ‖(derivative f).aeval (n : ℤ_[p])‖ = 1 := by
    rw [hcast]
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra h
    push Not at h
    exact hd ((PadicInt.norm_int_lt_one_iff_dvd _).mp h)
  obtain ⟨r, hr, -⟩ := hensels_lemma (F := f) (a := (n : ℤ_[p])) (by rw [h2, one_pow]; exact h1)
  exact ⟨r, hr⟩

/-! ## From a root to a ring hom `𝓞 F →+* ℤ_p` -/

/-- An element of `ℚ_p` integral over `ℤ` lies in `ℤ_p`. -/
theorem norm_le_one_of_isIntegral {p : ℕ} [Fact p.Prime] {y : ℚ_[p]} (hy : IsIntegral ℤ y) :
    ‖y‖ ≤ 1 := by
  have hy' : IsIntegral ℤ_[p] y := hy.tower_top
  obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[p]) (K := ℚ_[p])).mp hy'
  exact PadicInt.norm_le_one z

variable {F : Type} [Field F] [NumberField F]

/-- A root in `ℤ_p` of the minimal polynomial of a primitive element gives a field hom `F →+* ℚ_p`. -/
theorem exists_padic_hom {θ : F} (hθ : ℚ⟮θ⟯ = ⊤) (hint : IsIntegral ℤ θ) {p : ℕ} [Fact p.Prime]
    {r : ℤ_[p]} (hr : (minpoly ℤ θ).aeval r = 0) : Nonempty (F →+* ℚ_[p]) := by
  have hθQ : IsIntegral ℚ θ := hint.tower_top
  have hmin : minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have h : (minpoly ℚ θ).eval₂ (algebraMap ℚ ℚ_[p]) (r : ℚ_[p]) = 0 := by
    rw [hmin, eval₂_map]
    have hc : (algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ) =
        (PadicInt.Coe.ringHom (p := p)).comp (algebraMap ℤ ℤ_[p]) := RingHom.ext_int _ _
    rw [hc, show (r : ℚ_[p]) = PadicInt.Coe.ringHom r from rfl, ← hom_eval₂]
    change PadicInt.Coe.ringHom ((minpoly ℤ θ).aeval r) = 0
    rw [hr, map_zero]
  let e1 := IntermediateField.adjoinRootEquivAdjoin ℚ hθQ
  let e2 : F ≃ₐ[ℚ] ℚ⟮θ⟯ := IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)
  exact ⟨(AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) (r : ℚ_[p]) h).comp
    ((e2.trans e1.symm).toRingEquiv.toRingHom)⟩

/-- A field hom `F →+* ℚ_p` restricts to `𝓞 F →+* ℤ_p`. -/
def toPadicInt {p : ℕ} [Fact p.Prime] (φ : F →+* ℚ_[p]) : 𝓞 F →+* ℤ_[p] where
  toFun x := ⟨φ x, norm_le_one_of_isIntegral ((RingOfIntegers.isIntegral_coe x).map φ.toIntAlgHom)⟩
  map_one' := PadicInt.ext (by simp)
  map_mul' x y := PadicInt.ext (show φ ((x * y : 𝓞 F) : F) = φ (x : F) * φ (y : F) by simp)
  map_zero' := PadicInt.ext (by simp)
  map_add' x y := PadicInt.ext (show φ ((x + y : 𝓞 F) : F) = φ (x : F) + φ (y : F) by simp)

theorem coe_toPadicInt {p : ℕ} [Fact p.Prime] (φ : F →+* ℚ_[p]) (x : 𝓞 F) :
    ((toPadicInt φ x : ℤ_[p]) : ℚ_[p]) = φ x := rfl

/-! ## Units -/

/-- A nonzero integer `x` of `F` divides the constant term of its minimal polynomial, which is nonzero. -/
theorem dvd_minpoly_coeff_zero (x : 𝓞 F) (hx : x ≠ 0) :
    (minpoly ℤ x).coeff 0 ≠ 0 ∧ x ∣ (((minpoly ℤ x).coeff 0 : ℤ) : 𝓞 F) := by
  constructor
  · have hxF : (x : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx
    have hint : IsIntegral ℤ (x : F) := RingOfIntegers.isIntegral_coe x
    have h := minpoly.coeff_zero_ne_zero (A := ℚ) hint.tower_top hxF
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, coeff_map,
      RingOfIntegers.minpoly_coe] at h
    intro h0
    exact h (by rw [h0, map_zero])
  · obtain ⟨q, hq⟩ := X_dvd_sub_C (p := minpoly ℤ x)
    have h := congrArg (aeval x) hq
    rw [map_sub, minpoly.aeval, aeval_C, zero_sub, map_mul, aeval_X] at h
    refine ⟨-(aeval x q), ?_⟩
    rw [mul_neg, ← h, neg_neg, algebraMap_int_eq, eq_intCast]

/-- Under `toPadicInt φ`, a nonzero integer of `F` goes to a unit when `p` does not divide the constant term of its
minimal polynomial. -/
theorem isUnit_toPadicInt {p : ℕ} [Fact p.Prime] (φ : F →+* ℚ_[p]) (x : 𝓞 F) (hx : x ≠ 0)
    (hp : ¬ (p : ℤ) ∣ (minpoly ℤ x).coeff 0) : IsUnit (toPadicInt φ x) := by
  obtain ⟨-, w, hw⟩ := dvd_minpoly_coeff_zero x hx
  have hu : IsUnit (((minpoly ℤ x).coeff 0 : ℤ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra h
    push Not at h
    exact hp ((PadicInt.norm_int_lt_one_iff_dvd _).mp h)
  have := congrArg (toPadicInt φ) hw
  rw [map_intCast, map_mul] at this
  rw [this] at hu
  exact isUnit_of_mul_isUnit_left hu

/-! ## An integral primitive element -/

theorem exists_integral_primitive : ∃ θ : F, ℚ⟮θ⟯ = ⊤ ∧ IsIntegral ℤ θ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have halg : IsAlgebraic ℤ α :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  refine ⟨y • α, ?_, hint⟩
  rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
  have hy' : ((y : ℚ) : F) ≠ 0 := by exact_mod_cast hy
  have : α = ((y : ℚ) : F)⁻¹ * (y • α) := by
    rw [zsmul_eq_mul, ← mul_assoc, show ((y : ℚ) : F) = (y : F) by push_cast; rfl,
      inv_mul_cancel₀ (by exact_mod_cast hy), one_mul]
  have hmem : ((y : ℚ) : F)⁻¹ * (y • α) ∈ ℚ⟮y • α⟯ :=
    mul_mem (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.mem_adjoin_simple_self ℚ _)
  rwa [← this] at hmem

/-! ## Witt-lift primes -/

/-- **Witt-lift primes** (`WittLiftPrimes`). -/
theorem witt_lift_primes : WittLiftPrimes := by
  intro F _ _ s S hS
  obtain ⟨θ, hθ, hint⟩ := exists_integral_primitive (F := F)
  set f := minpoly ℤ θ
  have hθQ : IsIntegral ℚ θ := hint.tower_top
  have hsep : (f.map (algebraMap ℤ ℚ)).Separable := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
    exact (minpoly.irreducible hθQ).separable
  have hdeg : 0 < f.natDegree := minpoly.natDegree_pos hint
  obtain ⟨A, B, D, hD, hAB⟩ := exists_bezout f hsep
  -- The primes to avoid.
  let bad : ℕ := D.natAbs + ∑ x ∈ S, ((minpoly ℤ x).coeff 0).natAbs
  rw [frequently_atTop]
  intro N
  obtain ⟨p, hpN, hp, n, hn⟩ := schur f hdeg (max N bad)
  have : Fact p.Prime := ⟨hp⟩
  have hbad : bad < p := lt_of_le_of_lt (le_max_right _ _) hpN
  have hndvd : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ bad → ¬ (p : ℤ) ∣ m := by
    intro m hm hle hdvd
    have := Int.natAbs_le_of_dvd_ne_zero hdvd hm
    rw [Int.natAbs_natCast] at this
    omega
  have hpD : ¬ (p : ℤ) ∣ D := hndvd D hD (by simp only [bad]; omega)
  obtain ⟨r, hr⟩ := exists_padic_root f hAB hpD hn
  obtain ⟨φ⟩ := exists_padic_hom hθ hint hr
  refine ⟨p, (le_max_left _ _).trans hpN.le, this, (PadicInt.toZModPow s).comp (toPadicInt φ), ?_⟩
  intro x hx
  have hx0 : x ≠ 0 := fun h => hS (h ▸ hx)
  rw [RingHom.comp_apply]
  refine (isUnit_toPadicInt φ x hx0 ?_).map (PadicInt.toZModPow s)
  refine hndvd _ (dvd_minpoly_coeff_zero x hx0).1 ?_
  have := Finset.single_le_sum (f := fun x => ((minpoly ℤ x).coeff 0).natAbs) (fun _ _ => Nat.zero_le _) hx
  simp only [bad]
  omega

end RH.NumberFieldAbc
