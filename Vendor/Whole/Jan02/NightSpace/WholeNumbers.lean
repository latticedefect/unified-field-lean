import Vendor.Whole.Jan02.NightSpace.ZeroField
import Vendor.Whole.Dec20.BsdRank.QuotientShtuka
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# What the field of whole bodies costs is paid at the primes

Bodies side by side at the speed of light, at the roots of a polynomial `F` with whole coefficients, each with its multiplicity as energy (`field_is_bodies`). Their field is an exact solution of Einstein's equations (`RH.NightSpace.ZeroField.empty_off_zeros`).

**The free function.** Such a field is known from its force only up to a function of `u = t − z`, the same at every place across (`gauge_force`). So a statement about the field is one about differences between places. All the main theorems here are.

* **`field_difference`**: between two whole numbers `n`, `m` the field differs by `8 (Δ(F(n)) − Δ(F(m)))`. `Δ(N) = −Σ_p v_p(N) log p` is the change of degree of the tree's modification `quotMod N`, whose legs are the primes of `N` (`RH.BsdRank.quotMod_degChange_eq_sum`).
* **`between_eq`**: the field of the roots of `F`, added up over the roots of `G`, is `8 Δ(Res(F, G))`, for `F` the field that goes like `−8 deg F · log|ζ|` far out. **`between_comm`**: it is the same with `F` and `G` exchanged. **`free_iff`**: it is zero exactly when the resultant is `±1`, when no prime divides it.
* **`two_constellations`**: for `G₁`, `G₂` of one degree the difference `8 (Δ(Res(F, G₁)) − Δ(Res(F, G₂)))` holds whatever the free function.
* **`ring_reads_prime_powers`**: put a body at each primitive `N`-th root of one, `N ≥ 2`. The field at the place 1 less the field at the centre of the ring is `−8 Λ(N)`, `Λ` von Mangoldt's function: `−8 log p` if `N` is a power of the prime `p`, and nothing if it is not.

**What it teaches.** The place at infinity of the arithmetic is the value of a gravitational field, and the product formula says that the primes pay for it. A ring of bodies tells from the field at two places whether its number is a power of a prime, and of which.

**Triviality check.** The arithmetic is `log|N| = Σ v_p log p`, the product formula for the resultant, and `Φ_N(1) = p` or `1`, all known. New is that the archimedean side is an exact field of bodies.

**What it is not.** A reason that bodies in nature should stand at algebraic numbers.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.WholeNumbers

open Polynomial RH.GravityLaw RH.BsdRank RH.AbsoluteShtuka RH.ShrinkingPair.SideBySide RH.NightSpace.ZeroField

/-- The polynomial `F` as a function on the plane across. -/
def fn (F : ℤ[X]) (ζ : ℂ) : ℂ := (F.map (Int.castRingHom ℂ)).eval ζ

theorem fn_differentiable (F : ℤ[X]) : Differentiable ℂ (fn F) := (F.map (Int.castRingHom ℂ)).differentiable

theorem fn_int (F : ℤ[X]) (n : ℤ) : fn F n = ((F.eval n : ℤ) : ℂ) := by rw [fn, eval_intCast_map]; rfl

/-- **The field is that of bodies at the roots**, each with its multiplicity as energy. -/
theorem field_is_bodies {F : ℤ[X]} (hF : F.Monic) {w : ℝ × ℂ} (hw : fn F w.2 ≠ 0) :
    zeroField (fn F) w = bodies (F.map (Int.castRingHom ℂ)).roots.toFinset (fun a _ => ((F.map (Int.castRingHom ℂ)).rootMultiplicity a : ℝ)) id w := by
  set P := F.map (Int.castRingHom ℂ) with hP
  have hM : P.Monic := hF.map _
  have e : P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
    rw [← prod_multiset_root_eq_finset_root]; exact (IsAlgClosed.splits P).eq_prod_roots_of_monic hM
  have f : fn F = fun ζ => ∏ a ∈ P.roots.toFinset, (ζ - id a) ^ P.rootMultiplicity a := funext fun ζ => by
    show P.eval ζ = _
    conv_lhs => rw [e]
    simp [eval_prod]
  rw [f]
  refine zeroField_prod _ _ _ fun a ha h => hw ?_
  have ha' := (mem_roots hM.ne_zero).1 (Multiset.mem_toFinset.1 ha)
  show P.eval w.2 = 0
  rw [h]; exact ha'

/-- The change of degree at the primes of a whole number that is not zero. -/
abbrev paid {z : ℤ} (hz : z ≠ 0) : ℝ := (quotMod (Int.natAbs_pos.2 hz)).degChange

theorem paid_eq {z : ℤ} (hz : z ≠ 0) : paid hz = -Real.log ‖(z : ℂ)‖ := by
  rw [paid, quotMod_degChange, Nat.cast_natAbs, Complex.norm_intCast, Int.cast_abs]

theorem paid_primes {z : ℤ} (hz : z ≠ 0) : paid hz = ∑ p ∈ z.natAbs.primeFactors, -((z.natAbs.factorization p : ℝ) * Real.log p) := quotMod_degChange_eq_sum _

/-- The field at a whole number, for the field that goes like `−8 deg F · log|ζ|` far out. -/
theorem field_int (F : ℤ[X]) (u : ℝ) {n : ℤ} (hn : F.eval n ≠ 0) : zeroField (fn F) (u, n) = 8 * paid hn := by
  rw [paid_eq, zeroField, fn_int]; ring

/-! ## The free function -/

/-- **The force does not see a function of `u`**. -/
theorem gauge_force {f : ℂ → ℂ} {c : ℝ → ℝ} {u : ℝ} {ζ : ℂ} (hf : DifferentiableAt ℂ f ζ) (h0 : f ζ ≠ 0) (hc : DifferentiableAt ℝ c u) :
    force (fun w => zeroField f w + c w.1) (u, ζ) = force (zeroField f) (u, ζ) := by
  have h1 := (hasFDerivAt_zeroField (u := u) hf h0).1.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℝ × ℂ => c w.1) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c u)).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (u, ζ) :=
    HasFDerivAt.comp (g := c) (u, ζ) hc.hasDerivAt.hasFDerivAt hasFDerivAt_fst
  have h3 := (h1.fun_add h2).fderiv
  rw [force, h3]
  simp [force]

/-- **The difference of the field between two whole numbers is paid at the primes**, whatever the free function. -/
theorem field_difference (F : ℤ[X]) (c : ℝ → ℝ) (u : ℝ) {n m : ℤ} (hn : F.eval n ≠ 0) (hm : F.eval m ≠ 0) :
    (zeroField (fn F) (u, n) + c u) - (zeroField (fn F) (u, m) + c u) = 8 * (paid hn - paid hm) := by
  rw [field_int F u hn, field_int F u hm]; ring

/-! ## Two sets of bodies -/

/-- The field of the roots of `F`, added up over the roots of `G`. -/
def between (F G : ℤ[X]) (u : ℝ) : ℝ := ((G.map (Int.castRingHom ℂ)).roots.map fun b => zeroField (fn F) (u, b)).sum

theorem sum_log (g : ℂ → ℂ) (s : Multiset ℂ) (h : ∀ b ∈ s, g b ≠ 0) : (s.map fun b => Real.log ‖g b‖).sum = Real.log ‖(s.map g).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 : ∀ b ∈ s, g b ≠ 0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have h2 : (s.map g).prod ≠ 0 := Multiset.prod_ne_zero fun h0 => by
      obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 h0
      exact h1 b hb e
    rw [Multiset.map_cons, Multiset.sum_cons, ih h1, Multiset.map_cons, Multiset.prod_cons, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 (h a (Multiset.mem_cons_self a s))) (norm_ne_zero_iff.2 h2)]

/-- The product of `F` over the roots of `G` is the resultant, up to its sign. -/
theorem norm_prod_roots {F G : ℤ[X]} (hF : F.Monic) (hG : G.Monic) : ‖((G.map (Int.castRingHom ℂ)).roots.map (fn F)).prod‖ = ‖((F.resultant G : ℤ) : ℂ)‖ := by
  have h := resultant_eq_prod_eval (G.map (Int.castRingHom ℂ)) (F.map (Int.castRingHom ℂ)) F.natDegree (hF.natDegree_map _).le (IsAlgClosed.splits _)
  rw [hG.natDegree_map, (hG.map _).leadingCoeff, one_pow, one_mul, resultant_map_map] at h
  have e : ((G.map (Int.castRingHom ℂ)).roots.map (fn F)).prod = ((G.resultant F : ℤ) : ℂ) := h.symm
  rw [e, resultant_comm]
  push_cast
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- **What one set of whole bodies costs in the field of another is paid at the primes of the resultant.** -/
theorem between_eq {F G : ℤ[X]} (hF : F.Monic) (hG : G.Monic) (u : ℝ) (h : F.resultant G ≠ 0) : between F G u = 8 * paid h := by
  have hn := norm_prod_roots hF hG
  have h0 : ((G.map (Int.castRingHom ℂ)).roots.map (fn F)).prod ≠ 0 := by
    rw [← norm_ne_zero_iff, hn, norm_ne_zero_iff]; exact_mod_cast h
  have h1 : ∀ b ∈ (G.map (Int.castRingHom ℂ)).roots, fn F b ≠ 0 := fun b hb e => h0 (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, hb, e⟩))
  rw [paid_eq, ← hn, ← sum_log _ _ h1, between]
  simp only [zeroField]
  rw [Multiset.sum_map_mul_left]; ring

/-- **It is mutual.** -/
theorem between_comm {F G : ℤ[X]} (hF : F.Monic) (hG : G.Monic) (u : ℝ) (h : F.resultant G ≠ 0) : between F G u = between G F u := by
  have e : ‖((F.resultant G : ℤ) : ℂ)‖ = ‖((G.resultant F : ℤ) : ℂ)‖ := by
    rw [resultant_comm]; push_cast
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h' : G.resultant F ≠ 0 := fun h0 => h (by rw [h0] at e; simpa using e)
  rw [between_eq hF hG u h, between_eq hG hF u h', paid_eq, paid_eq, e]

/-- **It costs nothing exactly when no prime divides the resultant.** -/
theorem free_iff {F G : ℤ[X]} (hF : F.Monic) (hG : G.Monic) (u : ℝ) (h : F.resultant G ≠ 0) : between F G u = 0 ↔ (F.resultant G).natAbs = 1 := by
  have h1 : 1 ≤ (F.resultant G).natAbs := Int.natAbs_pos.2 h
  rw [between_eq hF hG u h, paid, quotMod_degChange]
  constructor
  · intro e
    have e1 : Real.log ((F.resultant G).natAbs : ℝ) = 0 := by linarith
    rcases Real.log_eq_zero.1 e1 with k | k | k
    · exact absurd k (by exact_mod_cast (Int.natAbs_pos.2 h).ne')
    · exact_mod_cast k
    · have : (0 : ℝ) ≤ ((F.resultant G).natAbs : ℝ) := Nat.cast_nonneg _
      linarith
  · intro e; rw [e]; simp

/-- **Two sets of the same number of bodies in the field of a third**: the difference is paid at the primes, whatever the free function. -/
theorem two_constellations {F G₁ G₂ : ℤ[X]} (hF : F.Monic) (h1 : G₁.Monic) (h2 : G₂.Monic) (hd : G₁.natDegree = G₂.natDegree) (c : ℝ → ℝ) (u : ℝ)
    (r1 : F.resultant G₁ ≠ 0) (r2 : F.resultant G₂ ≠ 0) :
    ((G₁.map (Int.castRingHom ℂ)).roots.map fun b => zeroField (fn F) (u, b) + c u).sum - ((G₂.map (Int.castRingHom ℂ)).roots.map fun b => zeroField (fn F) (u, b) + c u).sum = 8 * (paid r1 - paid r2) := by
  have k : ∀ G : ℤ[X], G.Monic → ((G.map (Int.castRingHom ℂ)).roots.map fun b => zeroField (fn F) (u, b) + c u).sum = between F G u + G.natDegree * c u := fun G hG => by
    rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, ← (IsAlgClosed.splits (G.map (Int.castRingHom ℂ))).natDegree_eq_card_roots, hG.natDegree_map]
    rfl
  rw [k G₁ h1, k G₂ h2, between_eq hF h1 u r1, between_eq hF h2 u r2]
  have e : (G₁.natDegree : ℝ) = G₂.natDegree := by rw [hd]
  linear_combination c u * e

/-! ## The ring -/

open ArithmeticFunction in
/-- The value of the cyclotomic polynomial at 1. -/
theorem log_cyclotomic_one {N : ℕ} (hN : 2 ≤ N) : Real.log ‖fn (cyclotomic N ℤ) 1‖ = vonMangoldt N := by
  have e : fn (cyclotomic N ℤ) 1 = (((cyclotomic N ℤ).eval 1 : ℤ) : ℂ) := by have := fn_int (cyclotomic N ℤ) 1; rwa [Int.cast_one] at this
  rw [e]
  by_cases h : IsPrimePow N
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff N).1 h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [eval_one_cyclotomic_prime_pow, vonMangoldt_apply_pow j.succ_ne_zero, vonMangoldt_apply_prime hp]
    simp
  · rw [eval_one_cyclotomic_not_prime_pow fun {p} hp k hk => ?_, vonMangoldt_eq_zero_iff.2 h]
    · simp
    · refine h ((isPrimePow_nat_iff N).2 ⟨p, k, hp, Nat.pos_of_ne_zero ?_, hk⟩)
      rintro rfl
      rw [pow_zero] at hk; omega

/-- **A ring of bodies reads off prime powers**: with a body at each primitive `N`-th root of one, the field at the place 1 less the field at the centre of the ring is `−8 Λ(N)`, whatever the free function. -/
theorem ring_reads_prime_powers {N : ℕ} (hN : 2 ≤ N) (c : ℝ → ℝ) (u : ℝ) :
    (zeroField (fn (cyclotomic N ℤ)) (u, 1) + c u) - (zeroField (fn (cyclotomic N ℤ)) (u, 0) + c u) = -8 * ArithmeticFunction.vonMangoldt N := by
  have e : fn (cyclotomic N ℤ) 0 = 1 := by
    have h := fn_int (cyclotomic N ℤ) 0
    rw [Int.cast_zero, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega : 1 < N), Int.cast_one] at h
    exact h
  simp only [zeroField]
  rw [log_cyclotomic_one hN, e, norm_one, Real.log_one]; ring

/-- The bodies of that ring are the primitive `N`-th roots of one. -/
theorem ring_places {N : ℕ} (hN : 0 < N) (ζ : ℂ) : fn (cyclotomic N ℤ) ζ = 0 ↔ IsPrimitiveRoot ζ N := by
  have : NeZero ((N : ℕ) : ℂ) := ⟨by exact_mod_cast hN.ne'⟩
  rw [fn, map_cyclotomic]
  exact isRoot_cyclotomic_iff

end RH.NightSpace.WholeNumbers

#print axioms RH.NightSpace.WholeNumbers.fn_int
#print axioms RH.NightSpace.WholeNumbers.field_is_bodies
#print axioms RH.NightSpace.WholeNumbers.paid_primes
#print axioms RH.NightSpace.WholeNumbers.field_int
#print axioms RH.NightSpace.WholeNumbers.gauge_force
#print axioms RH.NightSpace.WholeNumbers.field_difference
#print axioms RH.NightSpace.WholeNumbers.between_eq
#print axioms RH.NightSpace.WholeNumbers.between_comm
#print axioms RH.NightSpace.WholeNumbers.free_iff
#print axioms RH.NightSpace.WholeNumbers.two_constellations
#print axioms RH.NightSpace.WholeNumbers.log_cyclotomic_one
#print axioms RH.NightSpace.WholeNumbers.ring_reads_prime_powers
#print axioms RH.NightSpace.WholeNumbers.ring_places
