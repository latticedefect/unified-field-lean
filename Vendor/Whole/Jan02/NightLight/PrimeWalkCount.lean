import Vendor.Whole.Jan02.NightLight.PrimeWalks
import Vendor.Nov15.WilsonCycles

/-!
# The exponents in the product of a network are numbers of closed walks: `det(1 − zB) = ∏_d (1 − z^d)^{π_d}` with `π_d` counted

Tom's chapter 5, §5.3.8: the zeta function of the network "counts the prime directed flip-orbits". `PrimeWalks.walk_product` has the product with the exponents `N_d/d`; here `N_d/d` is a number of things.

**What the tree had**, used by name. The trace of a power as a sum over closed chains (`RH.IharaKM.trace_pow_succ_vendored`), the weights `N_d` and the product (`orbitWeight`, `walks_are_orbit_sums`, `PrimeWalks.prime_walk_product`), and Mathlib's orbits of a map (`Function.periodicOrbit`).
The same count is `RH.ThesisCh5.BowenLanford.orbitWeight_eq_orbits_of`; that file also brings Jacquet and Langlands at 167 and is too large to build on. Here it is proved again, shorter, with orbits as Mathlib's cycles.

* `Walk M`: an endless walk on the network with `M i j` ways from `i` to `j`; `step` leaves out its first way. A closed walk is one that comes back under `step`. `primes M d`: the closed walks of length `d` that are no repetition of a shorter one, two that differ only by where they start being one.
* **`closed_walks`**: as many walks come back after `n` steps as the trace of `Mⁿ` says. **`orbits_of_map`**: for any map whose points of each period are finite in number, those of period `n` are `∑_{d ∣ n} d · #(orbits of length d)`.
* **`weight_counts`**: so `N_d = d · #primes`, for every matrix of whole numbers that are not negative.
* **`prime_product`**: `det(1 − zB) = ∏_d (1 − z^d)^{#primes of length d}` for `|z| ‖B‖ < 1`. **`network_primes`**: at 167, for `|z| < ⅓`, with no hypothesis.

**What it teaches.** Each prime walk of length `d` can start at `d` places, and that is the whole difference between the walks, which the trace counts, and the primes, of which the determinant is made.

**Triviality check.** Classical (Artin and Mazur; Bowen and Lanford).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.PrimeWalkCount

open Finset Function Matrix RH.ThesisCh5.FlipOrbits RH.NightLight.PrimeWalks
open RH.Thesis.Framework.Brandt (B167)

/-! ## 1. The orbits of a map -/

section Orbits

variable {X : Type*} (f : X → X)

/-- The orbits of length `d`. -/
def orbits (d : ℕ) : Set (Cycle X) := {c | ∃ x, minimalPeriod f x = d ∧ periodicOrbit f x = c}

variable {f}

/-- **The points of period `n` are the orbits whose length divides `n`, each counted with its length.** -/
theorem orbits_of_map (hfin : ∀ n, 0 < n → (ptsOfPeriod f n).Finite) {n : ℕ} (hn : 0 < n) :
    (ptsOfPeriod f n).ncard = ∑ d ∈ n.divisors, d * (orbits f d).ncard := by
  classical
  have hmap : ∀ x ∈ (hfin n hn).toFinset, minimalPeriod f x ∈ n.divisors := fun x hx => by
    have h : IsPeriodicPt f n x := (hfin n hn).mem_toFinset.1 hx
    exact Nat.mem_divisors.2 ⟨h.minimalPeriod_dvd, hn.ne'⟩
  rw [Set.ncard_eq_toFinset_card _ (hfin n hn), card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_mem_divisors hd
  set S := (hfin n hn).toFinset.filter fun x => minimalPeriod f x = d with hS
  have memS : ∀ x, x ∈ S ↔ minimalPeriod f x = d := fun x => by
    rw [hS, mem_filter, Set.Finite.mem_toFinset]
    exact ⟨And.right, fun h => ⟨(isPeriodicPt_iff_minimalPeriod_dvd (f := f)).2 (h ▸ hdn), h⟩⟩
  have hper : ∀ x, minimalPeriod f x = d → x ∈ periodicPts f := fun x h => mk_mem_periodicPts hd0 (h ▸ isPeriodicPt_minimalPeriod f x)
  have him : ((S.image (periodicOrbit f) : Finset (Cycle X)) : Set (Cycle X)) = orbits f d := by
    ext c; simp [orbits, memS]
  have hfib : ∀ c ∈ S.image (periodicOrbit f), (S.filter fun x => periodicOrbit f x = c).card = d := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    have hxd := (memS x).1 hx
    have hxp := hper x hxd
    have e : (S.filter fun y => periodicOrbit f y = periodicOrbit f x) = (range d).image fun i => f^[i] x := by
      ext y
      rw [mem_filter, memS, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : y ∈ periodicOrbit f x := h2 ▸ self_mem_periodicOrbit (hper y h1)
        obtain ⟨i, rfl⟩ := (mem_periodicOrbit_iff hxp).1 h3
        refine ⟨i % d, mem_range.2 (Nat.mod_lt _ hd0), ?_⟩
        rw [← hxd]; exact iterate_mod_minimalPeriod_eq
      · rintro ⟨i, -, rfl⟩
        exact ⟨(minimalPeriod_apply_iterate hxp i).trans hxd, periodicOrbit_apply_iterate_eq hxp i⟩
    have inj : Set.InjOn (fun i => f^[i] x) (range d : Set ℕ) := by
      rw [coe_range, ← hxd]; exact iterate_injOn_Iio_minimalPeriod
    rw [e, card_image_of_injOn inj, card_range]
  rw [card_eq_sum_card_image (periodicOrbit f) S, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm, ← him, Set.ncard_coe_finset]

end Orbits

/-! ## 2. Closed walks -/

section Walks

variable {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ)

/-- A way of the network: from where, to where, and which of them. -/
abbrev Way := Σ p : Fin k × Fin k, Fin (M p.1 p.2)

/-- **An endless walk**: each way starts where the one before it ends. -/
def Walk := {s : ℕ → Way M // ∀ i, (s i).1.2 = (s (i + 1)).1.1}

/-- The walk without its first way. -/
def step (s : Walk M) : Walk M := ⟨fun i => s.1 (i + 1), fun i => s.2 (i + 1)⟩

variable {M}

theorem step_iter (s : Walk M) (n i : ℕ) : ((step M)^[n] s).1 i = s.1 (i + n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih]; show s.1 (i + n + 1) = _; rfl

theorem comes_back_iff (s : Walk M) (n : ℕ) : s ∈ ptsOfPeriod (step M) n ↔ Periodic s.1 n := by
  constructor
  · intro h i
    have h' : (step M)^[n] s = s := h
    rw [← step_iter, h']
  · intro h
    show (step M)^[n] s = s
    exact Subtype.ext (funext fun i => (step_iter s n i).trans (h i))

theorem next_val (n : ℕ) (i : Fin (n + 1)) : (i + 1).val = (i.val + 1) % (n + 1) := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The closed walks of `n + 1` ways, written once round. -/
def onceRound (n : ℕ) : ptsOfPeriod (step M) (n + 1) ≃ {g : Fin (n + 1) → Way M // ∀ i, (g i).1.2 = (g (i + 1)).1.1} where
  toFun s := ⟨fun i => s.1.1 i.val, fun i => by
    have h := (comes_back_iff s.1 (n + 1)).1 s.2
    show (s.1.1 i.val).1.2 = (s.1.1 (i + 1).val).1.1
    rw [next_val, h.map_mod_nat]; exact s.1.2 i.val⟩
  invFun g := ⟨⟨fun i => g.1 ⟨i % (n + 1), Nat.mod_lt _ n.succ_pos⟩, fun i => by
      have h := g.2 ⟨i % (n + 1), Nat.mod_lt _ n.succ_pos⟩
      have e : (⟨i % (n + 1), Nat.mod_lt _ n.succ_pos⟩ + 1 : Fin (n + 1)) = ⟨(i + 1) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ :=
        Fin.ext ((next_val n _).trans (Nat.mod_add_mod i (n + 1) 1))
      rwa [e] at h⟩, (comes_back_iff _ _).2 fun i => by
      have e : (⟨(i + (n + 1)) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1)) = ⟨i % (n + 1), Nat.mod_lt _ n.succ_pos⟩ := Fin.ext (Nat.add_mod_right i (n + 1))
      show g.1 ⟨(i + (n + 1)) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ = g.1 ⟨i % (n + 1), Nat.mod_lt _ n.succ_pos⟩
      rw [e]⟩
  left_inv s := by
    have h := (comes_back_iff s.1 (n + 1)).1 s.2
    exact Subtype.ext (Subtype.ext (funext fun i => h.map_mod_nat i))
  right_inv g := Subtype.ext (funext fun i => by
    have e : (⟨i.val % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1)) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    show g.1 ⟨i.val % (n + 1), Nat.mod_lt _ n.succ_pos⟩ = g.1 i
    rw [e])

theorem walks_finite (n : ℕ) (hn : 0 < n) : (ptsOfPeriod (step M) n).Finite := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : Finite (ptsOfPeriod (step M) (m + 1)) := Finite.of_equiv _ (onceRound m).symm
  exact Set.toFinite _

variable (M)

/-- Where a way ends, and where it starts. -/
def ends : Matrix (Way M) (Fin k) ℤ := fun e v => if e.1.2 = v then 1 else 0
def starts : Matrix (Fin k) (Way M) ℤ := fun v e => if e.1.1 = v then 1 else 0

theorem starts_ends : starts M * ends M = M.map (Nat.cast : ℕ → ℤ) := by
  ext i j
  simp only [starts, ends, mul_apply, map_apply, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_sigma, sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    refine sum_eq_zero fun f _ => ?_
    split_ifs with h1 h2 <;> first | rfl | exact absurd (Prod.ext h2 h1) hp
  · simp

theorem pow_turn (n : ℕ) : (ends M * starts M) ^ (n + 1) = ends M * (starts M * ends M) ^ n * starts M := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]

/-- **As many walks come back after `n` steps as the trace of `Mⁿ` says.** -/
theorem closed_walks (n : ℕ) (hn : 0 < n) : ((ptsOfPeriod (step M) n).ncard : ℤ) = ((M.map (Nat.cast : ℕ → ℤ)) ^ n).trace := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have a : ∀ e e' : Way M, (ends M * starts M) e e' = if e.1.2 = e'.1.1 then 1 else 0 := fun e e' => by
    simp [ends, starts, mul_apply, eq_comm]
  have t : ((ends M * starts M) ^ (m + 1)).trace = ((M.map (Nat.cast : ℕ → ℤ)) ^ (m + 1)).trace := by
    rw [pow_turn, trace_mul_comm, ← Matrix.mul_assoc, starts_ends, ← pow_succ']
  rw [Nat.succ_eq_add_one, ← t, RH.IharaKM.trace_pow_succ_vendored, ← Nat.card_coe_set_eq, Nat.card_congr (onceRound m), Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  refine sum_congr rfl fun g _ => ?_
  simp only [a, prod_ite_zero, prod_const_one, mem_univ, forall_const]

/-- **The prime walks of length `d`**: closed walks that are no repetition of a shorter one, whatever their start. -/
def primes (d : ℕ) : Set (Cycle (Walk M)) := orbits (step M) d

end Walks

/-! ## 3. The product over the primes of a network -/

section Product

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ}

/-- A matrix of whole numbers that are not negative as numbers of ways. -/
def ways (B : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℕ := fun i j => (B i j).toNat

/-- **`N_d` is `d` times the number of prime walks of length `d`.** -/
theorem weight_counts (hB : ∀ i j, 0 ≤ B i j) (d : ℕ) (hd : 0 < d) : orbitWeight B d = d * (primes (ways B) d).ncard := by
  have hw : (ways B).map (Nat.cast : ℕ → ℤ) = B := by ext i j; simp [ways, Int.toNat_of_nonneg (hB i j)]
  have h1 : ∀ n > 0, ∑ e ∈ n.divisors, ((e * (primes (ways B) e).ncard : ℕ) : ℤ) = walks B n := fun n hn => by
    have c := closed_walks (ways B) n hn
    rw [hw, orbits_of_map (fun m hm => walks_finite m hm) hn] at c
    rw [walks, ← c, Nat.cast_sum]; rfl
  have u1 := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.1 h1) d hd
  have u2 := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.1 (walks_are_orbit_sums B)) d hd
  exact_mod_cast u2.symm.trans u1

/-- **The determinant of a network is the product over its prime walks.** -/
theorem prime_product (hB : ∀ i j, 0 ≤ B i j) {z : ℂ} (hz : ‖z‖ * ‖cx B‖ < 1) :
    HasProd (fun d : ℕ+ => (1 - z ^ (d : ℕ)) ^ (primes (ways B) d).ncard) (1 - z • cx B).det :=
  prime_walk_product B (pr := fun d => (primes (ways B) d).ncard) (weight_counts hB) hz

/-- **The network at 167**: for `|z| < ⅓` its determinant is the product over its prime walks, counted. -/
theorem network_primes {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    HasProd (fun d : ℕ+ => (1 - z ^ (d : ℕ)) ^ (primes (ways B167) d).ncard) (1 - z • cx B167).det := by
  have h0 : ∀ i j : Fin 15, 0 ≤ B167 i j := by
    letI : ∀ i j : Fin 15, Decidable (0 ≤ B167 i j) := fun _ _ => Int.decLe _ _
    decide
  refine prime_product h0 ?_
  have h3 : ‖cx B167‖ ≤ ((3 : ℕ) : ℝ) := norm_le_rows B167 (by decide +kernel)
  push_cast at h3
  nlinarith [norm_nonneg z]

end Product

end RH.NightLight.PrimeWalkCount

#print axioms RH.NightLight.PrimeWalkCount.orbits_of_map
#print axioms RH.NightLight.PrimeWalkCount.closed_walks
#print axioms RH.NightLight.PrimeWalkCount.weight_counts
#print axioms RH.NightLight.PrimeWalkCount.prime_product
#print axioms RH.NightLight.PrimeWalkCount.network_primes
