import Vendor.Whole.Jan02.ClassComparison.OrbitPoly
import Vendor.Whole.Jan01.TwinEveryDegree.ClassPoints

/-!
# (I), part 2: `S_a(1)` is the number of points of the ordered-root cover fixed by `σ ∘ Fr`

Tom, 2027-01-02: "Start (I) here".

The ordered-root cover over `a` (mod `g`) has the points `y = (y₀, …, y_n)` with `Π (T − yᵢ) ≡ a (mod g)` (`CoverCond`). The twisted
Frobenius `σ ∘ Fr` sends `y` to `(y_n^q, y₀^q, …, y_{n−1}^q)`; it fixes `y` exactly when `y_{i+1} = yᵢ^q` cyclically (`TwistFixed`). Over the
field `L` of degree `n + 1`:

* **`twistFixed_iff`**: `y` is fixed exactly when it is the Frobenius orbit `(x, x^q, …, x^{q^n})` of `x = y₀`;
* **`card_twistFixed`**: for `g` monic, the fixed points of `σ ∘ Fr` on the cover over `a` number `S_a(1) = Σ_{F ≡ a (g)} Λ(F)`
  (`RH.TwinEveryDegree.progSum`), by `progSum_eq_card` and `orbitPoly_eq`.

So `S_a(1)` is the Lefschetz number of `σ ∘ Fr` on `X_a`: the left side of the twisted trace formula that (I) rests on.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset RH.TwinEveryDegree

namespace RH.ClassComparison

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {L : Type} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- `σ ∘ Fr` fixes `y`: `y (i + 1) = (y i)^q`, indices cyclic. -/
def TwistFixed (F : Type) [Fintype F] (n : ℕ) (y : Fin (n + 1) → L) : Prop :=
  ∀ i : Fin (n + 1), y (finRotate (n + 1) i) = y i ^ Fintype.card F

/-- The ordered-root cover: `Π (T − yᵢ) ≡ a (mod g)` in `L[T]`. -/
def CoverCond (n : ℕ) (g a : F[X]) (y : Fin (n + 1) → L) : Prop :=
  (∏ i, (X - C (y i))) %ₘ g.map (algebraMap F L) = (a.map (algebraMap F L)) %ₘ g.map (algebraMap F L)

/-- The Frobenius orbit `(x, x^q, …, x^{q^n})`. -/
def orbit (F : Type) [Fintype F] (n : ℕ) (x : L) : Fin (n + 1) → L := fun i => x ^ (Fintype.card F ^ (i : ℕ))

theorem card_L (n : ℕ) (hL : Module.finrank F L = n + 1) : Fintype.card L = Fintype.card F ^ (n + 1) := by
  rw [Module.card_eq_pow_finrank (K := F) (V := L), hL]

/-- The orbit is fixed. -/
theorem orbit_twistFixed (n : ℕ) (hL : Module.finrank F L = n + 1) (x : L) : TwistFixed F n (orbit F n x) := by
  intro i
  simp only [orbit]
  by_cases hi : i = Fin.last n
  · subst hi
    rw [finRotate_last, Fin.val_zero, pow_zero, pow_one, Fin.val_last, ← pow_mul, ← pow_succ,
      ← card_L n hL, FiniteField.pow_card]
  · rw [coe_finRotate_of_ne_last hi, ← pow_mul, ← pow_succ]

/-- **The fixed points of `σ ∘ Fr` are the Frobenius orbits.** -/
theorem twistFixed_iff (n : ℕ) (hL : Module.finrank F L = n + 1) (y : Fin (n + 1) → L) :
    TwistFixed F n y ↔ y = orbit F n (y 0) := by
  constructor
  · intro h
    have step : ∀ k (hk : k < n + 1), y ⟨k, hk⟩ = y 0 ^ (Fintype.card F ^ k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
          intro e; have := congrArg Fin.val e; simp at this; omega
        have h1 := h ⟨k, by omega⟩
        have e : finRotate (n + 1) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
          ext; rw [coe_finRotate_of_ne_last hne]
        rw [e] at h1
        rw [h1, ih (by omega), ← pow_mul, ← pow_succ]
    funext i
    exact step i i.2
  · intro h
    rw [h]
    exact orbit_twistFixed n hL _

/-- The cover's condition on an orbit is the condition of `progSum_eq_card`. -/
theorem coverCond_orbit_iff (n : ℕ) (hL : Module.finrank F L = n + 1) {g : F[X]} (hg : g.Monic) (a : F[X]) (x : L) :
    CoverCond n g a (orbit F n x) ↔
      (minpoly F x) ^ ((n + 1) / (minpoly F x).natDegree) %ₘ g = a %ₘ g := by
  have hprod : ∏ i, (X - C (orbit F n x i)) =
      ((minpoly F x) ^ ((n + 1) / (minpoly F x).natDegree)).map (algebraMap F L) := by
    simp only [orbit]
    rw [Fin.prod_univ_eq_prod_range (fun i => X - C (x ^ (Fintype.card F ^ i))) (n + 1), Polynomial.map_pow]
    have := orbitPoly_eq F x
    rw [hL] at this
    exact this
  unfold CoverCond
  rw [hprod, ← map_modByMonic _ hg, ← map_modByMonic _ hg]
  exact (Polynomial.map_injective _ (algebraMap F L).injective).eq_iff

open Classical in
/-- **`S_a(1)` counts the fixed points of `σ ∘ Fr` on the ordered-root cover over `a`.** -/
theorem card_twistFixed (n : ℕ) (hL : Module.finrank F L = n + 1) {g : F[X]} (hg : g.Monic) (a : F[X]) :
    (univ.filter fun y : Fin (n + 1) → L => TwistFixed F n y ∧ CoverCond n g a y).card = progSum F (n + 1) g a := by
  classical
  rw [progSum_eq_card (n + 1) (by omega) hL g a]
  symm
  refine Finset.card_bij (fun x _ => orbit F n x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨orbit_twistFixed n hL x, (coverCond_orbit_iff n hL hg a x).2 hx⟩
  · intro x₁ _ x₂ _ h
    have := congrFun h 0
    simpa [orbit] using this
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    have hyo := (twistFixed_iff n hL y).1 hy.1
    refine ⟨y 0, ?_, hyo.symm⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← coverCond_orbit_iff n hL hg a, ← hyo]
    exact hy.2

end RH.ClassComparison

#print axioms RH.ClassComparison.twistFixed_iff
#print axioms RH.ClassComparison.card_twistFixed
