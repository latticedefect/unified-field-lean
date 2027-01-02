import Vendor.Whole.Jan02.NightSpace.CrystalDefect

/-!
# In every even crystal of three or more dimensions a defect needs a least strength

**In plain words.** A crystal is even when its steps have the same second moment in every direction: added up, the squares of the steps along a line do not depend on the line. In three dimensions or more a defect in such a crystal holds a wave only above a least strength that is not zero. Nothing else about the crystal is asked. The close packing of `CrystalDefect` is one case; here it is the number of dimensions alone that does it.

* `EvenSteps e S κ`: for a map `e` of the places into `ℝᵐ`, `Σ_s (e s · x)² = κ |x|²` for every `x`.
* **`falls`**: the function `1/√(|x|² + 16A)`, `A = Σ |s|²`, is not raised by averaging over the neighbours, if `m ≥ 3`.
* **`even_crystal`**: so there is `Vc`, with `0 < Vc < N`, `N` the number of steps, such that a defect holds a wave above `N` exactly for `V > Vc`, at one level, and the walks that come back have a finite sum.
* **`cubic`**: the case of the lattice `ℤᵐ` with its `2m` steps, for every `m ≥ 3`.

**What it teaches.** Where the three comes from: to the order that decides, averaging changes `1/|x|` by `κ(3 − m)`. In three dimensions it is zero and what is left, a body spread over a few steps, tips the balance; in more it is below zero already. In a flat layer it is above, and there the weakest defect holds (`RH.NightSpace.FlatLayer.flat_layer`).

**What it is not.** `Vc` is not computed. The steps of `E₈` are even in this sense (`RH.ThesisCh4.Leftovers.e8_second_moment`, with 240 in doubled coordinates), so the theorem applies to them; that case is not written out, because that file reaches 18,000 others.

**Triviality check.** `pair_bound` is the step that makes it general: with a step and its reverse taken together, what is above the average is bounded by a multiple of `|s|²` and one of `(s · x)²`, and those two sums are all that is known. Classical (Pólya, for the walk).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.EvenCrystal

open scoped BigOperators
open Finset RH.NightSpace.DefectLevel RH.NightSpace.CrystalDefect

/-- The product of two vectors. -/
def dot {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ i, x i * y i

section Vectors

variable {m : ℕ}

theorem dot_self_nonneg (x : Fin m → ℝ) : 0 ≤ dot x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_add_self (x y : Fin m → ℝ) : dot (x + y) (x + y) = dot x x + (dot y y + 2 * dot y x) := by
  simp only [dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_neg_left (x y : Fin m → ℝ) : dot (-x) y = -dot x y := by simp [dot]

theorem dot_neg_self (x : Fin m → ℝ) : dot (-x) (-x) = dot x x := by simp [dot]

/-- Cauchy and Schwarz. -/
theorem dot_sq_le (x y : Fin m → ℝ) : dot x y ^ 2 ≤ dot x x * dot y y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa only [dot, sq] using h

theorem dot_single (x : Fin m → ℝ) (i : Fin m) : dot x (Pi.single i 1) = x i := by simp [dot, Pi.single_apply]

end Vectors

/-- **An even crystal**: the same second moment in every direction. -/
def EvenSteps {G : Type*} [AddCommGroup G] {m : ℕ} (e : G →+ (Fin m → ℝ)) (S : Finset G) (κ : ℝ) : Prop := ∀ x, ∑ s ∈ S, dot (e s) x ^ 2 = κ * dot x x

/-! ## One step and its reverse -/

/-- **A step and its reverse together**, in the polynomial above `1/√(1 + t)`. -/
theorem pair_bound {a b R X A : ℝ} (a0 : 0 ≤ a) (aA : a ≤ A) (hR : 0 < R) (hb : b ^ 2 ≤ A * X) :
    above ((a + 2 * b) / R) + above ((a + 2 * -b) / R) ≤
      2 + (-1 / R + 3 / 4 * A / R ^ 2 + 9 / 8 * A ^ 3 / R ^ 4) * a + (3 / R ^ 2 + 9 / 8 * (24 * A ^ 2 + 16 * A * X) / R ^ 4) * b ^ 2 := by
  have e : above ((a + 2 * b) / R) + above ((a + 2 * -b) / R) = 2 - a / R + 3 / 4 * (a ^ 2 + 4 * b ^ 2) / R ^ 2 - 5 / 8 * (a ^ 3 + 12 * a * b ^ 2) / R ^ 3 + 9 / 8 * (a ^ 4 + 24 * a ^ 2 * b ^ 2 + 16 * b ^ 4) / R ^ 4 := by
    unfold above; field_simp; ring
  have A0 : 0 ≤ A := a0.trans aA
  have b0 : 0 ≤ b ^ 2 := sq_nonneg b
  have h2 : a ^ 2 ≤ A * a := by nlinarith
  have h2' : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ a0 aA 2
  have h4 : a ^ 4 ≤ A ^ 3 * a := by have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0 aA 3) a0; nlinarith
  have hb4 : b ^ 4 ≤ A * X * b ^ 2 := by have := mul_le_mul_of_nonneg_right hb b0; nlinarith
  have t2 : 3 / 4 * (a ^ 2 + 4 * b ^ 2) / R ^ 2 ≤ 3 / 4 * (A * a + 4 * b ^ 2) / R ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t3 : 0 ≤ 5 / 8 * (a ^ 3 + 12 * a * b ^ 2) / R ^ 3 := by positivity
  have t4 : 9 / 8 * (a ^ 4 + 24 * a ^ 2 * b ^ 2 + 16 * b ^ 4) / R ^ 4 ≤ 9 / 8 * (A ^ 3 * a + 24 * A ^ 2 * b ^ 2 + 16 * (A * X * b ^ 2)) / R ^ 4 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right h2' b0
    nlinarith
  rw [e]
  have f : 2 + (-1 / R + 3 / 4 * A / R ^ 2 + 9 / 8 * A ^ 3 / R ^ 4) * a + (3 / R ^ 2 + 9 / 8 * (24 * A ^ 2 + 16 * A * X) / R ^ 4) * b ^ 2 =
      2 - a / R + 3 / 4 * (A * a + 4 * b ^ 2) / R ^ 2 + 9 / 8 * (A ^ 3 * a + 24 * A ^ 2 * b ^ 2 + 16 * (A * X * b ^ 2)) / R ^ 4 := by field_simp; ring
  rw [f]; linarith

/-- The sum of all pairs is not above the average. -/
theorem total_bound {A κ X : ℝ} (A0 : 0 < A) (k3 : 3 * κ ≤ A) (X0 : 0 ≤ X) :
    (-1 / (X + 16 * A) + 3 / 4 * A / (X + 16 * A) ^ 2 + 9 / 8 * A ^ 3 / (X + 16 * A) ^ 4) * A + (3 / (X + 16 * A) ^ 2 + 9 / 8 * (24 * A ^ 2 + 16 * A * X) / (X + 16 * A) ^ 4) * (κ * X) ≤ 0 := by
  have R0 : 0 < X + 16 * A := by positivity
  have e : (-1 / (X + 16 * A) + 3 / 4 * A / (X + 16 * A) ^ 2 + 9 / 8 * A ^ 3 / (X + 16 * A) ^ 4) * A + (3 / (X + 16 * A) ^ 2 + 9 / 8 * (24 * A ^ 2 + 16 * A * X) / (X + 16 * A) ^ 4) * (κ * X) =
      (-A * (X + 16 * A) ^ 3 + 3 / 4 * A ^ 2 * (X + 16 * A) ^ 2 + 9 / 8 * A ^ 4 + (3 * (X + 16 * A) ^ 2 + 9 / 8 * (24 * A ^ 2 + 16 * A * X)) * (κ * X)) / (X + 16 * A) ^ 4 := by
    field_simp
  rw [e]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have kX : κ * X ≤ A / 3 * X := mul_le_mul_of_nonneg_right (by linarith) X0
  have c0 : 0 ≤ 3 * (X + 16 * A) ^ 2 + 9 / 8 * (24 * A ^ 2 + 16 * A * X) := by positivity
  have s := mul_le_mul_of_nonneg_left kX c0
  have p1 : 0 ≤ A ^ 2 * X ^ 2 := by positivity
  have p2 : 0 ≤ A ^ 3 * X := by positivity
  have p3 : 0 ≤ A ^ 4 := by positivity
  nlinarith

/-! ## The crystal -/

section Crystal

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ} {e : G →+ (Fin m → ℝ)} {S : Finset G} {κ : ℝ}

/-- The sum of the squares of the steps. -/
def size (e : G →+ (Fin m → ℝ)) (S : Finset G) : ℝ := ∑ s ∈ S, dot (e s) (e s)

omit [DecidableEq G] in
/-- It is the second moment times the number of dimensions. -/
theorem size_eq (h : EvenSteps e S κ) : size e S = m * κ := by
  have a : size e S = ∑ i : Fin m, ∑ s ∈ S, dot (e s) (Pi.single i 1) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [dot_single]; simp only [dot, sq]
  have b : ∀ i : Fin m, ∑ s ∈ S, dot (e s) (Pi.single i 1) ^ 2 = κ := fun i => by rw [h, dot_single, Pi.single_eq_same, mul_one]
  rw [a, Finset.sum_congr rfl fun i _ => b i]; simp

omit [DecidableEq G] in
theorem step_le {s : G} (hs : s ∈ S) : dot (e s) (e s) ≤ size e S :=
  Finset.single_le_sum (f := fun s => dot (e s) (e s)) (fun _ _ => dot_self_nonneg _) hs

/-- The function that averaging does not raise. -/
def soft (e : G →+ (Fin m → ℝ)) (S : Finset G) (x : G) : ℝ := 1 / √(dot (e x) (e x) + 16 * size e S)

/-- One neighbour. -/
theorem soft_le {R τ : ℝ} (hR : 0 < R) (h1 : -(R / 2) ≤ τ) (h2 : τ ≤ R / 2) : 1 / √(R + τ) ≤ 1 / √R * above (τ / R) := by
  have e : R + τ = R * (1 + τ / R) := by field_simp
  have k : 1 / √(R * (1 + τ / R)) = 1 / √R * (1 / √(1 + τ / R)) := by rw [Real.sqrt_mul hR.le, one_div_mul_one_div]
  rw [e, k]
  refine mul_le_mul_of_nonneg_left (root_le ?_ ?_) (by positivity)
  · rw [le_div_iff₀ hR]; linarith
  · rw [div_le_iff₀ hR]; linarith

omit [DecidableEq G] in
/-- **Averaging over the neighbours does not raise `1/√(|x|² + 16A)`.** -/
theorem falls (hm : 3 ≤ m) (k0 : 0 < κ) (hS : ∀ s ∈ S, -s ∈ S) (h : EvenSteps e S κ) (x : G) : hop S (soft e S) x ≤ S.card * soft e S x := by
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have sz := size_eq h
  have A0 : 0 < size e S := by rw [sz]; positivity
  have k3 : 3 * κ ≤ size e S := by rw [sz]; nlinarith
  have X0 := dot_self_nonneg (e x)
  have R0 : 0 < dot (e x) (e x) + 16 * size e S := by positivity
  let t : G → ℝ := fun s => above ((dot (e s) (e s) + 2 * dot (e s) (e x)) / (dot (e x) (e x) + 16 * size e S))
  have cs : ∀ s ∈ S, dot (e s) (e x) ^ 2 ≤ size e S * dot (e x) (e x) := fun s hs => (dot_sq_le _ _).trans (mul_le_mul_of_nonneg_right (step_le hs) X0)
  have one : ∀ s ∈ S, soft e S (x + s) ≤ soft e S x * t s := fun s hs => by
    have b := cs s hs
    have a := step_le (e := e) hs
    have a0 := dot_self_nonneg (e s)
    simp only [t]
    rw [soft, soft, map_add, dot_add_self]
    have r : dot (e x) (e x) + (dot (e s) (e s) + 2 * dot (e s) (e x)) + 16 * size e S = dot (e x) (e x) + 16 * size e S + (dot (e s) (e s) + 2 * dot (e s) (e x)) := by ring
    rw [r]
    generalize dot (e s) (e x) = y at b ⊢
    generalize dot (e s) (e s) = z at a a0 ⊢
    generalize dot (e x) (e x) = X at b X0 R0 ⊢
    generalize size e S = A at a b A0 R0 ⊢
    have y1 : y ≤ X / 4 + A := by nlinarith [sq_nonneg (X / 4 - A)]
    have y2 : -(X / 4 + A) ≤ y := by nlinarith [sq_nonneg (X / 4 - A)]
    exact soft_le (τ := z + 2 * y) R0 (by linarith) (by linarith)
  have two : 2 * ∑ s ∈ S, t s ≤ 2 * S.card := by
    have f := over_neg hS t
    have g : 2 * ∑ s ∈ S, t s = ∑ s ∈ S, (t s + t (-s)) := by rw [Finset.sum_add_distrib, f]; ring
    rw [g]
    have p : ∀ s ∈ S, t s + t (-s) ≤ 2 + (-1 / (dot (e x) (e x) + 16 * size e S) + 3 / 4 * size e S / (dot (e x) (e x) + 16 * size e S) ^ 2 + 9 / 8 * size e S ^ 3 / (dot (e x) (e x) + 16 * size e S) ^ 4) * dot (e s) (e s) +
        (3 / (dot (e x) (e x) + 16 * size e S) ^ 2 + 9 / 8 * (24 * size e S ^ 2 + 16 * size e S * dot (e x) (e x)) / (dot (e x) (e x) + 16 * size e S) ^ 4) * dot (e s) (e x) ^ 2 := fun s hs => by
      have q := pair_bound (dot_self_nonneg (e s)) (step_le (e := e) hs) R0 (cs s hs)
      simp only [t, map_neg, dot_neg_self]
      simp only [dot_neg_left]
      exact q
    refine (Finset.sum_le_sum p).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h, Finset.sum_const, nsmul_eq_mul]
    have q := total_bound A0 k3 X0
    have sd : ∑ s ∈ S, dot (e s) (e s) = size e S := rfl
    rw [sd]; linarith
  have sp : 0 ≤ soft e S x := by unfold soft; positivity
  calc hop S (soft e S) x ≤ ∑ s ∈ S, soft e S x * t s := Finset.sum_le_sum one
    _ = soft e S x * ∑ s ∈ S, t s := by rw [Finset.mul_sum]
    _ ≤ soft e S x * S.card := mul_le_mul_of_nonneg_left (by linarith) sp
    _ = S.card * soft e S x := mul_comm _ _

/-- **In an even crystal of three or more dimensions a defect needs a least strength.** -/
theorem even_crystal (hm : 3 ≤ m) (k0 : 0 < κ) (hS : ∀ s ∈ S, -s ∈ S) (h : EvenSteps e S κ) :
    0 < strength S ∧ strength S < S.card ∧ (∀ V, (∃ E, (S.card : ℝ) < E ∧ Bound S V E) ↔ strength S < V) ∧
      (∀ V, strength S < V → ∃! E, (S.card : ℝ) < E ∧ Bound S V E) ∧ Summable fun n : ℕ => back S n / (S.card : ℝ) ^ (n + 1) := by
  have A0 : 0 < size e S := by
    have m3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    rw [size_eq h]; positivity
  obtain ⟨s0, hs0, p0⟩ : ∃ s ∈ S, 0 < dot (e s) (e s) := by
    by_contra c
    push Not at c
    exact absurd A0 (not_lt.2 (Finset.sum_nonpos c))
  have hN : 0 < S.card := Finset.card_pos.2 ⟨s0, hs0⟩
  have pos : ∀ x, 0 < soft e S x := fun x => by have := dot_self_nonneg (e x); unfold soft; positivity
  have z : soft e S 0 = 1 / √(16 * size e S) := by simp [soft, dot]
  have le : ∀ s ∈ S, soft e S (0 + s) ≤ soft e S 0 := fun s _ => by
    rw [z, zero_add, soft]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith [dot_self_nonneg (e s)]))
  have lt : hop S (soft e S) 0 < S.card * soft e S 0 := by
    have q : hop S (soft e S) 0 < ∑ _s ∈ S, soft e S 0 := Finset.sum_lt_sum le ⟨s0, hs0, by
      rw [z, zero_add, soft]
      exact one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt (by positivity) (by linarith))⟩
    rwa [Finset.sum_const, nsmul_eq_mul] at q
  have here : hop S (soft e S) 0 ≤ (S.card - (S.card - hop S (soft e S) 0 / soft e S 0)) * soft e S 0 := by
    rw [sub_sub_cancel, div_mul_cancel₀ _ (pos 0).ne']
  have ε0 : 0 < S.card - hop S (soft e S) 0 / soft e S 0 := by rw [sub_pos, div_lt_iff₀ (pos 0)]; exact lt
  have f := falls hm k0 hS h
  have b := strength_bounds hS pos f ε0 here hN
  exact ⟨ε0.trans_le b.1, b.2, least hS pos f ε0 here hN, fun V hV => one_level hS pos f ε0 here hN hV, comes_home hS pos f ε0 here hN⟩

end Crystal

/-! ## The cubic crystal -/

/-- The `2m` steps of `ℤᵐ`. -/
def axes (m : ℕ) : Finset (Fin m → ℤ) := (univ.image fun i => Pi.single i (1 : ℤ)) ∪ univ.image fun i => -Pi.single i (1 : ℤ)

/-- The places of `ℤᵐ` as vectors. -/
def asReal (m : ℕ) : (Fin m → ℤ) →+ (Fin m → ℝ) where
  toFun x i := (x i : ℝ)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem single_inj (m : ℕ) : Function.Injective fun i : Fin m => (Pi.single i (1 : ℤ) : Fin m → ℤ) := fun i j h => by
  by_contra c
  have := congrFun h i
  simp [c] at this

theorem axes_disjoint (m : ℕ) : Disjoint (univ.image fun i : Fin m => (Pi.single i (1 : ℤ) : Fin m → ℤ)) (univ.image fun i : Fin m => -(Pi.single i (1 : ℤ) : Fin m → ℤ)) := by
  rw [Finset.disjoint_left]
  rintro x hx hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, h⟩ := Finset.mem_image.1 hy
  have := congrFun h i
  by_cases c : i = j
  · subst c; simp at this
  · simp [c] at this

theorem axes_sum (m : ℕ) (f : (Fin m → ℤ) → ℝ) : ∑ s ∈ axes m, f s = ∑ i, f (Pi.single i 1) + ∑ i, f (-Pi.single i 1) := by
  rw [axes, Finset.sum_union (axes_disjoint m), Finset.sum_image fun i _ j _ h => single_inj m h, Finset.sum_image fun i _ j _ h => single_inj m (neg_injective h)]

theorem axes_even (m : ℕ) : EvenSteps (asReal m) (axes m) 2 := fun x => by
  have a : ∀ i : Fin m, dot (asReal m (Pi.single i 1)) x = x i := fun i => by simp [dot, asReal, Pi.single_apply]
  have b : ∀ i : Fin m, dot (asReal m (-Pi.single i 1)) x = -x i := fun i => by rw [map_neg, dot_neg_left, a]
  rw [axes_sum]
  simp only [a, b, neg_sq]
  simp only [dot, ← sq]; ring

theorem axes_card (m : ℕ) : ((axes m).card : ℝ) = 2 * m := by
  have h := axes_sum m fun _ => 1
  simp at h; rw [h]; ring

theorem axes_neg (m : ℕ) : ∀ s ∈ axes m, -s ∈ axes m := by
  intro s hs
  rcases Finset.mem_union.1 hs with h | h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hi, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, hi, by simp⟩)

/-- **The cubic crystal in every dimension from three on.** -/
theorem cubic {m : ℕ} (hm : 3 ≤ m) : ∃ Vc : ℝ, 0 < Vc ∧ Vc < 2 * m ∧ (∀ V, (∃ E, 2 * (m : ℝ) < E ∧ Bound (axes m) V E) ↔ Vc < V) ∧ ∀ V, Vc < V → ∃! E, 2 * (m : ℝ) < E ∧ Bound (axes m) V E := by
  have h := even_crystal hm two_pos (axes_neg m) (axes_even m)
  rw [axes_card] at h
  exact ⟨strength (axes m), h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end RH.NightSpace.EvenCrystal

#print axioms RH.NightSpace.EvenCrystal.pair_bound
#print axioms RH.NightSpace.EvenCrystal.total_bound
#print axioms RH.NightSpace.EvenCrystal.size_eq
#print axioms RH.NightSpace.EvenCrystal.falls
#print axioms RH.NightSpace.EvenCrystal.even_crystal
#print axioms RH.NightSpace.EvenCrystal.axes_even
#print axioms RH.NightSpace.EvenCrystal.cubic
