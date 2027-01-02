import Vendor.Whole.Dec31.ThesisCh8.Su3Stab
import Vendor.Whole.Dec31.ThesisCh8.F4G2
import Vendor.Whole.Jan01.WhichColour.Exchange

/-!
# Where the octonions' `SU(3)` is in `E₈`

**In plain words.** The octonions have fourteen directions of symmetry, and the eight that hold one unit still are an `su(3)` (`RH.ThesisCh8.Sept.finrank_der`, `stab_eq_su3`). `E₈`, looked at along the torus of `F₄ × G₂`, shows twelve roots of a `G₂` (`RH.ThesisCh8.Sept.phiG`, `branching`). Here the two are the same root system, and the `su(3)` gets its place among the four `SU(3)`s of `E₈`.

* `tor a b`: the derivations of the octonions that turn the three planes `{e₁, e₆}`, `{e₂, e₅}`, `{e₃, e₄}` at the rates `a`, `b`, `−a − b` and hold `e₇` still (`tor_mem`, `tor_turns`).
* **`octonion_weights`**: under them the six units beside `e₇` move at the rates of the six short roots of `E₈`'s `G₂`: the `7` of `branching` is the seven imaginary units.
* **`octonion_roots`**: for every root `α` of `E₈`'s `G₂` there is a pair of derivations of the octonions that they turn into each other at the rate of `α`; for a long root the pair holds `e₇` still, so it is in the `su(3)`. **`all_of_them`**: the two of the torus and the six pairs are independent, fourteen in all, so there are no other rates.
* **`long_is_family`**: the long roots are the roots of the `SU(3)` at the places 0, 1, 2 of `E₈`, the one that commutes with `E₆`. With the charge of `RH.FourColours` that is the `SU(3)` of the three families. The other three `SU(3)`s are at right angles to this `G₂` (`others_zero`).
* **`branching_either`**: after the exchange of family and colour (`RH.WhichColour.exchange`) `E₈` splits under `F₄ × G₂` in just the same way, and then the long roots are the colour's (**`long_is_colour`**).

**What it teaches.** The `SU(3)` that holds one octonion unit still is, in `E₈`, one of two places that `E₈` itself cannot tell apart: the families' and the colour's. To call it the colour is to choose the second, and what makes the choice mean something is the electric charge (`RH.WhichColour.charge_tells`).

**What is not here.** That `F₄ × G₂` is a subgroup of `E₈`: this is the torus and its weights, as in `branching`. That the octonions' multiplication comes from `E₈`'s bracket (the construction of Tits). That nature made the choice.

**Triviality check.** That `Der 𝕆` has the root system `G₂` is classical. What is used here is the tree's own multiplication table and the tree's own projection of the 240 roots, and that they agree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WhichColour

open Matrix RH.ThesisCh8.Sept RH.FourColours

/-- The turn of the three planes at the rates `a`, `b`, `−a − b`. -/
def tor (a b : ℚ) : Matrix (Fin 8) (Fin 8) ℚ := a • derB 4 - b • derB 7

/-- They are derivations of the octonions that hold `e₇` still. -/
theorem tor_mem (a b : ℚ) : tor a b ∈ stab := by
  have m : ∀ k : Fin 14, (k : ℕ) < 8 → derB k ∈ stab := fun k hk => ⟨derB_mem k, by funext r; exact derB_stab k hk r⟩
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (m 4 (by decide))) (Submodule.smul_mem _ _ (m 7 (by decide)))

/-- **Three planes at three rates**: on `e₁, e₆` it is `a` times the multiplication by `e₇`, on `e₂, e₅` it is `b` times, on `e₃, e₄` it is `−a − b` times, and it is zero on `1` and `e₇`. -/
theorem tor_turns (a b : ℚ) : tor a b *ᵥ bv 0 = 0 ∧ tor a b *ᵥ bv 7 = 0 ∧ tor a b *ᵥ bv 1 = a • omulV (bv 7) (bv 1) ∧ tor a b *ᵥ bv 6 = a • omulV (bv 7) (bv 6) ∧
    tor a b *ᵥ bv 2 = b • omulV (bv 7) (bv 2) ∧ tor a b *ᵥ bv 5 = b • omulV (bv 7) (bv 5) ∧ tor a b *ᵥ bv 3 = (-a - b) • omulV (bv 7) (bv 3) ∧ tor a b *ᵥ bv 4 = (-a - b) • omulV (bv 7) (bv 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · funext r
      fin_cases r <;> simp [tor, derB, derBZ, bv, omulV, toV, ofV, RH.Connect.Octavians.Oct.mul, mulVec, dotProduct] <;> ring

/-- The rate at which a root of `E₈`'s `G₂` turns under `tor a b`. -/
def rate (α : Fin 8 → ℤ) (a b : ℚ) : ℚ := (α 0 * a + α 1 * b + α 2 * (-a - b)) / 6

/-! ## The seven -/

theorem shortG_cases {α : Fin 8 → ℤ} (h : α ∈ shortG) : α = ![4, -2, -2, 0, 0, 0, 0, 0] ∨ α = -![4, -2, -2, 0, 0, 0, 0, 0] ∨ α = ![-2, 4, -2, 0, 0, 0, 0, 0] ∨ α = -![-2, 4, -2, 0, 0, 0, 0, 0] ∨
    α = ![-2, -2, 4, 0, 0, 0, 0, 0] ∨ α = -![-2, -2, 4, 0, 0, 0, 0, 0] := by
  have k : ∀ β ∈ shortG, β = ![4, -2, -2, 0, 0, 0, 0, 0] ∨ β = -![4, -2, -2, 0, 0, 0, 0, 0] ∨ β = ![-2, 4, -2, 0, 0, 0, 0, 0] ∨ β = -![-2, 4, -2, 0, 0, 0, 0, 0] ∨
      β = ![-2, -2, 4, 0, 0, 0, 0, 0] ∨ β = -![-2, -2, 4, 0, 0, 0, 0, 0] := by decide
  exact k α h

theorem rate_neg (α : Fin 8 → ℤ) (a b : ℚ) : rate (-α) a b = -rate α a b := by simp only [rate, Pi.neg_apply]; push_cast; ring

/-- A pair that turns at the rate of `α` turns, the other way round, at the rate of `−α`. -/
theorem pair_neg {M : Type*} [AddCommGroup M] [Module ℚ M] {f : ℚ → ℚ → M → M} {α : Fin 8 → ℤ} {u v : M} (h : ∀ a b, f a b u = rate α a b • v ∧ f a b v = -(rate α a b • u)) (a b : ℚ) :
    f a b v = rate (-α) a b • u ∧ f a b u = -(rate (-α) a b • v) := by
  rw [rate_neg, neg_smul, neg_smul, neg_neg]; exact ⟨(h a b).2, (h a b).1⟩

theorem bv_ne (i : Fin 8) : bv i ≠ 0 := fun h => by simpa [bv] using congrFun h i

/-- **The seven imaginary units are `E₈`'s seven**: for every short root of `E₈`'s `G₂` there is a pair of imaginary octonions turned into each other at its rate; the seventh, `e₇`, stands still (`tor_turns`). -/
theorem octonion_weights {α : Fin 8 → ℤ} (h : α ∈ shortG) : ∃ u v : Fin 8 → ℚ, u 0 = 0 ∧ v 0 = 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ ∀ a b, tor a b *ᵥ u = rate α a b • v ∧ tor a b *ᵥ v = -(rate α a b • u) := by
  have p1 : ∀ a b, tor a b *ᵥ bv 1 = rate ![4, -2, -2, 0, 0, 0, 0, 0] a b • (-bv 6) ∧ tor a b *ᵥ (-bv 6) = -(rate ![4, -2, -2, 0, 0, 0, 0, 0] a b • bv 1) := fun a b => by
    constructor <;> (funext r; fin_cases r <;> simp [tor, derB, derBZ, bv, rate, mulVec, dotProduct] <;> ring)
  have p2 : ∀ a b, tor a b *ᵥ bv 2 = rate ![-2, 4, -2, 0, 0, 0, 0, 0] a b • bv 5 ∧ tor a b *ᵥ bv 5 = -(rate ![-2, 4, -2, 0, 0, 0, 0, 0] a b • bv 2) := fun a b => by
    constructor <;> (funext r; fin_cases r <;> simp [tor, derB, derBZ, bv, rate, mulVec, dotProduct] <;> ring)
  have p3 : ∀ a b, tor a b *ᵥ bv 3 = rate ![-2, -2, 4, 0, 0, 0, 0, 0] a b • bv 4 ∧ tor a b *ᵥ bv 4 = -(rate ![-2, -2, 4, 0, 0, 0, 0, 0] a b • bv 3) := fun a b => by
    constructor <;> (funext r; fin_cases r <;> simp [tor, derB, derBZ, bv, rate, mulVec, dotProduct] <;> ring)
  have z : ∀ i : Fin 8, i ≠ 0 → bv i 0 = 0 := fun i hi => by simp [bv, Ne.symm hi]
  have z6 : (-bv 6) 0 = 0 := by simp [bv]
  have n6 : -bv 6 ≠ 0 := neg_ne_zero.2 (bv_ne 6)
  rcases shortG_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, z 1 (by decide), z6, bv_ne 1, n6, p1⟩
  · exact ⟨_, _, z6, z 1 (by decide), n6, bv_ne 1, pair_neg (f := fun a b u => tor a b *ᵥ u) p1⟩
  · exact ⟨_, _, z 2 (by decide), z 5 (by decide), bv_ne 2, bv_ne 5, p2⟩
  · exact ⟨_, _, z 5 (by decide), z 2 (by decide), bv_ne 5, bv_ne 2, pair_neg (f := fun a b u => tor a b *ᵥ u) p2⟩
  · exact ⟨_, _, z 3 (by decide), z 4 (by decide), bv_ne 3, bv_ne 4, p3⟩
  · exact ⟨_, _, z 4 (by decide), z 3 (by decide), bv_ne 4, bv_ne 3, pair_neg (f := fun a b u => tor a b *ᵥ u) p3⟩

/-! ## The fourteen -/

/-- Six roots, one of each pair `±α`: three long and three short. -/
def pos : Fin 6 → Fin 8 → ℤ := ![![6, -6, 0, 0, 0, 0, 0, 0], ![0, 6, -6, 0, 0, 0, 0, 0], ![6, 0, -6, 0, 0, 0, 0, 0], ![4, -2, -2, 0, 0, 0, 0, 0], ![-2, 4, -2, 0, 0, 0, 0, 0], ![-2, -2, 4, 0, 0, 0, 0, 0]]

theorem phiG_cases {α : Fin 8 → ℤ} (h : α ∈ phiG) : ∃ k, (α = pos k ∨ α = -pos k) ∧ (α ∈ shortG ↔ 3 ≤ (k : ℕ)) := by
  have c : ∀ β ∈ phiG, ∃ k, (β = pos k ∨ β = -pos k) ∧ (β ∈ shortG ↔ 3 ≤ (k : ℕ)) := by decide
  exact c α h

/-- The first and the second derivation of each pair, over the integers. -/
def firstZ : Fin 6 → Matrix (Fin 8) (Fin 8) ℤ := ![derBZ 0, derBZ 5, derBZ 1, 2 • derBZ 8 - derBZ 6, derBZ 2 + 2 • derBZ 9, 2 • derBZ 10 - derBZ 3]
def secondZ : Fin 6 → Matrix (Fin 8) (Fin 8) ℤ := ![-derBZ 3, -derBZ 6, -derBZ 2, -derBZ 5 - 2 • derBZ 13, derBZ 1 + 2 • derBZ 12, 2 • derBZ 11 - derBZ 0]

/-- The rates of the two generators. -/
def r0 (k : Fin 6) : ℤ := ![1, 1, 2, 1, 0, -1] k
def r1 (k : Fin 6) : ℤ := ![-1, 2, 1, 0, 1, -1] k

set_option maxRecDepth 100000 in
theorem turnZ : ∀ k, derBZ 4 * firstZ k - firstZ k * derBZ 4 = r0 k • secondZ k ∧ derBZ 4 * secondZ k - secondZ k * derBZ 4 = -r0 k • firstZ k ∧
    derBZ 7 * firstZ k - firstZ k * derBZ 7 = -r1 k • secondZ k ∧ derBZ 7 * secondZ k - secondZ k * derBZ 7 = r1 k • firstZ k := by decide +kernel

/-- The same over the rationals. -/
def toQ (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℚ := M.map (Int.cast : ℤ → ℚ)

theorem toQ_mul (M N : Matrix (Fin 8) (Fin 8) ℤ) : toQ (M * N) = toQ M * toQ N := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem toQ_sub (M N : Matrix (Fin 8) (Fin 8) ℤ) : toQ (M - N) = toQ M - toQ N := by ext i j; simp [toQ]
theorem toQ_add (M N : Matrix (Fin 8) (Fin 8) ℤ) : toQ (M + N) = toQ M + toQ N := by ext i j; simp [toQ]
theorem toQ_neg (M : Matrix (Fin 8) (Fin 8) ℤ) : toQ (-M) = -toQ M := by ext i j; simp [toQ]
theorem toQ_smul (n : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) : toQ (n • M) = (n : ℚ) • toQ M := by
  ext i j; simp only [toQ, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
theorem toQ_two (M : Matrix (Fin 8) (Fin 8) ℤ) : toQ (2 • M) = (2 : ℚ) • toQ M := by rw [two_smul, toQ_add, two_smul]
theorem toQ_der (k : Fin 14) : toQ (derBZ k) = derB k := rfl

def first (k : Fin 6) := toQ (firstZ k)
def second (k : Fin 6) := toQ (secondZ k)

theorem rate_pos (k : Fin 6) (a b : ℚ) : rate (pos k) a b = a * r0 k + b * r1 k := by
  fin_cases k <;> simp [rate, pos, r0, r1] <;> ring

/-- **Each pair turns at the rate of its root.** -/
theorem pair_turns (k : Fin 6) (a b : ℚ) : tor a b * first k - first k * tor a b = rate (pos k) a b • second k ∧ tor a b * second k - second k * tor a b = -(rate (pos k) a b • first k) := by
  obtain ⟨h1, h2, h3, h4⟩ := turnZ k
  have e1 := congrArg toQ h1; have e2 := congrArg toQ h2; have e3 := congrArg toQ h3; have e4 := congrArg toQ h4
  simp only [toQ_sub, toQ_mul, toQ_smul, toQ_der, Int.cast_neg] at e1 e2 e3 e4
  have split : ∀ X : Matrix (Fin 8) (Fin 8) ℚ, tor a b * X - X * tor a b = a • (derB 4 * X - X * derB 4) - b • (derB 7 * X - X * derB 7) := fun X => by
    simp only [tor, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
  rw [split, split, rate_pos]
  constructor
  · rw [show first k = toQ (firstZ k) from rfl, e1, e3, show toQ (secondZ k) = second k from rfl]; module
  · rw [show second k = toQ (secondZ k) from rfl, e2, e4, show toQ (firstZ k) = first k from rfl]; module

theorem pair_mem (k : Fin 6) : first k ∈ der ∧ second k ∈ der := by
  have m := derB_mem
  have s : ∀ (c : ℚ) k, c • derB k ∈ der := fun c k => Submodule.smul_mem _ c (m k)
  fin_cases k <;> simp only [first, second, firstZ, secondZ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, toQ_sub, toQ_add, toQ_neg, toQ_two, toQ_der]
  · exact ⟨m 0, Submodule.neg_mem _ (m 3)⟩
  · exact ⟨m 5, Submodule.neg_mem _ (m 6)⟩
  · exact ⟨m 1, Submodule.neg_mem _ (m 2)⟩
  · exact ⟨Submodule.sub_mem _ (s 2 8) (m 6), Submodule.sub_mem _ (Submodule.neg_mem _ (m 5)) (s 2 13)⟩
  · exact ⟨Submodule.add_mem _ (m 2) (s 2 9), Submodule.add_mem _ (m 1) (s 2 12)⟩
  · exact ⟨Submodule.sub_mem _ (s 2 10) (m 3), Submodule.sub_mem _ (s 2 11) (m 0)⟩

/-- The pairs of the long roots hold `e₇` still. -/
theorem long_mem (k : Fin 6) (hk : (k : ℕ) < 3) : first k ∈ stab ∧ second k ∈ stab := by
  have m : ∀ k : Fin 14, (k : ℕ) < 8 → derB k ∈ stab := fun k hk => ⟨derB_mem k, by funext r; exact derB_stab k hk r⟩
  fin_cases k <;> simp only [first, second, firstZ, secondZ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, toQ_neg, toQ_der]
  · exact ⟨m 0 (by decide), Submodule.neg_mem _ (m 3 (by decide))⟩
  · exact ⟨m 5 (by decide), Submodule.neg_mem _ (m 6 (by decide))⟩
  · exact ⟨m 1 (by decide), Submodule.neg_mem _ (m 2 (by decide))⟩
  all_goals exact absurd hk (by decide)

/-- The fourteen: the two of the torus, then the six pairs. -/
def fourteenZ : Fin 14 → Matrix (Fin 8) (Fin 8) ℤ := ![derBZ 4, derBZ 7, firstZ 0, firstZ 1, firstZ 2, firstZ 3, firstZ 4, firstZ 5, secondZ 0, secondZ 1, secondZ 2, secondZ 3, secondZ 4, secondZ 5]

/-- Twice the dual coordinates: which coordinates of a derivation give back the number in front of each of the fourteen. -/
def dualZ : Matrix (Fin 14) (Fin 14) ℤ := fun l c => ![
  ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1], ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -2, 0, -1, 0, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]] l c

set_option maxRecDepth 100000 in
theorem dual_ok : ∀ l k, ∑ c, dualZ l c * fourteenZ k (coordIx c).1 (coordIx c).2 = if l = k then 2 else 0 := by decide +kernel

/-- **There are no others**: the two of the torus and the six pairs are independent, and the derivations of the octonions have dimension fourteen (`finrank_der`). -/
theorem all_of_them : LinearIndependent ℚ (fun k => toQ (fourteenZ k)) ∧ Module.finrank ℚ der = Fintype.card (Fin 14) := by
  refine ⟨?_, finrank_der⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have h : ∑ c, (dualZ l c : ℚ) * (∑ k, g k • toQ (fourteenZ k)) (coordIx c).1 (coordIx c).2 = 2 * g l := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ c, (dualZ l c : ℚ) * (g k * toQ (fourteenZ k) (coordIx c).1 (coordIx c).2) = g k * if l = k then 2 else 0 := fun k => by
      have d := congrArg (Int.cast : ℤ → ℚ) (dual_ok l k)
      push_cast at d
      rw [← d, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by simp only [toQ, Matrix.map_apply]; ring
    simp only [e]
    rw [Finset.sum_eq_single l (fun k _ hk => by rw [if_neg (Ne.symm hk), mul_zero]) (by simp)]
    rw [if_pos rfl]; ring
  rw [hg] at h
  simp at h
  exact h

theorem pair_ne (k : Fin 6) : first k ≠ 0 ∧ second k ≠ 0 := by
  have z : ∀ M : Matrix (Fin 8) (Fin 8) ℤ, toQ M = 0 → M = 0 := fun M h => by
    ext i j; have := congrFun (congrFun h i) j; simpa [toQ] using this
  have n : ∀ k, firstZ k ≠ 0 ∧ secondZ k ≠ 0 := by decide +kernel
  exact ⟨fun h => (n k).1 (z _ h), fun h => (n k).2 (z _ h)⟩

/-- **The symmetries of the octonions are `E₈`'s `G₂`**: for every one of its twelve roots a pair of derivations that the torus turns into each other at the rate of that root; for the six long ones both hold `e₇` still, so they are in the octonions' `su(3)` (`stab_eq_su3`). -/
theorem octonion_roots {α : Fin 8 → ℤ} (h : α ∈ phiG) : ∃ A B : Matrix (Fin 8) (Fin 8) ℚ, A ∈ der ∧ B ∈ der ∧ A ≠ 0 ∧ B ≠ 0 ∧ (α ∉ shortG → A ∈ su3Q ∧ B ∈ su3Q) ∧
    ∀ a b, tor a b * A - A * tor a b = rate α a b • B ∧ tor a b * B - B * tor a b = -(rate α a b • A) := by
  obtain ⟨k, hk, hs⟩ := phiG_cases h
  have st : α ∉ shortG → first k ∈ su3Q ∧ second k ∈ su3Q := fun n => by
    rw [← stab_eq_su3]; exact long_mem k (not_le.1 fun c => n (hs.2 c))
  rcases hk with rfl | rfl
  · exact ⟨_, _, (pair_mem k).1, (pair_mem k).2, (pair_ne k).1, (pair_ne k).2, st, pair_turns k⟩
  · exact ⟨_, _, (pair_mem k).2, (pair_mem k).1, (pair_ne k).2, (pair_ne k).1, fun n => (st n).symm, pair_neg (f := fun a b X => tor a b * X - X * tor a b) (pair_turns k)⟩

/-! ## The place in `E₈` -/

/-- **The long roots are those of the `SU(3)` at the places 0, 1, 2**, three times as long; with the charge of `RH.FourColours` it is the one of the families. -/
theorem long_is_family {x : Fin 8 → ℤ} (h : x ∈ RH.ThesisCh8.colourA2) : projG x = 3 • x := by
  obtain ⟨-, h3, h4, h5, h6, h7, hs⟩ := Finset.mem_filter.1 h
  funext i
  fin_cases i <;> simp [projG, projGm, mulVec, dotProduct, Fin.sum_univ_eight, h3, h4, h5, h6, h7] <;> linarith

theorem family_in_phiG : ∀ a : Fin 2, 3 • placeRoot 0 a ∈ phiG ∧ 3 • placeRoot 0 a ∉ shortG ∧ projG (placeRoot 0 a) = 3 • placeRoot 0 a := by
  intro a
  refine ⟨?_, ?_, long_is_family (placeRoot_split.1 a)⟩ <;> (fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, placeRoot_eq.1.1, placeRoot_eq.1.2] <;> decide)

/-- The other three `SU(3)`s, colour, left and right, are at right angles to this `G₂`. -/
theorem others_zero (i : Fin 4) (a : Fin 2) (h : i ≠ 0) : projG (placeRoot i a) = 0 := by
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 (placeRoot_split.2 i a h)).2
  funext j
  fin_cases j <;> simp [projG, projGm, mulVec, dotProduct, Fin.sum_univ_eight, h1, h2] <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem list_exchange : (e8List.map exchange).Perm e8List := by decide +kernel

/-- **`E₈` splits in the same way after the exchange**: the same `(52, 1) ⊕ (1, 14) ⊕ (26, 7)`. -/
theorem branching_either : ((e8List.map fun x => (projF (exchange x), projG (exchange x))) ++ List.replicate 8 (zero8, zero8)).Perm weights248 := by
  have h := (list_exchange.map fun x => (projF x, projG x)).append_right (List.replicate 8 (zero8, zero8))
  rw [List.map_map] at h
  exact h.trans branching.1

/-- **And then its long roots are the colour's.** -/
theorem long_is_colour (a : Fin 2) : projG (exchange (placeRoot 1 a)) = 3 • placeRoot 0 a ∧ projG (exchange (placeRoot 0 a)) = 0 := by
  rw [(exchange_frame a).2.1, (exchange_frame a).1]
  exact ⟨(family_in_phiG a).2.2, others_zero 1 a (by decide)⟩

end RH.WhichColour

end
