import Vendor.Whole.Dec31.ThesisCh4.RootGraph
import Vendor.Whole.Dec23.FltInputs.Applied
import Mathlib.Algebra.QuaternionBasis

/-!
# A supersingular curve of the network at 167 acts on the lattice of matter's roots

Tom, 2027-01-02: "please go for it", of a link between the network at 167 and the roots of `E₈`.

**What the tree had**, used by name, and not joined. The curve `y² = x³ − x` is supersingular at every prime `p ≡ 3 (mod 4)`, so it is one of the fifteen places of the network at 167; its endomorphism ring has the quarter turn `ι` and Frobenius `π` with `ι² = −1`, `π² = −p`, `πι = −ιπ` (`RH.FltInputs.OggShtuka.schwarzschild_quaternion_algClosed`). The roots that the equation for `α` uses are `e8RootsDbl`, the 240 shortest vectors of `E₈` in doubled coordinates (`RH.CuspDressing.chance_240`).

**The action.** `E₈` is a lattice of octonions, and to multiply from the left by an octonion unit is a signed exchange of the eight coordinates that keeps the lattice (`unit 1, …, unit 7`). Two different units anticommute. So one of them is a quarter turn, and a sum of the others, with whole coefficients, is a Frobenius.

* **`turn_sq`**, `turn_roots`: `turn` is `ι` on `E₈`: its square is `−1`, and it carries the 240 roots to the 240 roots.
* **`frob_sq`**, **`frob_turn`**: `frob` is `π` on `E₈`: `π² = −p` and `πι = −ιπ`, for `p = (2a+1)² + (2b+1)² + (2c+1)² + 4 (x² + y² + z²)`.
* `half_add_half`: `(1 + π)/2` keeps the lattice too, so what acts is the order with the basis `1, ι, (1 + π)/2, ι(1 + π)/2`, and not only the one with `1, ι, π, ιπ`.
* **`order_on_roots`**: so `ℤ⟨ι, π⟩`, the quaternions `x + yι + zπ + wιπ` with whole coefficients, acts on `E₈`, and no quaternion but `0` acts as `0`.
* **`curve_and_roots`**: at 167 the same ring acts on the points of the curve over the closure of the field with 167 elements, by its quarter turn and its Frobenius, and on `E₈`.

**What it is not.** It does not say why matter goes by the roots, and it does not give the step `B₂(167)` on them. It does not single out 167: the same is so at every `p` of the form above. It is about one of the fifteen curves. And which elements of `E₈` are taken for `ι` and `π` is a choice.

**Triviality check.** That a definite quaternion order acts on `E₈` is known. New is the join of the two objects of the equation for `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CuspDressing.CurveOnRoots

open RH.Thesis.PackingE8 RH.ThesisCh4.RootGraph
open scoped Quaternion

/-- `E₈` in doubled coordinates: all eight of one parity, with a sum that 4 divides. -/
def E8 : AddSubgroup (Fin 8 → ℤ) where
  carrier := {v | InE8 v}
  add_mem' := by
    rintro u v ⟨hu, su⟩ ⟨hv, sv⟩
    refine ⟨fun i => ?_, ?_⟩
    · have := hu i; have := hv i; simp only [Pi.add_apply]; omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  neg_mem' := by
    rintro v ⟨hv, sv⟩
    refine ⟨fun i => ?_, ?_⟩
    · have := hv i; simp only [Pi.neg_apply]; omega
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega

/-- What `v ∈ E₈` says, coordinate by coordinate. -/
theorem mem_iff (v : Fin 8 → ℤ) : InE8 v ↔ (v 1 % 2 = v 0 % 2 ∧ v 2 % 2 = v 0 % 2 ∧ v 3 % 2 = v 0 % 2 ∧ v 4 % 2 = v 0 % 2 ∧ v 5 % 2 = v 0 % 2 ∧ v 6 % 2 = v 0 % 2 ∧ v 7 % 2 = v 0 % 2) ∧
    (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7) % 4 = 0 := by
  constructor
  · rintro ⟨h, s⟩
    rw [Fin.sum_univ_eight] at s
    have a := fun i => h i
    have h1 := a 1; have h2 := a 2; have h3 := a 3; have h4 := a 4; have h5 := a 5; have h6 := a 6; have h7 := a 7
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, s⟩
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> first | rfl | (simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; omega)
    · rw [Fin.sum_univ_eight]; omega

/-- A map of the lattice to itself, from its formula. -/
def act (F : (Fin 8 → ℤ) → Fin 8 → ℤ) (keep : ∀ v, InE8 v → InE8 (F v)) (add : ∀ u v, InE8 u → InE8 v → F (u + v) = F u + F v) : AddMonoid.End E8 :=
  AddMonoidHom.mk' (fun v => ⟨F v.1, keep v.1 v.2⟩) fun u v => Subtype.ext (add u.1 v.1 u.2 v.2)

/-! ## The units -/

/-- To multiply from the left by the seven units of the octonions. -/
def g1 (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 1, v 0, -v 3, v 2, -v 5, v 4, v 7, -v 6]
def g2 (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 2, v 3, v 0, -v 1, -v 6, -v 7, v 4, v 5]
def g3 (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 3, -v 2, v 1, v 0, -v 7, v 6, -v 5, v 4]
def g4 (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 4, v 5, v 6, v 7, v 0, -v 1, -v 2, -v 3]
def g5 (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 5, -v 4, v 7, -v 6, v 1, v 0, v 3, -v 2]
def g6 (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 6, -v 7, -v 4, v 5, v 2, -v 3, v 0, v 1]
def g7 (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 7, v 6, -v 5, -v 4, v 3, v 2, -v 1, v 0]

/-- Half of `1` and the first three units together. -/
def h0 (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![(v 0 - v 1 - v 2 - v 3) / 2, (v 1 + v 0 + v 3 - v 2) / 2, (v 2 - v 3 + v 0 + v 1) / 2, (v 3 + v 2 - v 1 + v 0) / 2,
    (v 4 - v 5 - v 6 - v 7) / 2, (v 5 + v 4 - v 7 + v 6) / 2, (v 6 + v 7 + v 4 - v 5) / 2, (v 7 - v 6 + v 5 + v 4) / 2]

local macro "keeps" d:ident : tactic =>
  `(tactic| (intro v hv; rw [mem_iff] at hv ⊢; obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, s⟩ := hv; simp [$d:ident]; omega))
local macro "adds" d:ident : tactic =>
  `(tactic| (intro u v _ _; funext i; fin_cases i <;> simp [$d:ident] <;> ring))

def u1 : AddMonoid.End E8 := act g1 (by keeps g1) (by adds g1)
def u2 : AddMonoid.End E8 := act g2 (by keeps g2) (by adds g2)
def u3 : AddMonoid.End E8 := act g3 (by keeps g3) (by adds g3)
def u5 : AddMonoid.End E8 := act g5 (by keeps g5) (by adds g5)
def u6 : AddMonoid.End E8 := act g6 (by keeps g6) (by adds g6)
def u7 : AddMonoid.End E8 := act g7 (by keeps g7) (by adds g7)

/-- **The quarter turn on `E₈`.** -/
def turn : AddMonoid.End E8 := act g4 (by keeps g4) (by adds g4)

theorem h0_keeps (v : Fin 8 → ℤ) (hv : InE8 v) : InE8 (h0 v) := by
  rw [mem_iff] at hv
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, s⟩ := hv
  have half : ∀ j, v j % 2 = v 0 % 2 → ∃ k, v j = v 0 + 2 * k := fun j h => ⟨(v j - v 0) / 2, by omega⟩
  obtain ⟨k1, e1⟩ := half 1 h1; obtain ⟨k2, e2⟩ := half 2 h2; obtain ⟨k3, e3⟩ := half 3 h3; obtain ⟨k4, e4⟩ := half 4 h4
  obtain ⟨k5, e5⟩ := half 5 h5; obtain ⟨k6, e6⟩ := half 6 h6; obtain ⟨k7, e7⟩ := half 7 h7
  clear half h1 h2 h3 h4 h5 h6 h7
  have q : h0 v = ![-v 0 - k1 - k2 - k3, v 0 + k1 + k3 - k2, v 0 + k2 - k3 + k1, v 0 + k3 + k2 - k1,
      -v 0 + k4 - k5 - k6 - k7, v 0 + k5 + k4 - k7 + k6, v 0 + k6 + k7 + k4 - k5, v 0 + k7 - k6 + k5 + k4] := by
    funext i
    fin_cases i <;> simp [h0] <;> omega
  rw [q, mem_iff]
  rw [e1, e2, e3, e4, e5, e6, e7] at s
  simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

theorem two_h0 {v : Fin 8 → ℤ} (hv : InE8 v) (i : Fin 8) : 2 * h0 v i = v i + g1 v i + g2 v i + g3 v i := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, -⟩ := (mem_iff v).1 hv
  fin_cases i <;> simp [h0, g1, g2, g3] <;> omega

theorem h0_add (u v : Fin 8 → ℤ) (hu : InE8 u) (hv : InE8 v) : h0 (u + v) = h0 u + h0 v := by
  funext i
  have a := two_h0 hu i
  have b := two_h0 hv i
  have c := two_h0 (E8.add_mem hu hv) i
  have d1 : g1 (u + v) i = g1 u i + g1 v i := by fin_cases i <;> simp [g1] <;> ring
  have d2 : g2 (u + v) i = g2 u i + g2 v i := by fin_cases i <;> simp [g2] <;> ring
  have d3 : g3 (u + v) i = g3 u i + g3 v i := by fin_cases i <;> simp [g3] <;> ring
  rw [d1, d2, d3] at c
  simp only [Pi.add_apply] at c ⊢
  linarith

/-- Half of `1` and three units. -/
def base : AddMonoid.End E8 := act h0 h0_keeps h0_add

/-- **`(1 + π)/2` on `E₈`.** -/
def half (a b c x y z : ℤ) : AddMonoid.End E8 := base + a • u1 + b • u2 + c • u3 + x • u5 + y • u6 + z • u7

/-- **Frobenius on `E₈`.** -/
def frob (a b c x y z : ℤ) : AddMonoid.End E8 := half a b c x y z + half a b c x y z - 1

theorem half_add_half (a b c x y z : ℤ) : half a b c x y z + half a b c x y z = 1 + frob a b c x y z := by rw [frob]; abel

theorem turn_apply (v : E8) : (turn v).1 = g4 v.1 := rfl

theorem frob_apply (a b c x y z : ℤ) (v : E8) (i : Fin 8) : (frob a b c x y z v).1 i =
    (2 * a + 1) * g1 v.1 i + (2 * b + 1) * g2 v.1 i + (2 * c + 1) * g3 v.1 i + 2 * x * g5 v.1 i + 2 * y * g6 v.1 i + 2 * z * g7 v.1 i := by
  have e : (frob a b c x y z v).1 i = 2 * (h0 v.1 i + a * g1 v.1 i + b * g2 v.1 i + c * g3 v.1 i + x * g5 v.1 i + y * g6 v.1 i + z * g7 v.1 i) - v.1 i := by
    have : (frob a b c x y z v).1 i = (h0 v.1 i + a * g1 v.1 i + b * g2 v.1 i + c * g3 v.1 i + x * g5 v.1 i + y * g6 v.1 i + z * g7 v.1 i) +
        (h0 v.1 i + a * g1 v.1 i + b * g2 v.1 i + c * g3 v.1 i + x * g5 v.1 i + y * g6 v.1 i + z * g7 v.1 i) - v.1 i := rfl
    rw [this]; ring
  have t := two_h0 v.2 i
  rw [e]; linear_combination t

/-! ## The relations of the curve -/

/-- **`ι² = −1`.** -/
theorem turn_sq : turn * turn = -1 := by
  refine AddMonoidHom.ext fun v => Subtype.ext (funext fun i => ?_)
  show g4 (g4 v.1) i = -v.1 i
  fin_cases i <;> simp [g4]

/-- **`π² = −p`.** -/
theorem frob_sq (a b c x y z : ℤ) :
    frob a b c x y z * frob a b c x y z = -((2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2 + 4 * (x ^ 2 + y ^ 2 + z ^ 2)) • (1 : AddMonoid.End E8) := by
  refine AddMonoidHom.ext fun v => Subtype.ext (funext fun i => ?_)
  show (frob a b c x y z (frob a b c x y z v)).1 i = -((2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2 + 4 * (x ^ 2 + y ^ 2 + z ^ 2)) * v.1 i
  rw [frob_apply]
  fin_cases i <;> simp only [g1, g2, g3, g5, g6, g7, frob_apply] <;> simp <;> ring

/-- **`πι = −ιπ`.** -/
theorem frob_turn (a b c x y z : ℤ) : frob a b c x y z * turn = -(turn * frob a b c x y z) := by
  refine AddMonoidHom.ext fun v => Subtype.ext (funext fun i => ?_)
  show (frob a b c x y z (turn v)).1 i = -g4 (frob a b c x y z v).1 i
  rw [frob_apply, turn_apply]
  fin_cases i <;> simp only [g1, g2, g3, g4, g5, g6, g7, frob_apply] <;> simp <;> ring

/-- **The quarter turn carries the 240 roots to the 240 roots**, and none to itself. -/
theorem turn_roots {v : Fin 8 → ℤ} (hv : v ∈ e8RootsDbl) : g4 v ∈ e8RootsDbl ∧ g4 v ≠ v := by
  obtain ⟨hi, hn⟩ := mem_R.1 hv
  refine ⟨mem_R.2 ⟨(turn ⟨v, hi⟩).2, ?_⟩, fun h => ?_⟩
  · rw [← hn, Fin.sum_univ_eight, Fin.sum_univ_eight]; simp [g4]; ring
  · have z : ∀ i, v i = 0 := fun i => by
      have a := congrFun (congrArg g4 h) i
      have b := congrFun h i
      have c : g4 (g4 v) i = -v i := by fin_cases i <;> simp [g4]
      rw [c] at a; omega
    simp [z] at hn

/-! ## The ring -/

/-- The quaternions of the curve, on `E₈`. -/
def rootBasis (a b c x y z p : ℤ) (hp : p = (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2 + 4 * (x ^ 2 + y ^ 2 + z ^ 2)) :
    QuaternionAlgebra.Basis (AddMonoid.End E8) (-1 : ℤ) 0 (-p) where
  i := turn
  j := frob a b c x y z
  k := turn * frob a b c x y z
  i_mul_i := by rw [turn_sq]; simp
  j_mul_j := by rw [frob_sq, hp]
  i_mul_j := rfl
  j_mul_i := by rw [frob_turn]; simp

/-- **The ring `ℤ⟨ι, π⟩` acts on `E₈`, and no element but `0` acts as `0`.** -/
theorem order_on_roots {a b c x y z p : ℤ} (hp : p = (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2 + 4 * (x ^ 2 + y ^ 2 + z ^ 2)) :
    ∃ f : ℍ[ℤ, -1, 0, -p] →ₐ[ℤ] AddMonoid.End E8, f ⟨0, 1, 0, 0⟩ = turn ∧ f ⟨0, 0, 1, 0⟩ = frob a b c x y z ∧ Function.Injective f := by
  let f := (rootBasis a b c x y z p hp).liftHom
  have fi : f ⟨0, 1, 0, 0⟩ = turn := by
    show (rootBasis a b c x y z p hp).lift _ = _
    simp [QuaternionAlgebra.Basis.lift, rootBasis]
  have fj : f ⟨0, 0, 1, 0⟩ = frob a b c x y z := by
    show (rootBasis a b c x y z p hp).lift _ = _
    simp [QuaternionAlgebra.Basis.lift, rootBasis]
  refine ⟨f, fi, fj, (injective_iff_map_eq_zero f).2 fun q hq => ?_⟩
  have p0 : 0 < p := by
    have a0 : 2 * a + 1 ≠ 0 := by omega
    have := pow_pos (abs_pos.2 a0) 2
    rw [sq_abs] at this
    rw [hp]; nlinarith [sq_nonneg (2 * b + 1), sq_nonneg (2 * c + 1), sq_nonneg x, sq_nonneg y, sq_nonneg z]
  obtain ⟨N, hN⟩ : ∃ N, N = q.re ^ 2 + q.imI ^ 2 + p * (q.imJ ^ 2 + q.imK ^ 2) := ⟨_, rfl⟩
  have n : q * star q = algebraMap ℤ _ N := by
    ext <;> simp <;> (try rw [hN]) <;> ring
  have e : f (algebraMap ℤ _ N) = 0 := by rw [← n, map_mul, hq, zero_mul]
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at e
  have r : InE8 (fun _ : Fin 8 => (1 : ℤ)) := ⟨fun _ => rfl, by simp⟩
  have v := congrFun (congrArg Subtype.val (DFunLike.congr_fun e (⟨fun _ => 1, r⟩ : E8))) 0
  have s : q.re ^ 2 + q.imI ^ 2 + p * (q.imJ ^ 2 + q.imK ^ 2) = 0 := by
    have w : N * 1 = 0 := v
    rw [← hN]; linarith
  have t : q.imJ ^ 2 + q.imK ^ 2 = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have t' : q.re ^ 2 + q.imI ^ 2 = 0 := by rw [t] at s; linarith
  ext
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg q.re, sq_nonneg q.imI])
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg q.re, sq_nonneg q.imI])
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK])
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK])

/-- `167 = 1 + 1 + 1 + 4 (16 + 16 + 9)`. -/
theorem form_167 : (167 : ℤ) = (2 * 0 + 1) ^ 2 + (2 * 0 + 1) ^ 2 + (2 * 0 + 1) ^ 2 + 4 * (4 ^ 2 + 4 ^ 2 + 3 ^ 2) := by norm_num

/-- **One ring, on a curve of the network at 167 and on the lattice of the roots.** The quaternions `ℤ⟨ι, π⟩` with `ι² = −1`, `π² = −167`, `πι = −ιπ` go into the endomorphisms of `y² = x³ − x` over an algebraic closure of the field with 167
elements, and into those of `E₈`, there with no element lost. -/
theorem curve_and_roots [Fact (Nat.Prime 167)] (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 167] [Algebra (ZMod 167) κ] [Algebra.IsAlgebraic (ZMod 167) κ] :
    ∃ (f : ℍ[ℤ, -1, 0, -167] →ₐ[ℤ] ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ))) (g : ℍ[ℤ, -1, 0, -167] →ₐ[ℤ] AddMonoid.End E8),
      g ⟨0, 1, 0, 0⟩ = turn ∧ g ⟨0, 0, 1, 0⟩ = frob 0 0 0 4 4 3 ∧ Function.Injective g ∧
        f ⟨0, 1, 0, 0⟩ * f ⟨0, 1, 0, 0⟩ = -1 ∧ f ⟨0, 0, 1, 0⟩ * f ⟨0, 0, 1, 0⟩ = -167 := by
  obtain ⟨ι, π, h1, h2, h3⟩ := RH.FltInputs.OggShtuka.schwarzschild_quaternion_algClosed 167 (by norm_num) (by norm_num) κ
  obtain ⟨g, gi, gj, inj⟩ := order_on_roots form_167
  let B : QuaternionAlgebra.Basis ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ)) (-1 : ℤ) 0 (-167) :=
    { i := ι, j := π, k := ι * π
      i_mul_i := by rw [h1]; simp
      j_mul_j := by rw [h2]; simp
      i_mul_j := rfl
      j_mul_i := by rw [h3]; simp }
  have fi : B.liftHom ⟨0, 1, 0, 0⟩ = ι := by
    show B.lift _ = _
    simp [QuaternionAlgebra.Basis.lift, B]
  have fj : B.liftHom ⟨0, 0, 1, 0⟩ = π := by
    show B.lift _ = _
    simp [QuaternionAlgebra.Basis.lift, B]
  refine ⟨B.liftHom, g, gi, gj, inj, by rw [fi, h1], by rw [fj, h2]; simp⟩

end RH.CuspDressing.CurveOnRoots

end

#print axioms RH.CuspDressing.CurveOnRoots.turn_sq
#print axioms RH.CuspDressing.CurveOnRoots.frob_sq
#print axioms RH.CuspDressing.CurveOnRoots.frob_turn
#print axioms RH.CuspDressing.CurveOnRoots.turn_roots
#print axioms RH.CuspDressing.CurveOnRoots.order_on_roots
#print axioms RH.CuspDressing.CurveOnRoots.curve_and_roots
