import Vendor.Whole.Dec31.SpinningTop.HalfPeriod
import Vendor.Whole.Dec31.SpinningTop.RationalSpins
import Vendor.Whole.Dec29.SymplecticCodes.Symplectic
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The qubit of the three axes

Tom, 2026-12-31: "do the circuits", "or the qubit stuff codes as well".

The top has three axes. Each carries three objects, and the three obey one table.

* **The half-turns of the body** (`halfTurn i`, the diagonal matrix with `+1` on axis `i` and `−1` on the other two) take
  motions to motions (`motion_halfTurn`, from `Motion.half_turn` and `half_turn_last`). Two distinct half-turns multiply to the
  third (`halfTurn_mul`), each squares to `1` (`halfTurn_sq`): Klein's four-group.
* **The Pauli matrices** `X, Y, Z` (`pauli 0, 1, 2`) square to `1` (`pauli_sq`), anticommute (`pauli_anticomm`), and two distinct
  ones multiply to `±i` times the third (`pauli_mul`). Conjugating a Bloch vector `r · σ` by `σ_i` is the half-turn of axis `i`
  (`pauli_conj_bloch`): the qubit's `X`, `Y`, `Z` are the body's three half-turns, lifted to `SU(2)`.
* **The 2-torsion of the curve.** The top lives on the Frey curve `y² = x(x − A)(x + B)` of its legs (`on_curve`), and `ptX − A`,
  `ptX`, `ptX + B` are multiples of `x²`, `y²`, `z²` (`ptX_sub_A`, `ptX_add_B`): the roots `A`, `0`, `−B` (`root`) belong to the
  axes `1`, `2`, `3`. The points `T_i = (root i, 0)` (`twoTors`) have order `2` (`twoTors_add_self`) and two distinct ones add to
  the third (`twoTors_add`), by the same table `third`. With `0` they are all the points of order dividing `2`
  (`two_torsion`).

**The phase space.** Send `X, Y, Z` to `(1, 0), (1, 1), (0, 1)` in `F₂ × F₂` (`pv`). Then the product is the sum (`pv_add`), and
the tree's symplectic form `sympForm` (`RH.SymplecticCodes`, whose module says "the Pauli group is not built here") is the
commutator: `σ_i σ_j = (−1)^{ω(v_i, v_j)} σ_j σ_i` (`pauli_comm_symp`). The map `v ↦ v₁ T₁ + v₂ T₃` is an additive map
`F₂² → E(ℚ)` (`toPt`, `toPt_add`) taking `v_i` to `T_i` (`toPt_pv`), injective (`toPt_injective`), onto the 2-torsion
(`two_torsion_toPt`): **the curve's 2-torsion is the one-qubit Pauli group modulo phases, axis by axis.**

**The stabilizer states.** The Lagrangians of `F₂²` are exactly the three lines spanned by `v_X, v_Y, v_Z`
(`lagrangian_iff`), and they are distinct (`span_pv_inj`): a qubit has three stabilizer states up to sign, `|0⟩`, `|+⟩`, `|+i⟩`,
one per axis; on the curve they are the three subgroups `{0, T_i}`, the kernels of the three `2`-isogenies. This is the count of
Lagrangians the symplectic module left out, at one qubit.

**The Clifford gates.** The phase gate `S` swaps `X` and `Y` (`phase_X`, `phase_Y`, `phase_Z`); on the curve it is the shift
`x ↦ x + A`, an isomorphism over `ℚ` of `freyAB (−A) (A + B)` onto `freyAB A B` that moves the root `0` to `A`
(`shift_equation`). The Hadamard `K = (1, 1; 1, −1)` swaps `X` and `Z` (`had_X`, `had_Z`, `had_Y`); on the curve it is
`x ↦ −x`, which swaps `A` and `B` only after the twist by `−1` (`flip_equation`): that twist is where the characters `(−1/p)`
of the tree's Euler factors come from.

**What it teaches.** The tennis racket is a qubit. The body's half-turns, the qubit's Pauli operators and the curve's points of
order `2` are one Klein group, labelled by the axes. Commuting is the symplectic form, a stabilizer state is a choice of axis,
and the two Clifford generators relabel the axes: `S` by a change of variables over `ℚ`, `H` by the twist by `−1`.

**The circuits of `RankCircuits`.** OpenAI's `IsCompletion` carries the sign `w` of `Λ(2 − s) = w Λ(s)`. The tree's
`RH.DensityFunctional.exists_sign` makes it `(−1)^rank`, and `EpochRootSign` is stated on that sign, so the epoch's sign and the
completion's sign were already one (`epoch_rank_parity`); nothing new is proved about them here.

**Not here.** The Weil pairing itself (Mathlib has none); here `sympForm` is carried to the 2-torsion through `toPt`, and that it
is the Weil pairing `e₂` is the classical fact `e₂(T_i, T_j) = −1` for `i ≠ j`, a reading. The Clifford group as a group, and
`Sp(2, F₂) ≅ S₃`. Several qubits: the top has one.

**Triviality check.** The Pauli and half-turn tables are finite computations; `shift_equation` and `flip_equation` are ring
identities. The content is `two_torsion` (every point of order `2` is one of the `T_i`), `toPt_injective`, `twoTors_add`
through Mathlib's group law, and `lagrangian_iff`, which classifies every Lagrangian.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open WeierstrassCurve Matrix Complex
open RH.SymplecticCodes (sympForm Lagrangian Isotropic sympForm_zmod2 sympForm_self)

namespace Qubit

/-! ## 1. The table of the three axes -/

/-- The third axis: `third i j` is the axis that is neither `i` nor `j`. -/
def third : Fin 3 → Fin 3 → Fin 3 := ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]]

/-! ## 2. The half-turns of the body -/

/-- The half-turn about axis `i`: `+1` on axis `i`, `−1` on the other two. -/
def halfTurn (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := diagonal fun k => if k = i then 1 else -1

theorem halfTurn_sq (i : Fin 3) : halfTurn i * halfTurn i = 1 := by
  rw [halfTurn, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext k; split_ifs <;> simp

/-- **Two half-turns make the third**: Klein's four-group. -/
theorem halfTurn_mul {i j : Fin 3} (h : i ≠ j) : halfTurn i * halfTurn j = halfTurn (third i j) := by
  simp only [halfTurn, diagonal_mul_diagonal]
  congr 1; funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [third]

/-- **The half-turns take motions to motions**: the spin about axis `i` is kept, the other two are reversed. -/
theorem motion_halfTurn {a b c : ℝ} {x y z : ℝ → ℝ} (h : Motion a b c x y z) (i : Fin 3) :
    Motion a b c (fun t => (halfTurn i 0 0 : ℝ) * x t) (fun t => (halfTurn i 1 1 : ℝ) * y t)
      (fun t => (halfTurn i 2 2 : ℝ) * z t) := by
  fin_cases i
  · simpa [halfTurn] using h.half_turn
  · simpa [halfTurn] using h.cycle.half_turn.cycle.cycle
  · simpa [halfTurn] using h.half_turn_last

/-! ## 3. The Pauli matrices -/

/-- `X`, `Y`, `Z`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

/-- The phase of a product of two distinct Pauli matrices: `XY = iZ`, `YZ = iX`, `ZX = iY`. -/
def phase : Fin 3 → Fin 3 → ℂ := ![![1, I, -I], ![-I, 1, I], ![I, -I, 1]]

theorem pauli_sq (i : Fin 3) : pauli i * pauli i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Two Pauli matrices make the third**, up to the phase `±i`. -/
theorem pauli_mul {i j : Fin 3} (h : i ≠ j) : pauli i * pauli j = phase i j • pauli (third i j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, phase, third, Matrix.mul_apply, Fin.sum_univ_two])

theorem pauli_anticomm {i j : Fin 3} (h : i ≠ j) : pauli i * pauli j = -(pauli j * pauli i) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two])

/-- The Bloch matrix `r · σ = r₁ X + r₂ Y + r₃ Z`. -/
def bloch (r : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ k, r k • pauli k

/-- **Conjugating by `σ_i` is the half-turn about axis `i`** on the Bloch vector. -/
theorem pauli_conj_bloch (i : Fin 3) (r : Fin 3 → ℂ) :
    pauli i * bloch r * pauli i = bloch ((halfTurn i).map (Int.cast : ℤ → ℂ) *ᵥ r) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [bloch, pauli, halfTurn, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, mulVec, dotProduct,
      diagonal_apply] <;> (try ring_nf) <;> (try simp only [I_sq, pow_three, I_mul_I, mul_neg, mul_one, neg_mul, neg_neg]) <;> (try ring_nf) <;> (try simp only [I_sq, pow_three, I_mul_I, mul_neg, mul_one, neg_mul, neg_neg]) <;> ring

/-! ## 4. The points of order two of the curve -/

variable {A B : ℚ}

/-- The roots `A`, `0`, `−B` of `x(x − A)(x + B)`, those of the axes `1`, `2`, `3`. -/
def root (A B : ℚ) : Fin 3 → ℚ := ![A, 0, -B]

theorem root_equation (i : Fin 3) : (freyAB A B).toAffine.Equation (root A B i) 0 := by
  rw [frey_equation_iff]; fin_cases i <;> simp [root]

/-- The point of order two of axis `i`. -/
def twoTors [(freyAB A B).IsElliptic] (i : Fin 3) : (freyAB A B).toAffine.Point :=
  .some (root A B i) 0 ((Affine.equation_iff_nonsingular).1 (root_equation i))

theorem twoTors_add_self [(freyAB A B).IsElliptic] (i : Fin 3) : twoTors (A := A) (B := B) i + twoTors i = 0 :=
  Affine.Point.add_self_of_Y_eq (by rw [frey_negY]; ring)

theorem root_ne (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) {i j : Fin 3} (h : i ≠ j) : root A B i ≠ root A B j := by
  fin_cases i <;> fin_cases j <;> simp [root] at h ⊢ <;>
    first | exact hA | exact hB | (intro e; apply hAB; linarith) | (intro e; apply hA; linarith) | (intro e; apply hB; linarith)

/-- **Two points of order two add to the third**, by the table of the axes. -/
theorem twoTors_add [(freyAB A B).IsElliptic] (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) {i j : Fin 3} (h : i ≠ j) :
    twoTors (A := A) (B := B) i + twoTors j = twoTors (third i j) := by
  have hx := root_ne hA hB hAB h
  unfold twoTors
  rw [Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.some.injEq]
  rw [Affine.slope_of_X_ne hx]
  fin_cases i <;> fin_cases j <;>
    simp_all [root, third, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, freyAB] <;> ring

/-- **Every point of order two is a `T_i`.** -/
theorem two_torsion [(freyAB A B).IsElliptic] (P : (freyAB A B).toAffine.Point) :
    2 • P = 0 ↔ P = 0 ∨ ∃ i, P = twoTors i := by
  constructor
  · intro h2
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      right
      rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq, frey_negY] at h2
      obtain ⟨-, hy⟩ := h2
      have hy0 : y = 0 := by linarith
      subst hy0
      have e := frey_equation_iff.1 h.1
      have e' : x * (x - A) * (x + B) = 0 := by rw [← e]; ring
      rcases mul_eq_zero.1 e' with e1 | e3
      · rcases mul_eq_zero.1 e1 with e0 | e2
        · subst e0; exact ⟨1, rfl⟩
        · obtain rfl : x = A := by linarith
          exact ⟨0, rfl⟩
      · obtain rfl : x = -B := by linarith
        exact ⟨2, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · rw [two_nsmul, twoTors_add_self]

/-! ## 5. The phase space `F₂²` and the commutator -/

/-- One qubit's phase space. -/
abbrev Ph := (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)

/-- `X ↦ (1, 0)`, `Y ↦ (1, 1)`, `Z ↦ (0, 1)`. -/
def pv : Fin 3 → Ph := ![(fun _ => 1, fun _ => 0), (fun _ => 1, fun _ => 1), (fun _ => 0, fun _ => 1)]

theorem pv_add {i j : Fin 3} (h : i ≠ j) : pv i + pv j = pv (third i j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

theorem pv_ne (i : Fin 3) : pv i ≠ 0 := by fin_cases i <;> decide

theorem pv_injective : Function.Injective pv := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

theorem nonzero_eq_pv : ∀ v : Ph, v ≠ 0 → ∃ i, pv i = v := by decide

/-- **The symplectic form on the axes**: `ω(v_i, v_j) = 0` if `i = j`, `1` otherwise. -/
theorem symp_pv (i j : Fin 3) : sympForm (pv i) (pv j) = if i = j then 0 else 1 := by
  rw [sympForm_zmod2]
  fin_cases i <;> fin_cases j <;> simp [pv, dotProduct] <;> decide

/-- **Commuting is the symplectic form**: `σ_i σ_j = (−1)^{ω(v_i, v_j)} σ_j σ_i`. -/
theorem pauli_comm_symp (i j : Fin 3) :
    pauli i * pauli j = ((-1 : ℂ) ^ (sympForm (pv i) (pv j)).val) • (pauli j * pauli i) := by
  rw [symp_pv]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, pauli_anticomm h, show (1 : ZMod 2).val = 1 from rfl]; simp

/-! ## 6. The Pauli group modulo phases is the 2-torsion -/

theorem nsmul_mod_two {G : Type*} [AddCommMonoid G] {P : G} (hP : P + P = 0) (n : ℕ) : n • P = (n % 2) • P := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  rw [add_nsmul, mul_nsmul, two_nsmul, hP, nsmul_zero, add_zero]

/-- `v ↦ v₁ T₁ + v₂ T₃`. -/
def toPt [(freyAB A B).IsElliptic] (v : Ph) : (freyAB A B).toAffine.Point :=
  (v.1 0).val • twoTors 0 + (v.2 0).val • twoTors 2

theorem val_smul_add {G : Type*} [AddCommMonoid G] {P : G} (hP : P + P = 0) (a b : ZMod 2) :
    (a + b).val • P = a.val • P + b.val • P := by
  rw [ZMod.val_add, ← nsmul_mod_two hP, add_nsmul]

theorem toPt_add [(freyAB A B).IsElliptic] (u v : Ph) : toPt (A := A) (B := B) (u + v) = toPt u + toPt v := by
  simp only [toPt, Prod.fst_add, Prod.snd_add, Pi.add_apply, val_smul_add (twoTors_add_self _)]
  abel

/-- The additive map `F₂² → E(ℚ)`. -/
def toPtHom [(freyAB A B).IsElliptic] : Ph →+ (freyAB A B).toAffine.Point where
  toFun := toPt
  map_zero' := by simp [toPt]
  map_add' := toPt_add

theorem toPt_pv [(freyAB A B).IsElliptic] (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) (i : Fin 3) :
    toPt (A := A) (B := B) (pv i) = twoTors i := by
  fin_cases i
  · simp [toPt, pv, show (1 : ZMod 2).val = 1 from rfl]
  · show (1 : ZMod 2).val • twoTors (A := A) (B := B) 0 + (1 : ZMod 2).val • twoTors 2 = twoTors 1
    rw [show ZMod.val (1 : ZMod 2) = 1 from rfl, one_smul, one_smul, twoTors_add hA hB hAB (i := 0) (j := 2) (by decide)]
    rfl
  · simp [toPt, pv, show (1 : ZMod 2).val = 1 from rfl]

theorem twoTors_ne_zero [(freyAB A B).IsElliptic] (i : Fin 3) : twoTors (A := A) (B := B) i ≠ 0 := by
  intro e; cases e

theorem toPt_injective [(freyAB A B).IsElliptic] (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) :
    Function.Injective (toPt (A := A) (B := B)) := by
  have hz : ∀ v : Ph, toPt (A := A) (B := B) v = 0 → v = 0 := by
    intro v hv
    by_contra h0
    obtain ⟨i, rfl⟩ := nonzero_eq_pv v h0
    exact twoTors_ne_zero i ((toPt_pv hA hB hAB i).symm.trans hv)
  intro u v huv
  have : toPt (A := A) (B := B) (u + v) = 0 := by
    rw [toPt_add, huv, ← toPt_add]
    have : v + v = 0 := by ext k <;> simp [← two_mul, show (2 : ZMod 2) = 0 from rfl]
    rw [this]; simp [toPt]
  have h := hz _ this
  calc u = u + (v + v) := by
        rw [show v + v = 0 by ext k <;> simp [← two_mul, show (2 : ZMod 2) = 0 from rfl], add_zero]
    _ = (u + v) + v := by abel
    _ = v := by rw [h, zero_add]

/-- **The 2-torsion is `F₂²`**: a point has order dividing `2` exactly when it is `toPt v`. -/
theorem two_torsion_toPt [(freyAB A B).IsElliptic] (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0)
    (P : (freyAB A B).toAffine.Point) : 2 • P = 0 ↔ ∃ v, toPt v = P := by
  rw [two_torsion]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, by simp [toPt]⟩
    · exact ⟨pv i, toPt_pv hA hB hAB i⟩
  · rintro ⟨v, rfl⟩
    by_cases h0 : v = 0
    · subst h0; left; simp [toPt]
    · obtain ⟨i, rfl⟩ := nonzero_eq_pv v h0
      exact Or.inr ⟨i, toPt_pv hA hB hAB i⟩

/-! ## 7. The stabilizer states -/

/-- **The Lagrangians of one qubit are the three axes.** -/
theorem lagrangian_iff (W : Submodule (ZMod 2) Ph) : Lagrangian W ↔ ∃ i, W = Submodule.span (ZMod 2) {pv i} := by
  constructor
  · rintro ⟨-, hr⟩
    rw [Fintype.card_fin] at hr
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hr
    have hv' : (v : Ph) ≠ 0 := fun e => hv0 (Subtype.ext e)
    obtain ⟨i, hi⟩ := nonzero_eq_pv _ hv'
    refine ⟨i, le_antisymm (fun w hw => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2 (hi ▸ v.2)))⟩
    obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [hi]; exact congrArg Subtype.val hc⟩
  · rintro ⟨i, rfl⟩
    refine ⟨fun u hu w hw => ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hw
      simp only [map_smul, LinearMap.smul_apply, sympForm_self, smul_zero]
    · rw [finrank_span_singleton (pv_ne i), Fintype.card_fin]

/-- **The three stabilizer states are distinct.** -/
theorem span_pv_inj (i j : Fin 3) :
    Submodule.span (ZMod 2) {pv i} = Submodule.span (ZMod 2) {pv j} ↔ i = j := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have : pv j ∈ Submodule.span (ZMod 2) {pv i} := e ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 c with rfl | rfl
  · exact absurd (by simpa using hc.symm) (pv_ne j)
  · exact pv_injective (by simpa using hc)

/-! ## 8. The Clifford gates relabel the axes -/

/-- The phase gate `S` and its inverse. -/
def sGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, I]
def sGate' : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -I]

theorem sGate_inv : sGate * sGate' = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sGate, sGate', Matrix.mul_apply, Fin.sum_univ_two]

theorem phase_X : sGate * pauli 0 * sGate' = pauli 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sGate, sGate', pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem phase_Y : sGate * pauli 1 * sGate' = -pauli 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sGate, sGate', pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem phase_Z : sGate * pauli 2 * sGate' = pauli 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sGate, sGate', pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Hadamard gate, unnormalised: `K = (1, 1; 1, −1)`, `K² = 2`. -/
def had : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

theorem had_sq : had * had = (2 : ℂ) • 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [had, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem had_X : had * pauli 0 * had = (2 : ℂ) • pauli 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [had, pauli, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem had_Z : had * pauli 2 * had = (2 : ℂ) • pauli 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [had, pauli, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem had_Y : had * pauli 1 * had = (-2 : ℂ) • pauli 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [had, pauli, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **`S` on the curve is a shift over `ℚ`**: `x ↦ x + A` takes `freyAB (−A) (A + B)`, with roots `0, −A, −(A + B)`, to
`freyAB A B`, with roots `A, 0, −B`: the roots of the first two axes are exchanged. -/
theorem shift_equation {K : Type*} [Field K] (A B x y : K) :
    (freyAB A B).toAffine.Equation (x + A) y ↔ (freyAB (-A) (A + B)).toAffine.Equation x y := by
  rw [frey_equation_iff, frey_equation_iff]
  constructor <;> intro h <;> linear_combination h

/-- **`H` on the curve is the twist by `−1`**: `x ↦ −x` exchanges `A` and `B` and changes the sign of `y²`. -/
theorem flip_equation {K : Type*} [Field K] (A B x y : K) :
    (freyAB B A).toAffine.Equation (-x) y ↔ -y ^ 2 = x * (x - A) * (x + B) := by
  rw [frey_equation_iff]
  constructor <;> intro h <;> linear_combination -h

end Qubit

end RH.SpinningTop
