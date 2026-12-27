import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec26.DiracTwistor.GammaMatrices
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A quark on the links, and its pair with an antiquark as a sum of squares

Tom, 2026-12-27: "like eventually we need to get to a pion quark", "that should be the wick rotation", "and there you go exactly".

**What the tree had**, used by name: the lattice `(ℤ/L)⁴` and its links `LatticeConfig N L`, `gaugeTransform` (`StatementsV3`); Dirac's matrices `RH.DiracTwistor.gam`, whose
two halves are the two hands. No quark field was in the tree.

**The quark.** `eg μ`: Dirac's matrices after the Wick rotation, `γ₀` as it is and `−i γ_k` in space; hermitian, squares 1 (`eg_herm`, `eg_clifford`). `hand`: which hand, `−1` on the
first two components and `+1` on the last two; it changes the sign of every `eg μ` (`hand_eg`). `hop U μ`: one step along a link, carrying colour by the link; a unitary matrix
(`hop_unitary`). `dirac m r U`: Wilson's lattice operator with the mass `m` and Wilson's term `r`, for every number of colours.

* **`dirac_mirror`**: `γ₅ D γ₅ = D†`, for every configuration of links. **`quark_mirror`**: so the quark that runs from `x` to `y` is the mirror image of the one that runs from `y`
  to `x`. `dirac_det_real`: `det D` is real, and two quarks of one mass weigh `(det D)² ≥ 0`.
* **`dirac_invertible`**: with `m > 0` and `r ≥ 0` the operator is invertible at every configuration: there is a propagator, with nothing assumed.
* **`pion_sum_of_squares`**: the signal of a quark and an antiquark of opposite hand-parity, `tr γ₅ S(x, y) γ₅ S(y, x)`, is `Σ |S(x, y)|²` over spin and colour. No term is negative and none
  cancels.
* **`pion_dominates`**: no other pair made with unitary spin matrices has a larger signal, at any two places, at any configuration. **`pion_dominates_average`**: and so after any average
  over the links with a weight `≥ 0`. A signal that is largest at every distance falls slowest: that is Weingarten's reason (1983) that the pion is the lightest such pair.
* **`pion_sum_rule`**: without Wilson's term, `m · Σ_y Σ|S(x, y)|² = Re tr S(x, x)`. The pair's whole signal is the condensate over the quark's mass: as the quark gets light the pair's
  signal grows without bound unless the condensate goes to zero. **`pion_sum_le`**: with Wilson's term, `≤`.
* **`pion_gauge`**: the pair's signal does not see a gauge transformation.

**What is not here.** That the condensate stays away from zero (the broken chiral symmetry), so no value and no bound for the pion's mass; the decay of the signal with distance, so no mass at all;
the limit of a fine lattice. The pair is of two different flavours: for one flavour the quark can also meet its own antiquark, and that term is not in `pairSignal`.

**Triviality check.** `dirac_mirror` holds for any matrices in place of the links; unitarity is used for `dirac_invertible` only, and `eg_herm` for the sum of squares. All of it is classical lattice
field theory, here for the tree's own links and Dirac matrices.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QuarkPair

open Matrix Complex StatementsV3 RH.DiracTwistor
open scoped Kronecker ComplexOrder

/-! ### Dirac's matrices after the Wick rotation -/

/-- A `4 × 4` spin matrix. -/
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ

/-- Dirac's matrices after the Wick rotation: `γ₀`, and `−i γ_k` in space. -/
def eg (μ : Fin 4) : Spin := if μ = 0 then gam 0 else (-I) • gam μ

/-- The hand: `−1` on the first two components, `+1` on the last two. -/
def hand : Spin := diagonal ![-1, -1, 1, 1]

theorem eg_herm (μ : Fin 4) : (eg μ)ᴴ = eg μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [eg, gam, conjTranspose_apply]

theorem eg_clifford (μ ν : Fin 4) : eg μ * eg ν + eg ν * eg μ = (if μ = ν then 2 else 0 : ℂ) • (1 : Spin) := by
  have h := gam_clifford μ ν
  by_cases h0 : μ = 0 <;> by_cases h1 : ν = 0
  · subst h0; subst h1; simpa [eg] using h
  · subst h0
    have : (0 : Fin 4) ≠ ν := fun e => h1 e.symm
    simp only [this, if_false, zero_smul] at h ⊢
    simp only [eg, h1, if_false, if_true, mul_smul_comm, smul_mul_assoc, ← smul_add, h, smul_zero]
  · subst h1
    simp only [h0, if_false, zero_smul] at h ⊢
    simp only [eg, h0, if_false, if_true, mul_smul_comm, smul_mul_assoc, ← smul_add, h, smul_zero]
  · simp only [eg, h0, h1, if_false, mul_smul_comm, smul_mul_assoc, ← smul_add, h, smul_smul] at h ⊢
    split_ifs <;> simp [h0]

theorem hand_sq : hand * hand = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hand, diagonal_apply]

theorem hand_herm : handᴴ = hand := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hand, conjTranspose_apply, diagonal_apply]

/-- **The hand changes the sign of every Dirac matrix.** -/
theorem hand_eg (μ : Fin 4) : hand * eg μ * hand = -eg μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hand, eg, gam, Matrix.mul_apply, Fin.sum_univ_four, diagonal_apply]

/-! ### The operator, for any four steps -/

section Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Wilson's operator** for a quark of mass `m` with four steps `H μ`: `m + ½ Σ γ_μ (H_μ − H_μ†) + (r/2) Σ (2 − H_μ − H_μ†)`. -/
def op (m r : ℝ) (H : Fin 4 → Matrix V V ℂ) : Matrix (Fin 4 × V) (Fin 4 × V) ℂ :=
  (m : ℂ) • 1 + ∑ μ, ((1 / 2 : ℂ) • (eg μ ⊗ₖ (H μ - (H μ)ᴴ)) + (r / 2 : ℂ) • ((1 : Spin) ⊗ₖ (2 • 1 - H μ - (H μ)ᴴ)))

/-- The hand on the whole space. -/
def handV : Matrix (Fin 4 × V) (Fin 4 × V) ℂ := hand ⊗ₖ (1 : Matrix V V ℂ)

theorem neg_kron (A : Spin) (B : Matrix V V ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext p q; simp [kronecker_apply]

theorem kron_neg (A : Spin) (B : Matrix V V ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext p q; simp [kronecker_apply]

theorem handV_sq : (handV : Matrix (Fin 4 × V) (Fin 4 × V) ℂ) * handV = 1 := by
  rw [handV, ← mul_kronecker_mul, hand_sq, Matrix.one_mul, one_kronecker_one]

theorem handV_herm : (handV : Matrix (Fin 4 × V) (Fin 4 × V) ℂ)ᴴ = handV := by
  rw [handV, conjTranspose_kronecker, hand_herm, conjTranspose_one]

theorem op_mirror (m r : ℝ) (H : Fin 4 → Matrix V V ℂ) : handV * op m r H * handV = (op m r H)ᴴ := by
  have e1 : ∀ μ, handV * (eg μ ⊗ₖ (H μ - (H μ)ᴴ)) * handV = (eg μ ⊗ₖ (H μ - (H μ)ᴴ))ᴴ := fun μ => by
    rw [handV, ← mul_kronecker_mul, ← mul_kronecker_mul, hand_eg, Matrix.one_mul, Matrix.mul_one, conjTranspose_kronecker, eg_herm, conjTranspose_sub,
      conjTranspose_conjTranspose, ← neg_sub (H μ), neg_kron, kron_neg]
  have e2 : ∀ μ, handV * ((1 : Spin) ⊗ₖ (2 • 1 - H μ - (H μ)ᴴ)) * handV = ((1 : Spin) ⊗ₖ (2 • 1 - H μ - (H μ)ᴴ))ᴴ := fun μ => by
    rw [handV, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hand_sq, Matrix.one_mul, Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one]
    congr 1
    simp only [conjTranspose_sub, conjTranspose_conjTranspose, two_smul, conjTranspose_add, conjTranspose_one]
    abel
  have c1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have c2 : star (r / 2 : ℂ) = r / 2 := by simp
  have c3 : star (m : ℂ) = m := by simp
  simp only [op, conjTranspose_add, conjTranspose_smul, conjTranspose_sum, conjTranspose_one, c1, c2, c3, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, Matrix.mul_one, handV_sq, e1, e2]

theorem op_det_real (m r : ℝ) (H : Fin 4 → Matrix V V ℂ) : star (op m r H).det = (op m r H).det := by
  have h := congrArg det (op_mirror m r H)
  rw [det_conjTranspose, det_mul, det_mul, mul_comm (det handV), mul_assoc, ← det_mul, handV_sq, det_one, mul_one] at h
  exact h.symm

/-- `D + D†`: the Dirac matrices go, and the mass and Wilson's term are left. -/
theorem op_add_adjoint (m r : ℝ) (H : Fin 4 → Matrix V V ℂ) :
    op m r H + (op m r H)ᴴ = ((2 * m : ℝ) : ℂ) • 1 + ∑ μ, (r : ℂ) • ((1 : Spin) ⊗ₖ (2 • 1 - H μ - (H μ)ᴴ)) := by
  have e1 : ∀ μ, (eg μ ⊗ₖ (H μ - (H μ)ᴴ))ᴴ = -(eg μ ⊗ₖ (H μ - (H μ)ᴴ)) := fun μ => by
    rw [conjTranspose_kronecker, eg_herm, conjTranspose_sub, conjTranspose_conjTranspose, ← neg_sub (H μ), kron_neg]
  have e2 : ∀ μ, ((1 : Spin) ⊗ₖ (2 • 1 - H μ - (H μ)ᴴ))ᴴ = (1 : Spin) ⊗ₖ (2 • 1 - H μ - (H μ)ᴴ) := fun μ => by
    rw [conjTranspose_kronecker, conjTranspose_one]
    congr 1
    simp only [conjTranspose_sub, conjTranspose_conjTranspose, two_smul, conjTranspose_add, conjTranspose_one]
    abel
  have c1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have c2 : star (r / 2 : ℂ) = r / 2 := by simp
  have c3 : star (m : ℂ) = m := by simp
  simp only [op, conjTranspose_add, conjTranspose_smul, conjTranspose_sum, conjTranspose_one, c1, c2, c3, e1, e2]
  rw [add_add_add_comm, ← add_smul, ← Finset.sum_add_distrib]
  congr 1
  · push_cast; congr 1; ring
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_neg, add_add_add_comm, add_neg_cancel, zero_add, ← add_smul]
    congr 1; ring

variable {m r : ℝ} {H : Fin 4 → Matrix V V ℂ}

theorem wilson_posSemidef {h : Matrix V V ℂ} (hh : hᴴ * h = 1) : (2 • 1 - h - hᴴ).PosSemidef := by
  have e : 2 • (1 : Matrix V V ℂ) - h - hᴴ = (1 - h)ᴴ * (1 - h) := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, mul_sub, hh, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul]; abel
  rw [e]; exact posSemidef_conjTranspose_mul_self _

theorem op_posDef (hm : 0 < m) (hr : 0 ≤ r) (hH : ∀ μ, (H μ)ᴴ * H μ = 1) : (op m r H + (op m r H)ᴴ).PosDef := by
  rw [op_add_adjoint]
  refine PosDef.add_posSemidef ?_ ?_
  · refine PosDef.smul PosDef.one ?_
    exact_mod_cast (by linarith : (0 : ℝ) < 2 * m)
  · refine posSemidef_sum _ fun μ _ => ?_
    refine PosSemidef.smul (PosSemidef.one.kronecker (wilson_posSemidef (hH μ))) ?_
    exact_mod_cast hr

/-- **The quark has a propagator**: with `m > 0` the operator is invertible. -/
theorem op_isUnit (hm : 0 < m) (hr : 0 ≤ r) (hH : ∀ μ, (H μ)ᴴ * H μ = 1) : IsUnit (op m r H).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hpos := (op_posDef hm hr hH).dotProduct_mulVec_pos hv
  have e : star v ⬝ᵥ ((op m r H)ᴴ *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← star_mulVec, hv0, star_zero, zero_dotProduct]
  rw [add_mulVec, dotProduct_add, hv0, dotProduct_zero, e, add_zero] at hpos
  exact lt_irrefl _ hpos

/-- **The mirror of the propagator.** -/
theorem inv_mirror (m r : ℝ) (H : Fin 4 → Matrix V V ℂ) : handV * (op m r H)⁻¹ * handV = ((op m r H)⁻¹)ᴴ := by
  have hi : (handV : Matrix (Fin 4 × V) (Fin 4 × V) ℂ)⁻¹ = handV := inv_eq_right_inv handV_sq
  rw [conjTranspose_nonsing_inv, ← op_mirror, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hi, mul_assoc]

/-- `S + S† = S (D + D†) S†`. -/
theorem inv_add_adjoint (hu : IsUnit (op m r H).det) :
    (op m r H)⁻¹ + ((op m r H)⁻¹)ᴴ = (op m r H)⁻¹ * (op m r H + (op m r H)ᴴ) * ((op m r H)⁻¹)ᴴ := by
  have hu' : IsUnit ((op m r H)ᴴ).det := by rw [det_conjTranspose]; exact hu.star
  rw [mul_add, add_mul, nonsing_inv_mul _ hu, Matrix.one_mul, conjTranspose_nonsing_inv, mul_assoc, mul_nonsing_inv _ hu', Matrix.mul_one, add_comm]

end Operator

/-! ### Pairs -/

section Pair

variable {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

/-- The place `x`, on spin, place and colour. -/
def at' (x : X) : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ := diagonal fun p => if p.2.1 = x then 1 else 0

/-- A spin matrix on the whole space. -/
def spinV (G : Spin) : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ := G ⊗ₖ 1

theorem at_idem (x : X) : (at' x : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) * at' x = at' x := by
  rw [at', diagonal_mul_diagonal]; congr 1; funext p; split_ifs <;> simp

theorem at_herm (x : X) : (at' x : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ)ᴴ = at' x := by
  rw [at', diagonal_conjTranspose]; congr 1; funext p; simp only [Pi.star_apply]; split_ifs <;> simp

theorem at_comm (x : X) (G : Spin) : (at' x : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) * spinV G = spinV G * at' x := by
  ext ⟨a, u, c⟩ ⟨b, w, d⟩
  simp only [at', spinV, diagonal_mul, mul_diagonal, kronecker_apply]
  by_cases h : (u, c) = (w, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; ring
  · rw [one_apply_ne h]; ring

theorem at_sum : ∑ x, (at' x : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) = 1 := by
  ext p q
  simp only [Matrix.sum_apply, at', diagonal_apply, one_apply]
  by_cases h : p = q
  · simp [h]
  · simp [h]

/-- **The signal of a pair**: a quark from `y` to `x` and back, with the spin matrices `G` and `G'` at the two ends: `tr G S(x, y) G' S(y, x)`. -/
def pairSignal (G G' : Spin) (S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) (x y : X) : ℂ := (spinV G * at' x * S * spinV G' * at' y * S).trace

/-- The squares: `Σ |S(x, y)|²` over spin and colour. -/
def squares (S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) (x y : X) : ℝ := ∑ a, ∑ c, ∑ b, ∑ d, ‖S (a, x, c) (b, y, d)‖ ^ 2

theorem squares_nonneg (S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) (x y : X) : 0 ≤ squares S x y := by unfold squares; positivity

theorem trace_mul_adjoint {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : (A * Bᴴ).trace = ∑ p, ∑ q, A p q * star (B p q) := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply]

theorem squares_eq (S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) (x y : X) :
    ((at' x * S * at' y) * (at' x * S * at' y)ᴴ).trace = (squares S x y : ℂ) := by
  rw [trace_mul_adjoint]
  simp only [at', diagonal_mul, mul_diagonal, squares, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single x (fun u _ hu => by simp [hu]) (by simp)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single y (fun u _ hu => by simp [hu]) (by simp)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [if_true, one_mul, mul_one]
  rw [← starRingEnd_apply, mul_conj, normSq_eq_norm_sq]; push_cast; rfl

/-- The propagator's mirror property: `γ₅ S γ₅ = S†`. -/
def Mirrored (S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) : Prop := spinV hand * S * spinV hand = Sᴴ

theorem spin_mul (G G' : Spin) : (spinV G : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) * spinV G' = spinV (G * G') := by
  rw [spinV, spinV, spinV, ← mul_kronecker_mul, Matrix.one_mul]

theorem spin_one : (spinV 1 : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) = 1 := one_kronecker_one

theorem spin_adjoint (G : Spin) : (spinV G : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ)ᴴ = spinV Gᴴ := by
  rw [spinV, spinV, conjTranspose_kronecker, conjTranspose_one]

theorem at_absorb (x : X) (G : Spin) (Z : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) : at' x * (spinV G * (at' x * Z)) = spinV G * (at' x * Z) := by
  rw [← mul_assoc, at_comm, mul_assoc, ← mul_assoc (at' x), at_idem]

/-- **A pair's signal with the way back written as the mirror of the way there.** -/
theorem pair_mirror {S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ} (hS : Mirrored S) (G G' : Spin) (x y : X) :
    pairSignal G G' S x y = (spinV (hand * G) * (at' x * S * at' y) * spinV (G' * hand) * (at' x * S * at' y)ᴴ).trace := by
  have hh : (spinV hand : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) * spinV hand = 1 := by rw [spin_mul, hand_sq, spin_one]
  have e : spinV hand * Sᴴ * spinV hand = S := by
    rw [← hS, ← mul_assoc, ← mul_assoc, hh, Matrix.one_mul, mul_assoc, hh, Matrix.mul_one]
  have e2 : (at' x * S * at' y)ᴴ = at' y * Sᴴ * at' x := by
    rw [conjTranspose_mul, conjTranspose_mul, at_herm, at_herm, mul_assoc]
  have l : pairSignal G G' S x y = (spinV (hand * G) * (at' x * (S * (spinV (G' * hand) * (at' y * Sᴴ))))).trace := by
    have : pairSignal G G' S x y = (spinV G * at' x * S * spinV G' * at' y * (spinV hand * Sᴴ * spinV hand)).trace := by rw [e]; rfl
    rw [this, ← mul_assoc, trace_mul_comm, ← spin_mul, ← spin_mul]
    congr 1
    have c : (at' y : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) * (spinV hand * Sᴴ) = spinV hand * (at' y * Sᴴ) := by rw [← mul_assoc, at_comm, mul_assoc]
    simp only [mul_assoc, c]
  have r : (spinV (hand * G) * (at' x * S * at' y) * spinV (G' * hand) * (at' x * S * at' y)ᴴ).trace =
      (spinV (hand * G) * (at' x * (S * (spinV (G' * hand) * (at' y * Sᴴ))))).trace := by
    rw [e2, ← mul_assoc, trace_mul_comm]
    congr 1
    simp only [mul_assoc]
    rw [at_absorb, at_absorb]
  rw [l, r]

/-- For unitary `A`, `B`: `|tr A M B M†| ≤ Σ |M|²`. -/
theorem unitary_bound {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (hA : Aᴴ * A = 1) (hB : B * Bᴴ = 1) {M : Matrix n n ℂ} :
    ‖(A * M * B * Mᴴ).trace‖ ≤ ∑ p, ∑ q, ‖M p q‖ ^ 2 := by
  have sq : ∀ X : Matrix n n ℂ, (X * Xᴴ).trace = ((∑ p, ∑ q, ‖X p q‖ ^ 2 : ℝ) : ℂ) := fun X => by
    rw [trace_mul_adjoint]; push_cast
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← starRingEnd_apply, mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  have hX : ∑ p, ∑ q, ‖(A * M * B) p q‖ ^ 2 = ∑ p, ∑ q, ‖M p q‖ ^ 2 := by
    have h : ((A * M * B) * (A * M * B)ᴴ).trace = (M * Mᴴ).trace := by
      have e : (A * M * B) * (A * M * B)ᴴ = A * (M * Mᴴ * Aᴴ) := by
        rw [conjTranspose_mul, conjTranspose_mul, mul_assoc (A * M), ← mul_assoc B, hB, Matrix.one_mul]; simp only [mul_assoc]
      rw [e, trace_mul_comm, mul_assoc, hA, Matrix.mul_one]
    rw [sq, sq] at h
    exact_mod_cast h
  rw [trace_mul_adjoint]
  calc ‖∑ p, ∑ q, (A * M * B) p q * star (M p q)‖ ≤ ∑ p, ∑ q, ‖(A * M * B) p q‖ * ‖M p q‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_))
        rw [norm_mul, norm_star]
    _ ≤ ∑ p, ∑ q, (‖(A * M * B) p q‖ ^ 2 + ‖M p q‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by nlinarith [sq_nonneg (‖(A * M * B) p q‖ - ‖M p q‖)]
    _ = _ := by simp only [← Finset.sum_div, Finset.sum_add_distrib, hX]; ring

/-- The block of `S` between two places. -/
def block (S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) (x y : X) : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ := at' x * S * at' y

theorem sum_block (S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) (x y : X) : ∑ p, ∑ q, ‖block S x y p q‖ ^ 2 = squares S x y := by
  have h : (block S x y * (block S x y)ᴴ).trace = (squares S x y : ℂ) := squares_eq S x y
  rw [trace_mul_adjoint] at h
  have e : ∀ p q, block S x y p q * star (block S x y p q) = ((‖block S x y p q‖ ^ 2 : ℝ) : ℂ) := fun p q => by
    rw [← starRingEnd_apply, mul_conj, normSq_eq_norm_sq]
  simp only [e] at h
  exact_mod_cast h

/-- **The pair with `γ₅` at both ends is a sum of squares.** -/
theorem pion_eq_squares {S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ} (hS : Mirrored S) (x y : X) : pairSignal hand hand S x y = (squares S x y : ℂ) := by
  rw [pair_mirror hS, hand_sq, spin_one, Matrix.one_mul, Matrix.mul_one, squares_eq]

/-- **No other pair is larger**: for unitary spin matrices at the two ends. -/
theorem pair_le_pion {S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ} (hS : Mirrored S) {G G' : Spin} (hG : Gᴴ * G = 1) (hG' : G' * G'ᴴ = 1) (x y : X) :
    ‖pairSignal G G' S x y‖ ≤ squares S x y := by
  rw [pair_mirror hS, ← sum_block]
  refine unitary_bound (M := block S x y) ?_ ?_
  · rw [spin_adjoint, spin_mul, conjTranspose_mul, hand_herm, mul_assoc, ← mul_assoc hand, hand_sq, Matrix.one_mul, hG, spin_one]
  · rw [spin_adjoint, spin_mul, conjTranspose_mul, hand_herm, mul_assoc, ← mul_assoc hand, hand_sq, Matrix.one_mul, hG', spin_one]

/-- The whole signal from `x`. -/
theorem squares_sum (S : Matrix (Fin 4 × X × C) (Fin 4 × X × C) ℂ) (x : X) : ((∑ y, squares S x y : ℝ) : ℂ) = (at' x * (S * Sᴴ)).trace := by
  push_cast
  have e : ∀ y, (squares S x y : ℂ) = (at' x * (S * at' y * Sᴴ)).trace := fun y => by
    rw [← squares_eq, conjTranspose_mul, conjTranspose_mul, at_herm, at_herm]
    calc (at' x * S * at' y * (at' y * (Sᴴ * at' x))).trace = (at' x * (S * (at' y * at' y) * Sᴴ) * at' x).trace := by simp only [mul_assoc]
      _ = (at' x * (at' x * (S * (at' y * at' y) * Sᴴ))).trace := trace_mul_comm _ _
      _ = _ := by rw [← mul_assoc, at_idem, at_idem]
  simp only [e, ← trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, at_sum, Matrix.mul_one]

end Pair

/-! ### On the tree's lattice -/

section Lattice

variable {N L : ℕ} [NeZero L]

/-- Colour at a place. -/
abbrev Site (N L : ℕ) := LatticeSite L × Fin N

/-- **One step of a quark along a link**, in the direction `μ`: from `x` to `x + e_μ`, its colour carried by the link. -/
def hop (U : LatticeConfig N L) (μ : Fin 4) : Matrix (Site N L) (Site N L) ℂ :=
  fun p q => if q.1 = latticeShift p.1 μ then (U p.1 μ : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 else 0

theorem shift_eq_iff (x y : LatticeSite L) (μ : Fin 4) : y = latticeShift x μ ↔ x = y - Pi.single μ 1 := by
  unfold latticeShift; rw [eq_comm, eq_sub_iff_add_eq]

/-- **A step is unitary.** -/
theorem hop_unitary (U : LatticeConfig N L) (μ : Fin 4) : (hop U μ)ᴴ * hop U μ = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [mul_apply, conjTranspose_apply, hop, Fintype.sum_prod_type, shift_eq_iff]
  rw [Finset.sum_eq_single (x - Pi.single μ 1) (fun u _ hu => by simp [hu]) (by simp)]
  by_cases h : x = y
  · subst h
    have hu : ((U (x - Pi.single μ 1) μ : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U (x - Pi.single μ 1) μ : Matrix (Fin N) (Fin N) ℂ)) = 1 :=
      (mem_unitaryGroup_iff').1 (U (x - Pi.single μ 1) μ).2.1
    have := congrFun (congrFun hu i) j
    simp only [mul_apply, conjTranspose_apply] at this
    simp only [if_true, this, one_apply, Prod.mk.injEq, true_and]
  · have h' : ¬ x - Pi.single μ 1 = y - Pi.single μ (1 : ZMod L) := fun e => h (sub_left_injective e)
    simp [h', h, one_apply]

/-- **The quark's operator** on a configuration of links. -/
def dirac (m r : ℝ) (U : LatticeConfig N L) : Matrix (Fin 4 × Site N L) (Fin 4 × Site N L) ℂ := op m r (hop U)

/-- The propagator. -/
def prop (m r : ℝ) (U : LatticeConfig N L) : Matrix (Fin 4 × Site N L) (Fin 4 × Site N L) ℂ := (dirac m r U)⁻¹

/-- **`γ₅ D γ₅ = D†`** at every configuration. -/
theorem dirac_mirror (m r : ℝ) (U : LatticeConfig N L) : spinV hand * dirac m r U * spinV hand = (dirac m r U)ᴴ := op_mirror m r (hop U)

/-- **The quark that comes back is the mirror of the quark that went.** -/
theorem quark_mirror (m r : ℝ) (U : LatticeConfig N L) : Mirrored (prop m r U) := inv_mirror m r (hop U)

/-- **`det D` is real**, so two quarks of one mass weigh its square, which is not negative. -/
theorem dirac_det_real (m r : ℝ) (U : LatticeConfig N L) : ∃ d : ℝ, (dirac m r U).det = d ∧ 0 ≤ d ^ 2 := by
  refine ⟨(dirac m r U).det.re, ?_, sq_nonneg _⟩
  exact (conj_eq_iff_re.1 (op_det_real m r (hop U))).symm

/-- **There is a propagator** at every configuration, for a positive mass. -/
theorem dirac_invertible {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (U : LatticeConfig N L) : IsUnit (dirac m r U).det := op_isUnit hm hr (hop_unitary U)

/-- **The pion's signal is a sum of squares.** -/
theorem pion_sum_of_squares (m r : ℝ) (U : LatticeConfig N L) (x y : LatticeSite L) :
    pairSignal hand hand (prop m r U) x y = (squares (prop m r U) x y : ℂ) ∧ 0 ≤ squares (prop m r U) x y :=
  ⟨pion_eq_squares (quark_mirror m r U) x y, squares_nonneg _ _ _⟩

/-- **No other pair has a larger signal**, at any two places and any configuration. -/
theorem pion_dominates (m r : ℝ) (U : LatticeConfig N L) {G G' : Spin} (hG : Gᴴ * G = 1) (hG' : G' * G'ᴴ = 1) (x y : LatticeSite L) :
    ‖pairSignal G G' (prop m r U) x y‖ ≤ squares (prop m r U) x y := pair_le_pion (quark_mirror m r U) hG hG' x y

theorem hop_continuous (μ : Fin 4) : Continuous fun U : LatticeConfig N L => hop U μ := by
  refine continuous_matrix fun p q => ?_
  unfold hop
  split_ifs
  · exact ((continuous_subtype_val.comp ((continuous_apply μ).comp (continuous_apply p.1))).matrix_elem p.2 q.2)
  · exact continuous_const

theorem dirac_continuous (m r : ℝ) : Continuous fun U : LatticeConfig N L => dirac m r U := by
  refine continuous_matrix fun p q => ?_
  have h : ∀ μ i j, Continuous fun U : LatticeConfig N L => hop U μ i j := fun μ i j => (hop_continuous μ).matrix_elem i j
  simp only [dirac, op, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, kronecker_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul]
  refine continuous_const.add (continuous_finset_sum _ fun μ _ => ?_)
  refine (continuous_const.mul (continuous_const.mul ((h μ _ _).sub (h μ _ _).star))).add
    (continuous_const.mul (continuous_const.mul ((continuous_const.sub (h μ _ _)).sub (h μ _ _).star)))

theorem prop_continuous {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) : Continuous fun U : LatticeConfig N L => prop m r U := by
  have hd := dirac_continuous (N := N) (L := L) m r
  have e : (fun U : LatticeConfig N L => prop m r U) = fun U => ((dirac m r U).det)⁻¹ • (dirac m r U).adjugate := funext fun U => by
    rw [prop, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hd.matrix_det.inv₀ fun U => (dirac_invertible hm hr U).ne_zero).smul hd.matrix_adjugate

theorem squares_continuous {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (x y : LatticeSite L) : Continuous fun U : LatticeConfig N L => squares (prop m r U) x y := by
  unfold squares
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun d _ => ?_
  exact ((prop_continuous hm hr).matrix_elem _ _).norm.pow 2

open MeasureTheory in
/-- **After any average over the links the pion is still the largest pair**: for every finite measure and every continuous weight `w ≥ 0`, such as Wilson's weight times the square of the quarks'
determinant. -/
theorem pion_dominates_average {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (ν : Measure (LatticeConfig N L)) [IsFiniteMeasure ν] {w : LatticeConfig N L → ℝ} (hw : Continuous w)
    (hw0 : ∀ U, 0 ≤ w U) {G G' : Spin} (hG : Gᴴ * G = 1) (hG' : G' * G'ᴴ = 1) (x y : LatticeSite L) :
    ‖∫ U, (w U : ℂ) * pairSignal G G' (prop m r U) x y ∂ν‖ ≤ ∫ U, w U * squares (prop m r U) x y ∂ν := by
  have hc : Continuous fun U : LatticeConfig N L => w U * squares (prop m r U) x y := hw.mul (squares_continuous hm hr x y)
  have hi : Integrable (fun U => w U * squares (prop m r U) x y) ν := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (hw0 U)]
  exact mul_le_mul_of_nonneg_left (pion_dominates m r U hG hG' x y) (hw0 U)

/-- `S + S†` seen from `x`. -/
theorem two_condensate (S : Matrix (Fin 4 × Site N L) (Fin 4 × Site N L) ℂ) (x : LatticeSite L) : (at' x * (S + Sᴴ)).trace = ((2 * (at' x * S).trace.re : ℝ) : ℂ) := by
  have h : (at' x * Sᴴ).trace = star (at' x * S).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, at_herm, trace_mul_comm]
  rw [mul_add, trace_add, h, ← starRingEnd_apply, add_conj]

/-- **The pion's whole signal is at most the condensate over the quark's mass**: `m Σ_y Σ |S(x, y)|² ≤ Re tr S(x, x)`. -/
theorem pion_sum_le {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (U : LatticeConfig N L) (x : LatticeSite L) :
    m * ∑ y, squares (prop m r U) x y ≤ (at' x * prop m r U).trace.re := by
  have h := inv_add_adjoint (dirac_invertible hm hr U)
  have hs := two_condensate (prop m r U) x
  set S := prop m r U with hS
  set W : Matrix (Fin 4 × Site N L) (Fin 4 × Site N L) ℂ := ∑ μ, (r : ℂ) • ((1 : Spin) ⊗ₖ (2 • 1 - hop U μ - (hop U μ)ᴴ)) with hW
  have hWp : W.PosSemidef := posSemidef_sum _ fun μ _ =>
    PosSemidef.smul (PosSemidef.one.kronecker (wilson_posSemidef (hop_unitary U μ))) (by exact_mod_cast hr)
  have h2 : S + Sᴴ = ((2 * m : ℝ) : ℂ) • (S * Sᴴ) + S * W * Sᴴ := by
    have h' : S + Sᴴ = S * (dirac m r U + (dirac m r U)ᴴ) * Sᴴ := h
    rw [h', dirac, op_add_adjoint, mul_add, add_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc]
  have h3 : 0 ≤ (at' x * (S * W * Sᴴ)).trace.re := by
    have hp : (at' x * S * W * (at' x * S)ᴴ).PosSemidef := hWp.mul_mul_conjTranspose_same _
    have e : (at' x * S * W * (at' x * S)ᴴ).trace = (at' x * (S * W * Sᴴ)).trace := by
      rw [conjTranspose_mul, at_herm, ← mul_assoc, trace_mul_comm]
      simp only [← mul_assoc, at_idem]
    rw [← e]; exact (Complex.le_def.1 hp.trace_nonneg).1
  rw [h2, mul_add, trace_add, mul_smul_comm, trace_smul, ← squares_sum] at hs
  have := congrArg Complex.re hs
  simp only [add_re, smul_eq_mul, ← ofReal_mul, ofReal_re] at this
  linarith

/-- **Without Wilson's term it is exactly that**: `m Σ_y Σ |S(x, y)|² = Re tr S(x, x)`. -/
theorem pion_sum_rule {m : ℝ} (hm : 0 < m) (U : LatticeConfig N L) (x : LatticeSite L) :
    m * ∑ y, squares (prop m 0 U) x y = (at' x * prop m 0 U).trace.re := by
  have h : prop m 0 U + (prop m 0 U)ᴴ = prop m 0 U * (dirac m 0 U + (dirac m 0 U)ᴴ) * (prop m 0 U)ᴴ := inv_add_adjoint (dirac_invertible hm le_rfl U)
  have hs := two_condensate (prop m 0 U) x
  rw [h, dirac, op_add_adjoint] at hs
  simp only [ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, trace_smul] at hs
  rw [← squares_sum, smul_eq_mul, ← ofReal_mul] at hs
  have := ofReal_injective hs
  linarith

/-! ### Gauge transformations -/

/-- A gauge transformation on colour at every place. -/
def gaugeV (g : LatticeSite L → SUN N) : Matrix (Site N L) (Site N L) ℂ := fun p q => if p.1 = q.1 then (g p.1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 else 0

theorem gaugeV_unitary (g : LatticeSite L → SUN N) : gaugeV g * (gaugeV g)ᴴ = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [mul_apply, conjTranspose_apply, gaugeV, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
  by_cases h : x = y
  · subst h
    have hu : ((g x : Matrix (Fin N) (Fin N) ℂ) * (g x : Matrix (Fin N) (Fin N) ℂ)ᴴ) = 1 := (mem_unitaryGroup_iff).1 (g x).2.1
    have := congrFun (congrFun hu i) j
    simp only [mul_apply, conjTranspose_apply] at this
    simp only [if_true, this, one_apply, Prod.mk.injEq, true_and]
  · simp [h, Ne.symm h, one_apply]

theorem hop_gauge (g : LatticeSite L → SUN N) (U : LatticeConfig N L) (μ : Fin 4) : hop (gaugeTransform g U) μ = gaugeV g * hop U μ * (gaugeV g)ᴴ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [mul_apply, conjTranspose_apply, gaugeV, hop, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
  have e : ∀ k, (∑ u, ∑ l, (if x = u then (g x : Matrix (Fin N) (Fin N) ℂ) i l else 0) * (if y = latticeShift u μ then (U u μ : Matrix (Fin N) (Fin N) ℂ) l k else 0)) =
      if y = latticeShift x μ then ((g x : Matrix (Fin N) (Fin N) ℂ) * (U x μ : Matrix (Fin N) (Fin N) ℂ)) i k else 0 := fun k => by
    rw [Finset.sum_eq_single x (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
    by_cases h : y = latticeShift x μ <;> simp [h, mul_apply]
  simp only [e, if_true]
  by_cases h : y = latticeShift x μ
  · subst h
    simp only [if_true, gaugeTransform]
    have hc : ((g x * U x μ * (g (latticeShift x μ))⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) =
        (g x : Matrix (Fin N) (Fin N) ℂ) * (U x μ : Matrix (Fin N) (Fin N) ℂ) * (g (latticeShift x μ) : Matrix (Fin N) (Fin N) ℂ)ᴴ := rfl
    rw [hc, mul_apply]; rfl
  · simp [h]

/-- The gauge transformation on the whole space. -/
def gaugeW (g : LatticeSite L → SUN N) : Matrix (Fin 4 × Site N L) (Fin 4 × Site N L) ℂ := (1 : Spin) ⊗ₖ gaugeV g

theorem gaugeW_unitary (g : LatticeSite L → SUN N) : gaugeW g * (gaugeW g)ᴴ = 1 := by
  rw [gaugeW, conjTranspose_kronecker, ← mul_kronecker_mul, gaugeV_unitary, conjTranspose_one, Matrix.one_mul, one_kronecker_one]

theorem dirac_gauge (m r : ℝ) (g : LatticeSite L → SUN N) (U : LatticeConfig N L) : dirac m r (gaugeTransform g U) = gaugeW g * dirac m r U * (gaugeW g)ᴴ := by
  have e1 : ∀ (A : Spin) (B : Matrix (Site N L) (Site N L) ℂ), gaugeW g * (A ⊗ₖ B) * (gaugeW g)ᴴ = A ⊗ₖ (gaugeV g * B * (gaugeV g)ᴴ) := fun A B => by
    rw [gaugeW, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : ∀ μ, (gaugeV g * hop U μ * (gaugeV g)ᴴ)ᴴ = gaugeV g * (hop U μ)ᴴ * (gaugeV g)ᴴ := fun μ => by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  simp only [dirac, op, hop_gauge, e2, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, gaugeW_unitary, gaugeV_unitary, e1, mul_sub,
    sub_mul]

theorem at_gauge (g : LatticeSite L → SUN N) (x : LatticeSite L) : (at' x : Matrix (Fin 4 × Site N L) (Fin 4 × Site N L) ℂ) * gaugeW g = gaugeW g * at' x := by
  ext ⟨a, u, c⟩ ⟨b, w, d⟩
  simp only [at', gaugeW, diagonal_mul, mul_diagonal, kronecker_apply, gaugeV]
  by_cases h : u = w
  · subst h; ring
  · simp [h]

/-- **The pion's signal does not see a gauge transformation.** -/
theorem pion_gauge (m r : ℝ) (g : LatticeSite L → SUN N) (U : LatticeConfig N L) (x y : LatticeSite L) :
    squares (prop m r (gaugeTransform g U)) x y = squares (prop m r U) x y := by
  have hu := gaugeW_unitary g
  have hu' : (gaugeW g)ᴴ * gaugeW g = 1 := mul_eq_one_comm.1 hu
  have e : prop m r (gaugeTransform g U) = gaugeW g * prop m r U * (gaugeW g)ᴴ := by
    rw [prop, dirac_gauge, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv hu, inv_eq_right_inv hu', mul_assoc]; rfl
  have hc : (gaugeW g)ᴴ * (at' y : Matrix (Fin 4 × Site N L) (Fin 4 × Site N L) ℂ) = at' y * (gaugeW g)ᴴ := by
    have := congrArg conjTranspose (at_gauge g y)
    rw [conjTranspose_mul, conjTranspose_mul, at_herm] at this
    exact this
  have e2 : at' x * prop m r (gaugeTransform g U) * at' y = gaugeW g * (at' x * prop m r U * at' y) * (gaugeW g)ᴴ := by
    rw [e]
    calc at' x * (gaugeW g * prop m r U * (gaugeW g)ᴴ) * at' y = (at' x * gaugeW g) * prop m r U * ((gaugeW g)ᴴ * at' y) := by simp only [mul_assoc]
      _ = _ := by rw [at_gauge, hc]; simp only [mul_assoc]
  have h : ((squares (prop m r (gaugeTransform g U)) x y : ℝ) : ℂ) = squares (prop m r U) x y := by
    rw [← squares_eq, ← squares_eq, e2]
    generalize at' x * prop m r U * at' y = M
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (gaugeW g * M * (gaugeW g)ᴴ * (gaugeW g * (Mᴴ * (gaugeW g)ᴴ))).trace = (gaugeW g * (M * ((gaugeW g)ᴴ * gaugeW g) * Mᴴ * (gaugeW g)ᴴ)).trace := by simp only [mul_assoc]
      _ = _ := by rw [hu', Matrix.mul_one, trace_mul_comm, mul_assoc, hu', Matrix.mul_one]
  exact_mod_cast h

end Lattice

end RH.QuarkPair

end
