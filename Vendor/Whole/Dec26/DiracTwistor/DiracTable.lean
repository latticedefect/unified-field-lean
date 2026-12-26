import Vendor.Whole.Dec26.DiracTwistor.CurvedAlgebra

/-!
# The tables of the spin connection of Kerr's hole

For `DiracKerr.lean`: the null frame, the frame lowered, its partials, and the turning `wC` of the frame, as rational functions of the letters. `alg_lower`, `alg_eta`, and `alg_w0` to `alg_w3` here and in
`DiracTableA`, `DiracTableB`, `DiracTableC`, are identities between them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix

/-! Letters: `r, s, c, a, M` the coordinates and constants, `S = Σ`, `D = Δ`, `R = r − i a c`, `Q = r + i a c`, `i² = −1`. -/

variable (M a r s c S D R Q i : ℂ)

/-- The metric. -/
def gC : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-(1 - 2 * M * r / S), 0, 0, -(2 * M * r * a * s ^ 2 / S); 0, S / D, 0, 0; 0, 0, S, 0;
     -(2 * M * r * a * s ^ 2 / S), 0, 0, s ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * s ^ 2 / S)]

/-- The frame: `l, n, m, m̄`, the four null directions of the twistor. -/
def eC : Fin 4 → Fin 4 → ℂ :=
  ![![(r ^ 2 + a ^ 2) / D, 1, 0, a / D], ![(r ^ 2 + a ^ 2) / S, -(D / S), 0, a / S],
    ![i * a * s / Q, 0, 1 / Q, i / (s * Q)], ![-(i * a * s / R), 0, 1 / R, -(i / (s * R))]]

/-- The frame with the index lowered. -/
def fC : Fin 4 → Fin 4 → ℂ :=
  ![![-1, S / D, 0, a * s ^ 2], ![-(D / S), -1, 0, D * a * s ^ 2 / S],
    ![-(i * a * s / Q), 0, R, i * s * (r ^ 2 + a ^ 2) / Q], ![i * a * s / R, 0, Q, -(i * s * (r ^ 2 + a ^ 2) / R)]]

/-- The partials of the lowered frame: `m`, then the vector, then the component. -/
def dfC : Fin 4 → Fin 4 → Fin 4 → ℂ :=
  ![0,
    ![![0, 2 * r / D - S * (2 * r - 2 * M) / D ^ 2, 0, 0],
      ![-((2 * r - 2 * M) / S - D * (2 * r) / S ^ 2), 0, 0, ((2 * r - 2 * M) / S - D * (2 * r) / S ^ 2) * (a * s ^ 2)],
      ![i * a * s / Q ^ 2, 0, 1, i * s * (2 * r / Q - (r ^ 2 + a ^ 2) / Q ^ 2)], ![-(i * a * s / R ^ 2), 0, 1, -(i * s * (2 * r / R - (r ^ 2 + a ^ 2) / R ^ 2))]],
    ![![0, -(2 * a ^ 2 * c * s) / D, 0, 2 * a * s * c],
      ![-(D * (2 * a ^ 2 * c * s) / S ^ 2), 0, 0, D * a * (2 * s * c / S + s ^ 2 * (2 * a ^ 2 * c * s) / S ^ 2)],
      ![-(i * a * c / Q) - i * a * s * (i * a * s) / Q ^ 2, 0, i * a * s, i * c * (r ^ 2 + a ^ 2) / Q + i * s * (r ^ 2 + a ^ 2) * (i * a * s) / Q ^ 2],
      ![i * a * c / R - i * a * s * (i * a * s) / R ^ 2, 0, -(i * a * s), -(i * c * (r ^ 2 + a ^ 2) / R) + i * s * (r ^ 2 + a ^ 2) * (i * a * s) / R ^ 2]],
    0]

/-- The inner products of the frame: `l · n = −2`, `m · m̄ = 2`. -/
def etaC : Matrix (Fin 4) (Fin 4) ℂ := !![0, -2, 0, 0; -2, 0, 0, 0; 0, 0, 0, 2; 0, 0, 2, 0]

/-- The turning of the frame. -/
def wC : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 0, 0; 0, 0, -(2 * i * a * s / Q ^ 2), 2 * i * a * s / R ^ 2; 0, 2 * i * a * s / Q ^ 2, 0, 0; 0, -(2 * i * a * s / R ^ 2), 0, 0],
    !![0, -(4 * (a ^ 2 * c ^ 2 * (r - M) + M * r ^ 2 - r * a ^ 2) / S ^ 2), 2 * i * a * s / S, -(2 * i * a * s / S);
       4 * (a ^ 2 * c ^ 2 * (r - M) + M * r ^ 2 - r * a ^ 2) / S ^ 2, 0, 0, 0; -(2 * i * a * s / S), 0, 0, -(4 * i * a * c * D / S ^ 2);
       2 * i * a * s / S, 0, 4 * i * a * c * D / S ^ 2, 0],
    !![0, 2 * i * a * s / Q ^ 2, 0, 2 / Q; -(2 * i * a * s / Q ^ 2), 0, 0, -(2 * D / (Q * R ^ 2)); 0, 0, 0, 2 * (r * c + i * a) / (s * Q ^ 2);
       -(2 / Q), 2 * D / (Q * R ^ 2), -(2 * (r * c + i * a) / (s * Q ^ 2)), 0],
    !![0, -(2 * i * a * s / R ^ 2), 2 / R, 0; 2 * i * a * s / R ^ 2, 0, -(2 * D / (R * Q ^ 2)), 0; -(2 / R), 2 * D / (R * Q ^ 2), 0, -(2 * (r * c - i * a) / (s * R ^ 2));
       0, 0, 2 * (r * c - i * a) / (s * R ^ 2), 0]]

/-- `∑ X^m ∂_m (Y♭)_l Z^l` from the tables. -/
def dwC (X Y Z : Fin 4) : ℂ := ∑ m, eC a r s S D R Q i X m * ∑ l, dfC M a r s c S D R Q i m Y l * eC a r s S D R Q i Z l

/-- The turning, computed from the tables. -/
def omC (A B C : Fin 4) : ℂ := 1 / 2 * (dwC M a r s c S D R Q i A B C - dwC M a r s c S D R Q i A C B + dwC M a r s c S D R Q i B A C + dwC M a r s c S D R Q i B C A -
  dwC M a r s c S D R Q i C A B - dwC M a r s c S D R Q i C B A)

variable {M a r s c S D R Q i}

macro "ctab" : tactic => `(tactic| simp only [omC, dwC, gC, eC, fC, dfC, etaC, wC, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply, Matrix.empty_val', Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, sub_self,
    mul_one, one_mul])

/-- Closes a polynomial identity in `r, a, c, s, M, i` modulo `i² = −1` and `s² = 1 − c²`. -/
theorem i_pows (hi : i ^ 2 = -1) : i ^ 3 = -i ∧ i ^ 4 = 1 ∧ i ^ 5 = i ∧ i ^ 6 = -1 ∧ i ^ 7 = -i ∧ i ^ 8 = 1 :=
  ⟨by linear_combination i * hi, by linear_combination (i ^ 2 - 1) * hi, by linear_combination (i ^ 3 - i) * hi, by linear_combination (i ^ 4 - i ^ 2 + 1) * hi,
    by linear_combination (i ^ 5 - i ^ 3 + i) * hi, by linear_combination (i ^ 6 - i ^ 4 + i ^ 2 - 1) * hi⟩

theorem s_pows (hc : c ^ 2 = 1 - s ^ 2) : s ^ 2 = 1 - c ^ 2 ∧ s ^ 3 = s * (1 - c ^ 2) ∧ s ^ 4 = (1 - c ^ 2) ^ 2 ∧ s ^ 5 = s * (1 - c ^ 2) ^ 2 ∧ s ^ 6 = (1 - c ^ 2) ^ 3 := by
  have h : s ^ 2 = 1 - c ^ 2 := by rw [hc]; ring
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [← h]; ring
  · rw [← h]; ring
  · rw [← h]; ring
  · rw [← h]; ring

set_option hygiene false in
macro "red" : tactic => `(tactic| (obtain ⟨i3, i4, i5, i6, i7, i8⟩ := i_pows hi; obtain ⟨s2, s3, s4, s5, s6⟩ := s_pows hc
                                   simp only [hD, hS, hR, hQ]; ring_nf; simp only [hi, i3, i4, i5, i6, i7, i8, s2, s3, s4, s5, s6]; ring1))

set_option hygiene false in
macro "cfin" : tactic => `(tactic| first | (ctab; done) | (ctab; ring1) | (clear hS hR hQ hi hc hR0 hQ0; ctab; field_simp; rw [hD, hS']; ring1) | (ctab; field_simp; red) | (subst hS; ctab; field_simp; grind))

section

variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hR0 : R ≠ 0) (hQ0 : Q ≠ 0) (hi : i ^ 2 = -1) (hR : R = r - i * a * c) (hQ : Q = r + i * a * c)
    (hS : S = R * Q) (hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hc : c ^ 2 = 1 - s ^ 2)
include hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc

theorem alg_lower : ∀ A l : Fin 4, ∑ k, eC a r s S D R Q i A k * gC M a r s S D k l = fC a r s S D R Q i A l := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> first | cfin | (ctab; field_simp; done) | (ctab; field_simp; linear_combination hS)

theorem alg_eta : ∀ A B : Fin 4, ∑ l, fC a r s S D R Q i A l * eC a r s S D R Q i B l = etaC A B := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> cfin

theorem alg_w0 : ∀ B C : Fin 4, omC M a r s c S D R Q i 0 B C = wC M a r s c S D R Q i 0 B C := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> cfin

end

end RH.DiracTwistor
