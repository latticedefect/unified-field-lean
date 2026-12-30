import Vendor.Whole.Dec30.ThesisDirac.GoldenClock
import Vendor.Whole.Dec30.ThesisDirac.RestClock
import Vendor.Whole.Dec13.PhaseIndependence.GoldenWick
import Vendor.Whole.Dec27.DefectClimb.QuarkPair

/-!
# The golden plane carries Dirac's matrices: what commutes with the step at 2 reads the hand and never exchanges the hands

Tom, 2026-12-30: "dirac"; "should be a focus here from the thesis mechanism to the mateh we have here on dirac". Third file of the folder.

**The thesis.** §10.3.3 makes Dirac's matrices from a chirality block times a spin block. §10.1.3 calls the golden pair `{1/φ, −φ}` the electron's chirality pair. §10.3.3 compares it with `γ⁵` after summing the cells over the three
colours; there it is a projector of rank one and not `σ_z`, and the two "need an explicit map before their physical roles can be identified". Here the comparison is made on the plane itself, without that sum.

**What the tree had**, used by name: `RH.DiracTwistor.gam`, which is the thesis's set of matrices word for word, and on which its flat twistor fields, Dirac's sea and the quark on the links are built; the hand `RH.QuarkPair.hand`; the
golden qubit; the angle `RH.PhaseIndependence.theta5 = arctan 2`, whose cosine is `tanh (log φ)`.

* `gam_zero`, `gam_succ`, `g5_eq`: the tree's matrices are a qubit times a spin: `γ⁰ = σ_x`, `γᵏ = σ_zσ_x ⊗ σ_k`, `γ⁵ = σ_z`.
* **`gold_eq`**, **`gold5_eq`**: turned through `½θ₅` they are the same set made of the golden qubit: `γ⁰ = X`, `γ⁵ = Z`; the `γᵏ` stay as they are, since `ZX = σ_zσ_x`. `gold_clifford`; **`gold_ham`**: Dirac's energy carries over.
  `tilt_never_closes`: no number of these turns comes round.
* **`flip_reads_hand`**: on the golden plane `T₂ = (√5 γ⁵ − 1)/2`. **`four_is_mirror`**: `T₄ = γ⁰T₂γ⁰`, and `γ⁰` exchanges the hands (`mirror_hand`).
* **`hecke_on_hands`**: whatever commutes with `B₂(167)` is `a + bγ⁵` there. **`no_hecke_mass_term`**: so if it anticommutes with `γ⁵`, as the term `mγ⁰` of Dirac's energy does, it is zero.
* **`lap_on_hands`**: the thesis sets a mass squared in proportion to `3 − λ` (§10.3.2b). That is `7/2 − (√5/2)γ⁵`: it gives the two hands different values, `3 − φ⁻¹` and `3 + φ` (`wave_values`), whose product is 11 (`wave_masses`).
* **`two_masses`**: a mass term in Dirac's energy anticommutes with the three `γ⁰γᵏ`. No such matrix has `3 − B₂` for its square.
* **`turn_with_spin`**, **`turn_against_spin`**: the turn of `RestClock.lean` that takes a moving electron to the form at rest is a turn of this plane, by `−θ` for the spin along the motion and by `θ` for the spin against it.

**What it teaches.** With the golden pair read as the two hands, the Hecke operators are the ones that keep the hands apart. The term of Dirac's energy that joins them is not among them. What does exchange the two waves is made by colour:
the step at 2 split by the colour of the cell (`RH.ThesisDirac.colour_turns`), or a link's phase. And two readings that one could combine exclude each other: that the golden pair is the two hands of one
electron (§10.1.3), and that its mass squared is `3 − B₂` (§10.3.2b, which gives each wave of the cells a mass of its own). Dirac's equation asks for one mass on both hands.

**Triviality check.** Two sets of Dirac matrices are always related by a matrix (Pauli). Here it is a turn, but the angle depends on the order and the signs of the basis `gold1`, `gold2`, and any plane with a symmetric block that is not a multiple
of one would give such a map at an angle of its own. `flip_reads_hand` is `A = (√5 Z − 1)/2`. `no_hecke_mass_term` is that what commutes and anticommutes with an involution is zero. `two_masses` is that the square of such a term has no `γ⁵` in it. The content is `hecke_on_hands`, about the 15 cells.
**Readings, not theorems**: that the golden pair is the electron's two hands (`gold5` is defined as `Z`); that the plane's index is the thesis's chirality index (its block is on the cells 0 and 1, the golden vectors on 4, 6, 7 and 8); the spin
factor, which is put in.

What is not here: a mass, or a reason for one; space, which is in `FccDirac.lean`; the electron's own level, 197 in the thesis, where it has a line and not a plane.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden RH.DiracTwistor RH.SpinSlip
open scoped Kronecker

/-! ## Four components as the golden qubit times a spin -/

/-- A golden matrix times a spin matrix, on four components: the first index is the golden one. -/
def tens (P Q : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ Q)

theorem tens_mul (P P' Q Q' : Matrix (Fin 2) (Fin 2) ℂ) : tens P Q * tens P' Q' = tens (P * P') (Q * Q') := by
  rw [tens, tens, tens, Matrix.mul_kronecker_mul, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]

theorem tens_one : tens 1 1 = 1 := by simp [tens]

theorem tens_add (P P' Q : Matrix (Fin 2) (Fin 2) ℂ) : tens (P + P') Q = tens P Q + tens P' Q := by
  ext i j; simp [tens, add_mul]

theorem tens_smul (c : ℂ) (P Q : Matrix (Fin 2) (Fin 2) ℂ) : tens (c • P) Q = c • tens P Q := by
  ext i j; simp [tens, mul_assoc]

/-- A real golden matrix read over `ℂ`. -/
abbrev toC (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ := P.map Complex.ofRealHom

theorem toC_mul (P Q : Matrix (Fin 2) (Fin 2) ℝ) : toC (P * Q) = toC P * toC Q := Matrix.map_mul

theorem toC_one : toC 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The three spin matrices. -/
def sig : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The cell frame's own pair: `σ_x` and `σ_z`. -/
def sx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def sz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The hand, `γ⁵ = diag(1, 1, −1, −1)`: the tree's `RH.QuarkPair.hand` with the other sign. -/
def g5 : Matrix (Fin 4) (Fin 4) ℂ := -RH.QuarkPair.hand

/-! ## The thesis's matrices are the tree's -/

theorem gam_zero : gam 0 = tens (toC sx) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gam, tens, sx, finProdFinEquiv, Fin.divNat, Fin.modNat]

theorem g5_eq : g5 = tens (toC sz) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g5, RH.QuarkPair.hand, tens, sz, finProdFinEquiv, Fin.divNat, Fin.modNat]

theorem gam_succ (k : Fin 3) : gam k.succ = tens (toC (sz * sx)) (sig k) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gam, tens, sx, sz, sig, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-! ## Dirac's matrices on the golden plane -/

/-- Dirac's matrices made of the golden qubit: `γ⁰ = X`, `γᵏ = ZX ⊗ σ_k`. -/
def gold : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := Fin.cons (tens (toC gX) 1) fun k => tens (toC (gZ * gX)) (sig k)

/-- The golden hand: `γ⁵ = Z`. -/
def gold5 : Matrix (Fin 4) (Fin 4) ℂ := tens (toC gZ) 1

/-- The angle of the turn: half of `θ₅ = arctan 2`, the golden Wick angle of the tree (`tanh (log φ) = cos θ₅`). -/
def tilt : ℝ := RH.PhaseIndependence.theta5 / 2

theorem tilt_cos : Real.cos (2 * tilt) = (Real.sqrt 5)⁻¹ := by
  rw [tilt, mul_div_cancel₀ _ two_ne_zero, RH.PhaseIndependence.cos_theta5, one_div]

theorem tilt_sin : Real.sin (2 * tilt) = 2 * (Real.sqrt 5)⁻¹ := by
  rw [tilt, mul_div_cancel₀ _ two_ne_zero, RH.PhaseIndependence.theta5_eq_arctan_two, Real.sin_arctan,
    show Real.sqrt (1 + 2 ^ 2) = Real.sqrt 5 by norm_num, div_eq_mul_inv]

/-- **The two frames never come round**: no number of such turns closes, because `θ₅` is not a rational multiple of `π`. -/
theorem tilt_never_closes {n : ℕ} (hn : n ≠ 0) : clock (n * tilt) ≠ 1 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [clock] at h0
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).1 h0
  refine RH.PhaseIndependence.theta5_div_pi_not_rat ⟨4 * z / n, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [tilt] at hz
  push_cast
  field_simp
  linarith

theorem clock_sz (θ : ℝ) : clock θ * sz * clock (-θ) = Real.cos (2 * θ) • sz + Real.sin (2 * θ) • sx := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, sx, sz, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul] <;> nlinarith [h]

theorem clock_sx (θ : ℝ) : clock θ * sx * clock (-θ) = Real.cos (2 * θ) • sx - Real.sin (2 * θ) • sz := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, sx, sz, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul, Real.sin_two_mul] <;> nlinarith [h]

/-- The cell frame's `σ_z`, turned back by the tilt, is the golden energy. -/
theorem tilt_sz : clock (-tilt) * sz * clock tilt = gZ := by
  have h := clock_sz (-tilt)
  rw [neg_neg, mul_neg, Real.cos_neg, Real.sin_neg, tilt_cos, tilt_sin] at h
  rw [h, gZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sz] <;> ring

theorem tilt_sx : clock (-tilt) * sx * clock tilt = gX := by
  have h := clock_sx (-tilt)
  rw [neg_neg, mul_neg, Real.cos_neg, Real.sin_neg, tilt_cos, tilt_sin] at h
  rw [h, gX_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sz] <;> ring

/-- The clock on four components. -/
def clock4 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := tens (toC (clock θ)) 1

theorem clock4_tens (θ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    clock4 (-θ) * tens (toC P) Q * clock4 θ = tens (toC (clock (-θ) * P * clock θ)) Q := by
  rw [clock4, clock4, tens_mul, tens_mul, one_mul, mul_one, toC_mul, toC_mul]

/-- **The golden plane carries the tree's Dirac matrices**: they are one set, seen from two frames that differ by a turn of the clock
through `½ θ₅ = ½ arctan 2`. -/
theorem gold_eq (μ : Fin 4) : clock4 (-tilt) * gam μ * clock4 tilt = gold μ := by
  refine Fin.cases ?_ (fun k => ?_) μ
  · rw [gam_zero, clock4_tens, tilt_sx]; rfl
  · rw [gam_succ, clock4_tens]
    have : clock (-tilt) * (sz * sx) * clock tilt = gZ * gX := by
      rw [← tilt_sz, ← tilt_sx]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (clock tilt) (clock (-tilt)), clock_mul_neg, one_mul]
    rw [this]; rfl

theorem gold5_eq : clock4 (-tilt) * g5 * clock4 tilt = gold5 := by rw [g5_eq, clock4_tens, tilt_sz]; rfl

theorem clock4_mul_neg (θ : ℝ) : clock4 θ * clock4 (-θ) = 1 := by
  rw [clock4, clock4, tens_mul, one_mul, ← toC_mul, clock_mul_neg, toC_one, tens_one]

/-- So they obey Clifford's relations for one time and three spaces. -/
theorem gold_clifford (μ ν : Fin 4) :
    gold μ * gold ν + gold ν * gold μ = (if μ = ν then (if μ = 0 then 2 else -2) else 0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have key : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ, clock4 (-tilt) * A * clock4 tilt * (clock4 (-tilt) * B * clock4 tilt) =
      clock4 (-tilt) * (A * B) * clock4 tilt := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (clock4 tilt) (clock4 (-tilt)), clock4_mul_neg, one_mul]
  have h1 : clock4 (-tilt) * clock4 tilt = 1 := by simpa using clock4_mul_neg (-tilt)
  rw [← gold_eq, ← gold_eq, key, key, ← add_mul, ← mul_add, gam_clifford, mul_smul_comm, smul_mul_assoc, mul_one, h1]

/-- **Dirac's energy on the golden plane** is the tree's `ham`, seen from the turned frame. So its square, its sea and its states carry over. -/
theorem gold_ham (m : ℝ) (p : Fin 3 → ℝ) : clock4 (-tilt) * ham m p * clock4 tilt =
    gold 0 * ((m : ℂ) • 1 + ((p 0 : ℂ) • gold 1 + (p 1 : ℂ) • gold 2 + (p 2 : ℂ) • gold 3)) := by
  have h1 : clock4 (-tilt) * clock4 tilt = 1 := by simpa using clock4_mul_neg (-tilt)
  have key : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ, clock4 (-tilt) * (A * B) * clock4 tilt =
      clock4 (-tilt) * A * clock4 tilt * (clock4 (-tilt) * B * clock4 tilt) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (clock4 tilt) (clock4 (-tilt)), clock4_mul_neg, one_mul]
  rw [ham, key, gold_eq]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h1, gold_eq]

/-! ## The step at 2 reads the hand -/

/-- An operator of the golden plane, on the electron's four components. -/
def onHands (C : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℂ := tens (toC C) 1

/-- **The step at 2 reads the hand**: `T₂ = (√5 γ⁵ − 1)/2` on the golden plane. -/
theorem flip_reads_hand : onHands gAr = (1 / 2 : ℂ) • (((Real.sqrt 5 : ℝ) : ℂ) • gold5 - 1) := by
  have e : toC gAr = (1 / 2 : ℂ) • (((Real.sqrt 5 : ℝ) : ℂ) • toC gZ + (-1 : ℂ) • 1) := by
    rw [gAr_eq_Z]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [onHands, e, tens_smul, tens_add, tens_smul, tens_smul, tens_one, gold5, neg_one_smul, sub_eq_add_neg]

/-- **`T₄` is the mirror image of `T₂`**: `T₄ = γ⁰ T₂ γ⁰`. -/
theorem four_is_mirror : onHands ((heckePowM 2 goldBlock 2).map (Int.castRingHom ℝ)) = gold 0 * onHands gAr * gold 0 := by
  rw [T4_eq_conj, onHands, onHands, show gold 0 = tens (toC gX) 1 from rfl, tens_mul, tens_mul, one_mul, one_mul, toC_mul, toC_mul]

/-- The mirror exchanges the hands. -/
theorem mirror_hand : gold 0 * gold5 = -(gold5 * gold 0) := by
  have h : gX * gZ = -(gZ * gX) := eq_neg_of_add_eq_zero_right Z_anticomm_X
  have hc : toC (gX * gZ) = (-1 : ℂ) • toC (gZ * gX) := by
    rw [h]; ext i j
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, map_neg, smul_eq_mul, neg_one_mul]
  rw [show gold 0 = tens (toC gX) 1 from rfl, gold5, tens_mul, tens_mul, ← toC_mul, ← toC_mul, hc, tens_smul, neg_one_smul]

/-- **What commutes with the step at 2 is `a + bγ⁵` on the golden plane.** -/
theorem hecke_on_hands {T : Matrix (Fin 15) (Fin 15) ℝ} (hT : T * flipR = flipR * T) :
    ∃ a b : ℝ, T * plane = plane * (a • 1 + b • gZ) ∧ onHands (a • 1 + b • gZ) = (a : ℂ) • 1 + (b : ℂ) • gold5 := by
  obtain ⟨a, b, h⟩ := hecke_plane hT
  refine ⟨a, b, h, ?_⟩
  have e : toC (a • 1 + b • gZ) = (a : ℂ) • 1 + (b : ℂ) • toC gZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [onHands, e, tens_add, tens_smul, tens_smul, tens_one, gold5]

/-- **None of them is the term `mγ⁰` of Dirac's energy.** That term anticommutes with `γ⁵`; what commutes with the step at 2 and does so too is zero on the plane. -/
theorem no_hecke_mass_term {T : Matrix (Fin 15) (Fin 15) ℝ} {C : Matrix (Fin 2) (Fin 2) ℝ} (hT : T * flipR = flipR * T)
    (hC : T * plane = plane * C) (hm : onHands C * gold5 = -(gold5 * onHands C)) : C = 0 := by
  have hm' : C * gZ = -(gZ * C) := by
    rw [onHands, gold5, tens_mul, tens_mul, one_mul, ← toC_mul, ← toC_mul] at hm
    ext i j
    have h := congrFun (congrFun hm (finProdFinEquiv (i, (0 : Fin 2)))) (finProdFinEquiv (j, (0 : Fin 2)))
    simp only [tens, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.neg_apply, Matrix.one_apply_eq,
      mul_one, Matrix.map_apply] at h
    have h' : (((C * gZ) i j : ℝ) : ℂ) = ((-(gZ * C) i j : ℝ) : ℂ) := by simpa using h
    exact_mod_cast h'
  have h := commutes_on_plane hT hC
  rw [h] at hm'
  have h0 : gZ * C = 0 := by
    have : (2 : ℝ) • (gZ * C) = 0 := by rw [two_smul]; nth_rewrite 1 [hm']; exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  calc C = gZ * gZ * C := by rw [Z_sq, one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h0, mul_zero]

/-- **The thesis's own mass operator keeps the hands**: `3 − B₂` is `7/2 − (√5/2) γ⁵` on the golden plane. -/
theorem lap_on_hands : onHands ((3 : ℝ) • 1 - gAr) = (7 / 2 : ℂ) • 1 - (((Real.sqrt 5 : ℝ) : ℂ) / 2) • gold5 := by
  have e : toC ((3 : ℝ) • 1 - gAr) = (7 / 2 : ℂ) • 1 + (-(((Real.sqrt 5 : ℝ) : ℂ) / 2)) • toC gZ := by
    rw [gAr_eq_Z]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [onHands, e, tens_add, tens_smul, tens_smul, tens_one, gold5, neg_smul, sub_eq_add_neg]

/-- Its two values, `3 − φ⁻¹` and `3 + φ`: they are the roots of `x² − 7x + 11`. -/
theorem wave_masses : (3 - Real.goldenRatio⁻¹) + (3 + Real.goldenRatio) = 7 ∧ (3 - Real.goldenRatio⁻¹) * (3 + Real.goldenRatio) = 11 := by
  have h : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    symm; apply eq_inv_of_mul_eq_one_left; linear_combination Real.goldenRatio_sq
  rw [h]
  constructor
  · ring
  · linear_combination (-1 : ℝ) * Real.goldenRatio_sq

/-- They are the values of `3 − B₂` on the two golden waves `(φ, −1)` and `(1, φ)`. -/
theorem wave_values : ((3 : ℝ) • 1 - gAr) *ᵥ goldVec = (3 - Real.goldenRatio⁻¹) • goldVec ∧
    ((3 : ℝ) • 1 - gAr) *ᵥ ![1, Real.goldenRatio] = (3 + Real.goldenRatio) • ![1, Real.goldenRatio] := by
  constructor
  · rw [Matrix.sub_mulVec, gAr_goldVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  · have h : gAr *ᵥ ![1, Real.goldenRatio] = -Real.goldenRatio • ![1, Real.goldenRatio] := by
      rw [gAr_lit]; funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [Real.goldenRatio_sq]
    rw [Matrix.sub_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul, sub_neg_eq_add, add_smul]

theorem gold5_sq : gold5 * gold5 = 1 := by
  have : toC gZ * toC gZ = 1 := by rw [← toC_mul, Z_sq, toC_one]
  rw [gold5, tens_mul, this, one_mul, tens_one]

theorem gold5_trace : gold5.trace = 0 := by
  have h : gZ 0 0 + gZ 1 1 = 0 := by rw [gZ_eq]; simp
  have h' : (gZ 0 0 : ℂ) + gZ 1 1 = 0 := by exact_mod_cast h
  simp only [gold5, tens, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
  simp [finProdFinEquiv, Fin.divNat, Fin.modNat]
  linear_combination 2 * h'

theorem gold_alpha (k : Fin 3) : gold 0 * gold k.succ = -tens (toC gZ) (sig k) := by
  have h : gX * (gZ * gX) = -gZ := by
    have h1 : gZ * gX = -(gX * gZ) := eq_neg_of_add_eq_zero_left Z_anticomm_X
    rw [h1, mul_neg, ← Matrix.mul_assoc, X_sq, Matrix.one_mul]
  show tens (toC gX) 1 * tens (toC (gZ * gX)) (sig k) = _
  rw [tens_mul, one_mul, ← toC_mul, h]; ext i j; simp [tens]

/-- **The two masses exclude each other.** A mass term in Dirac's energy anticommutes with the three `γ⁰γᵏ` of the motion. No such matrix on the golden plane has the thesis's `3 − B₂` for its square. So with the golden pair as the
two hands of one electron, its mass squared is not `3 − B₂`. -/
theorem two_masses {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : ∀ k : Fin 3, M * (gold 0 * gold k.succ) = -(gold 0 * gold k.succ * M)) :
    M * M ≠ onHands ((3 : ℝ) • 1 - gAr) := by
  intro h
  have h3 : gold 0 * gold (0 : Fin 3).succ * (gold 0 * gold (1 : Fin 3).succ) * (gold 0 * gold (2 : Fin 3).succ) = -Complex.I • gold5 := by
    have hs : sig 0 * sig 1 * sig 2 = Complex.I • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sig, Matrix.mul_apply, Fin.sum_univ_two]
    have hz : toC gZ * toC gZ * toC gZ = toC gZ := by rw [← toC_mul, Z_sq, toC_one, one_mul]
    rw [gold_alpha, gold_alpha, gold_alpha, neg_mul_neg, tens_mul, mul_neg, tens_mul, hz, hs, gold5]
    ext i j; simp [tens]; ring
  have h5 : M * gold5 = -(gold5 * M) := by
    have e : M * (-Complex.I • gold5) = -(-Complex.I • gold5 * M) := by
      rw [← h3]
      calc M * (gold 0 * gold (0 : Fin 3).succ * (gold 0 * gold (1 : Fin 3).succ) * (gold 0 * gold (2 : Fin 3).succ))
          = M * (gold 0 * gold (0 : Fin 3).succ) * (gold 0 * gold (1 : Fin 3).succ) * (gold 0 * gold (2 : Fin 3).succ) := by simp only [Matrix.mul_assoc]
        _ = -(gold 0 * gold (0 : Fin 3).succ * (gold 0 * gold (1 : Fin 3).succ) * (gold 0 * gold (2 : Fin 3).succ) * M) := by
          rw [hM, neg_mul, Matrix.mul_assoc _ M, hM, mul_neg, neg_neg, Matrix.mul_assoc _ _ (gold 0 * gold (2 : Fin 3).succ), Matrix.mul_assoc _ M, hM]
          simp only [mul_neg, Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at e
    exact smul_right_injective _ (neg_ne_zero.2 Complex.I_ne_zero) e
  have t0 : (M * M * gold5).trace = 0 := by
    have : (M * M * gold5).trace = -(M * M * gold5).trace := by
      calc (M * M * gold5).trace = -(M * (gold5 * M)).trace := by rw [Matrix.mul_assoc, h5, mul_neg, Matrix.trace_neg]
        _ = -(M * M * gold5).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (M * gold5) M, ← Matrix.mul_assoc]
    linear_combination (1 / 2 : ℂ) * this
  rw [h, lap_on_hands, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, gold5_sq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, gold5_trace, Matrix.trace_one,
    Fintype.card_fin, smul_zero, zero_sub, smul_eq_mul] at t0
  have hs : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 5 ≠ 0)
  apply hs
  push_cast at t0
  linear_combination (-1 / 2 : ℂ) * t0

/-! ## The turn to rest, on this plane -/

/-- The spin along `n`. -/
def spin (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (n 0 : ℂ) • sig 0 + (n 1 : ℂ) • sig 1 + (n 2 : ℂ) • sig 2

/-- The generator of the turn is minus the clock's quarter turn times the spin along the motion. -/
theorem along_eq (n : Fin 3 → ℝ) : along n = -tens (toC J) (spin n) := by
  have hJ : sz * sx = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [sz, sx, J]
  have h : ∀ k : Fin 3, gam k.succ = -tens (toC J) (sig k) := by
    intro k; rw [gam_succ, hJ]; ext i j; simp [tens]
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl] at h0 h1 h2
  rw [along, h0, h1, h2, spin]
  ext i j; simp [tens]; ring

private theorem turn_spin {n : Fin 3 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ} (h : spin n * Q = (s : ℂ) • Q) (hs : s = 1 ∨ s = -1) (θ : ℝ) :
    turn n θ * tens 1 Q = tens (toC (clock (-(s * θ)))) Q := by
  have e : toC (clock (-(s * θ))) = (Real.cos θ : ℂ) • 1 + (-(s : ℂ) * Real.sin θ) • toC J := by
    rcases hs with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [clock, J]
  rw [turn, along_eq, e, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, neg_mul, tens_mul, mul_one, h, tens_add, tens_smul, tens_smul]
  ext i j; simp [tens]; ring

/-- **For the spin along the motion the turn to rest is the clock's turn by `−θ`.** -/
theorem turn_with_spin {n : Fin 3 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℂ} (h : spin n * Q = Q) (θ : ℝ) :
    turn n θ * tens 1 Q = tens (toC (clock (-θ))) Q := by
  simpa using turn_spin (s := 1) (by simpa using h) (Or.inl rfl) θ

/-- **For the spin against it, by `θ`.** So one turn of the clock cannot serve both. -/
theorem turn_against_spin {n : Fin 3 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℂ} (h : spin n * Q = -Q) (θ : ℝ) :
    turn n θ * tens 1 Q = tens (toC (clock θ)) Q := by
  simpa using turn_spin (s := -1) (by simpa using h) (Or.inr rfl) θ

end RH.ThesisDirac
