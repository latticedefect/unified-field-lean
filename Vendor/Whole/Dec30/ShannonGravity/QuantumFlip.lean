import Vendor.Whole.Dec30.ShannonGravity.Oscillators
import Vendor.Whole.Dec30.ShannonGravity.FlipIsJ

/-!
# The quantum ring with the flip: its energy comes in whole flips, and the flip lifts the vacuum

Tom, 2026-12-31: "Yes, quantum"; "everything is really small here and quantized but that it"; "h/2=j"; "there is vaccume energy".

The ring of `Travel.lean`, `N = n + 1` cells on the line of the two horizons, as quantum particles (`Oscillators.lean`), with the flip in one link (`σ = −1`) or without it (`σ = 1`).

* **`springs_are_the_ring`**: the potential is `½c²` times the springs of the ring with the flip in it (`couplingLink (flipAt …)`), nothing put in by hand.
* **`ring_mode`**: `e^{iqj}` is a wave of it when it closes as the ring does; with the flip `q = (2k + 1)π/N`, of the frequency `freq c n k` of `Travel.lean`.
* **`whole_flips`**: the lowest bell has the energy `ħc / sin(π/2N)`, half a quantum for every wave. Above it, for every list of waves, there is a state that is not zero whose energy is more by exactly one `(h/2) · (flips of a cell in a unit of time)` for each wave in the list, `h = 2πħ`; and the flip of all cells gives it the sign `−1` to
  the number in the list. So the energy counts flips, in units of `h/2` times their rate, and the sign says whether the count is even or odd. Planck's rule is not put in: it is `planck`, from `[∂, x] = 1`.
* **`flip_lifts_the_vacuum`**: with no wave on it at all, the ring with the flip has more energy than the ring without it, by `ħc tan(π/4N)`: the bells of the two rings. **`lift_is_an_eighth`**: that is `h/8` times the number of times light goes round in a unit of time, as the ring gets fine.

**Triviality check.** It is the textbook oscillator on the half waves of `Travel.lean`; the lift is the known difference of the Casimir energies of a circle of length `L`, `πħc/12L` with a sign and `−πħc/6L` without, here on the lattice and exact. What the flip does is the `½` in `h/2`: it makes the waves half waves.

What is not here: that the bell of the ring without the flip is a state of finite norm (it is not: that ring can drift as a whole at no cost, the ring with the flip cannot, `cannot_stand`); the ring of shapes off the line of the horizons, where the springs are not harmonic; that these are all the levels and that the bell is the least energy (textbook, not proved here); matter's turn as a quantum of this ring.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.QuantumFlip

open Finset RH.Oscillators RH.Travel Filter Topology
open scoped ComplexConjugate
open RH.GravityLaw.UnfoldedLattice (couplingLink)
open RH.GravityLaw.RootIILimit (vert)
open RH.FrobeniusAxes (planckH)

variable {n : ℕ}

/-! ## 1. The springs of the ring -/

/-- The sign of a link: `σ` in the last one. -/
def sgn (σ : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ := if j = Fin.last n then σ else 1

/-- The stretch of the springs. -/
def B (σ : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun j l => (if l = j then 1 else 0) - (if l = finRotate (n + 1) j then sgn σ n j else 0)

/-- The springs. -/
def M (σ : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (B σ n).transpose * B σ n

theorem B_apply (σ : ℝ) (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ∑ l, B σ n j l * x l = x j - sgn σ n j * x (finRotate (n + 1) j) := by
  simp only [B, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The form of the springs is the sum of the squares of the stretches. -/
theorem M_form (σ : ℝ) (x : Fin (n + 1) → ℝ) : ∑ i, ∑ j, M σ n i j * (x i * x j) = ∑ k, (x k - sgn σ n k * x (finRotate (n + 1) k)) ^ 2 := by
  have h : ∀ k, (x k - sgn σ n k * x (finRotate (n + 1) k)) ^ 2 = ∑ i, ∑ j, B σ n k i * B σ n k j * (x i * x j) := fun k => by
    rw [← B_apply, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h, M, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]

/-- The springs on a state. -/
theorem Spr_form (σ : ℝ) (F : Sm (Fin (n + 1))) (x : Fin (n + 1) → ℝ) : (Spr (M σ n) F).1 x = ((∑ k, (x k - sgn σ n k * x (finRotate (n + 1) k)) ^ 2 : ℝ) : ℂ) * F.1 x := by
  have h3 : Spr (M σ n) F = ∑ i, ∑ j, (M σ n i j : ℂ) • (X i * X j) F := by simp only [Spr, LinearMap.sum_apply, LinearMap.smul_apply]
  have h4 : ((∑ i, ∑ j, (M σ n i j : ℂ) • (X i * X j) F : Sm (Fin (n + 1))) : (Fin (n + 1) → ℝ) → ℂ) x = ∑ i, ∑ j, (M σ n i j : ℂ) * ((x i : ℂ) * ((x j : ℂ) * F.1 x)) := by
    simp only [Submodule.coe_sum, Finset.sum_apply]; rfl
  rw [← M_form, h3, h4]
  push_cast
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem potential {σ : ℝ} {E : ℝ} (c : ℝ) (F : Sm (Fin (n + 1))) (x : Fin (n + 1) → ℝ) (h1 : E = ∑ k, (x k - sgn σ n k * x (finRotate (n + 1) k)) ^ 2) :
    ((((c : ℂ) ^ 2 / 2) • Spr (M σ n)) F).1 x = ((c ^ 2 / 2 * E : ℝ) : ℂ) * F.1 x := by
  show ((c : ℂ) ^ 2 / 2) * (Spr (M σ n) F).1 x = _
  rw [Spr_form, h1]; push_cast; ring

/-- **The potential is the springs of the ring**: with the flip in one link for `σ = −1`, without it for `σ = 1`. -/
theorem springs_are_the_ring (c : ℝ) (F : Sm (Fin (n + 1))) (x : Fin (n + 1) → ℝ) :
    ((((c : ℂ) ^ 2 / 2) • Spr (M (-1) n)) F).1 x = ((c ^ 2 / 2 * couplingLink (flipAt n (Fin.last n)) (fun j => vert (x j)) : ℝ) : ℂ) * F.1 x ∧
      ((((c : ℂ) ^ 2 / 2) • Spr (M 1 n)) F).1 x = ((c ^ 2 / 2 * couplingLink (fun _ : Fin (n + 1) => 1) (fun j => vert (x j)) : ℝ) : ℂ) * F.1 x := by
  constructor
  · refine potential c F x ?_
    rw [couplingLink]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = Fin.last n
    · simp only [flipAt, sgn, if_pos h, flip_vert, dist_vert, sq_abs]; ring
    · simp only [flipAt, sgn, if_neg h, one_smul, dist_vert, sq_abs]; ring
  · refine potential c F x ?_
    rw [couplingLink]
    exact Finset.sum_congr rfl fun j _ => by simp only [sgn, ite_self, one_smul, dist_vert, sq_abs]; ring

/-! ## 2. The waves of the ring -/

/-- The stretch of a field that closes as the ring does, in the link and against it. -/
theorem B_right {σ : ℝ} {φ : ℤ → ℂ} (hs : ∀ m, φ (m + (n + 1 : ℕ)) = σ * φ m) (j : Fin (n + 1)) : ∑ l, (B σ n j l : ℂ) * φ ((l : ℕ) : ℤ) = φ ((j : ℕ) : ℤ) - φ (((j : ℕ) : ℤ) + 1) := by
  have h : ∑ l, (B σ n j l : ℂ) * φ ((l : ℕ) : ℤ) = φ ((j : ℕ) : ℤ) - (sgn σ n j : ℂ) * φ ((finRotate (n + 1) j : ℕ) : ℤ) := by
    simp only [B, Matrix.of_apply, Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h]
  congr 1
  by_cases hj : j = Fin.last n
  · subst hj
    have h1 := hs 0
    rw [sgn, if_pos rfl, finRotate_last, Fin.val_zero, Nat.cast_zero, Fin.val_last]
    have e : (n : ℤ) + 1 = 0 + (n + 1 : ℕ) := by push_cast; ring
    rw [e, h1]
  · rw [sgn, if_neg hj, coe_finRotate_of_ne_last hj]; push_cast; ring

theorem B_left {σ : ℝ} {φ : ℤ → ℂ} (hs : ∀ m, φ (m + (n + 1 : ℕ)) = σ * φ m) (hσ : σ * σ = 1) (i : Fin (n + 1)) : ∑ j, (B σ n j i : ℂ) * φ ((j : ℕ) : ℤ) = φ ((i : ℕ) : ℤ) - φ (((i : ℕ) : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := (finRotate (n + 1)).surjective i
  have h : ∑ j, (B σ n j (finRotate (n + 1) k) : ℂ) * φ ((j : ℕ) : ℤ) = φ ((finRotate (n + 1) k : ℕ) : ℤ) - (sgn σ n k : ℂ) * φ ((k : ℕ) : ℤ) := by
    simp only [B, Matrix.of_apply, Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, (finRotate (n + 1)).injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h]
  congr 1
  by_cases hk : k = Fin.last n
  · subst hk
    have h1 := hs (-1)
    rw [sgn, if_pos rfl, finRotate_last, Fin.val_zero, Nat.cast_zero, Fin.val_last]
    have e : (n : ℤ) = -1 + (n + 1 : ℕ) := by push_cast; ring
    have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
    rw [zero_sub, e, h1, ← mul_assoc, hσ', one_mul]
  · rw [sgn, if_neg hk, coe_finRotate_of_ne_last hk]
    push_cast
    rw [one_mul]; congr 1; ring

/-- The angle of the wave `k` from a cell to the next: `s = 1` with the flip, `s = 0` without. -/
def ang (s : ℝ) (n k : ℕ) : ℝ := (2 * k + s) * Real.pi / (n + 1)

theorem ang_one (n k : ℕ) : ang 1 n k = turn n k := rfl

/-- The wave `e^{iqj}` on the ring. -/
def uu (s : ℝ) (n k : ℕ) (j : Fin (n + 1)) : ℂ := Complex.exp ((ang s n k * ((j : ℕ) : ℝ) : ℝ) * Complex.I)

theorem uu_ne (s : ℝ) (n k : ℕ) : uu s n k ≠ 0 := fun h => Complex.exp_ne_zero _ (congrFun h 0)

/-- **It is a wave of the springs**, when it closes as the ring does. -/
theorem ring_mode {s σ : ℝ} (hc : Complex.exp ((s * Real.pi : ℝ) * Complex.I) = σ) (hσ : σ * σ = 1) (n k : ℕ) : IsMode (M σ n) (2 * Real.sin (ang s n k / 2)) (uu s n k) := by
  set φ : ℤ → ℂ := fun m => Complex.exp ((ang s n k * (m : ℝ) : ℝ) * Complex.I) with hφ
  have hs : ∀ m, φ (m + (n + 1 : ℕ)) = σ * φ m := fun m => by
    have h : ang s n k * ((n : ℝ) + 1) = (2 * k + s) * Real.pi := by unfold ang; field_simp
    have e : ((ang s n k * ((m + (n + 1 : ℕ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I = ((s * Real.pi : ℝ) : ℂ) * Complex.I + (((ang s n k * (m : ℝ) : ℝ) : ℂ) * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I)) := by
      have h' : (ang s n k * ((m + (n + 1 : ℕ) : ℤ) : ℝ) : ℝ) = ang s n k * m + (s * Real.pi + k * (2 * Real.pi)) := by push_cast; linear_combination h
      rw [h']; push_cast; ring
    simp only [hφ]
    rw [e, Complex.exp_add, Complex.exp_add, hc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hu : ∀ j : Fin (n + 1), uu s n k j = φ ((j : ℕ) : ℤ) := fun j => by simp [uu, hφ]
  have hs' : ∀ m, (fun m => φ m - φ (m + 1)) (m + (n + 1 : ℕ)) = σ * (fun m => φ m - φ (m + 1)) m := fun m => by
    simp only
    rw [show m + ((n + 1 : ℕ) : ℤ) + 1 = (m + 1) + (n + 1 : ℕ) by ring, hs, hs]; ring
  intro i
  have h1 : ∑ j, (M σ n i j : ℂ) * uu s n k j = ∑ l, (B σ n l i : ℂ) * ∑ j, (B σ n l j : ℂ) * φ ((j : ℕ) : ℤ) := by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, hu, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 := B_left (φ := fun m => φ m - φ (m + 1)) hs' hσ i
  rw [h1, Finset.sum_congr rfl fun l _ => by rw [B_right hs l], h2, hu i]
  set m : ℤ := ((i : ℕ) : ℤ) with hm
  have hp : φ (m + 1) = φ m * Complex.exp ((ang s n k : ℝ) * Complex.I) := by
    simp only [hφ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hq : φ (m - 1) = φ m * Complex.exp (-((ang s n k : ℝ) * Complex.I)) := by
    simp only [hφ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hc : Complex.exp ((ang s n k : ℝ) * Complex.I) + Complex.exp (-((ang s n k : ℝ) * Complex.I)) = 2 - (2 * (Real.sin (ang s n k / 2) : ℂ)) ^ 2 := by
    have h2 := Complex.two_cos ((ang s n k : ℝ) : ℂ)
    rw [← neg_mul, ← h2, ← Complex.ofReal_cos]
    have h3 := Real.cos_two_mul (ang s n k / 2)
    have h4 := Real.sin_sq_add_cos_sq (ang s n k / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero)] at h3
    have h5 : Real.cos (ang s n k) = 1 - 2 * Real.sin (ang s n k / 2) ^ 2 := by linarith
    rw [h5]; push_cast; ring
  rw [show m - 1 + 1 = m by ring, hp, hq]
  push_cast
  push_cast at hc
  linear_combination -(φ m) * hc

theorem mode_flip (n k : ℕ) : IsMode (M (-1) n) (2 * Real.sin (turn n k / 2)) (uu 1 n k) :=
  ring_mode (by rw [one_mul, Complex.exp_pi_mul_I]; norm_num) (by norm_num) n k

theorem mode_plain (n k : ℕ) : IsMode (M 1 n) (2 * Real.sin (ang 0 n k / 2)) (uu 0 n k) :=
  ring_mode (by simp) (by norm_num) n k

/-- **The waves are all of them**: `N` waves, one for each cell. -/
theorem complete (s : ℝ) (n : ℕ) (i j : Fin (n + 1)) : ∑ k ∈ range (n + 1), uu s n k j * conj (uu s n k i) = if j = i then ((n : ℂ) + 1) else 0 := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  set d : ℂ := ((j : ℕ) : ℂ) - ((i : ℕ) : ℂ) with hd
  have ht : ∀ k, uu s n k j * conj (uu s n k i) = Complex.exp (s * Real.pi * d / (n + 1) * Complex.I) * Complex.exp (d / (n + 1) * (2 * Real.pi * Complex.I)) ^ k := fun k => by
    rw [uu, uu, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ang, hd]
    push_cast; field_simp; ring
  simp only [ht, ← Finset.mul_sum]
  by_cases h : j = i
  · subst h; simp [hd]
  · rw [if_neg h]
    have hne : Complex.exp (d / (n + 1) * (2 * Real.pi * Complex.I)) ≠ 1 := fun h1 => by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
      have h2 : d / (n + 1) = m := mul_right_cancel₀ Complex.two_pi_I_ne_zero hm
      have h3 : d = m * (n + 1) := by rw [← h2]; field_simp
      have h4 : (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) = m * ((n : ℤ) + 1) := by rw [hd] at h3; exact_mod_cast h3
      have hj := j.isLt
      have hi := i.isLt
      have h5 : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left m h4.symm) (by rw [abs_lt]; constructor <;> omega)
      exact h (Fin.ext (by omega))
    rw [geom_sum_eq hne, ← Complex.exp_nat_mul]
    have h6 : (((n + 1 : ℕ) : ℂ) * (d / (n + 1) * (2 * Real.pi * Complex.I))) = ((((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hd]; push_cast; field_simp
    rw [h6, Complex.exp_int_mul_two_pi_mul_I]; simp

/-! ## 3. The floor -/

open scoped MatrixOrder in
/-- The springs have a root. -/
theorem root (σ : ℝ) (n : ℕ) : ∃ K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, (∀ i j, K i j = K j i) ∧ (∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ i, x i * ∑ j, K i j * x j) ∧ K * K = M σ n := by
  have h0 : (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≤ M σ n := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (B σ n)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.nonneg
  have hp : (CFC.sqrt (M σ n)).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (M σ n))
  refine ⟨CFC.sqrt (M σ n), fun i j => ?_, fun x => ?_, CFC.sqrt_mul_sqrt_self _ h0⟩
  · exact (hp.1.apply i j).symm
  · exact hp.dotProduct_mulVec_nonneg x

/-- The root, read on the waves. -/
theorem root_spec {s : ℝ} {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ν : ℕ → ℝ} (h : ∀ k ∈ range (n + 1), ∀ i, ∑ j, (K i j : ℂ) * uu s n k j = ν k * uu s n k i) (i j : Fin (n + 1)) :
    (K i j : ℂ) * ((n : ℂ) + 1) = ∑ k ∈ range (n + 1), (ν k : ℂ) * (uu s n k i * conj (uu s n k j)) := by
  have h1 : (K i j : ℂ) * ((n : ℂ) + 1) = ∑ l, (K i l : ℂ) * ∑ k ∈ range (n + 1), uu s n k l * conj (uu s n k j) := by
    simp only [complete, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : ∑ l, (K i l : ℂ) * ∑ k ∈ range (n + 1), uu s n k l * conj (uu s n k j) = ∑ k ∈ range (n + 1), (∑ l, (K i l : ℂ) * uu s n k l) * conj (uu s n k j) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk i, mul_assoc]

/-- **The trace of the root is the sum of the frequencies.** -/
theorem trace_root {s : ℝ} {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ν : ℕ → ℝ} (h : ∀ k ∈ range (n + 1), ∀ i, ∑ j, (K i j : ℂ) * uu s n k j = ν k * uu s n k i) : K.trace = ∑ k ∈ range (n + 1), ν k := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hi : ∀ i, (K i i : ℂ) * ((n : ℂ) + 1) = ∑ k ∈ range (n + 1), (ν k : ℂ) := fun i => by
    rw [root_spec h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : uu s n k i * conj (uu s n k i) = 1 := by rw [Complex.mul_conj', uu, Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [h3, mul_one]
  have h4 : ((K.trace : ℝ) : ℂ) * ((n : ℂ) + 1) = ((∑ k ∈ range (n + 1), ν k : ℝ) : ℂ) * ((n : ℂ) + 1) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Complex.ofReal_sum, Finset.sum_mul, hi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  exact_mod_cast mul_right_cancel₀ hn h4

/-- The sum of the sines. -/
theorem sine_sum (s x : ℝ) (m : ℕ) : (∑ k ∈ range m, 2 * Real.sin ((2 * k + s) * x)) * Real.sin x = Real.cos ((s - 1) * x) - Real.cos ((2 * m + s - 1) * x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 := Real.cos_sub ((2 * m + s) * x) x
    have h2 := Real.cos_add ((2 * m + s) * x) x
    have e1 : (2 * m + s) * x - x = (2 * m + s - 1) * x := by ring
    have e2 : (2 * m + s) * x + x = (2 * ((m + 1 : ℕ) : ℝ) + s - 1) * x := by push_cast; ring
    rw [e1] at h1; rw [e2] at h2
    linear_combination h2 - h1

theorem small_angle (n : ℕ) : 0 < Real.pi / (2 * ((n : ℝ) + 1)) ∧ Real.pi / (2 * ((n : ℝ) + 1)) ≤ Real.pi / 2 := by
  have := Real.pi_pos
  refine ⟨by positivity, div_le_div_of_nonneg_left this.le two_pos ?_⟩
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

theorem sin_small (n : ℕ) : 0 < Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) :=
  Real.sin_pos_of_pos_of_lt_pi (small_angle n).1 (by have := (small_angle n).2; have := Real.pi_pos; linarith)

theorem floor_sums (n : ℕ) : ∑ k ∈ range (n + 1), 2 * Real.sin (ang 1 n k / 2) = 2 / Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ∧
    ∑ k ∈ range (n + 1), 2 * Real.sin (ang 0 n k / 2) = 2 * Real.cos (Real.pi / (2 * ((n : ℝ) + 1))) / Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have e : ∀ (s : ℝ) (k : ℕ), ang s n k / 2 = (2 * k + s) * (Real.pi / (2 * ((n : ℝ) + 1))) := fun s k => by unfold ang; field_simp
  have h0 := (sin_small n).ne'
  constructor
  · rw [eq_div_iff h0]
    simp only [e]
    rw [sine_sum]
    have h1 : (2 * ((n + 1 : ℕ) : ℝ) + 1 - 1) * (Real.pi / (2 * ((n : ℝ) + 1))) = Real.pi := by push_cast; field_simp; ring
    rw [h1, Real.cos_pi]; norm_num
  · rw [eq_div_iff h0]
    simp only [e]
    rw [sine_sum]
    have h1 : (2 * ((n + 1 : ℕ) : ℝ) + 0 - 1) * (Real.pi / (2 * ((n : ℝ) + 1))) = Real.pi - Real.pi / (2 * ((n : ℝ) + 1)) := by push_cast; field_simp; ring
    rw [h1, Real.cos_pi_sub]
    have h2 : (0 - 1) * (Real.pi / (2 * ((n : ℝ) + 1))) = -(Real.pi / (2 * ((n : ℝ) + 1))) := by ring
    rw [h2, Real.cos_neg]; ring

theorem nu_pos {k : ℕ} (hk : k ≤ n) : 0 < 2 * Real.sin (turn n k / 2) := by
  have h := freq_pos one_pos hk
  unfold freq at h; linarith

theorem root_waves {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hpos : ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ i, x i * ∑ j, K i j * x j) (hKM : K * K = M (-1) n) :
    ∀ k ∈ range (n + 1), ∀ i, ∑ j, (K i j : ℂ) * uu 1 n k j = ((2 * Real.sin (ang 1 n k / 2) : ℝ) : ℂ) * uu 1 n k i := fun k hk i =>
  mode_root hpos hKM (nu_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) (mode_flip n k) i

/-- The floor with the flip. -/
theorem trace_flip {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hpos : ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ i, x i * ∑ j, K i j * x j) (hKM : K * K = M (-1) n) : K.trace = 2 / Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) := by
  rw [← (floor_sums n).1]
  exact trace_root (s := 1) (ν := fun k => 2 * Real.sin (ang 1 n k / 2)) (root_waves hpos hKM)

/-- The floor without it. -/
theorem trace_plain {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hK : ∀ i j, K i j = K j i) (hpos : ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ i, x i * ∑ j, K i j * x j) (hKM : K * K = M 1 n) :
    K.trace = 2 * Real.cos (Real.pi / (2 * ((n : ℝ) + 1))) / Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) := by
  rw [← (floor_sums n).2]
  refine trace_root (s := 0) (ν := fun k => 2 * Real.sin (ang 0 n k / 2)) fun k hk i => ?_
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have e : 2 * Real.sin (ang 0 n 0 / 2) = 0 := by simp [ang]
    have h := mode_plain n 0
    rw [e] at h
    simp only [e, Complex.ofReal_zero, zero_mul]
    exact mode_root_zero hK hKM h i
  · have hk' : (k : ℝ) < n + 1 := by exact_mod_cast Finset.mem_range.1 hk
    have h0' : (0 : ℝ) < k := by exact_mod_cast h0
    have h1 : ang 0 n k / 2 = k / (n + 1) * Real.pi := by unfold ang; ring
    have h2 : 0 < 2 * Real.sin (ang 0 n k / 2) := by
      rw [h1]
      refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) ?_)
      exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by linarith)).2 hk')
    exact mode_root hpos hKM h2 (mode_plain n k) i

/-! ## 4. Whole flips -/

/-- The bell with a list of waves put on it. -/
def flips (ħ c : ℝ) (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (L : List ℕ) : Sm (Fin (n + 1)) := ups ħ c (L.map fun k => (2 * Real.sin (turn n k / 2), uu 1 n k)) (bell ħ c K)

theorem flips_levels {ħ c : ℝ} (hħ : 0 < ħ) (hc : 0 < c) {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hK : ∀ i j, K i j = K j i) (hpos : ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ i, x i * ∑ j, K i j * x j) (hKM : K * K = M (-1) n) (L : List ℕ) (hL : ∀ k ∈ L, k ≤ n) :
    flips ħ c n K L ≠ 0 ∧ Ham ħ c (M (-1) n) (flips ħ c n K L) = ((ħ * c / Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) + (L.map fun k => ħ * planckH / 2 * (1 / (Real.pi / freq c n k))).sum : ℝ) : ℂ) • flips ħ c n K L ∧ Flip (flips ħ c n K L) = (-1 : ℂ) ^ L.length • flips ħ c n K L := by
  obtain ⟨h1, h2, h3⟩ := all_levels hħ hc hK hpos hKM (L.map fun k => (2 * Real.sin (turn n k / 2), uu 1 n k)) fun p hp => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    exact ⟨nu_pos (hL k hk), mode_flip n k, uu_ne 1 n k⟩
  refine ⟨h1, ?_, by rw [List.length_map] at h3; exact h3⟩
  rw [flips, h2]
  congr 2
  rw [trace_flip hpos hKM, List.map_map]
  congr 1
  · ring
  · congr 1
    refine List.map_congr_left fun k hk => ?_
    have h4 := energy_is_flip_rate (n := n) hc (hL k hk)
    have h5 : freq c n k = c * (2 * Real.sin (turn n k / 2)) := by unfold freq; ring
    simp only [Function.comp_apply]
    rw [← h5]
    linear_combination ħ * h4

/-- **The energy of the quantum ring with the flip comes in whole flips.** For a list `L` of waves there is a state that is not zero; its energy is the floor `ħc / sin(π/2N)` and, for each wave in the list, `h/2` (`h = 2πħ`) times the number of flips that a cell makes in a unit of time as that wave goes by; and the flip of
every cell gives it the sign `−1` to the number of waves in the list. -/
theorem whole_flips {ħ c : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (n : ℕ) : ∃ Ψ : List ℕ → Sm (Fin (n + 1)), ∀ L : List ℕ, (∀ k ∈ L, k ≤ n) →
    Ψ L ≠ 0 ∧ Ham ħ c (M (-1) n) (Ψ L) = ((ħ * c / Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) + (L.map fun k => ħ * planckH / 2 * (1 / (Real.pi / freq c n k))).sum : ℝ) : ℂ) • Ψ L ∧ Flip (Ψ L) = (-1 : ℂ) ^ L.length • Ψ L := by
  obtain ⟨K, hK, hpos, hKM⟩ := root (-1) n
  exact ⟨flips ħ c n K, flips_levels hħ hc hK hpos hKM⟩

/-- **One flip lifts the vacuum.** The bell of the ring with the flip and the bell of the ring without it, both positive everywhere: no wave on either, and the first has `ħc tan(π/4N)` more. -/
theorem flip_lifts_the_vacuum {ħ : ℝ} (hħ : 0 < ħ) (c : ℝ) (n : ℕ) : ∃ (F G : Sm (Fin (n + 1))) (E E₀ : ℝ), F ≠ 0 ∧ G ≠ 0 ∧ Ham ħ c (M (-1) n) F = (E : ℂ) • F ∧ Ham ħ c (M 1 n) G = (E₀ : ℂ) • G ∧
    (∀ x, ∃ r : ℝ, 0 < r ∧ F.1 x = r) ∧ (∀ x, ∃ r : ℝ, 0 < r ∧ G.1 x = r) ∧ E - E₀ = ħ * c * Real.tan (Real.pi / (4 * ((n : ℝ) + 1))) := by
  obtain ⟨K, hK, hpos, hKM⟩ := root (-1) n
  obtain ⟨K', hK', hpos', hKM'⟩ := root 1 n
  refine ⟨bell ħ c K, bell ħ c K', _, _, bell_ne ħ c K, bell_ne ħ c K', ground_state hħ.ne' c hK hKM, ground_state hħ.ne' c hK' hKM', fun x => ⟨_, Real.exp_pos _, rfl⟩, fun x => ⟨_, Real.exp_pos _, rfl⟩, ?_⟩
  rw [trace_flip hpos hKM, trace_plain hK' hpos' hKM']
  have h0 := (sin_small n).ne'
  set y := Real.pi / (4 * ((n : ℝ) + 1)) with hy
  have e : Real.pi / (2 * ((n : ℝ) + 1)) = 2 * y := by rw [hy]; field_simp; ring
  rw [e] at h0 ⊢
  have h1 : Real.sin (2 * y) = 2 * Real.sin y * Real.cos y := Real.sin_two_mul y
  have h2 : Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := by rw [Real.cos_two_mul, Real.cos_sq']; ring
  have h3 : Real.cos y ≠ 0 := fun h => h0 (by rw [h1, h, mul_zero])
  have h4 : Real.sin y ≠ 0 := fun h => h0 (by rw [h1, h]; ring)
  rw [Real.tan_eq_sin_div_cos, h1, h2]
  field_simp; ring

/-- **The lift is an eighth of `h`** for each time light goes round, as the ring gets fine: light goes round `c/N` times in a unit of time. -/
theorem lift_is_an_eighth (ħ : ℝ) {c : ℝ} (hc : c ≠ 0) : Tendsto (fun n : ℕ => ħ * c * Real.tan (Real.pi / (4 * ((n : ℝ) + 1))) / (c / ((n : ℝ) + 1))) atTop (𝓝 (ħ * planckH / 8)) := by
  have h1 : Tendsto (fun n : ℕ => Real.pi / (4 * ((n : ℝ) + 1))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by have := Real.pi_pos; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
    exact Tendsto.div_atTop tendsto_const_nhds ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun y : ℝ => y⁻¹ * Real.tan y) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_tan (x := 0) (by simp)).tendsto_slope
    simpa [slope_fun_def, Real.tan_zero] using h
  have h3 := (h2.comp h1).const_mul (ħ * planckH / 8)
  rw [mul_one] at h3
  refine h3.congr fun n => ?_
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have := Real.pi_pos.ne'
  simp only [Function.comp_apply, planckH]
  field_simp; ring

end RH.QuantumFlip

end
