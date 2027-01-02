import Vendor.Whole.Jan01.DensityShtuka.Shtuka
import Vendor.Whole.Jan01.LightStitch.Grating
import Vendor.Whole.Dec30.MeasurementFrobenius.HeckeGalois
import Vendor.Whole.Dec31.ThesisCh9.Gap
import Vendor.Whole.Dec31.ThesisCh9.CompositeBound

/-!
# Thesis chapter 9 on the shtuka at every level: the gap, and the tower `T_{q^m}` as a grating

Tom, 2027-01-01: "stitch the next unused older folders on the list".

**What the tree had**, used by name. Chapter 9 (September text) at level 167: the gap `(q + 1) − 2√q = (√q − 1)²` under every cusp value (`RH.Thesis.Framework.YangMills.massGap_eq`, `gap_of_ramanujan`), and the bound `|a_n| ≤ d(n)√n` for the composite steps, proved for `T_{q²} = T_q² − q` as `9q²` (`RH.ThesisCh9Sept.CompositeBound.bound_square`). The tower of Hecke's recursion on a matrix and on an eigenvector (`RH.MeasurementFrobenius.heckePowM`,
`heckePowM_mulVec_eigen`) and at the angle, `heckePow q (2√q cos θ) k = √qᵏ χ_k(θ)` (`RH.BoostRotation.heckePow_rotation`). From 1 January: the modes of the shtuka with their angles (`RH.DensityShtuka`, join 934), the photon hole (`RH.HoleNetwork.four_gap`), the grating `slits` (`RH.LightStitch`, join 919). No later folder used `ThesisCh9`.

**The gap.** **`thesis_gap_is_hole`**: on every Ramanujan network the chapter's gap is four times the photon hole's distance from extremality, and it lies under every cusp mode of the Laplacian.

**The tower.** `B` the network's matrix.
* **`tower_is_grating`**: on every cusp mode, with angle `θ`, the step `T_{q^m}` of Hecke's recursion acts by `√qᵐ χ_m(θ)`, and `χ_m` is the grating of `m + 1` slits (`re_slits`, `sin_mul_char`: `sin θ · χ_m(θ) = sin((m + 1)θ)`).
* **`tower_bound`**: so `|T_{q^m}| ≤ (m + 1) √qᵐ = d(qᵐ) √(qᵐ)` there, the chapter's bound at every prime power, every level and every `ℓ`, with the grating's brightest value for `d(qᵐ)`; **`photon_tower`**: on the photon it is `1 + q + ⋯ + qᵐ = σ₁(qᵐ)`.
* **`square_step_recovered`**: at `m = 2` this is `bound_square` of chapter 9 on the mode.

**What it teaches.** Chapter 9's `d(n)√n` is at a prime power the brightest place of a grating: `m + 1` slits, all in step.

**Triviality check.** Each is a theorem of one folder at the object of another; `sin_mul_char` is induction with `2 cos θ sin x = sin(x + θ) + sin(x − θ)`.

**Not here.** Composite `n` with two primes: it needs the modes of `T_q` and `T_{q'}` together (the Hecke operators commute; the tree's joint eigenvectors are in `SerreLaw`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TowerStitch

open Real Finset Matrix YangMills RH.HoleNetwork RH.DensityShtuka RH.BoostRotation

/-! ## The grating is the character of `SU(2)` -/

theorem re_slits (m : ℕ) (θ : ℝ) : (RH.LightStitch.slits m θ).re = su2Char m θ := by
  rw [RH.LightStitch.slits, Complex.re_sum, su2Char]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.exp_ofReal_mul_I_re, ← cos_neg]; congr 1; ring

theorem char_rec (k : ℕ) (θ : ℝ) : su2Char (k + 2) θ = 2 * cos θ * su2Char (k + 1) θ - su2Char k θ := by
  have h := fun k => heckePow_rotation (q := 1) zero_le_one θ k
  simp only [sqrt_one, one_pow, one_mul] at h
  rw [← h, ← h, ← h, heckePow]; ring

/-- **The law of a grating**: `sin θ · χ_m(θ) = sin((m + 1)θ)`. -/
theorem sin_mul_char (θ : ℝ) : ∀ m : ℕ, sin θ * su2Char m θ = sin ((m + 1) * θ)
  | 0 => by simp [su2Char_zero]
  | 1 => by rw [su2Char_one]; push_cast; rw [show (1 + 1) * θ = 2 * θ by ring, sin_two_mul]; ring
  | m + 2 => by
    rw [char_rec, mul_sub, ← mul_assoc, mul_comm (sin θ) (2 * cos θ), mul_assoc, sin_mul_char θ (m + 1), sin_mul_char θ m]
    push_cast
    have e : ((m : ℝ) + 2 + 1) * θ = ((m : ℝ) + 1 + 1) * θ + θ := by ring
    have e' : ((m : ℝ) + 1) * θ = ((m : ℝ) + 1 + 1) * θ - θ := by ring
    rw [e, e', sin_add, sin_sub]; ring

theorem char_le (m : ℕ) (θ : ℝ) : |su2Char m θ| ≤ m + 1 := by
  rw [su2Char]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => abs_cos_le_one _).trans (le_of_eq ?_))
  simp

/-! ## The gap -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- **Chapter 9's gap is four times the photon hole's distance from extremality, and lies under every cusp mode.** -/
theorem thesis_gap_is_hole (h : F.Ramanujan) :
    ((F.q : ℝ) + 1) - 2 * √(F.q : ℝ) = 4 * (photonM F.q - photonA F.q) ∧ ∀ k : Cusp F, ((F.q : ℝ) + 1) - 2 * √(F.q : ℝ) ≤ (symLap_isHermitian F).eigenvalues k := by
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have e : ((F.q : ℝ) + 1) - 2 * √(F.q : ℝ) = 4 * (photonM F.q - photonA F.q) := by
    rw [RH.Thesis.Framework.YangMills.massGap_eq hq0, four_gap hq0]
  exact ⟨e, fun k => by rw [e]; exact (eig_bounds (symLap_isHermitian F) h k.2).1⟩

/-! ## The tower -/

/-- The network's matrix over `ℝ`. -/
def B : Matrix ι ι ℝ := Matrix.of fun i j => (F.count i j : ℝ)

theorem B_mode (k : ι) : B F *ᵥ mode (symLap_isHermitian F) k = heckeVal F k • mode (symLap_isHermitian F) k := by
  funext i; simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  exact hecke_mode F k i

/-- **On every cusp mode the tower `T_{q^m}` is the grating of `m + 1` slits.** -/
theorem tower_is_grating (h : F.Ramanujan) (hq : 0 < F.q) (k : Cusp F) (m : ℕ) :
    RH.MeasurementFrobenius.heckePowM (F.q : ℝ) (B F) m *ᵥ mode (symLap_isHermitian F) k =
      (√(F.q : ℝ) ^ m * su2Char m (modeAngle F k)) • mode (symLap_isHermitian F) k ∧
    su2Char m (modeAngle F k) = (RH.LightStitch.slits m (modeAngle F k)).re ∧
    sin (modeAngle F k) * su2Char m (modeAngle F k) = sin ((m + 1) * modeAngle F k) := by
  refine ⟨?_, (re_slits m _).symm, sin_mul_char _ m⟩
  rw [RH.MeasurementFrobenius.heckePowM_mulVec_eigen _ (B_mode F k) m, heckeVal_eq F h hq k, heckePow_rotation (Nat.cast_nonneg _)]

/-- **Chapter 9's bound at every prime power**: `|T_{q^m}| ≤ d(qᵐ) √(qᵐ)` on every cusp mode. -/
theorem tower_bound (h : F.Ramanujan) (hp : (F.q).Prime) (k : Cusp F) (m : ℕ) :
    |√(F.q : ℝ) ^ m * su2Char m (modeAngle F k)| ≤ (Nat.divisors (F.q ^ m)).card * √(F.q : ℝ) ^ m := by
  rw [Nat.divisors_prime_pow hp, card_map, card_range, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_right (char_le m _) (by positivity)

/-- The bound without the divisors: `(m + 1) √qᵐ`. -/
theorem tower_bound' (h : F.Ramanujan) (hq : 0 < F.q) (k : Cusp F) (m : ℕ) :
    |√(F.q : ℝ) ^ m * su2Char m (modeAngle F k)| ≤ (m + 1) * √(F.q : ℝ) ^ m := by
  rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (char_le m _) (by positivity)

/-- **On the photon the tower is `σ₁(qᵐ)`.** -/
theorem photon_tower (m : ℕ) :
    RH.MeasurementFrobenius.heckePowM (F.q : ℝ) (B F) m *ᵥ (fun _ => (1 : ℝ)) = (∑ j ∈ range (m + 1), (F.q : ℝ) ^ j) • (fun _ => (1 : ℝ)) := by
  have hv : B F *ᵥ (fun _ => (1 : ℝ)) = ((F.q : ℝ) + 1) • (fun _ => (1 : ℝ)) := by
    funext i; simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast F.ward i
  rw [RH.MeasurementFrobenius.heckePowM_mulVec_eigen _ hv m, heckePow_vacuum]

/-- **At `m = 2` it is chapter 9's bound on the square step**, read on the mode. -/
theorem square_step_recovered (h : F.Ramanujan) (hq : 0 < F.q) (k : Cusp F) :
    heckeVal F k ^ 2 - F.q = F.q * su2Char 2 (modeAngle F k) ∧ (heckeVal F k ^ 2 - F.q) ^ 2 ≤ 9 * (F.q : ℝ) ^ 2 := by
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have e1 : heckeVal F k ^ 2 - F.q = F.q * su2Char 2 (modeAngle F k) := by
    have := heckePow_rotation hq0 (modeAngle F k) 2
    simp only [heckePow, ← heckeVal_eq F h hq k] at this
    rw [sq_sqrt hq0] at this; linarith
  refine ⟨e1, ?_⟩
  set u := mode (symLap_isHermitian F) k
  have hne : heckeVal F k ≠ (F.q : ℝ) + 1 := fun h0 => k.2 (by rw [heckeVal] at h0; linarith)
  have hmz : ∑ i, F.mass i * u i = 0 := mode_wsum F (hecke_mode F k) hne
  have hb := RH.ThesisCh9Sept.CompositeBound.bound_square F h u hmz
  have hop : RH.ThesisCh9Sept.CompositeBound.op F u = heckeVal F k • u := funext fun i => hecke_mode F k i
  have he : RH.ThesisCh9Sept.CompositeBound.op F (RH.ThesisCh9Sept.CompositeBound.op F u) - (F.q : ℝ) • u = (heckeVal F k ^ 2 - F.q) • u := by
    rw [hop]; funext i; simp only [RH.ThesisCh9Sept.CompositeBound.op, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show ∑ j, (F.count i j : ℝ) * (heckeVal F k * u j) = heckeVal F k * ∑ j, (F.count i j : ℝ) * u j by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring, hecke_mode]; ring
  simp only at hb
  rw [he] at hb
  have hn : RH.ThesisCh9Sept.CompositeBound.nrm F.mass ((heckeVal F k ^ 2 - F.q) • u) = (heckeVal F k ^ 2 - F.q) ^ 2 * RH.ThesisCh9Sept.CompositeBound.nrm F.mass u := by
    simp only [RH.ThesisCh9Sept.CompositeBound.nrm, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hpos : 0 < RH.ThesisCh9Sept.CompositeBound.nrm F.mass u := by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra hc; push_neg at hc; exact mode_ne_zero (symLap_isHermitian F) k (funext hc)
    exact lt_of_lt_of_le (mul_pos (F.mass_pos i) (by positivity)) (single_le_sum (f := fun i => F.mass i * u i ^ 2) (fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)) (mem_univ i))
  rw [hn] at hb
  exact le_of_mul_le_mul_right hb hpos

end RH.TowerStitch
