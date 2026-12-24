import Vendor.Whole.Dec24.GravityLaw.Linearised.Gauge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Plane waves of the linearised equations

The field `h_{ab}(x) = Re(A_{ab} e^{i k·x})` solves the first-order vacuum equations exactly when an algebraic operator,
`symbol k A`, vanishes; it is a pure gauge field exactly when `A = k ⊗ ξ + ξ ⊗ k`; and a solution that is not pure gauge has
`k` null.

On the proof path: this reduces the counting of the polarisations and the helicity of the field to linear algebra, with the
algebra derived from the Ricci tensor and from the coordinate changes, not assumed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Topology Matrix
open Filter Calculus

variable {n : ℕ}

/-- The phase `k·x = k_c x^c`. -/
def phase (k : Fin n → ℝ) (x : Coord n) : ℝ := ∑ c, k c * x c

/-- The real plane wave `Re(c e^{i k·x})`. -/
def wave (k : Fin n → ℝ) (c : ℂ) (x : Coord n) : ℝ := (c * Complex.exp (phase k x * Complex.I)).re

/-- The plane wave `h_{ab}(x) = Re(A_{ab} e^{i k·x})`. -/
def planeWave (k : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : MetricField n :=
  fun x => Matrix.of fun a b => wave k (A a b) x

theorem wave_eq (k : Fin n → ℝ) (c : ℂ) (x : Coord n) :
    wave k c x = c.re * Real.cos (phase k x) - c.im * Real.sin (phase k x) := by
  simp [wave, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem wave_add (k : Fin n → ℝ) (c d : ℂ) (x : Coord n) : wave k (c + d) x = wave k c x + wave k d x := by
  simp only [wave_eq, Complex.add_re, Complex.add_im]; ring

theorem wave_sub (k : Fin n → ℝ) (c d : ℂ) (x : Coord n) : wave k (c - d) x = wave k c x - wave k d x := by
  simp only [wave_eq, Complex.sub_re, Complex.sub_im]; ring

theorem wave_real_mul (k : Fin n → ℝ) (r : ℝ) (c : ℂ) (x : Coord n) : wave k (r * c) x = r * wave k c x := by
  simp only [wave_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem wave_sum {ι : Type*} (s : Finset ι) (k : Fin n → ℝ) (c : ι → ℂ) (x : Coord n) :
    wave k (∑ i ∈ s, c i) x = ∑ i ∈ s, wave k (c i) x := by
  simp only [wave, Finset.sum_mul, Complex.re_sum]

theorem contDiff_phase (k : Fin n → ℝ) (m : WithTop ℕ∞) : ContDiff ℝ m (phase k) := by
  unfold phase; fun_prop

theorem contDiff_wave (k : Fin n → ℝ) (c : ℂ) (m : WithTop ℕ∞) : ContDiff ℝ m (wave k c) := by
  have e : wave k c = fun x => c.re * Real.cos (phase k x) - c.im * Real.sin (phase k x) := funext (wave_eq k c)
  rw [e]
  exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_phase k m))).sub
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_phase k m)))

theorem coordPartial_phase (k : Fin n → ℝ) (i : Fin n) (x : Coord n) : coordPartial i (phase k) x = k i := by
  change coordPartial i (fun x => ∑ c, k c * x c) x = k i
  rw [coordPartial_sum (F := fun c x => k c * x c) Finset.univ fun c _ => by fun_prop]
  simp [coordPartial_const_mul]

/-- `∂_i Re(c e^{i k·x}) = Re(i k_i c e^{i k·x})`. -/
theorem coordPartial_wave (k : Fin n → ℝ) (c : ℂ) (i : Fin n) (x : Coord n) :
    coordPartial i (wave k c) x = wave k (Complex.I * k i * c) x := by
  have hp : DifferentiableAt ℝ (phase k) x := (contDiff_phase k 1).differentiable (by norm_num) x
  have e : wave k c = fun x => c.re * Real.cos (phase k x) - c.im * Real.sin (phase k x) := funext (wave_eq k c)
  rw [e, coordPartial_sub (hp.cos.const_mul _) (hp.sin.const_mul _), coordPartial_const_mul, coordPartial_const_mul,
    coordPartial_cos hp, coordPartial_sin hp, coordPartial_phase, wave_eq]
  simp
  ring

theorem coordPartial_two_wave (k : Fin n → ℝ) (c : ℂ) (i j : Fin n) (x : Coord n) :
    coordPartial i (coordPartial j (wave k c)) x = wave k (-(k i * k j * c)) x := by
  rw [show coordPartial j (wave k c) = wave k (Complex.I * k j * c) from funext (coordPartial_wave k c j),
    coordPartial_wave]
  congr 1
  linear_combination (k i * k j * c : ℂ) * Complex.I_mul_I

/-- A plane wave with `k ≠ 0` vanishes everywhere exactly when its amplitude does. -/
theorem wave_eq_zero_iff {k : Fin n → ℝ} (hk : k ≠ 0) (c : ℂ) : (∀ x, wave k c x = 0) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hk
    have hm' : k m ≠ 0 := hm
    have h0 := h 0
    have h1 := h (Pi.single m (Real.pi / 2 / k m))
    have p0 : phase k 0 = 0 := by simp [phase]
    have p1 : phase k (Pi.single m (Real.pi / 2 / k m)) = Real.pi / 2 := by
      simp only [phase, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      field_simp
    rw [wave_eq, p0] at h0
    rw [wave_eq, p1] at h1
    apply Complex.ext
    · simpa using h0
    · simpa using h1
  · rintro rfl x; simp [wave]

/-! ## The equations as linear algebra -/

/-- The components `(−1, 1, 1, 1)` as complex numbers. -/
def etaC : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![-1, 1, 1, 1]

/-- The square `k^a k_a = −k_0² + k_1² + k_2² + k_3²` of a covector. -/
def sq (k : Fin 4 → ℂ) : ℂ := k ⬝ᵥ (etaC *ᵥ k)

theorem sq_eq (k : Fin 4 → ℂ) : sq k = -k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
  simp [sq, etaC, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]; ring

/-- `symbol k A = k k^a A_{a·} + (k k^a A_{a·})ᵀ − k² A − (tr A) k k`, written as a matrix. -/
def symbol (k : Fin 4 → ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.vecMulVec k k * etaC * A + A * etaC * Matrix.vecMulVec k k - sq k • A -
    (etaC * A).trace • Matrix.vecMulVec k k

/-- The covector `k` with complex components. -/
def toC (k : Fin 4 → ℝ) : Fin 4 → ℂ := fun a => (k a : ℂ)

theorem symbol_apply {k : Fin 4 → ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsSymm) (l j : Fin 4) :
    symbol k A l j = ∑ a, ∑ b, (eta 4 a b : ℂ) *
      (k a * k l * A b j + k a * k j * A b l - k a * k b * A l j - k l * k j * A a b) := by
  have h : ∀ a, A l a = A a l := fun a => hA.apply a l
  simp only [symbol, sq_eq, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.trace,
    Matrix.diag, Matrix.vecMulVec_apply, etaC, Matrix.diagonal_apply, eta, Fin.sum_univ_four, smul_eq_mul]
  simp [h]
  ring

/-- The first-order Ricci tensor of a plane wave is the plane wave with amplitude `½ symbol k A`. -/
theorem linRicci_planeWave (k : Fin 4 → ℝ) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsSymm) (l j : Fin 4)
    (x : Coord 4) :
    linRicci (eta 4) (planeWave k A) l j x = wave k (((-1 / 2 : ℝ) : ℂ) * symbol (toC k) A l j) x := by
  rw [wave_real_mul, symbol_apply hA, wave_sum]
  simp only [linRicci, eta_inv, wave_sum, wave_real_mul, wave_sub, wave_add, planeWave, Matrix.of_apply]
  rw [show (-1 / 2 : ℝ) = (1 / 2 : ℝ) * (-1) by norm_num, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : ∀ i j a b, coordPartial i (coordPartial j fun q => wave k (A a b) q) x =
      -wave k (toC k i * toC k j * A a b) x := by
    intro i j a b
    rw [show (fun q => wave k (A a b) q) = wave k (A a b) from rfl, coordPartial_two_wave, wave_eq, wave_eq]
    simp only [toC, Complex.neg_re, Complex.neg_im]; ring
  simp only [hc]
  ring

/-- **The linearised vacuum equations for a plane wave are `symbol k A = 0`.** -/
theorem planeWave_vacuum_iff (k : Fin 4 → ℝ) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsSymm) :
    (∀ x l j, linRicci (eta 4) (planeWave k A) l j x = 0) ↔ symbol (toC k) A = 0 := by
  constructor
  · intro h
    by_cases hk : k = 0
    · have : toC k = 0 := by subst hk; funext a; simp [toC]
      rw [this]; simp [symbol, sq]
    · ext l j
      have := (wave_eq_zero_iff hk _).1 fun x => (linRicci_planeWave k hA l j x).symm.trans (h x l j)
      simpa using this
  · intro h x l j
    rw [linRicci_planeWave k hA, h]
    simp [wave]

/-- `A = k ⊗ ξ + ξ ⊗ k`. -/
def pureGauge (k ξ : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.vecMulVec k ξ + Matrix.vecMulVec ξ k

theorem pureGauge_apply (k ξ : Fin 4 → ℂ) (a b : Fin 4) : pureGauge k ξ a b = k a * ξ b + ξ a * k b := rfl

/-- The plane wave with amplitude `k ⊗ ξ + ξ ⊗ k` is the pure gauge field of the covector plane wave `−i ξ e^{i k·x}`. -/
theorem planeWave_pureGauge (k : Fin 4 → ℝ) (ξ : Fin 4 → ℂ) :
    planeWave k (pureGauge (toC k) ξ) = symGrad fun x a => wave k (-Complex.I * ξ a) x := by
  funext x; ext a b
  have hc : ∀ i a, coordPartial i (fun x => wave k (-Complex.I * ξ a) x) x = wave k (toC k i * ξ a) x := by
    intro i a
    rw [show (fun x => wave k (-Complex.I * ξ a) x) = wave k (-Complex.I * ξ a) from rfl, coordPartial_wave]
    congr 1
    simp only [toC]
    linear_combination (-(k i : ℂ) * ξ a) * Complex.I_mul_I
  simp only [planeWave, symGrad, Matrix.of_apply, hc, pureGauge_apply, wave_add, mul_comm (ξ a)]

/-- **Pure gauge waves**: for `k ≠ 0`, the plane wave with amplitude `A` is `∂_a ξ_b + ∂_b ξ_a` for some `C⁴` field `ξ` exactly
when `A = k ⊗ ζ + ζ ⊗ k` for some constant covector `ζ`. -/
theorem planeWave_gauge_iff {k : Fin 4 → ℝ} (hk : k ≠ 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (∃ ξ : Coord 4 → Coord 4, (∀ a, ContDiff ℝ 4 fun q => ξ q a) ∧ planeWave k A = symGrad ξ) ↔
      ∃ ζ, A = pureGauge (toC k) ζ := by
  constructor
  · rintro ⟨ξ, hξ, he⟩
    have hξ' : ∀ x a, ContDiffAt ℝ 3 (fun q => ξ q a) x := fun x a => (hξ a).contDiffAt.of_le (by norm_num)
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hk
    have hm' : (k m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hs : ∀ a b, A a b = A b a := by
      intro a b
      refine sub_eq_zero.1 ((wave_eq_zero_iff hk _).1 fun x => ?_)
      have h1 : planeWave k A x a b = planeWave k A x b a := by
        rw [he]; exact (symGrad_isSymm ξ x).apply b a
      rw [wave_sub]; exact sub_eq_zero.2 h1
    have hR : ∀ a b c d, (k b * k c * A a d + k a * k d * A b c - k a * k c * A b d - k b * k d * A a c : ℂ) = 0 := by
      intro a b c d
      refine (wave_eq_zero_iff hk _).1 fun x => ?_
      have h1 := linRiemann_symGrad (hξ' x) a b c d
      rw [← he] at h1
      have hc : ∀ i j a b, coordPartial i (coordPartial j fun q => planeWave k A q a b) x =
          -wave k (k i * k j * A a b) x := by
        intro i j a b
        rw [show (fun q => planeWave k A q a b) = wave k (A a b) from rfl, coordPartial_two_wave, wave_eq, wave_eq]
        simp only [Complex.neg_re, Complex.neg_im]; ring
      simp only [hc] at h1
      simp only [wave_sub, wave_add]
      linarith
    refine ⟨fun a => A a m / k m - k a * A m m / (2 * k m ^ 2), ?_⟩
    ext a c
    have h := hR a m c m
    rw [hs m c] at h
    simp only [pureGauge_apply, toC]
    field_simp
    linear_combination (-2 : ℂ) * h
  · rintro ⟨ζ, rfl⟩
    exact ⟨_, fun a => contDiff_wave k _ 4, planeWave_pureGauge k ζ⟩

theorem symbol_pureGauge (k ξ : Fin 4 → ℂ) : symbol k (pureGauge k ξ) = 0 := by
  have hs : (pureGauge k ξ).IsSymm := by ext a b; simp [pureGauge_apply]; ring
  ext l j
  rw [symbol_apply hs]
  simp [pureGauge_apply, eta, Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

/-- **A wave that is not pure gauge travels at the speed of light**: if the plane wave with symmetric amplitude `A` solves the
linearised vacuum equations, then `k` is null or `A = k ⊗ ξ + ξ ⊗ k`. -/
theorem null_or_pureGauge {k : Fin 4 → ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsSymm) (h : symbol k A = 0) :
    sq k = 0 ∨ ∃ ξ, A = pureGauge k ξ := by
  by_cases hk : sq k = 0
  · exact Or.inl hk
  right
  refine ⟨fun a => ((-k 0 * A 0 a + k 1 * A 1 a + k 2 * A 2 a + k 3 * A 3 a) -
    (-A 0 0 + A 1 1 + A 2 2 + A 3 3) * k a / 2) / sq k, ?_⟩
  ext l j
  have hl := congrFun (congrFun h l) j
  rw [symbol_apply hA] at hl
  rw [pureGauge_apply]
  field_simp
  rw [sq_eq]
  simp [eta, Matrix.diagonal_apply, Fin.sum_univ_four] at hl
  linear_combination (-2 : ℂ) * hl

/-- The Minkowski square of a real covector, `η^{ab} k_a k_b`. -/
def msq (k : Fin 4 → ℝ) : ℝ := ∑ a, ∑ b, inverseMetric (minkowski 4) 0 a b * k a * k b

theorem msq_eq (k : Fin 4 → ℝ) : msq k = -k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
  simp only [msq, inverseMetric, minkowski_eq, eta_inv]
  simp [eta, Matrix.diagonal_apply, Fin.sum_univ_four]; ring

theorem sq_toC (k : Fin 4 → ℝ) : sq (toC k) = (msq k : ℂ) := by
  rw [sq_eq, msq_eq]; simp [toC]

/-- **The linearised vacuum equations force `k` null unless the plane wave is pure gauge**, both sides read from the fields:
the Ricci tensor on one side, a `C⁴` generator of a coordinate change on the other. -/
theorem planeWave_null_or_gauge {k : Fin 4 → ℝ} {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsSymm)
    (h : ∀ x l j, HasDerivAt (fun ε : ℝ => ricci (fun q => minkowski 4 q + ε • planeWave k A q) l j x) 0 0) :
    msq k = 0 ∨ ∃ ξ : Coord 4 → Coord 4, (∀ a, ContDiff ℝ 4 fun q => ξ q a) ∧ planeWave k A = symGrad ξ := by
  have hs : ∀ q, (planeWave k A q).IsSymm := fun q => by
    ext a b; simp only [planeWave, Matrix.transpose_apply, Matrix.of_apply, hA.apply a b]
  have h1 : ∀ x l j, linRicci (eta 4) (planeWave k A) l j x = 0 := fun x l j =>
    (hasDerivAt_ricci eta_det_ne eta_isSymm hs (fun a b => (contDiff_wave k (A a b) 2).contDiffAt) l j).unique
      (h x l j)
  rcases null_or_pureGauge hA ((planeWave_vacuum_iff k hA).1 h1) with h2 | ⟨ζ, h2⟩
  · left; rw [sq_toC] at h2; exact_mod_cast h2
  · right
    exact ⟨_, fun a => contDiff_wave k _ 4, h2 ▸ planeWave_pureGauge k ζ⟩

end RH.GravityLaw.Linearised
