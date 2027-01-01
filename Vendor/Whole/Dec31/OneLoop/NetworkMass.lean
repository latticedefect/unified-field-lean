import Vendor.Whole.Dec31.OneLoop.Propagator
import Vendor.Whole.Dec30.OpenEnd.Rounds
import Vendor.Whole.Dec23.FltInputs.IharaEveryLevel

/-!
# The propagator on the networks and its Osterwalder–Schrader mass

Tom, 2027-01-01: "anything else you see search", "Prove both".

**The networks.** `RH.OpenEnd.transfer q B = [[B, −q], [1, 0]]` is the step of any network, and `RH.OpenEnd.det_one_sub_transfer` has
`det(1 − uT) = det((1 + qu²) − uB)`, Ihara's determinant. Here it is the one-loop determinant of the network's propagator `(a − B)⁻¹`:

* `tm_is_transfer`: OneLoop's `Tm a` is the network's transfer at `q = 1` on one mode.
* **`network_det`**: with `a = u⁻¹ + q u`, `uⁿ det(a − B) = det(1 − uT)`: the propagator's one-loop determinant is Ihara's, and its poles
  in `u` are the Ihara roots (`pole_iff`: `q u² − λu + 1 = 0 ⇔ u⁻¹ + q u = λ`).
* `photon_factor`: the photon mode `λ = q + 1` factors as `(1 − u)(1 − qu)`; its pole `u = 1`, `a = q + 1`, is massless (`massless_edge` on
  the network).
* **`mode_mass_every_level`**: on the supersingular 2-isogeny network at every odd prime level, every photon-free mode's propagator has its
  poles at `|u| = 2^{−1/2}`: every such mode has the one mass `½ log 2` per step, and differs from the others only by its angle
  (`RH.FltInputs.ihara_rh_every_level`).

**Osterwalder–Schrader.** `YangMills.GoldenTree.reflection_positive` and `kernel_reflect_shift` are reflection positivity and the transfer
eigenvalue of the tree kernel across an edge. Through `tree_one_kernel` they are the line propagator's:

* `line_rank_one`: across the link between `−1` and `0`, `G(−1 − m − n) = (u²/(1 − u²)) uᵐ uⁿ`, rank one.
* **`line_reflection_positive`**: `Σ conj(f m) G(θm − n) f n = (u²/(1 − u²)) |Σ f n uⁿ|² ≥ 0`.
* **`os_mass`**: time translation by `k` steps multiplies the reflected form by `e^{−kθ}`, `u = e^{−θ}`, and `u + u⁻¹ = 2 cosh θ`: the
  reconstructed Hamiltonian has one state, of energy `θ`, the rapidity of the transfer matrix `T_{2 cosh θ}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Propagator

open Matrix

/-! ## The networks -/

section network

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- OneLoop's transfer matrix is the network's transfer at `q = 1` on one mode. -/
theorem tm_is_transfer (a : K) :
    (RH.OpenEnd.transfer (1 : K) (Matrix.of fun _ _ : Unit => a)).submatrix ![Sum.inl (), Sum.inr ()] ![Sum.inl (), Sum.inr ()] =
      RH.OneLoop.Tm a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RH.OpenEnd.transfer, RH.OneLoop.Tm]

/-- **The network's one-loop determinant is Ihara's**: `uⁿ det((u⁻¹ + qu) − B) = det(1 − uT)`. -/
theorem network_det (q : K) {u : K} (hu : u ≠ 0) (B : Matrix ι ι K) :
    u ^ Fintype.card ι * ((u⁻¹ + q * u) • (1 : Matrix ι ι K) - B).det = (1 - u • RH.OpenEnd.transfer q B).det := by
  rw [RH.OpenEnd.det_one_sub_transfer, ← det_smul, smul_sub, smul_smul,
    show u * (u⁻¹ + q * u) = 1 + q * u ^ 2 by field_simp]

/-- A pole of the propagator is an Ihara root: `q u² − λu + 1 = 0 ⇔ u⁻¹ + qu = λ`. -/
theorem pole_iff (q lam : K) {u : K} (hu : u ≠ 0) : q * u ^ 2 - lam * u + 1 = 0 ↔ u⁻¹ + q * u = lam := by
  have e : u⁻¹ + q * u - lam = (q * u ^ 2 - lam * u + 1) / u := by field_simp; ring
  rw [← sub_eq_zero (a := u⁻¹ + q * u) (b := lam), e, div_eq_zero_iff, or_iff_left hu]

/-- The photon mode: `(1 + qu²) − (q + 1)u = (1 − u)(1 − qu)`, with the massless pole `u = 1` at `a = q + 1`. -/
theorem photon_factor (q u : K) : 1 + q * u ^ 2 - (q + 1) * u = (1 - u) * (1 - q * u) ∧ (1 : K)⁻¹ + q * 1 = q + 1 := by
  constructor
  · ring
  · simp [add_comm]

end network

/-- **Every photon-free mode of every network has the mass `½ log 2`.** On the supersingular 2-isogeny network at an odd prime level `p`,
a pole `u` of the propagator of a photon-free mode `λ` (`u⁻¹ + 2u = λ`) has `−log |u| = ½ log 2`. -/
theorem mode_mass_every_level (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (v : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2
      (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 2) (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 2) b a : ℝ) *
        v b = lam * v a)
    (hperp : ∑ a, v a / (ModularCurve.placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0)
    (u : ℂ) (hu : 2 * u ^ 2 - lam * u + 1 = 0) :
    u ≠ 0 ∧ u⁻¹ + 2 * u = lam ∧ -Real.log ‖u‖ = Real.log 2 / 2 := by
  have h := RH.FltInputs.ihara_rh_every_level p hp hp2 A hA v lam hv hperp hne u hu
  have h2 : ‖u‖ ^ 2 = 1 / 2 := by rw [← Complex.normSq_eq_norm_sq]; exact h
  have hpos : 0 < ‖u‖ := by
    rcases (norm_nonneg u).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h2; norm_num at h2
  have hu0 : u ≠ 0 := norm_pos_iff.1 hpos
  refine ⟨hu0, (pole_iff 2 (lam : ℂ) hu0).1 hu, ?_⟩
  have hl : Real.log (‖u‖ ^ 2) = Real.log (1 / 2) := by rw [h2]
  rw [Real.log_pow, one_div, Real.log_inv] at hl
  push_cast at hl
  linarith

/-! ## Osterwalder–Schrader on the line -/

open YangMills.GoldenTree in
/-- Across the link between `−1` and `0` the line propagator has rank one: the tree's `kernel_reflect_future` at `q = 1`. -/
theorem line_rank_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (m n : ℕ) :
    lineG u (-1 - m - n) = u / (1 - u ^ 2) * u * u ^ m * u ^ n := by
  have h := kernel_reflect_future (q := 1) (u / (1 - u ^ 2)) u (List.replicate m 0) (List.replicate n 0)
  rw [tree_one_kernel hu0 hu1] at h
  simp only [List.length_replicate] at h
  rw [← h]
  congr 1
  simp [lineCoord, reflect, future]
  ring

/-- **The line propagator is reflection positive**: `Σ conj(f m) G(θm − n) f n = (u²/(1 − u²)) |Σ f n uⁿ|²`. -/
theorem line_reflection_positive {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (S : Finset ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ S, ∑ n ∈ S, (starRingEnd ℂ) (f m) * ((lineG u (-1 - m - n) : ℝ) : ℂ) * f n =
      ((u ^ 2 / (1 - u ^ 2) : ℝ) : ℂ) * (Complex.normSq (∑ n ∈ S, f n * (u : ℂ) ^ n) : ℂ) := by
  have hK : ∀ m n : ℕ, ((lineG u (-1 - m - n) : ℝ) : ℂ) = ((u ^ 2 / (1 - u ^ 2) : ℝ) : ℂ) * (u : ℂ) ^ m * (u : ℂ) ^ n := by
    intro m n
    rw [line_rank_one hu0 hu1]
    push_cast
    ring
  simp only [hK]
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  ring

theorem line_reflection_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (S : Finset ℕ) (f : ℕ → ℂ) :
    0 ≤ u ^ 2 / (1 - u ^ 2) * Complex.normSq (∑ n ∈ S, f n * (u : ℂ) ^ n) :=
  mul_nonneg (div_nonneg (by positivity) (by nlinarith)) (Complex.normSq_nonneg _)

/-- **The Osterwalder–Schrader mass**: `k` steps of time multiply the reflected form by `e^{−kθ}`, `u = e^{−θ}`, and `u + u⁻¹ = 2 cosh θ`:
one state, of energy `θ`, the rapidity of `T_{2 cosh θ}`. -/
theorem os_mass {θ : ℝ} (hθ : 0 < θ) (m n k : ℕ) :
    lineG (Real.exp (-θ)) (-1 - m - (n + k : ℕ)) = Real.exp (-(k * θ)) * lineG (Real.exp (-θ)) (-1 - m - n) ∧
      Real.exp (-θ) + (Real.exp (-θ))⁻¹ = 2 * Real.cosh θ := by
  have hu0 : 0 < Real.exp (-θ) := Real.exp_pos _
  have hu1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  constructor
  · rw [line_rank_one hu0 hu1, line_rank_one hu0 hu1, pow_add, show -(k * θ) = k * (-θ) by ring, Real.exp_nat_mul]
    ring
  · rw [Real.cosh_eq, ← Real.exp_neg, neg_neg]; ring

end RH.Propagator
