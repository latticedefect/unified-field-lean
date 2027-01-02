import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec31.ThesisCh10.Continuum
import Vendor.Whole.Jan01.HoleNetwork.Network
import Vendor.Whole.Jan01.LightVortex.Resonance
import Vendor.Whole.Jan02.NightLight.CurveBody

/-!
# Energy is what is left when a step is set against staying: five energies of the tree are one interference

Tom, 2027-01-02: "chase all the possible ways we really are just seeing wave interferences for the physics please and stitch everything together".

**What the tree had**, used by name, in five folders with no theorem between them. The energy of a particle that hops on the close packing (`RH.ThesisCh10.Continuum.sym`). Wilson's action of a gauge field (`StatementsV3.localWilsonDensity`). The energy `(q + 1) − λ` of a wave on the network, the flips it misses (`RH.NightLight.FlipRate`, `RH.HoleNetwork.mode_sq_le`).
The number of points of a curve (`RH.NightLight.CurveBody`, `RH.FreyStitch.spin_circle`). The mass of a round of `N` cells, 429 for light and 428 for the electron (`RH.LightVortex.modeMass`).

`left u = ‖1 − u‖²`: two ways, to stay and to take the step `u`, with opposite signs. `left_eq`: it is `1 + ‖u‖² − 2 Re u`, the two strengths less the third term.

* **`hop_is_left`**: the energy of a hopping wave is the sum of `‖1 − e^{ia k·v}‖²` over the twelve ways `v`, over `8a²`.
* **`wilson_is_left`**: Wilson's action of a plaquette, for every `SU(N)`, is `‖1 − U‖²/2N`, `U` the way round it: to stay, against going round.
* **`wave_is_left`**: on a network with Ramanujan's bound every real wave but light has an `α` with `‖α‖² = q`, `2 Re α = λ` and the energy `(q + 1) − λ = ‖1 − α‖²`.
  **`gap_is_unequal`**: so its energy is at least `(√q − 1)²`. To stay has the size 1 and the step has the size `√q`; two ways of unequal size never cancel. That is the gap of the network.
* **`points_are_left`**: the points of an elliptic curve over `𝔽_p` are `‖1 − α‖²`, `α` the turn of its Frobenius.
* **`mass_is_left`**: the squared mass of a round of `N` cells is `¾ m²` times `‖1 − e^{iφ}‖²`, `φ` twice the phase `2πN/429`. Light is the round that cancels.

**What it teaches.** In each of these an energy is not a thing beside the waves. It is how far a step is from cancelling against no step at all. Where the step has the size of staying the energy can be zero, and there is light: hopping at rest, the flat gauge field, the closed round. Where the step is larger, `√q`, it cannot, and there is a gap.

**Triviality check.** Each line is the square of a difference written out, with the theorem of its folder for the size of the step. New is that it is one expression, and the reason it gives for the network's gap.

**What it is not.** A reason for the gap of the lattice gauge field: there the step has the size of staying and `‖1 − U‖²` has no floor, so the gap is in the sum over all fields and not in one plaquette. Light on the network, `λ = q + 1`, is no such pair: it is `(1 − 1)(1 − q)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open Finset Matrix
open RH.ThesisCh10.Continuum (sym nb)

/-- What is left of staying against the step `u`. -/
def left (u : ℂ) : ℝ := ‖1 - u‖ ^ 2

theorem left_eq (u : ℂ) : left u = 1 + ‖u‖ ^ 2 - 2 * u.re := by
  rw [left, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one]
  simp

theorem left_phase (θ : ℝ) : left (Complex.exp (θ * Complex.I)) = 2 * (1 - Real.cos θ) := by
  rw [left_eq, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re]; ring

/-! ## 1. Hopping -/

/-- **The energy of a hopping wave** is what is left of staying against each of the twelve ways. -/
theorem hop_is_left (a : ℝ) (k : Fin 3 → ℝ) : sym a k = 1 / (8 * a ^ 2) * ∑ v, left (Complex.exp ((a * (k ⬝ᵥ nb v) : ℝ) * Complex.I)) := by
  simp only [left_phase, ← mul_sum, sym]
  rw [← mul_assoc]; congr 1
  rw [one_div, one_div, mul_inv, mul_inv]; ring

/-! ## 2. Gauge fields -/

/-- The strength of `1 − U`, all entries together, is `2(N − Re tr U)`. -/
theorem unitary_left {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    ∑ i, ∑ j, ‖((1 : Matrix (Fin N) (Fin N) ℂ) - U.1) i j‖ ^ 2 = 2 * (N - (U.1.trace).re) := by
  have hU : U.1 * star U.1 = 1 := (Matrix.mem_unitaryGroup_iff).1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
  have row : ∀ i, ∑ j, ‖U.1 i j‖ ^ 2 = 1 := fun i => by
    have h := congrArg Complex.re (congrFun (congrFun hU i) i)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h
    rw [← h]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have e : ∀ i, ∑ j, ‖((1 : Matrix (Fin N) (Fin N) ℂ) - U.1) i j‖ ^ 2 = 2 * (1 - (U.1 i i).re) := fun i => by
    have t : ∀ j, ‖((1 : Matrix (Fin N) (Fin N) ℂ) - U.1) i j‖ ^ 2 = ‖U.1 i j‖ ^ 2 + if i = j then 1 - 2 * (U.1 i j).re else 0 := fun j => by
      rw [Matrix.sub_apply, Matrix.one_apply]
      split_ifs
      · have := left_eq (U.1 i j); rw [left] at this; rw [this]; ring
      · rw [zero_sub, norm_neg, add_zero]
    simp only [t, sum_add_distrib, row, sum_ite_eq, mem_univ, if_true]; ring
  simp only [e, ← mul_sum, sum_sub_distrib, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  simp

open StatementsV3 in
/-- **Wilson's action is what is left of staying against going round**, plaquette by plaquette, for every `SU(N)`. -/
theorem wilson_is_left {N L : ℕ} [NeZero N] (U : LatticeConfig N L) (y : LatticeSite L) :
    localWilsonDensity N L U y = ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν),
      1 / (2 * (N : ℝ)) * ∑ i, ∑ j, ‖((1 : Matrix (Fin N) (Fin N) ℂ) - (plaquetteHolonomy U y μ ν).1) i j‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  rw [unitary_left]; field_simp

/-! ## 3. The network and the curve -/

/-- A value in the band is twice the real part of a step of the size `√q`. -/
theorem turn_of_band {l q : ℝ} (h : l ^ 2 ≤ 4 * q) : ∃ α : ℂ, ‖α‖ ^ 2 = q ∧ 2 * α.re = l := by
  have h0 : 0 ≤ q - l ^ 2 / 4 := by linarith
  refine ⟨⟨l / 2, √(q - l ^ 2 / 4)⟩, ?_, by ring⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, Real.mul_self_sqrt h0]; ring

/-- **Two ways of unequal size never cancel**: what is left is between `(√q − 1)²` and `(√q + 1)²`. -/
theorem left_bounds {q : ℝ} {α : ℂ} (h : ‖α‖ ^ 2 = q) : (√q - 1) ^ 2 ≤ left α ∧ left α ≤ (√q + 1) ^ 2 := by
  have hn : √q = ‖α‖ := by rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hr := abs_le.1 (Complex.abs_re_le_norm α)
  rw [hn, left_eq]
  constructor <;> nlinarith [hr.1, hr.2]

section Network
variable {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι)

/-- **The energy of a wave on the network** is what is left of staying against a step of the size `√q`. -/
theorem wave_is_left (h : F.Ramanujan) {u : ι → ℝ} (hu : u ≠ 0) {lam : ℝ} (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) (hne : lam ≠ (F.q : ℝ) + 1) :
    ∃ α : ℂ, ‖α‖ ^ 2 = F.q ∧ 2 * α.re = lam ∧ (F.q : ℝ) + 1 - lam = left α := by
  obtain ⟨α, h1, h2⟩ := turn_of_band (RH.HoleNetwork.mode_sq_le F h hu he hne)
  exact ⟨α, h1, h2, by rw [left_eq, h1, h2]; ring⟩

/-- **The network's gap**: a step of the size `√q` never cancels against staying. -/
theorem gap_is_unequal (h : F.Ramanujan) {u : ι → ℝ} (hu : u ≠ 0) {lam : ℝ} (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) (hne : lam ≠ (F.q : ℝ) + 1) :
    (√(F.q : ℝ) - 1) ^ 2 ≤ (F.q : ℝ) + 1 - lam := by
  obtain ⟨α, h1, -, h3⟩ := wave_is_left F h hu he hne
  rw [h3]; exact (left_bounds h1).1

end Network

/-- **The points of a curve over `𝔽_p`** are what is left of staying against its Frobenius. -/
theorem points_are_left {p : ℕ} [hp : Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    ∃ α : ℂ, ‖α‖ ^ 2 = p ∧ 2 * α.re = W.traceOfFrobenius ∧ (W.card : ℝ) = left α := by
  obtain ⟨α, -, h1, h2, -⟩ := RH.FreyStitch.spin_circle (p := p) W
  rw [Nat.card_zmod] at h2
  have r1 : 2 * α.re = (W.traceOfFrobenius : ℝ) := by
    have := congrArg Complex.re h1
    simp at this; linarith
  have r2 : ‖α‖ ^ 2 = (p : ℝ) := by
    have := congrArg Complex.re h2
    rwa [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.natCast_re] at this
  refine ⟨α, r2, r1, ?_⟩
  have c := congrArg (fun z : ℤ => (z : ℝ)) (RH.NightLight.CurveBody.card_eq W)
  push_cast at c
  rw [left_eq, r1, r2, c]; ring

/-! ## 4. The mass of a round -/

/-- **The mass of a round of `N` cells** is what is left of staying against going round. -/
theorem mass_is_left (m : ℝ) (N : ℤ) : RH.LightVortex.modeMass m N ^ 2 = 3 / 4 * m ^ 2 * left (Complex.exp ((2 * (2 * Real.pi * N / 429) : ℝ) * Complex.I)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [RH.LightVortex.mode_mass, left_phase, Real.cos_two_mul, mul_pow, mul_pow, h3, Real.sin_sq]; ring

/-- **Light is the round that cancels**, and the electron's, one cell short, does not. -/
theorem light_cancels {N : ℤ} : left (Complex.exp ((2 * (2 * Real.pi * N / 429) : ℝ) * Complex.I)) = 0 ↔ (429 : ℤ) ∣ N := by
  rw [← RH.LightVortex.light_closes one_ne_zero, ← sq_eq_zero_iff (a := RH.LightVortex.modeMass 1 N), mass_is_left]; norm_num

theorem electron_is_left : left (Complex.exp ((2 * (2 * Real.pi * (428 : ℤ) / 429) : ℝ) * Complex.I)) ≠ 0 := fun h => by
  have := light_cancels.1 h; omega

end RH.FourRungs

#print axioms RH.FourRungs.hop_is_left
#print axioms RH.FourRungs.wilson_is_left
#print axioms RH.FourRungs.wave_is_left
#print axioms RH.FourRungs.gap_is_unequal
#print axioms RH.FourRungs.points_are_left
#print axioms RH.FourRungs.mass_is_left
#print axioms RH.FourRungs.light_cancels
#print axioms RH.FourRungs.electron_is_left
