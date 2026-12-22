import Vendor.Whole.Dec22.HolePlacement.HolePlacement
import Vendor.Whole.Nov21.PrimeDimensions.PrimeDimensions
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# The holes placed with dilation and rotation

The hole of degree `q` with Hecke value `λ = 2√q cosh δ` has the Frobenius root `α = √q e^δ`, a root of
`X² − λX + q` (`root_quadratic`): the photon is a real rapidity `δ` (a dilation, `λ = q + 1`, `α = q`), matter an imaginary one
`δ = −iθ` (a rotation, `λ = 2√q cos θ`): the same formula Wick-rotated (`photon_root`, `matter_root`). Gluing `ℂˣ` by
`z ↦ α z` gives the torus `ℂ / (2πi ℤ + L ℤ)`, `L` a logarithm of `α`.

* **One hole is a torus** (`one_hole_torus`): `2πi` and `L` span a discrete subgroup when `Re L ≠ 0`.
* **Its shape is a point of the upper half-plane** (`shape`, `matter_shape`): `τ = i L/(2π)`, for matter
  `τ = θ/(2π) + i log q/(4π)`. The Satake angle is the twist `Re τ`; the edge and the photon are untwisted, the photon twice
  as tall as the edge (`edge_shape`, `photon_shape`).
* **The ambiguities of the angle are the billiard table's symmetries** (`shape_log_choice`, `shape_turn`, `shape_swap`): another
  logarithm of `α`, or a full turn of `θ`, moves `τ` by an integer; the other root reflects `τ ↦ −τ̄`.
* **Two primes still need two tori** (`no_common_torus`): for distinct primes `p`, `q` and any angles, `2πi`, `L_p`, `L_q` span no
  discrete subgroup of `ℂ`.
* **The distance between two holes** (`cosh_dist_holes`): for the hyperbolic metric of the upper half-plane,
  `cosh d = 1 + (4(θ_a − θ_b)² + (log a − log b)²)/(2 log a log b)`.

On the proof path: joins the holes of `RH.HolePlacement` (dilation only) to the angle of matter (`RH.BoostRotation`) and to
Hartnoll–Yang's table (`RH.BilliardBound.table`), the quotient of the upper half-plane where the shapes are compared.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleRotation

open Complex Real Submodule

/-! ## The root of a hole, Wick-rotated -/

/-- **The Frobenius root of a hole**: `α = √q e^δ` is a root of `X² − 2√q cosh δ · X + q`, for every complex rapidity `δ`. -/
theorem root_quadratic {q : ℝ} (hq : 0 ≤ q) (δ : ℂ) :
    ((√q : ℂ) * exp δ) ^ 2 - 2 * (√q : ℂ) * cosh δ * ((√q : ℂ) * exp δ) + q = 0 := by
  have hs : (√q : ℂ) ^ 2 = q := by rw [← ofReal_pow, Real.sq_sqrt hq]
  have he : exp δ * exp (-δ) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc : 2 * cosh δ = exp δ + exp (-δ) := two_cosh δ
  linear_combination (-(√q : ℂ) ^ 2 * exp δ) * hc + (-(√q : ℂ) ^ 2) * he - hs

/-- **The photon is a real rapidity**: at `δ = ½ log q` the root is `q` and the Hecke value `q + 1`. -/
theorem photon_root {q : ℝ} (hq : 0 < q) :
    (√q : ℂ) * exp (RH.BoostRotation.rapidity q : ℂ) = q ∧
      2 * (√q : ℂ) * cosh (RH.BoostRotation.rapidity q : ℂ) = q + 1 := by
  constructor
  · rw [← ofReal_exp, RH.BoostRotation.exp_rapidity hq, ← ofReal_mul, Real.mul_self_sqrt hq.le]
  · rw [← ofReal_cosh, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, ← RH.BoostRotation.vacuum_eq hq]
    push_cast
    ring

/-- **Matter is the same rapidity, Wick-rotated**: at `δ = −iθ` the root is `√q e^{−iθ}` and the Hecke value `2√q cos θ`. -/
theorem matter_root (q θ : ℝ) : 2 * (√q : ℂ) * cosh (-(θ * I)) = ((2 * √q * Real.cos θ : ℝ) : ℂ) := by
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.cosh_mul_I, ← Complex.ofReal_cos,
    Real.cos_neg]
  push_cast
  ring

/-! ## The shape of the torus -/

/-- The shape `τ = i L/(2π)` of the torus `ℂ/(2πi ℤ + L ℤ)`. -/
def shape (L : ℂ) : ℂ := I * L / ((2 * π : ℝ) : ℂ)

theorem shape_re (L : ℂ) : (shape L).re = -L.im / (2 * π) := by
  unfold shape
  rw [div_ofReal_re]
  simp

theorem shape_im (L : ℂ) : (shape L).im = L.re / (2 * π) := by
  unfold shape
  rw [div_ofReal_im]
  simp

/-- The logarithm of the matter root `√q e^{−iθ}`. -/
def matterLog (q θ : ℝ) : ℂ := ((Real.log q / 2 : ℝ) : ℂ) - θ * I

theorem matterLog_re (q θ : ℝ) : (matterLog q θ).re = Real.log q / 2 := by simp [matterLog]

theorem matterLog_im (q θ : ℝ) : (matterLog q θ).im = -θ := by simp [matterLog]

theorem exp_matterLog {q : ℝ} (hq : 0 < q) (θ : ℝ) : exp (matterLog q θ) = (√q : ℂ) * exp (-(θ * I)) := by
  have h : Real.exp (Real.log q / 2) = √q := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq]
    congr 1
    ring
  rw [matterLog, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, h]

/-- **The twist is the Satake angle**: the matter torus has shape `θ/(2π) + i log q/(4π)`. -/
theorem matter_shape (q θ : ℝ) :
    shape (matterLog q θ) = ((θ / (2 * π) : ℝ) : ℂ) + ((Real.log q / (4 * π) : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [shape_re, matterLog_im]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
    ring
  · rw [shape_im, matterLog_re]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero]
    ring

/-- The Ramanujan edge, `θ = 0`, is untwisted: shape `i log q/(4π)`. -/
theorem edge_shape (q : ℝ) : shape (matterLog q 0) = ((Real.log q / (4 * π) : ℝ) : ℂ) * I := by
  rw [matter_shape]
  simp

/-- The photon, root `q`, is untwisted and twice as tall: shape `i log q/(2π)`. -/
theorem photon_shape (q : ℝ) : shape (Real.log q : ℂ) = ((Real.log q / (2 * π) : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [shape_re]
    simp only [ofReal_im, neg_zero, zero_div, mul_re, ofReal_re, I_re, I_im, mul_zero, zero_mul, sub_zero]
  · rw [shape_im]
    simp only [ofReal_re, mul_im, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero]

/-- **Another logarithm of the same root moves the shape by an integer.** -/
theorem shape_log_choice {L L' : ℂ} (h : exp L = exp L') : ∃ n : ℤ, shape L = shape L' - n := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [hn]
  unfold shape
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  field_simp
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **A full turn of the angle is the move `τ ↦ τ + 1`.** -/
theorem shape_turn (q θ : ℝ) : shape (matterLog q (θ + 2 * π)) = shape (matterLog q θ) + 1 := by
  rw [matter_shape, matter_shape]
  have h : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by
    rw [add_div, div_self (by positivity)]
  rw [h]
  push_cast
  ring

/-- **The other root is the reflection `τ ↦ −τ̄`.** -/
theorem shape_swap (q θ : ℝ) : shape (matterLog q (-θ)) = -(starRingEnd ℂ) (shape (matterLog q θ)) := by
  apply Complex.ext
  · rw [shape_re, neg_re, conj_re, shape_re, matterLog_im, matterLog_im]
    ring
  · rw [shape_im, neg_im, conj_im, shape_im, matterLog_re, matterLog_re]
    ring

/-! ## One hole is a torus; two primes are not -/

/-- **One hole is a torus**: when `Re L ≠ 0` (the root is not on the unit circle), `2πi` and `L` span a discrete subgroup. -/
theorem one_hole_torus {L : ℂ} (hL : L.re ≠ 0) :
    DiscreteTopology (span ℤ (Set.range ![2 * π * I, L])) := by
  have hli : LinearIndependent ℝ ![2 * π * I, L] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have hre : t * L.re = 0 := by
      have := congrArg Complex.re h
      simpa [Complex.real_smul] using this
    have ht : t = 0 := (mul_eq_zero.1 hre).resolve_right hL
    subst ht
    have him : s * (2 * π) = 0 := by
      have := congrArg Complex.im h
      simpa [Complex.real_smul] using this
    exact ⟨(mul_eq_zero.1 him).resolve_right (by positivity), rfl⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Complex.finrank_real_complex])
  have hb : ⇑b = ![2 * π * I, L] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  rw [← hb]
  infer_instance

/-- The three periods of two distinct primes are independent over `ℤ`. -/
theorem periods_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {Lp Lq : ℂ}
    (hLp : Lp.re = Real.log p / 2) (hLq : Lq.re = Real.log q / 2) :
    LinearIndependent ℤ ![2 * π * I, Lp, Lq] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    zsmul_eq_mul] at hg
  have hre := congrArg Complex.re hg
  have him := congrArg Complex.im hg
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im, I_re, I_im, zero_re,
    zero_im, re_ofNat, im_ofNat, hLp, hLq] at hre him
  have hlog : ((g 1 : ℤ) : ℝ) * Real.log p + ((g 2 : ℤ) : ℝ) * Real.log q = 0 := by linarith
  let c : ℕ → ℤ := fun n => if n = p then g 1 else if n = q then g 2 else 0
  have hsum : ∑ n ∈ ({p, q} : Finset ℕ), (c n : ℝ) * Real.log n = 0 := by
    rw [Finset.sum_pair hpq]
    simp only [c, if_pos rfl, if_neg (Ne.symm hpq)]
    exact hlog
  have hind := RH.PrimeDimensions.log_primes_independent {p, q}
    (by intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn; rcases hn with rfl | rfl <;> assumption)
    c hsum
  have h1 : g 1 = 0 := by simpa [c] using hind p (by simp)
  have h2 : g 2 = 0 := by simpa [c, Ne.symm hpq] using hind q (by simp)
  have h0 : g 0 = 0 := by
    rw [h1, h2] at him
    simpa [Real.pi_ne_zero] using him
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **Two primes still need two tori**: for distinct primes, the periods `2πi`, `L_p`, `L_q` span no discrete subgroup of
`ℂ`, since a discrete subgroup of the plane has rank at most two. -/
theorem no_common_torus {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {Lp Lq : ℂ}
    (hLp : Lp.re = Real.log p / 2) (hLq : Lq.re = Real.log q / 2) :
    ¬ DiscreteTopology (span ℤ (Set.range ![2 * π * I, Lp, Lq])) := by
  intro hd
  have h := Real.finrank_eq_int_finrank_of_discrete hd
  have h3 : Set.finrank ℤ (Set.range ![2 * π * I, Lp, Lq]) = 3 := by
    rw [Set.finrank, finrank_span_eq_card (periods_independent hp hq hpq hLp hLq), Fintype.card_fin]
  have h2 : Set.finrank ℝ (Set.range ![2 * π * I, Lp, Lq]) ≤ 2 := by
    rw [Set.finrank, ← Complex.finrank_real_complex]
    exact Submodule.finrank_le _
  omega

/-! ## The distance between two holes -/

/-- The matter hole of degree `q > 1` and angle `θ`, as a point of the upper half-plane. -/
def holePt (q θ : ℝ) (hq : 1 < q) : UpperHalfPlane :=
  ⟨shape (matterLog q θ), by
    rw [shape_im, matterLog_re]
    have := Real.log_pos hq
    positivity⟩

/-- **The distance between two holes.** In the hyperbolic metric of the upper half-plane,
`cosh d = 1 + (4(θ_a − θ_b)² + (log a − log b)²)/(2 log a log b)`. -/
theorem cosh_dist_holes {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (θa θb : ℝ) :
    Real.cosh (dist (holePt a θa ha) (holePt b θb hb)) =
      1 + (4 * (θa - θb) ^ 2 + (Real.log a - Real.log b) ^ 2) / (2 * Real.log a * Real.log b) := by
  rw [UpperHalfPlane.cosh_dist]
  have hla := Real.log_pos ha
  have hlb := Real.log_pos hb
  have hπ := Real.pi_pos
  have hza : (holePt a θa ha : ℂ) = ((θa / (2 * π) : ℝ) : ℂ) + ((Real.log a / (4 * π) : ℝ) : ℂ) * I :=
    matter_shape a θa
  have hzb : (holePt b θb hb : ℂ) = ((θb / (2 * π) : ℝ) : ℂ) + ((Real.log b / (4 * π) : ℝ) : ℂ) * I :=
    matter_shape b θb
  have hdiff : (holePt a θa ha : ℂ) - holePt b θb hb =
      ((θa / (2 * π) - θb / (2 * π) : ℝ) : ℂ) + ((Real.log a / (4 * π) - Real.log b / (4 * π) : ℝ) : ℂ) * I := by
    rw [hza, hzb]
    push_cast
    ring
  have hia : (holePt a θa ha).im = Real.log a / (4 * π) := by
    show (shape (matterLog a θa)).im = _
    rw [shape_im, matterLog_re]
    ring
  have hib : (holePt b θb hb).im = Real.log b / (4 * π) := by
    show (shape (matterLog b θb)).im = _
    rw [shape_im, matterLog_re]
    ring
  rw [hia, hib, Complex.dist_eq, hdiff, Complex.sq_norm, Complex.normSq_add_mul_I]
  field_simp
  ring

/-- **The holes placed with rotation.** Every hole's root solves its quadratic at every complex rapidity; one hole is a
torus whose twist is its angle, a full turn being `τ ↦ τ + 1` and the other root `τ ↦ −τ̄`; two distinct primes span no
common torus. -/
theorem rotate_holes :
    (∀ q : ℝ, 0 ≤ q → ∀ δ : ℂ, ((√q : ℂ) * exp δ) ^ 2 - 2 * (√q : ℂ) * cosh δ * ((√q : ℂ) * exp δ) + q = 0) ∧
    (∀ q θ : ℝ, 1 < q → DiscreteTopology (span ℤ (Set.range ![2 * π * I, matterLog q θ])) ∧
      shape (matterLog q θ) = ((θ / (2 * π) : ℝ) : ℂ) + ((Real.log q / (4 * π) : ℝ) : ℂ) * I ∧
      shape (matterLog q (θ + 2 * π)) = shape (matterLog q θ) + 1 ∧
      shape (matterLog q (-θ)) = -(starRingEnd ℂ) (shape (matterLog q θ))) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ θp θq : ℝ,
      ¬ DiscreteTopology (span ℤ (Set.range ![2 * π * I, matterLog p θp, matterLog q θq])) :=
  ⟨fun _ hq δ => root_quadratic hq δ,
    fun q θ hq => ⟨one_hole_torus (by rw [matterLog_re]; have := Real.log_pos hq; positivity),
      matter_shape q θ, shape_turn q θ, shape_swap q θ⟩,
    fun _ _ hp hq hpq θp θq => no_common_torus hp hq hpq (matterLog_re _ θp) (matterLog_re _ θq)⟩

end RH.HoleRotation
