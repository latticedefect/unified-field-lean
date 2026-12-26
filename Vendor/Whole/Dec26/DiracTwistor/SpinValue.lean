import Vendor.Whole.Dec26.DiracTwistor.ValueMove
import Vendor.Whole.Dec26.DiracTwistor.SpinAlgebra

/-!
# The electron's constant as a function of the hole's spin

Tom, 2026-12-26: "work on how the values change with the spin".

While `max(|aω|, |aμ|) < ½` each whole number `ν = ±(n + |k| + ½)` names one value (`exactly_one`). `spinValue k ν p` is that value at `p = (aω, aμ)`.

* `spinValue_spec`, `spinValue_unique`: it is a value, within `max(|aω|, |aμ|)` of `ν`, and the only one there.
* **`spinValue_deriv`**: it is differentiable, with the derivatives `−⟨sin θ part⟩` in `aω` and `−⟨cos θ part⟩` in `aμ` (`meanY`, `meanA`), the means in the solution.
* **`spinValue_slopes`**: without spin the slopes are `−4kν/(4ν² − 1)` in `aω` and `−2k/(4ν² − 1)` in `aμ`.
* **`spinValue_law`**: at every spin in the range, `2ℓ (α ∂_β ℓ + β ∂_α ℓ) − (α ∂_α ℓ + β ∂_β ℓ) + 2kβ − 2αβ = 0`, `α = aω`, `β = aμ`.
* **`spinValue_line`**, **`spinValue_line'`**: on `aμ = aω = b` it is `½ ± √((ν − ½)² − 2kb + b²)`, and on `aμ = −aω = −b` it is `−½ ± √((ν + ½)² − 2kb + b²)`.

**What it teaches.** The spin moves a value only through the angular momentum about the axis: both slopes are `k` times a function of `ν`, and turning the electron the other way round turns the slopes round. The energy moves
it `2ν` times as much as the rest mass. The solutions drop out: the values alone satisfy an equation in the two numbers `aω` and `aμ`, because the matrices of the energy and the mass and the angular momentum close among
themselves (`SpinAlgebra.lean`).

**Triviality check.** The function is chosen by `exactly_one`, not written down; its derivative and its law are proved from the angular equation. The slope of the square root on the
line `aω = aμ` at zero, `−k/(ν − ½)`, is the sum of the two slopes.

Along its own curves the law is Painlevé's third equation (`SpinPainleve.lean`). The first-order equation for the values is known: D. Batic, H. Schmid and M. Winklmeier, "On the eigenvalues of the Chandrasekhar–Page angular
equation", arXiv:math-ph/0402047. New here are the proofs in Lean and the way to it through `D A + A D = Y`, `D Y + Y D = A + 2k`.

Every spin, past the point where two bands overlap, is in `GlobalValue.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

/-! ## The function -/

/-- The value of the electron's constant near `ν`, for `aω = p.1` and `aμ = p.2`. -/
def spinValue (k ν : ℝ) (p : ℝ × ℝ) : ℝ :=
  open Classical in if h : ∃ l : ℝ, (∃ Sm Sp : ℝ → ℂ, AngSol 1 p.1 k p.2 l Sm Sp) ∧ |l - ν| ≤ ‖p‖ then h.choose else 0

/-- Only the products `aω` and `aμ` matter. -/
theorem AngSol.scale {a w k μ : ℝ} {l : ℂ} {Sm Sp : ℝ → ℂ} (h : AngSol a w k μ l Sm Sp) : AngSol 1 ((a * w : ℝ) : ℂ) k ((a * μ : ℝ) : ℂ) l Sm Sp where
  diffm := h.diffm
  diffp := h.diffp
  eqm θ hθ := by have e := h.eqm θ hθ; rw [angM] at e ⊢; push_cast at e ⊢; linear_combination e
  eqp θ hθ := by have e := h.eqp θ hθ; rw [angP] at e ⊢; push_cast at e ⊢; linear_combination e
  bdd := h.bdd
  ne := h.ne

variable {k ν : ℝ} {m n : ℕ} {σ : ℝ} {p : ℝ × ℝ}

theorem pnorm (p : ℝ × ℝ) : max |1 * p.1| |1 * p.2| = ‖p‖ := by rw [one_mul, one_mul]; rfl

/-- **It is a value**, close to its whole number. -/
theorem spinValue_spec (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) (hp : ‖p‖ < 1 / 2) :
    (∃ Sm Sp : ℝ → ℂ, AngSol 1 p.1 k p.2 (spinValue k ν p) Sm Sp) ∧ |spinValue k ν p - ν| ≤ ‖p‖ := by
  have h := (exactly_one 1 p.1 p.2 m n hk hσ (by rw [pnorm]; exact hp)).exists
  rw [pnorm, ← hν] at h
  unfold spinValue
  rw [dif_pos h]
  exact h.choose_spec

/-- **And the only one there.** -/
theorem spinValue_unique (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) (hp : ‖p‖ < 1 / 2) {l : ℝ} {Sm Sp : ℝ → ℂ} (h : AngSol 1 p.1 k p.2 l Sm Sp) (hl : |l - ν| ≤ ‖p‖) : l = spinValue k ν p := by
  have hu := exactly_one 1 p.1 p.2 m n hk hσ (by rw [pnorm]; exact hp)
  rw [pnorm, ← hν] at hu
  exact hu.unique ⟨⟨Sm, Sp, h⟩, hl⟩ (spinValue_spec hk hσ hν hp)

/-- The value for a hole of spin `a`, an energy `ω` and a rest mass `μ`. -/
theorem spinValue_hole {a w μ : ℝ} {l : ℝ} {Sm Sp : ℝ → ℂ} (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) (hb : max |a * w| |a * μ| < 1 / 2) (h : AngSol a w k μ l Sm Sp)
    (hl : |l - ν| ≤ max |a * w| |a * μ|) : l = spinValue k ν (a * w, a * μ) := spinValue_unique hk hσ hν hb h.scale hl

/-- Without spin it is the whole number. -/
theorem spinValue_zero (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) : spinValue k ν 0 = ν := by
  have h := (spinValue_spec hk hσ hν (p := 0) (by rw [norm_zero]; norm_num)).2
  rw [norm_zero] at h
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))

/-- Turning the axis over. -/
theorem spinValue_neg (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) (hp : ‖p‖ < 1 / 2) : spinValue (-k) ν (-p) = spinValue k ν p := by
  obtain ⟨⟨Sm, Sp, h⟩, hl⟩ := spinValue_spec hk hσ hν hp
  exact (spinValue_unique (k := -k) (by rw [abs_neg]; exact hk) hσ (by rw [abs_neg]; exact hν) (p := -p) (by rw [norm_neg]; exact hp) h.swap (by rw [norm_neg]; exact hl)).symm

/-- Changing the sign of the mass. -/
theorem spinValue_flip (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) (hp : ‖p‖ < 1 / 2) : spinValue k (-ν) (p.1, -p.2) = -spinValue k ν p := by
  obtain ⟨⟨Sm, Sp, h⟩, hl⟩ := spinValue_spec hk hσ hν hp
  have hn : ‖((p.1, -p.2) : ℝ × ℝ)‖ = ‖p‖ := by rw [Prod.norm_def, Prod.norm_def, norm_neg]
  have h' : AngSol 1 p.1 k ((-p.2 : ℝ) : ℂ) ((-spinValue k ν p : ℝ) : ℂ) Sm (fun θ => -Sp θ) := by have := h.flip; rwa [← Complex.ofReal_neg] at this
  refine (spinValue_unique hk (σ := -σ) (n := n) (by rw [neg_sq, hσ]) (by rw [hν]; ring) (p := (p.1, -p.2)) (by rw [hn]; exact hp) h' ?_).symm
  rw [hn, show -spinValue k ν p - -ν = -(spinValue k ν p - ν) by ring, abs_neg]
  exact hl

/-! ## The solution as a unit vector -/

/-- `S` is a solution at `p` with the value `l`, of length one. -/
structure UnitSol (k : ℝ) (p : ℝ × ℝ) (l : ℝ) (S : Lp Two 2 angν) : Prop where
  ex : ∃ (Sm Sp : ℝ → ℂ) (h : AngSol 1 p.1 k p.2 l Sm Sp) (c : ℂ), S = c • h.pair.memL.toLp
  unit : ‖S‖ = 1

theorem AngSol.unitSol {l : ℝ} {Sm Sp : ℝ → ℂ} (h : AngSol 1 p.1 k p.2 l Sm Sp) : ∃ S, UnitSol k p l S := by
  have h0 := norm_ne_zero_iff.2 h.vec_ne
  refine ⟨((‖h.pair.memL.toLp‖ : ℂ))⁻¹ • h.pair.memL.toLp, ⟨Sm, Sp, h, _, rfl⟩, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h0]

/-- Two solutions, at two spins, see the operator without spin as symmetric. -/
theorem UnitSol.pairing {p' : ℝ × ℝ} {l l' : ℝ} {S S' : Lp Two 2 angν} (h : UnitSol k p l S) (h' : UnitSol k p' l' S') :
    ⟪(l : ℂ) • S + spinOp 1 p.1 p.2 S, S'⟫_ℂ = ⟪S, (l' : ℂ) • S' + spinOp 1 p'.1 p'.2 S'⟫_ℂ := by
  obtain ⟨Sm, Sp, f, c, rfl⟩ := h.ex
  obtain ⟨Sm', Sp', f', c', rfl⟩ := h'.ex
  have g := green_inner f.pair f'.pair
  rw [f.right, f'.right] at g
  rw [map_smul, map_smul, smul_comm (l : ℂ) c, smul_comm (l' : ℂ) c', ← smul_add, ← smul_add, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, g]

/-- The equation as a statement about vectors. -/
theorem UnitSol.sol {l : ℝ} {S : Lp Two 2 angν} (h : UnitSol ((m : ℝ) + 1 / 2) p l S) : Sol (polι m) (polT m) (spinOp 1 p.1 p.2) l S := fun x => by
  obtain ⟨Sm, Sp, f, c, rfl⟩ := h.ex
  have g := green_inner (polPair m x) f.pair
  rw [f.right] at g
  rw [map_smul, smul_comm (l : ℂ) c, ← smul_add, inner_smul_right, inner_smul_right, polι_apply m x, ← g]
  rfl

/-- The mean of the energy's matrix in a solution. -/
def meanY (S : Lp Two 2 angν) : ℝ := (⟪S, opY S⟫_ℂ).re
/-- The mean of the mass's matrix in a solution. -/
def meanA (S : Lp Two 2 angν) : ℝ := (⟪S, opA S⟫_ℂ).re

/-- **The two relations between the means.** -/
theorem UnitSol.virial {l : ℝ} {S : Lp Two 2 angν} (h : UnitSol k p l S) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ 2 * l * meanA S + 2 * p.2 * z = meanY S ∧ 2 * l * meanY S + 2 * p.1 * (1 - z) = meanA S + 2 * k := by
  obtain ⟨Sm, Sp, f, c, rfl⟩ := h.ex
  have h1 := h.unit
  obtain ⟨v1, v2⟩ := DiracTwistor.virial f
  set S₀ := f.pair.memL.toLp
  set S := c • S₀ with hS
  have sc : ∀ O : Lp Two 2 angν →L[ℂ] Lp Two 2 angν, ⟪S, O S⟫_ℂ = ((starRingEnd ℂ) c * c) * ⟪S₀, O S₀⟫_ℂ := fun O => by rw [hS, map_smul, inner_smul_left, inner_smul_right]; ring
  have sc1 : ⟪S, S⟫_ℂ = ((starRingEnd ℂ) c * c) * ⟪S₀, S₀⟫_ℂ := sc (ContinuousLinearMap.id ℂ _)
  have sc2 : ⟪S, opA (opA S)⟫_ℂ = ((starRingEnd ℂ) c * c) * ⟪S₀, opA (opA S₀)⟫_ℂ := sc (opA.comp opA)
  have hz : ⟪S, opA (opA S)⟫_ℂ = ((‖opA S‖ ^ 2 : ℝ) : ℂ) := by rw [← spinOp_symm 1 0 1, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hu : ⟪S, S⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; norm_num
  have e1 : 2 * (l : ℂ) * ⟪S, opA S⟫_ℂ + 2 * (p.2 : ℂ) * ((‖opA S‖ ^ 2 : ℝ) : ℂ) = ⟪S, opY S⟫_ℂ := by
    rw [← hz, sc, sc, sc2]; rw [one_mul] at v1; linear_combination ((starRingEnd ℂ) c * c) * v1
  have e2 : 2 * (l : ℂ) * ⟪S, opY S⟫_ℂ + 2 * (p.1 : ℂ) * (1 - ((‖opA S‖ ^ 2 : ℝ) : ℂ)) = ⟪S, opA S⟫_ℂ + 2 * k := by
    have h2 : ((starRingEnd ℂ) c * c) * ⟪S₀, S₀⟫_ℂ = 1 := by rw [← sc1, hu]
    rw [← hz, sc, sc, sc2]; rw [one_mul] at v2; linear_combination ((starRingEnd ℂ) c * c) * v2 + (2 * k - 2 * (p.1 : ℂ)) * h2
  have hz1 : ‖opA S‖ ^ 2 ≤ 1 := by
    have := spinOp_norm 1 0 1 S
    rw [h1] at this
    norm_num at this
    exact pow_le_one₀ (norm_nonneg _) this
  have hz0 : 0 ≤ ‖opA S‖ ^ 2 := sq_nonneg _
  generalize ‖opA S‖ ^ 2 = z at e1 e2 hz0 hz1
  refine ⟨z, hz0, hz1, ?_, ?_⟩
  · have := congrArg Complex.re e1
    simpa [meanA, meanY, mul_assoc] using this
  · have := congrArg Complex.re e2
    simpa [meanA, meanY, mul_assoc] using this

theorem mean_le {S : Lp Two 2 angν} (h : ‖S‖ = 1) (w μ : ℝ) (hw : max |1 * w| |1 * μ| = 1) : |(⟪S, spinOp 1 w μ S⟫_ℂ).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := spinOp_norm 1 w μ S
  rw [hw, h, one_mul] at this
  rwa [h, one_mul]

theorem meanY_le {S : Lp Two 2 angν} (h : ‖S‖ = 1) : |meanY S| ≤ 1 := mean_le h 1 0 (by norm_num)
theorem meanA_le {S : Lp Two 2 angν} (h : ‖S‖ = 1) : |meanA S| ≤ 1 := mean_le h 0 1 (by norm_num)

/-! ## The derivative -/

/-- The setting of `ValueMove.lean` for the angular operator. -/
theorem ang_oneValue (m n : ℕ) (hσ : σ ^ 2 = 1) : ∃ φ, OneValue (polι m) (polT m) polF φ (σ * (n + m + 1)) := by
  obtain ⟨φ, h0, hΦ⟩ := polT_exists m n (σ := (σ : ℂ)) (by exact_mod_cast hσ)
  have hT : polT m φ = (((σ * (n + m + 1) : ℝ)) : ℂ) • φ := by rw [hΦ]; push_cast; rfl
  have hn : ‖polι m φ‖ ≠ 0 := norm_ne_zero_iff.2 fun h => h0 (polι_injective m (by rw [h, map_zero]))
  have hc : ((‖polι m φ‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
  refine ⟨((‖polι m φ‖ : ℂ))⁻¹ • φ, polι_injective m, fun x y => green_inner (polPair m x) (polPair m y), polF_finite, polT_mem m, polF_cover, polι_dense m, ?_, ?_, fun ν' v hv h hp => polT_gap m n hσ h0 hT ν' v hv h ?_⟩
  · rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
  · rw [map_smul, hT, smul_comm]
  · rw [map_smul, inner_smul_left] at hp
    exact (mul_eq_zero.1 hp).resolve_left ((_root_.map_ne_zero _).2 hc)

theorem spinOp_sub (p p' : ℝ × ℝ) : spinOp 1 p'.1 p'.2 - spinOp 1 p.1 p.2 = spinOp 1 (p' - p).1 (p' - p).2 := by
  refine ContinuousLinearMap.ext fun h => ?_
  rw [ContinuousLinearMap.sub_apply, spinOp_split, spinOp_split 1 p.1, spinOp_split 1 (p' - p).1]
  simp only [one_mul, Prod.fst_sub, Prod.snd_sub]
  push_cast
  module

theorem spinOp_mean (q : ℝ × ℝ) (S : Lp Two 2 angν) : (⟪S, spinOp 1 q.1 q.2 S⟫_ℂ).re = q.1 * meanY S + q.2 * meanA S := by
  rw [spinOp_split, inner_add_right, inner_smul_right, inner_smul_right, one_mul, one_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; rfl

/-- The derivative, as a linear map. -/
def slopeMap (S : Lp Two 2 angν) : ℝ × ℝ →L[ℝ] ℝ := -(meanY S • ContinuousLinearMap.fst ℝ ℝ ℝ + meanA S • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem slopeMap_apply (S : Lp Two 2 angν) (q : ℝ × ℝ) : slopeMap S q = -(q.1 * meanY S + q.2 * meanA S) := by simp [slopeMap]; ring

/-- The derivative for positive `k`. -/
theorem spinValue_deriv_pos (m n : ℕ) (hσ : σ ^ 2 = 1) (hp : ‖p‖ < 1 / 2) {S : Lp Two 2 angν} (hS : UnitSol ((m : ℝ) + 1 / 2) p (spinValue ((m : ℝ) + 1 / 2) (σ * (n + m + 1)) p) S) :
    HasFDerivAt (spinValue ((m : ℝ) + 1 / 2) (σ * (n + m + 1))) (slopeMap S) p := by
  have hk : |(m : ℝ) + 1 / 2| = m + 1 / 2 := abs_of_nonneg (by positivity)
  have hν : σ * (n + m + 1) = σ * (n + |(m : ℝ) + 1 / 2| + 1 / 2) := by rw [hk]; ring
  obtain ⟨φ, O⟩ := ang_oneValue m n hσ
  set f := spinValue ((m : ℝ) + 1 / 2) (σ * (n + m + 1)) with hf
  obtain ⟨b, hb1, hb2⟩ := exists_between hp
  have hb0 : 0 ≤ b := (norm_nonneg p).trans hb1.le
  have h2b : 2 * b < 1 := by linarith
  -- near `p` the error is of second order
  have key : ∀ᶠ p' in 𝓝 p, ‖f p' - slopeMap S p' - (f p - slopeMap S p)‖ ≤ 2 / ((1 - 2 * b) * (1 - 4 * b ^ 2)) * ‖‖p' - p‖ ^ 2‖ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hb1] with p' hp'
    have hp' : ‖p'‖ < b := hp'
    obtain ⟨⟨Sm, Sp, h'⟩, hl'⟩ := spinValue_spec hk hσ hν (hp'.trans hb2)
    obtain ⟨S', hS'⟩ := h'.unitSol
    have hl := (spinValue_spec hk hσ hν hp).2
    have bd : ∀ q : ℝ × ℝ, ‖q‖ ≤ b → ∀ x, ‖spinOp 1 q.1 q.2 x‖ ≤ b * ‖x‖ := fun q hq x => (spinOp_norm 1 q.1 q.2 x).trans (by rw [pnorm]; exact mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    have s := O.slope (spinOp_symm 1 p.1 p.2) hb0 h2b (bd p hb1.le) (bd p' hp'.le) (norm_nonneg (p' - p)) (fun x => by
      rw [spinOp_sub]; exact (spinOp_norm 1 _ _ x).trans (by rw [pnorm])) hS.sol hS'.sol hS.unit hS'.unit (hl.trans hb1.le) (hl'.trans hp'.le) (hS.pairing hS')
    rw [spinOp_sub, spinOp_mean] at s
    rw [norm_pow, norm_norm, Real.norm_eq_abs]
    refine le_trans (le_of_eq (congrArg _ ?_)) s
    rw [slopeMap_apply, slopeMap_apply, Prod.fst_sub, Prod.snd_sub]
    ring
  have hO : (fun p' => f p' - slopeMap S p' - (f p - slopeMap S p)) =O[𝓝 p] fun p' => ‖p' - p‖ ^ 2 := Asymptotics.IsBigO.of_bound _ key
  have h0 : HasFDerivAt (fun p' => f p' - slopeMap S p') (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
    rw [hasFDerivAt_iff_isLittleO]
    refine (hO.trans_isLittleO ?_).congr_left fun p' => by simp
    exact (Asymptotics.isLittleO_pow_sub_sub p (by norm_num : 1 < 2))
  have h3 := h0.fun_add (slopeMap S).hasFDerivAt
  simpa using h3

/-- **The value is a differentiable function of the spin**, and its derivatives are the means of the two matrices in the solution, with the sign changed. -/
theorem spinValue_deriv (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) (hp : ‖p‖ < 1 / 2) :
    ∃ x y : ℝ, HasFDerivAt (spinValue k ν) (-(y • ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
      ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ 2 * spinValue k ν p * x + 2 * p.2 * z = y ∧ 2 * spinValue k ν p * y + 2 * p.1 * (1 - z) = x + 2 * k ∧ |x| ≤ 1 ∧ |y| ≤ 1 := by
  have hν' : ν = σ * (n + m + 1) := by rw [hν, hk]; ring
  rcases le_total 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk
    obtain ⟨⟨Sm, Sp, h⟩, _⟩ := spinValue_spec (by rw [abs_of_nonneg h0]; exact hk) hσ hν hp
    subst hk
    rw [hν'] at h ⊢
    obtain ⟨S, hS⟩ := h.unitSol
    obtain ⟨z, z0, z1, v1, v2⟩ := hS.virial
    exact ⟨meanA S, meanY S, spinValue_deriv_pos m n hσ hp hS, z, z0, z1, v1, v2, meanA_le hS.unit, meanY_le hS.unit⟩
  · have hk0 := hk
    rw [abs_of_nonpos h0] at hk
    have hk' : k = -((m : ℝ) + 1 / 2) := by linarith
    have hk1 : |(m : ℝ) + 1 / 2| = m + 1 / 2 := abs_of_nonneg (by positivity)
    have hν1 : ν = σ * (n + |(m : ℝ) + 1 / 2| + 1 / 2) := by rw [hk1, hν']; ring
    have hpn : ‖-p‖ < 1 / 2 := by rw [norm_neg]; exact hp
    obtain ⟨⟨Sm, Sp, h⟩, _⟩ := spinValue_spec hk1 hσ hν1 hpn
    rw [hν'] at h
    obtain ⟨S, hS⟩ := h.unitSol
    have d := spinValue_deriv_pos m n hσ hpn hS
    -- `spinValue k ν q = spinValue (-k) ν (-q)` near `p`
    have e : spinValue k ν =ᶠ[𝓝 p] fun q => spinValue ((m : ℝ) + 1 / 2) (σ * (n + m + 1)) (-q) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with q hq
      have hq : ‖-q‖ < 1 / 2 := by rw [norm_neg]; exact hq
      have := spinValue_neg hk1 hσ hν1 hq
      rw [neg_neg] at this
      rw [hk', this, hν']
    have e0 := e.self_of_nhds
    obtain ⟨z, z0, z1, v1, v2⟩ := hS.virial
    refine ⟨-meanA S, -meanY S, ?_, z, z0, z1, ?_, ?_, by rw [abs_neg]; exact meanA_le hS.unit, by rw [abs_neg]; exact meanY_le hS.unit⟩
    · refine (((d.comp p (hasFDerivAt_id p).neg).congr_of_eventuallyEq e)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun q => ?_
      simp [slopeMap]
      ring
    · rw [e0]
      simp only [Prod.snd_neg] at v1
      linear_combination -v1
    · rw [e0, hk']
      simp only [Prod.fst_neg] at v2
      linear_combination -v2

/-! ## The slopes, the law and the lines -/

theorem nu_sq (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) : 1 ≤ ν ^ 2 := by
  rw [hν, mul_pow, hσ, one_mul, hk]
  have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- **The slopes without spin**: `−4kν/(4ν² − 1)` in `aω`, and `−2k/(4ν² − 1)` in `aμ`. -/
theorem spinValue_slopes (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) :
    HasFDerivAt (spinValue k ν) (-((4 * k * ν / (4 * ν ^ 2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * k / (4 * ν ^ 2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 := by
  obtain ⟨x, y, d, z, _, _, v1, v2, _, _⟩ := spinValue_deriv hk hσ hν (p := 0) (by rw [norm_zero]; norm_num)
  rw [spinValue_zero hk hσ hν] at v1 v2
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, add_zero] at v1 v2
  have h4 : 4 * ν ^ 2 - 1 ≠ 0 := by have := nu_sq hk hσ hν; linarith
  have hx : x = 2 * k / (4 * ν ^ 2 - 1) := by rw [eq_div_iff h4]; linear_combination v2 + 2 * ν * v1
  have hy : y = 4 * k * ν / (4 * ν ^ 2 - 1) := by rw [← v1, hx]; ring
  rwa [hx, hy] at d

/-- **The law of the values**: the solutions drop out, and the value alone satisfies an equation in `α = aω` and `β = aμ`. -/
theorem spinValue_law (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) (hp : ‖p‖ < 1 / 2) :
    2 * spinValue k ν p * (p.1 * fderiv ℝ (spinValue k ν) p (0, 1) + p.2 * fderiv ℝ (spinValue k ν) p (1, 0)) -
      (p.1 * fderiv ℝ (spinValue k ν) p (1, 0) + p.2 * fderiv ℝ (spinValue k ν) p (0, 1)) + 2 * k * p.2 - 2 * p.1 * p.2 = 0 := by
  obtain ⟨x, y, d, z, _, _, v1, v2, _, _⟩ := spinValue_deriv hk hσ hν hp
  rw [d.fderiv]
  simp
  linear_combination (-p.1) * v1 - p.2 * v2

/-- The square picks one number from the list. -/
theorem sq_list {q q' b k : ℝ} (hb : |b| < 1 / 2) (hk : |k| ≤ q') (hq : 1 / 2 ≤ q) (hq' : 1 / 2 ≤ q') (hd : ∃ z : ℤ, q' - q = z) {x : ℝ} (hx : |x - q| ≤ |b|) (h : x ^ 2 + 2 * k * b - b ^ 2 = q' ^ 2) : q' = q := by
  obtain ⟨z, hz⟩ := hd
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have hB0 := abs_nonneg b
  have hbb : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  have hkb : |k * b| ≤ q' * |b| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hk hB0
  obtain ⟨kb1, kb2⟩ := abs_le.1 hkb
  have hx0 : 0 ≤ x := by linarith
  have up : x ≤ q' + |b| := le_of_sq_le_sq (by nlinarith) (by linarith)
  have lo : q' - |b| ≤ x := le_of_sq_le_sq (by nlinarith) hx0
  have z1 : z < 1 := by exact_mod_cast (by rw [← hz]; linarith : (z : ℝ) < 1)
  have z2 : -1 < z := by exact_mod_cast (by rw [← hz]; push_cast; linarith : ((-1 : ℤ) : ℝ) < z)
  have z0 : z = 0 := by omega
  rw [z0] at hz
  push_cast at hz
  linarith

/-- **The exact value on the line `aω = aμ`**: `(ℓ − ½)² = (ν − ½)² − 2kb + b²`, and `ℓ − ½` has the sign of `ν − ½`. -/
theorem spinValue_line (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) {b : ℝ} (hb : |b| < 1 / 2) :
    spinValue k ν (b, b) = 1 / 2 + σ * √((ν - 1 / 2) ^ 2 - 2 * k * b + b ^ 2) := by
  have hn : ‖((b, b) : ℝ × ℝ)‖ = |b| := by rw [Prod.norm_def, max_self]; rfl
  obtain ⟨⟨Sm, Sp, h⟩, hl⟩ := spinValue_spec hk hσ hν (p := (b, b)) (by rw [hn]; exact hb)
  rw [hn] at hl
  obtain ⟨n', σ', hσ', e⟩ := line_law m hk h (one_mul b) (one_mul b)
  have e' : (spinValue k ν (b, b) - 1 / 2) ^ 2 + 2 * k * b - b ^ 2 = (σ' * (n' + |k| + 1 / 2) - 1 / 2) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast at e ⊢
    linear_combination e
  set l := spinValue k ν (b, b)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn0' : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
  -- the size of `ν' − ½` for either sign
  have size : ∀ (j : ℕ) (τ : ℝ), τ ^ 2 = 1 → ∃ i : ℕ, (τ * (j + |k| + 1 / 2) - 1 / 2) ^ 2 = (i + |k|) ^ 2 := fun j τ hτ => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hτ.trans (one_pow 2).symm) with h1 | h1
    · exact ⟨j, by rw [h1]; ring⟩
    · exact ⟨j + 1, by rw [h1]; push_cast; ring⟩
  obtain ⟨i', hi'⟩ := size n' σ' hσ'
  rw [hi'] at e'
  have hσc := sq_eq_sq_iff_eq_or_eq_neg.1 (hσ.trans (one_pow 2).symm)
  -- the distance of `ℓ − ½` from zero, near that of `ν − ½`
  obtain ⟨i, hi, hx⟩ : ∃ i : ℕ, σ * (ν - 1 / 2) = i + |k| ∧ |σ * (l - 1 / 2) - (i + |k|)| ≤ |b| := by
    have hσa : |σ| = 1 := by rcases hσc with h1 | h1 <;> rw [h1] <;> norm_num
    have hx : ∀ i : ℕ, σ * (ν - 1 / 2) = i + |k| → |σ * (l - 1 / 2) - (i + |k|)| ≤ |b| := fun i hi => by
      rw [← hi, ← mul_sub, abs_mul, hσa, one_mul, show l - 1 / 2 - (ν - 1 / 2) = l - ν by ring]; exact hl
    rcases hσc with h1 | h1
    · have hi : σ * (ν - 1 / 2) = n + |k| := by rw [hν, h1]; ring
      exact ⟨n, hi, hx n hi⟩
    · have hi : σ * (ν - 1 / 2) = ((n + 1 : ℕ) : ℝ) + |k| := by rw [hν, h1]; push_cast; ring
      exact ⟨n + 1, hi, hx (n + 1) hi⟩
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi0' : (0 : ℝ) ≤ i' := Nat.cast_nonneg i'
  have hq := sq_list (q := i + |k|) (q' := i' + |k|) (k := k) (x := σ * (l - 1 / 2)) hb (by linarith) (by rw [hk]; linarith) (by rw [hk]; linarith) ⟨(i' : ℤ) - i, by push_cast; ring⟩ hx (by rw [mul_pow, hσ, one_mul]; exact e')
  have hν2 : (ν - 1 / 2) ^ 2 = (i + |k|) ^ 2 := by rw [← hi, mul_pow, hσ, one_mul]
  have hs : (ν - 1 / 2) ^ 2 - 2 * k * b + b ^ 2 = (σ * (l - 1 / 2)) ^ 2 := by rw [hν2, ← hq, ← e', mul_pow, hσ]; ring
  have hpos : 0 ≤ σ * (l - 1 / 2) := by
    have := (abs_le.1 hx).1
    rw [hk] at this
    linarith
  rw [hs, Real.sqrt_sq hpos, ← mul_assoc, ← sq, hσ]; ring

/-- **The exact value on the line `aω = −aμ`.** -/
theorem spinValue_line' (hk : |k| = m + 1 / 2) (hσ : σ ^ 2 = 1) (hν : ν = σ * (n + |k| + 1 / 2)) {b : ℝ} (hb : |b| < 1 / 2) :
    spinValue k ν (b, -b) = -(1 / 2) + σ * √((ν + 1 / 2) ^ 2 - 2 * k * b + b ^ 2) := by
  have hν' : -ν = -σ * (n + |k| + 1 / 2) := by rw [hν]; ring
  have hσ' : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  have h1 := spinValue_line hk hσ' hν' hb
  have h2 := spinValue_flip hk hσ' hν' (p := (b, b)) (by rw [Prod.norm_def, max_self]; exact hb)
  rw [neg_neg] at h2
  rw [h2, h1, show (-ν - 1 / 2) ^ 2 = (ν + 1 / 2) ^ 2 by ring]
  ring

end RH.DiracTwistor
