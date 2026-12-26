import Vendor.Whole.Dec26.DiracTwistor.GlobalMove
import Vendor.Whole.Dec26.DiracTwistor.SpinPainleve

/-!
# The electron's constant at every spin of the hole

Tom, 2026-12-26: "larger spins, where neighbouring bands can touch".

`allValue k j p` is the value with the name `j ∈ ℤ` at the spin `p = (aω, aμ)`, for any half-integer `k` and any spin, large or small. Without spin it is the whole number `whole k j`: `j + |k| + ½` for `j ≥ 0`,
`j + ½ − |k|` for `j < 0`.

* **`allValue_iff`**: the values of the electron's constant are exactly the numbers `allValue k j (aω, aμ)`, `j ∈ ℤ`.
* **`allValue_strictMono`**: they keep the order of the whole numbers and never touch.
* `allValue_lipschitz`: each moves by at most `max(|Δaω|, |Δaμ|)`. `allValue_eq_spinValue`: for small spins they are those of `SpinValue.lean`.
* **`allValue_deriv`**, **`allValue_law`**: each is differentiable everywhere, and satisfies the law of `SpinValue.lean` everywhere.
* **`allValue_line`**: on `aω = aμ = b` it is `½ ± √((ν − ½)² − 2kb + b²)` for every `b`, except the lowest positive one, which is a straight line: **`allValue_line_zero`**: `|k| + ½ ∓ b`. So it vanishes: at `|b| = |k| + ½` the
  electron's constant is zero (`allValue_vanishes`).
* **`gap_closes`**: on that line the distance between the lowest positive value and the highest negative one goes to zero as the spin grows, and is never zero.

**What it teaches.** The bands of `constant_near` overlap when the spin is large, but the values in them do not meet: each whole number names one value for every spin. What keeps them apart is the pole: only one solution is bounded
there, so one value has one solution (`one_solution`). Nothing keeps them far apart: two neighbours can come as close as one likes. And the electron's constant, which could not vanish around a slow hole, does vanish around a fast
one, and with it its square, which on short waves is Carter's constant.

**Triviality check.** The names are given by the order of the values in the finite pieces (`GlobalCut.lean`), and `allValue_iff` says that nothing is left out and nothing added. The kink that the square root would have on the lowest
line is excluded by `allValue_deriv`: the value goes straight through zero.

Along the curves of the law the values solve Painlevé's third equation at every spin with `|aμ| < aω` (`GlobalPainleve.lean`), and at every spin with `|aω| < |aμ|`, the bound electron (`BoundPainleve.lean`).

What is not here: the values away from the lines in closed form; how fast neighbours approach each other off the line.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

/-! ## Any half-integer -/

/-- The whole number with the name `j`. -/
def whole (k : ℝ) (j : ℤ) : ℝ := if 0 ≤ j then (j : ℝ) + |k| + 1 / 2 else (j : ℝ) + 1 / 2 - |k|

/-- **The value of the electron's constant with the name `j`**, for the angular momentum `k` about the axis and the spin `p = (aω, aμ)`. -/
def allValue (k : ℝ) (j : ℤ) (p : ℝ × ℝ) : ℝ := gv ⌊|k|⌋₊ j (if 0 ≤ k then p else -p)

variable {k : ℝ} {m : ℕ}

theorem floor_k (hk : |k| = m + 1 / 2) : ⌊|k|⌋₊ = m := by
  rw [hk, Nat.floor_eq_iff (by positivity)]
  constructor <;> push_cast <;> linarith

theorem allValue_pos (hk : |k| = m + 1 / 2) (h0 : 0 ≤ k) (j : ℤ) (p : ℝ × ℝ) : allValue k j p = gv m j p := by rw [allValue, floor_k hk, if_pos h0]
theorem allValue_neg (hk : |k| = m + 1 / 2) (h0 : k < 0) (j : ℤ) (p : ℝ × ℝ) : allValue k j p = gv m j (-p) := by rw [allValue, floor_k hk, if_neg (not_le.2 h0)]

theorem whole_eq (hk : |k| = m + 1 / 2) (j : ℤ) : whole k j = nu m j := by
  unfold whole nu
  rw [hk]
  split_ifs <;> ring

/-- Without spin the value is the whole number. -/
theorem allValue_zero (hk : |k| = m + 1 / 2) (j : ℤ) : allValue k j 0 = whole k j := by
  rw [allValue, floor_k hk, neg_zero, ite_self, gv_zero, whole_eq hk]

/-- **Different names, different values, in order**, at every spin. -/
theorem allValue_strictMono (k : ℝ) (p : ℝ × ℝ) : StrictMono fun j => allValue k j p := gv_strictMono _ _

/-- **No value moves faster than the spin.** -/
theorem allValue_lipschitz (k : ℝ) (j : ℤ) (p p' : ℝ × ℝ) : |allValue k j p - allValue k j p'| ≤ ‖p - p'‖ := by
  unfold allValue
  split_ifs
  · exact gv_lipschitz _ _ _ _
  · refine (gv_lipschitz _ _ _ _).trans (le_of_eq ?_)
    rw [← norm_neg]; congr 1; abel

theorem AngSol.unscale {a w k μ : ℝ} {l : ℂ} {Sm Sp : ℝ → ℂ} (h : AngSol 1 ((a * w : ℝ) : ℂ) k ((a * μ : ℝ) : ℂ) l Sm Sp) : AngSol a w k μ l Sm Sp where
  diffm := h.diffm
  diffp := h.diffp
  eqm θ hθ := by have e := h.eqm θ hθ; rw [angM] at e ⊢; push_cast at e ⊢; linear_combination e
  eqp θ hθ := by have e := h.eqp θ hθ; rw [angP] at e ⊢; push_cast at e ⊢; linear_combination e
  bdd := h.bdd
  ne := h.ne

/-- **The values of the electron's constant are exactly the named ones**, for every spin, energy and rest mass. -/
theorem allValue_iff (hk : |k| = m + 1 / 2) (a w μ : ℝ) (l : ℂ) : (∃ Sm Sp : ℝ → ℂ, AngSol a w k μ l Sm Sp) ↔ ∃ j : ℤ, l = allValue k j (a * w, a * μ) := by
  constructor
  · rintro ⟨Sm, Sp, h⟩
    have him : l = ((l.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using constant_real h)
    rw [him] at h ⊢
    have h' := h.scale
    rcases le_or_gt 0 k with h0 | h0
    · have hk' := hk
      rw [abs_of_nonneg h0] at hk'
      rw [hk'] at h'
      obtain ⟨j, hj⟩ := gv_cover m (p := (a * w, a * μ)) h'
      exact ⟨j, by rw [allValue_pos hk h0, hj]⟩
    · have hk' := hk
      rw [abs_of_neg h0] at hk'
      have h2 := h'.swap
      rw [hk'] at h2
      obtain ⟨j, hj⟩ := gv_cover m (p := -(a * w, a * μ)) h2
      exact ⟨j, by rw [allValue_neg hk h0, hj]⟩
  · rintro ⟨j, rfl⟩
    rcases le_or_gt 0 k with h0 | h0
    · have hk' := hk
      rw [abs_of_nonneg h0] at hk'
      obtain ⟨_, _, _, Sm, Sp, f, _⟩ := gv_vec m j (a * w, a * μ)
      rw [allValue_pos hk h0]
      refine ⟨Sm, Sp, AngSol.unscale ?_⟩
      rw [hk']; exact f
    · have hk' := hk
      rw [abs_of_neg h0] at hk'
      obtain ⟨_, _, _, Sm, Sp, f, _⟩ := gv_vec m j (-(a * w, a * μ))
      rw [allValue_neg hk h0]
      refine ⟨Sp, Sm, AngSol.unscale ?_⟩
      have h2 := f.swap
      rw [← hk'] at h2
      simpa using h2

/-- For small spins these are the values of `SpinValue.lean`. -/
theorem allValue_eq_spinValue (hk : |k| = m + 1 / 2) (j : ℤ) {p : ℝ × ℝ} (hp : ‖p‖ < 1 / 2) : allValue k j p = spinValue k (whole k j) p := by
  obtain ⟨n, σ, hσ, hν⟩ : ∃ (n : ℕ) (σ : ℝ), σ ^ 2 = 1 ∧ whole k j = σ * (n + |k| + 1 / 2) := by
    rcases le_or_gt 0 j with hj | hj
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      exact ⟨i, 1, by norm_num, by rw [whole, if_pos hj]; push_cast; ring⟩
    · refine ⟨(-j - 1).toNat, -1, by norm_num, ?_⟩
      have e : (((-j - 1).toNat : ℕ) : ℝ) = -(j : ℝ) - 1 := by
        have : (((-j - 1).toNat : ℕ) : ℤ) = -j - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
      rw [whole, if_neg (not_le.2 hj), e]; ring
  obtain ⟨Sm, Sp, h⟩ := (allValue_iff hk 1 p.1 p.2 _).2 ⟨j, rfl⟩
  rw [one_mul, one_mul] at h
  refine spinValue_unique hk hσ hν hp h ?_
  have := allValue_lipschitz k j p 0
  rwa [allValue_zero hk, sub_zero] at this

/-! ## The derivative and the law, everywhere -/

/-- **Each value is differentiable at every spin**, with the means in its solution as slopes. -/
theorem allValue_deriv (hk : |k| = m + 1 / 2) (j : ℤ) (p : ℝ × ℝ) :
    ∃ x y : ℝ, HasFDerivAt (allValue k j) (-(y • ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
      ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ 2 * allValue k j p * x + 2 * p.2 * z = y ∧ 2 * allValue k j p * y + 2 * p.1 * (1 - z) = x + 2 * k ∧ |x| ≤ 1 ∧ |y| ≤ 1 := by
  rcases le_or_gt 0 k with h0 | h0
  · have hk' := hk
    rw [abs_of_nonneg h0] at hk'
    have e : allValue k j = gv m j := funext fun q => allValue_pos hk h0 j q
    obtain ⟨S, hS⟩ := gv_unit m j p
    obtain ⟨z, z0, z1, v1, v2⟩ := hS.virial
    rw [e, hk']
    exact ⟨meanA S, meanY S, gv_deriv m j hS, z, z0, z1, v1, v2, meanA_le hS.unit, meanY_le hS.unit⟩
  · have hk' : k = -((m : ℝ) + 1 / 2) := by rw [abs_of_neg h0] at hk; linarith
    have e : allValue k j = fun q => gv m j (-q) := funext fun q => allValue_neg hk h0 j q
    obtain ⟨S, hS⟩ := gv_unit m j (-p)
    obtain ⟨z, z0, z1, v1, v2⟩ := hS.virial
    rw [e]
    refine ⟨-meanA S, -meanY S, ?_, z, z0, z1, ?_, ?_, by rw [abs_neg]; exact meanA_le hS.unit, by rw [abs_neg]; exact meanY_le hS.unit⟩
    · refine ((gv_deriv m j hS).comp p (hasFDerivAt_id p).neg).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun q => ?_
      simp [slopeMap]
      ring
    · simp only [Prod.snd_neg] at v1
      linear_combination -v1
    · rw [hk']
      simp only [Prod.fst_neg] at v2
      linear_combination -v2

/-- **The law of the values holds at every spin.** -/
theorem allValue_law (hk : |k| = m + 1 / 2) (j : ℤ) (p : ℝ × ℝ) :
    2 * allValue k j p * (p.1 * fderiv ℝ (allValue k j) p (0, 1) + p.2 * fderiv ℝ (allValue k j) p (1, 0)) -
      (p.1 * fderiv ℝ (allValue k j) p (1, 0) + p.2 * fderiv ℝ (allValue k j) p (0, 1)) + 2 * k * p.2 - 2 * p.1 * p.2 = 0 := by
  obtain ⟨x, y, d, z, _, _, v1, v2, _, _⟩ := allValue_deriv hk j p
  rw [d.fderiv]
  simp
  linear_combination (-p.1) * v1 - p.2 * v2

/-! ## The line `aω = aμ`, for every spin -/

theorem gv_sol (m : ℕ) (j : ℤ) (p : ℝ × ℝ) : ∃ Sm Sp : ℝ → ℂ, AngSol 1 p.1 (((m : ℝ) + 1 / 2 : ℝ) : ℂ) p.2 (gv m j p) Sm Sp := by
  obtain ⟨_, _, _, Sm, Sp, f, _⟩ := gv_vec m j p
  exact ⟨Sm, Sp, f⟩

/-- **The square is constant along the line.** -/
theorem gv_line_sq (m : ℕ) (j : ℤ) (b : ℝ) : (gv m j (b, b) - 1 / 2) ^ 2 + 2 * ((m : ℝ) + 1 / 2) * b - b ^ 2 = (nu m j - 1 / 2) ^ 2 := by
  have hk : |(m : ℝ) + 1 / 2| = m + 1 / 2 := abs_of_nonneg (by positivity)
  let h : ℝ → ℝ := fun b => (gv m j (b, b) - 1 / 2) ^ 2 + 2 * ((m : ℝ) + 1 / 2) * b - b ^ 2
  have hc : Continuous h := by
    have := (gv_continuous m j).comp (continuous_id.prodMk continuous_id : Continuous fun b : ℝ => (b, b))
    exact (((this.sub continuous_const).pow 2).add (continuous_const.mul continuous_id)).sub (continuous_id.pow 2)
  -- the root of the square is a whole number and `m + ½`
  have hval : ∀ b, ∃ i : ℤ, 0 ≤ i ∧ h b = ((i : ℝ) + m + 1 / 2) ^ 2 := fun b => by
    obtain ⟨Sm, Sp, f⟩ := gv_sol m j (b, b)
    obtain ⟨n, σ, hσ, e⟩ := line_law m hk f (one_mul b) (one_mul b)
    have e' : h b = (σ * (n + |(m : ℝ) + 1 / 2| + 1 / 2) - 1 / 2) ^ 2 := by
      apply Complex.ofReal_injective
      show ((((gv m j (b, b) - 1 / 2) ^ 2 + 2 * ((m : ℝ) + 1 / 2) * b - b ^ 2 : ℝ)) : ℂ) = _
      push_cast at e ⊢
      linear_combination e
    rw [hk] at e'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hσ.trans (one_pow 2).symm) with h1 | h1
    · exact ⟨n, by omega, by rw [e', h1]; push_cast; ring⟩
    · exact ⟨n + 1, by omega, by rw [e', h1]; push_cast; ring⟩
  let g : ℝ → ℝ := fun b => √(h b) - m - 1 / 2
  have hg : Continuous g := ((Real.continuous_sqrt.comp hc).sub continuous_const).sub continuous_const
  have gz : ∀ b, g b ∈ Set.range ((↑) : ℤ → ℝ) := fun b => by
    obtain ⟨i, hi, e⟩ := hval b
    have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨i, ?_⟩
    show (i : ℝ) = √(h b) - m - 1 / 2
    rw [e, Real.sqrt_sq (by positivity)]; ring
  have hdisc : DiscreteTopology (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
  have hconst : g b = g 0 := isPreconnected_univ.constant_of_mapsTo (T := Set.range ((↑) : ℤ → ℝ)) (isDiscrete_iff_discreteTopology.2 hdisc) hg.continuousOn (fun x _ => gz x) (mem_univ b) (mem_univ 0)
  have hs : ∀ b, h b = (g b + m + 1 / 2) ^ 2 := fun b => by
    obtain ⟨i, _, e⟩ := hval b
    show h b = (√(h b) - m - 1 / 2 + m + 1 / 2) ^ 2
    rw [show √(h b) - m - 1 / 2 + m + 1 / 2 = √(h b) by ring, Real.sq_sqrt (by rw [e]; positivity)]
  have h0 : h 0 = (nu m j - 1 / 2) ^ 2 := by
    show (gv m j ((0 : ℝ), (0 : ℝ)) - 1 / 2) ^ 2 + 2 * ((m : ℝ) + 1 / 2) * 0 - 0 ^ 2 = _
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, gv_zero]; ring
  show h b = _
  rw [hs, hconst, ← hs, h0]

/-- The names other than `0`: a square root, with the sign of the whole number. -/
theorem gv_line (m : ℕ) {j : ℤ} (hj : j ≠ 0) (b : ℝ) : gv m j (b, b) = 1 / 2 + (if 0 < j then 1 else -1) * √((nu m j - 1 / 2) ^ 2 - 2 * ((m : ℝ) + 1 / 2) * b + b ^ 2) := by
  set s : ℝ := if 0 < j then 1 else -1 with hs
  have hs2 : s ^ 2 = 1 := by rw [hs]; split_ifs <;> norm_num
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR : ∀ b : ℝ, 0 < (nu m j - 1 / 2) ^ 2 - 2 * ((m : ℝ) + 1 / 2) * b + b ^ 2 := fun b => by
    have hq : ((m : ℝ) + 3 / 2) ^ 2 ≤ (nu m j - 1 / 2) ^ 2 := by
      unfold nu
      split_ifs with h
      · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
        nlinarith
      · have h1 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        nlinarith
    nlinarith [sq_nonneg (b - ((m : ℝ) + 1 / 2))]
  let g : ℝ → ℝ := fun b => s * √((nu m j - 1 / 2) ^ 2 - 2 * ((m : ℝ) + 1 / 2) * b + b ^ 2)
  have hf : Continuous fun b : ℝ => gv m j (b, b) - 1 / 2 := ((gv_continuous m j).comp (continuous_id.prodMk continuous_id)).sub continuous_const
  have hg : Continuous g := by fun_prop
  have h := isPreconnected_univ.eq_or_eq_neg_of_sq_eq hf.continuousOn hg.continuousOn (fun b _ => by
    show (gv m j (b, b) - 1 / 2) ^ 2 = (s * √_) ^ 2
    rw [mul_pow, hs2, one_mul, Real.sq_sqrt (hR b).le, ← gv_line_sq m j b]; ring) (fun {b} _ => mul_ne_zero (fun h0 => by rw [h0] at hs2; norm_num at hs2) (Real.sqrt_pos.2 (hR b)).ne')
  -- at zero it is the whole number
  have h0 : gv m j ((0 : ℝ), (0 : ℝ)) - 1 / 2 = nu m j - 1 / 2 := by rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, gv_zero]
  have hg0 : g 0 = nu m j - 1 / 2 := by
    show s * √((nu m j - 1 / 2) ^ 2 - 2 * ((m : ℝ) + 1 / 2) * 0 + 0 ^ 2) = _
    rw [show (nu m j - 1 / 2) ^ 2 - 2 * ((m : ℝ) + 1 / 2) * 0 + 0 ^ 2 = (nu m j - 1 / 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, hs]
    unfold nu
    split_ifs with h1 h2 h2
    · have : (0 : ℝ) ≤ j := by exact_mod_cast h2
      rw [abs_of_nonneg (by linarith)]; ring
    · omega
    · omega
    · have : (j : ℝ) < 0 := by exact_mod_cast (by omega : j < 0)
      rw [abs_of_neg (by linarith)]; ring
  rcases h with h | h
  · have := h (mem_univ b)
    show _ = 1 / 2 + g b
    have h1 : gv m j (b, b) - 1 / 2 = g b := this
    linarith
  · exfalso
    have h1 : gv m j ((0 : ℝ), (0 : ℝ)) - 1 / 2 = -g 0 := h (mem_univ (0 : ℝ))
    rw [h0, hg0] at h1
    have h2 := (hR 0).ne'
    exact h2 (by rw [show nu m j - 1 / 2 = 0 by linarith]; ring)

/-- The point `(b, b)`. -/
def diagPt (b : ℝ) : ℝ × ℝ := (b, b)

theorem gv_diag_deriv (m : ℕ) (j : ℤ) (b : ℝ) : ∃ d : ℝ, HasDerivAt (fun x : ℝ => gv m j (x, x)) d b := by
  obtain ⟨S, hS⟩ := gv_unit m j (diagPt b)
  have hpair : HasDerivAt diagPt (1, 1) b := (hasDerivAt_id' b).prodMk (hasDerivAt_id' b)
  exact ⟨_, (gv_deriv m j hS).comp_hasDerivAt b hpair⟩

/-- **The lowest positive value goes in a straight line**, through zero at `b = m + 1`. -/
theorem gv_line_zero (m : ℕ) (b : ℝ) : gv m 0 (b, b) = m + 1 - b := by
  set κ : ℝ := (m : ℝ) + 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  let f : ℝ → ℝ := fun b => gv m 0 (b, b) - 1 / 2
  let g : ℝ → ℝ := fun b => κ - b
  have hf : Continuous f := ((gv_continuous m 0).comp (continuous_id.prodMk continuous_id)).sub continuous_const
  have hg : Continuous g := continuous_const.sub continuous_id
  have hsq : ∀ b, f b ^ 2 = g b ^ 2 := fun b => by
    have := gv_line_sq m 0 b
    rw [nu, if_pos le_rfl] at this
    show (gv m 0 (b, b) - 1 / 2) ^ 2 = (κ - b) ^ 2
    push_cast at this
    rw [hκ]; linear_combination this
  have f0 : f 0 = κ := by
    show gv m 0 ((0 : ℝ), (0 : ℝ)) - 1 / 2 = κ
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, gv_zero, nu, if_pos le_rfl, hκ]; push_cast; ring
  have left : EqOn f g (Iio κ) := by
    rcases isPreconnected_Iio.eq_or_eq_neg_of_sq_eq hf.continuousOn hg.continuousOn (fun b _ => hsq b) (fun {b} hb => sub_ne_zero.2 (ne_of_gt hb)) with h | h
    · exact h
    · exfalso
      have h1 : f 0 = -(κ - 0) := h (show (0 : ℝ) ∈ Iio κ from hκ0)
      rw [f0] at h1; linarith
  have mid : f κ = 0 := by have := hsq κ; simp only [g, sub_self] at this; exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [this]; norm_num)
  -- the value has a slope at the crossing, so there is no kink
  obtain ⟨d, hd'⟩ := gv_diag_deriv m 0 κ
  have hd : HasDerivAt f d κ := hd'.sub_const (1 / 2)
  have hg' : HasDerivAt g (-1) κ := (hasDerivAt_id' κ).const_sub κ
  have right : EqOn f g (Ioi κ) := by
    rcases isPreconnected_Ioi.eq_or_eq_neg_of_sq_eq hf.continuousOn hg.continuousOn (fun b _ => hsq b) (fun {b} hb => sub_ne_zero.2 (ne_of_lt hb)) with h | h
    · exact h
    · exfalso
      have d1 : HasDerivWithinAt f (-1) (Iic κ) κ := hg'.hasDerivWithinAt.congr (fun x hx => by
        rcases (show x ≤ κ from hx).eq_or_lt with h1 | h1
        · rw [h1, mid]; show 0 = κ - κ; ring
        · exact left h1) (by rw [mid]; show 0 = κ - κ; ring)
      have d2 : HasDerivWithinAt f (-(-1)) (Ici κ) κ := hg'.fun_neg.hasDerivWithinAt.congr (fun x hx => by
        rcases (show κ ≤ x from hx).eq_or_lt with h1 | h1
        · rw [← h1, mid]; show 0 = -(κ - κ); ring
        · exact h h1) (by rw [mid]; show 0 = -(κ - κ); ring)
      have e1 := (uniqueDiffWithinAt_Iic κ).eq_deriv _ hd.hasDerivWithinAt d1
      have e2 := (uniqueDiffWithinAt_Ici κ).eq_deriv _ hd.hasDerivWithinAt d2
      rw [e1] at e2; norm_num at e2
  have all : f b = g b := by
    rcases lt_trichotomy b κ with h | h | h
    · exact left h
    · rw [h, mid]; show 0 = κ - κ; ring
    · exact right h
  have : gv m 0 (b, b) - 1 / 2 = κ - b := all
  rw [hκ] at this; linarith

/-- **The values on the line `aω = aμ`, for every spin.** -/
theorem allValue_line (hk : |k| = m + 1 / 2) {j : ℤ} (hj : j ≠ 0) (b : ℝ) : allValue k j (b, b) = 1 / 2 + (if 0 < j then 1 else -1) * √((whole k j - 1 / 2) ^ 2 - 2 * k * b + b ^ 2) := by
  rw [whole_eq hk]
  rcases le_or_gt 0 k with h0 | h0
  · rw [allValue_pos hk h0, gv_line m hj]
    rw [abs_of_nonneg h0] at hk
    rw [hk]
  · rw [allValue_neg hk h0, show -((b, b) : ℝ × ℝ) = (-b, -b) from rfl, gv_line m hj]
    rw [abs_of_neg h0] at hk
    rw [show k = -((m : ℝ) + 1 / 2) by linarith]
    ring_nf

/-- **The lowest positive value is a straight line.** -/
theorem allValue_line_zero (hk : |k| = m + 1 / 2) (b : ℝ) : allValue k 0 (b, b) = |k| + 1 / 2 - (if 0 ≤ k then b else -b) := by
  rcases le_or_gt 0 k with h0 | h0
  · rw [allValue_pos hk h0, gv_line_zero, if_pos h0, hk]; ring
  · rw [allValue_neg hk h0, show -((b, b) : ℝ × ℝ) = (-b, -b) from rfl, gv_line_zero, if_neg (not_le.2 h0), hk]; ring

/-- **Around a fast hole the electron's constant can be zero**: at `aω = aμ = ±(|k| + ½)`, with the sign of `k`. -/
theorem allValue_vanishes (hk : |k| = m + 1 / 2) : ∃ b : ℝ, |b| = |k| + 1 / 2 ∧ ∃ Sm Sp : ℝ → ℂ, AngSol 1 b k b 0 Sm Sp := by
  have hk0 : 0 ≤ |k| + 1 / 2 := by positivity
  rcases le_or_gt 0 k with h0 | h0
  · refine ⟨|k| + 1 / 2, abs_of_nonneg hk0, ?_⟩
    obtain ⟨Sm, Sp, h⟩ := (allValue_iff hk 1 (|k| + 1 / 2) (|k| + 1 / 2) 0).2 ⟨0, by rw [one_mul, allValue_line_zero hk, if_pos h0, sub_self, Complex.ofReal_zero]⟩
    exact ⟨Sm, Sp, h⟩
  · refine ⟨-(|k| + 1 / 2), by rw [abs_neg, abs_of_nonneg hk0], ?_⟩
    obtain ⟨Sm, Sp, h⟩ := (allValue_iff hk 1 (-(|k| + 1 / 2)) (-(|k| + 1 / 2)) 0).2 ⟨0, by rw [one_mul, allValue_line_zero hk, if_neg (not_le.2 h0), neg_neg, sub_self, Complex.ofReal_zero]⟩
    exact ⟨Sm, Sp, h⟩

/-- **Two neighbours come as close as one likes, and never touch**: on the line `aω = aμ = b` the distance between the lowest positive value and the highest negative one goes to zero as `b` grows. -/
theorem gap_closes (hk : |k| = m + 1 / 2) (h0 : 0 ≤ k) : (∀ b : ℝ, 0 < allValue k 0 (b, b) - allValue k (-1) (b, b)) ∧ Tendsto (fun b : ℝ => allValue k 0 (b, b) - allValue k (-1) (b, b)) atTop (𝓝 0) := by
  refine ⟨fun b => sub_pos.2 (allValue_strictMono k (b, b) (by norm_num : (-1 : ℤ) < 0)), ?_⟩
  have hk' := hk
  rw [abs_of_nonneg h0] at hk'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e : ∀ b : ℝ, allValue k 0 (b, b) - allValue k (-1) (b, b) = √((b - k) ^ 2 + (2 * k + 1)) - (b - k) := fun b => by
    rw [allValue_line_zero hk, if_pos h0, allValue_line hk (by norm_num), if_neg (by norm_num), whole, if_neg (by norm_num), abs_of_nonneg h0]
    rw [show (((-1 : ℤ) : ℝ) + 1 / 2 - k - 1 / 2) ^ 2 - 2 * k * b + b ^ 2 = (b - k) ^ 2 + (2 * k + 1) by push_cast; ring]
    ring
  simp only [e]
  have lim : Tendsto (fun b : ℝ => (2 * k + 1) / (b - k)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun b => ?_) ?_ lim
  · have : b - k ≤ √((b - k) ^ 2 + (2 * k + 1)) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  · filter_upwards [eventually_gt_atTop k] with b hb
    have hx : 0 < b - k := by linarith
    have h1 : √((b - k) ^ 2 + (2 * k + 1)) ≤ (b - k) + (2 * k + 1) / (b - k) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 : ((b - k) + (2 * k + 1) / (b - k)) ^ 2 = (b - k) ^ 2 + 2 * (2 * k + 1) + ((2 * k + 1) / (b - k)) ^ 2 := by field_simp; ring
      rw [h2]
      have := sq_nonneg ((2 * k + 1) / (b - k))
      linarith
    linarith

end RH.DiracTwistor
