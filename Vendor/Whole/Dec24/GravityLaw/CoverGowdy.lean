import Vendor.Whole.Dec24.GravityLaw.CoverMul

/-!
# The covers of every degree of a Gowdy space-time

`HoleCover.lean` and `CoverSum.lean` put the covers of degree `p` and `pᵏ` on the polarised-or-not Gowdy space-times
(`cover_isGowdySolution`, `hecke_covers`, `cover_hecke`, `cover_pow_isGowdySolution`, `cover_pow_hecke`). Here every degree.

For `a d = n` and `b`, the cover `(a, b, d)` of a Gowdy pair `(P, Q)` is `degP P a d`, `degQ Q a d b`: the pair of
`HoleCover.lean` with shift `log(a/d)` in `P`, translation `b/d` in `Q` and area-time shift `log(a d)`.

* **`deg_isGowdySolution`**: it is a Gowdy solution, on `τ > T₀ − log n`, with period `n ℓ`.
* **`gowdyPt_deg`**: its shape at `r` is `(a z + b)/d`, `z` the shape of `(P, Q)` at the point `r` moved by `log n` in area time.
* **`cover_all_hecke`**: for an odd Hecke wave `ψ` and its coefficients `b`: the sum of `ψ` over the shapes of all covers of degree
  `n` is `√n · b(n) · ψ` of the shape of the space-time (`wave_coverAll`).
* **`cover_all_count`**: there are `σ₁(n)` covers of degree `n`.

On the proof path: it carries `coverAll` from functions of the shape to the space-times themselves, so the laws of
`CoverMul.lean` hold for the covers of the Gowdy solutions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Finset RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.Root RH.BilliardBound UpperHalfPlane

/-- The `P` of the cover `(a, b, d)`. -/
def degP (P : Coord 2 → ℝ) (a d : ℕ) : Coord 2 → ℝ :=
  coverP P (Real.log ((a : ℝ) / d)) (Real.log ((a : ℝ) * d))

/-- The `Q` of the cover `(a, b, d)`. -/
def degQ (Q : Coord 2 → ℝ) (a d : ℕ) (b : ℝ) : Coord 2 → ℝ :=
  coverQ Q (Real.log ((a : ℝ) / d)) (b / d) (Real.log ((a : ℝ) * d))

/-- **Every cover of a Gowdy solution is a Gowdy solution.** -/
theorem deg_isGowdySolution {P Q : Coord 2 → ℝ} {T0 ℓ : ℝ} (h : IsGowdySolution P Q T0 ℓ) {a d : ℕ} (ha : 0 < a)
    (hd : 0 < d) (b : ℝ) :
    IsGowdySolution (degP P a d) (degQ Q a d b) (T0 - Real.log ((a : ℝ) * d)) ((a : ℝ) * d * ℓ) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have := cover_isGowdySolution h (Real.log ((a : ℝ) / d)) (b / d) (Real.log ((a : ℝ) * d))
  rwa [Real.exp_log (mul_pos ha0 hd0)] at this

/-- **The shape of the cover `(a, b, d)` is `(a z + b)/d`.** -/
theorem gowdyPt_deg (P Q : Coord 2 → ℝ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℝ) (r : Coord 2) :
    ((gowdyPt (degP P a d) (degQ Q a d b) r : ℍ) : ℂ) =
      ((a : ℂ) * ((gowdyPt P Q (zoom (Real.log ((a : ℝ) * d)) r) : ℍ) : ℂ) + (b : ℂ)) / (d : ℂ) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold degP degQ
  rw [gowdyPt_cover, Real.exp_log (div_pos ha0 hd0)]
  push_cast
  field_simp

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The wave on the covers of degree `n` of a space-time.** The sum of `ψ` over the shapes of all covers of degree `n` is
`√n · b(n) · ψ` of the shape of the space-time, at the point moved by `log n` in area time. -/
theorem cover_all_hecke (h : HeckeWave ψ s lam) {b : ℕ → ℂ} (hb : HeckeRec b)
    (hbp : ∀ p : ℕ, p.Prime → b p = lam p / ((√(p : ℝ) : ℝ) : ℂ)) {n : ℕ} (hn : 0 < n) (P Q : Coord 2 → ℝ)
    (r : Coord 2) :
    ∑ x ∈ n.divisorsAntidiagonal, ∑ j ∈ range x.2,
        ψ ((gowdyPt (degP P x.1 x.2) (degQ Q x.1 x.2 (j : ℝ)) r : ℍ) : ℂ) =
      ((√(n : ℝ) : ℝ) : ℂ) * b n * ψ ((gowdyPt P Q (zoom (Real.log n) r) : ℍ) : ℂ) := by
  have hz : 0 < ((gowdyPt P Q (zoom (Real.log n) r) : ℍ) : ℂ).im := by
    rw [gowdyPt_im]
    exact Real.exp_pos _
  rw [← wave_coverAll h hb hbp n hn _ hz]
  unfold coverAll blk
  refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  have e : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by exact_mod_cast hmul
  rw [gowdyPt_deg P Q (dA_pos hx).1 (dA_pos hx).2, e, Complex.ofReal_natCast]

/-- There are `σ₁(n)` covers of degree `n`. -/
theorem cover_all_count (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (range x.2).card = ArithmeticFunction.sigma 1 n := by
  have h := cover_count_all n 0
  unfold coverAll blk at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  simp only [Finset.card_range]
  exact_mod_cast h

end RH.GravityLaw.HoleLattice
