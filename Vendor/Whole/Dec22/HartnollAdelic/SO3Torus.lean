import Vendor.Whole.Dec22.YangMillsTheta.AreaTransform

/-!
# The SO(3) torus: the even spins of the Yang–Mills torus, and its area transform

The continuum SU(2) torus `ymTorus t = ∑_k e^{−k(k+2)t}` sums over all spins `k/2`; the 't Hooft-twisted torus weights
spin `k/2` by `(−1)^k`. Their average keeps the integer spins `j = k/2`, the irreducible representations of
`SO(3) = SU(2)/{±1}`.

* `hasSum_ymTorusSO3`: `(ymTorus t + ymTorusTwisted t)/2 = ∑_j e^{−4j(j+1)t}`, the torus of gauge group `SO(3)`.
* `hy_casimir_weight`: Hartnoll–Yang's rotor weight `e^{−Mτℓ(ℓ+2)/4}` (arXiv:2612.30019 eq. 128, spin `ℓ/2`, `ℓ` even) is the
  torus weight `e^{−ℓ(ℓ+2)t}` at `t = Mτ/4`.
* `mellin_heatTraceSO3`: for `Re s > ½`, the area transform of the `SO(3)` torus is `(1 − 2^{−2s}) Γ(s) ζ(2s)`, the sum of
  `Γ(s) n^{−2s}` over odd `n`.

Why it is here: Hartnoll–Yang's adelic sigma model has the Archimedean group `G(ℝ) = PGL(1, ℍ_ℝ) = SO(3)` and only even
`ℓ`. Their partition function is this torus with the spin-`ℓ/2` term weighted by `∑_i L_{ℓi}(s + ℓ/2)^M`. It joins
`RH.YangMillsTheta` to that model.
-/

set_option autoImplicit false

namespace RH.YangMillsTheta

open Real

/-- The `SO(3)` torus: the even-spin half of the `SU(2)` torus. -/
noncomputable def ymTorusSO3 (t : ℝ) : ℝ := (ymTorus t + ymTorusTwisted t) / 2

/-- The `SO(3)` torus with the Casimir shifted to `(k + 1)²`. -/
noncomputable def heatTraceSO3 (t : ℝ) : ℝ := (heatTrace t + heatTraceTwisted t) / 2

theorem summable_casimir_twisted {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ => (-1) ^ k * rexp (-((k : ℝ) * (k + 2)) * t) := by
  refine Summable.of_norm ?_
  simpa [abs_mul, abs_exp] using summable_casimir ht

/-- **The `SO(3)` torus sums over the integer spins**: `(ymTorus t + ymTorusTwisted t)/2 = ∑_j e^{−4j(j+1)t}`. -/
theorem hasSum_ymTorusSO3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => rexp (-(4 * ((j : ℝ) * (j + 1))) * t)) (ymTorusSO3 t) := by
  set f : ℕ → ℝ := fun k => (rexp (-((k : ℝ) * (k + 2)) * t) + (-1) ^ k * rexp (-((k : ℝ) * (k + 2)) * t)) / 2
    with hf
  have h : HasSum f (ymTorusSO3 t) := by
    have := ((summable_casimir ht).hasSum.add (summable_casimir_twisted ht).hasSum).div_const 2
    simpa [hf, ymTorusSO3, ymTorus, ymTorusTwisted] using this
  have hodd : ∀ k, k ∉ Set.range (fun j : ℕ => 2 * j) → f k = 0 := by
    intro k hk
    have hk' : ¬ Even k := fun ⟨j, hj⟩ => hk ⟨j, by show 2 * j = k; omega⟩
    rw [Nat.not_even_iff_odd] at hk'
    simp [hf, hk'.neg_one_pow]
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun a b h => by simpa using h
  have h2 := (hinj.hasSum_iff hodd).2 h
  refine h2.congr_fun ?_ |> id
  intro j
  simp only [hf, Function.comp, pow_mul, neg_one_sq, one_pow, one_mul]
  push_cast
  ring_nf

/-- **Hartnoll–Yang's rotor weight is the torus weight**: `e^{−Mτℓ(ℓ+2)/4} = e^{−ℓ(ℓ+2)t}` at `t = Mτ/4`. -/
theorem hy_casimir_weight (M τ : ℝ) (ℓ : ℕ) :
    rexp (-(M * τ) * ((ℓ : ℝ) * (ℓ + 2)) / 4) = rexp (-((ℓ : ℝ) * (ℓ + 2)) * (M * τ / 4)) := by
  congr 1
  ring

/-- `heatTraceSO3 t = ∑_k ((1 + (−1)^k)/2) e^{−(k+1)² t}`. -/
theorem hasSum_heatTraceSO3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (1 + (-1) ^ k) / 2 * rexp (-((k : ℝ) + 1) ^ 2 * t)) (heatTraceSO3 t) := by
  have := ((hasSum_heatTrace ht).add (hasSum_heatTraceTwisted ht)).div_const 2
  refine this.congr_fun ?_ |> id
  intro k
  ring

/-- `∑_k ((1 + (−1)^k)/2)/(k + 1)^w = (1 − 2^{−w}) ζ(w)`, the sum over odd `n`, for `Re w > 1`. -/
theorem hasSum_odd_zeta {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun k : ℕ => ((1 + (-1 : ℂ) ^ k) / 2) / ((k : ℂ) + 1) ^ w) ((1 - 2 ^ (-w)) * riemannZeta w) := by
  have h := ((hasSum_zeta hw).add (hasSum_eta hw)).div_const 2
  have e : (riemannZeta w + (1 - 2 ^ (1 - w)) * riemannZeta w) / 2 = (1 - 2 ^ (-w)) * riemannZeta w := by
    rw [show (1 : ℂ) - w = 1 + -w by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    ring
  rw [e] at h
  refine h.congr_fun ?_ |> id
  intro k
  ring

/-- **The area transform of the `SO(3)` torus is `(1 − 2^{−2s}) Γ(s) ζ(2s)`**, for `Re s > ½`. -/
theorem mellin_heatTraceSO3 {s : ℂ} (hs : 1 / 2 < s.re) :
    mellin (fun t => (heatTraceSO3 t : ℂ)) s = (1 - 2 ^ (-(2 * s))) * (Complex.Gamma s * riemannZeta (2 * s)) := by
  have hs0 : 0 < s.re := by linarith
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hsum : Summable fun k : ℕ => ‖((1 + (-1 : ℂ) ^ k) / 2)‖ / (((k : ℝ) + 1) ^ 2) ^ s.re := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (summable_sq_rpow hs)
    have hb : ‖((1 + (-1 : ℂ) ^ k) / 2)‖ ≤ 1 := by
      rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [h] <;> norm_num
    have hp : 0 < (((k : ℝ) + 1) ^ 2) ^ s.re := by positivity
    rw [div_le_div_iff_of_pos_right hp]
    exact hb
  have h := hasSum_mellin (a := fun k : ℕ => (1 + (-1 : ℂ) ^ k) / 2) (p := fun k : ℕ => ((k : ℝ) + 1) ^ 2)
    (F := fun t => (heatTraceSO3 t : ℂ)) (fun k => Or.inr (by positivity)) hs0
    (fun t ht => by
      have := Complex.hasSum_ofReal.2 (hasSum_heatTraceSO3 ht)
      refine this.congr_fun ?_ |> id
      intro k
      push_cast
      ring)
    hsum
  refine h.unique ?_
  have hz := (hasSum_odd_zeta hs2).mul_left (Complex.Gamma s)
  rw [show (1 - (2 : ℂ) ^ (-(2 * s))) * (Complex.Gamma s * riemannZeta (2 * s)) =
    Complex.Gamma s * ((1 - 2 ^ (-(2 * s))) * riemannZeta (2 * s)) by ring]
  refine hz.congr_fun ?_ |> id
  intro k
  rw [sq_cpow]
  ring

end RH.YangMillsTheta
