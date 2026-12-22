import Vendor.Whole.Dec21.BilliardBound.HeckeWave
import Vendor.Whole.Dec18.TurokCmHartnollMp.Vesica

/-!
# Hartnoll–Zhiboedov's M-theory billiard, its Kasner epochs and Legendre's `j`

Hartnoll–Zhiboedov (arXiv:2611.41791) realise BKL dynamics inside a magnetically sourced AdS₄ black hole of M-theory (ABJM).
Near the singularity the interior is a particle on the hyperbolic plane with walls `u = ±1`, `u² + v² = 1` (their eqs.
2.15–2.17), half a fundamental domain of `Γ(2)`.

* `hzTable`, `table_subset_hzTable`: their domain contains the table of `RH.BilliardBound`.
* `odd_zero_of_reflection`, `hz_walls`: a function on `ℍ` invariant under `SL(2, ℤ)` and odd under `z ↦ −z̄` vanishes on their
  three walls, whose reflections are `z ↦ ±2 − z̄` and `z ↦ 1/z̄`.
* `hecke_wave_hz`: the Hecke wave of `RH.BilliardBound.exists_hecke_wave` vanishes on their walls.
* `hz_dimension`, `hz_principal_series`: their complex dimension `Δ = 3/2 − iμ` (eq. 5.3, `m² = Δ(Δ − 3)`) has
  `RH.SelbergHalf.lap 4 Δ = 9/4 + μ²`; for real `lap 4 Δ`, `lap 4 Δ > 9/4` iff `Re Δ = 3/2`, `Im Δ ≠ 0`. The line is the spin
  axis of `ℍ⁴`.
* `kasner`: the Kasner exponents of a BKL epoch with parameter `u`, `(−u, 1 + u, u(1 + u))/(1 + u + u²)`.
  - `kasner_sum`, `kasner_sum_sq`: `∑ pᵢ = ∑ pᵢ² = 1`.
  - `hz_exponents`: their exponents (eq. 2.13) at `β` are `kasner ((1 + β)/(1 − β))`.
  - `hz_bounce`: their bounce (eq. 5.33) takes the exponents of `u` to those of `u − 1`, permuted.
  - `kasner_inv`, `kasner_neg_one_sub`: `u ↦ 1/u` and `u ↦ −1 − u` permute the exponents.
  - `kasner_cubic`: for `u ≠ −1` the exponents are the roots of `X³ − X² + 256/j(−u)`, `j` Legendre's
    (`RH.CMCorners.jLegendre`).
  - `kasner_one`, `schwarzschild_j`: the Schwarzschild epoch `(−1/3, 2/3, 2/3)` is `u = 1`, where `j = 1728`.

Why it is here: it joins the black-hole interior of M-theory to Hartnoll–Yang's waves (`RH.BilliardBound`), to the spin axis
of `RH.SelbergHalf`, and to Legendre's `j` of `RH.CMCorners` and `RH.Vesica`. No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex UpperHalfPlane
open scoped ComplexConjugate MatrixGroups

/-! ## 1. The table and the walls -/

/-- Hartnoll–Zhiboedov's billiard domain `−1 < u < 1`, `u² + v² > 1` (their eq. 2.17). -/
def hzTable : Set (ℝ × ℝ) := {p | -1 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2}

/-- Their domain contains Hartnoll–Yang's table. -/
theorem table_subset_hzTable : table ⊆ hzTable := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, h3, h4⟩

/-- The point `−z̄` of the upper half plane. -/
def sig (z : ℍ) : ℍ := ⟨-conj (z : ℂ), by simpa using z.im_pos⟩

/-- **A function invariant under `SL(2, ℤ)` and odd under `z ↦ −z̄` vanishes where an element of `SL(2, ℤ)` carries `−z̄`
back to `z`.** -/
theorem odd_zero_of_reflection {ψ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-conj (z : ℂ)) = -ψ z) (γ : SL(2, ℤ)) {z : ℍ} (h : ((γ • sig z : ℍ) : ℂ) = z) :
    ψ z = 0 := by
  have e : ψ z = -ψ z := by
    calc ψ z = ψ ((γ • sig z : ℍ) : ℂ) := by rw [h]
      _ = ψ (sig z) := hinv γ (sig z)
      _ = -ψ z := hodd z
  linear_combination e / 2

theorem coe_T_zpow_sig (n : ℤ) (z : ℍ) :
    (((ModularGroup.T ^ n) • sig z : ℍ) : ℂ) = (n : ℂ) - conj (z : ℂ) := by
  rw [modular_T_zpow_smul, coe_vadd]
  simp [sig]
  ring

theorem coe_S_sig (z : ℍ) : ((ModularGroup.S • sig z : ℍ) : ℂ) = (conj (z : ℂ))⁻¹ := by
  rw [modular_S_smul]
  simp [sig]

/-- **The three walls**: a function invariant under `SL(2, ℤ)` and odd under `z ↦ −z̄` vanishes on `Re z = 1`, `Re z = −1` and
`|z| = 1`. -/
theorem hz_walls {ψ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-conj (z : ℂ)) = -ψ z) (z : ℍ) :
    ((z : ℂ).re = 1 → ψ z = 0) ∧ ((z : ℂ).re = -1 → ψ z = 0) ∧ (‖(z : ℂ)‖ = 1 → ψ z = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : z.re = 1 := h
    refine odd_zero_of_reflection hinv hodd (ModularGroup.T ^ (2 : ℤ)) ?_
    rw [coe_T_zpow_sig]
    apply Complex.ext <;> simp <;> linarith
  · have h' : z.re = -1 := h
    refine odd_zero_of_reflection hinv hodd (ModularGroup.T ^ (-2 : ℤ)) ?_
    rw [coe_T_zpow_sig]
    apply Complex.ext <;> simp <;> linarith
  · refine odd_zero_of_reflection hinv hodd ModularGroup.S ?_
    rw [coe_S_sig]
    have hn : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, h, one_pow]
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    have hc : conj (z : ℂ) * (z : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, hn, Complex.ofReal_one]
    exact inv_eq_of_mul_eq_one_right hc

/-- **Hartnoll–Yang's Hecke wave on Hartnoll–Zhiboedov's table**: the wave of `exists_hecke_wave`, of weight `s` on the
critical line and with Hecke eigenvalues at every prime, vanishes on the three walls `Re z = ±1`, `|z| = 1`. -/
theorem hecke_wave_hz : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ z : ℍ, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : ℍ, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) ∧
    ∀ z : ℍ, ((z : ℂ).re = 1 → ψ z = 0) ∧ ((z : ℂ).re = -1 → ψ z = 0) ∧ (‖(z : ℂ)‖ = 1 → ψ z = 0) := by
  obtain ⟨ψ, s, lam, -, -, -, hne, hinv, hodd, hlap, hre, -, hp, -, -⟩ := exists_hecke_wave
  exact ⟨ψ, s, lam, hlap, hre, hp, hne, hz_walls hinv hodd⟩

/-! ## 2. The complex dimension is on the spin axis of `ℍ⁴` -/

/-- **`Δ = 3/2 − iμ` has `Δ(3 − Δ) = 9/4 + μ²`** (their eq. 5.3, with `m² = Δ(Δ − 3)` and `−μ² = m² + 9/4`). -/
theorem hz_dimension (μ : ℝ) : RH.SelbergHalf.lap 4 (3 / 2 - μ * Complex.I) = ((9 / 4 + μ ^ 2 : ℝ) : ℂ) := by
  unfold RH.SelbergHalf.lap
  push_cast
  linear_combination (-(μ : ℂ) ^ 2) * Complex.I_sq

/-- **The line is the spin axis of `ℍ⁴`**: for `Δ` with `Δ(3 − Δ)` real, `Δ(3 − Δ) > 9/4` iff `Re Δ = 3/2` and `Im Δ ≠ 0`. -/
theorem hz_principal_series {Δ : ℂ} (h : (RH.SelbergHalf.lap 4 Δ).im = 0) :
    9 / 4 < (RH.SelbergHalf.lap 4 Δ).re ↔ Δ.re = 3 / 2 ∧ Δ.im ≠ 0 := by
  have hs : RH.FoldOrbits.spinAxis 4 = 3 / 2 := by unfold RH.FoldOrbits.spinAxis; norm_num
  have := RH.SelbergHalf.selberg_iff h
  rw [hs] at this
  norm_num at this ⊢
  exact this

/-! ## 3. The Kasner epochs and Legendre's `j` -/

/-- The Kasner exponents of a BKL epoch with parameter `u`: `(−u, 1 + u, u(1 + u))/(1 + u + u²)`. -/
noncomputable def kasner (u : ℝ) : Fin 3 → ℝ := ![-u / (1 + u + u ^ 2), (1 + u) / (1 + u + u ^ 2),
  u * (1 + u) / (1 + u + u ^ 2)]

theorem kasner_den_pos (u : ℝ) : 0 < 1 + u + u ^ 2 := by nlinarith [sq_nonneg (u + 1 / 2)]

/-- **The Kasner circle**: `∑ pᵢ = 1`. -/
theorem kasner_sum (u : ℝ) : ∑ i, kasner u i = 1 := by
  have h := (kasner_den_pos u).ne'
  simp only [kasner, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **The Kasner sphere**: `∑ pᵢ² = 1`. -/
theorem kasner_sum_sq (u : ℝ) : ∑ i, kasner u i ^ 2 = 1 := by
  have h := (kasner_den_pos u).ne'
  simp only [kasner, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **Their exponents** (eq. 2.13): at `β ≠ 1`, `((β² − 1), 2(1 − β), 2(1 + β))/(β² + 3)` is `kasner ((1 + β)/(1 − β))`. -/
theorem hz_exponents {β : ℝ} (hβ : β ≠ 1) :
    (β ^ 2 - 1) / (β ^ 2 + 3) = kasner ((1 + β) / (1 - β)) 0 ∧
      2 * (1 - β) / (β ^ 2 + 3) = kasner ((1 + β) / (1 - β)) 1 ∧
      2 * (1 + β) / (β ^ 2 + 3) = kasner ((1 + β) / (1 - β)) 2 := by
  have h1 : 1 - β ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h3 : β ^ 2 + 3 ≠ 0 := by positivity
  have e : 1 + (1 + β) / (1 - β) + ((1 + β) / (1 - β)) ^ 2 = (β ^ 2 + 3) / (1 - β) ^ 2 := by
    field_simp; ring
  simp only [kasner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Their bounce** (eq. 5.33): the epoch before is `(−u, u(u + 1), u + 1)/(u² + u + 1)`, the exponents of `u` with the last
two exchanged, and the epoch after is `(u, u(u − 1), 1 − u)/(u² − u + 1)`, the exponents of `u − 1` in the order `(1, 2, 0)`. -/
theorem hz_bounce (u : ℝ) :
    (-u / (u ^ 2 + u + 1) = kasner u 0 ∧ u * (u + 1) / (u ^ 2 + u + 1) = kasner u 2 ∧
      (u + 1) / (u ^ 2 + u + 1) = kasner u 1) ∧
    (u / (u ^ 2 - u + 1) = kasner (u - 1) 1 ∧ u * (u - 1) / (u ^ 2 - u + 1) = kasner (u - 1) 2 ∧
      (1 - u) / (u ^ 2 - u + 1) = kasner (u - 1) 0) := by
  simp only [kasner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> congr 1 <;> ring

/-- **`u ↦ 1/u` exchanges the last two exponents.** -/
theorem kasner_inv {u : ℝ} (hu : u ≠ 0) :
    kasner (1 / u) 0 = kasner u 0 ∧ kasner (1 / u) 1 = kasner u 2 ∧ kasner (1 / u) 2 = kasner u 1 := by
  have h := (kasner_den_pos u).ne'
  have e : 1 + 1 / u + (1 / u) ^ 2 = (1 + u + u ^ 2) / u ^ 2 := by field_simp; ring
  simp only [kasner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **`u ↦ −1 − u` exchanges the first two exponents.** -/
theorem kasner_neg_one_sub (u : ℝ) :
    kasner (-1 - u) 0 = kasner u 1 ∧ kasner (-1 - u) 1 = kasner u 0 ∧ kasner (-1 - u) 2 = kasner u 2 := by
  simp only [kasner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have e : 1 + (-1 - u) + (-1 - u) ^ 2 = 1 + u + u ^ 2 := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> ring

/-- **The exponents are the roots of `X³ − X² + 256/j(−u)`**, `j` Legendre's invariant, for `u ≠ −1`. -/
theorem kasner_cubic {u : ℝ} (h1 : u ≠ -1) (X : ℝ) :
    (X - kasner u 0) * (X - kasner u 1) * (X - kasner u 2) =
      X ^ 3 - X ^ 2 + 256 / RH.CMCorners.jLegendre (-u) := by
  have hd := (kasner_den_pos u).ne'
  have h1' : u + 1 ≠ 0 := fun h => h1 (by linarith)
  simp only [kasner, RH.CMCorners.jLegendre, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have e1 : (-u) ^ 2 - -u + 1 = 1 + u + u ^ 2 := by ring
  have e2 : (-u) ^ 2 * (-u - 1) ^ 2 = u ^ 2 * (u + 1) ^ 2 := by ring
  rw [e1, e2]
  field_simp
  ring

/-- **The Schwarzschild epoch is `u = 1`**: `kasner 1 = (−1/3, 2/3, 2/3)`. -/
theorem kasner_one : kasner 1 0 = -1 / 3 ∧ kasner 1 1 = 2 / 3 ∧ kasner 1 2 = 2 / 3 := by
  simp only [kasner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- **The Schwarzschild epoch is the `j = 1728` corner**: Legendre's `j(−1) = 1728`, and the exponents `(−1/3, 2/3, 2/3)` are
the roots of `X³ − X² + 4/27 = X³ − X² + 256/1728`. -/
theorem schwarzschild_j : RH.CMCorners.jLegendre (-1 : ℝ) = 1728 ∧
    ∀ X : ℝ, (X + 1 / 3) * (X - 2 / 3) * (X - 2 / 3) = X ^ 3 - X ^ 2 + 256 / 1728 := by
  refine ⟨?_, fun X => ?_⟩
  · unfold RH.CMCorners.jLegendre; norm_num
  · ring

/-- **The flat epoch is the cusp**: `kasner 0 = (0, 1, 0)`. -/
theorem kasner_zero : kasner 0 0 = 0 ∧ kasner 0 1 = 1 ∧ kasner 0 2 = 0 := by
  simp [kasner]

end RH.BilliardBound
