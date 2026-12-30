import Mathlib

/-!
# Wave system, Track K1, module 1: the opened determinant through the spectral data at the cell

Tom, 2026-12-30: "seems like you should fix and tighitng this up and it can be huge".

## Hits used

* `OpenEnd/Resonances167.lean`: the shape of **`RH.OpenEnd.Resonances.secular`**
  (`D_op(u) = Π_i (1 + qu² − uλ_i) · (1 + (u − qu²) Σ_i w_i/(1 + qu² − uλ_i))`, off the closed modes) and of `det_open_add`.
  Here the same identity is written without a denominator, `D_op = Π_i Q_i + s Σ_i w_i Π_{j≠i} Q_j`, so that it holds at every
  `u`, in any commutative ring; module 3 (`Identity.lean`) proves it is `D_op` for every half-step family.
* `OpenEnd/ShellJoins.lean`: `ihara_factor_pos` (`λ² < 8 ⇒ 1 − λu + 2u² > 0`), whose every-`q` form is `Count.Q_pos`.

## This module

* `Qk q λ u = 1 − λu + qu²` (the Ihara factor of a mode), `sk q u = u − qu²` (the opening), and
  **`fk q λ w u = Π_i Q_i(u) + s(u) Σ_i w_i Π_{j≠i} Q_j(u)`**.
* **`fk_eq`**: if the mode `i₀` is the vacuum, `λ_{i₀} = q + 1`, then `fk = (1 − qu) · Rk` with `Rk` explicit: the vacuum's
  factor `1 − qu` splits off the opened determinant at every cell. This is what makes the vacuum's bound state at `u = 1/q`
  (`z = 1/√q`) exact and, in `Count.lean`, simple.
* **`fk_prod`**: off the closed modes, `fk = Π_i Q_i · (1 + Σ_i w_i s/Q_i)` (the secular form).
* `Rk_prod`: off the cusp modes, `Rk = u · Π_{i≠i₀} Q_i · Gk`, with
  `Gk = (1 − u)/u + w_{i₀} + Σ_{i≠i₀} w_i Q_{i₀}/Q_i`.
* `fk_ofReal`: the real and the complex functions agree on the real line.

**What it teaches.** The vacuum's bound state is not a numerical accident at one level: `λ_{i₀} = q + 1` makes the closed factor
`(1 − u)(1 − qu)` and the opening `u(1 − qu)` share the root `u = 1/q`, so every term of the opened determinant carries `1 − qu`.

What is not here: the matrices (module 3) and the analysis on the real line (`Count.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Finset

section Alg

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Ihara factor of a mode, `Q_λ(u) = 1 − λu + qu²`. -/
def Qk (q l u : K) : K := 1 - l * u + q * u ^ 2

/-- The opening, `s(u) = u − qu²`. -/
def sk (q u : K) : K := u - q * u ^ 2

/-- **The opened determinant through the spectral data**: `Π_i Q_i(u) + s(u) Σ_i w_i Π_{j≠i} Q_j(u)`. -/
def fk (q : K) (lam w : ι → K) (u : K) : K :=
  ∏ i, Qk q (lam i) u + sk q u * ∑ i, w i * ∏ j ∈ univ.erase i, Qk q (lam j) u

/-- The cusp product `Π_{j≠i₀} Q_j`. -/
def Ak (q : K) (lam : ι → K) (i₀ : ι) (u : K) : K := ∏ j ∈ univ.erase i₀, Qk q (lam j) u

/-- `Σ_{i≠i₀} w_i Π_{j≠i,i₀} Q_j`. -/
def Ck (q : K) (lam w : ι → K) (i₀ : ι) (u : K) : K :=
  ∑ i ∈ univ.erase i₀, w i * ∏ j ∈ (univ.erase i₀).erase i, Qk q (lam j) u

/-- The opened determinant with the vacuum's factor `1 − qu` removed. -/
def Rk (q : K) (lam w : ι → K) (i₀ : ι) (u : K) : K :=
  (1 - u) * Ak q lam i₀ u + u * w i₀ * Ak q lam i₀ u + u * (1 - u) * (1 - q * u) * Ck q lam w i₀ u

theorem Qk_vac (q u : K) : Qk q (q + 1) u = (1 - u) * (1 - q * u) := by rw [Qk]; ring

/-- **The vacuum's factor splits off**: `fk = (1 − qu) Rk` when `λ_{i₀} = q + 1`. -/
theorem fk_eq {q : K} {lam w : ι → K} {i₀ : ι} (h : lam i₀ = q + 1) (u : K) :
    fk q lam w u = (1 - q * u) * Rk q lam w i₀ u := by
  have hQ : Qk q (lam i₀) u = (1 - u) * (1 - q * u) := by rw [h, Qk_vac]
  have hP : ∏ i, Qk q (lam i) u = Qk q (lam i₀) u * Ak q lam i₀ u := (mul_prod_erase univ _ (mem_univ i₀)).symm
  have hS : ∑ i, w i * ∏ j ∈ univ.erase i, Qk q (lam j) u =
      w i₀ * Ak q lam i₀ u + Qk q (lam i₀) u * Ck q lam w i₀ u := by
    rw [← add_sum_erase univ _ (mem_univ i₀), Ck, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi0 : i₀ ∈ univ.erase i := mem_erase.2 ⟨fun e => (mem_erase.1 hi).1 e.symm, mem_univ _⟩
    rw [← mul_prod_erase (univ.erase i) _ hi0, erase_right_comm]
    ring
  rw [fk, hP, hS, hQ, Rk, sk]
  ring

end Alg

section Field

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The secular form**: off the closed modes, `fk = Π_i Q_i · (1 + Σ_i w_i s/Q_i)`. -/
theorem fk_prod {q : K} {lam w : ι → K} {u : K} (hQ : ∀ i, Qk q (lam i) u ≠ 0) :
    fk q lam w u = (∏ i, Qk q (lam i) u) * (1 + ∑ i, w i * (sk q u / Qk q (lam i) u)) := by
  rw [fk, mul_add, mul_one, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ i)]
  field_simp [hQ i]

/-- The function `G` whose zeros above the band are those of `Rk`. -/
def Gk (q : K) (lam w : ι → K) (i₀ : ι) (u : K) : K :=
  (1 - u) / u + w i₀ + ∑ i ∈ univ.erase i₀, w i * (Qk q (lam i₀) u / Qk q (lam i) u)

/-- **Off the cusp modes, `Rk = u · Π_{i≠i₀} Q_i · Gk`.** -/
theorem Rk_prod {q : K} {lam w : ι → K} {i₀ : ι} (h : lam i₀ = q + 1) {u : K} (hu : u ≠ 0)
    (hQ : ∀ i, i ≠ i₀ → Qk q (lam i) u ≠ 0) :
    Rk q lam w i₀ u = u * Ak q lam i₀ u * Gk q lam w i₀ u := by
  have hC : Ck q lam w i₀ u = Ak q lam i₀ u * ∑ i ∈ univ.erase i₀, w i / Qk q (lam i) u := by
    rw [Ck, Ak, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_erase.1 hi).1
    rw [← mul_prod_erase (univ.erase i₀) _ hi]
    field_simp [hQ i hi']
  have hG : ∑ i ∈ univ.erase i₀, w i * (Qk q (lam i₀) u / Qk q (lam i) u) =
      Qk q (lam i₀) u * ∑ i ∈ univ.erase i₀, w i / Qk q (lam i) u := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [Rk, hC, Gk, hG, h, Qk_vac]
  generalize (∑ i ∈ univ.erase i₀, w i / Qk q (lam i) u) = S
  field_simp

end Field

/-- **The real and the complex opened determinants agree on the real line.** -/
theorem fk_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (lam w : ι → ℝ) (x : ℝ) :
    fk (q : ℂ) (fun i => (lam i : ℂ)) (fun i => (w i : ℂ)) (x : ℂ) = ((fk q lam w x : ℝ) : ℂ) := by
  simp only [fk, Qk, sk]
  push_cast
  rfl

end RH.WaveSystem.TrackK1
