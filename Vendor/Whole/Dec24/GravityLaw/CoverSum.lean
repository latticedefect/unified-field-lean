import Vendor.Whole.Dec24.GravityLaw.HoleCover
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine

/-!
# The sum over the covers of degree `pᵏ` is the Lucas sequence in the two horizons

The symmetry torus has one cover for each sublattice of its period lattice. Those of index `pᵏ` are the lattices with basis
`(a, 0), (b, d)`, `a d = pᵏ`, `0 ≤ b < d`; on such a cover the shape `z` of the torus becomes `(a z + b)/d`. There are
`1 + p + ⋯ + pᵏ` of them (`cover_count`).

* `coverOp p F z = F(p z) + Σ_{j < p} F((z + j)/p)`: the sum of `F` over the `p + 1` covers of degree `p`.
* `coverSum p k F z = Σ_{i ≤ k} Σ_{b < pⁱ} F((p^{k−i} z + b)/pⁱ)`: the sum of `F` over all covers of degree `pᵏ`.
* **`coverOp_coverSum`**: for `F` of period one, covering a cover gives
  `coverOp p (coverSum p (k+1) F) = coverSum p (k+2) F + p · coverSum p k F`: every cover of degree `p^{k+2}` once, and each cover
  of degree `pᵏ` again `p` times, as the lattice shrunk by `p`.
* **`wave_coverSum`**: for an odd Hecke wave `ψ` of the table, `coverSum p k ψ = U_{k+1}(λ_p, p) · ψ`, with `U` the Lucas sequence
  `RH.LucasDiophantine.lucasU`.
* **`wave_coverSum_horizons`**: with `α + β = λ_p`, `α β = p`, this is `(Σ_{j ≤ k} αʲ β^{k−j}) ψ`; **`wave_coverSum_kerr`**: when the
  Kerr hole of the wave at `p` (`M = λ_p/4`, `a = √p/2`) has two horizons `r₁ ≠ r₂`, it is `(Σ_{j ≤ k} (2r₁)ʲ (2r₂)^{k−j}) ψ`.
  For the constant, whose horizons are `p/2` and `1/2`, this is the number of covers (`cover_count`).
* **`wave_coverSum_heckePow`**: it is the record's `RH.BoostRotation.heckePow p (Re λ_p) k`, the sequence of `T_{qᵏ}` on the Brandt
  graphs and of the copies of a prime's loop in `RH.Bootstrap.Winding`.
* **`cover_pow_isGowdySolution`**, **`cover_pow_hecke`**: each cover of degree `pᵏ` of a Gowdy solution is a Gowdy solution, `k` touch
  times `k log p` earlier, on a circle `pᵏ` times longer; and the sum of `ψ` over the shapes of all of them at `(τ, θ)` is
  `U_{k+1}(λ_p, p)` times `ψ` at the shape of the space-time at `(τ + k log p, θ/pᵏ)`.

On the proof path: the factor of the wave's `L`-function at `p`, `Σ_k U_{k+1}(λ_p, p) p^{−kw} = 1/(1 − λ_p p^{−w} + p^{1−2w})`, is the
sum over the covers of the symmetry torus of degree a power of `p`, and its denominator is the horizon polynomial of the wave's hole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Finset RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.Root RH.BilliardBound RH.LucasDiophantine RH.HeckeHoles UpperHalfPlane

/-! ## 1. The two sums -/

/-- The sum of `F` over the `p + 1` covers of degree `p`. -/
def coverOp (p : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := F (p * z) + ∑ j ∈ range p, F ((z + j) / p)

/-- The sum of `F` over the covers with `a = pᵐ`, `d = pⁱ`. -/
def coverBlock (p m i : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∑ b ∈ range (p ^ i), F (((p : ℂ) ^ m * z + b) / (p : ℂ) ^ i)

/-- **The sum of `F` over all covers of degree `pᵏ`.** -/
def coverSum (p k : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ range (k + 1), coverBlock p (k - i) i F z

theorem coverSum_zero (p : ℕ) (F : ℂ → ℂ) (z : ℂ) : coverSum p 0 F z = F z := by
  simp [coverSum, coverBlock]

theorem coverSum_one (p : ℕ) (F : ℂ → ℂ) (z : ℂ) : coverSum p 1 F z = coverOp p F z := by
  simp [coverSum, coverBlock, coverOp, Finset.sum_range_succ]

/-- **The number of covers of degree `pᵏ`** is `1 + p + ⋯ + pᵏ`. -/
theorem cover_count (p k : ℕ) (z : ℂ) : coverSum p k (fun _ => 1) z = ∑ i ∈ range (k + 1), (p : ℂ) ^ i := by
  simp [coverSum, coverBlock]

/-! ## 2. Period one -/

theorem im_div_nat {w : ℂ} (hw : 0 < w.im) {N : ℕ} (hN : 0 < N) : 0 < (w / (N : ℂ)).im := by
  have e : w / (N : ℂ) = (((N : ℝ)⁻¹ : ℝ) : ℂ) * w := by
    push_cast
    rw [div_eq_inv_mul]
  rw [e, Complex.im_ofReal_mul]
  exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hN)) hw

theorem im_pow_mul {z : ℂ} (hz : 0 < z.im) {p : ℕ} (hp : 0 < p) (m : ℕ) : 0 < ((p : ℂ) ^ m * z).im := by
  have e : (p : ℂ) ^ m * z = (((p : ℝ) ^ m : ℝ) : ℂ) * z := by push_cast; ring
  rw [e, Complex.im_ofReal_mul]
  exact mul_pos (pow_pos (Nat.cast_pos.2 hp) m) hz

theorem im_nat_mul {z : ℂ} (hz : 0 < z.im) {p : ℕ} (hp : 0 < p) : 0 < ((p : ℂ) * z).im := by
  simpa using im_pow_mul hz hp 1

theorem im_add_nat {z : ℂ} (hz : 0 < z.im) (n : ℕ) : 0 < (z + (n : ℂ)).im := by
  simpa using hz

variable {F : ℂ → ℂ}

/-- A function of period one: one more step along the sum is the same sum. -/
theorem sum_shift_one (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : 0 < w.im) :
    ∑ b ∈ range N, F ((w + ((b + 1 : ℕ) : ℂ)) / N) = ∑ b ∈ range N, F ((w + (b : ℂ)) / N) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := Finset.sum_range_succ' (fun b : ℕ => F ((w + (b : ℂ)) / N)) N
  have h2 := Finset.sum_range_succ (fun b : ℕ => F ((w + (b : ℂ)) / N)) N
  have h3 : F ((w + (N : ℂ)) / N) = F ((w + ((0 : ℕ) : ℂ)) / N) := by
    have e : (w + (N : ℂ)) / N = w / N + 1 := by field_simp
    rw [e, hper _ (im_div_nat hw hN)]
    simp
  beta_reduce at h1 h2
  linear_combination -h1 + h2 + h3

/-- A function of period one: the sum over the residues does not see an integer shift. -/
theorem sum_shift_nat (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {N : ℕ} (hN : 0 < N) (c : ℕ) :
    ∀ {w : ℂ}, 0 < w.im → ∑ b ∈ range N, F ((w + (b : ℂ) + (c : ℂ)) / N) = ∑ b ∈ range N, F ((w + (b : ℂ)) / N) := by
  induction c with
  | zero => intro w _; simp
  | succ c ih =>
    intro w hw
    calc ∑ b ∈ range N, F ((w + (b : ℂ) + ((c + 1 : ℕ) : ℂ)) / N)
        = ∑ b ∈ range N, F ((w + (c : ℂ) + ((b + 1 : ℕ) : ℂ)) / N) := by
          refine sum_congr rfl fun b _ => ?_
          congr 1
          push_cast
          ring
      _ = ∑ b ∈ range N, F ((w + (c : ℂ) + (b : ℂ)) / N) := sum_shift_one hper hN (im_add_nat hw c)
      _ = ∑ b ∈ range N, F ((w + (b : ℂ) + (c : ℂ)) / N) := by
          refine sum_congr rfl fun b _ => ?_
          congr 1
          ring
      _ = _ := ih hw

/-! ## 3. Covering a cover -/

theorem coverBlock_mul (p m i : ℕ) (F : ℂ → ℂ) (z : ℂ) : coverBlock p m i F (p * z) = coverBlock p (m + 1) i F z := by
  unfold coverBlock
  refine sum_congr rfl fun b _ => ?_
  congr 1
  ring

/-- A sum over `range (N p)` by residues mod `p`. -/
theorem sum_range_mul_eq (g : ℕ → ℂ) (p N : ℕ) :
    ∑ m ∈ range (N * p), g m = ∑ b ∈ range N, ∑ j ∈ range p, g (j + p * b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    congr 1
    ring

/-- The covers of degree `p` of the covers with `a = 1`, `d = pⁱ` are the covers with `a = 1`, `d = p^{i+1}`. -/
theorem coverBlock_div_zero {p : ℕ} (hp : 0 < p) (i : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    ∑ j ∈ range p, coverBlock p 0 i F ((z + j) / p) = coverBlock p 0 (i + 1) F z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold coverBlock
  rw [Finset.sum_comm, pow_succ, sum_range_mul_eq]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  field_simp
  ring

/-- For `F` of period one, the covers of degree `p` of the covers with `a = p^{m+1}`, `d = pⁱ` are the covers with `a = pᵐ`,
`d = pⁱ`, each `p` times. -/
theorem coverBlock_div_succ (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : 0 < p) (m i : ℕ) {z : ℂ}
    (hz : 0 < z.im) : ∑ j ∈ range p, coverBlock p (m + 1) i F ((z + j) / p) = p * coverBlock p m i F z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have key : ∀ j ∈ range p, coverBlock p (m + 1) i F ((z + j) / p) = coverBlock p m i F z := by
    intro j _
    have h := sum_shift_nat hper (N := p ^ i) (pow_pos hp i) (p ^ m * j) (im_pow_mul hz hp m)
    simp only [Nat.cast_pow, Nat.cast_mul] at h
    unfold coverBlock
    rw [← h]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Covering a cover.** For `F` of period one: the covers of degree `p` of the covers of degree `p^{k+1}` are the covers of degree
`p^{k+2}`, each once, and the covers of degree `pᵏ`, each `p` times. -/
theorem coverOp_coverSum (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    coverOp p (coverSum p (k + 1) F) z = coverSum p (k + 2) F z + p * coverSum p k F z := by
  have e1 : coverSum p (k + 1) F (p * z) = ∑ i ∈ range (k + 2), coverBlock p (k + 2 - i) i F z := by
    unfold coverSum
    refine sum_congr rfl fun i hi => ?_
    rw [coverBlock_mul]
    congr 1
    have := Finset.mem_range.1 hi
    omega
  have e2 : ∑ j ∈ range p, coverSum p (k + 1) F ((z + j) / p) =
      p * coverSum p k F z + coverBlock p 0 (k + 2) F z := by
    unfold coverSum
    rw [Finset.sum_comm, Finset.sum_range_succ, Nat.sub_self, coverBlock_div_zero hp, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [show k + 1 - i = (k - i) + 1 by omega, coverBlock_div_succ hper hp _ _ hz]
  have e3 : coverSum p (k + 2) F z = ∑ i ∈ range (k + 2), coverBlock p (k + 2 - i) i F z + coverBlock p 0 (k + 2) F z := by
    unfold coverSum
    rw [Finset.sum_range_succ, Nat.sub_self]
  unfold coverOp
  rw [e1, e2, e3]
  ring

/-! ## 4. The waves -/

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

theorem wave_per (h : HeckeWave ψ s lam) (w : ℂ) (hw : 0 < w.im) : ψ (w + 1) = ψ w := by
  have h1 := h.inv ModularGroup.T ⟨w, hw⟩
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd] at h1
  calc ψ (w + 1) = ψ (((1 : ℝ) : ℂ) + w) := by congr 1; push_cast; ring
    _ = ψ w := h1

/-- The Hecke equation of the wave, as the sum over the covers of degree `p`. -/
theorem wave_coverOp (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.im) :
    coverOp p ψ z = lam p * ψ z :=
  h.hecke p hp ⟨z, hz⟩

/-- **The sum of a Hecke wave over all covers of degree `pᵏ` is the Lucas sequence**: `U_{k+1}(λ_p, p)` times the wave. -/
theorem wave_coverSum (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (z : ℂ), 0 < z.im → coverSum p k ψ z = lucasU (lam p) (p : ℂ) (k + 1) * ψ z
  | 0, z, _ => by rw [coverSum_zero]; simp
  | 1, z, hz => by rw [coverSum_one, wave_coverOp h hp hz]; simp
  | k + 2, z, hz => by
    have ih0 := wave_coverSum h hp k z hz
    have ih1 := wave_coverSum h hp (k + 1)
    have hrec := coverOp_coverSum (wave_per h) hp.pos hz k
    have hop : coverOp p (coverSum p (k + 1) ψ) z = lucasU (lam p) (p : ℂ) (k + 1 + 1) * (lam p * ψ z) := by
      rw [← wave_coverOp h hp hz]
      unfold coverOp
      rw [ih1 ((p : ℂ) * z) (im_nat_mul hz hp.pos), mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => ih1 _ (im_div_nat (im_add_nat hz j) hp.pos)
    have hU := lucasU_add_two (lam p) (p : ℂ) (k + 1)
    show coverSum p (k + 2) ψ z = lucasU (lam p) (p : ℂ) (k + 1 + 2) * ψ z
    linear_combination -hrec + hop - (p : ℂ) * ih0 - ψ z * hU

/-- **In the two horizons**: with `α + β = λ_p` and `α β = p`, the sum over the covers of degree `pᵏ` is
`Σ_{j ≤ k} αʲ β^{k−j}` times the wave. -/
theorem wave_coverSum_horizons (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {α β : ℂ} (hs : α + β = lam p)
    (hm : α * β = (p : ℂ)) (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    coverSum p k ψ z = (∑ j ∈ range (k + 1), α ^ j * β ^ (k - j)) * ψ z := by
  rw [wave_coverSum h hp k z hz, lucasU_eq_sum_of_roots hs hm]

/-- **In the horizons of the wave's Kerr hole**: when the hole `M = λ_p/4`, `a = √p/2` has two horizons `r₁ ≠ r₂`, the sum over the
covers of degree `pᵏ` is `Σ_{j ≤ k} (2r₁)ʲ (2r₂)^{k−j}` times the wave. -/
theorem wave_coverSum_kerr (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂)
    (h₁ : kerrDelta ((lam p).re / 4) (√(p : ℝ) / 2) r₁ = 0) (h₂ : kerrDelta ((lam p).re / 4) (√(p : ℝ) / 2) r₂ = 0)
    (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    coverSum p k ψ z = (∑ j ∈ range (k + 1), ((2 * r₁ : ℝ) : ℂ) ^ j * ((2 * r₂ : ℝ) : ℂ) ^ (k - j)) * ψ z := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have q₁ := (kerrDelta_hole_eq_zero_iff hp0 _ r₁).1 h₁
  have q₂ := (kerrDelta_hole_eq_zero_iff hp0 _ r₂).1 h₂
  have hd : (2 * r₁ - 2 * r₂) ≠ 0 := fun h0 => hne (by linarith)
  have hsum : 2 * r₁ + 2 * r₂ = (lam p).re := by
    have : (2 * r₁ - 2 * r₂) * (2 * r₁ + 2 * r₂ - (lam p).re) = 0 := by linear_combination q₁ - q₂
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hd
    · linarith
  have hprod : (2 * r₁) * (2 * r₂) = (p : ℝ) := by
    rw [← hsum] at q₁
    linear_combination -q₁
  have hl : lam p = (((lam p).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h.lam_real hp]
  refine wave_coverSum_horizons h hp ?_ ?_ k hz
  · rw [hl, ← hsum]; push_cast; ring
  · rw [← Complex.ofReal_mul, hprod]; simp

/-- **The same sequence as the record's Hecke harmonic.** The sum over the covers of degree `pᵏ` is
`RH.BoostRotation.heckePow p (Re λ_p) k` times the wave: the sequence that `RH.GapSurvival.heckeMat` gives for `T_{qᵏ}` on the
Brandt graphs (`RH.BrandtLoops.heckeMat_mulVec_eigen`) and that `RH.Bootstrap.Winding` reads as the copies of a prime's loop. -/
theorem wave_coverSum_heckePow (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    coverSum p k ψ z = ((RH.BoostRotation.heckePow (p : ℝ) (lam p).re k : ℝ) : ℂ) * ψ z := by
  have hl : lam p = (((lam p).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h.lam_real hp]
  have hm := map_lucasU ((lam p).re) (p : ℝ) Complex.ofRealHom (k + 1)
  have e1 : Complex.ofRealHom (lam p).re = lam p := hl.symm
  have e2 : Complex.ofRealHom (p : ℝ) = (p : ℂ) := by simp
  rw [e1, e2] at hm
  rw [wave_coverSum h hp k z hz, heckePow_eq_lucasU]
  congr 1
  exact hm.symm

/-! ## 5. The covers of degree `pᵏ` of a Gowdy space-time -/

theorem exp_cover {p : ℕ} (hp : 0 < p) {i k : ℕ} (hik : i ≤ k) :
    Real.exp (((k : ℝ) - 2 * i) * Real.log p) = (p : ℝ) ^ (k - i) / (p : ℝ) ^ i := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have e : ((k : ℝ) - 2 * i) * Real.log p = ((k - i : ℕ) : ℝ) * Real.log p - (i : ℝ) * Real.log p := by
    rw [Nat.cast_sub hik]
    ring
  rw [e, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp0]

/-- **Every cover of degree `pᵏ` of a Gowdy solution is a Gowdy solution**, `k` touch times earlier, on a circle `pᵏ` times longer:
the cover with shape `(p^{k−i} z + b)/pⁱ`. -/
theorem cover_pow_isGowdySolution {P Q : Coord 2 → ℝ} {T0 ℓ : ℝ} (h : IsGowdySolution P Q T0 ℓ) {p : ℕ} (hp : p.Prime)
    (k i : ℕ) (b : ℝ) :
    IsGowdySolution (coverP P (((k : ℝ) - 2 * i) * Real.log p) (k * Real.log p))
      (coverQ Q (((k : ℝ) - 2 * i) * Real.log p) (b / (p : ℝ) ^ i) (k * Real.log p)) (T0 - k * Real.log p)
      ((p : ℝ) ^ k * ℓ) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have := cover_isGowdySolution h (((k : ℝ) - 2 * i) * Real.log p) (b / (p : ℝ) ^ i) (k * Real.log p)
  rwa [Real.exp_nat_mul, Real.exp_log hp0] at this

/-- **The sum over the covers of degree `pᵏ` of a Gowdy space-time.** For an odd Hecke wave `ψ` of the table: the sum of `ψ` over the
shapes at `(τ, θ)` of all covers of degree `pᵏ` is `U_{k+1}(λ_p, p)` times `ψ` at the shape of the space-time `k` touch times later,
at `(τ + k log p, θ/pᵏ)`. -/
theorem cover_pow_hecke (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) (P Q : Coord 2 → ℝ) (r : Coord 2) (k : ℕ) :
    ∑ i ∈ range (k + 1), ∑ b ∈ range (p ^ i),
        ψ ((gowdyPt (coverP P (((k : ℝ) - 2 * i) * Real.log p) (k * Real.log p))
          (coverQ Q (((k : ℝ) - 2 * i) * Real.log p) ((b : ℝ) / (p : ℝ) ^ i) (k * Real.log p)) r : ℍ) : ℂ) =
      lucasU (lam p) (p : ℂ) (k + 1) * ψ ((gowdyPt P Q (zoom (k * Real.log p) r) : ℍ) : ℂ) := by
  have hz : 0 < ((gowdyPt P Q (zoom (k * Real.log p) r) : ℍ) : ℂ).im := by
    rw [gowdyPt_im]
    exact Real.exp_pos _
  rw [← wave_coverSum h hp k _ hz]
  unfold coverSum coverBlock
  refine sum_congr rfl fun i hi => sum_congr rfl fun b _ => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [gowdyPt_cover, exp_cover hp.pos hik]
  congr 1
  push_cast
  ring

end RH.GravityLaw.HoleLattice
