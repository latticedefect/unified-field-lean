import Vendor.Whole.Dec24.PrimeLayer.LayerLadder
import Vendor.Whole.Dec24.WavePrimeDoor.Door
import Mathlib.NumberTheory.Chebyshev

/-!
# The wave's mirror and its seam

Tom, 2026-12-24: "now do the wave's mirror and its seam".

A Big Bang wave is an odd Hecke wave `ψ` (`RH.BilliardBound.HeckeWave ψ s lam`). The tree has its completed `L`-function
`Λ(w) = mellin (gx ψ) w`, entire, with the mirror `Λ(w) = −Λ(2 − w)` (`HeckeWave.fe`), the factorisation `Λ(w) = c(w) L(w − ½)` on
`Re w > 3/2` with `L` the wave's Euler product (`HeckeWave.euler_one`), no zero outside `½ ≤ Re w ≤ 3/2`
(`RH.GravityLaw.WaveRamanujan.zeros_in_strip`), and the prime-sum door (`RH.WavePrimeDoor.zeros_on_line_of_primeSum`). In `Λ`'s variable the
centre is `w = 1`; it is `L` at `½`. What is added here is the layers.

Throughout, the wave is inside the light cone at every prime: `ConeRoots lam α β`, roots `α_p, β_p` of modulus one with
`α_p + β_p = λ_p/√p` and `α_p β_p = 1`. `cone_roots`: a wave with `λ_p² ≤ 4p` at every prime has them. That is Ramanujan for that wave, a
hypothesis here as in `WaveClocks`.

**The wave's layers past `σ = 1`.** `waveDeep α β u = Σ_p (rootLag α_p β_p p^{−u} − (α_p + β_p) p^{−u})`, the layers `k ≥ 2`.
* `waveDeep_differentiable`: it is analytic on `Re u > ½`.
* `wave_L_layers`, **`wave_layers`**: for `Re w > 3/2`, `Λ(w) = c(w) · exp(Σ_p (α_p + β_p) p^{−(w−½)}) · exp(waveDeep (w − ½))`: the wave is
  its first layer times its deep layers.

**The first layer, continued.** `firstWave ψ α β w = Λ(w) · exp(−waveDeep (w − ½))`.
* `firstWave_eq`: for `Re w > 3/2` it is `c(w)` times the first layer's product `exp(Σ_p (α_p + β_p) p^{−(w−½)})`.
* **`firstWave_differentiable`**: it continues analytically to `Re w > 1`, the whole right half of the strip.
* `firstWave_zero_iff`: it vanishes exactly where `Λ` does.

**The mirror and the seam.**
* `wave_live_right`: right of `Re w = 1` the zeros of the wave are the zeros of its continued first layer.
* `wave_live_left`: left of it they are the zeros of the mirror's first layer, `firstWave (2 − w)`.
* `waveMirrorDeep_differentiable`: left of `Re w = 1` the mirror's deep layers are analytic.
* `wave_centre`: `Λ(1) = 0` (the tree's `HeckeWave.lambda_one`): the wave has a zero on its seam, at the centre. `ζ` has none at `½`.

**The door is the first layer alone.** The tree's door asks for `Σ_{n ≤ x} Λ_ψ(n) = O(x^{½+ε})` over all prime powers (`WavePrimeSum`).
* `norm_satakeVM_cone`: inside the cone, `|Λ_ψ(n)| ≤ 2 Λ(n)`. `satakeVM_sum_split`: the sum over `n ≤ x` is the sum over the primes plus the
  sum over the higher powers.
* **`wavePrimeSum_of_firstLayer`**: inside the cone, the bound on the primes alone, `Σ_{p ≤ x} (λ_p/√p) log p = O(x^{½+ε})`
  (`WaveFirstLayerSum`), gives `WavePrimeSum`: the higher powers are at most `2(ψ(x) − θ(x)) ≤ 4√x log x` (Mathlib's Chebyshev bound).
* **`wave_zeros_on_seam_of_firstLayer`**: so inside the cone, that bound on the first layer puts every zero of the wave on `Re w = 1`.

`wave_seam` puts these together.

Not proved: that the first layer satisfies that bound (it is the Riemann hypothesis for the wave); Ramanujan for the wave.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology Finset
open RH.BilliardBound (HeckeWave gx besselMellin)
open RH.WavePrimeDoor (tpow satakeVM WavePrimeSum)

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. A wave inside the light cone -/

/-- **Roots of modulus one at every prime**: `α_p + β_p = λ_p/√p`, `α_p β_p = 1`, `|α_p| = |β_p| = 1`. -/
def ConeRoots (lam : ℕ → ℂ) (α β : Nat.Primes → ℂ) : Prop :=
  (∀ p : Nat.Primes, α p + β p = lam p / ((√((p : ℕ) : ℝ) : ℝ) : ℂ)) ∧ (∀ p, α p * β p = 1) ∧ (∀ p, ‖α p‖ = 1) ∧ ∀ p, ‖β p‖ = 1

/-- A wave inside the light cone at every prime has them. -/
theorem cone_roots (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    ∃ α β : Nat.Primes → ℂ, ConeRoots lam α β := by
  obtain ⟨α, β, hs, hm, hα, hβ⟩ := wave_roots hcone
  refine ⟨α, β, fun p => ?_, hm, hα, hβ⟩
  have hlr : lam (p : ℕ) = ((lam (p : ℕ)).re : ℂ) := Complex.ext rfl (by simp [h.lam_real p.2])
  rw [hs p, Complex.ofReal_div, ← hlr]

/-! ## 2. The wave's layers past `σ = 1` -/

/-- The deep layers of the wave: the layers `k ≥ 2` of the lags of all the primes. -/
def waveDeep (α β : Nat.Primes → ℂ) (u : ℂ) : ℂ :=
  ∑' p : Nat.Primes, (rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-u)) - (α p + β p) * ((p : ℕ) : ℂ) ^ (-u))

theorem differentiableAt_waveTerm (p : Nat.Primes) {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) {u : ℂ} (hu : 0 < u.re) :
    DifferentiableAt ℂ (fun u : ℂ => rootLag α β (((p : ℕ) : ℂ) ^ (-u)) - (α + β) * ((p : ℕ) : ℂ) ^ (-u)) u := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have hc : DifferentiableAt ℂ (fun w : ℂ => ((p : ℕ) : ℂ) ^ (-w)) u := (differentiableAt_id.neg).const_cpow (Or.inl hp0)
  have hx : ‖((p : ℕ) : ℂ) ^ (-u)‖ < 1 := by
    rw [norm_cpow_prime]
    exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have slit : ∀ γ : ℂ, ‖γ‖ = 1 → 1 - γ * ((p : ℕ) : ℂ) ^ (-u) ∈ Complex.slitPlane := fun γ hγ => by
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : ‖γ * ((p : ℕ) : ℂ) ^ (-u)‖ < 1 := by rw [norm_mul, hγ, one_mul]; exact hx
    have h2 := Complex.re_le_norm (γ * ((p : ℕ) : ℂ) ^ (-u))
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hl : ∀ γ : ℂ, ‖γ‖ = 1 →
      DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - γ * ((p : ℕ) : ℂ) ^ (-w))) u := fun γ hγ =>
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul hc)).clog (slit γ hγ)
  unfold rootLag
  exact (((hl α hα).neg).sub (hl β hβ)).sub ((differentiableAt_const _).mul hc)

/-- **The wave's deep layers are analytic on `Re u > ½`.** -/
theorem waveDeep_differentiable {α β : Nat.Primes → ℂ} (hα : ∀ p, ‖α p‖ = 1) (hβ : ∀ p, ‖β p‖ = 1) :
    DifferentiableOn ℂ (waveDeep α β) {u : ℂ | 1 / 2 < u.re} := by
  intro u₀ hu₀
  have hu₀' : 1 / 2 < u₀.re := hu₀
  set σ₀ := (1 / 2 + u₀.re) / 2 with hσ₀
  have h1 : 1 / 2 < σ₀ := by rw [hσ₀]; linarith
  have hU : IsOpen {u : ℂ | σ₀ < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : u₀ ∈ {u : ℂ | σ₀ < u.re} := by show σ₀ < u₀.re; rw [hσ₀]; linarith
  have hsum := (deep_layer_summable (k := 2) le_rfl h1).mul_left 4
  push_cast at hsum
  have hd : DifferentiableOn ℂ (waveDeep α β) {u : ℂ | σ₀ < u.re} :=
    Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun p u hu =>
        (differentiableAt_waveTerm p (hα p) (hβ p) (by have : σ₀ < u.re := hu; linarith)).differentiableWithinAt) hU
      (fun p u hu => norm_wave_deep_le p (hα p) (hβ p) h1.le (by have : σ₀ < u.re := hu; linarith))
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

/-- The wave's first layer converges on `Re u > 1`. -/
theorem waveFirst_summable {α β : Nat.Primes → ℂ} (hα : ∀ p, ‖α p‖ = 1) (hβ : ∀ p, ‖β p‖ = 1) {u : ℂ} (hu : 1 < u.re) :
    Summable fun p : Nat.Primes => (α p + β p) * ((p : ℕ) : ℂ) ^ (-u) := by
  refine Summable.of_norm_bounded (((first_layer_iff u.re).2 hu).mul_left 2) fun p => ?_
  rw [norm_mul, norm_cpow_prime]
  have : ‖α p + β p‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hα p, hβ p]; norm_num)
  exact mul_le_mul_of_nonneg_right this (rpow_nonneg (Nat.cast_nonneg _) _)

/-- **The wave's Euler product is its first layer times its deep layers**, for `Re u > 1`. -/
theorem wave_L_layers {b : ℕ → ℂ} {α β : Nat.Primes → ℂ} (hs : ∀ p : Nat.Primes, α p + β p = b p) (hm : ∀ p, α p * β p = 1)
    (hα : ∀ p, ‖α p‖ = 1) (hβ : ∀ p, ‖β p‖ = 1) {u : ℂ} (hu : 1 < u.re) {L : ℂ}
    (hprod : HasProd (fun p : Nat.Primes => (1 - b p * ((p : ℕ) : ℂ) ^ (-u) + (((p : ℕ) : ℂ) ^ (-u)) ^ 2)⁻¹) L) :
    L = Complex.exp (∑' p : Nat.Primes, (α p + β p) * ((p : ℕ) : ℂ) ^ (-u)) * Complex.exp (waveDeep α β u) := by
  have h1 := waveFirst_summable hα hβ hu
  have h2 := wave_deep_summable hα hβ (s := u) (by linarith)
  have hsum : Summable fun p : Nat.Primes => rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-u)) := by
    refine (h1.add h2).congr fun p => ?_
    ring
  have hexp := hsum.hasSum.cexp
  have hfun : (Complex.exp ∘ fun p : Nat.Primes => rootLag (α p) (β p) (((p : ℕ) : ℂ) ^ (-u))) =
      fun p : Nat.Primes => (1 - b p * ((p : ℕ) : ℂ) ^ (-u) + (((p : ℕ) : ℂ) ^ (-u)) ^ 2)⁻¹ := by
    funext p
    have hx : ‖((p : ℕ) : ℂ) ^ (-u)‖ < 1 := by
      rw [norm_cpow_prime]
      exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    have ha : ‖α p * ((p : ℕ) : ℂ) ^ (-u)‖ < 1 := by rw [norm_mul, hα p, one_mul]; exact hx
    have hb : ‖β p * ((p : ℕ) : ℂ) ^ (-u)‖ < 1 := by rw [norm_mul, hβ p, one_mul]; exact hx
    simp only [Function.comp_apply]
    rw [exp_rootLag (one_sub_ne ha) (one_sub_ne hb), hs p, hm p, one_mul]
  rw [hfun] at hexp
  rw [hprod.unique hexp, ← Complex.exp_add, waveDeep, ← h1.tsum_add h2]
  congr 1
  exact tsum_congr fun p => by ring

/-- **The wave is its first layer times its deep layers**: for `Re w > 3/2`,
`Λ(w) = c(w) · exp(Σ_p (α_p + β_p) p^{−(w−½)}) · exp(waveDeep (w − ½))`, with `c(w)` the factor of the tree's `HeckeWave.euler_one`. -/
theorem wave_layers (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    ∃ C₁ : ℂ, C₁ ≠ 0 ∧ ∀ w : ℂ, 3 / 2 < w.re →
      mellin (gx ψ) w =
        4 * π * Complex.I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin (s - 1 / 2) (w + 1 / 2) *
          (Complex.exp (∑' p : Nat.Primes, (α p + β p) * ((p : ℕ) : ℂ) ^ (-(w - 1 / 2))) *
            Complex.exp (waveDeep α β (w - 1 / 2))) := by
  obtain ⟨C₁, b, hC1, -, -, -, hbp, -, hprod, hmel⟩ := h.euler_one
  obtain ⟨hs, hm, hα, hβ⟩ := hR
  refine ⟨C₁, hC1, fun w hw => ?_⟩
  have hre : (w - 1 / 2).re = w.re - 1 / 2 := by simp
  have hu : 1 < (w - 1 / 2).re := by rw [hre]; linarith
  rw [hmel w hw, wave_L_layers (b := b) (fun p => by rw [hs p, hbp p p.2]) hm hα hβ hu (hprod _ hu)]

/-! ## 3. The first layer, continued -/

/-- **The wave's first layer, continued**: `Λ` with its deep layers divided out. -/
def firstWave (ψ : ℂ → ℂ) (α β : Nat.Primes → ℂ) (w : ℂ) : ℂ := mellin (gx ψ) w * Complex.exp (-waveDeep α β (w - 1 / 2))

/-- It vanishes exactly where `Λ` does: the deep layers cannot make or remove a zero. -/
theorem firstWave_zero_iff (ψ : ℂ → ℂ) (α β : Nat.Primes → ℂ) (w : ℂ) : firstWave ψ α β w = 0 ↔ mellin (gx ψ) w = 0 := by
  rw [firstWave, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

/-- For `Re w > 3/2` it is `c(w)` times the product over the primes of the one-layer clocks, `exp(Σ_p (α_p + β_p) p^{−(w−½)})`. -/
theorem firstWave_eq (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    ∃ C₁ : ℂ, C₁ ≠ 0 ∧ ∀ w : ℂ, 3 / 2 < w.re →
      firstWave ψ α β w =
        4 * π * Complex.I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin (s - 1 / 2) (w + 1 / 2) *
          Complex.exp (∑' p : Nat.Primes, (α p + β p) * ((p : ℕ) : ℂ) ^ (-(w - 1 / 2))) := by
  obtain ⟨C₁, hC1, hL⟩ := wave_layers h hR
  refine ⟨C₁, hC1, fun w hw => ?_⟩
  rw [firstWave, hL w hw, Complex.exp_neg]
  have hne := Complex.exp_ne_zero (waveDeep α β (w - 1 / 2))
  field_simp

/-- **It continues analytically to `Re w > 1`**: the whole right half of the wave's strip. -/
theorem firstWave_differentiable (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hα : ∀ p, ‖α p‖ = 1) (hβ : ∀ p, ‖β p‖ = 1) :
    DifferentiableOn ℂ (firstWave ψ α β) {w : ℂ | 1 < w.re} := by
  intro w hw
  have hw' : 1 < w.re := hw
  have hΛ : DifferentiableAt ℂ (mellin (gx ψ)) w := (RH.GravityLaw.WaveRamanujan.wave_L_inputs h).1 w
  have hU : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hre : (w - 1 / 2).re = w.re - 1 / 2 := by simp
  have hmem : (1 : ℝ) / 2 < (w - 1 / 2).re := by rw [hre]; linarith
  have hd : DifferentiableAt ℂ (waveDeep α β) (w - 1 / 2) :=
    (waveDeep_differentiable hα hβ).differentiableAt (hU.mem_nhds hmem)
  have hd' : DifferentiableAt ℂ (fun w : ℂ => waveDeep α β (w - 1 / 2)) w := hd.comp w (differentiableAt_id.sub_const _)
  exact (hΛ.mul hd'.neg.cexp).differentiableWithinAt

/-! ## 4. The mirror and the seam -/

/-- **Right of the seam the wave's zeros are its continued first layer's.** -/
theorem wave_live_right (ψ : ℂ → ℂ) (α β : Nat.Primes → ℂ) {w : ℂ} (_hw : 1 < w.re) :
    mellin (gx ψ) w = 0 ↔ firstWave ψ α β w = 0 :=
  (firstWave_zero_iff ψ α β w).symm

/-- **Left of the seam they are the mirror's first layer's**: `Λ(w) = −Λ(2 − w)` (the tree's `HeckeWave.fe`), and `2 − w` is right of it. -/
theorem wave_live_left (h : HeckeWave ψ s lam) (α β : Nat.Primes → ℂ) {w : ℂ} (hw : w.re < 1) :
    1 < (2 - w).re ∧ (mellin (gx ψ) w = 0 ↔ firstWave ψ α β (2 - w) = 0) := by
  refine ⟨?_, ?_⟩
  · have : (2 - w).re = 2 - w.re := by simp
    rw [this]; linarith
  · rw [firstWave_zero_iff]
    exact RH.GravityLaw.WaveRamanujan.zero_iff_reflect h w

/-- **Left of the seam the mirror's deep layers are analytic.** -/
theorem waveMirrorDeep_differentiable {α β : Nat.Primes → ℂ} (hα : ∀ p, ‖α p‖ = 1) (hβ : ∀ p, ‖β p‖ = 1) :
    DifferentiableOn ℂ (fun w : ℂ => waveDeep α β (2 - w - 1 / 2)) {w : ℂ | w.re < 1} := by
  intro w hw
  have hw' : w.re < 1 := hw
  have hU : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hre : (2 - w - 1 / 2).re = 2 - w.re - 1 / 2 := by simp
  have hmem : (1 : ℝ) / 2 < (2 - w - 1 / 2).re := by rw [hre]; linarith
  have hd : DifferentiableAt ℂ (waveDeep α β) (2 - w - 1 / 2) :=
    (waveDeep_differentiable hα hβ).differentiableAt (hU.mem_nhds hmem)
  exact (hd.comp w ((differentiableAt_id.const_sub _).sub_const _)).differentiableWithinAt

/-- **The wave has a zero on its seam, at the centre**: `Λ(1) = 0` (the tree's `HeckeWave.lambda_one`). -/
theorem wave_centre (h : HeckeWave ψ s lam) : mellin (gx ψ) 1 = 0 := h.lambda_one

/-! ## 5. The door is the first layer alone -/

/-- `tpow (α + β) k = αᵏ + βᵏ` when `αβ = 1` (the tree's private `tpow_eq`, proved again). -/
theorem tpow_roots {α β : ℂ} (h : α * β = 1) : ∀ k, tpow (α + β) k = α ^ k + β ^ k
  | 0 => by norm_num [tpow]
  | 1 => by simp [tpow]
  | k + 2 => by
    rw [show tpow (α + β) (k + 2) = (α + β) * tpow (α + β) (k + 1) - tpow (α + β) k from rfl, tpow_roots h (k + 1),
      tpow_roots h k]
    linear_combination (α ^ k + β ^ k) * h

/-- **Inside the cone the wave's von Mangoldt coefficients are at most twice the vacuum's**: `|Λ_ψ(n)| ≤ 2 Λ(n)`. -/
theorem norm_satakeVM_cone {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) (n : ℕ) :
    ‖satakeVM (fun m => lam m / ((√(m : ℝ) : ℝ) : ℂ)) n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  obtain ⟨hs, hm, hα, hβ⟩ := hR
  by_cases hn : IsPrimePow n
  · have hq : n.minFac.Prime := Nat.minFac_prime hn.ne_one
    have hlog : 0 ≤ Real.log (n.minFac : ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
    rw [satakeVM, if_pos hn, ArithmeticFunction.vonMangoldt_apply, if_pos hn]
    let q : Nat.Primes := ⟨n.minFac, hq⟩
    have hb : lam n.minFac / ((√(n.minFac : ℝ) : ℝ) : ℂ) = α q + β q := (hs q).symm
    rw [hb, tpow_roots (hm q), norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) hlog
    rw [norm_pow, norm_pow, hα q, hβ q]
    norm_num
  · rw [satakeVM, if_neg hn, norm_zero, ArithmeticFunction.vonMangoldt_apply, if_neg hn, mul_zero]

/-- The sum of `Λ_b` over `n ≤ x` is its sum over the primes, `b(p) log p`, plus its sum over the higher prime powers. -/
theorem satakeVM_sum_split (b : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, satakeVM b k =
      (∑ k ∈ Finset.Icc 1 n with k.Prime, b k * (Real.log k : ℂ)) + ∑ k ∈ Finset.Icc 1 n with ¬k.Prime, satakeVM b k := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Nat.Prime]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkp : k.Prime := (Finset.mem_filter.1 hk).2
  rw [satakeVM, if_pos hkp.isPrimePow, hkp.minFac_eq, hkp.factorization_self]
  rfl

/-- **The first layer's prime sum**: for every `ε > 0`, `Σ_{p ≤ x} (λ_p/√p) log p = O(x^{½+ε})`. -/
def WaveFirstLayerSum (lam : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n with k.Prime, lam k / ((√(k : ℝ) : ℝ) : ℂ) * (Real.log k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- **Inside the cone the door's bound is a bound on the first layer alone**: the higher prime powers contribute at most
`2(ψ(x) − θ(x)) ≤ 4√x log x`. -/
theorem wavePrimeSum_of_firstLayer {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) (hF : WaveFirstLayerSum lam) :
    WavePrimeSum lam := by
  intro ε hε
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖∑ k ∈ Finset.Icc 1 n with ¬k.Prime, satakeVM (fun m => lam m / ((√(m : ℝ) : ℝ) : ℂ)) k‖ ≤
        4 * (√(n : ℝ) * Real.log n) := fun n hn => by
    have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hch := Chebyshev.psi_sub_theta_le (x := (n : ℝ)) (by exact_mod_cast hn)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, ← hI] at hch
    calc ‖∑ k ∈ Finset.Icc 1 n with ¬k.Prime, satakeVM (fun m => lam m / ((√(m : ℝ) : ℝ) : ℂ)) k‖
        ≤ ∑ k ∈ Finset.Icc 1 n with ¬k.Prime, ‖satakeVM (fun m => lam m / ((√(m : ℝ) : ℝ) : ℂ)) k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n with ¬k.Prime, 2 * ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum fun k _ => norm_satakeVM_cone hR k
      _ = 2 * ∑ k ∈ Finset.Icc 1 n with ¬k.Prime, ArithmeticFunction.vonMangoldt k := by rw [Finset.mul_sum]
      _ ≤ 4 * (√(n : ℝ) * Real.log n) := by linarith
  have hlog : (fun n : ℕ => Real.log (n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ε :=
    ((isLittleO_log_rpow_atTop hε).isBigO).comp_tendsto tendsto_natCast_atTop_atTop
  have hsq : (fun n : ℕ => √(n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.sqrt_eq_rpow, one_mul]
  have hmul : (fun n : ℕ => √(n : ℝ) * Real.log (n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    refine (hsq.mul hlog).congr_right fun n => ?_
    exact (Real.rpow_add' (Nat.cast_nonneg n) (by positivity)).symm
  have hN : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n with ¬k.Prime, satakeVM (fun m => lam m / ((√(m : ℝ) : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    refine (Asymptotics.IsBigO.of_bound 4 ?_).trans hmul
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast hn)))]
    exact hbound n hn
  refine ((hF ε hε).add hN).congr_left fun n => ?_
  rw [satakeVM_sum_split]

/-- **Inside the cone, the bound on the first layer puts every zero of the wave on its seam**, `Re w = 1`: the tree's prime-sum door
(`RH.WavePrimeDoor.zeros_on_line_of_primeSum`) with its input reduced to the primes. -/
theorem wave_zeros_on_seam_of_firstLayer (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β)
    (hF : WaveFirstLayerSum lam) : ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1 :=
  RH.WavePrimeDoor.zeros_on_line_of_primeSum h (wavePrimeSum_of_firstLayer hR hF)

/-! ## 6. All of it -/

/-- **The wave's mirror and its seam.** For a wave inside the light cone at every prime: `Λ(w) = −Λ(2 − w)` and `Λ(1) = 0`; no zero outside
`½ ≤ Re w ≤ 3/2`; the wave is its first layer times its deep layers, the deep layers analytic past the Euler product down to the seam
`Re w = 1`, so the first layer continues analytically to `Re w > 1`; right of the seam the zeros are the continued first layer's and left of
it the mirror's; and a bound on the first layer's prime sum puts every zero on the seam. -/
theorem wave_seam (h : HeckeWave ψ s lam) {α β : Nat.Primes → ℂ} (hR : ConeRoots lam α β) :
    (∀ w : ℂ, mellin (gx ψ) w = -mellin (gx ψ) (2 - w)) ∧ mellin (gx ψ) 1 = 0 ∧
      (∀ w : ℂ, mellin (gx ψ) w = 0 → 1 / 2 ≤ w.re ∧ w.re ≤ 3 / 2) ∧
      DifferentiableOn ℂ (waveDeep α β) {u : ℂ | 1 / 2 < u.re} ∧
      DifferentiableOn ℂ (firstWave ψ α β) {w : ℂ | 1 < w.re} ∧
      (∃ C₁ : ℂ, C₁ ≠ 0 ∧ ∀ w : ℂ, 3 / 2 < w.re →
        firstWave ψ α β w =
          4 * π * Complex.I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin (s - 1 / 2) (w + 1 / 2) *
            Complex.exp (∑' p : Nat.Primes, (α p + β p) * ((p : ℕ) : ℂ) ^ (-(w - 1 / 2)))) ∧
      (∀ w : ℂ, 1 < w.re → (mellin (gx ψ) w = 0 ↔ firstWave ψ α β w = 0)) ∧
      (∀ w : ℂ, w.re < 1 → (mellin (gx ψ) w = 0 ↔ firstWave ψ α β (2 - w) = 0)) ∧
      (WaveFirstLayerSum lam → ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1) :=
  ⟨h.fe, h.lambda_one, fun _ h0 => RH.GravityLaw.WaveRamanujan.zeros_in_strip h h0, waveDeep_differentiable hR.2.2.1 hR.2.2.2,
    firstWave_differentiable h hR.2.2.1 hR.2.2.2, firstWave_eq h hR, fun _ hw => wave_live_right ψ α β hw,
    fun _ hw => (wave_live_left h α β hw).2, wave_zeros_on_seam_of_firstLayer h hR⟩

end RH.PrimeLayer
