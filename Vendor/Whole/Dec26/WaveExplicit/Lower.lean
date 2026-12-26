import Vendor.Whole.Dec26.WaveExplicit.Growth
import Vendor.Whole.Dec26.RootInputs.PrimeSumDoor
import Vendor.Whole.Dec25.WaveEdge.Edge
import Vendor.Whole.Dec26.NFExplicit.NFExplicitDefs

/-!
# The wave's von Mangoldt coefficients, `−L′/L`, a lower bound at `Re u = 2`, and where the zeros are (2026-12-26)

For an odd Hecke wave, `L = Lw h` (`Growth.lean`), `Λ_ψ = satakeVM b` (`RH.WavePrimeDoor.satakeVM`, `(α_p^k + β_p^k) log p` at
`p^k`):

* **`norm_satakeVM_le_sqrt`**: `‖Λ_ψ(n)‖ ≤ 2 √n log n`, from the exponent `½` the tree proves for every wave
  (`RH.ColeyProblems.ramanujanExponent_half`, `Vendor/Whole/Dec25/ColeyProblems/RamanujanBianchi.lean`) through
  `RH.PrimeLayer.waveExponent_of` and `RH.PrimeLayer.norm_tpow_le_exponent` (`Vendor/Whole/Dec26/RootInputs/PrimeSumDoor.lean`).
  No Ramanujan hypothesis; the tree's `norm_satakeVM_le` (`2n⁴`) is too weak at `Re u = 2`.
* **`logDeriv_Lw`**: `L′/L(u) = −∑ Λ_ψ(n) n^{−u}` on `Re u > 3/2` (`RH.WavePrimeDoor.logMul_eq_convolution` with Mathlib's
  `LSeries_deriv`, `LSeries_convolution'`; the tree's `deriv_LSeries_eq` has `Re u > 5`).
* **`Lw_lower`**: `‖L(2 + it)‖ ≥ e^{−M}` for every `t`, from the Euler product (`HeckeWave.euler_one`) with the factors
  nonzero (`RH.GravityLaw.WaveRamanujan.euler_factor_ne_zero`): `‖(1 − X)⁻¹‖ ≥ (1 + ‖X‖)⁻¹ ≥ e^{−‖X‖}` and
  `∑_p ‖X_p‖ ≤ ∑_p (|b(p)| p^{−2} + p^{−2})`.
* **The zeros**: on `Re u > −1` the zeros of `L` are those of `Λ(u + ½)` (`Lw_eq_zero_iff`, `edgeG_ne_zero`); `L(1) ≠ 0` and
  `L(0) ≠ 0` with no hypothesis (`RH.GravityLaw.Root.waveEdge`, `Vendor/Whole/Dec25/WaveEdge/Edge.lean`: `Λ(3/2) ≠ 0`, and
  `Λ(½) = −Λ(3/2)`); under `OnLine ψ`, every zero with `Re u > −1` has `Re u = ½` (`Lw_zero_re`, with
  `RH.GravityLaw.WaveRamanujan.zeros_on_line_of_edge`).

**Triviality check.** `OnLine ψ` is the wave's clause of `WaveZerosOnLine`, not a consequence of the definitions; `Lw_zero_re`
uses it only through `zeros_on_line_of_edge`. `Lw_lower` is a bound uniform in `t`, not the nonvanishing `L_ne_zero`. The bound
`2√n log n` is the trivial bound at prime powers: it says `|α_p|, |β_p| ≤ √p`, which `ramanujanExponent_half` proves, and is
not the Ramanujan conjecture (`|α_p| = 1`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveExplicit

open RH.BilliardBound RH.GravityLaw.WaveRamanujan RH.WavePrimeDoor Complex Filter Topology

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The wave's clause of `WaveZerosOnLine`: every zero of `Λ` in `½ < Re w < 3/2` has `Re w = 1`. -/
def OnLine (ψ : ℂ → ℂ) : Prop := ∀ w : ℂ, 1 / 2 < w.re → w.re < 3 / 2 → mellin (gx ψ) w = 0 → w.re = 1

/-! ## 1. The von Mangoldt coefficients -/

/-- `Λ_ψ` depends only on `b` at the primes: it is the `satakeVM` of `λ_p/√p`. -/
theorem satakeVM_bw (h : HeckeWave ψ s lam) :
    satakeVM (bw h) = satakeVM (fun m => lam m / (√(m : ℝ) : ℂ)) :=
  satakeVM_congr fun p hp => (euler_spec h).2.2.2.1 p hp

/-- **`‖Λ_ψ(n)‖ ≤ 2 √n log n`**, from `|α_p|, |β_p| ≤ √p` (`ramanujanExponent_half`). -/
theorem norm_satakeVM_le_sqrt (h : HeckeWave ψ s lam) (n : ℕ) :
    ‖satakeVM (bw h) n‖ ≤ 2 * √(n : ℝ) * Real.log n := by
  have hθ : RH.PrimeLayer.WaveExponent lam (1 / 2) :=
    RH.PrimeLayer.waveExponent_of h RH.ColeyProblems.ramanujanExponent_half
  rw [satakeVM_bw h]
  by_cases hpp : IsPrimePow n
  · have hp : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
    have heq := RH.PrimeLayer.primePow_eq hpp
    have hn1 : 1 < n := hpp.one_lt
    set p := n.minFac with hpdef
    set k := n.factorization p with hkdef
    have hpn : p ≤ n := Nat.minFac_le (by omega)
    have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hlogp : Real.log p ≤ Real.log n := Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpn)
    have hsat : satakeVM (fun m => lam m / (√(m : ℝ) : ℂ)) n =
        tpow (lam p / (√(p : ℝ) : ℂ)) k * (Real.log p : ℂ) := by
      rw [satakeVM, if_pos hpp]
    have hpow : (p : ℝ) ^ ((1 / 2 : ℝ) * k) = √(n : ℝ) := by
      rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      congr 1
      exact_mod_cast heq
    rw [hsat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp0]
    calc ‖tpow (lam p / (√(p : ℝ) : ℂ)) k‖ * Real.log p ≤ (2 * (p : ℝ) ^ ((1 / 2 : ℝ) * k)) * Real.log n :=
          mul_le_mul (RH.PrimeLayer.norm_tpow_le_exponent hθ hp k) hlogp hlogp0 (by positivity)
      _ = 2 * √(n : ℝ) * Real.log n := by rw [hpow]
  · rw [satakeVM, if_neg hpp, norm_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      positivity

/-- `∑ Λ_ψ(n) n^{−u}` converges absolutely on `Re u > 3/2`. -/
theorem summable_satakeVM (h : HeckeWave ψ s lam) {u : ℂ} (hu : 3 / 2 < u.re) :
    LSeriesSummable (satakeVM (bw h)) u := by
  set δ : ℝ := (u.re - 3 / 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3 / 2 + δ) (by rw [hδ]; linarith) ⟨2 / δ, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog := Real.log_le_rpow_div hn0.le hδ0
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have hpow : √(n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ (3 / 2 + δ - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; ring_nf
  calc ‖satakeVM (bw h) n‖ ≤ 2 * √(n : ℝ) * Real.log n := norm_satakeVM_le_sqrt h n
    _ ≤ 2 * √(n : ℝ) * ((n : ℝ) ^ δ / δ) := by gcongr
    _ = 2 / δ * (√(n : ℝ) * (n : ℝ) ^ δ) := by field_simp
    _ = 2 / δ * (n : ℝ) ^ (3 / 2 + δ - 1) := by rw [hpow]

/-- `L(u) ≠ 0` on `Re u > 1` (`L_ne_zero`). -/
theorem Lw_ne_zero_of_one_lt (h : HeckeWave ψ s lam) {u : ℂ} (hu : 1 < u.re) : Lw h u ≠ 0 := by
  obtain ⟨-, -, hb0, hbp, hsum, hprod, -⟩ := euler_spec h
  rw [Lw_eq_LSeries h hu]
  have := L_ne_zero h hbp hsum hprod hu
  simpa [LSeries, LSeries.term_def₀ hb0] using this

/-- **`L′/L(u) = −∑ Λ_ψ(n) n^{−u}` on `Re u > 3/2`.** -/
theorem logDeriv_Lw (h : HeckeWave ψ s lam) {u : ℂ} (hu : 3 / 2 < u.re) :
    logDeriv (Lw h) u = -LSeries (satakeVM (bw h)) u := by
  obtain ⟨-, hHR, hb0, -, -, -, -⟩ := euler_spec h
  have hu1 : 1 < u.re := by linarith
  have hev : Lw h =ᶠ[𝓝 u] LSeries (bw h) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu1] with z hz
    exact Lw_eq_LSeries h hz
  have hbs : LSeriesSummable (bw h) u :=
    (lseriesSummable_bw h (σ := (1 + u.re) / 2) (by linarith)).of_re_le_re (by simp; linarith)
  have hss := summable_satakeVM h hu
  have habs : LSeries.abscissaOfAbsConv (bw h) < u.re := by
    have h1 : LSeries.abscissaOfAbsConv (bw h) ≤ (1 : ℝ) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => lseriesSummable_bw h hy
    exact h1.trans_lt (by exact_mod_cast hu1)
  have hderiv : deriv (Lw h) u = -(LSeries (satakeVM (bw h)) u * LSeries (bw h) u) := by
    rw [hev.deriv_eq, LSeries_deriv habs, logMul_eq_convolution hHR hb0, LSeries_convolution' hss hbs]
  have hne : LSeries (bw h) u ≠ 0 := by rw [← Lw_eq_LSeries h hu1]; exact Lw_ne_zero_of_one_lt h hu1
  rw [logDeriv_apply, hderiv, Lw_eq_LSeries h hu1]
  field_simp

/-! ## 2. The lower bound on `Re u = 2` -/

/-- **`‖L(2 + it)‖ ≥ e^{−M}` for every `t`**, from the Euler product. -/
theorem Lw_lower (h : HeckeWave ψ s lam) : ∃ M : ℝ, ∀ t : ℝ, Real.exp (-M) ≤ ‖Lw h (2 + t * I)‖ := by
  obtain ⟨-, -, hb0, hbp, hsum, hprod, -⟩ := euler_spec h
  set g : Nat.Primes → ℝ := fun p => ‖bw h p‖ * ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) + ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p => by simp only [hg]; positivity
  have hS1 : Summable fun p : Nat.Primes => ‖bw h p‖ * ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    have h2 : Summable fun n : ℕ => ‖bw h n‖ * (n : ℝ) ^ (-(2 : ℝ)) := by simpa using hsum 2 (by norm_num)
    exact h2.comp_injective Subtype.val_injective
  have hS2 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
    (Real.summable_nat_rpow.2 (by norm_num)).comp_injective Subtype.val_injective
  have hgs : Summable g := hS1.add hS2
  refine ⟨∑' p, g p, fun t => ?_⟩
  set u : ℂ := 2 + t * I with hu
  have hure : u.re = 2 := by simp [hu]
  have hu1 : 1 < u.re := by rw [hure]; norm_num
  set X : Nat.Primes → ℂ := fun p => bw h p * (p : ℂ) ^ (-u) - ((p : ℂ) ^ (-u)) ^ 2 with hX
  set f : Nat.Primes → ℂ := fun p => (1 - bw h p * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹ with hf
  have hfX : ∀ p, f p = (1 - X p)⁻¹ := fun p => by simp only [hf, hX]; congr 1; ring
  have hX1 : ∀ p : Nat.Primes, 1 - X p ≠ 0 := fun p => by
    have := euler_factor_ne_zero h hbp p.2 hu1
    intro h0; apply this; rw [← h0]; simp only [hX]; ring
  have hqn : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-u)‖ = ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := fun p => by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re, hure]
  have hqle : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 1 := fun p =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_lt.le) (by norm_num)
  have hXle : ∀ p : Nat.Primes, ‖X p‖ ≤ g p := by
    intro p
    have h0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc ‖X p‖ ≤ ‖bw h p * ((p : ℕ) : ℂ) ^ (-u)‖ + ‖(((p : ℕ) : ℂ) ^ (-u)) ^ 2‖ := norm_sub_le _ _
      _ = ‖bw h p‖ * ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) + (((p : ℕ) : ℝ) ^ (-(2 : ℝ))) ^ 2 := by
          rw [norm_mul, norm_pow, hqn]
      _ ≤ g p := by
          have : (((p : ℕ) : ℝ) ^ (-(2 : ℝ))) ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by nlinarith [hqle p]
          simp only [hg]; linarith
  -- every finite product is at least `e^{−∑ g}`
  have hfin : ∀ F : Finset Nat.Primes, Real.exp (-∑' p, g p) ≤ ‖∏ p ∈ F, f p‖ := by
    intro F
    rw [norm_prod]
    have hloc : ∀ p ∈ F, Real.exp (-g p) ≤ ‖f p‖ := by
      intro p _
      rw [hfX, norm_inv]
      have hpos : 0 < ‖1 - X p‖ := norm_pos_iff.2 (hX1 p)
      have h1 : ‖1 - X p‖ ≤ 1 + g p := by
        have := norm_sub_le (1 : ℂ) (X p); rw [norm_one] at this; linarith [hXle p]
      have h2 : 1 + g p ≤ Real.exp (g p) := by linarith [Real.add_one_le_exp (g p)]
      rw [Real.exp_neg]
      exact inv_anti₀ hpos (h1.trans h2)
    calc Real.exp (-∑' p, g p) ≤ Real.exp (-∑ p ∈ F, g p) :=
          Real.exp_le_exp.2 (neg_le_neg (hgs.sum_le_tsum F fun p _ => hg0 p))
      _ = ∏ p ∈ F, Real.exp (-g p) := by rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ p ∈ F, ‖f p‖ := Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) hloc
  have ht : Tendsto (fun F : Finset Nat.Primes => ∏ p ∈ F, f p) atTop (𝓝 (Lw h u)) := by
    have := hprod u hu1
    rw [Lw_eq_LSeries h hu1]
    have e : LSeries (bw h) u = ∑' n : ℕ, bw h n * (n : ℂ) ^ (-u) := by
      simp only [LSeries, LSeries.term_def₀ hb0]
    rw [e]
    exact this
  exact ge_of_tendsto ht.norm (Eventually.of_forall hfin)

/-! ## 3. The zeros -/

/-- On `Re u > −1` the zeros of `L` are those of `Λ(u + ½)`. -/
theorem Lw_eq_zero_iff (h : HeckeWave ψ s lam) {u : ℂ} (hu : -1 < u.re) :
    Lw h u = 0 ↔ mellin (gx ψ) (u + 1 / 2) = 0 := by
  have hG : edgeG s (cw h) (u + 1 / 2) ≠ 0 :=
    edgeG_ne_zero (half_re h) (euler_spec h).1 (by simp; linarith)
  unfold Lw edgeL
  rw [mul_eq_zero, or_iff_left (inv_ne_zero hG)]

/-- **`L(1) ≠ 0`**: `Λ(3/2) ≠ 0` (`waveEdge`). -/
theorem Lw_one_ne (h : HeckeWave ψ s lam) : Lw h 1 ≠ 0 := by
  rw [Ne, Lw_eq_zero_iff h (by norm_num), show (1 : ℂ) + 1 / 2 = 3 / 2 by norm_num]
  exact RH.GravityLaw.Root.waveEdge ψ s lam h (3 / 2) (by norm_num)

/-- **`L(0) ≠ 0`**: `Λ(½) = −Λ(3/2) ≠ 0`. -/
theorem Lw_zero_ne (h : HeckeWave ψ s lam) : Lw h 0 ≠ 0 := by
  rw [Ne, Lw_eq_zero_iff h (by norm_num), zero_add, h.fe, neg_eq_zero, show (2 : ℂ) - 1 / 2 = 3 / 2 by norm_num]
  exact RH.GravityLaw.Root.waveEdge ψ s lam h (3 / 2) (by norm_num)

/-- `L` is entire with `L(1) ≠ 0`. -/
theorem entireOne_Lw (h : HeckeWave ψ s lam) : RH.NFExplicit.EntireOne (Lw h) := ⟨differentiable_Lw h, Lw_one_ne h⟩

/-- **Under `OnLine ψ`, every zero of `L` with `Re ρ > −1` has `Re ρ = ½`.** -/
theorem Lw_zero_re (h : HeckeWave ψ s lam) (hz : OnLine ψ) {ρ : ℂ} (hρ : -1 < ρ.re) (h0 : Lw h ρ = 0) :
    ρ.re = 1 / 2 := by
  have h1 := zeros_on_line_of_edge h hz (RH.GravityLaw.Root.waveEdge ψ s lam h) (ρ + 1 / 2)
    ((Lw_eq_zero_iff h hρ).1 h0)
  simp at h1
  linarith

end RH.WaveExplicit

end

#print axioms RH.WaveExplicit.norm_satakeVM_le_sqrt
#print axioms RH.WaveExplicit.summable_satakeVM
#print axioms RH.WaveExplicit.logDeriv_Lw
#print axioms RH.WaveExplicit.Lw_lower
#print axioms RH.WaveExplicit.Lw_zero_ne
#print axioms RH.WaveExplicit.entireOne_Lw
#print axioms RH.WaveExplicit.Lw_zero_re
