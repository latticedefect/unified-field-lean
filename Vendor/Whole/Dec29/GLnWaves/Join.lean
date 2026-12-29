import Vendor.Whole.Dec29.GLnWaves.Eigenform
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Zeros

/-!
# Root I's two inputs on the waves, from constantterm/gln's theorem on Maass forms

Tom, 2026-12-29: `https://github.com/constantterm/gln`.

`RamanujanPetersson` (`(Re λ_p)² ≤ 4p` for every Hecke wave and prime) and `WaveZerosOnLine` (every zero of every wave's `Λ` in the strip
has `Re w = 1`) are two of the four open fields of `RootIInputs`. Here both follow from the two statements of `Statement.lean`, which that
repository proves in Lean and which are **hypotheses here**.

* `exists_newform`: a wave comes from a normalised newform of level one with the same eigenvalues, odd.
* `ramanujan_of_gln`: `RamanujanPetersson`, from `‖b p‖ ≤ d(p) = 2`.
* `completed_eq` (no hypothesis on the wave beyond being one): any entire `Λ` with their Euler product and Gamma factors at the wave's
  eigenvalues is the tree's Mellin transform up to a constant, `∫₀^∞ ∂ₓψ(iy) y^{u−½} dy = 2πi C₁ Λ(u)`, `C₁ ≠ 0` the first
  coefficient of the wave.
* `waveZerosOnLine_of_gln`: `WaveZerosOnLine`.
* `Roots.lean`: on the two statements, what is left of Root I's inputs is `LimitsAreArea` and `ContinuumCore`.

**Triviality check.** The hypotheses say nothing about `HeckeWave`: they are about Maass forms on `Γ₀(N)` by Mathlib's Laplacian, with their
own Hecke operators and their own `Λ`. The passage is `isEigenform` and `completed_eq`, both proved. `HeckeWave` has instances
(`exists_waveBasis`), so neither conclusion is vacuous.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnWaves

open RH.BilliardBound Complex Filter Topology
open UpperHalfPlane hiding I
open RH.GravityLaw.WaveRamanujan (RamanujanPetersson WaveZerosOnLine)
open scoped MatrixGroups ComplexConjugate Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-! ## 1. The newform of a wave -/

/-- The wave is odd under `z ↦ −z̄` in their notation. -/
theorem refl_onH (h : HeckeWave ψ s lam) (t : ℝ) : Kind.refl (.maass t) (onH ψ) = -onH ψ := by
  funext z
  simp only [Kind.refl, onH, UpperHalfPlane.coe_J_smul, Pi.neg_apply]
  exact h.odd z

/-- **A Hecke wave comes from a normalised newform of level one**, with eigenvalues `λ_p/√p` and odd, whose completed `L`-function
vanishes only on `Re u = ½`. -/
theorem exists_newform (hE : EigenformSource) (h : HeckeWave ψ s lam) :
    ∃ (χ : DirichletCharacter ℂ 1) (g : ℍ → ℂ) (b : ℕ → ℂ) (η : ℂ), Normal (.maass s.im) χ g b 1 η ∧
      (∀ p : ℕ, p.Prime → b p = unit lam p) ∧
      ∃ Λ : ℂ → ℂ, (∀ u, Λ u = 0 → u.re = 1 / 2) ∧
        Complete (roots χ b) (Kind.shifts 1 1 (.maass s.im)) 1 (sign (.maass s.im) 1 η) Λ := by
  obtain ⟨M, χ, g, b, e, η, hS⟩ := hE _ _ _ _ _ (isEigenform h)
  obtain ⟨hM, -⟩ := hS.character
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  have he : e = 1 := by
    have hle := hS.normal.parity.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
    · exfalso
      have hp := hS.parity
      rw [refl_onH h, h0, pow_zero, one_smul] at hp
      exact (isEigenform h).ne (self_eq_neg.1 hp.symm)
    · exact h1
  subst he
  exact ⟨χ, g, b, η, hS.normal, fun p hp => (hS.eigenvalues p hp fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)).symm,
    by simpa using hS.completion⟩

/-! ## 2. Ramanujan's bound -/

/-- **Ramanujan's bound for every wave of the billiard**, on constantterm/gln's theorem. -/
theorem ramanujan_of_gln (hE : EigenformSource) (hC : MaassCoefficients) : RamanujanPetersson := by
  intro ψ s lam h p hp
  obtain ⟨χ, g, b, η, hN, hb, -⟩ := exists_newform hE h
  have h2 := (hC _ _ _ _ _ _ _ hN).bound p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hd : p.divisors.card = 2 := by rw [hp.divisors, Finset.card_pair hp.one_lt.ne]
  rw [hb p hp, hd, unit, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.2 hp0)] at h2
  have h3 : |(lam p).re| ≤ 2 * √(p : ℝ) := (Complex.abs_re_le_norm _).trans (by exact_mod_cast h2)
  calc (lam p).re ^ 2 = |(lam p).re| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * √(p : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = 4 * p := by rw [mul_pow, Real.sq_sqrt hp0.le]; norm_num

/-! ## 3. Their completed `L`-function is the tree's -/

/-- The Euler factor from the roots of `X² − tX + 1`: `∏ (1 − αx) = 1 − tx + x²`. -/
theorem prod_roots (t x : ℂ) : (((two t 1).filter (· ≠ 0)).map fun z => 1 - z * x).prod = 1 - t * x + x ^ 2 := by
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α ^ 2 - t * α + 1 = 0 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) two_pos
    exact ⟨(t + r) / 2, by linear_combination hr / 4⟩
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have hβ0 : t - α ≠ 0 := fun h0 => by
    have : α * (t - α) = 1 := by linear_combination -hα
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hr : two t 1 = {α, t - α} := by
    have hf : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C 1 : Polynomial ℂ) =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (t - α)) := by
      have h1 : (1 : ℂ) = α * (t - α) := by linear_combination hα
      conv_lhs => rw [h1]
      simp only [Polynomial.C_mul, Polynomial.C_sub]
      ring
    rw [two, hf, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [hr, Multiset.filter_eq_self.2 (by simp [hα0, hβ0])]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination x ^ 2 * (-hα)

/-- The Gamma factors of an odd form: `Γ_ℝ(u + 1 + it) Γ_ℝ(u + 1 − it)`. -/
theorem shifts_prod (t : ℝ) (u : ℂ) : ((Kind.shifts 1 1 (.maass t)).map fun m => Gammaℝ (u + m)).prod =
    Gammaℝ (u + 1 + t * I) * Gammaℝ (u + 1 - t * I) := by
  simp only [Kind.shifts, Multiset.map_map, Function.comp_def]
  rw [show Multiset.range (1 + 1) = {1, 0} by decide]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  rw [mul_comm]
  congr 2 <;> · push_cast; ring

/-- The archimedean side: `(2π)^{−(u+1)} 2^u Γ Γ = ½ Γ_ℝ Γ_ℝ`. -/
theorem gamma_match (ν u : ℂ) : ((2 * π : ℝ) : ℂ) ^ (-(u + 1)) * besselMellin ν (u + 1) =
    1 / 2 * (Gammaℝ (u + 1 + ν) * Gammaℝ (u + 1 - ν)) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : ((2 * π : ℝ) : ℂ) ^ (-(u + 1)) = (2 : ℂ) ^ (-(u + 1)) * (π : ℂ) ^ (-(u + 1)) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
    norm_num
  have h2 : (2 : ℂ) ^ (-(u + 1)) * (2 : ℂ) ^ (u + 1 - 1) = 1 / 2 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, show -(u + 1) + (u + 1 - 1) = -1 by ring, Complex.cpow_neg_one]
    norm_num
  have h3 : (π : ℂ) ^ (-(u + 1 + ν) / 2) * (π : ℂ) ^ (-(u + 1 - ν) / 2) = (π : ℂ) ^ (-(u + 1)) := by
    rw [← Complex.cpow_add _ _ hpi]; congr 1; ring
  rw [h1, besselMellin, Gammaℝ_def, Gammaℝ_def, ← h3]
  linear_combination (π : ℂ) ^ (-(u + 1 + ν) / 2) * (π : ℂ) ^ (-(u + 1 - ν) / 2) * Gamma ((u + 1 + ν) / 2) *
    Gamma ((u + 1 - ν) / 2) * h2

/-- **Their completed `L`-function of a wave is the tree's Mellin transform up to a constant.** For a Hecke wave `ψ` and any `Λ` that is
complete in their sense for eigenvalues `b p = λ_p/√p` at level one, odd, with spectral parameter `Im s`: there is `C ≠ 0` with
`∫₀^∞ ∂ₓψ(iy) y^{u+½−1} dy = C Λ(u)` for every `u`. -/
theorem completed_eq (h : HeckeWave ψ s lam) {χ : DirichletCharacter ℂ 1} {b : ℕ → ℂ} {ε : ℂ} {Λ : ℂ → ℂ}
    (hb : ∀ p : ℕ, p.Prime → b p = unit lam p)
    (hΛ : Complete (roots χ b) (Kind.shifts 1 1 (.maass s.im)) 1 ε Λ) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ u : ℂ, mellin (gx ψ) (u + 1 / 2) = C * Λ u := by
  obtain ⟨C₁, a, hC1, -, -, -, hap, -, heul, hmel⟩ := h.euler_one
  obtain ⟨-, -, -, -, -, -, -, -, -, hent, -⟩ := h.lambda
  obtain ⟨hd, -, hprod⟩ := hΛ
  have hs : s - 1 / 2 = (s.im : ℂ) * I := by
    apply Complex.ext <;> simp [h.half]
  refine ⟨2 * π * I * C₁, by simp [hC1, Real.pi_ne_zero], ?_⟩
  have hF : Differentiable ℂ fun u : ℂ => mellin (gx ψ) (u + 1 / 2) := fun u => by
    have h0 : DifferentiableAt ℂ (mellin (gx ψ) ∘ fun u : ℂ => u + 1 / 2) u := (hent (u + 1 / 2)).comp u (by fun_prop)
    exact h0
  have hG : Differentiable ℂ fun u : ℂ => 2 * π * I * C₁ * Λ u := (differentiable_const _).mul hd
  -- equality on `Re u > 2`
  have key : ∀ u : ℂ, 2 < u.re → mellin (gx ψ) (u + 1 / 2) = 2 * π * I * C₁ * Λ u := by
    intro u hu
    have h1 := hprod u hu
    have h2 := heul u (by linarith)
    have hfac : ∀ p : Nat.Primes, ((roots χ b p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-u)).prod⁻¹ =
        (1 - a p * ((p : ℕ) : ℂ) ^ (-u) + (((p : ℕ) : ℂ) ^ (-u)) ^ 2)⁻¹ := fun p => by
      rw [roots, Subsingleton.elim (((p : ℕ) : ℕ) : ZMod 1) 1, map_one, prod_roots, hb p p.2, hap p p.2, unit]
    simp only [hfac] at h1
    have hL := h1.unique h2
    rw [shifts_prod, Nat.cast_one, Complex.one_cpow, one_mul] at hL
    have hre : ∀ x : ℝ, 0 < (u + 1 + (x : ℂ) * I).re := fun x => by simp; linarith
    have hg1 : Gammaℝ (u + 1 + s.im * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (hre _)
    have hg2 : Gammaℝ (u + 1 - s.im * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by
      have := hre (-s.im)
      simpa [sub_eq_add_neg] using this)
    have hm := hmel (u + 1 / 2) (by simp; linarith)
    rw [show u + 1 / 2 + 1 / 2 = u + 1 by ring, show u + 1 / 2 - 1 / 2 = u by ring, ← hL] at hm
    rw [hm, show 4 * (π : ℂ) * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(u + 1)) * besselMellin (s - 1 / 2) (u + 1) =
      4 * π * I * C₁ * (((2 * π : ℝ) : ℂ) ^ (-(u + 1)) * besselMellin (s - 1 / 2) (u + 1)) by ring, gamma_match, hs]
    generalize Gammaℝ (u + 1 + s.im * I) = A at hg1 ⊢
    generalize Gammaℝ (u + 1 - s.im * I) = B at hg2 ⊢
    have hc : A * B * (Λ u / (A * B)) = Λ u := mul_div_cancel₀ _ (mul_ne_zero hg1 hg2)
    linear_combination 2 * π * I * C₁ * hc
  have hev : (fun u : ℂ => mellin (gx ψ) (u + 1 / 2)) =ᶠ[𝓝 (3 : ℂ)] fun u => 2 * π * I * C₁ * Λ u := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with u hu using key u hu
  exact fun u => congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => hF.analyticAt x) (fun x _ => hG.analyticAt x) hev) u

/-! ## 4. The zeros -/

/-- **Every zero of every wave's completed `L`-function is on its centre line**, on constantterm/gln's theorem. -/
theorem zeros_of_gln (hE : EigenformSource) (h : HeckeWave ψ s lam) {w : ℂ} (hw : mellin (gx ψ) w = 0) : w.re = 1 := by
  obtain ⟨χ, g, b, η, -, hb, Λ, hz, hΛ⟩ := exists_newform hE h
  obtain ⟨C, hC, heq⟩ := completed_eq h hb hΛ
  have h0 := heq (w - 1 / 2)
  rw [sub_add_cancel, hw] at h0
  have := hz _ ((mul_eq_zero.1 h0.symm).resolve_left hC)
  simp at this
  linarith

/-- **`WaveZerosOnLine`**, on constantterm/gln's theorem. -/
theorem waveZerosOnLine_of_gln (hE : EigenformSource) : WaveZerosOnLine :=
  fun _ _ _ h _ _ _ hw => zeros_of_gln hE h hw

end RH.GLnWaves
