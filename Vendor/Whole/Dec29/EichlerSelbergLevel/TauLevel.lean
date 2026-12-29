import Vendor.Whole.Dec29.EichlerSelbergLevel.WeightsLevel
import Vendor.Whole.Dec29.EichlerSelbergLevel.EichlerIntLevel
import Vendor.Whole.Dec29.EichlerSelberg.PeriodDataDelta

/-!
# Eichler–Selberg for `τ` at every level `n`

`PeriodDataN n` is `RH.EichlerSelberg.PeriodData` with the Hecke relation at `n`: `F|T^∞_n = τ(n) F`. As in
`RH.EichlerSelberg.eichlerSelberg12_of_periodData`, (A) at level `n` (`heckeA_poly_level`) makes the period polynomial of
`Δ` and its real and imaginary parts eigenvectors of `T̃_n` with eigenvalue `24τ(n)`; with `1 − X¹⁰` (`hk_eisP_level`,
eigenvalue `24σ₁₁(n)`) they span `W₁₀` (`finrank_W10 = 3`), so `tr(T̃_n | W₁₀) = 48τ(n) + 24σ₁₁(n)`; against
`trace_W_level`:

**`tau_level`**: `τ(n) = −½ Σ_{t² < 4n} h₁₀(t, n) H(4n − t²) − ½ λ₁₁(n) + [□]·11n⁵/12` for every `n ≥ 1`, with
`λ₁₁(n) = Σ_{d ∣ n} min(d, n/d)¹¹` and `[□] = 1` if `n` is a square (the scalar matrices `t² = 4n`, absent from the class
sum since the tree's `hurwitz12 0 = 0`; classically `H(0) = −1/12`).

`periodDataΔN` supplies the data for `Δ` at every `n` (`gsumN_eichlerΔ`), so the theorem holds with no hypothesis;
at a prime it is `RH.WeilES.EichlerSelberg12` (`eichlerSelbergN_prime`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelbergLevel

open RH.EichlerSelberg Polynomial LinearMap

/-- **The analytic input at level `n`**: Eichler–Shimura for `Δ` with the Hecke relation at `n`. -/
structure PeriodDataN (n : ℕ) where
  F : ℂ → ℂ
  P : degreeLT ℂ (10 + 1)
  periodic : ∀ u, F (u + 1) = F u
  period : ∀ u : ℂ, 0 < u.im → F u - slashF 10 S F u = (P : ℂ[X]).eval u
  hecke : ∀ u : ℂ, 0 < u.im → GsumN 10 n F u = ((RH.Rank16Holonomy.tau n : ℤ) : ℂ) * F u
  odd_real : ∀ k, Odd k → ((P : ℂ[X]).coeff k).im = 0
  even_imag : ∀ k, Even k → ((P : ℂ[X]).coeff k).re = 0
  coeff_one : (P : ℂ[X]).coeff 1 ≠ 0
  coeff_two : (P : ℂ[X]).coeff 2 ≠ 0

/-- **The trace of `T̃_n` on `W₁₀` from the period data**: `48 τ(n) + 24 σ₁₁(n)`. -/
theorem trace_W10_of_periodDataN {n : ℕ} (hn : 0 < n) (D : PeriodDataN n) :
    LinearMap.trace ℂ (Asub 10 ⊓ Bsub 10 : Submodule ℂ (degreeLT ℂ (10 + 1)))
      ((hk 10 n Tt).restrict (mapsTo_inf (maps_A_B 10 (by exact_mod_cast hn.ne') (by decide) (by exact_mod_cast hn))
        (maps_B_A 10 (by exact_mod_cast hn.ne') (by decide) (by exact_mod_cast hn)))) =
      2 * (24 * ((RH.Rank16Holonomy.tau n : ℤ) : ℂ)) + 24 * sigmaC 10 n := by
  set τ : ℂ := ((RH.Rank16Holonomy.tau n : ℤ) : ℂ) with hτ
  have hw : Even 10 := by decide
  have hp0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hTt : FinAt n Tt := (finite_inBox n).subset fun M hM => bound_Tt hp0 M hM.1 hM.2
  set c : ℂ := 24 * τ with hc
  have hcre : c = ((24 * (RH.Rank16Holonomy.tau n : ℝ) : ℝ) : ℂ) := by rw [hc, hτ]; push_cast; ring
  have hPeig : hk 10 n Tt D.P = c • D.P := by
    apply Subtype.ext; apply eq_of_eval_upper; intro z hz
    rw [heckeA_poly_level 10 hw hn D.periodic D.P D.period hz, D.hecke z hz, D.hecke _ (im_neg_inv_pos hz)]
    simp only [Submodule.coe_smul, eval_smul, smul_eq_mul]
    rw [← D.period z hz, slashF_S, hc]; ring
  set L : degreeLT ℂ (10 + 1) →ₗ[ℂ] degreeLT ℂ (10 + 1) :=
    hk 10 n Tt + ((-(24 * (RH.Rank16Holonomy.tau n : ℝ)) : ℝ) : ℂ) • LinearMap.id with hLdef
  have hLreal : ∀ Q : degreeLT ℂ (10 + 1), IsRealPoly (Q : ℂ[X]) → IsRealPoly (L Q : ℂ[X]) :=
    real_id_add _ (fun Q hQ => hk_real 10 hTt Q hQ) _ (real_smul (-(24 * (RH.Rank16Holonomy.tau n : ℝ))) _ real_id)
  have hL0 : L D.P = 0 := by
    rw [hLdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hPeig, hcre, ← add_smul]
    simp
  obtain ⟨hB0, hA0⟩ := real_split L hLreal D.P hL0
  have eig : ∀ Q : degreeLT ℂ (10 + 1), L Q = 0 → hk 10 n Tt Q = c • Q := by
    intro Q hQ
    rw [hLdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
      ← neg_smul] at hQ
    rw [hQ, hcre]; congr 1; push_cast; ring
  have hBe := eig _ hB0
  have hAe := eig _ hA0
  have hEe : hk 10 n Tt (eisP 10) = (24 * sigmaC 10 n) • eisP 10 := hk_eisP_level 10 hw hn
  have hPW := period_mem_W 10 hw D.periodic D.P D.period
  have hEW : eisP 10 ∈ Asub 10 ⊓ Bsub 10 :=
    period_mem_W 10 hw (F := fun _ => 1) (fun _ => rfl) (eisP 10) (fun u _ => by simp [eisP, slashF_S])
  obtain ⟨hBW, hAW⟩ := mem_W_parts _ hPW
  set v : Fin 3 → degreeLT ℂ (10 + 1) := ![imV D.P, reV D.P, eisP 10] with hv
  set ev : Fin 3 → ℂ := ![c, c, 24 * sigmaC 10 n] with hev
  have he : ∀ i, hk 10 n Tt (v i) = ev i • v i := by
    intro i; fin_cases i
    · exact hAe
    · exact hBe
    · exact hEe
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hk' : ∀ k, (g 0) * ((imV D.P : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k +
        (g 1) * ((reV D.P : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k +
        (g 2) * ((eisP 10 : degreeLT ℂ (10 + 1)) : ℂ[X]).coeff k = 0 := by
      intro k
      have := congrArg (fun R : degreeLT ℂ (10 + 1) => (R : ℂ[X]).coeff k) hg
      simpa [Fin.sum_univ_three, hv] using this
    have h1 := hk' 1
    have h2 := hk' 2
    have h0 := hk' 0
    rw [coeff_imV, coeff_reV, eisP_coeff, D.odd_real 1 (by decide)] at h1
    rw [coeff_imV, coeff_reV, eisP_coeff, D.even_imag 2 (by decide)] at h2
    rw [coeff_imV, coeff_reV, eisP_coeff, D.even_imag 0 (by decide)] at h0
    have hre1 : ((D.P : ℂ[X]).coeff 1).re ≠ 0 := by
      intro h; apply D.coeff_one; exact Complex.ext h (D.odd_real 1 (by decide))
    have him2 : ((D.P : ℂ[X]).coeff 2).im ≠ 0 := by
      intro h; apply D.coeff_two; exact Complex.ext (D.even_imag 2 (by decide)) h
    simp at h1 h2
    have hg1 : g 1 = 0 := by
      rcases h1 with h | h
      · exact h
      · exact absurd h hre1
    have hg0 : g 0 = 0 := by
      rcases h2 with h | h
      · exact h
      · exact absurd h him2
    simp [hg0, hg1] at h0
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact h0
  have hle : Submodule.span ℂ (Set.range v) ≤ Asub 10 ⊓ Bsub 10 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hAW
    · exact hBW
    · exact hEW
  have hspan : Submodule.span ℂ (Set.range v) = Asub 10 ⊓ Bsub 10 := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, finrank_W10]; simp
  rw [← trace_restrict_congr (hk 10 n Tt) _ _ hspan (RH.EichlerNew.mapsTo_span (hk 10 n Tt) v ev he),
    RH.EichlerNew.trace_restrict_span (hk 10 n Tt) v hli ev he]
  simp only [Fin.sum_univ_three, hev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Eichler–Selberg for `τ` at level `n`, from the period data**:
`τ(n) = −½ Σ_{t² < 4n} h₁₀(t, n) H(4n − t²) − ½ λ₁₁(n) + [□]·11n⁵/12`. -/
theorem tau_level_of_periodDataN {n : ℕ} (hn : 0 < n) (D : PeriodDataN n) :
    ((RH.Rank16Holonomy.tau n : ℤ) : ℚ) =
      -(1 / 2) * RH.WeilES.weightedClassSum n 10 - (1 / 2) * lamQ 11 n + sqInd n * 11 * (n : ℚ) ^ 5 / 12 := by
  have h := trace_W10_of_periodDataN hn D
  rw [trace_W_level 10 (by decide) (by decide) hn] at h
  have hsq : sqC 10 n = _ := sqC_eq 5 hn
  rw [sigmaC_eq, hypC_eq, hsq] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast at h ⊢
  linear_combination -h / 48

/-- **Eichler–Shimura for `Δ` at level `n`**: the period data at every `n ≥ 1`. -/
def periodDataΔN {n : ℕ} (hn : 0 < n) : PeriodDataN n where
  F := eichlerΔ
  P := periodPolyΔ
  periodic := eichlerΔ_periodic
  period := fun _ hu => period_eq_on_upper hu
  hecke := fun _ hu => by rw [gsumN_eichlerΔ hn hu, aΔ_eq_tau hn]
  odd_real := coeff_odd_im
  even_imag := coeff_even_re
  coeff_one := coeff_one_ne
  coeff_two := coeff_two_ne

/-- **Eichler–Selberg for `τ` at every level `n ≥ 1`**, with no hypothesis:
`τ(n) = −½ Σ_{t² < 4n} h₁₀(t, n) H(4n − t²) − ½ Σ_{d ∣ n} min(d, n/d)¹¹ + [□]·11n⁵/12`. -/
theorem tau_level {n : ℕ} (hn : 0 < n) :
    ((RH.Rank16Holonomy.tau n : ℤ) : ℚ) =
      -(1 / 2) * RH.WeilES.weightedClassSum n 10 - (1 / 2) * lamQ 11 n + sqInd n * 11 * (n : ℚ) ^ 5 / 12 :=
  tau_level_of_periodDataN hn (periodDataΔN hn)

/-- `RH.WeilES.EichlerSelberg12` with the square term: the trace formula for `T_n` on `S₁₂` at every `n`. -/
def EichlerSelbergN (n : ℕ) : Prop :=
  (RH.Rank16Holonomy.tau n : ℚ) = -(1 / 2) * ((RH.LefschetzTau.hasseRange n).map fun t =>
      (RH.LefschetzTau.symTrace 10 t n : ℚ) * RH.WeilES.hurwitzH (4 * n - t ^ 2).toNat).sum
    - (1 / 2) * ∑ d ∈ n.divisors, ((min d (n / d) : ℕ) : ℚ) ^ 11 + sqInd n * 11 * (n : ℚ) ^ 5 / 12

/-- **`EichlerSelbergN n` at every `n ≥ 1`.** -/
theorem eichlerSelbergN {n : ℕ} (hn : 0 < n) : EichlerSelbergN n := by
  have h := tau_level hn
  unfold EichlerSelbergN
  unfold RH.WeilES.weightedClassSum lamQ at h
  exact h

/-- At a prime, `EichlerSelbergN p` is `RH.WeilES.EichlerSelberg12 p` (a prime is not a square). -/
theorem eichlerSelbergN_prime {p : ℕ} (hp : p.Prime) : EichlerSelbergN p ↔ RH.WeilES.EichlerSelberg12 p := by
  have hsq : sqInd p = 0 := by
    unfold sqInd
    rw [if_neg]
    rintro ⟨r, hr⟩
    rcases Nat.prime_mul_iff.1 (hr ▸ hp) with ⟨-, h1⟩ | ⟨-, h1⟩ <;> (subst h1; simp at hr; exact hp.ne_one hr)
  unfold EichlerSelbergN RH.WeilES.EichlerSelberg12
  rw [hsq]
  simp

end RH.EichlerSelbergLevel
