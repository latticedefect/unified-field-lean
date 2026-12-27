import Vendor.Whole.Dec27.SyntheticRR.ArtinBridge

/-!
# The F series of every Dirichlet character, odd ones included, and the χ-block (2026-12-27)

Tom, 2026-12-27: "why not join it", on the odd characters left out of `DirichletF`.

For an odd character the even Hurwitz kernel sums to zero against `χ` and the odd one carries `L`: Mathlib's
`hurwitzOddFEPair a` is the strong FE pair `(oddKernel a, sinKernel a)` of weight `3/2`, with
`oddKernel a x = Σ_n (n + a) e^{−π (n + a)² x}`, and `Λ(s, χ) = N^{−s} Σ_j χ(j) Λ_{j/N}((s + 1)/2)/2` (`completedLFunction_def_odd`).
A strong pair needs no modification at `0` or `∞`, so

* `thetaChiOdd χ t = Σ_j χ(j) θ'_{j/N}(t) = (1/N) Σ_{n ∈ ℤ} χ(n) n e^{−π n² t/N²}`;
* **the odd F series** `FchiOdd χ t = e^{3t/2} θ'_χ(e^{2t})`, and **`Λ(s, χ) = N^{−s} ∫ F_χ(t) e^{(s − ½) t} dt` at every `s`**
  (`completedLFunction_eq_integral_odd`): the same transform as the even case, the extra `e^{t}` being the weight
  `n` of the odd theta series.

Each kernel sums to `0` against a character of the other parity (`thetaChi_odd`, `thetaChiOdd_even`), so one series serves
every character: **`Fser χ = Fchi χ + FchiOdd χ`** has `Λ(s, χ) = N^{−s} ∫ Fser χ(t) e^{(s − ½)t} dt` for every `χ ≠ 1` mod
`N > 1` (`completedLFunction_eq_integral_Fser`), the zeros of `L(χ, ½ + it)` are the real zeros of its transform
(`zero_iff_FhatSer`, through Mathlib's `gammaFactor`), the eigenvalues of χ's operator are those zeros
(`eigenvalue_iff_FhatSer`), and so are the eigenvalues of the χ-block of OpenAI's Artin operator of `ℚ(ζ_N)`
(**`chiBlock_F_series_all_sac`**).
-/

open Complex MeasureTheory Set Filter Topology HurwitzZeta

namespace RH.SyntheticRR.DirichletF

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- The odd theta series of `χ`: `Σ_j χ(j) θ'_{j/N}(t)`, with `θ'_a(t) = Σ_n (n + a) e^{−π (n + a)² t}`. -/
noncomputable def thetaChiOdd (t : ℝ) : ℂ := ∑ j : ZMod N, χ j * (oddKernel (ZMod.toAddCircle j) t : ℂ)

/-- **The odd F series**: `F_χ(t) = e^{3t/2} θ'_χ(e^{2t})`. -/
noncomputable def FchiOdd (t : ℝ) : ℂ := (Real.exp (3 * t / 2) : ℂ) * thetaChiOdd χ (Real.exp (2 * t))

/-- **The completed `L`-function of an odd `χ` is the Mellin transform of `θ'_χ` at `(s + 1)/2`**, at every `s`. -/
theorem completedLFunction_eq_mellin_odd (hodd : χ.Odd) (s : ℂ) :
    DirichletCharacter.completedLFunction χ s =
      (N : ℂ) ^ (-s) * (mellin (thetaChiOdd χ) ((s + 1) / 2) / 2) := by
  rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_def_odd hodd.to_fun]
  congr 1
  have hconv : ∀ j : ZMod N, MellinConvergent (hurwitzOddFEPair (ZMod.toAddCircle j)).f ((s + 1) / 2) :=
    fun j => ((isStrong_hurwitzOddFEPair _).hasMellin _).1
  have hΛ : ∀ j : ZMod N, (hurwitzOddFEPair (ZMod.toAddCircle j)).Λ ((s + 1) / 2) =
      mellin (hurwitzOddFEPair (ZMod.toAddCircle j)).f ((s + 1) / 2) :=
    fun j => ((isStrong_hurwitzOddFEPair _).hasMellin _).2.symm
  simp only [completedHurwitzZetaOdd, hΛ, mul_div_assoc', ← Finset.sum_div]
  congr 1
  unfold mellin
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ fun j _ => (hconv j).const_mul (χ j)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul, thetaChiOdd, Finset.mul_sum, hurwitzOddFEPair_f, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`Λ(s, χ) = N^{−s} ∫ F_χ(t) e^{(s − ½) t} dt`** for every `s ∈ ℂ` and odd `χ`: the odd F series. -/
theorem completedLFunction_eq_integral_odd (hodd : χ.Odd) (s : ℂ) :
    DirichletCharacter.completedLFunction χ s =
      (N : ℂ) ^ (-s) * ∫ t : ℝ, FchiOdd χ t * Complex.exp ((s - 1 / 2) * t) := by
  rw [completedLFunction_eq_mellin_odd χ hodd, mellin_eq_connes]
  congr 1
  rw [← integral_div]
  congr 1
  funext y
  unfold FchiOdd
  have he : (Real.exp (3 * y / 2) : ℂ) * Complex.exp ((s - 1 / 2) * y) = Complex.exp (2 * ((s + 1) / 2) * y) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [show (Real.exp (3 * y / 2) : ℂ) * thetaChiOdd χ (Real.exp (2 * y)) * Complex.exp ((s - 1 / 2) * y) =
      ((Real.exp (3 * y / 2) : ℂ) * Complex.exp ((s - 1 / 2) * y)) * thetaChiOdd χ (Real.exp (2 * y)) by ring, he]
  ring

/-- The even theta series of an odd character vanishes. -/
theorem thetaChi_odd (hodd : χ.Odd) (t : ℝ) : thetaChi χ t = 0 := by
  unfold thetaChi
  refine (hodd.to_fun.mul_even fun j => ?_).sum_eq_zero
  rw [map_neg, evenKernel_neg]

/-- The odd theta series of an even character vanishes. -/
theorem thetaChiOdd_even (heven : χ.Even) (t : ℝ) : thetaChiOdd χ t = 0 := by
  unfold thetaChiOdd
  refine (heven.to_fun.mul_odd fun j => ?_).sum_eq_zero
  rw [map_neg, oddKernel_neg, Complex.ofReal_neg]

/-- **The F series of `χ`, either parity**: `e^{t/2} θ_χ(e^{2t}) + e^{3t/2} θ'_χ(e^{2t})`, one of the two terms zero. -/
noncomputable def Fser (t : ℝ) : ℂ := Fchi χ t + FchiOdd χ t

theorem Fser_even (heven : χ.Even) : Fser χ = Fchi χ := by
  funext t
  simp [Fser, FchiOdd, thetaChiOdd_even χ heven]

theorem Fser_odd (hodd : χ.Odd) : Fser χ = FchiOdd χ := by
  funext t
  simp [Fser, Fchi, thetaChi_odd χ hodd]

/-- **`Λ(s, χ) = N^{−s} ∫ F_χ(t) e^{(s − ½)t} dt` for every Dirichlet character `χ ≠ 1` mod `N > 1`**, at every `s`. -/
theorem completedLFunction_eq_integral_Fser (hN : 1 < N) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.completedLFunction χ s =
      (N : ℂ) ^ (-s) * ∫ t : ℝ, Fser χ t * Complex.exp ((s - 1 / 2) * t) := by
  rcases χ.even_or_odd with heven | hodd
  · rw [Fser_even χ heven]; exact completedLFunction_eq_integral χ hN hχ heven s
  · rw [Fser_odd χ hodd]; exact completedLFunction_eq_integral_odd χ hodd s

/-- The transform of the F series on the line. -/
noncomputable def FhatSer (z : ℂ) : ℂ := ∫ t : ℝ, Fser χ t * Complex.exp (z * Complex.I * t)

/-- **`L(χ, ½ + iz) = N^{−½−iz} F̂_χ(z)/γ_χ(½ + iz)`**, with Mathlib's `gammaFactor`. -/
theorem LFunction_line_eq_Fser (hN : 1 < N) (hχ : χ ≠ 1) (z : ℂ) :
    DirichletCharacter.LFunction χ (1 / 2 + z * Complex.I) =
      (N : ℂ) ^ (-(1 / 2 + z * Complex.I)) * FhatSer χ z /
        DirichletCharacter.gammaFactor χ (1 / 2 + z * Complex.I) := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inr (by omega)),
    completedLFunction_eq_integral_Fser χ hN hχ]
  unfold FhatSer
  congr 3
  funext t
  congr 2
  ring

theorem gammaFactor_ne_zero {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hodd.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

/-- **The zeros of `L(χ, ½ + it)` are the real zeros of `F̂_χ`**, for every `χ ≠ 1` mod `N > 1`. -/
theorem zero_iff_FhatSer (hN : 1 < N) (hχ : χ ≠ 1) (t : ℝ) :
    DirichletCharacter.LFunction χ (1 / 2 + (t : ℂ) * Complex.I) = 0 ↔ FhatSer χ t = 0 := by
  rw [LFunction_line_eq_Fser χ hN hχ]
  have hG := gammaFactor_ne_zero χ (s := 1 / 2 + (t : ℂ) * Complex.I) (by simp)
  rw [div_eq_zero_iff, mul_eq_zero, or_iff_left hG]
  simp [cpow_ne_zero_nat]

/-- **The eigenvalues of the Hilbert–Pólya operator of `χ` are the real zeros of `F̂_χ`**, for every `χ ≠ 1`. -/
theorem eigenvalue_iff_FhatSer (hN : 1 < N) (hχ : χ ≠ 1) (t : ℝ) :
    Generic.GIsEigenvalue (ordChi χ) t ↔ FhatSer χ t = 0 := by
  rw [Generic.gIsEigenvalue_iff, ← zero_iff_FhatSer χ hN hχ]
  constructor
  · rintro ⟨s, rfl⟩
    rw [← zerosChi_line χ s]
    exact s.2.1
  · intro h
    exact ⟨⟨_, h, by simp, by norm_num⟩, by simp [ordChi]⟩

end RH.SyntheticRR.DirichletF

namespace RH.SyntheticRR.ArtinBridge

open RH.OpenAIERH.Join (Kc)
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

variable (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)

/-- **Outright, every Dirichlet character `χ ≠ 1` mod `N > 1`**: the eigenvalues of the χ-block of OpenAI's Artin operator
of `ℚ(ζ_N)` are the real zeros of the transform of χ's F series. -/
theorem chiBlock_F_series_all_sac (hN : 1 < N) (hχ : χ ≠ 1)
    (M : ∀ ψ : Spectral.Character (Kc N), Spectral.Model ψ) (t : ℝ) :
    Generic.GIsEigenvalue (fun x : chiBlock N χ M => artinOrd M x.1) t ↔
      RH.SyntheticRR.DirichletF.FhatSer χ t = 0 := by
  obtain ⟨-, -, heig⟩ := chiBlock_eq_chi_operator_sac N χ hχ M
  rw [heig, RH.SyntheticRR.DirichletF.eigenvalue_iff_FhatSer χ hN hχ]

end RH.SyntheticRR.ArtinBridge
