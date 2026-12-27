import Mathlib

/-!
# Laugesen's F series for a Dirichlet character (2026-12-27)

Tom, 2026-12-27: "and with artin do we have the F series now", "so both they should meet".

Laugesen's kernel for `ζ` is Pólya's series `F(x) = 4 Φ(2x)`, from Jacobi's theta function, with `Ξ(z) = ∫ Φ(t) e^{izt}`
(`RH.ZetaDirac.ell_eig`). For an even Dirichlet character `χ ≠ 1` mod `N` the same construction runs on the theta series of
`χ`, and with no pole to clear it is simpler:

* `thetaChi χ t = Σ_{j mod N} χ(j) θ_{j/N}(t) = Σ_{n ∈ ℤ} χ(n) e^{−π n² t / N²}`, from Mathlib's Hurwitz kernels `evenKernel`;
* **the F series** `Fchi χ t = e^{t/2} θ_χ(e^{2t}) = e^{t/2} Σ_n χ(n) e^{−π n² e^{2t}/N²}`;
* **`completedLFunction_eq_integral`**: `Λ(s, χ) = N^{−s} ∫ F_χ(t) e^{(s − ½) t} dt` for **every** `s ∈ ℂ`, Mathlib's completed
  Dirichlet `L`-function, with Connes's transform `∫ g(t) e^{(s − ½)t}`, the one OpenAI's `laplace` and the tree's
  `ConnesRZ.mellinHat` use. On the line, `Λ(½ + iz, χ) = N^{−½−iz} ∫ F_χ(t) e^{izt} dt`: `F_χ` is to `L(s, χ)` what
  Pólya's `Φ` is to `ζ`.

The proof: Mathlib's `completedLFunction₀` is the Mellin transform of the modified kernels of its strong FE pairs
(`IsStrongFEPair.hasMellin`, valid at every `s`), the modifications are `χ(0)` and `Σ χ(j)` times fixed functions, both `0`
for `χ ≠ 1` (`chi_zero`, `MulChar.sum_eq_zero_of_ne_one`), and `t = e^{2y}` turns Mellin into Connes's transform
(`mellin_eq_connes`).
-/

open Complex MeasureTheory Set Filter Topology HurwitzZeta

namespace RH.SyntheticRR.DirichletF

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- The theta series of `χ`: `Σ_j χ(j) θ_{j/N}(t)`. -/
noncomputable def thetaChi (t : ℝ) : ℂ := ∑ j : ZMod N, χ j * (evenKernel (ZMod.toAddCircle j) t : ℂ)

/-- **Laugesen's F series for `χ`**: `F_χ(t) = e^{t/2} θ_χ(e^{2t})`. -/
noncomputable def Fchi (t : ℝ) : ℂ := (Real.exp (t / 2) : ℂ) * thetaChi χ (Real.exp (2 * t))

/-- `χ(0) = 0` for `N > 1`. -/
theorem chi_zero (hN : 1 < N) : χ 0 = 0 := by
  haveI : Fact (1 < N) := ⟨hN⟩
  exact MulChar.map_nonunit χ not_isUnit_zero

/-- **Mellin to Connes**: `∫_{t>0} t^{w−1} g(t) dt = 2 ∫ e^{2 w y} g(e^{2y}) dy`. -/
theorem mellin_eq_connes (g : ℝ → ℂ) (w : ℂ) :
    mellin g w = ∫ y : ℝ, (2 : ℂ) * Complex.exp (2 * w * y) * g (Real.exp (2 * y)) := by
  have himg : (fun y : ℝ => Real.exp (2 * y)) '' univ = Ioi 0 := by
    ext t
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨y, rfl⟩; exact Real.exp_pos _
    · intro ht; exact ⟨Real.log t / 2, by rw [show 2 * (Real.log t / 2) = Real.log t by ring, Real.exp_log ht]⟩
  have hd : ∀ y ∈ (univ : Set ℝ), HasDerivWithinAt (fun y : ℝ => Real.exp (2 * y)) (2 * Real.exp (2 * y)) univ y := by
    intro y _
    have := ((hasDerivAt_id y).const_mul 2).exp
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (2 * y)) (2 * Real.exp (2 * y)) y := by
      convert this using 1 <;> simp [mul_comm]
    exact h2.hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ => Real.exp (2 * y)) univ := by
    intro a _ b _ h
    have := Real.exp_injective h
    linarith
  unfold mellin
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj, Measure.restrict_univ]
  congr 1
  funext y
  rw [abs_of_pos (by positivity), real_smul, smul_eq_mul]
  have hc : ((Real.exp (2 * y) : ℝ) : ℂ) ^ (w - 1) = Complex.exp (2 * y * (w - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← Complex.ofReal_log (Real.exp_pos _).le,
      Real.log_exp]
    push_cast
    ring_nf
  rw [hc]
  push_cast
  rw [show (2 : ℂ) * Complex.exp (2 * ↑y) * (Complex.exp (2 * ↑y * (w - 1)) * g (Real.exp (2 * y))) =
      2 * (Complex.exp (2 * ↑y) * Complex.exp (2 * ↑y * (w - 1))) * g (Real.exp (2 * y)) by ring,
    ← Complex.exp_add]
  congr 3
  ring

/-- The modified kernel of the strong pair, summed against `χ`, is `θ_χ` away from `t = 1`. -/
theorem sum_f_modif (hN : 1 < N) (hχ : χ ≠ 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    ∑ j : ZMod N, χ j * (hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif t = thetaChi χ t := by
  have h0 := chi_zero χ hN
  have hs : ∑ j : ZMod N, χ j = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  unfold thetaChi
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · -- `0 < t < 1`: the modification is `t^{−1/2}`, summed against `χ` to `0`
    have : ∀ j : ZMod N, (hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif t =
        (evenKernel (ZMod.toAddCircle j) t : ℂ) - ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      intro j
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (show t ∉ Ioi 1 from fun h => by
        simp at h; linarith), indicator_of_mem (show t ∈ Ioo 0 1 from ⟨ht, hlt⟩), zero_add]
      simp [hurwitzEvenFEPair]
    simp_rw [this, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul, sub_zero]
  · -- `t > 1`: the modification is `[j = 0]`, summed against `χ` to `χ(0) = 0`
    have : ∀ j : ZMod N, (hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif t =
        (evenKernel (ZMod.toAddCircle j) t : ℂ) - (if ZMod.toAddCircle j = 0 then 1 else 0 : ℂ) := by
      intro j
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (show t ∈ Ioi 1 from hgt),
        indicator_of_notMem (show t ∉ Ioo 0 1 from fun h => by linarith [h.2]), add_zero]
      simp [hurwitzEvenFEPair]
    simp_rw [this, mul_sub, Finset.sum_sub_distrib, ZMod.toAddCircle_eq_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, h0, sub_zero]

/-- **The completed `L`-function of an even `χ ≠ 1` is the Mellin transform of `θ_χ`**, at every `s`. -/
theorem completedLFunction_eq_mellin (hN : 1 < N) (hχ : χ ≠ 1) (heven : χ.Even) (s : ℂ) :
    DirichletCharacter.completedLFunction χ s = (N : ℂ) ^ (-s) * (mellin (thetaChi χ) (s / 2) / 2) := by
  have h0 := chi_zero χ hN
  have hs : ∑ j : ZMod N, χ j = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have hΦ : (χ : ZMod N → ℂ).Even := heven.to_fun
  rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_eq]
  simp only [h0, hs, mul_zero, zero_div, sub_zero]
  -- the odd part vanishes for an even `χ`
  have hodd : ∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s = 0 := by
    refine (hΦ.mul_odd fun j ↦ ?_).sum_eq_zero
    rw [map_neg, completedHurwitzZetaOdd_neg]
  rw [ZMod.completedLFunction₀, hodd, mul_zero, add_zero]
  congr 1
  -- each `Λ₀` is a Mellin transform, convergent at every point
  have hconv : ∀ j : ZMod N, MellinConvergent (hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif (s / 2) :=
    fun j => ((hurwitzEvenFEPair _).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
  have hsum : ∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s =
      mellin (fun t => ∑ j : ZMod N, χ j * (hurwitzEvenFEPair (ZMod.toAddCircle j)).f_modif t) (s / 2) / 2 := by
    simp only [completedHurwitzZetaEven₀, WeakFEPair.Λ₀, mul_div_assoc', ← Finset.sum_div]
    congr 1
    unfold mellin
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum _ fun j _ => (hconv j).const_mul (χ j)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  congr 1
  -- `θ_χ` and the summed modified kernels agree away from `t = 1`
  unfold mellin
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [compl_mem_ae_iff.mpr (Subsingleton.measure_zero (s := ({1} : Set ℝ)) (by simp) volume)]
    with t ht1 ht0
  rw [sum_f_modif χ hN hχ ht0 (by simpa using ht1)]

/-- **`Λ(s, χ) = N^{−s} ∫ F_χ(t) e^{(s − ½) t} dt`** for every `s ∈ ℂ`: Laugesen's F series for `χ`. -/
theorem completedLFunction_eq_integral (hN : 1 < N) (hχ : χ ≠ 1) (heven : χ.Even) (s : ℂ) :
    DirichletCharacter.completedLFunction χ s =
      (N : ℂ) ^ (-s) * ∫ t : ℝ, Fchi χ t * Complex.exp ((s - 1 / 2) * t) := by
  rw [completedLFunction_eq_mellin χ hN hχ heven, mellin_eq_connes]
  congr 1
  rw [← integral_div]
  congr 1
  funext y
  unfold Fchi
  have he : (Real.exp (y / 2) : ℂ) * Complex.exp ((s - 1 / 2) * y) = Complex.exp (2 * (s / 2) * y) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [show (Real.exp (y / 2) : ℂ) * thetaChi χ (Real.exp (2 * y)) * Complex.exp ((s - 1 / 2) * y) =
      ((Real.exp (y / 2) : ℂ) * Complex.exp ((s - 1 / 2) * y)) * thetaChi χ (Real.exp (2 * y)) by ring, he]
  ring

/-- **On the critical line**: `Λ(½ + iz, χ) = N^{−½−iz} ∫ F_χ(t) e^{izt} dt`. -/
theorem completedLFunction_line (hN : 1 < N) (hχ : χ ≠ 1) (heven : χ.Even) (z : ℂ) :
    DirichletCharacter.completedLFunction χ (1 / 2 + z * Complex.I) =
      (N : ℂ) ^ (-(1 / 2 + z * Complex.I)) * ∫ t : ℝ, Fchi χ t * Complex.exp (z * Complex.I * t) := by
  rw [completedLFunction_eq_integral χ hN hχ heven]
  congr 3
  funext t
  congr 2
  ring

end RH.SyntheticRR.DirichletF
