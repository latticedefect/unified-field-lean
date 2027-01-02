import Vendor.Whole.Jan02.LogSobolev.SpecialUnitarySobolev
import Vendor.Whole.Dec31.CurvatureGap.SlabFlips

/-!
# Log-Sobolev for one link of the lattice, one constant for every volume

Tom, 2027-01-02: "do both please". DeepMind's theorem (`SpecialUnitarySobolev.lean`, ported) is for Haar measure on `SU(N)`: the entropy of a positive
polynomial `p` of the matrix entries is at most `(1/N) ∫ Γ(p,p)/p`. Haar measure is the law of a link at `β = 0`. Here it is carried to the law of a link
of the lattice, its neighbours held.

* `ent ρ p`: the entropy of `p` for the weight `ρ`; `mean` is the tree's (`RH.SpectralWeight.mean`).
* **`logSobolev_of_ratio`**: if `ρ(u) ≤ K ρ(v)` for all `u`, `v`, the constant `1/N` becomes `K/N` (Holley and Stroock's argument).
* **`poincare_of_ratio`**: hence the spread of a polynomial `f` is at most `(2K/N)` times the mean of `Γ(f,f)`. At `K = 1` this is the gap `N/2` of the
  Laplacian that the curvature of the group gives, the `N/2` of `RH.CurvatureGap`.
* `slab_ratio`: a link of the slab is in at most six plaquettes, so its law has `K = c⁻⁶`, `c` the least weight of a plaquette.
* **`logSobolev_link`**, **`poincare_link`**: for Wilson's weight, every `β ≥ 0`, every number of steps and every side: constant `e^{12β}/N`.

What this does not say. It is one link with the others held, not the whole slab; for the whole slab the tree has Poincaré's inequality at `β < N²/40`
(`RH.CurvatureGap.poincare_every_box`) and no log-Sobolev inequality. `e^{12β}` grows with `β`, so nothing here is uniform at weak coupling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LogSobolev

open MeasureTheory StatementsV3 RH.SpectralWeight RH.HurwitzGauge PaperLib.Probability Function

variable {N k : ℕ}

/-- The entropy of `p` for the weight `ρ`. -/
def ent (ρ p : SUN N → ℝ) : ℝ :=
  mean (sunHaar N) ρ (fun u => p u * Real.log (p u)) - mean (sunHaar N) ρ p * Real.log (mean (sunHaar N) ρ p)

/-- `Γ(p, p)` on the group: the square of the slope of `p`. -/
def slopeSq (p : Matrix (Fin N) (Fin N) ℂ → ℝ) (u : SUN N) : ℝ := suGamma p p (u : Matrix (Fin N) (Fin N) ℂ)

theorem slopeSq_nonneg (p : Matrix (Fin N) (Fin N) ℂ → ℝ) (u : SUN N) : 0 ≤ slopeSq p u := suGamma_nonneg p _

theorem continuous_coord : Continuous fun u : SUN N => suFrobEquiv N (u : Matrix (Fin N) (Fin N) ℂ) :=
  (continuous_suFrobEquiv N).comp continuous_subtype_val

theorem continuous_poly {p : Matrix (Fin N) (Fin N) ℂ → ℝ} (hp : p ∈ matPoly N k) :
    Continuous fun u : SUN N => p (u : Matrix (Fin N) (Fin N) ℂ) := by
  simpa [Function.comp_def] using (contDiff_of_mem_matPoly hp).continuous.comp continuous_coord

theorem continuous_slopeSq {p : Matrix (Fin N) (Fin N) ℂ → ℝ} (hp : p ∈ matPoly N k) : Continuous (slopeSq p) := by
  unfold slopeSq
  simp only [suGamma_apply]
  refine continuous_finsetSum _ fun a _ => ?_
  have h : Continuous fun u : SUN N => suDirDeriv (suE N a) p (u : Matrix (Fin N) (Fin N) ℂ) := by
    simpa [Function.comp_def] using (contDiffOn_suDirDeriv (X := suE N a) isOpen_univ
      (contDiff_of_mem_matPoly hp).contDiffOn).continuousOn.comp_continuous continuous_coord fun _ => Set.mem_univ _
  exact h.mul h

/-- `a log a − a log t − a + t ≥ 0`. -/
theorem entropy_point {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 ≤ a * Real.log a - a * Real.log t - a + t := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht ha)
  rw [Real.log_div ht.ne' ha.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (t / a - 1) = t - a := by field_simp
  rw [e] at h2
  linarith

/-- The integral of a combination of three continuous functions and a constant, against a continuous weight. -/
theorem int_lin {ρ f g h : SUN N → ℝ} (hρ : Continuous ρ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (a b c d : ℝ) :
    (∫ u, (a * f u + b * g u + c * h u + d) * ρ u ∂sunHaar N) =
      a * (∫ u, f u * ρ u ∂sunHaar N) + b * (∫ u, g u * ρ u ∂sunHaar N) + c * (∫ u, h u * ρ u ∂sunHaar N) + d * ∫ u, ρ u ∂sunHaar N := by
  have i1 : Integrable (fun u => a * (f u * ρ u)) (sunHaar N) := (integrable_cont (sunHaar N) (hf.mul hρ)).const_mul a
  have i2 : Integrable (fun u => b * (g u * ρ u)) (sunHaar N) := (integrable_cont (sunHaar N) (hg.mul hρ)).const_mul b
  have i3 : Integrable (fun u => c * (h u * ρ u)) (sunHaar N) := (integrable_cont (sunHaar N) (hh.mul hρ)).const_mul c
  have i4 : Integrable (fun u => d * ρ u) (sunHaar N) := (integrable_cont (sunHaar N) hρ).const_mul d
  have i12 : Integrable (fun u => a * (f u * ρ u) + b * (g u * ρ u)) (sunHaar N) := i1.add i2
  have i123 : Integrable (fun u => a * (f u * ρ u) + b * (g u * ρ u) + c * (h u * ρ u)) (sunHaar N) := i12.add i3
  have e : (fun u => (a * f u + b * g u + c * h u + d) * ρ u) =
      fun u => a * (f u * ρ u) + b * (g u * ρ u) + c * (h u * ρ u) + d * ρ u := by funext u; ring
  rw [e, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]

section ratio

variable {ρ : SUN N → ℝ} (hρ : Continuous ρ) (hpos : ∀ u, 0 < ρ u)

include hρ hpos

theorem mean_lin {f g h : SUN N → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (a b c d : ℝ) :
    mean (sunHaar N) ρ (fun u => a * f u + b * g u + c * h u + d) =
      a * mean (sunHaar N) ρ f + b * mean (sunHaar N) ρ g + c * mean (sunHaar N) ρ h + d := by
  have hZ := int_pos (sunHaar N) hρ hpos
  unfold mean
  rw [int_lin hρ hf hg hh]
  field_simp

theorem mean_mono {f g : SUN N → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ u, f u ≤ g u) :
    mean (sunHaar N) ρ f ≤ mean (sunHaar N) ρ g := by
  unfold mean
  exact div_le_div_of_nonneg_right (integral_mono (integrable_cont _ (hf.mul hρ)) (integrable_cont _ (hg.mul hρ))
    fun u => mul_le_mul_of_nonneg_right (h u) (hpos u).le) (int_pos _ hρ hpos).le

theorem mean_pos {f : SUN N → ℝ} (hf : Continuous f) (h : ∀ u, 0 < f u) : 0 < mean (sunHaar N) ρ f := by
  unfold mean
  exact div_pos (int_pos _ (hf.mul hρ) fun u => mul_pos (h u) (hpos u)) (int_pos _ hρ hpos)

/-- **Log-Sobolev for a weight that varies by a factor at most `K`**: constant `K/N`. -/
theorem logSobolev_of_ratio (hN : 0 < N) {K : ℝ} (hK : ∀ u v, ρ u ≤ K * ρ v) {p : Matrix (Fin N) (Fin N) ℂ → ℝ} (hp : p ∈ matPoly N k)
    (hpp : ∀ u : SUN N, 0 < p (u : Matrix (Fin N) (Fin N) ℂ)) :
    ent ρ (fun u => p (u : Matrix (Fin N) (Fin N) ℂ)) ≤
      K / N * mean (sunHaar N) ρ fun u => slopeSq p u / p (u : Matrix (Fin N) (Fin N) ℂ) := by
  set P : SUN N → ℝ := fun u => p (u : Matrix (Fin N) (Fin N) ℂ) with hP
  have cP : Continuous P := continuous_poly hp
  have cL : Continuous fun u => P u * Real.log (P u) := cP.mul (cP.log fun u => (hpp u).ne')
  have cG : Continuous fun u => slopeSq p u / P u := (continuous_slopeSq hp).div cP fun u => (hpp u).ne'
  have hG0 : ∀ u, 0 ≤ slopeSq p u / P u := fun u => div_nonneg (slopeSq_nonneg p u) (hpp u).le
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set t : ℝ := ∫ u, P u ∂sunHaar N with ht
  have ht0 : 0 < t := int_pos _ cP hpp
  set φ : SUN N → ℝ := fun u => 1 * (P u * Real.log (P u)) + (-Real.log t) * P u + (-1) * P u + t with hφ
  have cφ : Continuous φ := (((continuous_const.mul cL).add (continuous_const.mul cP)).add (continuous_const.mul cP)).add continuous_const
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => by
    have := entropy_point (hpp u) ht0
    show 0 ≤ 1 * (P u * Real.log (P u)) + (-Real.log t) * P u + (-1) * P u + t
    linarith
  have hφI : ∫ u, φ u ∂sunHaar N = (∫ u, P u * Real.log (P u) ∂sunHaar N) - t * Real.log t := by
    have h := int_lin (ρ := fun _ : SUN N => (1 : ℝ)) continuous_const cL cP cP 1 (-Real.log t) (-1) t
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
    rw [← ht] at h
    rw [hφ, h]; ring
  have hLS : ∫ u, φ u ∂sunHaar N ≤ 1 / (N : ℝ) * ∫ u, slopeSq p u / P u ∂sunHaar N := by
    rw [hφI]
    exact specialUnitaryHaar_logSobolev_matPoly hN (sunHaar N) hp hpp
  obtain ⟨v, -, hv⟩ := isCompact_univ.exists_isMinOn (⟨1, trivial⟩ : (Set.univ : Set (SUN N)).Nonempty) hρ.continuousOn
  have hv' : ∀ u, ρ v ≤ ρ u := fun u => hv (Set.mem_univ u)
  have hK0 : 0 ≤ K := by
    have := hK v v
    by_contra h
    nlinarith [hpos v]
  have hZ := int_pos (sunHaar N) hρ hpos
  have h1 : ∫ u, φ u * ρ u ∂sunHaar N ≤ K * ρ v * ∫ u, φ u ∂sunHaar N := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_cont _ (cφ.mul hρ)) ((integrable_cont _ cφ).const_mul _) fun u => ?_
    show φ u * ρ u ≤ K * ρ v * φ u
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hK u v) (hφ0 u)
  have h2 : ρ v * ∫ u, slopeSq p u / P u ∂sunHaar N ≤ ∫ u, slopeSq p u / P u * ρ u ∂sunHaar N := by
    rw [← integral_const_mul]
    refine integral_mono ((integrable_cont _ cG).const_mul _) (integrable_cont _ (cG.mul hρ)) fun u => ?_
    show ρ v * (slopeSq p u / P u) ≤ slopeSq p u / P u * ρ u
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hv' u) (hG0 u)
  have h3 : mean (sunHaar N) ρ φ ≤ K / N * mean (sunHaar N) ρ fun u => slopeSq p u / P u := by
    unfold mean
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    calc ∫ u, φ u * ρ u ∂sunHaar N ≤ K * ρ v * ∫ u, φ u ∂sunHaar N := h1
      _ ≤ K * ρ v * (1 / (N : ℝ) * ∫ u, slopeSq p u / P u ∂sunHaar N) :=
        mul_le_mul_of_nonneg_left hLS (mul_nonneg hK0 (hpos v).le)
      _ = K / N * (ρ v * ∫ u, slopeSq p u / P u ∂sunHaar N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg hK0 hN'.le)
  refine le_trans ?_ h3
  have h4 := entropy_point (mean_pos hρ hpos cP hpp) ht0
  rw [hφ, mean_lin hρ hpos cL cP cP]
  unfold ent
  linarith

end ratio

/-! ## Poincaré's inequality from it -/

/-- The slope of `a + ε f` is `ε` times the slope of `f`. -/
theorem slopeSq_affine {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hf : f ∈ matPoly N k) (a ε : ℝ) (u : SUN N) :
    slopeSq (fun M => a + ε * f M) u = ε ^ 2 * slopeSq f u := by
  have hd : ∀ X : Matrix (Fin N) (Fin N) ℂ, suDirDeriv X (fun M => a + ε * f M) (u : Matrix (Fin N) (Fin N) ℂ) =
      ε * suDirDeriv X f (u : Matrix (Fin N) (Fin N) ℂ) := fun X => by
    have h1 : DifferentiableAt ℝ (f ∘ (suFrobEquiv N).symm) (suFrobEquiv N (u : Matrix (Fin N) (Fin N) ℂ)) :=
      (contDiff_of_mem_matPoly hf).contDiffAt.differentiableAt (by simp)
    have h2 := (h1.hasFDerivAt.const_mul ε).const_add a
    rw [suDirDeriv_apply, suDirDeriv_apply]
    have e : (fun M => a + ε * f M) ∘ (suFrobEquiv N).symm = fun v => a + ε * (f ∘ (suFrobEquiv N).symm) v := rfl
    rw [e, h2.fderiv]
    simp
  unfold slopeSq
  rw [suGamma_apply, suGamma_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hd]; ring

/-- `(1 + x) log (1 + x) ≥ x + x²/2 − 4|x|³` for `|x| ≤ ½`. -/
theorem log_taylor {x : ℝ} (hx : |x| ≤ 1 / 2) : x + x ^ 2 / 2 - 4 * |x| ^ 3 ≤ (1 + x) * Real.log (1 + x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, sub_neg_eq_add] at h
  have hx0 := abs_nonneg x
  have h1 : |x| ^ 3 / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx0 3]
  have h2 : ∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1) = -x + x ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [h2] at h
  have h3 := (abs_le.1 (h.trans h1)).1
  have hb := abs_le.1 hx
  have h4 : x - x ^ 2 / 2 - 2 * |x| ^ 3 ≤ Real.log (1 + x) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + x)
  have h6 : x ^ 3 ≤ |x| ^ 3 := by rw [← abs_pow]; exact le_abs_self _
  have h7 : 0 ≤ |x| ^ 3 := pow_nonneg hx0 3
  nlinarith

section poincare

variable {ρ : SUN N → ℝ} (hρ : Continuous ρ) (hpos : ∀ u, 0 < ρ u)

include hρ hpos

/-- **Poincaré's inequality for a weight that varies by a factor at most `K`**: constant `2K/N`. -/
theorem poincare_of_ratio (hN : 0 < N) {K : ℝ} (hK : ∀ u v, ρ u ≤ K * ρ v) {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hf : f ∈ matPoly N k) :
    mean (sunHaar N) ρ (fun u => f (u : Matrix (Fin N) (Fin N) ℂ) ^ 2) - mean (sunHaar N) ρ (fun u => f (u : Matrix (Fin N) (Fin N) ℂ)) ^ 2 ≤
      2 * K / N * mean (sunHaar N) ρ (slopeSq f) := by
  set F : SUN N → ℝ := fun u => f (u : Matrix (Fin N) (Fin N) ℂ) with hF
  have cF : Continuous F := continuous_poly hf
  have cS : Continuous (slopeSq f) := continuous_slopeSq hf
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set c := mean (sunHaar N) ρ F with hc
  set D := mean (sunHaar N) ρ (slopeSq f) with hD
  have cg : Continuous fun u => F u - c := cF.sub continuous_const
  have cg2 : Continuous fun u => (F u - c) ^ 2 := cg.pow 2
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn (⟨1, trivial⟩ : (Set.univ : Set (SUN N)).Nonempty) cg.abs.continuousOn
  set B : ℝ := |F w - c| + 1 with hB
  have hB1 : 1 ≤ B := by have := abs_nonneg (F w - c); linarith
  have hgB : ∀ u, |F u - c| ≤ B := fun u => by
    have h : |F u - c| ≤ |F w - c| := hw (Set.mem_univ u)
    linarith
  have hK0 : 0 ≤ K := by
    have := hK 1 1
    by_contra h
    nlinarith [hpos 1]
  have hD0 : 0 ≤ D := by
    have h := mean_mono hρ hpos continuous_const cS (slopeSq_nonneg f)
    rwa [mean_const _ hρ hpos] at h
  have hKD : 0 ≤ K / N * D := mul_nonneg (div_nonneg hK0 hN'.le) hD0
  have hV : mean (sunHaar N) ρ (fun u => (F u - c) ^ 2) = mean (sunHaar N) ρ (fun u => F u ^ 2) - c ^ 2 := by
    have cF2 : Continuous fun u => F u ^ 2 := cF.pow 2
    have h := mean_lin hρ hpos cF2 cF cF 1 (-2 * c) 0 (c ^ 2)
    have e : (fun u => (F u - c) ^ 2) = fun u => 1 * F u ^ 2 + -2 * c * F u + 0 * F u + c ^ 2 := by funext u; ring
    rw [e, h]; ring
  set V := mean (sunHaar N) ρ (fun u => (F u - c) ^ 2) with hVd
  -- the inequality for `1 + ε (f − c)`, `ε` small
  have step : ∀ ε : ℝ, 0 < ε → ε * B ≤ 1 / 2 → V / 2 ≤ K / N * D + ε * (2 * B * (K / N * D) + 4 * B ^ 3) := by
    intro ε hε hεB
    have hx : ∀ u, |ε * (F u - c)| ≤ ε * B := fun u => by
      rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left (hgB u) hε.le
    have hq : (fun M => (1 - ε * c) + ε * f M) ∈ matPoly N k := by
      have h1 := (matPoly N k).smul_mem (1 - ε * c) (one_mem_matPoly N k)
      have h2 := (matPoly N k).add_mem h1 ((matPoly N k).smul_mem ε hf)
      convert h2 using 1
      funext M
      simp
    have hqe : ∀ u : SUN N, (1 - ε * c) + ε * f (u : Matrix (Fin N) (Fin N) ℂ) = 1 + ε * (F u - c) := fun u => by rw [hF]; ring
    have hqp : ∀ u : SUN N, 0 < (1 - ε * c) + ε * f (u : Matrix (Fin N) (Fin N) ℂ) := fun u => by
      rw [hqe]; linarith [(abs_le.1 ((hx u).trans hεB)).1]
    have key := logSobolev_of_ratio hρ hpos hN hK hq hqp
    have cq : Continuous fun u : SUN N => 1 + ε * (F u - c) := continuous_const.add (continuous_const.mul cg)
    have hq0 : ∀ u : SUN N, 0 < 1 + ε * (F u - c) := fun u => by rw [← hqe]; exact hqp u
    simp only [hqe] at key
    have hm1 : mean (sunHaar N) ρ (fun u => 1 + ε * (F u - c)) = 1 := by
      have h := mean_lin hρ hpos cF cF cF ε 0 0 (1 - ε * c)
      have e : (fun u => 1 + ε * (F u - c)) = fun u => ε * F u + 0 * F u + 0 * F u + (1 - ε * c) := by funext u; ring
      rw [e, h, ← hc]; ring
    unfold ent at key
    rw [hm1, Real.log_one, mul_zero, sub_zero] at key
    have low : ε ^ 2 * (V / 2) - 4 * (ε * B) ^ 3 ≤ mean (sunHaar N) ρ (fun u => (1 + ε * (F u - c)) * Real.log (1 + ε * (F u - c))) := by
      have h := mean_mono hρ hpos (f := fun u => ε * F u + ε ^ 2 / 2 * (F u - c) ^ 2 + 0 * F u + (-(ε * c) - 4 * (ε * B) ^ 3))
        (((continuous_const.mul cF).add (continuous_const.mul cg2)).add (continuous_const.mul cF) |>.add continuous_const)
        (g := fun u => (1 + ε * (F u - c)) * Real.log (1 + ε * (F u - c))) (cq.mul (cq.log fun u => (hq0 u).ne')) fun u => by
          have h1 := log_taylor ((hx u).trans hεB)
          have h2 : |ε * (F u - c)| ^ 3 ≤ (ε * B) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hx u) 3
          show ε * F u + ε ^ 2 / 2 * (F u - c) ^ 2 + 0 * F u + (-(ε * c) - 4 * (ε * B) ^ 3) ≤ (1 + ε * (F u - c)) * Real.log (1 + ε * (F u - c))
          have e : ε * F u + ε ^ 2 / 2 * (F u - c) ^ 2 + 0 * F u + (-(ε * c) - 4 * (ε * B) ^ 3) =
              ε * (F u - c) + (ε * (F u - c)) ^ 2 / 2 - 4 * (ε * B) ^ 3 := by ring
          rw [e]
          linarith
      rw [mean_lin hρ hpos cF cg2 cF, ← hc, ← hVd] at h
      linarith
    have up : mean (sunHaar N) ρ (fun u => slopeSq (fun M => (1 - ε * c) + ε * f M) u / (1 + ε * (F u - c))) ≤ ε ^ 2 * ((1 + 2 * (ε * B)) * D) := by
      have h := mean_mono hρ hpos (f := fun u => slopeSq (fun M => (1 - ε * c) + ε * f M) u / (1 + ε * (F u - c)))
        (g := fun u => ε ^ 2 * (1 + 2 * (ε * B)) * slopeSq f u + 0 * F u + 0 * F u + 0)
        ((continuous_slopeSq hq).div cq fun u => (hq0 u).ne')
        (((continuous_const.mul cS).add (continuous_const.mul cF)).add (continuous_const.mul cF) |>.add continuous_const) fun u => by
          show slopeSq (fun M => (1 - ε * c) + ε * f M) u / (1 + ε * (F u - c)) ≤ ε ^ 2 * (1 + 2 * (ε * B)) * slopeSq f u + 0 * F u + 0 * F u + 0
          rw [slopeSq_affine hf, div_le_iff₀ (hq0 u)]
          have h1 := (abs_le.1 (hx u)).1
          have h2 := slopeSq_nonneg f u
          have h3 : 0 ≤ ε * B := by positivity
          have h4 : 1 ≤ (1 + 2 * (ε * B)) * (1 + ε * (F u - c)) := by nlinarith
          have h5 : 0 ≤ ε ^ 2 * slopeSq f u := by positivity
          nlinarith
      rw [mean_lin hρ hpos cS cF cF, ← hD] at h
      linarith
    have h1 := low.trans (key.trans (mul_le_mul_of_nonneg_left up (div_nonneg hK0 hN'.le)))
    have h2 : ε ^ 2 * (V / 2) ≤ ε ^ 2 * (K / N * D + ε * (2 * B * (K / N * D) + 4 * B ^ 3)) := by
      refine (sub_le_iff_le_add.1 h1).trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hC0 : 0 < 2 * B * (K / N * D) + 4 * B ^ 3 := by positivity
  have hlim : V / 2 ≤ K / N * D := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set C := 2 * B * (K / N * D) + 4 * B ^ 3
    have h := step (min (1 / (2 * B)) (δ / C)) (by positivity) (by
      calc min (1 / (2 * B)) (δ / C) * B ≤ 1 / (2 * B) * B := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ = 1 / 2 := by field_simp)
    refine h.trans (by
      have h2 : min (1 / (2 * B)) (δ / C) * C ≤ δ / C * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0.le
      rw [div_mul_cancel₀ _ hC0.ne'] at h2
      linarith)
  rw [← hV]
  calc V = 2 * (V / 2) := by ring
    _ ≤ 2 * (K / N * D) := by linarith
    _ = 2 * K / N * D := by ring

end poincare

/-! ## Haar measure -/

/-- **The gap `N/2` of `SU(N)`**: `∫ f² − (∫ f)² ≤ (2/N) ∫ Γ(f, f)` for every polynomial `f` of the matrix entries. -/
theorem poincare_haar (hN : 0 < N) {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hf : f ∈ matPoly N k) :
    (∫ u : SUN N, f (u : Matrix (Fin N) (Fin N) ℂ) ^ 2 ∂sunHaar N) - (∫ u : SUN N, f (u : Matrix (Fin N) (Fin N) ℂ) ∂sunHaar N) ^ 2 ≤
      2 / N * ∫ u : SUN N, slopeSq f u ∂sunHaar N := by
  have h := poincare_of_ratio (ρ := fun _ : SUN N => (1 : ℝ)) continuous_const (fun _ => one_pos) hN (K := 1) (fun _ _ => by norm_num) hf
  simpa [mean] using h

/-! ## One link of the slab -/

variable {n L : ℕ} [NeZero L]

/-- **A link is in at most six plaquettes**: moving it changes the weight of the slab by a factor at most `c⁻⁶`, in every volume. -/
theorem slab_ratio (ω : PlaqWeight N) (i : Lk n L) (y : Lk n L → SUN N) (u v : SUN N) :
    rho ω (update y i u) ≤ (ω.c ^ 6)⁻¹ * rho ω (update y i v) := by
  classical
  have hsplit : ∀ g, rho ω (update y i g) =
      (∏ p ∈ SpectralWeight.star i, ω.w (hl p (update y i g))) * ∏ p ∈ Finset.univ.filter (fun p => ¬ i ∈ lks p), ω.w (hl p y) := fun g => by
    unfold rho SpectralWeight.star
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => i ∈ lks p)]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun p hp => ?_)
    congr 1
    exact hl_congr p fun k hk => update_of_ne (fun h' : k = i => (Finset.mem_filter.1 hp).2 (by rw [← h']; exact hk)) _ _
  have hR : 0 < ∏ p ∈ Finset.univ.filter (fun p => ¬ i ∈ lks p), ω.w (hl p y) := Finset.prod_pos fun _ _ => ω.w_pos _
  have h1 : ∏ p ∈ SpectralWeight.star i, ω.w (hl p (update y i u)) ≤ 1 := Finset.prod_le_one (fun _ _ => (ω.w_pos _).le) fun _ _ => ω.hi _
  have h2 : ω.c ^ 6 ≤ ∏ p ∈ SpectralWeight.star i, ω.w (hl p (update y i v)) := by
    calc ω.c ^ 6 ≤ ω.c ^ (SpectralWeight.star i).card := pow_le_pow_of_le_one ω.c_pos.le ω.c_le_one (card_star_le i)
      _ = ∏ _p ∈ SpectralWeight.star i, ω.c := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => ω.c_pos.le) fun _ _ => ω.lo _
  have hc : 0 < ω.c ^ 6 := pow_pos ω.c_pos 6
  rw [hsplit u, hsplit v, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (h1.trans ?_) hR.le
  rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]
  exact h2

theorem continuous_linkLaw (ω : PlaqWeight N) (i : Lk n L) (y : Lk n L → SUN N) : Continuous fun g => rho ω (update y i g) :=
  (continuous_rho ω).comp (cont_update i y)

theorem wilson_c_inv {β : ℝ} (hβ : 0 ≤ β) : ((wilson N hβ).c ^ 6)⁻¹ = Real.exp (12 * β) := by
  show (Real.exp (-(2 * β)) ^ 6)⁻¹ = _
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  push_cast
  ring

/-- **Log-Sobolev for one link of the lattice, the others held**: constant `e^{12β}/N`, for every `β ≥ 0`, every link, every configuration of the others,
every number of steps and every side. -/
theorem logSobolev_link (hN : 0 < N) {β : ℝ} (hβ : 0 ≤ β) (i : Lk n L) (y : Lk n L → SUN N) {p : Matrix (Fin N) (Fin N) ℂ → ℝ} (hp : p ∈ matPoly N k)
    (hpp : ∀ u : SUN N, 0 < p (u : Matrix (Fin N) (Fin N) ℂ)) :
    ent (fun g => rho (wilson N hβ) (update y i g)) (fun u => p (u : Matrix (Fin N) (Fin N) ℂ)) ≤
      Real.exp (12 * β) / N * mean (sunHaar N) (fun g => rho (wilson N hβ) (update y i g)) fun u => slopeSq p u / p (u : Matrix (Fin N) (Fin N) ℂ) := by
  rw [← wilson_c_inv (N := N) hβ]
  exact logSobolev_of_ratio (continuous_linkLaw _ i y) (fun _ => rho_pos _ _) hN (slab_ratio _ i y) hp hpp

/-- **Poincaré's inequality for one link, the others held**: constant `2 e^{12β}/N`, the same in every volume. -/
theorem poincare_link (hN : 0 < N) {β : ℝ} (hβ : 0 ≤ β) (i : Lk n L) (y : Lk n L → SUN N) {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hf : f ∈ matPoly N k) :
    mean (sunHaar N) (fun g => rho (wilson N hβ) (update y i g)) (fun u => f (u : Matrix (Fin N) (Fin N) ℂ) ^ 2) -
        mean (sunHaar N) (fun g => rho (wilson N hβ) (update y i g)) (fun u => f (u : Matrix (Fin N) (Fin N) ℂ)) ^ 2 ≤
      2 * Real.exp (12 * β) / N * mean (sunHaar N) (fun g => rho (wilson N hβ) (update y i g)) (slopeSq f) := by
  rw [← wilson_c_inv (N := N) hβ]
  exact poincare_of_ratio (continuous_linkLaw _ i y) (fun _ => rho_pos _ _) hN (slab_ratio _ i y) hf

end RH.LogSobolev

#print axioms PaperLib.Probability.specialUnitaryHaar_logSobolev_matPoly
#print axioms PaperLib.Probability.suGamma2_ge_half_card_mul_suGamma
#print axioms RH.LogSobolev.logSobolev_of_ratio
#print axioms RH.LogSobolev.poincare_of_ratio
#print axioms RH.LogSobolev.poincare_haar
#print axioms RH.LogSobolev.logSobolev_link
#print axioms RH.LogSobolev.poincare_link

end
