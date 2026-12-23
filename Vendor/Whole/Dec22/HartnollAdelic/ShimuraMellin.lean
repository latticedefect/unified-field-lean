import Vendor.Whole.Dec22.HartnollAdelic.ShimuraIntegral
import Vendor.Whole.Dec22.HartnollAdelic.WaveCoeff
import Vendor.Nov01.Scattering
import Theorems.Thm_RH_Bessel_ArchBessel_mellin_besselKernel_mul_besselKernel_eq
import Solutions.S_RH_Bessel_RankinSelberg_exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one

/-!
# The Eisenstein series of the unfolding is the lattice sum, and the Mellin step

* `im_rho`: `Im(ρ(A) z) = Im z / |cz + d|²` for `A ∈ GL₂(ℤ)` with bottom row `(c, d)`; `re_rho_of_bottom`: if the bottom
  row is `(0, 1)`, `Re(ρ(M) w) = M₀₀ Re w + M₀₁`.
* `bijective_bot`: at a point `z` off the lines `Re(gz) ∈ ½ℤ` (`generic`, almost every point, `ae_generic`), the pairs
  `(g, ±)` with `gz` in the half strip correspond one-to-one to the coprime pairs `(c, d)`, by the bottom row.
* `eisW_eq_half_tsum`, `eisW_eq_eisensteinE`: so `eisW σ z = ½ ∑_{(c,d) = 1} (y/|cz + d|²)^σ`, which for `σ > 1` is
  `RH.Paths.Scattering.eisensteinE σ z`, the lattice sum (`lintegral_tile_eisensteinE` under an integral over the tile).
* `besselSq_eq`: for `Re ν = 0`, `σ > 0`, `∫₀^∞ t^{σ−1} |K_ν(t)|² dt` is the record's Mellin transform of `K_ν K_ν̄`,
  `2^{σ−1} Γ((σ+ν+ν̄)/2) Γ((σ+ν−ν̄)/2) Γ((σ−ν+ν̄)/2) Γ((σ−ν−ν̄)/2) / Γ(σ)`; `lintegral_prof_sq`: one coefficient
  `C √y K_ν(cy)` contributes `|C|² c^{−σ}` times it.
* `rankin_selberg_of_coeff`, `rankin_selberg_eisensteinE_of_coeff`: for `ψ` smooth, `SL₂(ℤ)`-invariant, odd under
  `z ↦ −z̄`, with `a_n(y) = C_n √y K_{s−½}(2π|n|y)` and `Re s = ½`,
  `2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} (∫₀^∞ t^{σ−1} |K_{s−½}|² dt) ∑_n |C_n|² |n|^{−σ}`.

On the proof path: these make `RH.BilliardBound.wave_shimura` the Rankin–Selberg integral of the wave against the
Eisenstein series of `RH.Paths.Scattering` (whose constant term gives the scattering matrix there), with the Dirichlet
series `∑ |C_n|² n^{−σ}` of the wave's Hecke coefficients on the right, the series that `L(s, Sym² ψ)` factors.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane RH.Bessel.ArchBessel

open scoped ENNReal MatrixGroups ContDiff

/-! ## 1. The action of `GL₂(ℤ)` on the imaginary and real parts -/

theorem det_toR (A : GL (Fin 2) ℤ) : (toR A).det.val = ((A.val.det : ℤ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  simp only [toR]
  exact ((Int.castRingHom ℝ).map_det (A : Matrix (Fin 2) (Fin 2) ℤ)).symm

/-- `Im(ρ(A) z) = Im z / |cz + d|²`. -/
theorem im_rho (A : GL (Fin 2) ℤ) (z : ℍ) :
    (rho A z).im = z.im / Complex.normSq (((A.val 1 0 : ℤ) : ℂ) * z + ((A.val 1 1 : ℤ) : ℂ)) := by
  rw [rho_apply, UpperHalfPlane.im_smul_eq_div_normSq, det_toR]
  have hd : |((A.val.det : ℤ) : ℝ)| = 1 := by
    rcases det_cases A with h | h <;> simp [h]
  rw [hd, one_mul]
  congr 2

/-- If the bottom row of `M` is `(0, 1)`, `Re(ρ(M) w) = M₀₀ Re w + M₀₁`. -/
theorem re_rho_of_bottom {M : GL (Fin 2) ℤ} (h10 : M.val 1 0 = 0) (h11 : M.val 1 1 = 1) (w : ℍ) :
    (rho M w).re = M.val 0 0 * w.re + M.val 0 1 := by
  rw [rho_apply]
  show ((toR M • w : ℍ) : ℂ).re = _
  rw [UpperHalfPlane.coe_smul]
  have hden : UpperHalfPlane.denom (toR M) w = 1 := by simp [UpperHalfPlane.denom, toR, h10, h11]
  rw [hden, div_one]
  have hσ : ∀ c : ℂ, (UpperHalfPlane.σ (toR M) c).re = c.re := fun c => by
    unfold UpperHalfPlane.σ; split_ifs <;> simp
  rw [hσ]
  simp [UpperHalfPlane.num, toR]

/-! ## 2. Bottom rows -/

theorem isCoprime_bottom (A : GL (Fin 2) ℤ) : IsCoprime (A.val 1 0) (A.val 1 1) := by
  have h := det_cases A
  rw [Matrix.det_fin_two] at h
  rcases h with h | h
  · exact ⟨-(A.val 0 1), A.val 0 0, by linear_combination h⟩
  · exact ⟨A.val 0 1, -(A.val 0 0), by linear_combination -h⟩

/-- The bottom row of a representative of `g`, with a sign. -/
noncomputable def botW (g : W) (b : Bool) : Fin 2 → ℤ :=
  if b then ![(rep g).val 1 0, (rep g).val 1 1] else ![-(rep g).val 1 0, -(rep g).val 1 1]

theorem botW_mem (g : W) (b : Bool) : botW g b ∈ EisensteinSeries.gammaSet 1 1 0 := by
  rw [EisensteinSeries.mem_gammaSet_one]
  have h := isCoprime_bottom (rep g)
  cases b
  · simpa [botW] using h.neg_neg
  · simpa [botW] using h

/-- The lattice summand, as a function of a bottom row. -/
noncomputable def latS (σ : ℝ) (z : ℍ) (v : Fin 2 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((z.im / Complex.normSq (((v 0 : ℤ) : ℂ) * z + ((v 1 : ℤ) : ℂ))) ^ σ)

theorem latS_botW (σ : ℝ) (g : W) (b : Bool) (z : ℍ) :
    latS σ z (botW g b) = ENNReal.ofReal ((g • z).im ^ σ) := by
  rw [← rep_smul, im_rho, latS]
  cases b
  · simp only [botW, Bool.false_eq_true, if_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      ]
    congr 3
    rw [← Complex.normSq_neg]
    push_cast
    ring_nf
  · simp [botW]

/-! ## 3. The translations and the reflection -/

/-- `z ↦ z + n`. -/
def transZ (n : ℤ) : GL (Fin 2) ℤ :=
  ⟨!![1, n; 0, 1], !![1, -n; 0, 1], by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp, by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp⟩

/-- `z ↦ −z̄ + m`. -/
def reflZ (m : ℤ) : GL (Fin 2) ℤ :=
  ⟨!![-1, m; 0, 1], !![-1, m; 0, 1], by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp, by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp⟩

theorem re_transZ (n : ℤ) (w : ℍ) : (rho (transZ n) w).re = w.re + n := by
  rw [re_rho_of_bottom (by simp [transZ]) (by simp [transZ])]
  simp [transZ]

theorem re_reflZ (m : ℤ) (w : ℍ) : (rho (reflZ m) w).re = -w.re + m := by
  rw [re_rho_of_bottom (by simp [reflZ]) (by simp [reflZ])]
  simp [reflZ]

theorem bottom_mul_transZ (n : ℤ) (A : GL (Fin 2) ℤ) :
    (transZ n * A).val 1 0 = A.val 1 0 ∧ (transZ n * A).val 1 1 = A.val 1 1 := by
  simp [transZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem bottom_mul_reflZ (m : ℤ) (A : GL (Fin 2) ℤ) :
    (reflZ m * A).val 1 0 = A.val 1 0 ∧ (reflZ m * A).val 1 1 = A.val 1 1 := by
  simp [reflZ, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## 4. Cosets against coprime pairs -/

/-- Two elements with the same bottom row that both move `z` into the half strip agree. -/
theorem eq_of_bottom {A A' : GL (Fin 2) ℤ} (h0 : A'.val 1 0 = A.val 1 0) (h1 : A'.val 1 1 = A.val 1 1) {z : ℍ}
    (hz : rho A z ∈ halfStrip) (hz' : rho A' z ∈ halfStrip) : rho A' = rho A := by
  obtain ⟨M, hM⟩ : ∃ M : GL (Fin 2) ℤ, M = A' * A⁻¹ := ⟨_, rfl⟩
  have hMA : M * A = A' := by rw [hM, inv_mul_cancel_right]
  have e : ∀ i j, (M * A).val i j = A'.val i j := fun i j => by rw [hMA]
  have e1 := e 1 0
  have e2 := e 1 1
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
  rw [h0] at e1
  rw [h1] at e2
  have hdet := det_cases A
  rw [Matrix.det_fin_two] at hdet
  have hM10 : M.val 1 0 = 0 := by
    rcases hdet with hd | hd
    · linear_combination A.val 1 1 * e1 - A.val 1 0 * e2 - M.val 1 0 * hd
    · linear_combination -(A.val 1 1) * e1 + A.val 1 0 * e2 + M.val 1 0 * hd
  have hM11 : M.val 1 1 = 1 := by
    rcases hdet with hd | hd
    · linear_combination -(A.val 0 1 * e1 - A.val 0 0 * e2) - (M.val 1 1 - 1) * hd
    · linear_combination (A.val 0 1 * e1 - A.val 0 0 * e2) + (M.val 1 1 - 1) * hd
  have hM00 : M.val 0 0 = 1 ∨ M.val 0 0 = -1 := by
    have := det_cases M
    rw [Matrix.det_fin_two, hM10, hM11] at this
    simpa using this
  have hre := re_rho_of_bottom hM10 hM11 (rho A z)
  have hcomp : rho M (rho A z) = rho A' z := by rw [← hMA, map_mul, Equiv.Perm.mul_apply]
  rw [hcomp] at hre
  obtain ⟨hw1, hw2⟩ := hz
  obtain ⟨hw1', hw2'⟩ := hz'
  rcases hM00 with h | h
  · rw [h] at hre
    have hlo : (-1 : ℝ) < (M.val 0 1 : ℝ) := by push_cast at hre; linarith
    have hhi : (M.val 0 1 : ℝ) < 1 := by push_cast at hre; linarith
    have h01 : M.val 0 1 = 0 := by
      have := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < (M.val 0 1 : ℝ) by exact_mod_cast hlo)
      have := Int.cast_lt.1 (show (M.val 0 1 : ℝ) < ((1 : ℤ) : ℝ) by exact_mod_cast hhi)
      omega
    have hM1 : M = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, h01, hM10, hM11]
    rw [← hMA, hM1, one_mul]
  · rw [h] at hre
    have hlo : (0 : ℝ) < (M.val 0 1 : ℝ) := by push_cast at hre; linarith
    have hhi : (M.val 0 1 : ℝ) < 1 := by push_cast at hre; linarith
    exfalso
    have a := Int.cast_lt.1 (show ((0 : ℤ) : ℝ) < (M.val 0 1 : ℝ) by exact_mod_cast hlo)
    have b := Int.cast_lt.1 (show (M.val 0 1 : ℝ) < ((1 : ℤ) : ℝ) by exact_mod_cast hhi)
    omega

/-- The points none of whose images lies on a line `Re = k/2`. -/
def generic : Set ℍ := {z | ∀ (g : W) (k : ℤ), 2 * (g • z).re ≠ k}

theorem ae_generic : ∀ᵐ z : ℍ, z ∈ generic := by
  have hline : ∀ c : ℝ, volume {w : ℍ | w.re = c} = 0 := fun c => by
    apply volume_zero_of_image
    refine measure_mono_null ?_ (volume_line c)
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hg : ∀ (g : W) (k : ℤ), volume {z : ℍ | 2 * (g • z).re = k} = 0 := fun g k => by
    have e : {z : ℍ | 2 * (g • z).re = k} = (fun z => g • z) ⁻¹' {w : ℍ | w.re = k / 2} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage]
      constructor <;> intro h <;> linarith
    rw [e, (measurePreserving_smul g (volume : Measure ℍ)).measure_preimage
      (measurableSet_eq_fun continuous_re.measurable measurable_const).nullMeasurableSet, hline]
  refine ae_iff.2 ?_
  have e : {z : ℍ | ¬z ∈ generic} = ⋃ g : W, ⋃ k : ℤ, {z : ℍ | 2 * (g • z).re = k} := by
    ext z
    simp [generic]
  rw [e]
  exact measure_iUnion_null fun g => measure_iUnion_null fun k => hg g k

/-- The elements of `W` moving `z` into the half strip. -/
def inStrip (z : ℍ) : Set W := {g | g • z ∈ halfStrip}

/-- Two elements of `inStrip z` with representatives of the same bottom row agree. -/
theorem eq_of_rep_bottom {z : ℍ} {g g' : W} (hg : g ∈ inStrip z) (hg' : g' ∈ inStrip z) {A' : GL (Fin 2) ℤ}
    (hA' : rho A' = g') (h0 : A'.val 1 0 = (rep g).val 1 0) (h1 : A'.val 1 1 = (rep g).val 1 1) : g' = g := by
  have hz : rho (rep g) z ∈ halfStrip := by rw [rep_smul]; exact hg
  have hz' : rho A' z ∈ halfStrip := by rw [hA']; exact hg'
  have h := eq_of_bottom h0 h1 hz hz'
  apply Subtype.ext
  rw [← hA', h, rho_rep]

/-- A bottom row is not its own negative. -/
theorem bottom_ne_neg (A : GL (Fin 2) ℤ) : ¬(A.val 1 0 = -A.val 1 0 ∧ A.val 1 1 = -A.val 1 1) := by
  rintro ⟨h0, h1⟩
  have e0 : A.val 1 0 = 0 := by linarith
  have e1 : A.val 1 1 = 0 := by linarith
  have hc := isCoprime_bottom A
  rw [e0, e1] at hc
  exact not_isCoprime_zero_zero hc

/-- The matrix `[[w, −u], [c, d]]` of determinant `1`, for `u c + w d = 1`. -/
def bezoutMat (u w c d : ℤ) (h : u * c + w * d = 1) : GL (Fin 2) ℤ :=
  ⟨!![w, -u; c, d], !![d, u; -c, w], by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination h | ring, by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination h | ring⟩

/-- **The bottom row is a bijection**: at a generic point, `(g, ±)` with `gz` in the half strip `↦ ±(c, d)`. -/
theorem bijective_bot {z : ℍ} (hz : z ∈ generic) :
    Function.Bijective fun p : inStrip z × Bool =>
      (⟨botW p.1 p.2, botW_mem p.1 p.2⟩ : EisensteinSeries.gammaSet 1 1 0) := by
  constructor
  · rintro ⟨⟨g, hg⟩, b⟩ ⟨⟨g', hg'⟩, b'⟩ hv
    simp only [Subtype.mk.injEq] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    cases b <;> cases b' <;> simp only [botW, Bool.false_eq_true, if_false, if_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_inj] at h0 h1
    · have := eq_of_rep_bottom hg hg' (rho_rep g') h0.symm h1.symm
      subst this; rfl
    · -- `−bottom(g) = bottom(g')`
      have := eq_of_rep_bottom hg hg' (A' := -rep g') (by rw [rho_neg, rho_rep])
        (by simp [← h0]) (by simp [← h1])
      subst this
      exact absurd ⟨by linarith, by linarith⟩ (bottom_ne_neg (rep g'))
    · have := eq_of_rep_bottom hg hg' (A' := -rep g') (by rw [rho_neg, rho_rep])
        (by simp [h0]) (by simp [h1])
      subst this
      exact absurd ⟨by linarith, by linarith⟩ (bottom_ne_neg (rep g'))
    · have := eq_of_rep_bottom hg hg' (rho_rep g') h0.symm h1.symm
      subst this; rfl
  · rintro ⟨v, hv⟩
    obtain ⟨u, w, huw⟩ := (EisensteinSeries.mem_gammaSet_one v).1 hv
    set A := bezoutMat u w (v 0) (v 1) huw with hA
    have hA0 : A.val 1 0 = v 0 := rfl
    have hA1 : A.val 1 1 = v 1 := rfl
    set r := (rho A z).re with hr
    have hgen : ∀ k : ℤ, 2 * r ≠ k := fun k => by
      have := hz (wel A) k
      rwa [wel_smul] at this
    set n : ℤ := -⌊r⌋ with hn
    have hfr0 : 0 ≤ r + n := by rw [hn]; push_cast; linarith [Int.floor_le r]
    have hfr1 : r + n < 1 := by rw [hn]; push_cast; linarith [Int.lt_floor_add_one r]
    have hne0 : r + n ≠ 0 := fun h => hgen (-2 * n) (by push_cast; linarith)
    have hne2 : r + n ≠ 1 / 2 := fun h => hgen (1 - 2 * n) (by push_cast; linarith)
    -- the element `g` and the sign
    have key : ∀ B : GL (Fin 2) ℤ, B.val 1 0 = v 0 → B.val 1 1 = v 1 → rho B z ∈ halfStrip →
        ∃ p : inStrip z × Bool, botW p.1 p.2 = v := by
      intro B hB0 hB1 hBz
      have hmem : wel B ∈ inStrip z := by show wel B • z ∈ halfStrip; rwa [wel_smul]
      have hrep : rho B = rho (rep (wel B)) := by rw [rho_rep]; rfl
      rcases rho_eq_rho hrep with h | h
      · refine ⟨(⟨wel B, hmem⟩, true), ?_⟩
        funext i; fin_cases i <;> simp [botW, h, hB0, hB1]
      · refine ⟨(⟨wel B, hmem⟩, false), ?_⟩
        funext i; fin_cases i <;> simp [botW, h, hB0, hB1]
    rcases lt_or_gt_of_ne hne2 with hlt | hgt
    · obtain ⟨p, hp⟩ := key (transZ n * A) ((bottom_mul_transZ n A).1.trans hA0) ((bottom_mul_transZ n A).2.trans hA1)
        (by
          rw [map_mul, Equiv.Perm.mul_apply]
          refine ⟨?_, ?_⟩ <;> rw [re_transZ] <;> [exact lt_of_le_of_ne hfr0 (Ne.symm hne0); exact hlt])
      exact ⟨p, Subtype.ext hp⟩
    · obtain ⟨p, hp⟩ := key (reflZ (1 - n) * A) ((bottom_mul_reflZ _ A).1.trans hA0)
        ((bottom_mul_reflZ _ A).2.trans hA1)
        (by
          rw [map_mul, Equiv.Perm.mul_apply]
          refine ⟨?_, ?_⟩ <;> rw [re_reflZ] <;> push_cast <;> linarith)
      exact ⟨p, Subtype.ext hp⟩

/-! ## 5. The unfolded series is the lattice sum -/

/-- **`eisW` is half the lattice sum** at every generic point, for every real `σ`. -/
theorem eisW_eq_half_tsum (σ : ℝ) {z : ℍ} (hz : z ∈ generic) :
    eisW σ z = 2⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, latS σ z v := by
  set Φ := Equiv.ofBijective _ (bijective_bot hz) with hΦ
  have e1 : ∑' v : EisensteinSeries.gammaSet 1 1 0, latS σ z v =
      ∑' p : inStrip z × Bool, latS σ z (botW p.1 p.2) :=
    (Φ.tsum_eq (fun v : EisensteinSeries.gammaSet 1 1 0 => latS σ z v)).symm
  have e2 : ∑' p : inStrip z × Bool, latS σ z (botW p.1 p.2) =
      2 * ∑' g : inStrip z, ENNReal.ofReal (((g : W) • z).im ^ σ) := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun g => ?_
    rw [tsum_fintype, Fintype.sum_bool, latS_botW, latS_botW, two_mul]
  have e3 : eisW σ z = ∑' g : inStrip z, ENNReal.ofReal (((g : W) • z).im ^ σ) := by
    rw [eisW, tsum_subtype (inStrip z) (fun g : W => ENNReal.ofReal ((g • z).im ^ σ))]
    refine tsum_congr fun g => ?_
    by_cases h : g • z ∈ halfStrip
    · rw [indicator_of_mem h, indicator_of_mem (show g ∈ inStrip z from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show g ∉ inStrip z from h)]
  rw [e1, e2, e3, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **`eisW` is the Eisenstein series of `RH.Paths.Scattering`**: for `σ > 1` and `z` generic,
`eisW σ z = E(z, σ) = eisensteinE σ z`, which is real. -/
theorem eisW_eq_eisensteinE {σ : ℝ} (hσ : 1 < σ) {z : ℍ} (hz : z ∈ generic) :
    eisW σ z = ENNReal.ofReal (RH.Paths.Scattering.eisensteinE σ z).re ∧
      (RH.Paths.Scattering.eisensteinE σ z).im = 0 := by
  set r : EisensteinSeries.gammaSet 1 1 0 → ℝ := fun v =>
    (z.im / Complex.normSq ((((v : Fin 2 → ℤ) 0 : ℤ) : ℂ) * z + (((v : Fin 2 → ℤ) 1 : ℤ) : ℂ))) ^ σ with hr
  have hr0 : ∀ v, 0 ≤ r v := fun v => Real.rpow_nonneg (div_nonneg z.im_pos.le (Complex.normSq_nonneg _)) σ
  have hS : ∀ v : EisensteinSeries.gammaSet 1 1 0, RH.Paths.Scattering.eisSummandS σ z v = (r v : ℂ) := fun v => by
    unfold RH.Paths.Scattering.eisSummandS
    rw [Complex.ofReal_cpow (div_nonneg (by simpa using z.im_pos.le) (Complex.normSq_nonneg _))]
    simp
  have hsum : Summable r := by
    have h := RH.Paths.Scattering.summable_eisensteinE_vendored (s := (σ : ℂ)) (by simpa using hσ) z
    simp only [hS] at h
    exact Complex.summable_ofReal.1 h
  have hE : RH.Paths.Scattering.eisensteinE σ z = ((1 / 2 * ∑' v, r v : ℝ) : ℂ) := by
    unfold RH.Paths.Scattering.eisensteinE
    simp only [hS]
    rw [← Complex.ofReal_tsum]
    push_cast
    ring
  refine ⟨?_, by rw [hE, Complex.ofReal_im]⟩
  rw [eisW_eq_half_tsum σ hz, hE, Complex.ofReal_re, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_tsum_of_nonneg hr0 hsum]
  congr 1
  · rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

/-! ## 6. The integral against `E(·, σ)` as a Dirichlet series in the coefficients -/

/-- For `σ > 1` the unfolded series may be replaced by the lattice sum under any integral over the tile. -/
theorem lintegral_tile_eisensteinE (G : ℍ → ℝ≥0∞) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in tile, G z * eisW σ z =
      ∫⁻ z in tile, G z * ENNReal.ofReal (RH.Paths.Scattering.eisensteinE σ z).re := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae ae_generic] with z hz
  rw [(eisW_eq_eisensteinE hσ hz).1]

/-- `∫₀^∞ t^{σ−1} |K_ν(t)|² dt`. -/
noncomputable def besselSq (ν : ℂ) (σ : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * ‖besselKernel ν t‖ ^ 2

theorem besselSq_nonneg (ν : ℂ) (σ : ℝ) : 0 ≤ besselSq ν σ :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (sq_nonneg _)

open P2MW.S_RH_Bessel_RankinSelberg_exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one.RH.Bessel.ArchBessel.RecipPS in
/-- For `Re ν = 0` and `σ > 0`, `t^{σ−1} |K_ν(t)|²` is integrable and `∫₀^∞ t^{σ−1} |K_ν(t)|² dt` is
`2^{σ−1} Γ((σ+ν+ν̄)/2) Γ((σ+ν−ν̄)/2) Γ((σ−ν+ν̄)/2) Γ((σ−ν−ν̄)/2) / Γ(σ)`, the record's Mellin transform of `K_ν K_ν̄`. -/
theorem besselSq_eq {ν : ℂ} (hν : ν.re = 0) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * ‖besselKernel ν t‖ ^ 2) (Ioi 0) ∧
      (besselSq ν σ : ℂ) = (2 : ℂ) ^ ((σ : ℂ) - 1) *
          (Complex.Gamma ((σ + ν + starRingEnd ℂ ν) / 2) * Complex.Gamma ((σ + ν - starRingEnd ℂ ν) / 2) *
            Complex.Gamma ((σ - ν + starRingEnd ℂ ν) / 2) * Complex.Gamma ((σ - ν - starRingEnd ℂ ν) / 2)) /
          Complex.Gamma σ := by
  have hs : |ν.re| + |(starRingEnd ℂ ν).re| < (σ : ℂ).re := by simp [hν, hσ]
  obtain ⟨hconv, hval⟩ := mellin_besselKernel_mul_besselKernel_eq ν (starRingEnd ℂ ν) σ hs
  have hpt : EqOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • (besselKernel ν t * besselKernel (starRingEnd ℂ ν) t))
      (fun t : ℝ => ((t ^ (σ - 1) * ‖besselKernel ν t‖ ^ 2 : ℝ) : ℂ)) (Ioi 0) := by
    intro t ht
    simp only
    rw [← ofReal_norm_besselKernel_sq, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_cpow (le_of_lt ht)]
    push_cast
    ring
  have hint : IntegrableOn (fun t : ℝ => ((t ^ (σ - 1) * ‖besselKernel ν t‖ ^ 2 : ℝ) : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun hconv hpt measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · exact (Integrable.re hint).congr (ae_of_all _ fun _ => rfl)
  · rw [besselSq, ← integral_complex_ofReal, ← hval, mellin]
    exact (setIntegral_congr_fun measurableSet_Ioi hpt).symm

/-- **The Mellin step on one coefficient**: for `Re ν = 0`, `σ > 0`, `c > 0`,
`∫₀^∞ y^{σ−2} |a √y K_ν(cy)|² dy = |a|² c^{−σ} ∫₀^∞ t^{σ−1} |K_ν(t)|² dt`. -/
theorem lintegral_prof_sq {ν : ℂ} (hν : ν.re = 0) {σ : ℝ} (hσ : 0 < σ) (a : ℂ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 2)) * ‖a * RH.BilliardBound.prof ν c y‖ₑ ^ 2 =
      ‖a‖ₑ ^ 2 * ENNReal.ofReal (c ^ (-σ) * besselSq ν σ) := by
  set h : ℝ → ℝ := fun t => t ^ (σ - 1) * ‖besselKernel ν t‖ ^ 2 with hh
  have hint : IntegrableOn h (Ioi 0) := (besselSq_eq hν hσ).1
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 2)) * ‖a * RH.BilliardBound.prof ν c y‖ₑ ^ 2 =
      ‖a‖ₑ ^ 2 * ENNReal.ofReal (c ^ (1 - σ) * h (c * y)) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    have hn : ‖a * RH.BilliardBound.prof ν c y‖ₑ ^ 2 =
        ‖a‖ₑ ^ 2 * ENNReal.ofReal (y * ‖besselKernel ν (c * y)‖ ^ 2) := by
      rw [enorm_mul, mul_pow]
      congr 1
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), RH.BilliardBound.prof, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hy0.le]
    have e1 : y ^ (σ - 2) * y = y ^ (σ - 1) := by
      rw [show σ - 1 = (σ - 2) + 1 by ring, Real.rpow_add_one hy0.ne']
    have e2 : c ^ (1 - σ) * c ^ (σ - 1) = 1 := by
      rw [← Real.rpow_add hc]; simp
    have e : y ^ (σ - 2) * (y * ‖besselKernel ν (c * y)‖ ^ 2) = c ^ (1 - σ) * h (c * y) := by
      rw [hh]
      simp only
      rw [Real.mul_rpow hc.le hy0.le]
      calc y ^ (σ - 2) * (y * ‖besselKernel ν (c * y)‖ ^ 2)
          = (c ^ (1 - σ) * c ^ (σ - 1)) * ((y ^ (σ - 2) * y) * ‖besselKernel ν (c * y)‖ ^ 2) := by
            rw [e2]; ring
        _ = _ := by rw [e1]; ring
    rw [hn, ← mul_assoc, mul_comm (ENNReal.ofReal _) (‖a‖ₑ ^ 2), mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le _), e]
  have hint' : IntegrableOn (fun y => c ^ (1 - σ) * h (c * y)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff h 0 hc).2 (by rwa [mul_zero])
    exact this.const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun y => c ^ (1 - σ) * h (c * y) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
      mul_nonneg (Real.rpow_nonneg hc.le _)
        (mul_nonneg (Real.rpow_nonneg (mul_pos hc hy).le _) (sq_nonneg _))
  have ec : c ^ (-σ) = c ^ (1 - σ) * c⁻¹ := by
    rw [show -σ = (1 - σ) - 1 by ring, Real.rpow_sub_one hc.ne', div_eq_mul_inv]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul' _ _ (by simp),
    ← ofReal_integral_eq_lintegral_ofReal hint' hnn, integral_const_mul, integral_comp_mul_left_Ioi h 0 hc,
    mul_zero, smul_eq_mul, ec, ← mul_assoc]
  rfl

/-- **The Rankin–Selberg integral, Mellin step**: for a smooth `SL₂(ℤ)`-invariant `ψ` odd under `z ↦ −z̄`, with
`Re s = ½` and Fourier coefficients `a_n(y) = C_n √y K_ν(2π|n|y)`, `ν = s − ½`, for every `σ > 0`

  `2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} (∫₀^∞ t^{σ−1} |K_ν(t)|² dt) ∑_n |C_n|² |n|^{−σ}`,

with the `t`-integral the Γ-quotient of `besselSq_eq`. -/
theorem rankin_selberg_of_coeff {ψ : ℂ → ℂ} {s : ℂ} {C : ℤ → ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) (hre : s.re = 1 / 2)
    (hcoef : ∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y →
      coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y)
    {σ : ℝ} (hσ : 0 < σ) :
    2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z =
      ENNReal.ofReal ((2 * Real.pi) ^ (-σ) * besselSq (s - 1 / 2) σ) *
        ∑' n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ)) := by
  have hν : (s - 1 / 2).re = 0 := by simp [hre]
  have hsm' : ContDiffOn ℝ ∞ ψ upper := contDiffOn_infty.2 hsm
  have hc : ContinuousOn ψ upper := hsm'.continuousOn
  have hcd : ContinuousOn (dI ψ) upper := (contDiffOn_dI hsm').continuousOn
  have hfc : ∀ (n : ℤ) (y : ℝ), fc (slice ψ y) n = coeffLine ψ n y := fun n y => by rw [fc_eq_integral]; rfl
  have hterm : ∀ n : ℤ, ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 2)) * ‖fc (slice ψ y) n‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * Real.pi) ^ (-σ) * besselSq (s - 1 / 2) σ) *
        (‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 2)) * ‖fc (slice ψ y) 0‖ₑ ^ 2 = 0 := by
        intro y hy
        have h := fc_neg_of_odd (slice_periodic hinv hy) (slice_odd hodd hy) 0
        rw [neg_zero] at h
        have h0 : fc (slice ψ y) 0 = 0 := by linear_combination h / 2
        rw [h0]; simp
      rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
      simp [Real.zero_rpow (neg_ne_zero.2 hσ.ne')]
    · have hcn := freq_pos hn
      have hpt : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 2)) * ‖fc (slice ψ y) n‖ₑ ^ 2 =
          ENNReal.ofReal (y ^ (σ - 2)) * ‖C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y‖ₑ ^ 2 :=
        fun y hy => by rw [hfc, hcoef n hn y hy]
      rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_prof_sq hν hσ (C n) hcn]
      have hf : freq n ^ (-σ) * besselSq (s - 1 / 2) σ =
          (2 * Real.pi) ^ (-σ) * besselSq (s - 1 / 2) σ * |(n : ℝ)| ^ (-σ) := by
        rw [freq, Real.mul_rpow (by positivity) (abs_nonneg _)]; ring
      rw [hf, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (besselSq_nonneg _ _))]
      ring
  have hmeas : ∀ n : ℤ, AEMeasurable (fun y : ℝ => ENNReal.ofReal (y ^ (σ - 2)) * ‖fc (slice ψ y) n‖ₑ ^ 2)
      (volume.restrict (Ioi 0)) := by
    intro n
    refine ((measurable_id.pow_const _).ennreal_ofReal.aemeasurable).mul ?_
    have hcont : ContinuousOn (fun y : ℝ => coeffLine ψ n y) (Ioi 0) := fun y hy =>
      (hasDerivAt_coef hc hcd (fun x y hy => hasDerivAt_dI hsm' x hy) n hy).continuousAt.continuousWithinAt
    simp only [hfc]
    exact ((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn hcont)).aemeasurable
      measurableSet_Ioi
  rw [shimura_unfold hsm hinv hodd σ]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum hmeas, tsum_congr hterm, ENNReal.tsum_mul_left]

/-- The same for `σ > 1` with `E(·, σ)` the lattice sum `RH.Paths.Scattering.eisensteinE σ`. -/
theorem rankin_selberg_eisensteinE_of_coeff {ψ : ℂ → ℂ} {s : ℂ} {C : ℤ → ℂ}
    (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper) (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) (hre : s.re = 1 / 2)
    (hcoef : ∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y →
      coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y)
    {σ : ℝ} (hσ : 1 < σ) :
    2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * ENNReal.ofReal (RH.Paths.Scattering.eisensteinE σ z).re =
      ENNReal.ofReal ((2 * Real.pi) ^ (-σ) * besselSq (s - 1 / 2) σ) *
        ∑' n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ)) := by
  have h := lintegral_tile_eisensteinE (fun z : ℍ => ‖ψ (z : ℂ)‖ₑ ^ 2) hσ
  beta_reduce at h
  rw [← h]
  exact rankin_selberg_of_coeff hsm hinv hodd hre hcoef (by linarith)

/-- **The Rankin–Selberg integral of an odd Hecke wave**: its coefficients `a_n(y) = C_n √y K_{s−½}(2π|n|y)`, with
Hecke's recursion, give for `σ > 0`
`2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} (∫₀^∞ t^{σ−1} |K_{s−½}|² dt) ∑_n |C_n|² |n|^{−σ}`, and for `σ > 1` the same with
`E(·, σ)` the lattice sum `RH.Paths.Scattering.eisensteinE σ`. -/
theorem HeckeWave.rankin_selberg {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ C : ℤ → ℂ,
      (∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 →
        lam p * C n = (√(p : ℝ) : ℂ) * (C (n * p) + if (p : ℤ) ∣ n then C (n / p) else 0)) ∧
      (∀ σ : ℝ, 0 < σ → 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z =
        ENNReal.ofReal ((2 * Real.pi) ^ (-σ) * besselSq (s - 1 / 2) σ) *
          ∑' n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ))) ∧
      ∀ σ : ℝ, 1 < σ → 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * ENNReal.ofReal (RH.Paths.Scattering.eisensteinE σ z).re =
        ENNReal.ofReal ((2 * Real.pi) ^ (-σ) * besselSq (s - 1 / 2) σ) *
          ∑' n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ)) := by
  obtain ⟨C, hC, hrec⟩ := h.coeff_numbers
  exact ⟨C, hC, hrec, fun σ hσ => rankin_selberg_of_coeff h.smooth h.inv h.odd h.half hC hσ,
    fun σ hσ => rankin_selberg_eisensteinE_of_coeff h.smooth h.inv h.odd h.half hC hσ⟩

/-- **The Rankin–Selberg integral of Hartnoll–Yang's wave** (the wave of `exists_heckeWave`), against the Eisenstein
series of `RH.Paths.Scattering`: `2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} (∫₀^∞ t^{σ−1} |K_{s−½}|² dt) ∑_n |C_n|² |n|^{−σ}`. -/
theorem wave_rankin_selberg : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (C : ℤ → ℂ),
    HeckeWave ψ s lam ∧ (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 →
      lam p * C n = (√(p : ℝ) : ℂ) * (C (n * p) + if (p : ℤ) ∣ n then C (n / p) else 0)) ∧
    (∀ σ : ℝ, 0 < σ → 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z =
        ENNReal.ofReal ((2 * Real.pi) ^ (-σ) * besselSq (s - 1 / 2) σ) *
          ∑' n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ))) ∧
    ∀ σ : ℝ, 1 < σ → 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * ENNReal.ofReal (RH.Paths.Scattering.eisensteinE σ z).re =
        ENNReal.ofReal ((2 * Real.pi) ^ (-σ) * besselSq (s - 1 / 2) σ) *
          ∑' n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ)) := by
  obtain ⟨ψ, s, lam, h, hreal⟩ := exists_heckeWave
  obtain ⟨C, hC, hrec, h1, h2⟩ := h.rankin_selberg
  exact ⟨ψ, s, lam, C, h, hreal, hC, hrec, h1, h2⟩

end RH.BilliardBound
