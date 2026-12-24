import Definitions.Def_RH_Jensen_DeBruijnWired
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_tendsto_partialProduct
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_hadamard_B_real
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_half_add_zOf_mul_I
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_xiLine_at_I_div_two
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_xiLine_differentiable
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_xiLine_zOf
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_posOnImagAxis_xiLine
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_Qn_root
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_Qn_roots_strip
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_H_zero_eq_zero_iff
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_eval_Qn
import Vendor.Whole.Dec24.JensenHyperbolic.RealRooted

/-!
# `Ξ` as a locally uniform limit of even polynomials whose zeros are zeros of `Ξ`

`Qn n = ∏_{u ∈ zerosBall n} (X − zOf u)^{mult u}` (the zeros of `ξ` with `|u − ½| ≤ n`, read in `z = −i(u − ½)`).

* **`tendsto_xiApprox`**: `κ_n Qn n → Ξ = xiLine` locally uniformly, `κ_n ≠ 0` (Hadamard: the genus-1 partial
  products `e^{A+Bs} ∏ xiFactor u s`, read in `z`; the exponential `e^{β_n z}` they carry tends to `1` because `β_n` is
  purely imaginary and the norms at `z = ±i/2` match).
* **`eval_Qn_neg`**: `Qn n` is even (the ball is closed under `u ↦ 1 − u`, which sends `zOf u` to `−zOf u`, and
  `Qn n (0) ≠ 0` fixes the sign).
* **`wrr_Qn`**: under the Riemann hypothesis every zero of `Qn n` is real.

Why it is here: the Jensen polynomials of `Ξ` live in `x = −z²`, so the Laguerre–Pólya approximants must be even in `z`;
the de Bruijn strip route (`stripApprox_zero`) states only that some approximants exist.  This file states them.
-/

namespace RH.JensenHyperbolic

open Polynomial Complex Filter Topology
open RH.Thesis.Xi
open RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

theorem zP_spec (n : ℕ) :
    (zStripP n).map (algebraMap ℝ ℂ) =
      ∏ u ∈ zerosBall n, (X - C (zOf u.val)) ^ (xiDivisor u.val).toNat :=
  (exists_real_zeroPoly n).choose_spec

/-- The total multiplicity of the zeros in `zerosBall n`. -/
noncomputable def zD (n : ℕ) : ℕ := ∑ u ∈ zerosBall n, (xiDivisor u.val).toNat

/-- The constant collecting the `z`-independent factors of the `n`-th partial product. -/
noncomputable def zκ (A : ℂ) (B : ℝ) (n : ℕ) : ℂ :=
  cexp (A + (B : ℂ) / 2) *
    ∏ u ∈ zerosBall n, ((-I / u.val) * cexp (1 / (2 * u.val))) ^ (xiDivisor u.val).toNat

/-- The exponential rate of the `n`-th partial product in `z`-coordinates. -/
noncomputable def zβ (B : ℝ) (n : ℕ) : ℂ :=
  I * ((B : ℂ) + ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val)

/-- Each genus-1 factor in `z`-coordinates: `xiFactor u (½+zI) = ((-I/u)(z-zOf u)·e^{1/(2u)}·e^{zI/u})^m`. -/
theorem xiFactor_half_add' (u : XiZeros) (z : ℂ) :
    xiFactor u (1 / 2 + z * I) =
      ((-I / u.val) * (z - zOf u.val) * cexp (1 / (2 * u.val)) * cexp (z * I / u.val))
        ^ (xiDivisor u.val).toNat := by
  have hune : (u.val : ℂ) ≠ 0 := xiZero_ne_zero u
  unfold xiFactor
  congr 1
  have hsub : (1 : ℂ) - (1 / 2 + z * I) / u.val = (-I / u.val) * (z - zOf u.val) := by
    field_simp
    linear_combination (-2 : ℂ) * half_add_zOf_mul_I u.val
  have hexp : cexp ((1 / 2 + z * I) / u.val) = cexp (1 / (2 * u.val)) * cexp (z * I / u.val) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
  rw [hsub, hexp]
  ring

/-- The `n`-th partial product in `z`-coordinates is `κ_n · e^{β_n z} · Qn n (z)`. -/
theorem partialProduct_eq' (A : ℂ) (B : ℝ) (n : ℕ) (z : ℂ) :
    cexp (A + (B : ℂ) * (1 / 2 + z * I)) * ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I)
      = zκ A B n * cexp (zβ B n * z) * aeval z (zStripP n) := by
  have hterm : ∀ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I) =
      ((-I / u.val) * cexp (1 / (2 * u.val))) ^ (xiDivisor u.val).toNat
        * (z - zOf u.val) ^ (xiDivisor u.val).toNat
        * cexp (z * I / u.val) ^ (xiDivisor u.val).toNat := by
    intro u _
    rw [xiFactor_half_add']
    rw [show (-I / u.val) * (z - zOf u.val) * cexp (1 / (2 * u.val)) * cexp (z * I / u.val)
        = ((-I / u.val) * cexp (1 / (2 * u.val))) * (z - zOf u.val) * cexp (z * I / u.val) from
      by ring]
    rw [mul_pow, mul_pow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hexpsplit : cexp (A + (B : ℂ) * (1 / 2 + z * I))
      = cexp (A + (B : ℂ) / 2) * cexp ((B : ℂ) * z * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hpoly : ∏ u ∈ zerosBall n, (z - zOf u.val) ^ (xiDivisor u.val).toNat = aeval z (zStripP n) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, zP_spec, Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro u _
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hexpprod : ∏ u ∈ zerosBall n, cexp (z * I / u.val) ^ (xiDivisor u.val).toNat
      = cexp (z * I * ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val) := by
    have step1 : ∀ u ∈ zerosBall n, cexp (z * I / u.val) ^ (xiDivisor u.val).toNat
        = cexp (((xiDivisor u.val).toNat : ℂ) * (z * I / u.val)) := by
      intro u _
      rw [Complex.exp_nat_mul]
    rw [Finset.prod_congr rfl step1, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have hune : (u.val : ℂ) ≠ 0 := xiZero_ne_zero u
    field_simp
  rw [hexpsplit, hpoly, hexpprod]
  unfold zκ zβ
  have hβsplit : I * ((B : ℂ) + ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val) * z
      = (B : ℂ) * z * I + z * I * ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val := by
    ring
  rw [hβsplit]
  have hexp2 : cexp ((B : ℂ) * z * I + z * I * ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val)
      = cexp ((B : ℂ) * z * I) * cexp (z * I * ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val) :=
    Complex.exp_add _ _
  rw [hexp2]
  ring

/-- Conjugation as a self-map of `XiZeros`. -/
def conjZ (u : XiZeros) : XiZeros :=
  ⟨(starRingEnd ℂ) u.val, RH.Thesis.Xi.xi_zero_conj u.property⟩

theorem conjZ_involutive : Function.Involutive conjZ := by
  intro u
  apply Subtype.ext
  show (starRingEnd ℂ) ((starRingEnd ℂ) u.val) = u.val
  simp

/-- Conjugation as a bijection of `XiZeros`. -/
def conjZEquiv : XiZeros ≃ XiZeros :=
  Function.Involutive.toPerm conjZ conjZ_involutive

theorem conjZ_preserves_ball (u : XiZeros) :
    ‖(conjZEquiv u).val - 1 / 2‖ = ‖u.val - 1 / 2‖ := by
  show ‖(starRingEnd ℂ) u.val - 1 / 2‖ = ‖u.val - 1 / 2‖
  have h1 : (starRingEnd ℂ) u.val - 1 / 2 = (starRingEnd ℂ) (u.val - 1 / 2) := by
    simp [map_sub, map_ofNat]
  rw [h1, Complex.norm_conj]

theorem zerosBall_conjZ (n : ℕ) :
    (zerosBall n).image conjZEquiv = zerosBall n := by
  have hmem : ∀ u : XiZeros, u ∈ zerosBall n → conjZEquiv u ∈ zerosBall n := by
    intro u hu
    unfold zerosBall at hu ⊢
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
    rwa [conjZ_preserves_ball]
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hmem u hu
  · intro u hu
    exact Finset.mem_image.mpr ⟨conjZEquiv u, hmem u hu, conjZ_involutive u⟩

/-- The reciprocal-multiplicity sum over `zerosBall n` is real. -/
theorem sum_reciprocal_conj (n : ℕ) :
    (starRingEnd ℂ) (∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val)
      = ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val := by
  have hterm : ∀ u ∈ zerosBall n, (starRingEnd ℂ) (((xiDivisor u.val).toNat : ℂ) / u.val)
      = ((xiDivisor (conjZEquiv u).val).toNat : ℂ) / (conjZEquiv u).val := by
    intro u _
    have hdiv : (xiDivisor (conjZEquiv u).val).toNat = (xiDivisor u.val).toNat := by
      show (xiDivisor ((starRingEnd ℂ) u.val)).toNat = (xiDivisor u.val).toNat
      rw [xiDivisor_conj u]
    rw [hdiv, map_div₀]
    congr 1
    simp
  calc (starRingEnd ℂ) (∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val)
      = ∑ u ∈ zerosBall n, (starRingEnd ℂ) (((xiDivisor u.val).toNat : ℂ) / u.val) := map_sum _ _ _
    _ = ∑ u ∈ zerosBall n, ((xiDivisor (conjZEquiv u).val).toNat : ℂ) / (conjZEquiv u).val :=
        Finset.sum_congr rfl hterm
    _ = ∑ v ∈ (zerosBall n).image conjZEquiv, ((xiDivisor v.val).toNat : ℂ) / v.val :=
        (Finset.sum_image (f := fun v : XiZeros => ((xiDivisor v.val).toNat : ℂ) / v.val)
          (s := zerosBall n) (g := conjZEquiv) conjZEquiv.injective.injOn).symm
    _ = ∑ v ∈ zerosBall n, ((xiDivisor v.val).toNat : ℂ) / v.val := by rw [zerosBall_conjZ]

/-- `β n` is purely imaginary. -/
theorem zβ_re (B : ℝ) (n : ℕ) : (zβ B n).re = 0 := by
  unfold zβ
  have hSreal : (∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val).im = 0 :=
    Complex.conj_eq_iff_im.mp (sum_reciprocal_conj n)
  have hsum_im : ((B : ℂ) + ∑ u ∈ zerosBall n, ((xiDivisor u.val).toNat : ℂ) / u.val).im = 0 := by
    simp [hSreal]
  simp [Complex.mul_re, hsum_im]

/-- The reflection `u ↦ 1 − u` of `XiZeros` (the functional equation). -/
def oneSubZ (u : XiZeros) : XiZeros := ⟨1 - u.val, xi_zero_one_sub u.property⟩

theorem oneSubZ_involutive : Function.Involutive oneSubZ := by
  intro u
  apply Subtype.ext
  show (1 : ℂ) - (1 - u.val) = u.val
  ring

def oneSubZEquiv : XiZeros ≃ XiZeros :=
  Function.Involutive.toPerm oneSubZ oneSubZ_involutive

theorem oneSubZEquiv_val (u : XiZeros) : (oneSubZEquiv u).val = 1 - u.val := rfl

theorem zOf_oneSubZ (u : XiZeros) : zOf (oneSubZEquiv u).val = -zOf u.val := by
  rw [oneSubZEquiv_val]
  unfold zOf
  ring

theorem oneSubZ_preserves_ball (u : XiZeros) :
    ‖(oneSubZEquiv u).val - 1 / 2‖ = ‖u.val - 1 / 2‖ := by
  rw [oneSubZEquiv_val, show (1 : ℂ) - u.val - 1 / 2 = -(u.val - 1 / 2) from by ring, norm_neg]

theorem xiDivisor_oneSubZ (u : XiZeros) :
    xiDivisor (oneSubZEquiv u).val = xiDivisor u.val := by
  rw [oneSubZEquiv_val]
  exact xiDivisor_one_sub u

theorem zerosBall_oneSubZ (n : ℕ) :
    (zerosBall n).image oneSubZEquiv = zerosBall n := by
  have hmem : ∀ u : XiZeros, u ∈ zerosBall n → oneSubZEquiv u ∈ zerosBall n := by
    intro u hu
    unfold zerosBall at hu ⊢
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
    rwa [oneSubZ_preserves_ball]
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hmem u hu
  · intro u hu
    exact Finset.mem_image.mpr ⟨oneSubZEquiv u, hmem u hu, oneSubZ_involutive u⟩

theorem zP_eval (n : ℕ) (w : ℂ) :
    aeval w (zStripP n) = ∏ u ∈ zerosBall n, (w - zOf u.val) ^ (xiDivisor u.val).toNat := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, zP_spec, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro u _
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- `Qn n (−z) = (−1)^{D n} · Qn n (z)`, from the `u ↦ 1 − u` reflection of the roots. -/
theorem zP_neg (n : ℕ) (z : ℂ) :
    aeval (-z) (zStripP n) = (-1 : ℂ) ^ (zD n) * aeval z (zStripP n) := by
  rw [zP_eval, zP_eval]
  have hterm : ∀ u ∈ zerosBall n, (-z - zOf u.val) ^ (xiDivisor u.val).toNat
      = (-1 : ℂ) ^ (xiDivisor u.val).toNat
        * (z - zOf (oneSubZEquiv u).val) ^ (xiDivisor (oneSubZEquiv u).val).toNat := by
    intro u _
    rw [xiDivisor_oneSubZ, zOf_oneSubZ,
      show (-z - zOf u.val) = (-1 : ℂ) * (z - -zOf u.val) from by ring, mul_pow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  unfold zD
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.prod_image (f := fun v : XiZeros => (z - zOf v.val) ^ (xiDivisor v.val).toNat)
    (s := zerosBall n) (g := oneSubZEquiv) oneSubZEquiv.injective.injOn,
    zerosBall_oneSubZ]

theorem tendstoLocallyUniformly_affine' {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly g f atTop) (a b : ℂ) :
    TendstoLocallyUniformly (fun k z => g k (a + z * b)) (fun z => f (a + z * b)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hconv ⊢
  intro K hK
  have hKc : IsCompact ((fun z : ℂ => a + z * b) '' K) := hK.image (by fun_prop)
  have hUnif := hconv _ hKc
  rw [Metric.tendstoUniformlyOn_iff] at hUnif ⊢
  intro ε hε
  filter_upwards [hUnif ε hε] with k hk z hzK
  exact hk (a + z * b) (Set.mem_image_of_mem _ hzK)

/-- The partial products in `z`-coordinates converge to `xiLine`. -/
theorem G_tendsto' (A : ℂ) (B : ℝ) (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly
      (fun n z => cexp (A + (B : ℂ) * (1 / 2 + z * I)) * ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I))
      RH.Thesis.Polya.xiLine atTop := by
  have h1 := tendsto_partialProduct A B hAB
  have h2 := tendstoLocallyUniformly_affine' h1 (1 / 2 : ℂ) I
  have heq : (fun z : ℂ => xi (1 / 2 + z * I)) = RH.Thesis.Polya.xiLine := rfl
  rwa [heq] at h2

theorem xiLine_neg_I_div_two' : RH.Thesis.Polya.xiLine (-I / 2) = 1 / 2 := by
  have heq : (1 : ℂ) / 2 + (-I / 2) * I = 1 := by
    have hII : I * I = -1 := Complex.I_mul_I
    linear_combination (-(1 : ℂ) / 2) * hII
  unfold RH.Thesis.Polya.xiLine
  rw [heq, RH.Thesis.Xi.xi_one]

theorem tendsto_at_of_tendstoLocallyUniformly {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hg : TendstoLocallyUniformly g f atTop) (a : ℂ) :
    Filter.Tendsto (fun n => g n a) atTop (nhds (f a)) :=
  (tendstoLocallyUniformlyOn_univ.mpr hg).tendsto_at (Set.mem_univ a)

theorem zκ_ne_zero (A : ℂ) (B : ℝ) (n : ℕ) : zκ A B n ≠ 0 := by
  unfold zκ
  apply mul_ne_zero (Complex.exp_ne_zero _)
  apply Finset.prod_ne_zero_iff.mpr
  intro u _
  apply pow_ne_zero
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (xiZero_ne_zero u))
    (Complex.exp_ne_zero _)

theorem zP_eval_I_div_two_ne_zero (n : ℕ) : aeval (I / 2) (zStripP n) ≠ 0 := by
  rw [zP_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro u _
  apply pow_ne_zero
  intro hc
  have hz0 : zOf u.val = I / 2 := by linear_combination -hc
  have h := half_add_zOf_mul_I u.val
  rw [hz0] at h
  have hII : I * I = -1 := Complex.I_mul_I
  have hu0 : u.val = 0 := by linear_combination (-1 : ℂ) * h + (1 / 2 : ℂ) * hII
  exact xiZero_ne_zero u hu0

theorem re_mul_I_div_two' (x : ℂ) : (x * (I / 2)).re = -x.im / 2 := by
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

theorem re_mul_neg_I_div_two' (x : ℂ) : (x * (-I / 2)).re = x.im / 2 := by
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- `β n → 0`: the norms of the partial products at `z = ±i/2` both tend to `|Ξ(±i/2)| = ½`, and their ratio is
`e^{−Im β_n}`. -/
theorem zβ_tendsto_zero (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    Filter.Tendsto (zβ B) atTop (nhds 0) := by
  have hG := G_tendsto' A B hAB
  have hGp := tendsto_at_of_tendstoLocallyUniformly hG (I / 2)
  have hGm := tendsto_at_of_tendstoLocallyUniformly hG (-I / 2)
  rw [xiLine_at_I_div_two] at hGp
  rw [xiLine_neg_I_div_two'] at hGm
  have hfp : Filter.Tendsto
      (fun n => ‖cexp (A + (B : ℂ) * (1 / 2 + (I / 2) * I)) *
        ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + (I / 2) * I)‖) atTop (nhds ‖(1 / 2 : ℂ)‖) :=
    hGp.norm
  have hfm : Filter.Tendsto
      (fun n => ‖cexp (A + (B : ℂ) * (1 / 2 + (-I / 2) * I)) *
        ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + (-I / 2) * I)‖) atTop (nhds ‖(1 / 2 : ℂ)‖) :=
    hGm.norm
  have hval : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hval] at hfp hfm
  have hratio := hfp.div hfm (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have heq : ∀ n, ‖cexp (A + (B : ℂ) * (1 / 2 + (I / 2) * I)) *
        ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + (I / 2) * I)‖ /
      ‖cexp (A + (B : ℂ) * (1 / 2 + (-I / 2) * I)) *
        ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + (-I / 2) * I)‖
      = Real.exp (-(zβ B n).im) := by
    intro n
    have hp := partialProduct_eq' A B n (I / 2)
    have hm := partialProduct_eq' A B n (-I / 2)
    have hPneg : aeval (-I / 2 : ℂ) (zStripP n) = (-1 : ℂ) ^ (zD n) * aeval (I / 2) (zStripP n) := by
      have hz := zP_neg n (I / 2)
      rwa [show -(I / 2 : ℂ) = -I / 2 from by ring] at hz
    rw [hp, hm, hPneg]
    have hκne : ‖zκ A B n‖ ≠ 0 := norm_ne_zero_iff.mpr (zκ_ne_zero A B n)
    have hwne : ‖aeval (I / 2) (zStripP n)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (zP_eval_I_div_two_ne_zero n)
    have hnorm1 : ‖(-1 : ℂ) ^ zD n‖ = 1 := by
      rw [norm_pow]; simp
    simp only [norm_mul, Complex.norm_exp, hnorm1, one_mul, re_mul_I_div_two', re_mul_neg_I_div_two']
    have hdenom_ne : ‖zκ A B n‖ * Real.exp ((zβ B n).im / 2) * ‖aeval (I / 2) (zStripP n)‖ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hκne (Real.exp_ne_zero _)) hwne
    rw [div_eq_iff hdenom_ne,
      show Real.exp (-(zβ B n).im)
          * (‖zκ A B n‖ * Real.exp ((zβ B n).im / 2) * ‖aeval (I / 2) (zStripP n)‖)
        = ‖zκ A B n‖ * ‖aeval (I / 2) (zStripP n)‖
            * (Real.exp (-(zβ B n).im) * Real.exp ((zβ B n).im / 2)) from by ring,
      ← Real.exp_add,
      show -(zβ B n).im + (zβ B n).im / 2 = -(zβ B n).im / 2 from by ring]
    ring
  have hratio' : Filter.Tendsto (fun n => Real.exp (-(zβ B n).im)) atTop (nhds 1) := by
    have : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
    rw [this] at hratio
    exact hratio.congr heq
  have hlog : Filter.Tendsto (fun n => -(zβ B n).im) atTop (nhds 0) := by
    have hc : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have h2 := hc.tendsto.comp hratio'
    simp only [Function.comp_def, Real.log_exp, Real.log_one] at h2
    exact h2
  have himtendsto : Filter.Tendsto (fun n => (zβ B n).im) atTop (nhds 0) := by
    have := hlog.neg
    simpa using this
  have hrewrite : ∀ n, zβ B n = ((zβ B n).im : ℂ) * I := by
    intro n
    have h := Complex.re_add_im (zβ B n)
    rw [zβ_re] at h
    simpa using h.symm
  have hcont : Filter.Tendsto (fun n => ((zβ B n).im : ℂ) * I) atTop (nhds (0 : ℂ)) := by
    have hcast : Filter.Tendsto (fun n => ((zβ B n).im : ℂ)) atTop (nhds (0 : ℂ)) := by
      have := himtendsto.ofReal
      simpa using this
    simpa using hcast.mul_const I
  exact hcont.congr (fun n => (hrewrite n).symm)

theorem exp_tendsto_one {β : ℕ → ℂ} (hβ : Filter.Tendsto β atTop (nhds 0)) :
    TendstoLocallyUniformly (fun n z => cexp (β n * z)) (fun _ => 1) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R0 : ℝ := max R 1 with hR0def
  have hR0pos : 0 < R0 := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hKR0 : K ⊆ Metric.closedBall (0 : ℂ) R0 :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hnormβ : Filter.Tendsto (fun n => ‖β n‖) atTop (nhds 0) := by
    have := hβ.norm; simpa using this
  have hev1 : ∀ᶠ n in atTop, ‖β n‖ < 1 / R0 := by
    have h1 : (0 : ℝ) < 1 / R0 := by positivity
    exact hnormβ.eventually (isOpen_Iio.mem_nhds h1)
  have hev2 : ∀ᶠ n in atTop, 2 * ‖β n‖ * R0 < ε := by
    have h1 : Filter.Tendsto (fun n => 2 * ‖β n‖ * R0) atTop (nhds (2 * 0 * R0)) :=
      (hnormβ.const_mul 2).mul_const R0
    simp only [mul_zero, zero_mul] at h1
    exact h1.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev1, hev2] with n hn1 hn2 z hzK
  have hzR0 : ‖z‖ ≤ R0 := by
    have hmem := hKR0 hzK
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  have hle : ‖β n * z‖ ≤ ‖β n‖ * R0 := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hzR0 (norm_nonneg _)
  have hnorm_le1 : ‖β n * z‖ ≤ 1 := by
    calc ‖β n * z‖ ≤ ‖β n‖ * R0 := hle
      _ ≤ (1 / R0) * R0 := mul_le_mul_of_nonneg_right hn1.le hR0pos.le
      _ = 1 := by field_simp
  have hbound := Complex.norm_exp_sub_one_le hnorm_le1
  calc dist (1 : ℂ) (cexp (β n * z)) = ‖cexp (β n * z) - 1‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ 2 * ‖β n * z‖ := hbound
    _ ≤ 2 * (‖β n‖ * R0) := by linarith [hle]
    _ = 2 * ‖β n‖ * R0 := by ring
    _ < ε := hn2

/-- `κ_n · Qn n → xiLine` locally uniformly. -/
theorem κP_tendsto' (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, xi s = cexp (A + (B : ℂ) * s) * xiProduct s) :
    TendstoLocallyUniformly (fun n z => zκ A B n * aeval z (zStripP n)) RH.Thesis.Polya.xiLine atTop := by
  have hG := G_tendsto' A B hAB
  have hβ0 := zβ_tendsto_zero A B hAB
  have hβneg0 : Filter.Tendsto (fun n => -(zβ B n)) atTop (nhds 0) := by
    have := hβ0.neg; simpa using this
  have hexp := exp_tendsto_one hβneg0
  have hbdd : ∀ (f : ℂ → ℂ), Continuous f →
      ∀ x, Filter.IsBoundedUnder (· ≤ ·) (nhds x) (fun y => dist (f y) 0) :=
    fun f hf x => ((hf.dist continuous_const).tendsto x).isBoundedUnder_le
  have hXicont : Continuous RH.Thesis.Polya.xiLine :=
    RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.xiLine_differentiable.continuous
  have hconstcont : Continuous (fun _ : ℂ => (1 : ℂ)) := continuous_const
  have hmul := hG.mul₀_of_isBoundedUnder hexp (hbdd _ hXicont) (hbdd _ hconstcont)
  have heq1 : (fun n z => cexp (A + (B : ℂ) * (1 / 2 + z * I)) * ∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I)) *
      (fun n z => cexp (-(zβ B n) * z))
      = fun n z => zκ A B n * aeval z (zStripP n) := by
    funext n z
    show cexp (A + (B : ℂ) * (1 / 2 + z * I)) * (∏ u ∈ zerosBall n, xiFactor u (1 / 2 + z * I)) *
        cexp (-(zβ B n) * z) = zκ A B n * aeval z (zStripP n)
    rw [partialProduct_eq']
    rw [show zκ A B n * cexp (zβ B n * z) * aeval z (zStripP n) * cexp (-(zβ B n) * z)
        = zκ A B n * aeval z (zStripP n) * (cexp (zβ B n * z) * cexp (-(zβ B n) * z)) from
      by ring,
      ← Complex.exp_add, show zβ B n * z + -(zβ B n) * z = 0 from by ring, Complex.exp_zero,
      mul_one]
  have heq2 : RH.Thesis.Polya.xiLine * (fun _ : ℂ => (1 : ℂ)) = RH.Thesis.Polya.xiLine := by
    funext z; simp
  rw [heq1, heq2] at hmul
  exact hmul

/-! ## The even approximants -/

/-- **`Ξ` is a locally uniform limit of `κ_n Qn n`, `κ_n ≠ 0`.** -/
theorem tendsto_xiApprox : ∃ κ : ℕ → ℂ, (∀ n, κ n ≠ 0) ∧
    TendstoLocallyUniformly (fun n z => (C (κ n) * Qn n).eval z) RH.Thesis.Polya.xiLine atTop := by
  obtain ⟨A, B, hAB⟩ := hadamard_B_real
  refine ⟨zκ A B, zκ_ne_zero A B, ?_⟩
  have h := κP_tendsto' A B hAB
  convert h using 3 with n z
  rw [eval_mul, eval_C, eval_Qn]

/-- `Qn n` does not vanish at `0`: `zOf u = 0` would make `Ξ(0) = ξ(½) = 0`. -/
theorem eval_Qn_zero_ne_zero (n : ℕ) : (Qn n).eval 0 ≠ 0 := by
  intro h
  obtain ⟨u, hu⟩ := Qn_root h
  have h0 : RH.Thesis.Polya.xiLine 0 = 0 := by
    have h1 : RH.Thesis.Polya.xiLine (zOf u.val) = 0 := xiLine_zOf u.property
    rwa [← hu] at h1
  have hpos := (posOnImagAxis_xiLine 0).1
  rw [Complex.ofReal_zero, mul_zero, h0] at hpos
  simp at hpos

/-- **`Qn n` is even.** -/
theorem eval_Qn_neg (n : ℕ) (z : ℂ) : (Qn n).eval (-z) = (Qn n).eval z := by
  have hsign : (-1 : ℂ) ^ zD n = 1 := by
    have h0 := zP_neg n 0
    rw [neg_zero] at h0
    have hne : aeval (0 : ℂ) (zStripP n) ≠ 0 := by
      rw [← eval_Qn]; exact eval_Qn_zero_ne_zero n
    have : ((-1 : ℂ) ^ zD n - 1) * aeval (0 : ℂ) (zStripP n) = 0 := by
      rw [sub_mul, ← h0, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
  rw [eval_Qn, eval_Qn, zP_neg, hsign, one_mul]

/-- **Under the Riemann hypothesis every zero of `Qn n` is real.** -/
theorem wrr_Qn (hRH : _root_.RiemannHypothesis) (n : ℕ) : WRR (Qn n) := by
  have hS : ∀ z, RH.Thesis.Polya.H 0 z = 0 → |z.im| ≤ 0 := by
    intro z hz
    obtain ⟨hζ, hre0, hre1⟩ := (H_zero_eq_zero_iff z).mp hz
    have hre : (1 / 2 + I * z : ℂ).re = 1 / 2 - z.im := by simp [sub_eq_add_neg]
    have hntriv : ¬∃ k : ℕ, (1 / 2 + I * z : ℂ) = -2 * (k + 1) := by
      rintro ⟨k, hk⟩
      have := congrArg Complex.re hk
      rw [hre] at hre0 this
      simp at this
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hne1 : (1 / 2 + I * z : ℂ) ≠ 1 := by
      intro h1
      have := congrArg Complex.re h1
      rw [hre, Complex.one_re] at this
      rw [hre] at hre1
      linarith
    have h := hRH _ hζ hntriv hne1
    rw [hre] at h
    have : z.im = 0 := by linarith
    simp [this]
  intro z hz hq
  exfalso
  have := Qn_roots_strip hS n z hq
  exact hz (abs_nonpos_iff.mp this)

end RH.JensenHyperbolic
