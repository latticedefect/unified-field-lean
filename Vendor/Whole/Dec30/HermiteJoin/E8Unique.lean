import Vendor.Whole.Dec30.HermiteJoin.Cold
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.EqualityCaseVanishing
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Scale
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.ScaledMagic
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.IntegralA
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.IneqA
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.LaplaceA.Basic
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.LaplaceB.Basic
import Vendor.Whole.Dec24.WittSixteen.SP8.DualSelf
import Vendor.Whole.Dec24.WittEight.Mordell
import Vendor.Whole.Dec24.WittSixteen.ThetaEight

/-!
# In dimension 8 the extremal lattice is `E8`: the equality case of Viazovska's bound, wired to the rank-8 classification

Tom 2026-12-30: "Close the E8 case. Use the port's equality-case lemmas with the dim-8 magic function to make the lattice even,
then the tree's rank-8 classification".

`Hermite.lean` proved that every lattice of `ℝ⁸` of covolume 1 has a nonzero vector of length at most `√2`, and left open that
the lattices at the bound are `E8`. Math Inc's dimension-8 proof gives the density, not uniqueness. Here uniqueness among
lattices follows from three things the tree has:

1. **The equality case of Cohn–Elkies** (the port's `tight_forces_of_sub_re_eq_zero`, written for every dimension and used by
   the port only in dimension 24). The lattice packing of a lattice of covolume 1 and minimum `√2`, scaled to separation 1, has
   density `16 · vol(ball(1/2))`, which is exactly the tightness the lemma asks for, so the real part of the magic function
   vanishes at every nonzero lattice vector (**`g_re_zero_of_extremal`**; `g` is real-valued).
2. **Where the magic function vanishes.** For `u = ‖x‖² > 2` the port has `g = (π/2160) sin²(πu/2) ∫₀^∞ A(t) e^{−πut} dt` with
   `A(t) < 0` (`gRadial_eq_integral_A`, `A_neg`); the integral is a convergent integral of a negative function, so it is
   negative (**`integral_A_exp_neg`**, from the port's two Laplace convergence lemmas), and `g` vanishes there only where
   `sin(πu/2) = 0`, at even `u` (**`even_of_gRadial_re_eq_zero`**). So every vector of the lattice has even squared length
   (**`even_of_extremal`**).
3. **The classification.** An even lattice of covolume 1 is self-dual (the port's rank-8 copy,
   `dualLattice_eq_of_integral_unimodular`), so, rescaled to the tree's convention `x · x ∈ 4ℤ`, it is even unimodular, and the
   tree's Mordell theorem `RH.WittEight.mordellR8` makes it `E8` (**`isometric_of_even_unimodular`**). The rescaling `toE` is
   `RH.WittSixteen.Eight.embRL` (`x ↦ x/√2`) as a linear equivalence; its inner product is `inner_embRL`, used by name.

* **`e8_extremal_iff`**: a lattice of `ℝ⁸` of covolume 1 has every nonzero vector of length at least `√2` **exactly when it is
  isometric to `E8`**. With `Hermite.lean`, read together: among lattices of covolume 1 the bound `‖v‖² ≤ 2` is reached by `E8` and,
  up to isometry, by nothing else (`γ₈` itself is not defined in Lean).
* **`twin_extremal_four`**: in the twin problem at `c = 4`, every primary at `Δ ≥ 1` exactly for a charge lattice isometric to `E8`
  (`e8_extremal_iff` with `‖x‖² ≥ 2` written as `Δ ≥ 1`).
* **`e8_coldest`**, **`e8_coldest_iff`**: every lattice of `ℝ⁸` of covolume 1 not isometric to `E8` has a larger partition function
  than `E8` for all large `β` (the threshold depends on the lattice), and a lattice of covolume 1 fails to lie strictly above `E8`
  at low temperature exactly when it is isometric to `E8`.

**What it does not say.** The statements are about lattices. That every periodic packing of `ℝ⁸` at the optimal density is a
lattice packing (its centres one translate of one lattice) is not proved here; the port has that step only in dimension 24, from
the distance spectrum and its global rigidity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HermiteJoin

open Real MeasureTheory Metric Filter
open scoped ENNReal Pointwise RealInnerProductSpace FourierTransform SchwartzMap

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-! ## 1. Where the magic function vanishes past `√2` -/

section Zeros

open SPPort.MagicFunction.g.CohnElkies

/-- `A(t) e^{−πut}` is integrable on `(0, ∞)` for `u > 2` (the real parts of the port's two Laplace integrands). -/
theorem integrableOn_A_exp {u : ℝ} (hu : 2 < u) :
    IntegrableOn (fun t : ℝ => A t * Real.exp (-π * u * t)) (Set.Ioi 0) := by
  have ha := (IntegralReps.aLaplaceIntegral_convergent (u := u) hu)
  have hb := (IntegralReps.bLaplaceIntegral_convergent (u := u) hu)
  have hre : IntegrableOn (fun t : ℝ => -(IntegralReps.aLaplaceIntegrand u t).re -
      (36 / π ^ 2) * (IntegralReps.bLaplaceIntegrand u t).re) (Set.Ioi 0) :=
    (MeasureTheory.Integrable.re ha).neg.sub ((MeasureTheory.Integrable.re hb).const_mul _)
  refine hre.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [IntegralReps.aLaplaceIntegrand, IntegralReps.bLaplaceIntegrand, A, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
  ring

/-- **The Laplace integral of `A` is negative** for `u > 2`. -/
theorem integral_A_exp_neg {u : ℝ} (hu : 2 < u) : ∫ t in Set.Ioi (0 : ℝ), A t * Real.exp (-π * u * t) < 0 := by
  have hint := integrableOn_A_exp hu
  have hpos : 0 < ∫ t in Set.Ioi (0 : ℝ), -(A t * Real.exp (-π * u * t)) := by
    refine MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint.neg |>.2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (neg_pos.2 (mul_neg_of_neg_of_pos (A_neg ht) (Real.exp_pos _))).le
    · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (-fun t => A t * Real.exp (-π * u * t)) := by
        intro t ht
        simp only [Function.mem_support, Pi.neg_apply]
        exact (neg_pos.2 (mul_neg_of_neg_of_pos (A_neg ht) (Real.exp_pos _))).ne'
      rw [Set.inter_eq_right.2 hsub]
      simp
  rw [integral_neg] at hpos
  linarith

private lemma integral_Ioi_ofReal_mul_exp' (u : ℝ) (f : ℝ → ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Real.exp (-π * u * t)) =
      ((∫ t in Set.Ioi (0 : ℝ), f t * Real.exp (-π * u * t) : ℝ) : ℂ) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  change (∫ t : ℝ, (f t : ℂ) * Real.exp (-π * u * t) ∂ μ) =
    ((∫ t : ℝ, f t * Real.exp (-π * u * t) ∂ μ : ℝ) : ℂ)
  simpa [Complex.ofReal_mul, mul_left_comm, mul_comm, mul_assoc] using
    (integral_ofReal (μ := μ) (𝕜 := ℂ) (f := fun t : ℝ => f t * Real.exp (-π * u * t)))

/-- `Re g(u) = (π/2160) sin²(πu/2) ∫ A(t) e^{−πut} dt` for `u > 2`. -/
theorem gRadial_re_eq {u : ℝ} (hu : 2 < u) :
    (gRadial u).re = (π / 2160) * Real.sin (π * u / 2) ^ 2 * ∫ t in Set.Ioi (0 : ℝ), A t * Real.exp (-π * u * t) := by
  rw [gRadial_eq_integral_A hu, integral_Ioi_ofReal_mul_exp' u A]
  have h1 : ((π : ℂ) / 2160) = ((π / 2160 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The magic function vanishes past `√2` only at even squared lengths**: `u > 2` and `Re g(u) = 0` give `u = 2k`. -/
theorem even_of_gRadial_re_eq_zero {u : ℝ} (hu : 2 < u) (h : (gRadial u).re = 0) : ∃ k : ℕ, u = 2 * k := by
  rw [gRadial_re_eq hu] at h
  have hI := integral_A_exp_neg hu
  have hs2 : Real.sin (π * u / 2) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (by positivity)
      · exact h2
    · exact absurd h1 hI.ne
  have hs : Real.sin (π * u / 2) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hs2
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
  have hu' : u = 2 * n := by
    have hπ := Real.pi_pos
    have : (n : ℝ) * π * 2 = π * u := by linarith
    nlinarith
  have hn0 : (0 : ℤ) ≤ n := by
    have : (0 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine ⟨n.toNat, ?_⟩
  rw [hu']
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hn0).symm

end Zeros

/-! ## 2. The equality case: the magic function vanishes on an extremal lattice -/

/-- `16 · vol(ball(0, 1/2)) = vol(ball(0, √2/2))` in `ℝ⁸`. -/
theorem sixteen_mul_volume_ball_half :
    (16 : ℝ≥0∞) * volume (ball (0 : ℝ⁸) (1 / 2)) = volume (ball (0 : ℝ⁸) (Real.sqrt 2 / 2)) := by
  rw [Measure.addHaar_ball volume (0 : ℝ⁸) (r := 1 / 2) (by norm_num),
    Measure.addHaar_ball volume (0 : ℝ⁸) (r := Real.sqrt 2 / 2) (by positivity), finrank_euclideanSpace_fin, ← mul_assoc]
  congr 1
  have h2 : (Real.sqrt 2 / 2) ^ 8 = 1 / 16 := by
    rw [div_pow, show Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 by ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h2, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **On a lattice of covolume 1 and minimum `√2` the magic function vanishes at every nonzero vector**: the equality case of
the Cohn–Elkies bound (the port's `tight_forces_of_sub_re_eq_zero`), for the lattice packing scaled to separation 1. -/
theorem g_re_zero_of_extremal (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1) (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖) :
    ∀ v ∈ L, v ≠ 0 → (SPPort.g v).re = 0 := by
  have hd : (0 : ℕ) < 8 := by norm_num
  have hs2 : 0 < Real.sqrt 2 := by positivity
  set P := latPack L (Real.sqrt 2) hs2 hmin with hPdef
  set c : ℝ := (Real.sqrt 2)⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 hs2
  set S := SPPort.PeriodicSpherePacking.scale P hc with hSdef
  have hSep : S.separation = 1 := by
    show c * Real.sqrt 2 = 1
    rw [hcdef, inv_mul_cancel₀ hs2.ne']
  have hcen : S.centers = c • (L : Set ℝ⁸) := rfl
  have h0mem : (0 : ℝ⁸) ∈ S.centers := by
    rw [hcen]; exact ⟨0, L.zero_mem, smul_zero c⟩
  have : Nonempty S.centers := ⟨⟨0, h0mem⟩⟩
  -- The density of `S` is the optimum, `16 · vol(ball(0, 1/2))`.
  have hS : S.density = (16 : ℝ≥0∞) * volume (ball (0 : ℝ⁸) (1 / 2)) := by
    rw [hSdef, SPPort.SpherePacking.Dim24.PeriodicSpherePacking.scale_density, hPdef, latPack_density hd, hU, sixteen_mul_volume_ball_half]
    simp
  -- A fundamental domain.
  let b : Module.Basis (Fin 8) ℤ ↥S.lattice :=
    ((ZLattice.module_free ℝ S.lattice).chooseBasis).reindex (S.basis_index_equiv)
  let D : Set ℝ⁸ := ZSpan.fundamentalDomain (Module.Basis.ofZLatticeBasis ℝ S.lattice b)
  have hD_isBounded : Bornology.IsBounded D := by
    simpa [D] using (ZSpan.fundamentalDomain_isBounded (Module.Basis.ofZLatticeBasis ℝ S.lattice b))
  have hD_unique_covers : ∀ x, ∃! g : S.lattice, g +ᵥ x ∈ D := by
    simpa [D] using (S.fundamental_domain_unique_covers b)
  -- `numReps' / covol = 16`.
  set cov : ℝ := ZLattice.covolume S.lattice (volume : Measure ℝ⁸)
  have hcov_pos : 0 < cov := ZLattice.covolume_pos S.lattice (volume : Measure ℝ⁸)
  have hvol_ne_zero : volume (ball (0 : ℝ⁸) (1 / 2 : ℝ)) ≠ 0 :=
    (measure_ball_pos volume (0 : ℝ⁸) (by norm_num)).ne'
  have hvol_ne_top : volume (ball (0 : ℝ⁸) (1 / 2 : ℝ)) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hvol_toReal_ne_zero : (volume (ball (0 : ℝ⁸) (1 / 2 : ℝ))).toReal ≠ 0 :=
    (ENNReal.toReal_ne_zero).2 ⟨hvol_ne_zero, hvol_ne_top⟩
  have hDensity_formula :
      S.density = (S.numReps : ENNReal) * volume (ball (0 : ℝ⁸) (1 / 2 : ℝ)) / (Real.toNNReal cov) := by
    simp [cov, hSep, ENat.toENNReal_coe, S.density_eq' hd]
  have hNumReps_ratio_real : (S.numReps' hd hD_isBounded : ℝ) / cov = 16 := by
    have hEqENN :
        (S.numReps : ENNReal) * volume (ball (0 : ℝ⁸) (1 / 2 : ℝ)) / (Real.toNNReal cov) =
          (16 : ℝ≥0∞) * volume (ball (0 : ℝ⁸) (1 / 2 : ℝ)) := by
      rw [← hDensity_formula, hS]
    have hEqReal := congrArg ENNReal.toReal hEqENN
    have hcov_toNNReal : (Real.toNNReal cov : ℝ) = cov := Real.coe_toNNReal _ hcov_pos.le
    have hEqReal' :
        ((S.numReps : ℝ) * (volume (ball (0 : ℝ⁸) (1 / 2 : ℝ))).toReal) / cov =
          16 * (volume (ball (0 : ℝ⁸) (1 / 2 : ℝ))).toReal := by
      simpa [hcov_toNNReal] using hEqReal
    have hEqReal'' :
        ((S.numReps : ℝ) / cov) * (volume (ball (0 : ℝ⁸) (1 / 2 : ℝ))).toReal =
          16 * (volume (ball (0 : ℝ⁸) (1 / 2 : ℝ))).toReal := by
      rw [div_mul_eq_mul_div, mul_comm (S.numReps : ℝ)] at *
      simpa [mul_comm] using hEqReal'
    have hRatio : (S.numReps : ℝ) / cov = 16 := mul_right_cancel₀ hvol_toReal_ne_zero hEqReal''
    have hNum : S.numReps = S.numReps' hd hD_isBounded := S.numReps_eq_numReps' hd hD_isBounded hD_unique_covers
    simpa [hNum] using hRatio
  -- The magic function's two values at `0`.
  have hf0 : (SPPort.SpherePacking.scaledMagic 0).re = 1 := by
    rw [SPPort.SpherePacking.scaledMagic_zero]; simp
  have hF0 : (𝓕 (SPPort.SpherePacking.scaledMagic : 𝓢(ℝ⁸, ℂ)) 0).re = 1 / 16 := by
    rw [RH.PackingJoins.fourier_scaledMagic_zero]; norm_num
  have hTight :
      (S.numReps' hd hD_isBounded : ℝ) * (SPPort.SpherePacking.scaledMagic 0).re =
        (S.numReps' hd hD_isBounded : ℝ) ^ 2 * (𝓕 (SPPort.SpherePacking.scaledMagic : 𝓢(ℝ⁸, ℂ)) 0).re / cov := by
    have hN : (S.numReps' hd hD_isBounded : ℝ) = 16 * cov := (div_eq_iff hcov_pos.ne').1 hNumReps_ratio_real
    rw [hf0, hF0, hN]
    field_simp
  have hvan := SPPort.SpherePacking.CohnElkies.tight_forces_of_sub_re_eq_zero
    (P := S) (D := D) (f := (SPPort.SpherePacking.scaledMagic : 𝓢(ℝ⁸, ℂ)))
    (hRealFourier := SPPort.SpherePacking.scaledMagic_real_fourier')
    (hCohnElkies₁ := SPPort.SpherePacking.scaledMagic_cohnElkies₁')
    (hCohnElkies₂ := SPPort.SpherePacking.scaledMagic_cohnElkies₂')
    (hP := hSep) (hD_unique_covers := hD_unique_covers) (hD_isBounded := hD_isBounded) (hd := hd)
    (hTight := by simpa [cov] using hTight)
  intro v hv hv0
  have hvmem : c • v ∈ S.centers := by rw [hcen]; exact Set.smul_mem_smul_set hv
  have hne : (⟨c • v, hvmem⟩ : S.centers) ≠ ⟨0, h0mem⟩ := by
    intro h
    have := congrArg Subtype.val h
    simp only at this
    exact hv0 ((smul_eq_zero.1 this).resolve_left hc.ne')
  have h := hvan ⟨c • v, hvmem⟩ ⟨0, h0mem⟩ hne
  simp only [sub_zero] at h
  rw [RH.PackingJoins.scaledMagic_apply, smul_smul, hcdef, mul_inv_cancel₀ hs2.ne', one_smul] at h
  exact h

/-- **An extremal lattice of `ℝ⁸` is even**: every vector of a lattice of covolume 1 and minimum `√2` has even squared length. -/
theorem even_of_extremal (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1) (hmin : ∀ v ∈ L, v ≠ 0 → Real.sqrt 2 ≤ ‖v‖) :
    ∀ v ∈ L, ∃ n : ℕ, ‖v‖ ^ 2 = 2 * n := by
  intro v hv
  by_cases hv0 : v = 0
  · exact ⟨0, by simp [hv0]⟩
  have hg := g_re_zero_of_extremal L hU hmin v hv hv0
  rw [SPPort.MagicFunction.g.CohnElkies.g_apply_eq_gRadial_norm_sq] at hg
  have h2 : 2 ≤ ‖v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg 2) (hmin v hv hv0) 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  rcases eq_or_lt_of_le h2 with h | h
  · exact ⟨1, by rw [← h]; norm_num⟩
  · exact even_of_gRadial_re_eq_zero h hg

/-! ## 3. From an even lattice of covolume 1 to `E8`, through the rank-8 classification -/

/-- `x ↦ x/√2`, from `ℝ⁸` with the form `½ x · y` (the tree's convention for `E8`) to `EuclideanSpace ℝ (Fin 8)`. -/
def toE : (Fin 8 → ℝ) ≃ₗ[ℝ] ℝ⁸ :=
  (LinearEquiv.smulOfNeZero ℝ (Fin 8 → ℝ) (Real.sqrt 2)⁻¹ (inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num)))).trans
    (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm

theorem toE_apply (x : Fin 8 → ℝ) (i : Fin 8) : toE x i = (Real.sqrt 2)⁻¹ * x i := rfl

/-- `toE` is the tree's `RH.WittSixteen.Eight.embRL`. -/
theorem toE_eq_embRL (x : Fin 8 → ℝ) : toE x = RH.WittSixteen.Eight.embRL x := rfl

theorem inner_toE (x y : Fin 8 → ℝ) : ⟪toE x, toE y⟫ = (x ⬝ᵥ y) / 2 := by
  rw [toE_eq_embRL, toE_eq_embRL]
  exact RH.WittSixteen.Eight.inner_embRL x y

/-- The lattice `L` read in the tree's convention: `{x : x/√2 ∈ L}`. -/
def ofE (L : Submodule ℤ ℝ⁸) : AddSubgroup (Fin 8 → ℝ) :=
  L.toAddSubgroup.comap (toE : (Fin 8 → ℝ) →+ ℝ⁸)

theorem mem_ofE {L : Submodule ℤ ℝ⁸} {x : Fin 8 → ℝ} : x ∈ ofE L ↔ toE x ∈ L := Iff.rfl

/-- **An even lattice of `ℝ⁸` of covolume 1 is even unimodular in the tree's convention.** -/
theorem isEvenUnimodular_ofE (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1) (hE : ∀ v ∈ L, ∃ n : ℕ, ‖v‖ ^ 2 = 2 * n) :
    RH.GlobalShtuka.IsEvenUnimodular (ofE L) := by
  have hInt : SPPort.SpherePacking.Rank8.Integral L :=
    SPPort.SpherePacking.Rank8.integral_of_evenNormSq L hE
  have hdual : SPPort.SpherePacking.Rank8.Uniqueness.RigidityClassify.DualLattice L = L :=
    SPPort.SpherePacking.Rank8.Uniqueness.RigidityClassify.dualLattice_eq_of_integral_unimodular L hInt hU
  have hdot : ∀ x y : Fin 8 → ℝ, x ⬝ᵥ y = 2 * ⟪toE x, toE y⟫ := fun x y => by rw [inner_toE]; ring
  refine ⟨fun x hx => ?_, fun x => ⟨fun h => ?_, fun hx y hy => ?_⟩⟩
  · obtain ⟨n, hn⟩ := hE _ (mem_ofE.1 hx)
    refine ⟨n, ?_⟩
    rw [hdot, real_inner_self_eq_norm_sq, hn]
    push_cast
    ring
  · rw [mem_ofE, ← hdual]
    refine (LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝ⁸ : LinearMap.BilinForm ℝ ℝ⁸))).2 fun y' hy' => ?_
    have hy : toE.symm y' ∈ ofE L := by rw [mem_ofE, LinearEquiv.apply_symm_apply]; exact hy'
    obtain ⟨z, hz⟩ := h _ hy
    rw [hdot, LinearEquiv.apply_symm_apply] at hz
    refine (Submodule.mem_one).2 ⟨z, ?_⟩
    simp only [innerₗ_apply_apply, algebraMap_int_eq, eq_intCast]
    linarith
  · obtain ⟨m, hm⟩ := hInt _ _ (mem_ofE.1 hx) (mem_ofE.1 hy)
    exact ⟨m, by rw [hdot, hm]⟩

/-- A linear map preserving `x · y` carries `toE` to an isometry of `ℝ⁸`. -/
theorem inner_conj (k : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ)) (hk : ∀ x y, k x ⬝ᵥ k y = x ⬝ᵥ y) (u v : ℝ⁸) :
    ⟪(toE.symm.trans (k.trans toE)) u, (toE.symm.trans (k.trans toE)) v⟫ = ⟪u, v⟫ := by
  simp only [LinearEquiv.trans_apply]
  rw [inner_toE, hk, ← inner_toE, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Two even lattices of `ℝ⁸` of covolume 1 are isometric**, by the tree's Mordell theorem. -/
theorem isometric_of_even_unimodular (L M : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology M] [IsZLattice ℝ M] (hUL : ZLattice.covolume L = 1) (hEL : ∀ v ∈ L, ∃ n : ℕ, ‖v‖ ^ 2 = 2 * n)
    (hUM : ZLattice.covolume M = 1) (hEM : ∀ v ∈ M, ∃ n : ℕ, ‖v‖ ^ 2 = 2 * n) :
    ∃ e : ℝ⁸ ≃ᵢ ℝ⁸, e '' (L : Set ℝ⁸) = (M : Set ℝ⁸) := by
  obtain ⟨gL, hgL, hL⟩ := RH.WittEight.mordellR8 (isEvenUnimodular_ofE L hUL hEL).1 (isEvenUnimodular_ofE L hUL hEL).2
  obtain ⟨gM, hgM, hM⟩ := RH.WittEight.mordellR8 (isEvenUnimodular_ofE M hUM hEM).1 (isEvenUnimodular_ofE M hUM hEM).2
  set k : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) := gL.symm.trans gM with hkdef
  have hgLs : ∀ x y, gL.symm x ⬝ᵥ gL.symm y = x ⬝ᵥ y := fun x y => by
    rw [← hgL, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hk : ∀ x y, k x ⬝ᵥ k y = x ⬝ᵥ y := fun x y => by
    simp only [hkdef, LinearEquiv.trans_apply]; rw [hgM, hgLs]
  -- `k` carries `ofE L` onto `ofE M`.
  have hkmap : ∀ a, a ∈ ofE L ↔ k a ∈ ofE M := by
    intro a
    rw [hL, hM]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, by simp [hkdef]⟩
    · rintro ⟨b, hb, hbe⟩
      refine ⟨b, hb, ?_⟩
      have : gM b = gM (gL.symm a) := by simpa [hkdef] using hbe
      have hb' := gM.injective this
      simp [hb']
  set Φ : ℝ⁸ ≃ₗ[ℝ] ℝ⁸ := toE.symm.trans (k.trans toE) with hΦ
  refine ⟨(Φ.isometryOfInner (inner_conj k hk)).toIsometryEquiv, ?_⟩
  ext y
  simp only [Set.mem_image, LinearIsometryEquiv.coe_toIsometryEquiv, LinearEquiv.coe_isometryOfInner, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have ha : toE.symm x ∈ ofE L := by rw [mem_ofE, LinearEquiv.apply_symm_apply]; exact hx
    have := (hkmap _).1 ha
    rw [mem_ofE] at this
    simpa [hΦ] using this
  · intro hy
    have hb : toE.symm y ∈ ofE M := by rw [mem_ofE, LinearEquiv.apply_symm_apply]; exact hy
    obtain ⟨a, ha⟩ := k.surjective (toE.symm y)
    refine ⟨toE a, (hkmap a).2 (ha ▸ hb), ?_⟩
    simp only [hΦ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [ha, LinearEquiv.apply_symm_apply]

/-! ## 4. The extremal lattice of `ℝ⁸` is `E8` -/

/-- `E8` is even. -/
theorem e8_even : ∀ v ∈ SPPort.E8Lattice, ∃ n : ℕ, ‖v‖ ^ 2 = 2 * n :=
  even_of_extremal SPPort.E8Lattice e8_covolume e8_norm_ge

/-- **The extremal lattices of `ℝ⁸` are `E8`**: a lattice of covolume 1 has every nonzero vector of length at least `√2`
exactly when it is isometric to `E8`. -/
theorem e8_extremal_iff (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L] (hU : ZLattice.covolume L = 1) :
    (∀ w ∈ L, w ≠ 0 → Real.sqrt 2 ≤ ‖w‖) ↔ ∃ e : ℝ⁸ ≃ᵢ ℝ⁸, e '' (L : Set ℝ⁸) = (SPPort.E8Lattice : Set ℝ⁸) := by
  constructor
  · intro h
    exact isometric_of_even_unimodular L SPPort.E8Lattice hU (even_of_extremal L hU h) e8_covolume e8_even
  · rintro ⟨e, he⟩ w hw hw0
    have hew : e w ∈ (SPPort.E8Lattice : Set ℝ⁸) := by rw [← he]; exact Set.mem_image_of_mem e hw
    have he0 : e 0 ∈ (SPPort.E8Lattice : Set ℝ⁸) := by rw [← he]; exact Set.mem_image_of_mem e L.zero_mem
    have hne : e w - e 0 ≠ 0 := sub_ne_zero.2 fun h0 => hw0 (e.injective h0)
    have h2 := e8_norm_ge _ (SPPort.E8Lattice.sub_mem hew he0) hne
    rwa [← dist_eq_norm, e.dist_eq, dist_zero_right] at h2

/-- **Every other lattice of covolume 1 has a nonzero vector shorter than `√2`.** -/
theorem exists_short_of_not_e8 (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1)
    (hL : ¬ ∃ e : ℝ⁸ ≃ᵢ ℝ⁸, e '' (L : Set ℝ⁸) = (SPPort.E8Lattice : Set ℝ⁸)) :
    ∃ w ∈ L, w ≠ 0 ∧ ‖w‖ < Real.sqrt 2 := by
  rw [← e8_extremal_iff L hU] at hL
  push Not at hL
  exact hL

/-- `1 ≤ Δ(x)` exactly when `√2 ≤ ‖x‖`. -/
theorem one_le_dimOf_iff (x : ℝ⁸) : 1 ≤ dimOf x ↔ Real.sqrt 2 ≤ ‖x‖ := by
  unfold dimOf
  rw [← pow_le_pow_iff_left₀ (Real.sqrt_nonneg 2) (norm_nonneg x) two_ne_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro h <;> linarith

/-- **The extremal theory at `c = 4` is `E8`**: every primary at `Δ ≥ 1` exactly for a charge lattice isometric to `E8`. -/
theorem twin_extremal_four (Γ : Submodule ℤ ℝ⁸) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hU : ZLattice.covolume Γ = 1) :
    (∀ x ∈ Γ, x ≠ 0 → 1 ≤ dimOf x) ↔ ∃ e : ℝ⁸ ≃ᵢ ℝ⁸, e '' (Γ : Set ℝ⁸) = (SPPort.E8Lattice : Set ℝ⁸) := by
  rw [← e8_extremal_iff Γ hU]
  simp only [one_le_dimOf_iff]

/-- **`E8` lies below every other lattice at low temperature**: every lattice of `ℝ⁸` of covolume 1 not isometric to `E8` has a
larger partition function for all large `β`, with a threshold that depends on the lattice. -/
theorem e8_coldest (Γ : Submodule ℤ ℝ⁸) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hU : ZLattice.covolume Γ = 1)
    (hΓ : ¬ ∃ e : ℝ⁸ ≃ᵢ ℝ⁸, e '' (Γ : Set ℝ⁸) = (SPPort.E8Lattice : Set ℝ⁸)) :
    ∀ᶠ β in atTop, twinZ SPPort.E8Lattice β < twinZ Γ β := by
  obtain ⟨w, hw, hw0, hws⟩ := exists_short_of_not_e8 Γ hU hΓ
  exact e8_coldest_of_short Γ hw hw0 hws

/-- **The cold minimum in dimension 8 is exactly `E8`.** -/
theorem e8_coldest_iff (Γ : Submodule ℤ ℝ⁸) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hU : ZLattice.covolume Γ = 1) :
    (∃ e : ℝ⁸ ≃ᵢ ℝ⁸, e '' (Γ : Set ℝ⁸) = (SPPort.E8Lattice : Set ℝ⁸)) ↔
      ¬ ∀ᶠ β in atTop, twinZ SPPort.E8Lattice β < twinZ Γ β := by
  constructor
  · rintro ⟨e, he⟩ h
    obtain ⟨β, hβ⟩ := h.exists
    rw [twinZ_eq_of_isometric Γ _ e he β] at hβ
    exact lt_irrefl _ hβ
  · intro h
    by_contra hΓ
    exact h (e8_coldest Γ hU hΓ)

end RH.HermiteJoin
