import Vendor.Whole.Dec24.OpenaiLawBridge.Slice
import YmGapWick.LetterCoupling
import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin
import Vendor.Whole.Dec18.SethWilsonNotes.BrandtLoops
import Vendor.Whole.Dec16.WilsonBessel.WilsonBessel

/-!
# ym_gap's lattice letter at `SU(2)` is the record's Wilson ratio

ym_gap's `YangMills.LatticeLetter.letter (suGauge 1) β` (the mean normalised trace of one link in the weight
`e^{-β price}`, on the submission's gauge type) against the record's class law of one `SU(2)` link
(`RH.ClassGaugeBridge.r1`, `YMCentre.Toy2D.kappa`, `RH.WilsonBessel.mR`).

* `letter_su2_haar`: the letter is `∫ ½ Re tr U · e^{β ½ Re tr U} dU / Z_β` on `sunHaar 2`.
* `letter_su2`, `letter_su2_eq_kappa`, `letter_su2_eq_mR`: it is `r₁(β/2) = κ₁(β) = I₂(β)/I₁(β)`.
* `letter_su2_strictMono`, `existsUnique_letter_su2`: it is strictly increasing, so the coupling with
  `letter⁴ = 1/q` is unique.
* `letter_su2_couplingStar`, `brandt167_cusp_letter`: at twice the record's Hecke-matched coupling it is
  `1/cosh(rapidity q)`, and the cusp Hecke weights of `B₂(167)` lie below its powers.
* `linkKernel_plaquette_su2`: on the tree's `SU(2)` slices a spatial plaquette trace is an eigenfunction of
  `linkKernel β` with eigenvalue `(e^{-β} Z_β)^{3m³} · r₁(β/2)⁴`.

Why it is here: ym_gap's plaquette letters (`kin_plaquette_su`, `relPlaq_eq`) are powers of this letter, so on the
tree's transfer kernel they are powers of the record's Wilson ratio; it gives the uniqueness of the flip coupling at
`SU(2)` that ym_gap's `LetterCoupling` does not have.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenaiLawBridge

open MeasureTheory StatementsV3 YangMills.SpecialUnitary YangMills.LatticeLetter RH.ClassGaugeBridge
open YMCentre.Compactified (halfReTr)

/-- Integrals over `suGauge 1` are integrals over `sunHaar 2`. -/
theorem integral_su2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (suGauge 1).El → E) :
    ∫ g, f g ∂(suGauge 1).probHaar = ∫ U : SUN 2, f (suEquiv 1 U) ∂sunHaar 2 :=
  ((measurePreserving_suMeas 1).integral_comp' f).symm

theorem ret_su2 (U : SUN 2) : ret (suGauge 1) (suEquiv 1 U) = halfReTr U := by
  rw [ret, price_suEquiv, halfReTr]
  push_cast
  ring

theorem linkWeight_su2 (β : ℝ) (U : SUN 2) :
    linkWeight (suGauge 1) β (suEquiv 1 U) = Real.exp (-β) * YMCentre.Toy2D.plaqWeight β U := by
  rw [linkWeight, price_suEquiv, YMCentre.Toy2D.plaqWeight, ← Real.exp_add, halfReTr]
  congr 1
  push_cast
  ring

theorem linkZ_su2 (β : ℝ) : linkZ (suGauge 1) β = Real.exp (-β) * YMCentre.Toy2D.Zβ β := by
  rw [linkZ, integral_su2]
  simp only [linkWeight_su2]
  rw [integral_const_mul, YMCentre.Toy2D.Zβ]

/-- **The `SU(2)` letter on Haar measure**: `letter β = ∫ ½ Re tr U · e^{β ½ Re tr U} dU / Z_β`. -/
theorem letter_su2_haar (β : ℝ) :
    letter (suGauge 1) β =
      (∫ U, halfReTr U * YMCentre.Toy2D.plaqWeight β U ∂sunHaar 2) / YMCentre.Toy2D.Zβ β := by
  rw [letter, linkZ_su2, integral_su2]
  simp only [ret_su2, linkWeight_su2]
  rw [show (fun U : SUN 2 => halfReTr U * (Real.exp (-β) * YMCentre.Toy2D.plaqWeight β U)) =
      fun U => Real.exp (-β) * (halfReTr U * YMCentre.Toy2D.plaqWeight β U) from funext fun U => by ring,
    integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **ym_gap's `SU(2)` letter is the record's Wilson ratio** `r₁(β/2)`, at every `β`. -/
theorem letter_su2 (β : ℝ) : letter (suGauge 1) β = r1 (β / 2) := by
  rw [letter_su2_haar]
  have h := RH.MigdalJoin.wilsonLaw_eq_haar (β / 2) id continuous_id
  rw [show 2 * (β / 2) = β by ring] at h
  simp only [id] at h
  rw [← h, r1, ← RH.WilsonLoops.wilsonLaw_ratio, RH.WilsonLoops.ClassLaw.ratio]
  simp only [RH.WilsonEdgeODE.cu_one]
  rw [(RH.WilsonLoops.wilsonLaw (β / 2)).E_smul 2 (fun θ => Real.cos θ)]
  push_cast
  ring

/-- **ym_gap's `SU(2)` letter is Seth's one-plaquette ratio** `κ₁(β)`. -/
theorem letter_su2_eq_kappa (β : ℝ) : letter (suGauge 1) β = YMCentre.Toy2D.kappa β 1 := by
  rw [letter_su2_haar, YMCentre.Toy2D.kappa]
  simp only [RH.MigdalJoin.chiK_eq_cu, RH.WilsonEdgeODE.cu_one]
  rw [show (fun U : SUN 2 => YMCentre.Toy2D.plaqWeight β U * (2 * halfReTr U)) =
      fun U => 2 * (halfReTr U * YMCentre.Toy2D.plaqWeight β U) from funext fun U => by ring,
    integral_const_mul, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, mul_div_mul_left _ _ two_ne_zero]

/-- **ym_gap's `SU(2)` letter is the Bessel ratio** `mR β = I₂(β)/I₁(β)` for `β > 0`. -/
theorem letter_su2_eq_mR {β : ℝ} (hβ : 0 < β) : letter (suGauge 1) β = RH.WilsonBessel.mR β := by
  rw [letter_su2, RH.WilsonBessel.r1_eq_mR (half_pos hβ), show 2 * (β / 2) = β by ring]

/-- **ym_gap's `SU(2)` letter is strictly increasing in `β`.** -/
theorem letter_su2_strictMono : StrictMono (letter (suGauge 1)) := by
  intro a b h
  rw [letter_su2, letter_su2]
  exact r1_strictMono (by linarith)

/-- **The flip coupling of ym_gap's `SU(2)` letter is unique**: for `q > 1` exactly one `β ≥ 0` has
`letter β ^ 4 = 1/q`. -/
theorem existsUnique_letter_su2 {q : ℝ} (hq : 1 < q) :
    ∃! β : ℝ, 0 ≤ β ∧ letter (suGauge 1) β ^ 4 = q⁻¹ := by
  obtain ⟨β, hβ0, hβ⟩ := YangMills.LetterCoupling.exists_letter_su 1 le_rfl hq
  refine ⟨β, ⟨hβ0, hβ⟩, fun γ hγ => ?_⟩
  have h0 : letter (suGauge 1) 0 = 0 := YangMills.LetterCoupling.letter_zero_su 1 le_rfl
  have hl : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ letter (suGauge 1) x := fun {x} hx => by
    have := letter_su2_strictMono.monotone hx
    rwa [h0] at this
  have he : letter (suGauge 1) γ = letter (suGauge 1) β :=
    (pow_left_inj₀ (hl hγ.1) (hl hβ0) (by norm_num : (4 : ℕ) ≠ 0)).1 (hγ.2.trans hβ.symm)
  exact letter_su2_strictMono.injective he

/-- **At twice the record's Hecke-matched coupling, ym_gap's `SU(2)` letter is `1/cosh(rapidity q)`.** -/
theorem letter_su2_couplingStar {q : ℝ} (hq : 1 < q) :
    letter (suGauge 1) (2 * couplingStar q) = 1 / Real.cosh (RH.BoostRotation.rapidity q) := by
  rw [letter_su2, show 2 * couplingStar q / 2 = couplingStar q by ring]
  exact (couplingStar_spec hq).2

open Matrix in
/-- **The cusp Hecke weights of `B₂(167)` lie below powers of ym_gap's `SU(2)` letter**: for a cusp eigenvector `v`
of the level-167 Brandt matrix at `2` with eigenvalue `λ` and `k ≥ 2`, `|a_k(λ)|/a_k(3) < letter(2β*(2))^k`. -/
theorem brandt167_cusp_letter (v : Fin 15 → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : RH.EsTower.L167data.m ⬝ᵥ v = 0)
    (hev : RH.EsTower.L167data.B 2 *ᵥ v = lam • v) {k : ℕ} (hk : 2 ≤ k) :
    |RH.GapSurvival.heckeSeq (2 : ℝ) lam k| / RH.GapSurvival.heckeSeq (2 : ℝ) 3 k <
      letter (suGauge 1) (2 * couplingStar 2) ^ k := by
  rw [letter_su2, show 2 * couplingStar 2 / 2 = couplingStar 2 by ring]
  exact (RH.BrandtLoops.brandt167_cusp v lam hv hperp hev hk).2

/-- **A spatial plaquette trace is an eigenfunction of the tree's `SU(2)` link kernel with eigenvalue
`(e^{-β} Z_β)^{3m³} · r₁(β/2)⁴`**, on a torus of side at least two and for `β ≥ 0`. -/
theorem linkKernel_plaquette_su2 {m : ℕ+} (hm : 1 < (m : ℕ)) {β : ℝ} (hβ : 0 ≤ β)
    (U : RH.TransferOperator.SliceConfig 2 m) (x : RH.TransferOperator.SliceSite m) {i j : Fin 3} (hij : i < j) :
    ∫ V, (RH.TransferOperator.linkKernel β U V : ℂ) *
        Matrix.trace ((RH.TransferOperator.slicePlaquette V x i j : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)
          ∂(RH.TransferOperator.sliceHaar 2 m) =
      ((Real.exp (-β) * YMCentre.Toy2D.Zβ β : ℝ) : ℂ) ^ ((m : ℕ) ^ 3 * 3) * ((r1 (β / 2) : ℝ) : ℂ) ^ 4 *
        Matrix.trace ((RH.TransferOperator.slicePlaquette U x i j : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := linkKernel_plaquette (n := 1) hm hβ U x hij
  rw [linkZ_su2, letter_su2] at h
  exact h

end RH.OpenaiLawBridge
