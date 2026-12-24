import Vendor.Whole.Dec18.SethWilsonNotes.WilsonTorus
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.Torus

/-!
# Migdal's expansion on the genuine SU(2) lattice, joined to the record's class laws

Seth Schultz's `YMCentre.Toy2D` (his `yang-mills` branch @ `a85548f47b`, ported into `Seth/` with only its imports
renamed and five docstring lines reworded) proves three statements on the concrete Haar measure `sunHaar 2` of SU(2):
- the twisted lattice torus's Migdal expansion, `Z[tw]/Z_β^A = Σ_k (−1)^{k·tw} ĉ_k^A` (`torusZ_div_hasSum`);
- Schur's junction, `∫ χ_k(g A g⁻¹ B) dg = χ_k(A) χ_k(B)/(k + 1)` (`schur_junction_native`);
- Weyl's class formula, `∫ f(½ Re tr U) dU = (2/π) ∫₀^π f(cos θ) sin²θ dθ` (`weyl_class_native`).

His plaquette weight is `e^{β·½ Re tr U}`, so his `β` is twice the record's.

* **His coefficients are the record's Wilson ratios** (`cHat_eq_decayRatio`, `kappa_eq_decayRatio`):
  `ĉ_k(β) = κ_k(β) = W_k(β/2)`. His `J` is the tree's `bJ` (`J_eq_bJ`).
* **Migdal's expansion is ym_gap's 2D torus with the Wilson weights** (`migdal_torus`). The lattice torus with
  `A = (m + 1)(n + 1)` plaquettes, integrated against product Haar measure, has
  `Z/Z_β^A = Z_{TorusTwoD}(A)` for the weights `a_j = W_j(β/2)` of `RH.WilsonTorus.wilsonWeights`.
* **The 't Hooft twist** (`migdal_torus_twisted`): `Z[1]/Z_β^A = Σ_k (−1)ᵏ W_k(β/2)^A`.
* **The lattice torus is confined at the string tension** (`lattice_torus_P_le`). Its time defect at its own period
  is at most `2 W₁(β/2)^{L² − 1} s(1)`.
* **The conjugation average is the Haar Schur integral** (`schur_eq_conjAvg`). For `A, B ∈ SU(2)`,
  `∫ χ_k(g A g⁻¹ B) dg = conjAvg U_k (φ(A), φ(B))`, `φ` the class angle. Here `χ_k = U_k(½ Re tr)`
  (`chiK_eq_cu`, through `cu_eq_chebyshevU`).
* **The one-link class law is the Haar plaquette law** (`wilsonLaw_eq_haar`). For continuous `f`,
  `E_{wilsonLaw β}[f ∘ cos] = ∫ f(½ Re tr U) e^{2β·½ Re tr U} dU / Z_{2β}`.

On the proof path: these put the record's class-law Wilson loops (`RH.WilsonLoops`) and ym_gap's 2D torus
(`RH.WilsonTorus`, `YangMills.TorusTwoD`) on the lattice gauge theory's own Haar measure.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MigdalJoin

open Real MeasureTheory StatementsV3 RH.BoostRotation RH.ClassGaugeBridge RH.WilsonBessel RH.WilsonEdgeODE
  RH.WilsonLoops RH.WilsonTorus YangMills.TorusTwoD
open YMCentre.Compactified (halfReTr classAngle)

/-! ## His coefficients are the record's Wilson ratios -/

/-- **His `J` is the tree's `bJ`**: both are `∫₀^π e^{x cos θ} cos kθ dθ`. -/
theorem J_eq_bJ (β : ℝ) (k : ℕ) : YMCentre.Toy2D.J β k = bJ k β := rfl

/-- **`ĉ_k(β) = W_k(β/2)`**. -/
theorem cHat_eq_decayRatio {β : ℝ} (hβ : 0 < β) (k : ℕ) : YMCentre.Toy2D.cHat β k = decayRatio k (β / 2) := by
  rw [YMCentre.Toy2D.cHat_eq hβ, decayRatio_eq k (half_pos hβ), show 2 * (β / 2) = β by ring]
  rfl

/-- **`κ_k(β) = W_k(β/2)`**: the one-plaquette Haar ratio `E_ν[χ_k]/(k + 1)`. -/
theorem kappa_eq_decayRatio {β : ℝ} (hβ : 0 < β) (k : ℕ) : YMCentre.Toy2D.kappa β k = decayRatio k (β / 2) := by
  rw [YMCentre.Toy2D.kappa_eq_cHat YMCentre.Toy2D.openSU2CharacterStatements, cHat_eq_decayRatio hβ]

/-! ## Migdal's expansion is ym_gap's 2D torus -/

/-- **Migdal's expansion on the lattice torus is `TorusTwoD` with the Wilson weights**: for the `(m + 1) × (n + 1)`
torus with product Haar measure, `Z/Z_β^A = Σ_j W_j(β/2)^A`. -/
theorem migdal_torus {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    YMCentre.Toy2D.torusZ m n β 0 / YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1)) =
      (wilsonWeights (β / 2) (half_pos hβ)).Z ((m + 1) * (n + 1)) := by
  have h := YMCentre.Toy2D.torusZ_div_hasSum m n hβ 0
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul] at h
  simp_rw [cHat_eq_decayRatio hβ] at h
  exact h.tsum_eq.symm

/-- **The 't Hooft twist**: `Z[1]/Z_β^A = Σ_k (−1)ᵏ W_k(β/2)^A`. -/
theorem migdal_torus_twisted {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    HasSum (fun k => (-1) ^ k * decayRatio k (β / 2) ^ ((m + 1) * (n + 1)))
      (YMCentre.Toy2D.torusZ m n β 1 / YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1))) := by
  have h := YMCentre.Toy2D.torusZ_div_hasSum m n hβ 1
  simp only [ZMod.val_one, mul_one] at h
  simp_rw [cHat_eq_decayRatio hβ] at h
  exact h

/-- The normalised lattice partition function of the `L × T` torus, `L, T ≥ 1`. -/
def latticeZ (β : ℝ) (L T : ℕ) : ℝ :=
  YMCentre.Toy2D.torusZ (L - 1) (T - 1) β 0 / YMCentre.Toy2D.Zβ β ^ (L * T)

theorem latticeZ_eq {β : ℝ} (hβ : 0 < β) {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) :
    latticeZ β L T = (wilsonWeights (β / 2) (half_pos hβ)).Zt L T := by
  have h := migdal_torus hβ (L - 1) (T - 1)
  rw [Nat.sub_add_cancel hL, Nat.sub_add_cancel hT] at h
  unfold latticeZ
  exact h

/-- **The lattice torus is confined at the string tension**: its time defect at its own period,
`2 log Z(L × L) − log Z(L × 2L)`, is at most `2 W₁(β/2)^{L² − 1} s(1)`. -/
theorem lattice_torus_P_le {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L) :
    2 * Real.log (latticeZ β L L) - Real.log (latticeZ β L (2 * L)) ≤
      2 * (decayRatio 1 (β / 2) ^ (L * L - 1) * (wilsonWeights (β / 2) (half_pos hβ)).s 1) := by
  rw [latticeZ_eq hβ hL hL, latticeZ_eq hβ hL (by omega)]
  exact (wilsonWeights (β / 2) (half_pos hβ)).P_le hL

/-! ## The conjugation average is the Haar Schur integral -/

/-- **The tree's `U_k` is Mathlib's Chebyshev `U`**. -/
theorem cu_eq_chebyshevU (c : ℝ) : ∀ k : ℕ, cu k c = (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval c
  | 0 => by simp [cu_zero, Polynomial.Chebyshev.U_zero]
  | 1 => by simp [cu_one, Polynomial.Chebyshev.U_one]
  | k + 2 => by
    have h0 := cu_eq_chebyshevU c k
    have h1 := cu_eq_chebyshevU c (k + 1)
    rw [cu_succ_succ, h0, h1, show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
      Polynomial.Chebyshev.U_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    push_cast
    ring

/-- **His character is the tree's**: `χ_k(U) = U_k(½ Re tr U)`. -/
theorem chiK_eq_cu (k : ℕ) (U : SUN 2) : YMCentre.Toy2D.chiK k U = cu k (halfReTr U) := by
  rw [YMCentre.Toy2D.chiK, cu_eq_chebyshevU]

theorem cos_classAngle (U : SUN 2) : Real.cos (classAngle U) = halfReTr U := by
  have h := YMCentre.Toy2D.abs_halfReTr_le U
  exact cos_arccos (abs_le.1 h).1 (abs_le.1 h).2

/-- **The conjugation average is the Haar Schur integral**: `∫ χ_k(g A g⁻¹ B) dg = conjAvg U_k (φ(A), φ(B))`. -/
theorem schur_eq_conjAvg (k : ℕ) (A B : SUN 2) :
    ∫ g, YMCentre.Toy2D.chiK k (g * A * g⁻¹ * B) ∂(sunHaar 2) = conjAvg (cu k) (classAngle A) (classAngle B) := by
  rw [YMCentre.Toy2D.schur_junction_native, conjAvg_cu, cos_classAngle, cos_classAngle, chiK_eq_cu, chiK_eq_cu]

/-! ## The one-link class law is the Haar plaquette law -/

/-- **The one-link class law is the Haar plaquette law**: for continuous `f`,
`E_{wilsonLaw β}[f ∘ cos] = ∫ f(½ Re tr U) e^{2β·½ Re tr U} dU / Z_{2β}`. -/
theorem wilsonLaw_eq_haar (β : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (wilsonLaw β).E (fun θ => f (Real.cos θ)) =
      (∫ U, f (halfReTr U) * YMCentre.Toy2D.plaqWeight (2 * β) U ∂(sunHaar 2)) / YMCentre.Toy2D.Zβ (2 * β) := by
  have hn := YMCentre.Toy2D.weyl_class_native (fun x => f x * Real.exp (2 * β * x)) (by fun_prop)
  have hd := YMCentre.Toy2D.weyl_class_native (fun x => Real.exp (2 * β * x)) (by fun_prop)
  have hZ : YMCentre.Toy2D.Zβ (2 * β) = (2 / π) * classZ β := by
    unfold YMCentre.Toy2D.Zβ YMCentre.Toy2D.plaqWeight classZ classWeight
    rw [hd]
  have hN : (∫ U, f (halfReTr U) * YMCentre.Toy2D.plaqWeight (2 * β) U ∂(sunHaar 2)) =
      (2 / π) * ∫ θ in (0 : ℝ)..π, f (Real.cos θ) * classWeight β θ := by
    unfold YMCentre.Toy2D.plaqWeight classWeight
    rw [hn]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    simp only
    ring
  rw [hZ, hN]
  show (∫ θ in (0 : ℝ)..π, f (Real.cos θ) * classWeight β θ) / classZ β = _
  have hpi : (2 / π : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpi]

end RH.MigdalJoin
#print axioms RH.MigdalJoin.J_eq_bJ
#print axioms RH.MigdalJoin.cHat_eq_decayRatio
#print axioms RH.MigdalJoin.kappa_eq_decayRatio
#print axioms RH.MigdalJoin.migdal_torus
#print axioms RH.MigdalJoin.migdal_torus_twisted
#print axioms RH.MigdalJoin.latticeZ_eq
#print axioms RH.MigdalJoin.lattice_torus_P_le
#print axioms RH.MigdalJoin.cu_eq_chebyshevU
#print axioms RH.MigdalJoin.chiK_eq_cu
#print axioms RH.MigdalJoin.cos_classAngle
#print axioms RH.MigdalJoin.schur_eq_conjAvg
#print axioms RH.MigdalJoin.wilsonLaw_eq_haar
