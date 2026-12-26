import Vendor.Whole.Dec25.ZetaDirac.ScalarSpectrum
import Vendor.Whole.Nov03.FillDeBruijn
import Vendor.P2M.Theorems.Thm_Zeta23_thmA0
import Vendor.P2M.Definitions.Def_Zeta23_Statement_SeamClosed

/-!
# Simple zeros are the eigenvalues of Laugesen's operator without a Jordan chain; at least a third of them (2026-12-25)

Tom: "Build the bridge", "Prove multiplicity one ⇔ Ξ′ ≠ 0, then join thmA0 to exists_chain_iff".

* `deriv_xiLine_zOf`: at a nontrivial zero `ρ = ½ + iz` of `ζ`,
  `Ξ′(z) = ρ(ρ - 1)/2 · Γℝ(ρ) · ζ′(ρ) · i`. Near `ρ`, `ξ = s(s - 1)/2 · Γℝ(s) · ζ(s)` (the tree's `xi_eq_completed` with
  Mathlib's `riemannZeta_def_of_ne_zero`), and `ζ(ρ) = 0` kills the other term of the product rule.
* `zeroMult_eq_one_iff`: Zeta23's multiplicity `zeroMult ρ = (analyticOrderAt ζ ρ).toNat` is `1` iff `Ξ′(z) ≠ 0`
  (order one at a zero iff the derivative's order is zero, Mathlib's `analyticOrderAt_deriv_eq_iff`).
* `simple_iff_no_chain`: `ρ` is a simple zero iff Laugesen's scalar operator has **no** Jordan chain at `z`
  (`exists_chain_iff`).
* `two_Ndist_le`: `2 N_d ≤ N + Nˢ` on every window, since each zero counts at least once and a non-simple one at least
  twice (`zetaSeam`: finite windows, `1 ≤ m_ρ`).
* `third_chainFree`: with Zeta23's Theorem A (`thmA0`: at least `(2/3 - ε) N(T, 2T)` distinct zeros on the line), at least
  `(1/3 - 2ε) N(T, 2T)` of the zeros with `T < γ ≤ 2T` are eigenvalues of Laugesen's operator with no Jordan chain.

**What it teaches.** The number that decides the Jordan chain, `∫ w_{λ,1} = Ξ′(λ)/2`, is the archimedean factor
`ρ(ρ - 1)/2 · Γℝ(ρ)` times `ζ′(ρ)`. The factor `Γℝ(ρ) = π^{-ρ/2} Γ(ρ/2)` never vanishes and decays like `e^{-π|γ|/4}`:
it is the size of Laugesen's spectral projections (his `‖P_λ‖ ≍ Ξ(0)/|Ξ′(λ)|`, his reason `D` is not similar to a
normal operator), and it is the throat's ground state's own Mellin spectrum in the tree's Berry–Keating module. What
is left is `ζ′(ρ)`: a Jordan block at `ρ` is exactly `ζ′(ρ) = 0`, so the operator-theoretic question (Hilbert–Pólya for
`T`, `HilbertPolya.lean`) is the arithmetic one, and Zeta23's count answers it for a third of the spectrum.
-/

namespace RH.ZetaDirac

open Complex Filter Topology
open RH.Thesis.Polya
open RH.Plans.FillDeBruijn (zOf half_add_zOf_mul_I xiLine_zOf)

noncomputable section

/-! ### `Ξ′` at a zero -/

theorem differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Gamma (s / 2)) s := by
    refine (differentiableAt_Gamma _ fun m hm => ?_).comp s (by fun_prop)
    have := congrArg re hm
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e : Gammaℝ = fun s => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := funext Gammaℝ_def
  rw [e]
  exact h1.mul h2

/-- Near a nontrivial zero, `ξ = s(s - 1)/2 · Γℝ(s) · ζ(s)`. -/
theorem xi_eventuallyEq {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    RH.Thesis.Xi.xi =ᶠ[𝓝 ρ] fun s => (s * (s - 1) / 2 * Gammaℝ s) * riemannZeta s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} ∩ {1}ᶜ) :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_compl_singleton
  have hmem : ρ ∈ ({s : ℂ | 0 < s.re} ∩ {1}ᶜ) := ⟨hρ.2.1, hρ.not_trivial.2⟩
  filter_upwards [hU.mem_nhds hmem] with s hs
  have hs1 : s ≠ 1 := hs.2
  have hs0 : s ≠ 0 := by
    intro h; have := hs.1; rw [h] at this; simp at this
  have hG := Gammaℝ_ne_zero_of_re_pos hs.1
  rw [RH.Thesis.Xi.xi_eq_completed hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  field_simp

/-- **`Ξ′` at a zero is the archimedean factor times `ζ′`.** -/
theorem deriv_xiLine_zOf {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    deriv xiLine (zOf ρ) = ρ * (ρ - 1) / 2 * Gammaℝ ρ * deriv riemannZeta ρ * I := by
  have hρ1 : ρ ≠ 1 := hρ.not_trivial.2
  have hg : HasDerivAt (fun s : ℂ => s * (s - 1) / 2 * Gammaℝ s)
      (deriv (fun s : ℂ => s * (s - 1) / 2 * Gammaℝ s) ρ) ρ :=
    ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s * (s - 1) / 2) ρ).mul
      (differentiableAt_Gammaℝ_of_re_pos hρ.2.1)).hasDerivAt
  have hz : HasDerivAt riemannZeta (deriv riemannZeta ρ) ρ := (differentiableAt_riemannZeta hρ1).hasDerivAt
  have hxi : HasDerivAt RH.Thesis.Xi.xi (ρ * (ρ - 1) / 2 * Gammaℝ ρ * deriv riemannZeta ρ) ρ := by
    have := (hg.mul hz).congr_of_eventuallyEq (xi_eventuallyEq hρ)
    rw [hρ.1, mul_zero, zero_add] at this
    exact this
  have hxi' : HasDerivAt RH.Thesis.Xi.xi (ρ * (ρ - 1) / 2 * Gammaℝ ρ * deriv riemannZeta ρ)
      (1 / 2 + zOf ρ * I) := by
    rw [half_add_zOf_mul_I]; exact hxi
  have hlin : HasDerivAt (fun t : ℂ => 1 / 2 + t * I) I (zOf ρ) :=
    (((hasDerivAt_id' (zOf ρ)).mul_const I).const_add (1 / 2 : ℂ)).congr_deriv (one_mul I)
  exact (hxi'.comp (zOf ρ) hlin).deriv

/-! ### Multiplicity one -/

/-- **Zeta23's multiplicity is one exactly when `Ξ′ ≠ 0`.** -/
theorem zeroMult_eq_one_iff {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    Zeta23.zeroMult ρ = 1 ↔ deriv xiLine (zOf ρ) ≠ 0 := by
  have hρ1 : ρ ≠ 1 := hρ.not_trivial.2
  have hA : AnalyticAt ℂ riemannZeta ρ := Zeta23.riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have h1 : Zeta23.zeroMult ρ = 1 ↔ deriv riemannZeta ρ ≠ 0 := by
    unfold Zeta23.zeroMult
    rw [ENat.toNat_eq_iff one_ne_zero, Nat.cast_one]
    have := analyticOrderAt_deriv_eq_iff hA hρ.1 (n := 0)
    rw [Nat.cast_zero, zero_add] at this
    rw [this, hA.deriv.analyticOrderAt_eq_zero]
  rw [h1, deriv_xiLine_zOf hρ]
  have hG : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hρ.2.1
  have h0 : ρ ≠ 0 := by
    intro h; have := hρ.2.1; rw [h] at this; simp at this
  have h1' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  constructor
  · intro h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 h1') two_ne_zero) hG) h) I_ne_zero
  · intro h hz
    exact h (by rw [hz]; ring)

/-- **A zero is simple iff Laugesen's operator has no Jordan chain there.** -/
theorem simple_iff_no_chain {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    Zeta23.zeroMult ρ = 1 ↔ ¬ ∃ w, IsChain (zOf ρ) w := by
  have hxi : xiLine (zOf ρ) = 0 := xiLine_zOf ((RH.Thesis.Xi.xi_zero_iff ρ).mpr hρ)
  rw [zeroMult_eq_one_iff hρ, exists_chain_iff hxi]

/-! ### Counting -/

/-- The zeros with `T₁ < γ ≤ T₂` at which Laugesen's operator has no Jordan chain. -/
def chainFree (T₁ T₂ : ℝ) : Set ℂ := {ρ ∈ Zeta23.zerosIn T₁ T₂ | ¬ ∃ w, IsChain (zOf ρ) w}

theorem chainFree_eq (T₁ T₂ : ℝ) :
    chainFree T₁ T₂ = Zeta23.zerosIn T₁ T₂ ∩ {ρ | Zeta23.zeroMult ρ = 1} := by
  ext ρ
  simp only [chainFree, Zeta23.zerosIn, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hz, h⟩; exact ⟨hz, (simple_iff_no_chain hz.1).mpr h⟩
  · rintro ⟨hz, h⟩; exact ⟨hz, (simple_iff_no_chain hz.1).mp h⟩

theorem zerosIn_finite (T₁ T₂ : ℝ) : (Zeta23.zerosIn T₁ T₂).Finite :=
  (Zeta23.zetaSeam.finite_window T₁ T₂).subset fun _ hρ => hρ

/-- **`2 N_d ≤ N + Nˢ`**: each zero counts at least once in `N`, a non-simple one at least twice. -/
theorem two_Ndist_le (T₁ T₂ : ℝ) :
    2 * Zeta23.Ndist T₁ T₂ ≤ Zeta23.Ncount T₁ T₂ + Zeta23.Nsimple T₁ T₂ := by
  have hfin := zerosIn_finite T₁ T₂
  set F := hfin.toFinset with hF
  have hN : Zeta23.Ncount T₁ T₂ = ∑ ρ ∈ F, Zeta23.zeroMult ρ := by
    unfold Zeta23.Ncount; exact finsum_mem_eq_finite_toFinset_sum _ hfin
  have hD : Zeta23.Ndist T₁ T₂ = F.card := by
    unfold Zeta23.Ndist; exact Set.ncard_eq_toFinset_card _ hfin
  have hS : Zeta23.Nsimple T₁ T₂ = (F.filter fun ρ => Zeta23.zeroMult ρ = 1).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    unfold Zeta23.Nsimple
    congr 1
    ext x
    simp [hF, Set.Finite.mem_toFinset]
  rw [hN, hD, hS, Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have h1 : 1 ≤ Zeta23.zeroMult ρ := Zeta23.zetaSeam.one_le_mult ρ (hfin.mem_toFinset.mp hρ).1
  split_ifs with h <;> omega

/-- **At least a third of the zeros are eigenvalues of Laugesen's operator without a Jordan chain**: for every
`ε > 0` and all large `T`, `(1/3 - 2ε) N(T, 2T)` of the zeros with `T < γ ≤ 2T` (Zeta23's Theorem A, `thmA0`). -/
theorem third_chainFree : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (1 / 3 - 2 * ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ (chainFree T (2 * T)).ncard := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Zeta23.thmA0 ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  have hA := hT₀ T hT
  have hle : Zeta23.N0star T (2 * T) ≤ Zeta23.Ndist T (2 * T) :=
    Set.ncard_le_ncard Set.inter_subset_left (zerosIn_finite T (2 * T))
  have h2 := two_Ndist_le T (2 * T)
  have hle' : (Zeta23.N0star T (2 * T) : ℝ) ≤ Zeta23.Ndist T (2 * T) := by exact_mod_cast hle
  have h2' : 2 * (Zeta23.Ndist T (2 * T) : ℝ) ≤ Zeta23.Ncount T (2 * T) + Zeta23.Nsimple T (2 * T) := by
    exact_mod_cast h2
  rw [chainFree_eq]
  show (1 / 3 - 2 * ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ (Zeta23.Nsimple T (2 * T) : ℝ)
  linarith

end

end RH.ZetaDirac
