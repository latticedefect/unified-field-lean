import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.Gap
import Vendor.Whole.Dec24.TransferCluster.VacuumCluster

/-!
# The lattice mass gap as one-sided Gram decay

`YMCentre.Toy2D.OneSidedGramDecay S Ω D Δ` asks, for each `ψ ∈ D` and `δ > 0`, windows `[T₁, 2T₁]` arbitrarily far out on
which `⟪ψ, S^[t] ψ⟫ - ⟪Ω, ψ⟫² ≤ K e^{-(Δ - δ) t}`; `YMCentre.Toy2D.discrete_gap_of_oneSided` turns it into
`‖S^[n] φ‖ ≤ e^{-Δ n} ‖φ‖` on `Ω^⊥` for a symmetric `S` fixing `Ω`.

* `hasRatio_of_oneSided`: one-sided decay of `λ⁻¹ T` on a dense subset of `Ω^⊥` gives `HasRatio T (e^{-Δ})`.
* `oneSided_of_hasRatio`: conversely `HasRatio T (e^{-Δ})` gives one-sided decay of `λ⁻¹ T` on all of `Ω^⊥`.
* `uniformGap_of_oneSided`: one-sided decay at one rate `Δ > 0` for every side `L ≥ L₀` gives `UniformGap N β`.
* `uniformGap_iff_oneSided`: `UniformGap N β` is one-sided decay of the normalised transfer operator on `Ω^⊥`, at one
  rate for every large side.

Why it is here: it states the 4D lattice gap `RH.TransferOperator.UniformGap` in the interface that the 2D toy discharges
(`YMCentre.Toy2D.toy2D_vacuum_gap`), so the 2D and 4D routes meet at `discrete_gap_of_oneSided` and differ only in the
window inequality.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferCluster

open MeasureTheory StatementsV3 RH.TransferOperator

section abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem symm_smul {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) (c : ℝ) :
    ∀ x y : H, inner ℝ ((c • T) x) y = inner ℝ x ((c • T) y) := fun x y => by
  rw [smul_apply, smul_apply, real_inner_smul_left, inner_smul_right]
  have h : inner ℝ (T x) y = inner ℝ x (T y) := hs x y
  rw [h]

theorem smul_eigen_one {T : H →L[ℝ] H} {lam : ℝ} {Ω : H} (hl : lam ≠ 0) (hT : T Ω = lam • Ω) :
    (lam⁻¹ • T) Ω = Ω := by
  rw [smul_apply, hT, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- **A door from one-sided Gram decay to the spectral ratio.** If `T` is symmetric with `T Ω = λ Ω`, `λ > 0`, and
`λ⁻¹ T` has one-sided Gram decay at the rate `Δ` on a set `D ⊆ Ω^⊥` dense in `Ω^⊥`, then `HasRatio T (e^{-Δ})`. -/
theorem hasRatio_of_oneSided {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam Δ : ℝ} {Ω : H} (hl : 0 < lam)
    (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω) {D : Set H} (hDΩ : ∀ ψ ∈ D, inner ℝ Ω ψ = 0)
    (hDdense : ∀ φ, inner ℝ Ω φ = 0 → φ ∈ closure D)
    (h : YMCentre.Toy2D.OneSidedGramDecay (lam⁻¹ • T) Ω D Δ) : HasRatio T (Real.exp (-Δ)) := by
  have hg := YMCentre.Toy2D.discrete_gap_of_oneSided Ω (symm_smul hs lam⁻¹) (smul_eigen_one hl.ne' hT) D hDΩ
    hDdense h
  refine ⟨lam, Ω, hl, hΩ, hT, fun f hf => ?_⟩
  have h1 := hg 1 f hf
  rw [Function.iterate_one, smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl, Nat.cast_one,
    mul_one, inv_mul_le_iff₀ hl] at h1
  calc ‖T f‖ ≤ lam * (Real.exp (-Δ) * ‖f‖) := h1
    _ = Real.exp (-Δ) * lam * ‖f‖ := by ring

/-- **The spectral ratio gives one-sided Gram decay**: from `HasRatio`'s data with the ratio `e^{-Δ}`, the normalised
operator `λ⁻¹ T` has one-sided Gram decay at the rate `Δ` on all of `Ω^⊥`. -/
theorem oneSided_of_hasRatio {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam Δ : ℝ} {Ω : H} (hl : 0 < lam)
    (hT : T Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ Real.exp (-Δ) * lam * ‖f‖) :
    YMCentre.Toy2D.OneSidedGramDecay (lam⁻¹ • T) Ω {ψ | inner ℝ Ω ψ = 0} Δ := by
  intro ψ hψ δ hδ
  have hψ' : inner ℝ Ω ψ = 0 := hψ
  refine ⟨‖ψ‖ ^ 2, fun T₀ => ⟨T₀, le_rfl, fun t _ => ?_⟩⟩
  rw [hψ', iterate_smul_apply, inner_smul_right]
  have hpow := norm_pow_perp_le hs hl.le (Real.exp_pos (-Δ)).le hT hf hψ' t
  have hle : inner ℝ ψ ((T ^ t) ψ) ≤ ‖ψ‖ * ((Real.exp (-Δ) * lam) ^ t * ‖ψ‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg ψ))
  have hlt : 0 < lam ^ t := pow_pos hl t
  have hexp : Real.exp (-Δ) ^ t ≤ Real.exp (-((Δ - δ) * t)) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have e : lam⁻¹ ^ t * inner ℝ ψ ((T ^ t) ψ) ≤ ‖ψ‖ ^ 2 * Real.exp (-Δ) ^ t := by
    rw [inv_pow, inv_mul_le_iff₀ hlt]
    calc inner ℝ ψ ((T ^ t) ψ) ≤ ‖ψ‖ * ((Real.exp (-Δ) * lam) ^ t * ‖ψ‖) := hle
      _ = lam ^ t * (‖ψ‖ ^ 2 * Real.exp (-Δ) ^ t) := by ring
  calc lam⁻¹ ^ t * inner ℝ ψ ((T ^ t) ψ) - 0 ^ 2 ≤ ‖ψ‖ ^ 2 * Real.exp (-Δ) ^ t := by simpa using e
    _ ≤ ‖ψ‖ ^ 2 * Real.exp (-((Δ - δ) * t)) := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)

end abstract

/-- **A door to the 4D lattice mass gap from one-sided Gram windows.** If for one `Δ > 0` and every side `L ≥ L₀` the
transfer operator has a top eigenpair `(λ, Ω)` and `λ⁻¹ transfer` has one-sided Gram decay at the rate `Δ` on a set
`D ⊆ Ω^⊥` dense in `Ω^⊥`, then `UniformGap N β`. -/
theorem uniformGap_of_oneSided {N : ℕ} {β Δ : ℝ} (hΔ : 0 < Δ) (L₀ : ℕ)
    (h : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∃ (lam : ℝ) (Ω : L2 (sliceHaar N L)) (D : Set (L2 (sliceHaar N L))),
      0 < lam ∧ ‖Ω‖ = 1 ∧ transfer N L β Ω = lam • Ω ∧ (∀ ψ ∈ D, inner ℝ Ω ψ = 0) ∧
      (∀ φ, inner ℝ Ω φ = 0 → φ ∈ closure D) ∧
      YMCentre.Toy2D.OneSidedGramDecay (lam⁻¹ • transfer N L β) Ω D Δ) :
    UniformGap N β := by
  refine ⟨Δ, hΔ, L₀, fun L _ hL => ?_⟩
  obtain ⟨lam, Ω, D, hl, hΩ, hT, hDΩ, hD, hG⟩ := h L hL
  exact hasRatio_of_oneSided (transfer_symm N L β) hl hΩ hT hDΩ hD hG

/-- **The 4D lattice mass gap is one-sided Gram decay.** `UniformGap N β` holds exactly when for one rate `Δ > 0` and
every side `L ≥ L₀` the transfer operator has a top eigenpair `(λ, Ω)` with `λ⁻¹ transfer` of one-sided Gram decay at
the rate `Δ` on `Ω^⊥`. -/
theorem uniformGap_iff_oneSided (N : ℕ) (β : ℝ) :
    UniformGap N β ↔ ∃ Δ > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ (lam : ℝ) (Ω : L2 (sliceHaar N L)), 0 < lam ∧ ‖Ω‖ = 1 ∧ transfer N L β Ω = lam • Ω ∧
        YMCentre.Toy2D.OneSidedGramDecay (lam⁻¹ • transfer N L β) Ω {ψ | inner ℝ Ω ψ = 0} Δ := by
  constructor
  · rintro ⟨δ, hδ, L₀, hL⟩
    refine ⟨δ, hδ, L₀, fun L _ hL₀ => ?_⟩
    obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := hL L hL₀
    exact ⟨lam, Ω, hl, hΩ, hT, oneSided_of_hasRatio (transfer_symm N L β) hl hT hf⟩
  · rintro ⟨Δ, hΔ, L₀, hL⟩
    refine uniformGap_of_oneSided hΔ L₀ fun L _ hL₀ => ?_
    obtain ⟨lam, Ω, hl, hΩ, hT, hG⟩ := hL L hL₀
    exact ⟨lam, Ω, {ψ | inner ℝ Ω ψ = 0}, hl, hΩ, hT, fun ψ hψ => hψ, fun φ hφ => subset_closure hφ, hG⟩

end RH.TransferCluster
