import Vendor.Whole.Dec29.GLnGalois.Representation
import Vendor.Whole.Dec13.Rank16Holonomy.Rank16MassGap

/-!
# Deligne's bound from constantterm/gln's Ramanujan bound

Tom, 2026-12-29: "okay lets mine it then".

* `eigenvalue_le_two`: on `EigenformRepresentation` and `RepresentationRamanujan` (`Statement.lean`, hypotheses here), every classical
  eigenform, holomorphic of any weight or Maass, of any level `N` and character, has `|a_p| ≤ 2` in the unitary normalisation at every
  prime `p ∤ N`.
* `deligneBound_of_gln`: `|τ(p)| ≤ 2p^{11/2}` at every prime, the tree's `DeligneBound`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open RamanujanSelberg GeneralLinearForms.MainStatements₂
open RH.GLnWaves (Kind IsEigenform)
open scoped UpperHalfPlane

/-- **Ramanujan's bound for every classical eigenform**, on constantterm/gln's theorems. -/
theorem eigenvalue_le_two (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {κ : Kind} {N : ℕ}
    {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ} {a : ℕ → ℂ} (h : IsEigenform κ χ f a) {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) :
    ‖a p‖ ≤ 2 := by
  obtain ⟨M, ψ, g, b, e, η, hS⟩ := hR _ _ _ _ _ h
  obtain ⟨hM, -⟩ := hS.character
  have hpM : ¬p ∣ M := fun hd => hpN (hd.trans hM)
  obtain ⟨σ, -, -, hv⟩ := hS.representation
  obtain ⟨v, -, hvp⟩ := exists_place hp
  have h1 := hT σ v (by rw [(hv v).2, hvp, Nat.factorization_eq_zero_of_not_dvd hpM])
  rw [(hv v).1, hvp, RH.GLnWaves.roots] at h1
  obtain ⟨α, β, hab, hs, hm⟩ := two_pair (b p) (ψ p)
  have hψ : ψ p ≠ 0 := by
    have hu : IsUnit (p : ZMod M) := (ZMod.isUnit_iff_coprime p M).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM)
    exact (hu.map ψ).ne_zero
  have hα : α ≠ 0 := left_ne_zero_of_mul (hm ▸ hψ)
  have hβ : β ≠ 0 := right_ne_zero_of_mul (hm ▸ hψ)
  rw [hab] at h1
  have n1 := h1 α (Multiset.mem_filter.2 ⟨by simp, hα⟩)
  have n2 := h1 β (Multiset.mem_filter.2 ⟨by simp, hβ⟩)
  rw [hS.eigenvalues p hp hpN, ← hs]
  exact (norm_add_le _ _).trans (by rw [n1, n2]; norm_num)

/-- **Deligne's bound for `τ` at every prime**, on constantterm/gln's theorems. -/
theorem deligneBound_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) : RH.Rank16Holonomy.DeligneBound := by
  intro p hp
  have h := eigenvalue_le_two hR hT isEigenform_delta hp fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : (0 : ℝ) < √(p : ℝ) ^ 11 := pow_pos (Real.sqrt_pos.2 hp0) _
  rw [aDelta, ← tau_cast hp, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hs,
    Complex.norm_intCast] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  norm_num

end RH.GLnGalois
