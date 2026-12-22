import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.RowKernel

/-!
# Exact cylinder correlators (`YMCentre/Toy2D/CylinderCorr.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §1.2 link N9.

On the Wilson cylinder (`Cylinder.lean`), for `t ≤ n`:
* rows above `t` integrate to `Z_β^L` each (`cylNum_succ_of_le`, native);
* the row ending at the observable slice multiplies `χ_k` by `(κ_k Z_β)^L` (`cylNum_top`);
* the bottom slice is Haar distributed (`cylNum_zero`, native).
Hence `cylCorr L β n f χ_k t = κ_k^{L t} ∫ f χ_k dHaar`, independent of the time extent `n ≥ t`
(the free temporal boundary is the vacuum boundary state), and, for `ψ = Σ_j a_j χ_{2j}`,
`cylConnGram_eq`: `⟨ψ(W_0) ψ(W_t)⟩ − ⟨ψ⟩² = Σ_{j≥1} a_j² cHat(β, 2j)^{L t}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory

variable (L : ℕ) [NeZero L]

/-- Fubini over the top row, then `integral_row`. -/
theorem integral_cyl_succ (β : ℝ) (n : ℕ) (A : CylConfig L n → ℝ) (hA : Continuous A)
    {g : SUN 2 → ℝ} (hg : Continuous g) (hcl : ∀ h P : SUN 2, g (h * P * h⁻¹) = g P) :
    ∫ p : CylConfig L n × Row L, A p.1 * (rowWeight L β (top L n p.1) p.2 * g (holonomy p.2.2))
        ∂((cylHaar L n).prod (rowHaar L)) =
      ∫ c, A c * rowKernel L β g (holonomy (top L n c)) ∂(cylHaar L n) := by
  have hp : Continuous fun p : CylConfig L n × Row L => (top L n p.1, p.2) :=
    ((continuous_top L n).comp continuous_fst).prodMk continuous_snd
  have hr := (continuous_rowWeight L β).comp hp
  have hgp : Continuous fun p : CylConfig L n × Row L => g (holonomy p.2.2) :=
    hg.comp ((continuous_holonomy L).comp (continuous_snd.comp continuous_snd))
  have hc : Continuous fun p : CylConfig L n × Row L =>
      A p.1 * (rowWeight L β (top L n p.1) p.2 * g (holonomy p.2.2)) :=
    (hA.comp continuous_fst).mul (hr.mul hgp)
  rw [integral_prod _ (integrable_of_continuous_of_compact _ hc)]
  congr 1; ext c
  show ∫ r, A c * (rowWeight L β (top L n c) r * g (holonomy r.2)) ∂(rowHaar L) =
    A c * rowKernel L β g (holonomy (top L n c))
  rw [integral_const_mul, integral_row L β (top L n c) hg hcl]

omit [NeZero L] in
theorem continuous_obs {f : SUN 2 → ℝ} (hf : Continuous f) (n t : ℕ) :
    Continuous fun c : CylConfig L n => f (holonomy (sliceAt L n c t)) :=
  hf.comp ((continuous_holonomy L).comp (continuous_sliceAt L t n))

/-- Rows above the observables integrate out: `N_{n+1}(t) = Z_β^L N_n(t)` for `t ≤ n`. -/
theorem cylNum_succ_of_le (β : ℝ) {n t : ℕ} (ht : t ≤ n) {f g : SUN 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    cylNum L β (n + 1) t f g = Zβ β ^ L * cylNum L β n t f g := by
  have key := integral_cyl_succ L β n
    (fun c => f (holonomy (sliceAt L n c 0)) * g (holonomy (sliceAt L n c t)) * boltz L β n c)
    (((continuous_obs L hf n 0).mul (continuous_obs L hg n t)).mul (continuous_boltz L β n))
    (g := fun _ => (1 : ℝ)) continuous_const (fun _ _ => rfl)
  simp only [rowKernel_one, mul_one] at key
  unfold cylNum
  change ∫ p : CylConfig L n × Row L, f (holonomy (sliceAt L (n + 1) p 0)) *
      g (holonomy (sliceAt L (n + 1) p t)) * boltz L β (n + 1) p
        ∂((cylHaar L n).prod (rowHaar L)) = _
  simp only [sliceAt, boltz, cylSplit_prod, if_pos (Nat.zero_le n), if_pos ht]
  rw [← integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans
    (key.trans (integral_congr_ae (ae_of_all _ fun c => ?_))) <;> ring

/-- The row ending at the observable slice: `N_{n+1}(n+1; χ_k) = (κ_k Z_β)^L N_n(n; χ_k)`. -/
theorem cylNum_top (H : OpenSU2CharacterStatements) (β : ℝ) (n k : ℕ) {f : SUN 2 → ℝ}
    (hf : Continuous f) :
    cylNum L β (n + 1) (n + 1) f (chiK k) = (kappa β k * Zβ β) ^ L * cylNum L β n n f (chiK k) := by
  have key := integral_cyl_succ L β n
    (fun c => f (holonomy (sliceAt L n c 0)) * boltz L β n c)
    ((continuous_obs L hf n 0).mul (continuous_boltz L β n)) (continuous_chiK k) (chiK_conj k)
  simp only [rowKernel_chiK H] at key
  unfold cylNum
  change ∫ p : CylConfig L n × Row L, f (holonomy (sliceAt L (n + 1) p 0)) *
      chiK k (holonomy (sliceAt L (n + 1) p (n + 1))) * boltz L β (n + 1) p
        ∂((cylHaar L n).prod (rowHaar L)) = _
  simp only [sliceAt, boltz, cylSplit_prod, if_pos (Nat.zero_le n),
    if_neg (Nat.not_succ_le_self n), sliceAt_self]
  rw [← integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans
    (key.trans (integral_congr_ae (ae_of_all _ fun c => ?_))) <;> ring

/-- The bottom slice is Haar distributed (`L ≥ 1`). -/
theorem cylNum_zero (β : ℝ) {f g : SUN 2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cylNum L β 0 0 f g = ∫ U, f U * g U ∂(sunHaar 2) := by
  obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne L)).symm⟩
  subst hm
  unfold cylNum
  change ∫ s : Slice (m + 1), f (holonomy s) * g (holonomy s) * 1 ∂(sliceHaar (m + 1)) = _
  simp only [mul_one]
  exact integral_holonomy (fun U => f U * g U) (hf.mul hg)

theorem cylZ_eq (β : ℝ) : ∀ n : ℕ, cylZ L β n = Zβ β ^ (L * n)
  | 0 => by simp [cylZ, boltz]
  | n + 1 => by
    have h := cylNum_succ_of_le L β (Nat.zero_le n) (f := fun _ => 1) (g := fun _ => 1)
      continuous_const continuous_const
    simp only [cylNum, one_mul] at h
    rw [cylZ, h, ← cylZ, cylZ_eq β n]; ring

/-- Linearity of the numerator in the character polynomial on slice `t`. -/
theorem cylNum_charPoly (β : ℝ) (a : ℕ →₀ ℝ) {f : SUN 2 → ℝ} (hf : Continuous f) (n t : ℕ) :
    cylNum L β n t f (charPoly a) = ∑ j ∈ a.support, a j * cylNum L β n t f (chiK (2 * j)) := by
  unfold cylNum
  have e : ∀ c : CylConfig L n, f (holonomy (sliceAt L n c 0)) *
      charPoly a (holonomy (sliceAt L n c t)) * boltz L β n c = ∑ j ∈ a.support, a j *
        (f (holonomy (sliceAt L n c 0)) * chiK (2 * j) (holonomy (sliceAt L n c t)) * boltz L β n c) := by
    intro c; rw [charPoly, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]; congr 1; ext j; ring
  have hint : ∀ j ∈ a.support, Integrable (fun c : CylConfig L n => a j *
      (f (holonomy (sliceAt L n c 0)) * chiK (2 * j) (holonomy (sliceAt L n c t)) * boltz L β n c))
      (cylHaar L n) := fun j _ =>
    (integrable_of_continuous_of_compact _ (((continuous_obs L hf n 0).mul
      (continuous_obs L (continuous_chiK (2 * j)) n t)).mul (continuous_boltz L β n))).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul]

variable (H : OpenSU2CharacterStatements)
include H

theorem cylNum_diag (β : ℝ) (k : ℕ) {f : SUN 2 → ℝ} (hf : Continuous f) :
    ∀ t : ℕ, cylNum L β t t f (chiK k) = (kappa β k * Zβ β) ^ (L * t) * ∫ U, f U * chiK k U ∂(sunHaar 2)
  | 0 => by simp [cylNum_zero L β hf (continuous_chiK k)]
  | t + 1 => by
    rw [cylNum_top L H β t k hf, cylNum_diag β k hf t]; ring

theorem cylNum_chiK (β : ℝ) (k : ℕ) {f : SUN 2 → ℝ} (hf : Continuous f) (t : ℕ) :
    ∀ d : ℕ, cylNum L β (t + d) t f (chiK k) =
      Zβ β ^ (L * d) * ((kappa β k * Zβ β) ^ (L * t) * ∫ U, f U * chiK k U ∂(sunHaar 2))
  | 0 => by simp [cylNum_diag L H β k hf t]
  | d + 1 => by
    rw [← add_assoc, cylNum_succ_of_le L β (Nat.le_add_right t d) hf (continuous_chiK k),
      cylNum_chiK β k hf t d]; ring

/-- `⟨f(W_0) χ_k(W_t)⟩ = κ_k^{L t} ∫ f χ_k`, for every extent `n ≥ t`. -/
theorem cylCorr_chiK (β : ℝ) (k : ℕ) {f : SUN 2 → ℝ} (hf : Continuous f) {n t : ℕ} (ht : t ≤ n) :
    cylCorr L β n f (chiK k) t = kappa β k ^ (L * t) * ∫ U, f U * chiK k U ∂(sunHaar 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hZ := (Zβ_pos β).ne'
  rw [cylCorr, cylNum_chiK L H β k hf t d, cylZ_eq L β, div_eq_iff (pow_pos (Zβ_pos β) _).ne']
  ring

/-- Linearity of the correlator in the character polynomial on slice `t`. -/
theorem cylCorr_charPoly (β : ℝ) (a : ℕ →₀ ℝ) {f : SUN 2 → ℝ} (hf : Continuous f) {n t : ℕ}
    (ht : t ≤ n) :
    cylCorr L β n f (charPoly a) t =
      ∑ j ∈ a.support, a j * (kappa β (2 * j) ^ (L * t) * ∫ U, f U * chiK (2 * j) U ∂(sunHaar 2)) := by
  rw [cylCorr, cylNum_charPoly L β a hf n t, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc, ← cylCorr, cylCorr_chiK L H β (2 * j) hf ht]

/-- `∫ (Σ_i a_i χ_{2i}) χ_{2j} dHaar = a_j` (from (W)). -/
theorem integral_charPoly_mul_chiK (a : ℕ →₀ ℝ) (j : ℕ) :
    ∫ U, charPoly a U * chiK (2 * j) U ∂(sunHaar 2) = a j := by
  have e : ∀ U, charPoly a U * chiK (2 * j) U = ∑ i ∈ a.support, a i * (chiK (2 * i) U * chiK (2 * j) U) := by
    intro U; rw [charPoly, Finsupp.sum, Finset.sum_mul]; congr 1; ext i; ring
  have hint : ∀ i ∈ a.support, Integrable (fun U => a i * (chiK (2 * i) U * chiK (2 * j) U))
      (sunHaar 2) := fun i _ =>
    (integrable_sunHaar ((continuous_chiK (2 * i)).mul (continuous_chiK (2 * j)))).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul, char_orthonormal H]
  simp only [mul_ite, mul_one, mul_zero, show ∀ i, (2 * i = 2 * j ↔ i = j) from fun i => by omega]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hj).symm

/-- **Exact connected Gram value on the cylinder**, uniform in the extent `n ≥ t`. -/
theorem cylConnGram_eq {β : ℝ} (hβ : 0 < β) (a : ℕ →₀ ℝ) {n t : ℕ} (ht : t ≤ n) :
    cylConnGram L β n a t = ∑ j ∈ a.support.erase 0, a j ^ 2 * cHat β (2 * j) ^ (L * t) := by
  have hcorr := cylCorr_charPoly L H β a (continuous_charPoly a) ht
  have hone : (fun _ : SUN 2 => (1 : ℝ)) = chiK 0 := funext fun U => (chiK_zero U).symm
  have hmean : cylCorr L β n (charPoly a) (fun _ => 1) 0 = a 0 := by
    rw [hone, cylCorr_chiK L H β 0 (continuous_charPoly a) (Nat.zero_le n), mul_zero, pow_zero,
      one_mul, show chiK 0 = chiK (2 * 0) from rfl, integral_charPoly_mul_chiK H a 0]
  simp only [integral_charPoly_mul_chiK H a, kappa_eq_cHat H] at hcorr
  rw [cylConnGram, hcorr, hmean]
  by_cases h0 : 0 ∈ a.support
  · rw [← Finset.add_sum_erase _ _ h0, show (2 : ℕ) * 0 = 0 from rfl, cHat_zero hβ]
    have hs : ∑ j ∈ a.support.erase 0, a j * (cHat β (2 * j) ^ (L * t) * a j) =
        ∑ j ∈ a.support.erase 0, a j ^ 2 * cHat β (2 * j) ^ (L * t) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hs]; ring
  · rw [Finset.erase_eq_of_notMem h0, Finsupp.notMem_support_iff.mp h0, zero_pow two_ne_zero,
      sub_zero]
    exact Finset.sum_congr rfl fun j _ => by ring

end YMCentre.Toy2D
