import Vendor.Whole.Dec29.DeuringCount.LiftLattice
import Vendor.Whole.Dec27.CMTorus.JInvariant

/-!
# The reduced form of a lattice with complex multiplication

Tom, 2026-12-29: "close Deuring's count".

Let `Λ` be a lattice and `a ∉ ℝ` with `aΛ ⊆ Λ` and `a² − s a + m = 0`, `s² < 4m`.

* `InHalfFD τ`: `τ` in the half-open fundamental domain `−½ ≤ Re τ < ½`, `|τ| ≥ 1`, `Re τ ≤ 0` when `|τ| = 1`, which is
  the boundary convention of `IsReducedForm`;
* **`lattice_smul`**: `ℤ(gτ) + ℤ = (cτ + d)⁻¹(ℤτ + ℤ)` for `g ∈ SL₂(ℤ)`;
* **`exists_halfFD`**: every lattice is `c(ℤτ + ℤ)` with `τ ∈ InHalfFD` (`ModularGroup.exists_smul_mem_fd`, then `T⁻¹` on
  the line `Re τ = ½` and `S` on the arc `|τ| = 1, Re τ > 0`);
* **`exists_reducedForm`**: then `a = γτ + δ`, `aτ = ατ + β` with `α + δ = s`, `αδ − βγ = m`; `τ` is a root of
  `γX² + (δ − α)X − β`, whose discriminant is `s² − 4m`; with the sign of `γ` (the sign of `Im a`) made positive, this
  form is reduced of discriminant `−(4m − s²)`;
* **`eq_of_root`**: a real quadratic with `A ≠ 0` has at most one root in `ℍ`, so the form determines `τ`;
* **`jLattice_eq_of_form_eq`**: two lattices whose forms are equal have the same `j`;
* **`jLattice_of_formAut_four`**, **`jLattice_of_formAut_six`**: the forms `(A, 0, A)` and `(A, A, A)` have `τ = i`,
  `τ = ρ`, so `j = 1728`, `j = 0` (`RH.CMTorus.HodgeLocus.jLattice_I`, `jLattice_rho`).
-/

set_option autoImplicit false

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups

namespace RH.DeuringCount

attribute [-instance] Classical.decEq Classical.propDecidable

open RH.CMTorus.HodgeLocus (mem_lattice_scale jLattice_scale jLattice_congr jLattice_I jLattice_rho coords_unique)

/-! ## Lattices `ℤτ + ℤ` -/

theorem mem_ofTau (τ : ℍ) (w : ℂ) : w ∈ (PeriodPair.ofTau τ).lattice ↔ ∃ m n : ℤ, w = m * τ + n := by
  rw [PeriodPair.ofTau_lattice, Submodule.mem_span_pair]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; simp [zsmul_eq_mul]⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [h]; simp [zsmul_eq_mul]⟩

/-- Two period pairs are homothetic. -/
def Homothetic (L L' : PeriodPair) : Prop := ∃ c : ℂˣ, (L.scale c).lattice = L'.lattice

theorem Homothetic.trans {L L' L'' : PeriodPair} (h : Homothetic L L') (h' : Homothetic L' L'') : Homothetic L L'' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c' * c, ?_⟩
  ext w
  rw [mem_lattice_scale, ← hc', mem_lattice_scale]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨c * l, ?_, by push_cast; ring⟩
    rw [← hc, mem_lattice_scale]
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l', hl', rfl⟩
    rw [← hc, mem_lattice_scale] at hl'
    obtain ⟨l, hl, rfl⟩ := hl'
    exact ⟨l, hl, by push_cast; ring⟩

theorem Homothetic.jLattice_eq {L L' : PeriodPair} (h : Homothetic L L') : L.jLattice = L'.jLattice := by
  obtain ⟨c, hc⟩ := h
  rw [← jLattice_scale L c]
  exact jLattice_congr hc

/-- `cτ + d ≠ 0`. -/
theorem denom_ne_zero' (τ : ℍ) (g : SL(2, ℤ)) : ((g 1 0 : ℂ) * τ + g 1 1) ≠ 0 :=
  RH.CMTorus.HodgeLocus.denom_ne_zero_SL τ g

theorem coe_smul_SL (τ : ℍ) (g : SL(2, ℤ)) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [coe_specialLinearGroup_apply]
  simp

/-- **`ℤ(gτ) + ℤ = (cτ + d)⁻¹(ℤτ + ℤ)`.** -/
theorem lattice_smul (τ : ℍ) (g : SL(2, ℤ)) : Homothetic (PeriodPair.ofTau τ) (PeriodPair.ofTau (g • τ)) := by
  have hD0 : ((g 1 0 : ℂ) * τ + g 1 1) ≠ 0 := denom_ne_zero' τ g
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have hdetC : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by exact_mod_cast hdet
  have key : ∀ (m n : ℂ), (((g 1 0 : ℂ) * τ + g 1 1))⁻¹ * (m * ((g 0 0 : ℂ) * τ + g 0 1) + n * ((g 1 0 : ℂ) * τ + g 1 1)) =
      m * (((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1)) + n := by
    intro m n
    field_simp
  refine ⟨Units.mk0 ((g 1 0 : ℂ) * τ + g 1 1)⁻¹ (inv_ne_zero hD0), ?_⟩
  ext w
  rw [mem_lattice_scale, mem_ofTau, coe_smul_SL]
  simp only [Units.val_mk0]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨M, N, rfl⟩ := (mem_ofTau τ l).1 hl
    refine ⟨M * g 1 1 - N * g 1 0, -M * g 0 1 + N * g 0 0, ?_⟩
    have e : (M : ℂ) * τ + N = ((M * g 1 1 - N * g 1 0 : ℤ) : ℂ) * ((g 0 0 : ℂ) * τ + g 0 1) +
        ((-M * g 0 1 + N * g 0 0 : ℤ) : ℂ) * ((g 1 0 : ℂ) * τ + g 1 1) := by
      push_cast
      linear_combination (-(M : ℂ) * τ - N) * hdetC
    rw [e, key]
  · rintro ⟨m, n, rfl⟩
    refine ⟨(m * g 0 0 + n * g 1 0) * τ + (m * g 0 1 + n * g 1 1), (mem_ofTau τ _).2
      ⟨m * g 0 0 + n * g 1 0, m * g 0 1 + n * g 1 1, by push_cast; ring⟩, ?_⟩
    rw [← key]
    congr 1
    ring

/-! ## The half-open fundamental domain -/

/-- The half-open fundamental domain of `IsReducedForm`. -/
def InHalfFD (τ : ℍ) : Prop :=
  -(1 / 2 : ℝ) ≤ τ.re ∧ τ.re < 1 / 2 ∧ 1 ≤ Complex.normSq τ ∧ (Complex.normSq τ = 1 → τ.re ≤ 0)

theorem exists_smul_halfFD (z : ℍ) : ∃ g : SL(2, ℤ), InHalfFD (g • z) := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  set w := g • z with hw
  obtain ⟨h1, h2⟩ := hg
  rw [abs_le] at h2
  by_cases hre : w.re = 1 / 2
  · refine ⟨ModularGroup.T⁻¹ * g, ?_⟩
    rw [mul_smul, ← hw]
    have hre' : (ModularGroup.T⁻¹ • w).re = -(1 / 2) := by rw [ModularGroup.re_T_inv_smul, hre]; norm_num
    have hn : Complex.normSq (ModularGroup.T⁻¹ • w : ℍ) = Complex.normSq w := by
      have e : ((ModularGroup.T⁻¹ • w : ℍ) : ℂ) = (w : ℂ) - 1 := by
        have := ModularGroup.coe_T_zpow_smul_eq (z := w) (n := -1)
        simpa [sub_eq_add_neg] using this
      rw [e, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      rw [show (w : ℂ).re = w.re from rfl, hre]
      ring
    refine ⟨by rw [hre'], by rw [hre']; norm_num, by rw [hn]; exact h1, fun _ => by rw [hre']; norm_num⟩
  · have hlt : w.re < 1 / 2 := lt_of_le_of_ne h2.2 hre
    by_cases hS : Complex.normSq w = 1 ∧ 0 < w.re
    · refine ⟨ModularGroup.S * g, ?_⟩
      rw [mul_smul, ← hw]
      have e : ((ModularGroup.S • w : ℍ) : ℂ) = (-(w : ℂ))⁻¹ := by rw [modular_S_smul]
      have hw0 : (w : ℂ) ≠ 0 := ne_zero w
      have hre' : (ModularGroup.S • w).re = -w.re := by
        show ((ModularGroup.S • w : ℍ) : ℂ).re = _
        rw [e, Complex.inv_re, Complex.neg_re, Complex.normSq_neg, hS.1]
        simp
      have hn : Complex.normSq (ModularGroup.S • w : ℍ) = 1 := by
        rw [e, map_inv₀, Complex.normSq_neg, hS.1, inv_one]
      refine ⟨by rw [hre']; linarith, by rw [hre']; linarith [hS.2], by rw [hn], fun _ => by rw [hre']; linarith [hS.2]⟩
    · refine ⟨g, ⟨h2.1, hlt, h1, fun h => ?_⟩⟩
      by_contra hc
      exact hS ⟨h, lt_of_not_ge hc⟩

theorem span_neg_fst (a b : ℂ) : Submodule.span ℤ ({-a, b} : Set ℂ) = Submodule.span ℤ ({a, b} : Set ℂ) := by
  apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff] <;> refine ⟨?_, ?_⟩
  · exact neg_mem (Submodule.subset_span (Set.mem_insert _ _))
  · exact Set.singleton_subset_iff.mpr (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · have := neg_mem (Submodule.subset_span (Set.mem_insert (-a) {b}) : -a ∈ Submodule.span ℤ ({-a, b} : Set ℂ))
    simpa using this
  · exact Set.singleton_subset_iff.mpr (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

/-- **Every lattice is `c(ℤτ + ℤ)` with `τ` in the half-open fundamental domain.** -/
theorem exists_halfFD (Λ : PeriodPair) : ∃ τ : ℍ, InHalfFD τ ∧ Homothetic (PeriodPair.ofTau τ) Λ := by
  have hω₂ : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have him : (Λ.ω₁ / Λ.ω₂).im ≠ 0 := by
    intro h0
    have hdiv : (Λ.ω₁ / Λ.ω₂ : ℂ) = ((Λ.ω₁ / Λ.ω₂).re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have hreal : Λ.ω₁ = ((Λ.ω₁ / Λ.ω₂).re : ℂ) * Λ.ω₂ := by rw [← hdiv, div_mul_cancel₀ _ hω₂]
    have key : (1 : ℝ) • Λ.ω₁ + (-(Λ.ω₁ / Λ.ω₂).re) • Λ.ω₂ = 0 := by
      rw [one_smul, _root_.neg_smul, Complex.real_smul, ← hreal, add_neg_cancel]
    exact one_ne_zero (LinearIndependent.pair_iff.mp Λ.indep 1 (-(Λ.ω₁ / Λ.ω₂).re) key).1
  -- a first `τ₀ ∈ ℍ` with `Λ = ω₂(ℤτ₀ + ℤ)`
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℍ, Homothetic (PeriodPair.ofTau τ₀) Λ := by
    rcases lt_or_gt_of_ne him with hneg | hpos
    · refine ⟨⟨-(Λ.ω₁ / Λ.ω₂), by simpa using hneg⟩, Units.mk0 Λ.ω₂ hω₂, ?_⟩
      show Submodule.span ℤ {(Λ.ω₂ : ℂ) * (-(Λ.ω₁ / Λ.ω₂)), Λ.ω₂ * 1} = Submodule.span ℤ {Λ.ω₁, Λ.ω₂}
      rw [show (Λ.ω₂ : ℂ) * (-(Λ.ω₁ / Λ.ω₂)) = -Λ.ω₁ by field_simp, mul_one, span_neg_fst]
    · refine ⟨⟨Λ.ω₁ / Λ.ω₂, hpos⟩, Units.mk0 Λ.ω₂ hω₂, ?_⟩
      show Submodule.span ℤ {(Λ.ω₂ : ℂ) * (Λ.ω₁ / Λ.ω₂), Λ.ω₂ * 1} = Submodule.span ℤ {Λ.ω₁, Λ.ω₂}
      rw [show (Λ.ω₂ : ℂ) * (Λ.ω₁ / Λ.ω₂) = Λ.ω₁ by field_simp, mul_one]
  obtain ⟨g, hg⟩ := exists_smul_halfFD τ₀
  refine ⟨g • τ₀, hg, ?_⟩
  obtain ⟨c, hc⟩ := lattice_smul τ₀ g
  -- `ofTau (gτ₀)` is homothetic to `ofTau τ₀`
  have hinv : Homothetic (PeriodPair.ofTau (g • τ₀)) (PeriodPair.ofTau τ₀) := by
    refine ⟨c⁻¹, ?_⟩
    ext w
    rw [mem_lattice_scale, ← hc]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rw [mem_lattice_scale] at hl
      obtain ⟨l0, hl0, rfl⟩ := hl
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact hl0
    · intro hw
      refine ⟨c * w, (mem_lattice_scale _ _ _).2 ⟨w, hw, rfl⟩, ?_⟩
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  exact hinv.trans hτ₀

/-! ## The form -/

/-- **A real quadratic with `A ≠ 0` has at most one root in `ℍ`.** -/
theorem eq_of_root {A B C : ℤ} (hA : A ≠ 0) {τ₁ τ₂ : ℍ} (h₁ : (A : ℂ) * τ₁ ^ 2 + B * τ₁ + C = 0)
    (h₂ : (A : ℂ) * τ₂ ^ 2 + B * τ₂ + C = 0) : τ₁ = τ₂ := by
  by_contra hne
  have hne' : (τ₁ : ℂ) - τ₂ ≠ 0 := sub_ne_zero.2 fun h => hne (UpperHalfPlane.ext h)
  have h : ((τ₁ : ℂ) - τ₂) * (A * (τ₁ + τ₂) + B) = 0 := by linear_combination h₁ - h₂
  have h' := congrArg Complex.im ((mul_eq_zero.1 h).resolve_left hne')
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
    Complex.zero_im] at h'
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  have hpos : 0 < (τ₁ : ℂ).im + (τ₂ : ℂ).im := add_pos τ₁.im_pos τ₂.im_pos
  exact hA' (by
    have : (A : ℝ) * ((τ₁ : ℂ).im + (τ₂ : ℂ).im) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hpos.ne')

/-- The coordinates of a lattice element on `(τ, 1)`. -/
theorem exists_coords_of_mem {Λ : PeriodPair} {τ : ℍ} {c : ℂˣ} (hc : ((PeriodPair.ofTau τ).scale c).lattice = Λ.lattice)
    {w : ℂ} (hw : (c : ℂ) * w ∈ Λ.lattice) : ∃ m n : ℤ, w = m * τ + n := by
  rw [← hc, mem_lattice_scale] at hw
  obtain ⟨l, hl, h⟩ := hw
  have : w = l := mul_left_cancel₀ c.ne_zero h
  rw [this]
  exact (mem_ofTau τ l).1 hl

/-- **The reduced form of a lattice with complex multiplication by `a`.** -/
theorem exists_reducedForm (Λ : PeriodPair) {a : ℂ} {s m : ℤ} (hpoly : a ^ 2 - s * a + m = 0) (hdisc : s ^ 2 < 4 * m)
    (hΛ : ∀ l ∈ Λ.lattice, a * l ∈ Λ.lattice) :
    ∃ (f : ℤ × ℤ × ℤ) (τ : ℍ), IsReducedForm (4 * m - s ^ 2) f ∧
      (f.1 : ℂ) * τ ^ 2 + f.2.1 * τ + f.2.2 = 0 ∧ Homothetic (PeriodPair.ofTau τ) Λ := by
  obtain ⟨τ, hfd, c, hc⟩ := exists_halfFD Λ
  have hτim : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'
  -- `a = γτ + δ` and `aτ = ατ + β`
  have h1 : (c : ℂ) * 1 ∈ Λ.lattice := by
    rw [← hc, mem_lattice_scale]
    exact ⟨1, (mem_ofTau τ 1).2 ⟨0, 1, by simp⟩, rfl⟩
  have hτ : (c : ℂ) * τ ∈ Λ.lattice := by
    rw [← hc, mem_lattice_scale]
    exact ⟨τ, (mem_ofTau τ τ).2 ⟨1, 0, by simp⟩, rfl⟩
  obtain ⟨γ, δ, hγδ⟩ := exists_coords_of_mem hc (w := a) (by
    have := hΛ _ h1; rwa [mul_one, mul_comm] at this)
  obtain ⟨α, β, hαβ⟩ := exists_coords_of_mem hc (w := a * τ) (by
    have := hΛ _ hτ; rwa [← mul_assoc, mul_comm a, mul_assoc] at this)
  -- `γ ≠ 0`
  have hγ : γ ≠ 0 := by
    rintro rfl
    have ha : a = δ := by rw [hγδ]; simp
    rw [ha] at hpoly
    have hZ : δ ^ 2 - s * δ + m = 0 := by exact_mod_cast hpoly
    nlinarith [sq_nonneg (2 * δ - s)]
  -- `α + δ = s` and `αδ − βγ = m`
  have hsq : a ^ 2 = ((γ * α + δ * γ : ℤ) : ℂ) * τ + ((γ * β + δ ^ 2 : ℤ) : ℂ) := by
    have : a ^ 2 = γ * (a * τ) + δ * a := by rw [hγδ]; ring
    rw [this, hαβ, hγδ]; push_cast; ring
  have hsq' : a ^ 2 = ((s * γ : ℤ) : ℂ) * τ + ((s * δ - m : ℤ) : ℂ) := by
    have : a ^ 2 = s * a - m := by linear_combination hpoly
    rw [this, hγδ]; push_cast; ring
  obtain ⟨e1, e2⟩ := coords_unique hτim (hsq.symm.trans hsq')
  have hs : α + δ = s := by
    have : γ * (α + δ - s) = 0 := by linear_combination e1
    have := (mul_eq_zero.1 this).resolve_left hγ
    linarith
  have hm : α * δ - β * γ = m := by linear_combination -e2 + δ * hs
  -- `τ` is a root of `γX² + (δ − α)X − β`
  have hroot : (γ : ℂ) * τ ^ 2 + ((δ : ℂ) - α) * τ - β = 0 := by
    have : ((γ : ℂ) * τ + δ) * τ = a * τ := by rw [hγδ]
    rw [hαβ] at this
    linear_combination this
  -- the oriented form
  set ε : ℤ := if 0 < γ then 1 else -1 with hε
  have hε2 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hεγ : 0 < ε * γ := by
    rw [hε]; split_ifs with h
    · simpa using h
    · have : γ < 0 := lt_of_le_of_ne (not_lt.1 h) hγ
      linarith
  refine ⟨(ε * γ, ε * (δ - α), ε * (-β)), τ, ?_, ?_, ⟨c, hc⟩⟩
  · -- reducedness from `τ ∈ InHalfFD`
    set A : ℤ := ε * γ
    set B : ℤ := ε * (δ - α)
    set C : ℤ := ε * (-β)
    have hrootABC : (A : ℂ) * τ ^ 2 + B * τ + C = 0 := by
      simp only [A, B, C]; push_cast; linear_combination (ε : ℂ) * hroot
    have hre := congrArg Complex.re hrootABC
    have him := congrArg Complex.im hrootABC
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
      Complex.add_im, Complex.mul_im, add_zero, Complex.zero_re, Complex.zero_im, sq] at hre him
    set x := (τ : ℂ).re
    set y := (τ : ℂ).im
    have hy : 0 < y := τ.im_pos
    have hB : (B : ℝ) = -2 * A * x := by
      have : y * (2 * A * x + B) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hy.ne'
      linarith
    have hC : (C : ℝ) = A * (x ^ 2 + y ^ 2) := by linear_combination hre - x * hB
    obtain ⟨hx1, hx2, hn1, hn2⟩ := hfd
    have hnorm : Complex.normSq (τ : ℂ) = x ^ 2 + y ^ 2 := by rw [Complex.normSq_apply]; ring
    have hA : (0 : ℝ) < A := by exact_mod_cast hεγ
    have hxre : τ.re = x := rfl
    rw [hxre] at hx1 hx2
    rw [hnorm] at hn1 hn2
    rw [hxre] at hn2
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · have : (-A : ℝ) < B := by rw [hB]; nlinarith
      exact_mod_cast this
    · have : (B : ℝ) ≤ A := by rw [hB]; nlinarith
      exact_mod_cast this
    · have : (A : ℝ) ≤ C := by rw [hC]; nlinarith
      exact_mod_cast this
    · intro hAC
      have hAC' : (A : ℝ) = C := by exact_mod_cast hAC
      have h1' : x ^ 2 + y ^ 2 = 1 := by
        rw [hC] at hAC'
        have := mul_left_cancel₀ hA.ne' (hAC'.symm.trans (mul_one (A : ℝ)).symm)
        exact this
      have := hn2 h1'
      have : (0 : ℝ) ≤ B := by rw [hB]; nlinarith
      exact_mod_cast this
    · show B ^ 2 - 4 * A * C = -(4 * m - s ^ 2)
      simp only [A, B, C]
      have : (ε * (δ - α)) ^ 2 - 4 * (ε * γ) * (ε * -β) = (ε * ε) * ((δ - α) ^ 2 + 4 * β * γ) := by ring
      rw [this, hε2, one_mul, ← hs, ← hm]
      ring
  · show ((ε * γ : ℤ) : ℂ) * τ ^ 2 + ((ε * (δ - α) : ℤ) : ℂ) * τ + ((ε * -β : ℤ) : ℂ) = 0
    push_cast
    linear_combination (ε : ℂ) * hroot

/-- **Equal forms give homothetic lattices**, hence equal `j`. -/
theorem jLattice_eq_of_form_eq {Λ₁ Λ₂ : PeriodPair} {f : ℤ × ℤ × ℤ} (hf : f.1 ≠ 0) {τ₁ τ₂ : ℍ}
    (h₁ : (f.1 : ℂ) * τ₁ ^ 2 + f.2.1 * τ₁ + f.2.2 = 0) (h₂ : (f.1 : ℂ) * τ₂ ^ 2 + f.2.1 * τ₂ + f.2.2 = 0)
    (hΛ₁ : Homothetic (PeriodPair.ofTau τ₁) Λ₁) (hΛ₂ : Homothetic (PeriodPair.ofTau τ₂) Λ₂) :
    Λ₁.jLattice = Λ₂.jLattice := by
  have := eq_of_root hf h₁ h₂
  subst this
  rw [← hΛ₁.jLattice_eq, hΛ₂.jLattice_eq]

/-- **The form `(A, 0, A)` has `τ = i` and `j = 1728`.** -/
theorem jLattice_of_formAut_four {Λ : PeriodPair} {f : ℤ × ℤ × ℤ} (hf : f.1 ≠ 0) (h4 : f.2.1 = 0 ∧ f.1 = f.2.2)
    {τ : ℍ} (h : (f.1 : ℂ) * τ ^ 2 + f.2.1 * τ + f.2.2 = 0) (hΛ : Homothetic (PeriodPair.ofTau τ) Λ) :
    Λ.jLattice = 1728 := by
  have hI : (f.1 : ℂ) * (UpperHalfPlane.I : ℂ) ^ 2 + f.2.1 * (UpperHalfPlane.I : ℂ) + f.2.2 = 0 := by
    rw [h4.1, ← h4.2, UpperHalfPlane.coe_I, Complex.I_sq]; push_cast; ring
  have := eq_of_root hf h hI
  subst this
  rw [← hΛ.jLattice_eq, jLattice_I]

theorem lattice_rho : (PeriodPair.ofTau UpperHalfPlane.ρ).lattice = (PeriodPair.ofTau RH.EisensteinTorus.rho).lattice := by
  have e : (UpperHalfPlane.ρ : ℂ) = (RH.EisensteinTorus.rho : ℂ) - 1 := by
    apply Complex.ext <;> simp [UpperHalfPlane.ρ, RH.EisensteinTorus.rho] <;> norm_num
  ext w
  rw [mem_ofTau, mem_ofTau, e]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n - m, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n + m, by push_cast; ring⟩

/-- **The form `(A, A, A)` has `τ = ρ` and `j = 0`.** -/
theorem jLattice_of_formAut_six {Λ : PeriodPair} {f : ℤ × ℤ × ℤ} (hf : f.1 ≠ 0) (h6 : f.2.1 = f.1 ∧ f.1 = f.2.2)
    {τ : ℍ} (h : (f.1 : ℂ) * τ ^ 2 + f.2.1 * τ + f.2.2 = 0) (hΛ : Homothetic (PeriodPair.ofTau τ) Λ) :
    Λ.jLattice = 0 := by
  have hρ : (f.1 : ℂ) * (UpperHalfPlane.ρ : ℂ) ^ 2 + f.2.1 * (UpperHalfPlane.ρ : ℂ) + f.2.2 = 0 := by
    rw [h6.1, ← h6.2, UpperHalfPlane.ρ_sq]; ring
  have := eq_of_root hf h hρ
  subst this
  rw [← hΛ.jLattice_eq, jLattice_congr lattice_rho, jLattice_rho]

end RH.DeuringCount
