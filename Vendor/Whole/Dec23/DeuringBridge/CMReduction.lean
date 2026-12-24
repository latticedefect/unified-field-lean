import Vendor.Whole.Dec23.DeuringBridge.PizerRamified
import Vendor.Whole.Dec23.DeuringBridge.EpochSupersingular
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_forall_mem_zmultiples_of_char_nsmul_eq_zero
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul

/-!
# Deuring's reduction criterion for the CM epochs, at the inert primes

* `noTorsion_of_frobenius_conj`: over a field of characteristic `p`, if Frobenius `π` (injective on points) carries an
  endomorphism `α` to `β` (`π α = β π`) and some `γ` has `γ (α − β) = [n]` with `p ∤ n`, there is no nonzero point of
  order `p`. The `p`-torsion is cyclic (`WeierstrassCurve.exists_forall_mem_zmultiples_of_char_nsmul_eq_zero`), so `π`,
  `α`, `β` act on it by scalars `c, a, b`; `π α = β π` gives `c (a − b) ≡ 0`, `c ≢ 0`, so `α − β` kills it.
* `noTorsion_of_isogeny`: a map `φ : W → W'` with `ψ φ = [n]`, `p ∤ n`, carries supersingularity back from `W'` to `W`.
* `frobPt`, `frobPt_injective`, `frobPt_some`: Frobenius `(x, y) ↦ (xᵖ, yᵖ)` on a curve fixed by it.
* `cm8`, `cm12`, `cm16`: `y² = x³ + 4x² + 2x`, `y² = x³ − 15x + 22`, `y² = x³ − 11x + 14`, with `j = 8000, 54000, 287496`
  (discriminants `−8, −12, −16`).
* `cm8_supersingular`: at `p ≡ 5, 7 mod 8` (`p` inert in `ℚ(√−2)`). The 2-isogeny with kernel `(0, 0)` lands on
  `y² = x³ + 4x² − 8x − 32`, the twist of `cm8` by `−2`; with the change of variables `x ↦ u⁻²(x + 4)`, `u² = −2`, it is an
  endomorphism `α` of degree 2, and `uᵖ = −u` makes `π α = −α π`.
* `cm16_supersingular` (`p ≡ 3 mod 4`), `cm12_supersingular` (`p ≡ 2 mod 3`, `p ≠ 2`): the 2-isogeny with kernel `(2, 0)`
  lands on `y² = x³ − 16x`, `y² = x³ + 64`, which `u = 2` carries to `y² = x³ − x`, `y² = x³ + 1`.
* `cmEpoch_supersingular`: every curve with `j = 8000` at `p ≡ 5, 7 mod 8`, `j = 54000` at `p ≡ 2 mod 3`, `p ≥ 5`, or
  `j = 287496` at `p ≡ 3 mod 4` is supersingular; `cmEpoch_end`: its endomorphism ring is then a maximal order of a definite
  algebra ramified exactly at `p`, from the FLT inputs.

Why it is here: it is the inert direction of Deuring's criterion for three of BKL's four other CM epochs, the input that
puts them in Hartnoll–Yang's quaternion model at their inert primes through `deuringEnd_every_prime`. `j = 16581375`
(discriminant `−28`) is not here: its 2-isogenous neighbour `j = −3375` has its degree-2 endomorphism with kernel a
2-torsion point that Frobenius moves.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra WeierstrassCurve
open scoped Quaternion

namespace RH.OggShtuka

/-! ## 1. The mechanism -/

/-- **Deuring's mechanism.** Over a field of characteristic `p`, let `π` be injective on points with `π α = β π`, and
`γ (α − β) = [n]` with `p ∤ n`. Then no nonzero point has order `p`. -/
theorem noTorsion_of_frobenius_conj {κ : Type} [Field κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic]
    (π α β γ : W.toAffine.Point →+ W.toAffine.Point) (hπ : Function.Injective π)
    (hconj : ∀ P, π (α P) = β (π P)) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n)
    (hγ : ∀ P, γ (α P - β P) = n • P) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  obtain ⟨T, hT, hgen⟩ := WeierstrassCurve.exists_forall_mem_zmultiples_of_char_nsmul_eq_zero p W
  suffices hT0 : T = 0 by
    intro P hP
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen P hP)
    rw [← hm, hT0, zsmul_zero]
  by_contra hT0
  have hord : addOrderOf T = p := addOrderOf_eq_prime hT hT0
  have hdvd : ∀ k : ℤ, k • T = 0 ↔ (p : ℤ) ∣ k := fun k => by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hord]
  have scal : ∀ f : W.toAffine.Point →+ W.toAffine.Point, ∃ a : ℤ, f T = a • T := by
    intro f
    have h0 : p • f T = 0 := by rw [← map_nsmul, hT, map_zero]
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen _ h0)
    exact ⟨a, ha.symm⟩
  obtain ⟨c, hc⟩ := scal π
  obtain ⟨a, ha⟩ := scal α
  obtain ⟨b, hb⟩ := scal β
  have e1 : π (α T) = (a * c) • T := by rw [ha, map_zsmul, hc, smul_smul]
  have e2 : β (π T) = (c * b) • T := by rw [hc, map_zsmul, hb, smul_smul]
  have h3 : (c * (a - b)) • T = 0 := by
    rw [show c * (a - b) = a * c - c * b by ring, sub_smul, ← e1, ← e2, hconj, sub_self]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hc0 : ¬ (p : ℤ) ∣ c := by
    intro h
    apply hT0
    apply hπ
    rw [hc, (hdvd c).2 h, map_zero]
  have hab : (p : ℤ) ∣ a - b := (hpZ.dvd_or_dvd ((hdvd _).1 h3)).resolve_left hc0
  have h4 : α T - β T = 0 := by rw [ha, hb, ← sub_smul, (hdvd _).2 hab]
  apply hn
  rw [← hdvd, ← hγ, h4, map_zero]

/-- **Supersingularity goes back along an isogeny.** If `φ : W → W'` and `ψ φ = [n]` with `p ∤ n`, and `W'` has no
nonzero point of order `p`, neither has `W`. -/
theorem noTorsion_of_isogeny {κ : Type} [Field κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    {W W' : WeierstrassCurve κ} (φ : W.toAffine.Point →+ W'.toAffine.Point)
    (ψ : W'.toAffine.Point →+ W.toAffine.Point) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) (hψφ : ∀ P, ψ (φ P) = n • P)
    (h' : ∀ Q : W'.toAffine.Point, p • Q = 0 → Q = 0) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  intro P hP
  have h1 : φ P = 0 := h' _ (by rw [← map_nsmul, hP, map_zero])
  have h2 : n • P = 0 := by rw [← hψφ, h1, map_zero]
  by_contra hP0
  have hord : addOrderOf P = p := addOrderOf_eq_prime hP hP0
  apply hn
  rw [← hord]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h2

/-- Supersingularity depends only on `j` over an algebraically closed field. -/
theorem noTorsion_of_j_eq {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ}
    (W W₀ : WeierstrassCurve κ) [W.IsElliptic] [W₀.IsElliptic] (hj : W.j = W₀.j)
    (h₀ : ∀ P : W₀.toAffine.Point, p • P = 0 → P = 0) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  obtain ⟨e, -, -⟩ := exists_rational_iso_of_j_eq W W₀ hj
  intro P hP
  exact e.injective ((h₀ (e P) (by rw [← map_nsmul, hP, map_zero])).trans (map_zero e).symm)

/-! ## 2. Frobenius on points -/

/-- Frobenius `(x, y) ↦ (xᵖ, yᵖ)` on the points of a curve fixed by it. -/
def frobPt {κ : Type} [Field κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (W : WeierstrassCurve κ)
    (hW : W.map (frobenius κ p) = W) : W.toAffine.Point →+ W.toAffine.Point :=
  (pointAddEquivOfEq hW).toAddMonoidHom.comp (WeierstrassCurve.ratPointHom (frobenius κ p))

theorem frobPt_injective {κ : Type} [Field κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    (W : WeierstrassCurve κ) (hW : W.map (frobenius κ p) = W) : Function.Injective (frobPt p W hW) :=
  (pointAddEquivOfEq hW).injective.comp (WeierstrassCurve.ratPointMap_injective _)

theorem frobPt_some {κ : Type} [Field κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    (W : WeierstrassCurve κ) (hW : W.map (frobenius κ p) = W) (x y : κ) (h : W.toAffine.Nonsingular x y) :
    ∃ h' : W.toAffine.Nonsingular (x ^ p) (y ^ p), frobPt p W hW (.some x y h) = .some _ _ h' := by
  refine ⟨hW ▸ (W.toAffine.map_nonsingular (frobenius κ p).injective x y).mpr h, ?_⟩
  show pointAddEquivOfEq hW (WeierstrassCurve.ratPointMap (frobenius κ p) (.some x y h)) = _
  rw [WeierstrassCurve.ratPointMap_some, pointAddEquivOfEq_some]
  rfl

/-! ## 3. The three curves -/

/-- `y² = x³ + 4x² + 2x`, `j = 8000`, discriminant `−8`. -/
def cm8 (κ : Type) [Field κ] : WeierstrassCurve κ := ⟨0, 4, 0, 2, 0⟩

/-- `y² = x³ − 15x + 22`, `j = 54000`, discriminant `−12`. -/
def cm12 (κ : Type) [Field κ] : WeierstrassCurve κ := ⟨0, 0, 0, -15, 22⟩

/-- `y² = x³ − 11x + 14`, `j = 287496`, discriminant `−16`. -/
def cm16 (κ : Type) [Field κ] : WeierstrassCurve κ := ⟨0, 0, 0, -11, 14⟩

section Curves

variable {κ : Type} [Field κ]

theorem cm8_Δ : (cm8 κ).Δ = 2 ^ 9 := by
  simp [cm8, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem cm12_Δ : (cm12 κ).Δ = 2 ^ 8 * 3 ^ 3 := by
  simp [cm12, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem cm16_Δ : (cm16 κ).Δ = 2 ^ 9 := by
  simp [cm16, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem two_ne_zero_of_charP {p : ℕ} [CharP κ p] (hp2 : p ≠ 2) : (2 : κ) ≠ 0 :=
  Ring.two_ne_zero (by rw [ringChar.eq κ p]; exact hp2)

theorem three_ne_zero_of_charP {p : ℕ} [hp : Fact p.Prime] [CharP κ p] (hp3 : p ≠ 3) : (3 : κ) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff κ p 3).1 (by exact_mod_cast h)
  rcases (Nat.dvd_prime Nat.prime_three).1 this with h1 | h1
  · exact hp.out.one_lt.ne' h1
  · exact hp3 h1

theorem cm8_isElliptic {p : ℕ} [CharP κ p] (hp2 : p ≠ 2) : (cm8 κ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, cm8_Δ]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (two_ne_zero_of_charP hp2))

theorem cm12_isElliptic {p : ℕ} [Fact p.Prime] [CharP κ p] (hp2 : p ≠ 2) (hp3 : p ≠ 3) : (cm12 κ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, cm12_Δ]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (two_ne_zero_of_charP hp2))
    (pow_ne_zero _ (three_ne_zero_of_charP hp3)))

theorem cm16_isElliptic {p : ℕ} [CharP κ p] (hp2 : p ≠ 2) : (cm16 κ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, cm16_Δ]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (two_ne_zero_of_charP hp2))

theorem cm8_j [(cm8 κ).IsElliptic] (h2 : (2 : κ) ≠ 0) : (cm8 κ).j = 8000 := by
  have hc : (cm8 κ).c₄ = 160 := by
    simp [cm8, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', cm8_Δ, hc]
  have : (2 : κ) ^ 9 ≠ 0 := pow_ne_zero _ h2
  field_simp
  norm_num

theorem cm12_j [(cm12 κ).IsElliptic] (h2 : (2 : κ) ≠ 0) (h3 : (3 : κ) ≠ 0) : (cm12 κ).j = 54000 := by
  have hc : (cm12 κ).c₄ = 720 := by
    simp [cm12, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', cm12_Δ, hc]
  have : (2 : κ) ^ 8 * 3 ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  field_simp
  norm_num

theorem cm16_j [(cm16 κ).IsElliptic] (h2 : (2 : κ) ≠ 0) : (cm16 κ).j = 287496 := by
  have hc : (cm16 κ).c₄ = 528 := by
    simp [cm16, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', cm16_Δ, hc]
  have : (2 : κ) ^ 9 ≠ 0 := pow_ne_zero _ h2
  field_simp
  norm_num

end Curves

theorem not_dvd_two_int {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have h' : p ∣ 2 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h'
  have := hp.out.two_le
  omega

theorem not_dvd_four_int {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 4 := by
  intro h
  have h' : p ∣ 2 ^ 2 := by exact_mod_cast h
  exact not_dvd_two_int hp2 (by exact_mod_cast hp.out.dvd_of_dvd_pow h')

/-! ## 4. `j = 287496` at `p ≡ 3 mod 4` and `j = 54000` at `p ≡ 2 mod 3` -/

/-- **`y² = x³ − 11x + 14` is supersingular at `p ≡ 3 mod 4`**: its 2-isogeny with kernel `(2, 0)` lands on
`y² = x³ − 16x`, which `u = 2` carries to `y² = x³ − x`. -/
theorem cm16_supersingular {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] (hp4 : p % 4 = 3) :
    ∀ P : (cm16 κ).toAffine.Point, p • P = 0 → P = 0 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have : (cm16 κ).IsElliptic := cm16_isElliptic hp2
  have hQ : (cm16 κ).toAffine.Equation 2 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cm16]
    norm_num
  have hgy : (cm16 κ).veluGy 2 0 = 0 := by simp [WeierstrassCurve.veluGy, cm16]
  have hV : (cm16 κ).veluQuotient2 2 0 = ⟨0, 0, 0, -16, 0⟩ := by
    ext <;> simp [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm16] <;> norm_num
  have hΔ : ((cm16 κ).veluQuotient2 2 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 0, 0, -16, 0⟩ : WeierstrassCurve κ).Δ = 2 ^ 18 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    rw [this]
    exact pow_ne_zero _ h2
  obtain ⟨φ, -, -, ⟨φ', -, hφ'φ, -⟩, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm16 κ) hQ hgy hΔ
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 2 h2, 0, 0, 0⟩ with hCdef
  have hC : C • (cm16 κ).veluQuotient2 2 0 = schCurve κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [schCurve, hCdef]
      field_simp
      norm_num
    · rw [WeierstrassCurve.variableChange_a₆]; simp [schCurve, hCdef]
  obtain ⟨e, -⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm16 κ).veluQuotient2 2 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  let φ'' : ((cm16 κ).veluQuotient2 2 0).toAffine.Point →+ (cm16 κ).toAffine.Point := φ'
  refine noTorsion_of_isogeny φ φ'' 2 (not_dvd_two_int hp2) (fun P => ?_) (fun Q hQ' => ?_)
  · have h' : φ'' (φ P) = 2 • P := DFunLike.congr_fun hφ'φ P
    rw [h', two_nsmul, two_zsmul]
  · have h0 := schCurve_supersingular hp4 (μ Q) (by rw [← map_nsmul, hQ', map_zero])
    exact μ.injective (h0.trans (map_zero μ).symm)

/-- **`y² = x³ − 15x + 22` is supersingular at `p ≡ 2 mod 3`, `p ≠ 2`**: its 2-isogeny with kernel `(2, 0)` lands on
`y² = x³ + 64`, which `u = 2` carries to `y² = x³ + 1`. -/
theorem cm12_supersingular {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] (hp3 : p % 3 = 2) (hp2 : p ≠ 2) :
    ∀ P : (cm12 κ).toAffine.Point, p • P = 0 → P = 0 := by
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have h3 : (3 : κ) ≠ 0 := three_ne_zero_of_charP (by omega)
  have : (cm12 κ).IsElliptic := cm12_isElliptic hp2 (by omega)
  have hQ : (cm12 κ).toAffine.Equation 2 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cm12]
    norm_num
  have hgy : (cm12 κ).veluGy 2 0 = 0 := by simp [WeierstrassCurve.veluGy, cm12]
  have hV : (cm12 κ).veluQuotient2 2 0 = ⟨0, 0, 0, 0, 64⟩ := by
    ext <;> simp [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm12] <;> norm_num
  have hΔ : ((cm12 κ).veluQuotient2 2 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 0, 0, 0, 64⟩ : WeierstrassCurve κ).Δ = -(2 ^ 16 * 3 ^ 3) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
  obtain ⟨φ, -, -, ⟨φ', -, hφ'φ, -⟩, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm12 κ) hQ hgy hΔ
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 2 h2, 0, 0, 0⟩ with hCdef
  have hC : C • (cm12 κ).veluQuotient2 2 0 = fluxE κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [fluxE, hCdef]
      field_simp
      norm_num
  obtain ⟨e, -⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm12 κ).veluQuotient2 2 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  let φ'' : ((cm12 κ).veluQuotient2 2 0).toAffine.Point →+ (cm12 κ).toAffine.Point := φ'
  refine noTorsion_of_isogeny φ φ'' 2 (not_dvd_two_int hp2) (fun P => ?_) (fun Q hQ' => ?_)
  · have h' : φ'' (φ P) = 2 • P := DFunLike.congr_fun hφ'φ P
    rw [h', two_nsmul, two_zsmul]
  · have h0 := fluxE_supersingular hp3 hp2 (μ Q) (by rw [← map_nsmul, hQ', map_zero])
    exact μ.injective (h0.trans (map_zero μ).symm)

/-! ## 5. `j = 8000` at `p ≡ 5, 7 mod 8` -/

/-- `u^p = −u` for `u² = −2` when `−2` is not a square mod `p`. -/
theorem frobenius_sqrt_neg_two {κ : Type} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) {u : κ} (hu : u ^ 2 = -2) : frobenius κ p u = -u := by
  have hp2 : p ≠ 2 := by omega
  have hns : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have hne : (-2 : ZMod p) ≠ 0 := by
    intro h0
    apply hns
    rw [h0]
    exact ⟨0, by ring⟩
  have hz : (-2 : ZMod p) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hne with h | h
    · exact absurd ((ZMod.euler_criterion p hne).2 h) hns
    · exact h
  have hpow : (-2 : κ) ^ (p / 2) = -1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) κ) hz
    rw [map_pow, map_neg, map_neg, map_one, map_ofNat] at this
    exact this
  have hodd : p = 2 * (p / 2) + 1 := by omega
  rw [frobenius_def, hodd, pow_succ, pow_mul, hu, hpow, neg_one_mul]

/-- **`y² = x³ + 4x² + 2x` is supersingular at `p ≡ 5, 7 mod 8`** (`p` inert in `ℚ(√−2)`): the 2-isogeny with kernel
`(0, 0)` followed by `x ↦ u⁻²(x + 4)`, `y ↦ u⁻³y`, `u² = −2`, is an endomorphism `α` with dual `γ`, `γ α = [2]`, and
`uᵖ = −u` makes Frobenius anticommute with it. -/
theorem cm8_supersingular {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] (hp8 : p % 8 = 5 ∨ p % 8 = 7) :
    ∀ P : (cm8 κ).toAffine.Point, p • P = 0 → P = 0 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have : (cm8 κ).IsElliptic := cm8_isElliptic hp2
  have hQ : (cm8 κ).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cm8]
  have hgy : (cm8 κ).veluGy 0 0 = 0 := by simp [WeierstrassCurve.veluGy, cm8]
  have hV : (cm8 κ).veluQuotient2 0 0 = ⟨0, 4, 0, -8, -32⟩ := by
    ext <;> simp [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm8] <;> norm_num
  have hΔ : ((cm8 κ).veluQuotient2 0 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 4, 0, -8, -32⟩ : WeierstrassCurve κ).Δ = 2 ^ 15 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    rw [this]
    exact pow_ne_zero _ h2
  obtain ⟨φ, hφ, -, ⟨φ', -, hφ'φ, -⟩, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm8 κ) hQ hgy hΔ
  -- the twist by `−2`
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : κ) two_pos
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu
    apply h2
    linear_combination hu
  have hfu := frobenius_sqrt_neg_two hp8 hu
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 u hu0, -4, 0, 0⟩ with hCdef
  have hC : C • (cm8 κ).veluQuotient2 0 0 = cm8 κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [cm8, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]
      simp [cm8, hCdef]
      field_simp
      linear_combination (-4) * hu
    · rw [WeierstrassCurve.variableChange_a₃]; simp [cm8, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [cm8, hCdef]
      field_simp
      linear_combination (-2 * (u ^ 2 - 2)) * hu
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [cm8, hCdef]
      norm_num
  obtain ⟨e, he⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm8 κ).veluQuotient2 0 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  have hF : (cm8 κ).map (frobenius κ p) = cm8 κ := by
    ext <;> simp only [cm8, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_ofNat]
  let π := frobPt p (cm8 κ) hF
  let α : (cm8 κ).toAffine.Point →+ (cm8 κ).toAffine.Point := μ.toAddMonoidHom.comp φ
  let φ'' : ((cm8 κ).veluQuotient2 0 0).toAffine.Point →+ (cm8 κ).toAffine.Point := φ'
  let γ : (cm8 κ).toAffine.Point →+ (cm8 κ).toAffine.Point := φ''.comp μ.symm.toAddMonoidHom
  have hφ'φP : ∀ P, φ'' (φ P) = 2 • P := fun P => DFunLike.congr_fun hφ'φ P
  refine noTorsion_of_frobenius_conj (cm8 κ) π α (-α) γ (frobPt_injective p _ hF) (fun P => ?_) 4
    (not_dvd_four_int hp2) (fun P => ?_)
  · -- Frobenius anticommutes with `α`
    show π (μ (φ P)) = -(μ (φ (π P)))
    rcases P with _ | ⟨x, y, h⟩
    · show π (μ (φ 0)) = -(μ (φ (π 0)))
      simp only [map_zero, neg_zero]
    obtain ⟨hFp, eF⟩ := frobPt_some p (cm8 κ) hF x y h
    by_cases hx : x = 0
    · have hxp : x ^ p = 0 := by rw [hx]; exact zero_pow hp.out.ne_zero
      have l1 : φ (.some x y h) = 0 := by
        rw [hφ]; exact WeierstrassCurve.veluPointMap2_some_of_eq h2 hQ hgy hΔ h hx
      have r1 : φ (.some _ _ hFp) = 0 := by
        rw [hφ]; exact WeierstrassCurve.veluPointMap2_some_of_eq h2 hQ hgy hΔ hFp hxp
      show π (μ (φ (.some x y h))) = -(μ (φ (π (.some x y h))))
      rw [l1, eF, r1]
      simp only [map_zero, neg_zero]
    · have hxp : x ^ p ≠ 0 := pow_ne_zero _ hx
      have l1 : φ (.some x y h) = .some _ _ (WeierstrassCurve.velu2_map_nonsingular h2 h.1 hQ hgy hx hΔ) := by
        rw [hφ]; exact WeierstrassCurve.veluPointMap2_some_of_ne h2 hQ hgy hΔ h hx
      have r1 : φ (.some _ _ hFp) =
          .some _ _ (WeierstrassCurve.velu2_map_nonsingular h2 hFp.1 hQ hgy hxp hΔ) := by
        rw [hφ]; exact WeierstrassCurve.veluPointMap2_some_of_ne h2 hQ hgy hΔ hFp hxp
      obtain ⟨hl2, l2⟩ := he _ _ (WeierstrassCurve.velu2_map_nonsingular h2 h.1 hQ hgy hx hΔ)
      obtain ⟨hr2, r2⟩ := he _ _ (WeierstrassCurve.velu2_map_nonsingular h2 hFp.1 hQ hgy hxp hΔ)
      obtain ⟨hl3, l3⟩ := frobPt_some p (cm8 κ) hF _ _ (hC ▸ hl2)
      show π (μ (φ (.some x y h))) = -(μ (φ (π (.some x y h))))
      rw [l1, eF, r1]
      show π (pointAddEquivOfEq hC (e _)) = -(pointAddEquivOfEq hC (e _))
      rw [l2, r2, pointAddEquivOfEq_some, pointAddEquivOfEq_some, l3, WeierstrassCurve.Affine.Point.neg_some]
      refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
      · simp only [hCdef, Units.val_inv_eq_inv_val, Units.val_mk0, WeierstrassCurve.velu2X,
          WeierstrassCurve.veluGx, cm8]
        simp only [← frobenius_def, map_mul, map_add, map_sub, map_div₀, map_pow, map_inv₀, map_neg, map_zero,
          map_ofNat, hfu]
        ring
      · simp only [hCdef, Units.val_inv_eq_inv_val, Units.val_mk0, WeierstrassCurve.velu2X,
          WeierstrassCurve.velu2Y, WeierstrassCurve.veluGx, WeierstrassCurve.Affine.negY, cm8]
        simp only [← frobenius_def, map_mul, map_add, map_sub, map_div₀, map_pow, map_inv₀, map_neg, map_zero,
          map_ofNat, hfu]
        ring
  · -- `γ (α − (−α)) = [4]`
    show φ'' (μ.symm (μ (φ P) - -(μ (φ P)))) = (4 : ℤ) • P
    rw [sub_neg_eq_add, ← two_nsmul, map_nsmul, map_nsmul, AddEquiv.symm_apply_apply, hφ'φP, smul_smul,
      ← natCast_zsmul]
    norm_num

/-! ## 6. The epochs -/

/-- **The CM epochs at their inert primes are supersingular.** Over an algebraically closed field of characteristic `p`,
algebraic over `𝔽_p`, a curve with `j = 8000` at `p ≡ 5, 7 mod 8`, `j = 54000` at `p ≡ 2 mod 3`, `p ≠ 2`, or
`j = 287496` at `p ≡ 3 mod 4` has no nonzero point of order `p`. -/
theorem cmEpoch_supersingular {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] (W : WeierstrassCurve κ) [W.IsElliptic]
    (hcm : (W.j = 8000 ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∨ (W.j = 54000 ∧ p % 3 = 2 ∧ p ≠ 2) ∨
      (W.j = 287496 ∧ p % 4 = 3)) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  rcases hcm with ⟨hj, hp8⟩ | ⟨hj, hp3, hp2⟩ | ⟨hj, hp4⟩
  · have hp2 : p ≠ 2 := by omega
    have : (cm8 κ).IsElliptic := cm8_isElliptic hp2
    exact noTorsion_of_j_eq W (cm8 κ) (hj.trans (cm8_j (two_ne_zero_of_charP hp2)).symm)
      (cm8_supersingular hp8)
  · have : (cm12 κ).IsElliptic := cm12_isElliptic hp2 (by omega)
    exact noTorsion_of_j_eq W (cm12 κ)
      (hj.trans (cm12_j (two_ne_zero_of_charP hp2) (three_ne_zero_of_charP (by omega))).symm)
      (cm12_supersingular hp3 hp2)
  · have hp2 : p ≠ 2 := by omega
    have : (cm16 κ).IsElliptic := cm16_isElliptic hp2
    exact noTorsion_of_j_eq W (cm16 κ) (hj.trans (cm16_j (two_ne_zero_of_charP hp2)).symm)
      (cm16_supersingular hp4)

/-- **The CM epochs at their inert primes are points of the quaternion model.** With the FLT inputs, the endomorphism
ring of such a curve is a maximal order of a definite quaternion algebra ramified exactly at `p`. On the proof path:
`deuringEnd_every_prime` with its hypothesis discharged by `cmEpoch_supersingular`. -/
theorem cmEpoch_end (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime]
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (W : WeierstrassCurve κ) [W.IsElliptic]
    (hcm : (W.j = 8000 ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∨ (W.j = 54000 ∧ p % 3 = 2 ∧ p ≠ 2) ∨
      (W.j = 287496 ∧ p % 4 = 3)) :
    ∃ (a b : ℚ) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (θ : ↥(WeierstrassCurve.rationalEndSubring κ W) →+* ℍ[ℚ, a, b]),
      IsDefiniteRamifiedExactlyAt a b p ∧ IsMaximalOrder Λ ∧ Function.Injective θ ∧
        Set.range θ = (Λ : Set ℍ[ℚ, a, b]) :=
  deuringEnd_every_prime hD hCD hfin p κ W (cmEpoch_supersingular W hcm)

end RH.OggShtuka
