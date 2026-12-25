import Vendor.Whole.Dec14.TwistLadder.TwistLadder
import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.Whole.Dec14.FreyCollapse.FreyCollapse

/-!
# Hasse for the twist at every `n`: the Kloosterman curve on P2M's spin circle

Join J7 of `dag/plans/2026-12-23_physics_maths_diagnostic.md` §0.1. The twist ladder (`RH.TwistLadder`) counts the
affine points of `E_a : y² + xy = x³ + a` over any field `F` with `2ⁿ` elements (`curve_count`:
`#curveAffine a + 1 = 2ⁿ + K(a)`) and checks Hasse's bound `(W − 1)² ≤ 4·2ⁿ` in the kernel at `n = 3, …, 8`
(`weil_3_to_8`); its Lucas tower (`kloosterman_lucas`, `kloosterman_lucas_succ`, `kloosterman_rotation`) took the zeta
function of `E_a` as an input. This file supplies that input from the tree's Hasse theorem, at every `n`.

Used by name:
* the curve: `RH.FreyCollapse.kloostermanCurve a = ⟨1, 0, 0, 0, a⟩` and `kloostermanCurve_Δ` (`Δ = −a(1 + 432a)`);
* the count: `RH.TwistLadder.curve_count`, `walsh_eq_kloosterman`, `kloosterman_zero`, `curveAffine`;
  Mathlib's `WeierstrassCurve.Affine.pointEquiv` (points of an elliptic curve = affine solutions plus `0`);
* Hasse: `RH.FreyStitch.hasse_bound`, `spin_circle`, `card_tower` (all from P2M's
  `WeilConjectures.hasse_elliptic_curve`), with the FLT tree's `WeierstrassCurve.traceOfFrobenius`;
* the tower: `RH.TwistLadder.kloosterman_lucas`, `kloosterman_lucas_succ`, `kloosterman_rotation`, `exists_angle`,
  and `RH.LucasDiophantine.lucasV_vacuum`, `lucasV_one`; Mathlib's `FiniteField.Extension`, `natCard_extension`.

New here (the join):
* `kloostermanCurve_Δ_of_char_two`, `isElliptic_iff`: in characteristic 2, `Δ(E_a) = a`, so `E_a` is elliptic exactly
  when `a ≠ 0`;
* `card_point`, `card_point_eq`: `#E_a(F) = #curveAffine a + 1 = 2ⁿ + K(a)` for Mathlib's `Point`;
* `traceOfFrobenius_eq`: the trace of Frobenius of `E_a` is `1 − K(a)`;
* **`kloosterman_hasse`**: `(K(a) − 1)² ≤ 4·2ⁿ` for every `n ≥ 1`, every `F` with `2ⁿ` elements and `a ≠ 0`
  (`kloosterman_hasse_all`: every `a`, the label `a = 0` on its own since `K(0) = 0`);
* **`walsh_hasse`**: `(W(u, v) − 1)² ≤ 4·2ⁿ` for `u ≠ 0`, i.e. `weil_3_to_8` at every `n`;
* **`twist_spin_circle`**: `1 − K(a)` is `α + ᾱ` with `|α| = √q`, `αᾱ = q`, and `#E_a(𝔽_{qᵐ}) = qᵐ + 1 − αᵐ − ᾱᵐ`;
* the tower with no input: `baseChange_kloostermanCurve`, `card_extension_point`
  (`#E_a(𝔽_{qᵏ}) = q^k + K_k(a)` over `FiniteField.Extension F 2 k`), `towerN_formula`, `towerN_eq_towerK` (the two
  hypotheses `hN`, `hK` of `kloosterman_lucas`, proved), **`kloosterman_extension_lucas`** (`K_k = 1 − V_k(1 − K₁, q)`),
  `kloosterman_extension_one` (`K₁` over the degree-1 extension is `K(a)`), `towerK_succ`, **`towerK_rotation`** and
  **`kloosterman_extension_rotation`** (`K_k = 1 − 2 q^{k/2} cos kθ` with a real `θ`), `kloosterman_extension_hasse`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset WeierstrassCurve WeierstrassCurve.Affine ComplexConjugate
open RH.TwistLadder RH.FreyCollapse RH.LucasDiophantine

namespace RH.TwistHasse

section Curve

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-! ## The curve `E_a` in characteristic 2 -/

/-- In characteristic 2 the discriminant of `E_a : y² + xy = x³ + a` is `a`: the tree's `Δ = −a(1 + 432a)`
(`kloostermanCurve_Δ`) read modulo 2. -/
theorem kloostermanCurve_Δ_of_char_two (a : F) : (kloostermanCurve a).Δ = a := by
  rw [kloostermanCurve_Δ]
  linear_combination (-a - 216 * a ^ 2) * CharP.cast_eq_zero F 2

/-- `E_a` is an elliptic curve exactly when `a ≠ 0`. -/
theorem isElliptic_iff (a : F) : (kloostermanCurve a).IsElliptic ↔ a ≠ 0 := by
  constructor
  · intro h
    have := h.isUnit
    rw [kloostermanCurve_Δ_of_char_two] at this
    exact this.ne_zero
  · intro ha
    exact ⟨by rw [kloostermanCurve_Δ_of_char_two]; exact ha.isUnit⟩

/-- Mathlib's Weierstrass equation of `kloostermanCurve a` is the twist ladder's `y² + xy = x³ + a`. -/
theorem equation_iff' (a x y : F) :
    (kloostermanCurve a).toAffine.Equation x y ↔ y ^ 2 + x * y = x ^ 3 + a := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [kloostermanCurve]

/-- **The points of `E_a` are the ladder's affine solutions and `0`.** For `a ≠ 0` every affine solution is
nonsingular (Mathlib's `pointEquiv`), so `#E_a(F) = #curveAffine a + 1`. -/
theorem card_point (a : F) [(kloostermanCurve a).IsElliptic] :
    Nat.card (kloostermanCurve a).toAffine.Point = (curveAffine a).card + 1 := by
  rw [Nat.card_congr (pointEquiv (kloostermanCurve a).toAffine)]
  rw [show Nat.card (WithZero {xy : F × F // (kloostermanCurve a).toAffine.Equation xy.1 xy.2}) =
    Nat.card (Option {xy : F × F // (kloostermanCurve a).toAffine.Equation xy.1 xy.2}) from rfl,
    Finite.card_option]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun xy : F × F => equation_iff' a xy.1 xy.2),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Mathlib's degree-`k` extension of `F` has characteristic 2. -/
theorem charP_extension (k : ℕ) [NeZero k] : CharP (FiniteField.Extension F 2 k) 2 :=
  charP_of_injective_algebraMap (algebraMap F _).injective 2

/-- **`#E_a(F) = 2ⁿ + K(a)`** for Mathlib's points of the elliptic curve `E_a` (`curve_count` through `card_point`). -/
theorem card_point_eq (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (a : F) [(kloostermanCurve a).IsElliptic] :
    (Nat.card (kloostermanCurve a).toAffine.Point : ℤ) = 2 ^ n + kloosterman n a := by
  rw [card_point, ← curve_count hF hn a]
  push_cast
  rfl

/-- **The twist's Kloosterman sum is a trace of Frobenius**: the FLT tree's `traceOfFrobenius` of `E_a` is
`q + 1 − #E_a(F) = 1 − K(a)`. -/
theorem traceOfFrobenius_eq (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (a : F)
    [(kloostermanCurve a).IsElliptic] :
    (kloostermanCurve a).traceOfFrobenius = 1 - kloosterman n a := by
  rw [WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card, card_point_eq hF hn, Nat.card_eq_fintype_card, hF]
  push_cast
  ring

/-! ## Hasse at every `n` -/

/-- **Hasse's bound for the twist at every `n`.** For every `n ≥ 1`, every field `F` with `2ⁿ` elements and every
`a ≠ 0`: `(K(a) − 1)² ≤ 4·2ⁿ`. It is `RH.FreyStitch.hasse_bound` (P2M's Hasse theorem) for `E_a`, whose trace of
Frobenius is `1 − K(a)`. -/
theorem kloosterman_hasse (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) :
    (kloosterman n a - 1) ^ 2 ≤ 4 * 2 ^ n := by
  have := (isElliptic_iff a).2 ha
  have h := RH.FreyStitch.hasse_bound (kloostermanCurve a)
  rw [traceOfFrobenius_eq hF hn, Nat.card_eq_fintype_card, hF] at h
  push_cast at h
  linarith [h]

/-- The bound for every label `a`: at `a = 0` the curve is singular, but `K(0) = 0` (`kloosterman_zero`) and
`(0 − 1)² = 1 ≤ 4·2ⁿ`. -/
theorem kloosterman_hasse_all (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (a : F) :
    (kloosterman n a - 1) ^ 2 ≤ 4 * 2 ^ n := by
  by_cases ha : a = 0
  · subst ha
    rw [kloosterman_zero hF hn]
    have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  · exact kloosterman_hasse hF hn ha

/-- The Walsh coefficient with label `uv = 0`: `W(u, 0) = K(0) = 0` for `u ≠ 0`. -/
theorem walsh_label_zero (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {u : F} (hu : u ≠ 0) : walsh n u 0 = 0 := by
  rw [walsh_eq_kloosterman hu, mul_zero, kloosterman_zero hF hn]

/-- **`weil_3_to_8` at every `n`**: `(W(u, v) − 1)² ≤ 4·2ⁿ` for every `u ≠ 0` and every `v`, over every field with
`2ⁿ` elements. `W(u, v) = K(uv)` (`walsh_eq_kloosterman`); for `v ≠ 0` this is Hasse for `E_{uv}`, for `v = 0` it is
`walsh_label_zero`. -/
theorem walsh_hasse (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {u : F} (hu : u ≠ 0) (v : F) :
    (walsh n u v - 1) ^ 2 ≤ 4 * 2 ^ n := by
  rw [walsh_eq_kloosterman hu]
  exact kloosterman_hasse_all hF hn _

/-! ## The twist on the spin circle -/

/-- **The twist as a point of the spin circle.** For `a ≠ 0`, `1 − K(a)` is `α + ᾱ` for a complex `α` with
`|α| = √q`, `αᾱ = q` (`q = 2ⁿ`), and `#E_a(𝔽_{qᵐ}) = qᵐ + 1 − (αᵐ + ᾱᵐ)` for every `m ≥ 1`:
`RH.FreyStitch.spin_circle` for `E_a`, with `traceOfFrobenius_eq`. -/
theorem twist_spin_circle (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) :
    ∃ α : ℂ, ‖α‖ = √((2 : ℝ) ^ n) ∧ α + conj α = ((1 - kloosterman n a : ℤ) : ℂ) ∧ α * conj α = 2 ^ n ∧
      ∀ (m : ℕ) [NeZero m],
        (Nat.card ((kloostermanCurve a).baseChange (FiniteField.Extension F 2 m)).toAffine.Point : ℂ) =
          ((2 : ℂ) ^ n) ^ m + 1 - (α ^ m + conj α ^ m) := by
  have := (isElliptic_iff a).2 ha
  obtain ⟨α, hα, hs, hp, hm⟩ := RH.FreyStitch.spin_circle (p := 2) (kloostermanCurve a)
  have hq : Nat.card F = 2 ^ n := by rw [Nat.card_eq_fintype_card, hF]
  rw [traceOfFrobenius_eq hF hn] at hs
  refine ⟨α, ?_, hs, ?_, fun m _ => ?_⟩
  · rw [hα, hq]; push_cast; rfl
  · rw [hp, hq]; push_cast; rfl
  · rw [hm m, hq]; push_cast; rfl

/-- **The Walsh coefficient on the spin circle**: for `u, v ≠ 0`, `1 − W(u, v)` is `α + ᾱ` with `|α| = √q`,
`αᾱ = q`, the Frobenius pair of `E_{uv}`. -/
theorem walsh_spin_circle (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ α : ℂ, ‖α‖ = √((2 : ℝ) ^ n) ∧ α + conj α = ((1 - walsh n u v : ℤ) : ℂ) ∧ α * conj α = 2 ^ n ∧
      ∀ (m : ℕ) [NeZero m],
        (Nat.card ((kloostermanCurve (u * v)).baseChange (FiniteField.Extension F 2 m)).toAffine.Point : ℂ) =
          ((2 : ℂ) ^ n) ^ m + 1 - (α ^ m + conj α ^ m) := by
  rw [walsh_eq_kloosterman hu]
  exact twist_spin_circle hF hn (mul_ne_zero hu hv)

/-! ## The Lucas tower with no input -/

/-- Base change of `E_a` to an extension `L` is `E_a` with `a` read in `L`. -/
theorem baseChange_kloostermanCurve {L : Type} [Field L] [Algebra F L] (a : F) :
    (kloostermanCurve a).baseChange L = kloostermanCurve (algebraMap F L a) := by
  ext <;> simp [kloostermanCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- The degree-`k` extension of `F` has `2^{nk}` elements. -/
theorem card_extension (hF : Fintype.card F = 2 ^ n) (k : ℕ) [NeZero k]
    [Fintype (FiniteField.Extension F 2 k)] :
    Fintype.card (FiniteField.Extension F 2 k) = 2 ^ (n * k) := by
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card, hF, pow_mul]

/-- **`curve_count` up the tower**: `#E_a(𝔽_{qᵏ}) = 2^{nk} + K_k(a)`, `K_k` the Kloosterman sum over
`FiniteField.Extension F 2 k` (P2M's extension), for `a ≠ 0` and `k ≥ 1`. -/
theorem card_extension_point (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) (k : ℕ)
    [NeZero k] [Fintype (FiniteField.Extension F 2 k)] [DecidableEq (FiniteField.Extension F 2 k)] :
    (Nat.card ((kloostermanCurve a).baseChange (FiniteField.Extension F 2 k)).toAffine.Point : ℤ) =
      2 ^ (n * k) + kloosterman (n * k) (algebraMap F (FiniteField.Extension F 2 k) a) := by
  have := charP_extension (F := F) k
  have hb : algebraMap F (FiniteField.Extension F 2 k) a ≠ 0 := (map_ne_zero _).2 ha
  have := (isElliptic_iff _).2 hb
  rw [baseChange_kloostermanCurve]
  exact card_point_eq (card_extension hF k) (Nat.mul_pos hn (Nat.pos_of_ne_zero (NeZero.ne k))) _

/-- The point count of `E_a` over the degree-`k` extension (`0` at `k = 0`, the value `q⁰ + 1 − V₀` of the zeta
function's formula there): the sequence `N` of `kloosterman_lucas`. -/
def towerN (a : F) (k : ℕ) : ℤ :=
  if h : k = 0 then 0 else
    haveI : NeZero k := ⟨h⟩
    Nat.card ((kloostermanCurve a).baseChange (FiniteField.Extension F 2 k)).toAffine.Point

/-- The Kloosterman sum of `a` over the degree-`k` extension (`−1` at `k = 0`, the value `1 − V₀`): the sequence `K`
of `kloosterman_lucas`. -/
def towerK (n : ℕ) (a : F) (k : ℕ) : ℤ :=
  if h : k = 0 then -1 else
    haveI : NeZero k := ⟨h⟩
    letI := Fintype.ofFinite (FiniteField.Extension F 2 k)
    letI := Classical.decEq (FiniteField.Extension F 2 k)
    kloosterman (n * k) (algebraMap F (FiniteField.Extension F 2 k) a)

theorem towerN_eq (a : F) (k : ℕ) [NeZero k] :
    towerN a k = Nat.card ((kloostermanCurve a).baseChange (FiniteField.Extension F 2 k)).toAffine.Point := by
  rw [towerN, dif_neg (NeZero.ne k)]

/-- `towerK` is the Kloosterman sum over the extension, for any choice of the `Fintype` and `DecidableEq`
instances. -/
theorem towerK_eq (a : F) (k : ℕ) [NeZero k] [Fintype (FiniteField.Extension F 2 k)]
    [DecidableEq (FiniteField.Extension F 2 k)] :
    towerK n a k = kloosterman (n * k) (algebraMap F (FiniteField.Extension F 2 k) a) := by
  rw [towerK, dif_neg (NeZero.ne k)]
  congr 1 <;> exact Subsingleton.elim _ _

/-- **The input `hN` of `kloosterman_lucas`, proved**: `N_k = qᵏ + 1 − V_k(1 − K(a), q)` for every `k`, from
`RH.FreyStitch.card_tower` (P2M's zeta function of `E_a`) and `traceOfFrobenius_eq`. -/
theorem towerN_formula (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) (k : ℕ) :
    towerN a k = (2 ^ n : ℤ) ^ k + 1 - lucasV (1 - kloosterman n a) (2 ^ n : ℤ) k := by
  have := (isElliptic_iff a).2 ha
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [towerN]
  · have : NeZero k := ⟨hk.ne'⟩
    rw [towerN_eq, RH.FreyStitch.card_tower (p := 2) (kloostermanCurve a) k, lucasV_vacuum,
      traceOfFrobenius_eq hF hn, Nat.card_eq_fintype_card, hF]
    push_cast
    ring

/-- **The input `hK` of `kloosterman_lucas`, proved**: `N_k = qᵏ + K_k` for every `k` (`card_extension_point`). -/
theorem towerN_eq_towerK (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) (k : ℕ) :
    towerN a k = (2 ^ n : ℤ) ^ k + towerK n a k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [towerN, towerK]
  · have : NeZero k := ⟨hk.ne'⟩
    classical
    let := Fintype.ofFinite (FiniteField.Extension F 2 k)
    rw [towerN_eq, towerK_eq, card_extension_point hF hn ha k, ← pow_mul]

/-- `K₁ = K(a)`: the Kloosterman sum over the degree-1 extension is the one over `F` (both count `#E_a(F)`). -/
theorem towerK_one (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) :
    towerK n a 1 = kloosterman n a := by
  have h1 := towerN_formula hF hn ha 1
  have h2 := towerN_eq_towerK hF hn ha 1
  rw [lucasV_one] at h1
  linarith

/-- The Lucas tower as a statement about `towerK`: `K_k = 1 − V_k(1 − K(a), q)` for every `k`, the twist ladder's
`kloosterman_lucas` with both of its hypotheses supplied. -/
theorem towerK_lucas (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) (k : ℕ) :
    towerK n a k = 1 - lucasV (1 - kloosterman n a) (2 ^ n : ℤ) k := by
  have h := kloosterman_lucas (towerN_formula hF hn ha) (towerN_eq_towerK hF hn ha) k
  rwa [towerK_one hF hn ha] at h

/-- **The Lucas tower with no input.** For `a ≠ 0` in `F` (`2ⁿ` elements) and every `k ≥ 1`, the Kloosterman sum over
the degree-`k` extension is `K_k = 1 − V_k(1 − K₁, q)`, `q = 2ⁿ`, `K₁ = K(a)`. -/
theorem kloosterman_extension_lucas (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) (k : ℕ)
    [NeZero k] [Fintype (FiniteField.Extension F 2 k)] [DecidableEq (FiniteField.Extension F 2 k)] :
    kloosterman (n * k) (algebraMap F (FiniteField.Extension F 2 k) a) =
      1 - lucasV (1 - kloosterman n a) (2 ^ n : ℤ) k := by
  rw [← towerK_eq, towerK_lucas hF hn ha]

/-- `K₁` over Mathlib's degree-1 extension is `K(a)` over `F`. -/
theorem kloosterman_extension_one (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0)
    [Fintype (FiniteField.Extension F 2 1)] [DecidableEq (FiniteField.Extension F 2 1)] :
    kloosterman (n * 1) (algebraMap F (FiniteField.Extension F 2 1) a) = kloosterman n a := by
  rw [← towerK_eq, towerK_one hF hn ha]

/-- The recurrence up the tower, `kloosterman_lucas_succ` with its inputs supplied:
`1 − K_{k+2} = (1 − K(a))(1 − K_{k+1}) − q (1 − K_k)`. -/
theorem towerK_succ (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) (k : ℕ) :
    1 - towerK n a (k + 2) = (1 - kloosterman n a) * (1 - towerK n a (k + 1)) - 2 ^ n * (1 - towerK n a k) := by
  have h := kloosterman_lucas_succ (towerN_formula hF hn ha) (towerN_eq_towerK hF hn ha) k
  rwa [towerK_one hF hn ha] at h

/-- **The spin circle of the tower.** There is a real `θ` with `1 − K(a) = 2√q cos θ` (Hasse, `kloosterman_hasse`, puts
the trace on the circle, `exists_angle`), and then `K_k = 1 − 2 q^{k/2} cos kθ` for every `k`
(`kloosterman_rotation`). -/
theorem towerK_rotation (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) :
    ∃ θ : ℝ, (1 - kloosterman n a : ℝ) = 2 * √((2 : ℝ) ^ n) * Real.cos θ ∧
      ∀ k : ℕ, (towerK n a k : ℝ) = 1 - 2 * √((2 : ℝ) ^ n) ^ k * Real.cos (k * θ) := by
  have hb := kloosterman_hasse hF hn ha
  have habs : |(1 - kloosterman n a : ℝ)| ≤ 2 * √((2 : ℝ) ^ n) := by
    have h1 : ((1 - kloosterman n a : ℤ) : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
      exact_mod_cast (by nlinarith [hb] : (1 - kloosterman n a) ^ 2 ≤ 4 * 2 ^ n)
    have h4 : √(4 * (2 : ℝ) ^ n) = 2 * √((2 : ℝ) ^ n) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    push_cast at h1
    exact Real.abs_le_sqrt h1
  obtain ⟨θ, hθ⟩ := exists_angle (by positivity) habs
  refine ⟨θ, hθ, ?_⟩
  have hK : ∀ k, towerK n a k = 1 - lucasV (1 - towerK n a 1) ((2 ^ n : ℕ) : ℤ) k := by
    intro k
    rw [towerK_one hF hn ha, towerK_lucas hF hn ha]
    push_cast
    rfl
  have h1 : 1 - (towerK n a 1 : ℝ) = 2 * √((2 ^ n : ℕ) : ℝ) * Real.cos θ := by
    rw [towerK_one hF hn ha]
    push_cast
    exact hθ
  intro k
  have := kloosterman_rotation hK h1 k
  push_cast at this
  exact this

/-- **The Kloosterman sums of the tower on the spin circle.** For `a ≠ 0` there is a real `θ` with
`1 − K(a) = 2√q cos θ`, and for every `k ≥ 1` the Kloosterman sum over the degree-`k` extension is
`K_k = 1 − 2 q^{k/2} cos kθ`. -/
theorem kloosterman_extension_rotation (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) :
    ∃ θ : ℝ, (1 - kloosterman n a : ℝ) = 2 * √((2 : ℝ) ^ n) * Real.cos θ ∧
      ∀ (k : ℕ) [NeZero k] [Fintype (FiniteField.Extension F 2 k)] [DecidableEq (FiniteField.Extension F 2 k)],
        (kloosterman (n * k) (algebraMap F (FiniteField.Extension F 2 k) a) : ℝ) =
          1 - 2 * √((2 : ℝ) ^ n) ^ k * Real.cos (k * θ) := by
  obtain ⟨θ, hθ, hk⟩ := towerK_rotation hF hn ha
  refine ⟨θ, hθ, fun k _ _ _ => ?_⟩
  rw [← towerK_eq]
  exact hk k

/-- Hasse at every level of the tower: `(K_k − 1)² ≤ 4·2^{nk}` (`kloosterman_hasse` over the extension). -/
theorem kloosterman_extension_hasse (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) (k : ℕ)
    [NeZero k] [Fintype (FiniteField.Extension F 2 k)] [DecidableEq (FiniteField.Extension F 2 k)] :
    (kloosterman (n * k) (algebraMap F (FiniteField.Extension F 2 k) a) - 1) ^ 2 ≤ 4 * 2 ^ (n * k) := by
  have := charP_extension (F := F) k
  exact kloosterman_hasse (card_extension hF k) (Nat.mul_pos hn (Nat.pos_of_ne_zero (NeZero.ne k)))
    ((map_ne_zero _).2 ha)

end Curve

end RH.TwistHasse

end

#print axioms RH.TwistHasse.kloosterman_hasse
#print axioms RH.TwistHasse.kloosterman_hasse_all
#print axioms RH.TwistHasse.walsh_hasse
#print axioms RH.TwistHasse.traceOfFrobenius_eq
#print axioms RH.TwistHasse.twist_spin_circle
#print axioms RH.TwistHasse.walsh_spin_circle
#print axioms RH.TwistHasse.kloosterman_extension_lucas
#print axioms RH.TwistHasse.kloosterman_extension_one
#print axioms RH.TwistHasse.towerK_succ
#print axioms RH.TwistHasse.towerK_rotation
#print axioms RH.TwistHasse.kloosterman_extension_rotation
#print axioms RH.TwistHasse.kloosterman_extension_hasse
