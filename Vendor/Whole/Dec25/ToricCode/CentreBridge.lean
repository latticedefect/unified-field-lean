import Vendor.Whole.Dec25.ToricCode.SheetBridge
import Vendor.Whole.Dec25.ToricCode.SeamWordQ
import Vendor.Whole.Dec25.ToricCode.TwistArea

/-!
# From the centre deficit to the Wilson loops, for every gauge group

`SheetBridge.lean` passes a bound on the twist deficit of the time sheet through the Tomboulis–Yaffe inequality for the element
`-1` of `SU(2)`. Here the same is done on the lattice of OpenAI's statement for every gauge group `g` with a scalar centre
element `z = ω · 1`, `ω = chi q 1`, of any order `q ≥ 2`. A twist is then not its own inverse, so the base of the inequality is
not one stiffness but the mean of the deficits of the `q` powers of the twist. `Z` is `wilsonZ l β (coreHaar g)` and `Z_k` the
partition function twisted by `k` times the time sheet.

* **`deficit_electric`**: `1 - Re ⟨F⁰⟩` is the mean over `k` in `ℤ/q` of `1 - Z_k / Z`, for every integer field on the faces.
* **`wilson_le_of_centre_deficit`**: if `Z - Z_k ≤ Z δ` for every `k` then `|⟨W(R × T)⟩| ≤ ((d²)^t + 1) δ^t`, `t = R T / n²`,
  for the rectangles of `YangMills.KanazawaEndgame.tomboulis_yaffe`. **`wilson_area_of_centre_deficit`**: for `δ = x^(n²)` this
  is `((d²)^t + 1) x^(R T)`.
* `plaqCoboundary_cast`: modulo `q` the coboundary of a link field on a public plaquette is the sum of the field over the links
  of the tree's face with the signs `RH.ColourGlue.turn`. **`undoes_iff_undoesQ`**: so a public link field undoes the twist `n`
  modulo `q` on a set of faces exactly when some `z` has `UndoesQ (-n) z`. `sheet_smul_cast`: `k` times the time sheet is, with
  its sign changed, `planeSeamQ` of the pair `(i, 3)` with the value `-k`.
* **`centre_deficit_of_sheets`**, **`wilson_area_of_sheets`**: the assembly. The deletion bound `hdel`, and a family of sets of
  faces `oddQ` that meets every set on which a word cannot be undone (`hsub`) and is counted by size (`hsum`), are hypotheses;
  the conclusions are the deficit bound `Z - Z_k ≤ Z n² (576 ε)^(n²)`, `ε = 1 - e^{-2β}`, and the area law
  `|⟨W(R × T)⟩| ≤ ((d²)^t + 1) (1152 ε)^(R T)`.
* `centrePub`, `isScalar_centrePub`: for `q` dividing `n + 1` the group `SU(n + 1)` has such a `z`, the power `(n + 1)/q` of
  the tree's `RH.ColourGlue.centre (n + 1)`. `exists_prime_centre`: so every `SU(N)` with `N ≥ 2` has one of prime order.

On which theorems of the tree: `YangMills.KanazawaEndgame.tomboulis_yaffe`; `re_integral_electric_nonneg`,
`re_electric_le_deficit` and `pow_q_of_chi` of `YangMills.KanazawaTheorem2`; `RH.PenroseProcess.integral_vortexObs`;
`YangMills.plaqCoboundary_eq`; `rpow_area` of `SheetBridge.lean`. ym_gap's `WilsonAreaLaw.lean` (on disk in `.lake/ym_gap`,
under its own imports) has the first step as `integral_electricObs_zero` and the nonnegativity of the base as
`public_deficit_nonneg`; the two proofs here follow it.

What is not here: the three hypotheses of the assembly.

Why it is here: it is everything between the count of the odd sheets modulo `q` and the area law that does not depend on how
the sheets are counted.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 RH.CubeGlue RH.OpenaiLawBridge RH.PenroseProcess YangMills.SpecialUnitary
open YangMills (GaugeGroup timeAxis Axis Site Directions Configuration wilsonLaw wilsonZ IsScalar twistedPartition
  plaqCoboundary plaqCoboundary_eq)
open YangMills.FluxSectors (chi)
open YangMills.VortexMerge (sheet vortexObs electricObs integrable_of_bound continuous_vortexObs norm_vortexObs_le)
open YangMills.WilsonDoubling (coreHaar rect L_pos)
open YangMills.KanazawaTheorem2 (pow_q_of_chi re_integral_electric_nonneg re_electric_le_deficit)
open YangMills.KanazawaEndgame (tomboulis_yaffe)

variable {g : GaugeGroup} {l : ℕ+}

/-! ## The base of the inequality -/

theorem wilsonZ_pos (β : ℝ) : 0 < wilsonZ l β (coreHaar g) := by
  rw [← cellZ_one_eq_wilsonZ]
  exact YangMills.PinnedStiffness.cellZ_pos β _ _

/-- With no twist the twisted partition function is the Wilson partition function. -/
theorem twistedPartition_zero (β : ℝ) (haar : Measure g.image) (ω : ℂ) :
    twistedPartition (l := l) β haar ω 0 = wilsonZ l β haar := by
  unfold twistedPartition wilsonZ
  simp only [YangMills.twistedEnergy_zero]

/-- **The base of the Tomboulis–Yaffe inequality is the mean of the deficits of the powers of the twist.** -/
theorem deficit_electric (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q]
    (n : Site l × Directions → ℤ) :
    1 - (∫ U, electricObs β ω q n 0 U ∂wilsonLaw g l β (coreHaar g)).re =
      (q : ℝ)⁻¹ * ∑ k : ZMod q,
        (1 - twistedPartition β (coreHaar g) ω ((k.val : ℤ) • n) / wilsonZ l β (coreHaar g)) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h : ∫ U, electricObs β ω q n 0 U ∂wilsonLaw g l β (coreHaar g) =
      (((q : ℝ)⁻¹ * ∑ k : ZMod q,
        twistedPartition β (coreHaar g) ω ((k.val : ℤ) • n) / wilsonZ l β (coreHaar g) : ℝ) : ℂ) := by
    unfold electricObs
    simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_of_bound (coreHaar g) β
      (continuous_vortexObs β ω _).measurable (norm_vortexObs_le hz.norm_eq_one β _)]
    simp only [integral_vortexObs]
    push_cast
    rfl
  rw [h, Complex.ofReal_re, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    mul_sub, inv_mul_cancel₀ hq]

/-- The base for the time sheet is nonnegative, on a torus of even side. -/
theorem sheet_deficit_nonneg {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) :
    0 ≤ 1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re := by
  have : Fact (1 < q) := ⟨hq⟩
  have h0 := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) (L_pos hL) (1 : ZMod q)
  have h1 := re_electric_le_deficit hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) (L_pos hL)
    (m := (1 : ZMod q)) one_ne_zero
  simp only [Nat.cast_zero] at h0 h1
  exact h0.trans h1

/-! ## The Wilson loops -/

/-- **A bound on the deficits of the powers of the sheet's twist bounds the Wilson loops**, for every gauge group with a scalar
centre element of order `q`. -/
theorem wilson_le_of_centre_deficit {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') {δ : ℝ}
    (hδ : ∀ k : ZMod q, wilsonZ l β (coreHaar g) -
      twistedPartition β (coreHaar g) ω ((k.val : ℤ) • sheet (l := l) i 0 0) ≤ wilsonZ l β (coreHaar g) * δ) :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ≤
      (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1) *
        δ ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := tomboulis_yaffe hL β hz hq hωχ hi p q' R T hR hT hq'
  have h0 := sheet_deficit_nonneg hL β hz hq (pow_q_of_chi hωχ) hi
  have hZ : 0 < wilsonZ l β (coreHaar g) := wilsonZ_pos β
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  have hle : 1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re ≤ δ := by
    rw [deficit_electric β hz, inv_mul_le_iff₀ hq0]
    calc _ ≤ ∑ _k : ZMod q, δ := Finset.sum_le_sum fun k _ => by
          rw [one_sub_div hZ.ne', div_le_iff₀ hZ, mul_comm]
          exact hδ k
      _ = q * δ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hle (by positivity)) (by positivity))

/-- **The area form**: if the deficits are at most `x^(n²)` of `Z`, the Wilson loop falls like `x^(R T)`. -/
theorem wilson_area_of_centre_deficit {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') {x : ℝ} (hx : 0 ≤ x)
    (hδ : ∀ k : ZMod q, wilsonZ l β (coreHaar g) -
      twistedPartition β (coreHaar g) ω ((k.val : ℤ) • sheet (l := l) i 0 0) ≤
        wilsonZ l β (coreHaar g) * x ^ (l.val ^ 2)) :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ≤
      (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1) * x ^ (R * T) := by
  have h := wilson_le_of_centre_deficit hL β hz hq hωχ hi p q' R T hR hT hq' hδ
  have e := rpow_area (K := 2) zero_le_two hx l (R * T)
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), div_self (two_ne_zero' ℝ), Real.one_rpow, one_mul] at e
  push_cast at e
  rwa [e] at h

/-! ## The dictionary between the public lattice and the tree's faces -/

/-- **Modulo `q` the public coboundary is the signed sum over the links of the tree's face.** -/
theorem plaqCoboundary_cast {m : ℕ+} {q : ℕ} (k : Site m × Axis → ℤ) (p : Face m) :
    ((plaqCoboundary (l := m) k p : ℤ) : ZMod q) =
      ∑ e : Link m, ((RH.ColourGlue.turn p e : ℤ) : ZMod q) * ((k e : ℤ) : ZMod q) := by
  rw [plaqCoboundary_eq]
  simp only [RH.ColourGlue.turn, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, add_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- **A public link field undoes the twist `n` modulo `q` exactly when the tree's words say so.** -/
theorem undoes_iff_undoesQ {m : ℕ+} {q : ℕ} [NeZero q] (n : Site m × Directions → ℤ) (S : Finset (Face m)) :
    (∃ k : Site m × Axis → ℤ, ∀ p ∈ S, (q : ℤ) ∣ n p + plaqCoboundary k p) ↔
      ∃ z : Link m → ZMod q, UndoesQ (L := m) (fun p => -((n p : ℤ) : ZMod q)) z S := by
  have key : ∀ (k : Site m × Axis → ℤ) (p : Face m), (q : ℤ) ∣ n p + plaqCoboundary (l := m) k p ↔
      ∑ e : Link m, ((RH.ColourGlue.turn p e : ℤ) : ZMod q) * ((k e : ℤ) : ZMod q) = -((n p : ℤ) : ZMod q) := by
    intro k p
    rw [← plaqCoboundary_cast, eq_neg_iff_add_eq_zero, add_comm, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨fun e => ((k e : ℤ) : ZMod q), fun p hp => (key k p).1 (hk p hp)⟩
  · rintro ⟨z, hz⟩
    refine ⟨fun e => ((z e).val : ℤ), fun p hp => (key _ p).2 ?_⟩
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hz p hp

/-- `k` times the time sheet, with its sign changed, is the seam of the pair `(i, 3)` with the value `-k`. -/
theorem sheet_smul_cast {m : ℕ+} {q : ℕ} [NeZero q] {i : Fin 4} (hi : i < 3) (a b : ZMod m) (k : ZMod q) :
    (fun p : Face m => -((((k.val : ℤ) • sheet (l := m) i a b) p : ℤ) : ZMod q)) =
      planeSeamQ (⟨(i, 3), hi⟩ : Pair) a b (-k) := by
  funext p
  have h : p.2 = (⟨(i, 3), hi⟩ : Pair) ↔ p.2.val = (i, timeAxis) := Subtype.ext_iff
  have hc : (p.2.val = (i, timeAxis) ∧ p.1 i = a ∧ p.1 timeAxis = b) ↔
      (p.2 = (⟨(i, 3), hi⟩ : Pair) ∧ p.1 i = a ∧ p.1 3 = b) := by rw [h]; rfl
  simp only [Pi.smul_apply, smul_eq_mul, sheet, planeSeamQ, hc]
  split_ifs <;> simp

/-! ## The assembly -/

/-- **The deficits of the sheet from a count of sets of faces.** `hdel` is the deletion bound, `hsub` and `hsum` say that the
family `oddQ w` meets every set of faces on which the word `w` cannot be undone and is counted by size for a seam. -/
theorem centre_deficit_of_sheets {β : ℝ} (hβ : 0 ≤ β) {ω : ℂ} {q : ℕ} [NeZero q]
    (hdel : ∀ (n : Site l × Directions → ℤ) (𝒲 : Finset (Finset (Site l × Directions))),
      (∀ S : Finset (Site l × Directions),
        (¬∃ k : Site l × Axis → ℤ, ∀ p ∈ S, (q : ℤ) ∣ n p + plaqCoboundary k p) → ∃ A ∈ 𝒲, A ⊆ S) →
      wilsonZ l β (coreHaar g) - twistedPartition β (coreHaar g) ω n ≤
        wilsonZ l β (coreHaar g) * ∑ A ∈ 𝒲, (1 - Real.exp (-(2 * β))) ^ A.card)
    (oddQ : (Face l → ZMod q) → Finset (Finset (Face l)))
    (hsub : ∀ (w : Face l → ZMod q) (S : Finset (Face l)), (¬∃ z : Link l → ZMod q, UndoesQ w z S) → ∃ A ∈ oddQ w, A ⊆ S)
    (hsum : ∀ (r : Pair) (a b : ZMod l) (u : ZMod q), u ≠ 0 →
      ∑ A ∈ oddQ (planeSeamQ r a b u), (1 - Real.exp (-(2 * β))) ^ A.card ≤
        (l.val : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (l.val ^ 2))
    {i : Axis} (hi : i ≠ timeAxis) (k : ZMod q) :
    wilsonZ l β (coreHaar g) - twistedPartition β (coreHaar g) ω ((k.val : ℤ) • sheet (l := l) i 0 0) ≤
      wilsonZ l β (coreHaar g) *
        ((l.val : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (l.val ^ 2)) := by
  have hZ : 0 < wilsonZ l β (coreHaar g) := wilsonZ_pos β
  have hX : 0 ≤ (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) := mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ)
  by_cases hk : k = 0
  · rw [hk, ZMod.val_zero, Nat.cast_zero, zero_smul, twistedPartition_zero, sub_self]
    positivity
  · refine (hdel _ (oddQ (planeSeamQ (⟨(i, 3), lt_three_of_ne hi⟩ : Pair) 0 0 (-k))) fun S hS => ?_).trans
      (mul_le_mul_of_nonneg_left (hsum _ 0 0 (-k) (neg_ne_zero.2 hk)) hZ.le)
    rw [undoes_iff_undoesQ, sheet_smul_cast (lt_three_of_ne hi)] at hS
    exact hsub _ S hS

/-- **The area law from a count of sets of faces**, for every gauge group with a scalar centre element of order `q`. -/
theorem wilson_area_of_sheets {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β) {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1)
    (hdel : ∀ (n : Site l × Directions → ℤ) (𝒲 : Finset (Finset (Site l × Directions))),
      (∀ S : Finset (Site l × Directions),
        (¬∃ k : Site l × Axis → ℤ, ∀ p ∈ S, (q : ℤ) ∣ n p + plaqCoboundary k p) → ∃ A ∈ 𝒲, A ⊆ S) →
      wilsonZ l β (coreHaar g) - twistedPartition β (coreHaar g) ω n ≤
        wilsonZ l β (coreHaar g) * ∑ A ∈ 𝒲, (1 - Real.exp (-(2 * β))) ^ A.card)
    (oddQ : (Face l → ZMod q) → Finset (Finset (Face l)))
    (hsub : ∀ (w : Face l → ZMod q) (S : Finset (Face l)), (¬∃ z : Link l → ZMod q, UndoesQ w z S) → ∃ A ∈ oddQ w, A ⊆ S)
    (hsum : ∀ (r : Pair) (a b : ZMod l) (u : ZMod q), u ≠ 0 →
      ∑ A ∈ oddQ (planeSeamQ r a b u), (1 - Real.exp (-(2 * β))) ^ A.card ≤
        (l.val : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (l.val ^ 2))
    {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ≤
      (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1) *
        (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (R * T) := by
  have hX : 0 ≤ (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) := mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ)
  have h2 : (l.val : ℝ) ^ 2 ≤ 2 ^ (l.val ^ 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := l.val ^ 2)).le
  refine wilson_area_of_centre_deficit hL β hz hq hωχ hi p q' R T hR hT hq' (mul_nonneg zero_le_two hX) fun k =>
    (centre_deficit_of_sheets hβ hdel oddQ hsub hsum hi k).trans
      (mul_le_mul_of_nonneg_left ?_ (wilsonZ_pos β).le)
  rw [mul_pow (2 : ℝ)]
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hX _)

/-! ## The centre of `SU(n + 1)` -/

/-- The power `(n + 1)/q` of the generator of the centre of `SU(n + 1)`, in the public gauge group. -/
def centrePub (n q : ℕ) : (suGroup n).image :=
  (show (suGroup n).image from suEquiv n (RH.ColourGlue.centre (n + 1))) ^ (((n + 1) / q : ℕ) : ℤ)

/-- **For `q` dividing `n + 1` the group `SU(n + 1)` has a scalar centre element with `ω = chi q 1`.** -/
theorem isScalar_centrePub {n q : ℕ} [NeZero q] (hqn : q ∣ n + 1) : IsScalar (centrePub n q) (chi q 1) := by
  have h : IsScalar (show (suGroup n).image from suEquiv n (RH.ColourGlue.centre (n + 1))) (RH.ColourGlue.root (n + 1)) := rfl
  have e : RH.ColourGlue.root (n + 1) ^ (((n + 1) / q : ℕ) : ℤ) = chi q 1 := by
    have hc := ZMod.stdAddChar_coe (N := q) 1
    rw [Int.cast_one] at hc
    obtain ⟨c, hc'⟩ := hqn
    have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hcC : (c : ℂ) ≠ 0 := by
      rintro h0
      have : c = 0 := by exact_mod_cast h0
      subst this
      omega
    have hN : ((n + 1 : ℕ) : ℂ) = q * c := by rw [hc']; push_cast; ring
    rw [chi, hc, zpow_natCast, hc', Nat.mul_div_cancel_left c hq0, ← hc', RH.ColourGlue.root, ← Complex.exp_nat_mul, hN]
    congr 1
    push_cast
    field_simp
  exact e ▸ h.zpow _

/-- **Every `SU(n + 1)` with `n ≥ 1` has a scalar centre element of prime order.** -/
theorem exists_prime_centre (n : ℕ) (hn : 1 ≤ n) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (z : (suGroup n).image), IsScalar z (chi q 1) := by
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (show n + 1 ≠ 1 by omega)
  have : Fact q.Prime := ⟨hq⟩
  exact ⟨q, ⟨hq⟩, centrePub n q, isScalar_centrePub hqn⟩

end RH.ToricCode
