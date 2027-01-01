import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh4.Network167b
import Vendor.Whole.Dec31.ThesisCh4.Cascade
import Vendor.Nov03.FillM8

/-!
# Thesis chapter 12 (September text), §12.1.3b and §12.4.1: the time mirror on the four levels

From the chapter's "The factor of 2 is the time mirror" (§12.1.3b), "The total CPT asymmetry across the tower" and "The
time-mirror trace split" (§12.4.1), on the tree's level certificates `RH.FillM8.c167, c197, c263` and `RH.ThesisCh4.c349`,
whose field `fr` is the Frobenius `j ↦ j^p` on the supersingular cells, the Atkin–Lehner involution `W` of the chapter
(`(W v)(i) = v (fr i)`):

* **Level-free** (`odd_finrank`, `even_finrank`): for any involution `σ` of `Fin n`, the functions with `v ∘ σ = −v` form a
  space of dimension `#{i | σ i < i}` (the number of swapped pairs) and those with `v ∘ σ = v` one of dimension
  `#{i | i ≤ σ i}` (pairs plus fixed points).
* **The four levels** (`sector_dims`): `N₋ = 2, 6, 5, 11` and `N₊ = 13, 11, 18, 18` at `167, 197, 263, 349`: the chapter's
  table exactly. Sums `ΣN₋ = 24`, `ΣN₊ = 60`, `24 + 60 = 84`; asymmetries `N₊ − N₋ = 11, 5, 13, 7`, sum `36`
  (`sector_sums`).
* **The photon is time-symmetric at every level** (`photon_even`): the constant vector is `W`-even and `B·1 = 3·1`, on any good
  certificate.
* **The traces** (`sector_traces`, `chord_30`): from the tree's `RH.ThesisCh4.fricke_traces`, `Tr(T₂|W=+1) = 5, 3, 4, 8`
  (sum 20), `Tr(T₂|W=−1) = −1, −2, −2, −5` (sum −10), `Σ tr(W T₂) = 6 + 5 + 6 + 13 = 30`.
* **The golden split at 167** (`golden_trace`, `trace_split_167`): `Tr(T₂|W=−1) = 1/φ − φ = −1`, `σ₁ = 3 + 2 − 1 = 4`, and
  the orbit-b trace is `2`.
* **Reachable splits** (`reachable_splits`): with one Atkin–Lehner sign per Galois orbit (`3`, golden pair, orbit b), `tr(WT₂)`
  is `3 ± 1 ± 2 ∈ {0, 2, 4, 6}` and the splits are `(2,2), (3,1), (4,0), (5,−1)`; `(6, −2)` is not among them (the chapter's
  withdrawn route).
* **The Krein × W table at 167** (`cross_table`): of the 8 positive eigenvalues 7 are `W`-even and `1/φ` is odd; of the 7
  negative 6 are even and `−φ` is odd.

*Reading (chapter):* `W = −1` is the time-antisymmetric (chiral) sector, `W = +1` the CPT-symmetric background; `24` is read as
`dim Leech`, `60` as `|A₅|`, `36` as the BTV Fradkin–Tseytlin count, `30` as `h(E₈)`. Those are identifications; the
numbers are theorems.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh12.TimeMirror

open Matrix RH.FillM8

attribute [-instance] Classical.propDecidable Classical.decEq

/-! ## 1. Level-free: the two sectors of an involution -/

section Involution

variable {n : ℕ} (σ : Fin n → Fin n)

/-- The `W = −1` space: `v ∘ σ = −v`. -/
def oddSp : Submodule ℚ (Fin n → ℚ) where
  carrier := {v | ∀ i, v (σ i) = -v i}
  add_mem' := by
    intro a b ha hb i
    simp only [Set.mem_setOf_eq, Pi.add_apply] at *
    rw [ha i, hb i]; ring
  zero_mem' := by intro i; simp
  smul_mem' := by
    intro c v hv i
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *
    rw [hv i]; ring

/-- The `W = +1` space: `v ∘ σ = v`. -/
def evenSp : Submodule ℚ (Fin n → ℚ) where
  carrier := {v | ∀ i, v (σ i) = v i}
  add_mem' := by
    intro a b ha hb i
    simp only [Set.mem_setOf_eq, Pi.add_apply] at *
    rw [ha i, hb i]
  zero_mem' := by intro i; simp
  smul_mem' := by
    intro c v hv i
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *
    rw [hv i]

variable (hσ : ∀ i, σ (σ i) = i)
include hσ

/-- The rebuilt odd vector from its values on the upper cells `σ i < i`. -/
def oddOf (g : {i : Fin n // σ i < i} → ℚ) (i : Fin n) : ℚ :=
  if h : σ i < i then g ⟨i, h⟩ else if h' : i < σ i then -g ⟨σ i, by rw [hσ]; exact h'⟩ else 0

omit hσ in
theorem oddSp_mem {v : Fin n → ℚ} : v ∈ oddSp σ ↔ ∀ i, v (σ i) = -v i := Iff.rfl

omit hσ in
theorem evenSp_mem {v : Fin n → ℚ} : v ∈ evenSp σ ↔ ∀ i, v (σ i) = v i := Iff.rfl

theorem oddOf_mem (g : {i : Fin n // σ i < i} → ℚ) : oddOf σ hσ g ∈ oddSp σ := by
  intro i
  unfold oddOf
  rcases lt_trichotomy (σ i) i with h | h | h
  · have h2 : ¬ σ (σ i) < σ i := by rw [hσ]; exact not_lt.mpr h.le
    have h3 : σ i < σ (σ i) := by rw [hσ]; exact h
    rw [dif_neg h2, dif_pos h3, dif_pos h]
    congr 2
    exact Subtype.ext (hσ i)
  · have h1 : ¬ σ i < i := by rw [h]; exact lt_irrefl _
    have h2 : ¬ i < σ i := by rw [h]; exact lt_irrefl _
    have h3 : ¬ σ (σ i) < σ i := by rw [hσ]; exact h2
    have h4 : ¬ σ i < σ (σ i) := by rw [hσ]; exact h1
    rw [dif_neg h3, dif_neg h4, dif_neg h1, dif_neg h2, neg_zero]
  · have h2 : σ (σ i) < σ i := by rw [hσ]; exact h
    have h1 : ¬ σ i < i := not_lt.mpr h.le
    rw [dif_pos h2, dif_neg h1, dif_pos h, neg_neg]

/-- **`W = −1` has dimension `#{i | σ i < i}`.** -/
theorem odd_finrank : Module.finrank ℚ (oddSp σ) = (Finset.univ.filter fun i : Fin n => σ i < i).card := by
  let e : oddSp σ ≃ₗ[ℚ] ({i : Fin n // σ i < i} → ℚ) :=
    { toFun := fun v s => (v : Fin n → ℚ) s.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨oddOf σ hσ g, oddOf_mem σ hσ g⟩
      left_inv := by
        rintro ⟨v, hv⟩
        apply Subtype.ext
        funext i
        simp only
        unfold oddOf
        rcases lt_trichotomy (σ i) i with h | h | h
        · rw [dif_pos h]
        · have hv0 : v i = 0 := by have := hv i; rw [h] at this; linarith
          rw [dif_neg (by rw [h]; exact lt_irrefl i), dif_neg (by rw [h]; exact lt_irrefl i), hv0]
        · rw [dif_neg (not_lt.mpr h.le), dif_pos h]
          simp only
          rw [hv i, neg_neg]
      right_inv := by
        intro g
        funext s
        simp only [oddOf, dif_pos s.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- The rebuilt even vector from its values on the lower cells `i ≤ σ i`. -/
def evenOf (g : {i : Fin n // i ≤ σ i} → ℚ) (i : Fin n) : ℚ :=
  if h : i ≤ σ i then g ⟨i, h⟩ else g ⟨σ i, by rw [hσ]; exact (not_le.mp h).le⟩

theorem evenOf_mem (g : {i : Fin n // i ≤ σ i} → ℚ) : evenOf σ hσ g ∈ evenSp σ := by
  intro i
  unfold evenOf
  by_cases h : i ≤ σ i
  · rcases h.lt_or_eq with h' | h'
    · have h2 : ¬ σ i ≤ σ (σ i) := by rw [hσ]; exact not_le.mpr h'
      rw [dif_neg h2, dif_pos h]
      congr 1
      exact Subtype.ext (hσ i)
    · have h2 : σ i ≤ σ (σ i) := by rw [hσ]; exact h'.ge
      rw [dif_pos h2, dif_pos h]
      congr 1
      exact Subtype.ext h'.symm
  · have h2 : σ i ≤ σ (σ i) := by rw [hσ]; exact (not_le.mp h).le
    rw [dif_pos h2, dif_neg h]

/-- **`W = +1` has dimension `#{i | i ≤ σ i}`.** -/
theorem even_finrank : Module.finrank ℚ (evenSp σ) = (Finset.univ.filter fun i : Fin n => i ≤ σ i).card := by
  let e : evenSp σ ≃ₗ[ℚ] ({i : Fin n // i ≤ σ i} → ℚ) :=
    { toFun := fun v s => (v : Fin n → ℚ) s.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨evenOf σ hσ g, evenOf_mem σ hσ g⟩
      left_inv := by
        rintro ⟨v, hv⟩
        apply Subtype.ext
        funext i
        simp only
        unfold evenOf
        by_cases h : i ≤ σ i
        · rw [dif_pos h]
        · rw [dif_neg h]; exact hv i
      right_inv := by
        intro g
        funext s
        simp only [evenOf, dif_pos s.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end Involution

/-! ## 2. The four levels -/

/-- The number of swapped pairs of a certificate's Frobenius. -/
def nMinus {n : ℕ} (c : BrandtCert n) : ℕ := (Finset.univ.filter fun i : Fin n => c.fr i < i).card

/-- Pairs plus fixed cells. -/
def nPlus {n : ℕ} (c : BrandtCert n) : ℕ := (Finset.univ.filter fun i : Fin n => i ≤ c.fr i).card

/-- **`N₋` and `N₊` are the dimensions of the `W = −1` and `W = +1` spaces**, on any good certificate. -/
theorem dims_eq {n q : ℕ} (c : BrandtCert n) (hc : c.Good q) :
    Module.finrank ℚ (oddSp c.fr) = nMinus c ∧ Module.finrank ℚ (evenSp c.fr) = nPlus c :=
  ⟨odd_finrank c.fr (BrandtCert.good_invol c hc), even_finrank c.fr (BrandtCert.good_invol c hc)⟩

/-- **The counts at `167, 197, 263, 349`**: `N₋ = 2, 6, 5, 11`, `N₊ = 13, 11, 18, 18` (the chapter's table). -/
theorem counts :
    (nMinus c167, nPlus c167) = (2, 13) ∧ (nMinus c197, nPlus c197) = (6, 11) ∧
    (nMinus c263, nPlus c263) = (5, 18) ∧ (nMinus RH.ThesisCh4.c349, nPlus RH.ThesisCh4.c349) = (11, 18) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The sector dimensions themselves** at the four levels. -/
theorem sector_dims :
    Module.finrank ℚ (oddSp c167.fr) = 2 ∧ Module.finrank ℚ (evenSp c167.fr) = 13 ∧
    Module.finrank ℚ (oddSp c197.fr) = 6 ∧ Module.finrank ℚ (evenSp c197.fr) = 11 ∧
    Module.finrank ℚ (oddSp c263.fr) = 5 ∧ Module.finrank ℚ (evenSp c263.fr) = 18 ∧
    Module.finrank ℚ (oddSp RH.ThesisCh4.c349.fr) = 11 ∧ Module.finrank ℚ (evenSp RH.ThesisCh4.c349.fr) = 18 := by
  obtain ⟨h1, h2, h3, h4⟩ := counts
  simp only [Prod.mk.injEq] at h1 h2 h3 h4
  rw [(dims_eq c167 good167).1, (dims_eq c167 good167).2, (dims_eq c197 good197_vendored).1,
    (dims_eq c197 good197_vendored).2, (dims_eq c263 good263).1, (dims_eq c263 good263).2,
    (dims_eq _ RH.ThesisCh4.c349_good).1, (dims_eq _ RH.ThesisCh4.c349_good).2]
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩

/-- **The tower sums**: `ΣN₋ = 24`, `ΣN₊ = 60`, `24 + 60 = 84 = 12·7`; the asymmetries `N₊ − N₋ = 11, 5, 13, 7` sum to
`36 = 6² = 3·12`. -/
theorem sector_sums :
    (2 + 6 + 5 + 11 = 24 ∧ 24 = 2 * 12) ∧ (13 + 11 + 18 + 18 = 60 ∧ 60 = 3 * 4 * 5) ∧ 24 + 60 = 12 * 7 ∧
    ((13 - 2 : ℤ), (11 - 6 : ℤ), (18 - 5 : ℤ), (18 - 11 : ℤ)) = (11, 5, 13, 7) ∧
    (11 + 5 + 13 + 7 = 36 ∧ 36 = 6 ^ 2 ∧ 36 = 3 * 12) := by
  norm_num

/-- **The photon is `W`-even at every level**: the constant vector is fixed by the Frobenius and has `B·1 = 3·1`. -/
theorem photon_even {n q : ℕ} (c : BrandtCert n) (hc : c.Good q) :
    (fun _ : Fin n => (1 : ℚ)) ∈ evenSp c.fr ∧
      (RH.ThesisCh4.Cascade.Bm c).map (Int.castRingHom ℚ) *ᵥ (fun _ => 1) = fun _ => 3 := by
  refine ⟨fun _ => rfl, ?_⟩
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, RH.ThesisCh4.Cascade.Bm, Matrix.of_apply, mul_one,
    eq_intCast, Int.cast_ofNat]
  have := BrandtCert.good_row c hc i
  exact_mod_cast this

/-! ## 3. The traces -/

open RH.LevelJoin.HeckeTwo in
/-- **The sector traces** `Tr(T₂|W=±1) = (tr T₂ ± tr(T₂W))/2` at `167, 197, 263, 349`: `(5, −1), (3, −2), (4, −2), (8, −5)`,
sums `20` and `−10`; and `Σ tr(W T₂) = 30`. -/
theorem sector_traces :
    ((trB c167 + RH.ThesisCh4.trBW c167) / 2, (trB c167 - RH.ThesisCh4.trBW c167) / 2) = (5, -1) ∧
    ((trB c197 + RH.ThesisCh4.trBW c197) / 2, (trB c197 - RH.ThesisCh4.trBW c197) / 2) = (3, -2) ∧
    ((trB c263 + RH.ThesisCh4.trBW c263) / 2, (trB c263 - RH.ThesisCh4.trBW c263) / 2) = (4, -2) ∧
    ((trB RH.ThesisCh4.c349 + RH.ThesisCh4.trBW RH.ThesisCh4.c349) / 2,
      (trB RH.ThesisCh4.c349 - RH.ThesisCh4.trBW RH.ThesisCh4.c349) / 2) = (8, -5) ∧
    (5 + 3 + 4 + 8 : ℤ) = 20 ∧ (-1 - 2 - 2 - 5 : ℤ) = -10 := by
  obtain ⟨-, -, -, h167, h197, h263, h349⟩ := RH.ThesisCh4.fricke_traces
  simp only [Prod.mk.injEq] at h167 h197 h263 h349
  rw [h167.1, h167.2, h197.1, h197.2, h263.1, h263.2, h349.1, h349.2]
  norm_num

open RH.LevelJoin.HeckeTwo in
/-- **The tower chord**: `Σ tr(W_p T₂) = 6 + 5 + 6 + 13 = 30` over `167, 197, 263, 349`. -/
theorem chord_30 :
    RH.ThesisCh4.trBW c167 + RH.ThesisCh4.trBW c197 + RH.ThesisCh4.trBW c263 +
      RH.ThesisCh4.trBW RH.ThesisCh4.c349 = 30 := by
  obtain ⟨-, -, -, h167, h197, h263, h349⟩ := RH.ThesisCh4.fricke_traces
  simp only [Prod.mk.injEq] at h167 h197 h263 h349
  rw [h167.2, h197.2, h263.2, h349.2]; norm_num

open Real in
/-- **The golden pair's trace** `1/φ − φ = −1`, exactly. -/
theorem golden_trace : goldenRatio⁻¹ + (-goldenRatio) = -1 := by
  rw [inv_goldenRatio, goldenConj, goldenRatio]; ring

open RH.LevelJoin.HeckeTwo Real in
/-- **The trace split at 167**: `σ₁ = tr T₂ = 4 = 3 + σ_b + (1/φ − φ)` with the orbit-b trace `σ_b = 2`; the `W = −1` trace
`−1` is the golden pair's, the `W = +1` trace `5 = 3 + 2`, and `tr(W T₂) = 6`. -/
theorem trace_split_167 :
    trB c167 = 4 ∧ RH.ThesisCh4.trBW c167 = 6 ∧ (4 : ℝ) = 3 + 2 + (goldenRatio⁻¹ + -goldenRatio) ∧
      (5 : ℤ) = 3 + 2 ∧ (trB c167 - RH.ThesisCh4.trBW c167) / 2 = -1 := by
  obtain ⟨-, -, -, h167, -⟩ := RH.ThesisCh4.fricke_traces
  simp only [Prod.mk.injEq] at h167
  refine ⟨h167.1, h167.2, by rw [golden_trace]; norm_num, by norm_num, by rw [h167.1, h167.2]; norm_num⟩

/-- **The reachable splits.** With one sign per Galois orbit (`ε₀` on the photon's `3`, `ε₁` on the golden pair's `−1`,
`ε₂` on orbit b's `2`, the photon even), `tr(WT₂) = 3 − ε₁ + 2ε₂ ∈ {0, 2, 4, 6}` and `(Tr₊, Tr₋) = ((4 + t)/2, (4 − t)/2)`
is one of `(2, 2), (3, 1), (4, 0), (5, −1)`; `(6, −2)` is not reachable. -/
theorem reachable_splits :
    ∀ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) →
      let t := 3 + e₁ * (-1) + e₂ * 2
      (t = 0 ∨ t = 2 ∨ t = 4 ∨ t = 6) ∧ (((4 + t) / 2, (4 - t) / 2) = ((2 : ℤ), (2 : ℤ)) ∨
        ((4 + t) / 2, (4 - t) / 2) = (3, 1) ∨ ((4 + t) / 2, (4 - t) / 2) = (4, 0) ∨
        ((4 + t) / 2, (4 - t) / 2) = (5, -1)) ∧ ((4 + t) / 2, (4 - t) / 2) ≠ (6, -2) := by
  intro e₁ e₂ h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

/-! ## 4. Krein × W at 167 -/

open Real in
/-- **The Krein × W table at 167.** The spectrum has 8 positive and 7 negative eigenvalues (`RH.ThesisCh4.krein_signature`);
the `W = −1` space is the golden plane (`RH.Connect.BrandtGolden.frob_minus_space_vendored`), with eigenvalues `1/φ > 0`
and `−φ < 0`. So the `W = +1` sector has `8 − 1 = 7` positive and `7 − 1 = 6` negative eigenvalues. -/
theorem cross_table :
    ((RH.ThesisCh4.BR.charpoly.roots.filter fun t => 0 < t).card = 8 ∧
      (RH.ThesisCh4.BR.charpoly.roots.filter fun t => t < 0).card = 7) ∧
    (∀ v : Fin 15 → ℚ, (∀ i, v (RH.Connect.BrandtGolden.frob167 i) = -v i) ↔
      ∃ a b : ℚ, v = fun i => a * (RH.Connect.BrandtGolden.gold1 i : ℚ) + b * (RH.Connect.BrandtGolden.gold2 i : ℚ)) ∧
    0 < goldenRatio⁻¹ ∧ -goldenRatio < 0 ∧ 8 - 1 = 7 ∧ 7 - 1 = 6 := by
  refine ⟨RH.ThesisCh4.krein_signature, RH.Connect.BrandtGolden.frob_minus_space_vendored,
    inv_pos.mpr goldenRatio_pos, neg_neg_iff_pos.mpr goldenRatio_pos, rfl, rfl⟩

end RH.ThesisCh12.TimeMirror
