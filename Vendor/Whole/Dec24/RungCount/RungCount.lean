import Mathlib
import Vendor.Whole.Dec24.D16Rung.Neighbours
import Vendor.Whole.Dec12.OpenaiErh.Rung32

/-!
# Kneser's count at every rung `8k`, for every Construction A lattice

Tom, 2026-12-24: "Count at every rung", "Extend the splitting of sums of squares to 8k coordinates, for every Construction A
lattice".

`RH.ShtukaFamily.Shtuka k` assumes Kneser's count: every class of rank `8k` has `photonCount (8k) p` `p`-neighbours, one per
isotropic line of `L/pL`. `RH.D16Rung.kneserCount16` proved it at rank 16 from the lattices. This file proves it at every
rank divisible by 4, so at every rung `8k`.

* **Sums of `4m` squares are split** (`toHypN_dot`, `hypNEquiv`, `card_sumSqN_eq_hyp`): over `𝔽_p`, `p` odd, the sum of `4m`
  squares is the hyperbolic form `u · v` on `𝔽_p^{2m} × 𝔽_p^{2m}`, block by block from the split quaternary form of
  `RH.HurwitzShtuka.toHyp` (`α² + β² = −1`).
* **Its isotropic vectors** (`sumSq_isotropic`): for every `n` with `4 ∣ n`, `n > 0`, the sum of `n` squares over `𝔽_p` has
  `(p − 1) · photonCount n p` nonzero isotropic vectors, by `RH.ShtukaFamily.photonCount_isotropic`; so `photonCount n p`
  isotropic lines (`card_lineVecsN`, `lines_eq_photonCount`).
* **Every Construction A lattice** (`kneserCount`): for any binary code of length `n`, `4 ∣ n`, reduction mod an odd prime maps
  its Construction A onto `𝔽_pⁿ` with kernel `pL` and carries `x · y` to the dot product (the lemmas of
  `RH.D16Rung.KneserCount`, which hold for every length), so `L/pL` has `photonCount n p` isotropic lines. The lattice form
  is `½ x · y`, and `2` is a unit mod `p`, so these are the isotropic lines of `L/pL` for the lattice's own form.
* **At every rung** (`kneserCount_rung`, `lines_rung`): length `8k`, `k ≥ 1`, `photonCount (8k) p` lines, the count in the
  `kneser` field of `RH.ShtukaFamily.Shtuka k`.
* **The lattices of the record** (`kneserCount_e8Pow`, `kneserCount_golay`, `kneserCount_rm32`, `kneserCount_qr32`): `E8^k`
  at every `k` (Hamming^k, `RH.CodeLadder.constrA_hamPow_iff`), the Golay lattice of rank 24 (`RH.CodeLadder.golayGen`), and
  the two non-isometric rank-32 lattices from `RM(2, 5)` and `QR(31)` (`RH.OpenAIERH.Tensor.rmGenF`, `qrGenF`).

Not here: which class each line's neighbour falls in (at rank 16, `RH.D16Rung.genusNbr`), and `p = 2`.
-/

set_option autoImplicit false

namespace RH.RungCount

open Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.ShtukaFamily RH.D16Rung

/-! ## 1. Sums of `4m` squares over `𝔽_p` are split -/

section Split

variable (m : ℕ)

/-- `Fin m × Fin 4 = Fin (4m)`. -/
def E4 : Fin m × Fin 4 ≃ Fin (m * 4) := finProdFinEquiv

/-- `Fin m × Fin 2 = Fin (2m)`. -/
def E2 : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv

variable {m} {p : ℕ} [Fact p.Prime]

/-- `4m` coordinates as `m` blocks of four. -/
def blk (x : Fin (m * 4) → ZMod p) (a : Fin m) : Fin 4 → ZMod p := fun b => x (E4 m (a, b))

/-- The sum of `4m` squares to the hyperbolic form, one block of four at a time. -/
def toHypN (α β : ZMod p) (x : Fin (m * 4) → ZMod p) : (Fin (m * 2) → ZMod p) × (Fin (m * 2) → ZMod p) :=
  (fun i => (RH.HurwitzShtuka.toHyp α β (blk x ((E2 m).symm i).1)).1 ((E2 m).symm i).2,
    fun i => (RH.HurwitzShtuka.toHyp α β (blk x ((E2 m).symm i).1)).2 ((E2 m).symm i).2)

/-- Its inverse. -/
def ofHypN (α β : ZMod p) (uv : (Fin (m * 2) → ZMod p) × (Fin (m * 2) → ZMod p)) : Fin (m * 4) → ZMod p :=
  fun i => RH.HurwitzShtuka.ofHyp α β
    (fun c => uv.1 (E2 m (((E4 m).symm i).1, c)), fun c => uv.2 (E2 m (((E4 m).symm i).1, c))) ((E4 m).symm i).2

/-- **`x · x = u · v`**: the sum of `4m` squares is the hyperbolic form on `𝔽_p^{2m} × 𝔽_p^{2m}`. -/
theorem toHypN_dot {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) (x : Fin (m * 4) → ZMod p) :
    (toHypN α β x).1 ⬝ᵥ (toHypN α β x).2 = x ⬝ᵥ x := by
  calc (toHypN α β x).1 ⬝ᵥ (toHypN α β x).2
      = ∑ q : Fin m × Fin 2, (RH.HurwitzShtuka.toHyp α β (blk x q.1)).1 q.2 *
          (RH.HurwitzShtuka.toHyp α β (blk x q.1)).2 q.2 :=
        Fintype.sum_equiv (E2 m).symm _ _ fun _ => rfl
    _ = ∑ a : Fin m, ∑ c : Fin 2, (RH.HurwitzShtuka.toHyp α β (blk x a)).1 c *
          (RH.HurwitzShtuka.toHyp α β (blk x a)).2 c := Fintype.sum_prod_type _
    _ = ∑ a : Fin m, (RH.HurwitzShtuka.toHyp α β (blk x a)).1 ⬝ᵥ
          (RH.HurwitzShtuka.toHyp α β (blk x a)).2 := rfl
    _ = ∑ a : Fin m, blk x a ⬝ᵥ blk x a :=
        Finset.sum_congr rfl fun a _ => RH.HurwitzShtuka.toHyp_dot h (blk x a)
    _ = ∑ a : Fin m, ∑ b : Fin 4, x (E4 m (a, b)) * x (E4 m (a, b)) := rfl
    _ = ∑ q : Fin m × Fin 4, x (E4 m q) * x (E4 m q) :=
        (Fintype.sum_prod_type (fun q : Fin m × Fin 4 => x (E4 m q) * x (E4 m q))).symm
    _ = x ⬝ᵥ x := Fintype.sum_equiv (E4 m) _ _ fun _ => rfl

/-- `toHypN` is a bijection, with inverse `ofHypN`. -/
def hypNEquiv (hp2 : p ≠ 2) {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) :
    (Fin (m * 4) → ZMod p) ≃ ((Fin (m * 2) → ZMod p) × (Fin (m * 2) → ZMod p)) where
  toFun := toHypN α β
  invFun := ofHypN α β
  left_inv x := by
    funext i
    have hl := (RH.HurwitzShtuka.hypEquiv hp2 h).left_inv (blk x ((E4 m).symm i).1)
    have hl' : RH.HurwitzShtuka.ofHyp α β (RH.HurwitzShtuka.toHyp α β (blk x ((E4 m).symm i).1)) =
        blk x ((E4 m).symm i).1 := hl
    simp only [ofHypN, toHypN, Equiv.symm_apply_apply]
    rw [hl']
    simp [blk]
  right_inv uv := by
    have hr : ∀ a : Fin m,
        RH.HurwitzShtuka.toHyp α β (blk (ofHypN α β uv) a) =
          (fun c => uv.1 (E2 m (a, c)), fun c => uv.2 (E2 m (a, c))) := by
      intro a
      have hb : blk (ofHypN α β uv) a =
          RH.HurwitzShtuka.ofHyp α β (fun c => uv.1 (E2 m (a, c)), fun c => uv.2 (E2 m (a, c))) := by
        funext b
        simp [blk, ofHypN]
      rw [hb]
      exact (RH.HurwitzShtuka.hypEquiv hp2 h).right_inv _
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show (RH.HurwitzShtuka.toHyp α β (blk (ofHypN α β uv) ((E2 m).symm i).1)).1 ((E2 m).symm i).2 = uv.1 i
      rw [hr]
      simp
    · show (RH.HurwitzShtuka.toHyp α β (blk (ofHypN α β uv) ((E2 m).symm i).1)).2 ((E2 m).symm i).2 = uv.2 i
      rw [hr]
      simp

/-- **The sum of `4m` squares over `𝔽_p` is split**: its isotropic vectors are in bijection with those of the hyperbolic
form on `𝔽_p^{2m} × 𝔽_p^{2m}`. -/
theorem card_sumSqN_eq_hyp (hp2 : p ≠ 2) :
    ((univ : Finset (Fin (m * 4) → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card =
      ((univ : Finset ((Fin (m * 2) → ZMod p) × (Fin (m * 2) → ZMod p))).filter fun v => v.1 ⬝ᵥ v.2 = 0).card := by
  obtain ⟨α, β, h⟩ := ZMod.sq_add_sq p (-1)
  refine Finset.card_equiv (hypNEquiv hp2 h) fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show hypNEquiv hp2 h x = toHypN α β x from rfl, toHypN_dot h]

theorem card_hyp_reindex {a b : ℕ} (h : a = b) :
    ((univ : Finset ((Fin a → ZMod p) × (Fin a → ZMod p))).filter fun v => v.1 ⬝ᵥ v.2 = 0).card =
      ((univ : Finset ((Fin b → ZMod p) × (Fin b → ZMod p))).filter fun v => v.1 ⬝ᵥ v.2 = 0).card := by
  subst h; rfl

theorem card_sumSq_reindex {a b : ℕ} (h : a = b) :
    ((univ : Finset (Fin a → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card =
      ((univ : Finset (Fin b → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card := by
  subst h; rfl

/-- **The isotropic vectors of a sum of `n` squares, `4 ∣ n`**: `(p − 1) · photonCount n p` nonzero ones. -/
theorem sumSq_isotropic {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) (hp2 : p ≠ 2) :
    ((((univ : Finset (Fin n → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card : ℕ) : ℤ) - 1 =
      ((p : ℤ) - 1) * (photonCount n p : ℤ) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 1 ≤ m := by omega
  rw [card_sumSq_reindex (show 4 * m = m * 4 by ring), card_sumSqN_eq_hyp hp2,
    card_hyp_reindex (show m * 2 = (2 * m - 1) + 1 by omega)]
  have h := photonCount_isotropic p (2 * m - 1)
  rw [show 2 * (2 * m - 1 + 1) = 4 * m by omega] at h
  exact h

end Split

/-! ## 2. The isotropic lines -/

section Lines

variable (n p : ℕ) [Fact p.Prime]

/-- The nonzero isotropic vectors of `𝔽_pⁿ` with the sum of squares: by `kneserCount`, those of `L/pL`. -/
def lineVecsN : Finset (Fin n → ZMod p) := univ.filter fun vb => vb ≠ 0 ∧ vb ⬝ᵥ vb = 0

/-- `|lineVecsN| = (p − 1) · photonCount n p` for `4 ∣ n`, `n > 0`, `p` odd. -/
theorem card_lineVecsN {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) (hp2 : p ≠ 2) :
    (lineVecsN n p).card = (p - 1) * photonCount n p := by
  have h := sumSq_isotropic (p := p) h4 hn hp2
  have he : lineVecsN n p = ((univ : Finset (Fin n → ZMod p)).filter fun x => x ⬝ᵥ x = 0).erase 0 := by
    ext x
    simp [lineVecsN, and_comm]
  have h0 : (0 : Fin n → ZMod p) ∈ (univ : Finset (Fin n → ZMod p)).filter fun x => x ⬝ᵥ x = 0 := by simp
  rw [he, Finset.card_erase_of_mem h0]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hc : 1 ≤ ((univ : Finset (Fin n → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card :=
    Finset.card_pos.2 ⟨0, h0⟩
  zify [hp1, hc]
  exact h

/-- **`photonCount n p` isotropic lines**: the isotropic vectors divided by the `p − 1` nonzero scalars. -/
theorem lines_eq_photonCount {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) (hp2 : p ≠ 2) :
    (lineVecsN n p).card / (p - 1) = photonCount n p := by
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  rw [card_lineVecsN p h4 hn hp2, Nat.mul_div_cancel_left _ hp1]

end Lines

/-! ## 3. Every Construction A lattice, every rung -/

section ConstrA

variable {p : ℕ} [Fact p.Prime]

/-- **Kneser's count for Construction A of any binary code of length `n`, `4 ∣ n`**, at every odd prime: reduction mod `p`
maps `L` onto `𝔽_pⁿ` with kernel `pL` and carries `x · y` to the dot product, and `L/pL` has `photonCount n p` isotropic
lines. -/
theorem kneserCount {n k : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) (hp2 : p ≠ 2) (gen : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (∀ r : Fin n → ZMod p, ∃ y ∈ constrA gen, redModP n p y = r) ∧
    (∀ y ∈ constrA gen, redModP n p y = 0 ↔ ∃ z ∈ constrA gen, y = (p : ℤ) • z) ∧
    (∀ y y' : Fin n → ℤ, ((y ⬝ᵥ y' : ℤ) : ZMod p) = redModP n p y ⬝ᵥ redModP n p y') ∧
    (lineVecsN n p).card = (p - 1) * photonCount n p ∧
    (lineVecsN n p).card / (p - 1) = photonCount n p :=
  ⟨redModP_surjective hp2 gen, fun _ hy => redModP_eq_zero_iff hp2 gen hy, redModP_dot,
    card_lineVecsN p h4 hn hp2, lines_eq_photonCount p h4 hn hp2⟩

/-- **At every rung `8k`**: for every binary code of length `8k`, `k ≥ 1`, Construction A mod an odd prime is `𝔽_p^{8k}`
with the sum of squares, with `photonCount (8k) p` isotropic lines: the count of the `kneser` field of
`RH.ShtukaFamily.Shtuka k`. -/
theorem kneserCount_rung {k j : ℕ} (hk : 1 ≤ k) (hp2 : p ≠ 2) (gen : Matrix (Fin j) (Fin (8 * k)) (ZMod 2)) :
    (∀ r : Fin (8 * k) → ZMod p, ∃ y ∈ constrA gen, redModP (8 * k) p y = r) ∧
    (∀ y ∈ constrA gen, redModP (8 * k) p y = 0 ↔ ∃ z ∈ constrA gen, y = (p : ℤ) • z) ∧
    (lineVecsN (8 * k) p).card / (p - 1) = photonCount (8 * k) p :=
  let h := kneserCount (⟨2 * k, by ring⟩ : 4 ∣ 8 * k) (by omega) hp2 gen
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- The isotropic lines at the rung `8k`: `photonCount (8k) p`. -/
theorem lines_rung {k : ℕ} (hk : 1 ≤ k) (hp2 : p ≠ 2) :
    (lineVecsN (8 * k) p).card / (p - 1) = photonCount (8 * k) p :=
  lines_eq_photonCount p ⟨2 * k, by ring⟩ (by omega) hp2

/-- **`E8^k`** (Construction A of Hamming^k), every `k ≥ 1`. -/
theorem kneserCount_e8Pow {k : ℕ} (hk : 1 ≤ k) (hp2 : p ≠ 2) :
    (∀ r : Fin (k * 8) → ZMod p, ∃ y ∈ constrA (hamPow k), redModP (k * 8) p y = r) ∧
    (∀ y ∈ constrA (hamPow k), redModP (k * 8) p y = 0 ↔ ∃ z ∈ constrA (hamPow k), y = (p : ℤ) • z) ∧
    (lineVecsN (k * 8) p).card / (p - 1) = photonCount (k * 8) p :=
  let h := kneserCount (⟨2 * k, by ring⟩ : 4 ∣ k * 8) (by omega) hp2 (hamPow k)
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- **Rank 24: the Golay lattice** (Construction A of the extended Golay code). -/
theorem kneserCount_golay (hp2 : p ≠ 2) :
    (∀ r : Fin 24 → ZMod p, ∃ y ∈ constrA golayGen, redModP 24 p y = r) ∧
    (∀ y ∈ constrA golayGen, redModP 24 p y = 0 ↔ ∃ z ∈ constrA golayGen, y = (p : ℤ) • z) ∧
    (lineVecsN 24 p).card / (p - 1) = photonCount 24 p :=
  let h := kneserCount (by norm_num : 4 ∣ 24) (by norm_num) hp2 golayGen
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- **Rank 32: the `RM(2, 5)` lattice.** -/
theorem kneserCount_rm32 (hp2 : p ≠ 2) :
    (∀ r : Fin 32 → ZMod p, ∃ y ∈ constrA rmGenF, redModP 32 p y = r) ∧
    (∀ y ∈ constrA rmGenF, redModP 32 p y = 0 ↔ ∃ z ∈ constrA rmGenF, y = (p : ℤ) • z) ∧
    (lineVecsN 32 p).card / (p - 1) = photonCount 32 p :=
  let h := kneserCount (by norm_num : 4 ∣ 32) (by norm_num) hp2 rmGenF
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- **Rank 32: the `QR(31)` lattice**, not isometric to the `RM(2, 5)` one
(`RH.OpenAIERH.Tensor.rank32_lattices_not_isometric`), with the same count. -/
theorem kneserCount_qr32 (hp2 : p ≠ 2) :
    (∀ r : Fin 32 → ZMod p, ∃ y ∈ constrA qrGenF, redModP 32 p y = r) ∧
    (∀ y ∈ constrA qrGenF, redModP 32 p y = 0 ↔ ∃ z ∈ constrA qrGenF, y = (p : ℤ) • z) ∧
    (lineVecsN 32 p).card / (p - 1) = photonCount 32 p :=
  let h := kneserCount (by norm_num : 4 ∣ 32) (by norm_num) hp2 qrGenF
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- The rank-16 count of `RH.D16Rung` is the member `n = 16`: `photonCount 16 p = d16Neighbours p`. -/
theorem rung_sixteen (hp2 : p ≠ 2) : (lineVecsN 16 p).card / (p - 1) = RH.GluedGenus.d16Neighbours p := by
  rw [lines_eq_photonCount p (by norm_num) (by norm_num) hp2]
  rfl

end ConstrA

end RH.RungCount

#print axioms RH.RungCount.toHypN_dot
#print axioms RH.RungCount.card_sumSqN_eq_hyp
#print axioms RH.RungCount.card_hyp_reindex
#print axioms RH.RungCount.card_sumSq_reindex
#print axioms RH.RungCount.sumSq_isotropic
#print axioms RH.RungCount.card_lineVecsN
#print axioms RH.RungCount.lines_eq_photonCount
#print axioms RH.RungCount.kneserCount
#print axioms RH.RungCount.kneserCount_rung
#print axioms RH.RungCount.lines_rung
#print axioms RH.RungCount.kneserCount_e8Pow
#print axioms RH.RungCount.kneserCount_golay
#print axioms RH.RungCount.kneserCount_rm32
#print axioms RH.RungCount.kneserCount_qr32
#print axioms RH.RungCount.rung_sixteen
